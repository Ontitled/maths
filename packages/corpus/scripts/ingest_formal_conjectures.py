#!/usr/bin/env python3
"""Ingest FormalConjectures Lean statements into the Maths corpus.

FormalConjectures is Apache-2.0 licensed. This script reads a local checkout,
extracts category-tagged theorems, and writes JSONL records with provenance.
It does not copy proof bodies; open statements are recorded as formalizations
that still need Maths statement-fidelity review before becoming claimable.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

AMS_FIELDS = {
    "03": "Logic",
    "05": "Combinatorics",
    "06": "Order and Lattices",
    "11": "Number Theory",
    "12": "Field Theory",
    "13": "Commutative Algebra",
    "14": "Algebraic Geometry",
    "15": "Linear Algebra",
    "16": "Associative Rings",
    "20": "Group Theory",
    "26": "Real Analysis",
    "28": "Measure Theory",
    "30": "Complex Analysis",
    "31": "Potential Theory",
    "32": "Several Complex Variables",
    "33": "Special Functions",
    "35": "Partial Differential Equations",
    "37": "Dynamical Systems",
    "40": "Sequences and Series",
    "41": "Approximation Theory",
    "42": "Harmonic Analysis",
    "46": "Functional Analysis",
    "47": "Operator Theory",
    "49": "Calculus of Variations",
    "51": "Geometry",
    "52": "Convex and Discrete Geometry",
    "53": "Differential Geometry",
    "54": "General Topology",
    "55": "Algebraic Topology",
    "57": "Manifolds",
    "58": "Global Analysis",
    "60": "Probability",
    "62": "Statistics",
    "65": "Numerical Analysis",
    "68": "Computer Science",
    "81": "Quantum Theory",
    "82": "Statistical Mechanics",
    "90": "Optimization",
    "91": "Game Theory",
    "92": "Biology",
    "94": "Information Theory",
}

STATUS_BY_CATEGORY = {
    "research open": "statement_review",
    "research solved": "known_missing_proof",
    "textbook": "known_missing_proof",
}

ATTR_RE = re.compile(
    r"@\[category\s+(research open|research solved|textbook)\b"
    r"[^\]]*?(?:AMS\s+([0-9 ]+))?[^\]]*\]"
)
DECL_RE = re.compile(r"\s*(theorem|lemma)\s+([^\s({:]+)")
MODULE_TITLE_RE = re.compile(r"/-!\s*#\s*(.+?)\s*\n", re.S)


def slugify(value: str) -> str:
    value = value.lower()
    value = re.sub(r"[^a-z0-9]+", "-", value)
    return value.strip("-") or "problem"


def humanize(value: str) -> str:
    value = re.sub(r"([a-z])([A-Z])", r"\1 \2", value)
    value = value.replace("_", " ").replace("-", " ")
    return re.sub(r"\s+", " ", value).strip()


def clean_docstring(raw: str) -> str:
    raw = raw.strip()
    raw = re.sub(r"\s+", " ", raw)
    return raw.strip()


def preceding_docstring(text: str, attr_start: int) -> str:
    end = text.rfind("-/", 0, attr_start)
    if end == -1:
        return ""
    start = text.rfind("/--", 0, end)
    if start == -1:
        return ""
    gap = text[end + 2 : attr_start]
    if len(gap) > 300 or "theorem" in gap or "lemma" in gap:
        return ""
    return clean_docstring(text[start + 3 : end])


def extract_statement(text: str, decl_start: int) -> str:
    end = text.find(":= by", decl_start)
    if end == -1:
        end = text.find(":=", decl_start)
    if end == -1:
        end = min(len(text), decl_start + 2000)
    return re.sub(r"\s+", " ", text[decl_start:end]).strip()


def field_for(ams_codes: list[str], source_category: str) -> str:
    for code in ams_codes:
        if code in AMS_FIELDS:
            return AMS_FIELDS[code]
    return humanize(source_category) or "Mathematics"


def ingest(source_root: Path, commit: str) -> list[dict]:
    base = source_root / "FormalConjectures"
    records: list[dict] = []
    seen: set[str] = set()
    for path in sorted(base.rglob("*.lean")):
        rel = path.relative_to(source_root).as_posix()
        parts = rel.split("/")
        source_category = parts[1] if len(parts) > 1 else "Other"
        text = path.read_text(encoding="utf-8", errors="replace")
        title_match = MODULE_TITLE_RE.search(text)
        module_title = clean_docstring(title_match.group(1)) if title_match else ""
        file_title = module_title or humanize(path.stem)
        for match in ATTR_RE.finditer(text):
            category = match.group(1)
            ams_match = re.search(r"AMS\s+([0-9 ]+)", match.group(0))
            ams_codes = (
                [code.zfill(2) for code in ams_match.group(1).split()]
                if ams_match
                else []
            )
            decl = DECL_RE.match(text, match.end())
            if not decl:
                continue
            theorem_name = decl.group(2)
            statement = extract_statement(text, decl.start())
            proof_body = text[decl.start():]
            body_start = proof_body.find(":=")
            proof_body = proof_body[body_start + 2:] if body_start != -1 else ""
            next_decl = re.search(
                r"\n(theorem|lemma|def|@\[|end|namespace|section)\b", proof_body
            )
            if next_decl:
                proof_body = proof_body[:next_decl.start()]
            proof_complete = not re.search(r"\bsorry\b|\badmit\b", proof_body)
            status = STATUS_BY_CATEGORY[category]
            if category in ("research solved", "textbook") and proof_complete:
                status = "solved"
            statement_hash = hashlib.sha256(statement.encode("utf-8")).hexdigest()
            record_id = "fc-" + slugify(rel.removesuffix(".lean") + "-" + theorem_name)
            if record_id in seen:
                continue
            seen.add(record_id)
            records.append(
                {
                    "id": record_id,
                    "title": file_title,
                    "variant": theorem_name,
                    "field": field_for(ams_codes, source_category),
                    "ams_codes": ams_codes,
                    "status": status,
                    "source_category": category,
                    "question_type": (
                        "value"
                        if "question value" in match.group(0)
                        else "yes_no"
                        if "question" in match.group(0)
                        else None
                    ),
                    "source_collection": source_category,
                    "difficulty": None,
                    "difficulty_status": "unrated",
                    "informal_statement": preceding_docstring(text, match.start()),
                    "source": {
                        "name": "FormalConjectures",
                        "url": f"https://github.com/google-deepmind/formal-conjectures/blob/{commit}/{rel}",
                        "repository": "google-deepmind/formal-conjectures",
                        "commit": commit,
                        "license": "Apache-2.0",
                        "attribution": "FormalConjectures authors",
                    },
                    "formalization": {
                        "lean_file": rel,
                        "theorem_name": theorem_name,
                        "statement": statement,
                        "statement_hash": statement_hash,
                        "review_status": "pending_maths_review",
                    },
                }
            )
    return records


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source_root", type=Path)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--sources-out", type=Path, required=True)
    args = parser.parse_args()

    records = ingest(args.source_root, args.commit)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8") as fh:
        for record in records:
            fh.write(json.dumps(record, ensure_ascii=False) + "\n")

    sources = {
        "sources": [
            {
                "name": "FormalConjectures",
                "repository": "google-deepmind/formal-conjectures",
                "commit": args.commit,
                "license": "Apache-2.0",
                "records": len(records),
                "by_status": dict(Counter(r["status"] for r in records)),
                "by_source_category": dict(Counter(r["source_category"] for r in records)),
                "by_collection": dict(Counter(r["source_collection"] for r in records)),
            }
        ]
    }
    args.sources_out.write_text(json.dumps(sources, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"records": len(records), **sources["sources"][0]}, indent=2))


if __name__ == "__main__":
    main()
