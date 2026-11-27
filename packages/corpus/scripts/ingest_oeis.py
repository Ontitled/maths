#!/usr/bin/env python3
"""Extract open-problem candidates from OEIS sequence entries.

OEIS content is CC BY-SA 4.0. Records keep the OEIS attribution and sequence
URL. Extraction is deliberately broad: comment/formula lines that state or
mention a conjecture, an unknown, or an explicit question become
`needs_statement` candidates for triage and Lean formalization.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

STRONG_PATTERNS = [
    r"\bi conjecture\b",
    r"\bconjecture\s*:",
    r"\bconjectured that\b",
    r"\bit is conjectured\b",
    r"\bwe conjecture\b",
    r"\bconjecture\b.*\ba\(n\)",
]
MEDIUM_PATTERNS = [
    r"\bconjectur\w*\b",
    r"\bopen problem\b",
    r"\bnot known\b",
    r"\bunknown whether\b",
    r"\bunproven\b",
    r"\bno proof\b",
    r"\bappears to\b",
    r"\bseems to\b",
]
QUESTION_PATTERNS = [
    r"\bis it true\b",
    r"\bdoes .+\?",
    r"\bis .+\?",
    r"\bare .+\?",
    r"\bcan .+\?",
]

STRONG_RE = re.compile("|".join(STRONG_PATTERNS), re.I)
MEDIUM_RE = re.compile("|".join(MEDIUM_PATTERNS), re.I)
QUESTION_RE = re.compile("|".join(QUESTION_PATTERNS), re.I)
LINE_RE = re.compile(r"^%([A-Z])\s+(A\d{6})\s?(.*)$")


def confidence_for(text: str) -> str | None:
    if STRONG_RE.search(text):
        return "high"
    if MEDIUM_RE.search(text):
        return "medium"
    if QUESTION_RE.search(text):
        return "question"
    return None


def parse_entry(path: Path) -> dict | None:
    a_number = path.stem
    name = ""
    keywords: list[str] = []
    candidates: list[tuple[str, str, str]] = []
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        match = LINE_RE.match(raw)
        if not match:
            continue
        field, _a, text = match.groups()
        text = text.strip()
        if field == "N":
            name = text
        elif field == "K":
            keywords = [k.strip() for k in text.split(",") if k.strip()]
        elif field in {"C", "F"}:
            confidence = confidence_for(text)
            if confidence:
                candidates.append((field, confidence, text))
    if not candidates:
        return None
    return {
        "a_number": a_number,
        "name": name,
        "keywords": keywords,
        "candidates": candidates,
    }


def records_from_entry(entry: dict, commit: str) -> list[dict]:
    a_number = entry["a_number"]
    out = []
    for index, (field, confidence, text) in enumerate(entry["candidates"], start=1):
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]
        out.append(
            {
                "id": f"oeis-{a_number.lower()}-{index}-{digest}",
                "title": f"{a_number}: {entry['name']}" if entry["name"] else a_number,
                "variant": f"{'comment' if field == 'C' else 'formula'} {index}",
                "field": "Number Theory",
                "ams_codes": ["11"],
                "status": "needs_statement",
                "source_category": "oeis_conjecture_candidate",
                "question_type": "yes_no" if confidence == "question" else None,
                "source_collection": "OEIS",
                "difficulty": None,
                "difficulty_status": "unrated",
                "extraction_confidence": confidence,
                "informal_statement": text,
                "sequence_name": entry["name"],
                "keywords": entry["keywords"],
                "source": {
                    "name": "The Online Encyclopedia of Integer Sequences",
                    "url": f"https://oeis.org/{a_number}",
                    "repository": "oeis/oeisdata",
                    "commit": commit,
                    "license": "CC-BY-SA-4.0",
                    "attribution": "The Online Encyclopedia of Integer Sequences",
                },
                "formalization": None,
            }
        )
    return out


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source_root", type=Path)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    seq_root = args.source_root / "seq"
    records: list[dict] = []
    entries = 0
    for path in sorted(seq_root.rglob("*.seq")):
        entry = parse_entry(path)
        if not entry:
            continue
        entries += 1
        records.extend(records_from_entry(entry, args.commit))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8") as fh:
        for record in records:
            fh.write(json.dumps(record, ensure_ascii=False) + "\n")

    print(
        json.dumps(
            {
                "entries_with_candidates": entries,
                "records": len(records),
                "by_confidence": dict(Counter(r["extraction_confidence"] for r in records)),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
