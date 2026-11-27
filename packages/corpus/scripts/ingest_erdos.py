#!/usr/bin/env python3
"""Ingest open, unformalized Erdős problems from teorth/erdosproblems.

The source repository is Apache-2.0 and contains status metadata, prizes,
tags, and OEIS links. Formalized Erdős problems are already covered by the
FormalConjectures load, so this script emits only open problems that still
need a Lean statement.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import yaml


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source_root", type=Path)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    data = yaml.safe_load((args.source_root / "data" / "problems.yaml").read_text())
    records = []
    for item in data:
        informal = (item.get("informal_status") or {}).get("state")
        formalized = (item.get("formalized") or {}).get("state")
        if informal != "open" or formalized == "yes":
            continue
        number = str(item["number"])
        prize = item.get("prize")
        records.append(
            {
                "id": f"erdos-{number}",
                "title": f"Erdős Problem #{number}",
                "variant": None,
                "field": (item.get("tags") or ["Mathematics"])[0].title(),
                "ams_codes": [],
                "status": "needs_statement",
                "source_category": "erdos_open_unformalized",
                "question_type": None,
                "source_collection": "ErdosProblems",
                "difficulty": None,
                "difficulty_status": "unrated",
                "prize": None if prize in (None, "no") else prize,
                "tags": item.get("tags") or [],
                "oeis": [x for x in (item.get("oeis") or []) if x != "N/A"],
                "informal_statement": "",
                "source": {
                    "name": "Erdős Problems community database",
                    "url": f"https://www.erdosproblems.com/{number}",
                    "repository": "teorth/erdosproblems",
                    "commit": args.commit,
                    "license": "Apache-2.0",
                    "attribution": "teorth/erdosproblems contributors",
                },
                "formalization": None,
            }
        )

    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", encoding="utf-8") as fh:
        for record in records:
            fh.write(json.dumps(record, ensure_ascii=False) + "\n")
    print(json.dumps({"records": len(records)}, indent=2))


if __name__ == "__main__":
    main()
