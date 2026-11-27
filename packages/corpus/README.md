# Corpus

Source ingestion, normalization, deduplication, and seed generation for open math problems.

## Totals

- Records: 32,041
- Open or candidate records: 28,646
- Known results missing a Lean proof: 3,092
- Solved with complete upstream Lean proofs: 303

## Index and review queue

- `data/index.json` — corpus totals, status/field/collection counts, and OEIS overlap statistics.
- `data/review-queue.jsonl` — first 500 records queued for statement-fidelity review or triage/formalization.

## Loaded sources

### FormalConjectures

- Repository: `google-deepmind/formal-conjectures`
- Commit: `f606af160664c5a10952e9a957b100a1cd45bbeb`
- License: Apache-2.0
- Dataset: `data/formal-conjectures.jsonl`
- Records: 5,327
  - 1,933 research-open statements, imported as `statement_review`
  - 3,139 research-solved statements, imported as `known_missing_proof`
  - 255 textbook statements, imported as `known_missing_proof`

### OEIS

- Repository: `oeis/oeisdata`
- Commit: `091a90f51479669655f4e46343867ea2abd5d4ff`
- License: CC-BY-SA-4.0; attribution: The Online Encyclopedia of Integer Sequences
- Dataset: `data/oeis-conjectures-01.jsonl` through `data/oeis-conjectures-04.jsonl`
- Records: 26,627 conjecture/question candidates from 20,726 sequences
  - 10,766 high-confidence conjecture lines
  - 11,881 medium-confidence conjecture/unknown lines
  - 3,980 explicit question lines

OEIS records enter as `needs_statement` candidates. They require triage before being treated as verified open problems.

### Erdős Problems

- Repository: `teorth/erdosproblems`
- Commit: `3d9fd1caec27bb400ff4a92a513a29965bd99695`
- License: Apache-2.0
- Dataset: `data/erdos-unformalized.jsonl`
- Records: 87 open problems not yet formalized in Lean

## Regeneration

```bash
python3 scripts/ingest_formal_conjectures.py /path/to/formal-conjectures \
  --commit <commit-sha> \
  --out data/formal-conjectures.jsonl \
  --sources-out data/sources.json

python3 scripts/ingest_oeis.py /path/to/oeisdata \
  --commit <commit-sha> \
  --out data/oeis-conjectures.jsonl

python3 scripts/ingest_erdos.py /path/to/erdosproblems \
  --commit <commit-sha> \
  --out data/erdos-unformalized.jsonl
```

Imported formalizations are not automatically claimable. They enter Maths as `statement_review` until statement fidelity is checked.
