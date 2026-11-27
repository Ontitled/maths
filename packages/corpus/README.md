# Corpus

Source ingestion, normalization, deduplication, and seed generation for open math problems.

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

Regenerate from a local FormalConjectures checkout:

```bash
python3 scripts/ingest_formal_conjectures.py /path/to/formal-conjectures \
  --commit <commit-sha> \
  --out data/formal-conjectures.jsonl \
  --sources-out data/sources.json
```

Imported formalizations are not automatically claimable. They enter Maths as `statement_review` until statement fidelity is checked.
