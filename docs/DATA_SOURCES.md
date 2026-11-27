# Data sources

Maths should only ingest problems with clear provenance and compatible reuse terms.

## Loaded sources

- **FormalConjectures** (`google-deepmind/formal-conjectures`, Apache-2.0): first corpus load, 5,327 records from commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. Research-open records enter as `statement_review`; research-solved and textbook records enter as `known_missing_proof`.
- **OEIS** (`oeis/oeisdata`, CC-BY-SA-4.0): 26,627 conjecture/question candidates from 20,726 sequences at commit `091a90f51479669655f4e46343867ea2abd5d4ff`. Records enter as `needs_statement` and require triage.
- **Erdős Problems** (`teorth/erdosproblems`, Apache-2.0): 87 open, unformalized problems at commit `3d9fd1caec27bb400ff4a92a513a29965bd99695`.

## Candidate source classes

- Erdős problem collections.
- OEIS-related conjectures.
- Wikipedia lists of unsolved problems, with attribution and license review.
- FormalConjectures and other Lean formalization projects, with license review.
- Prize problem pages from the organizations that posed them.
- Research papers and problem lists with explicit citation metadata.

## Ingestion rules

- Store source name, source URL, retrieval date, and license/attribution notes.
- Prefer linking and summarizing over copying long copyrighted text.
- Deduplicate by normalized title, statement fingerprint, and known cross-references.
- Mark variants instead of silently merging non-identical statements.
- Require review before a formalization becomes claimable.
- Keep ingestion code and source snapshots versioned so records can be audited.
