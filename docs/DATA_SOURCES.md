# Data sources

Maths should only ingest problems with clear provenance and compatible reuse terms.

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
