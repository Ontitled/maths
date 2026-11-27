# Lean toolchain report

Date: 2026-11-27 (America/New_York)

## Installed

- elan installed via the official installer into `~/.elan`.
- Toolchain: `leanprover/lean4:v4.33.1` — the version pinned in
  `~/workspace/formal-conjectures-src/lean-toolchain`.
- `lean --version`: Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
- `lake --version`: Lake 5.0.0-src+819816b

PATH note: `~/.elan/bin` is not on the default PATH in this sandbox. Prefix
commands with `export PATH="$HOME/.elan/bin:$PATH"`.

## Verification results

Standalone checker (no Mathlib), files in this directory:

- `Hello.lean` — `theorem two_add_two : 2 + 2 = 4 := rfl`
  - exit 0; `#print axioms two_add_two` → "does not depend on any axioms".
- `Sorry.lean` — `theorem bad : False := by sorry`
  - exit 0 with warning "declaration uses `sorry`";
    `#print axioms bad` → "depends on axioms: [sorryAx]".

So the checker works, and `sorry` is detectable both from the warning and
from `sorryAx` in the axiom list.

## Mathlib feasibility

FormalConjectures requires Mathlib `v4.33.1` (see its `lakefile.toml`).

Tested in a scratch project (`mathlib-test/` in this directory), not in the
FormalConjectures checkout:

- `lake exe cache get` succeeded: 8,690 cache files downloaded and
  decompressed. Wall time 61m30s — the sandbox proxy throttles the many
  small cache downloads to a few KB/s per stream. This is a one-time cost.
- Disk after cache: scratch `.lake` 7.5 GB, `~/.elan` 2.9 GB, 105 GB free.
- `lake env lean Mathtest.lean` (imports `Mathlib.Tactic`, `norm_num`/`simp`
  examples) succeeded with exit 0, but took 4m36s wall time, mostly loading
  oleans. Expect minutes per Mathlib-importing file on this VM
  (1.5 CPU / 6 GB RAM).

Verdict: Mathlib verification is feasible for single files and single
modules. Do not attempt a full FormalConjectures build on this VM; build
only the module under test. To verify FormalConjectures modules, run
`lake exe cache get` once inside that checkout (or reuse the downloaded
cache), then build the single target module.

## Runbook: verify a proof file

Standalone file (no Mathlib imports):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lean path/to/File.lean
```

File with Mathlib imports (run inside a Lake project that requires Mathlib):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean path/to/File.lean
```

Acceptance checks for a claimed proof:

1. Exit code 0.
2. No `declaration uses sorry` warning in output.
3. Add `#print axioms <theorem_name>` after the proof; the output must not
   list `sorryAx`. Standard axioms (`propext`, `Classical.choice`,
   `Quot.sound`) are acceptable.
4. The statement checked must be the exact corpus statement (same name and
   statement hash), not a weakened variant.

Resource limits on this VM: 1.5 CPU, 6 GB RAM. Verify one file/module at a
time; avoid parallel Lean processes; expect minutes per Mathlib file.
