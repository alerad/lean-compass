# AGENTS.md

## Building with `lr` (lean-runtime v2)

This is a standard Lean 4 and Lake project built through `lr`, lean-runtime v2. `lr` resolves
the exact toolchain (`lean-toolchain`) and pinned dependencies (`lake-manifest.json`), keeps
sealed shared builds of them in its store, and runs Lake in a generated workspace outside the
project. Use `lr`, not the older `lean-runtime` command.

- `lr build` builds `Compass`; `lr build Some.Module` builds one module and what it imports.
  Run it from the project root, or pass `--dir`.
- `lr check FILE.lean` elaborates one file and reports JSON diagnostics with project-relative
  paths, for a focused check while editing (build its imports first with `lr build`).
- `lr status` shows the toolchain, workspace and registration without changing anything;
  `lr doctor` diagnoses the store and the project.
- `lr exec -- CMD …` runs a command (for example `lake env lean …`) in the project's Lean
  environment; `lr env` prints the shell exports for it.
- Read `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` before changing the project.
  Treat `lake-manifest.json` as authoritative: do not run `lake update` or change dependency
  revisions unless the task explicitly requires it (`lr lift` re-pins onto another toolchain).
- `lr` never creates `.lake/` in the project. A `.lake/` left by the old `lean-runtime` is
  stale; `lr doctor --fix` removes it, so ask before running that.
- Before finishing, run `lr build` and make sure it succeeds; a targeted `lr build Module` is
  fine while iterating.
