# Guide for implementers
Replace the `sorry`s of your files by proofs, following the document of the module in `blueprint/`. Statements are frozen at the tag `scaffold-reviewed` (`python3 scripts/check_statements.py scaffold-reviewed .` must report no
change in your files). You may add non-public imports and helper lemmas (private, or with a docstring) and split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it. The one change allowed in a statement is a line `omit [Inst X] in` before the docstring, for a section instance that the proof does not use.
**Follow the argument written in the document: it is the argument of the paper.** Small technical changes are fine; a different proof only if the written one fails, and then say it.
No sorry left in what you report as done, no axiom, admit, native_decide, no `maxHeartbeats` above 800000, no linter suppression (`set_option linter…`, `have _ := h`, `_h`): fix the code.
Before proving a lemma search Mathlib (`.lake/packages/mathlib`), `.lake/packages/TauCeti`, and `/data/lean/papers-lean/toolkit-releases/v0.3.0/INDEX.md`. Sibling projects (`/data/lean/papers-lean/MR*`, read only) may be copied with a provenance line.
Tau Ceti modules that are not compiled cannot be imported (the store is read-only): do not try to build them; say what is missing.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch; elaborate one file with `scripts/lbuild --file ContractiveHardy/F.lean`, build modules with `scripts/lbuild ContractiveHardy.F` (memory-capped, one at a time for the project: it waits for its turn; never plain
`lake` or `lean`, never `lake update/clean/cache`); never modify `.lake/packages`, `Defs.lean` or sibling projects. Keep commands short: put unfinished proofs in a small scratch file in `scratch/` (gitignored) instead of
elaborating a long file again and again. Stage files by name, commit often (a usage limit may interrupt you), do not push. Commit messages end with `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Files ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines. Every public declaration has a docstring. No warnings.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.
