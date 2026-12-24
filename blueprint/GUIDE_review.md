# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. For every declaration check: (1) truth as written in Lean (junk values: x/0, 0/0, non-integrable Bochner integrals, `⊤*0`, `rpow`, `toReal ⊤`,
`p = 0`, `p = ∞`, `f = 0`, infinite norms, `limUnder`, `Ring.choose`); try to build counterexamples, use numerics (short scripts, under a minute); (2) faithfulness to the printed paper (`literature/2018FunctionesetApproximation.pdf`, authoritative);
(3) minimal hypotheses, no unused ones; (4) completeness of the written proof for a literal implementer, library names exist, **the argument is the one of the paper unless the document gives a reason**;
(5) interfaces between modules agree, no duplicates; (6) errata in `NOTEBOOK.md` against the PDF, and errata that are missing there.
Write `reviews/rvN_….md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason, exact proposed fix). Change no other file. Use `scripts/lbuild --file F.lean` for Lean checks (never plain `lake` or `lean`); keep single commands under a minute.
Final message: verdicts, blockers and majors, one line each.
