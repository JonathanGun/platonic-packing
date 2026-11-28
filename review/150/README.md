# Independent check of journal submission #150

Manuscript: H. Nakano, *Two Platonic solids in a Platonic container: nineteen minimal sizes, with the reduction
checked in Lean* (packing-optimality-certificates v1.0.0, commit `57aa64bd10490b8b77b38010c191e8dca1d72ab6`,
doi:10.5281/zenodo.24529459), submitted in [#150](https://github.com/alejandrozu/platonic-packing/issues/150).

Everything here runs on GitHub-hosted runners with a read-only token. The submitted code gets no credential.

| workflow | what it does |
|---|---|
| `review150-prepare` | checks the commit and the stored SHA-256 sums of all Lean sources and certificates. It fetches the 258 generated dodintet modules from the v1.0.0 release and checks each one against the sums stored in git. It fails on any code that runs while Lean compiles a file, outside four hand-reviewed files. It also writes the import graph. |
| `review150-replay` | `tests/replay_all.py`, one job per case: all 30 cases, including the six equalities s* = s₀. Also `tests/run_python_tests.py`, the injected-error tests. |
| `review150-lean` | one wave of the Lean build. Each `decide +kernel` certificate module, with the data it imports, is compiled by the pinned `lean` v4.36.0-rc2 in parallel shards. The next wave builds on the compiled checks of the earlier ones. |
| `review150-case` | for each of the nineteen cases, compiles the rest of the import closure: the hand-written reductions, Mathlib from its cache, and the case file. It adds the review's own file `PackLean/Review150/<case>.lean`, which states `theorem : PackLean.Formal.<case>_n02 := <main theorem>` (so the theorem has exactly the type of the claim in `Formal/Spec.lean`), and prints its axioms. |

`lean150.py` compiles modules directly (`lean -R lean/ -o X.olean X.lean`) in dependency order, so the 410 CPU hours
of certificate checks can be spread over many machines. The kernel checks every proof when its module is compiled.
Each compiled file's SHA-256 is logged.
