# Review of submission #150

**Manuscript.** H. Nakano, *Two Platonic solids in a Platonic container: nineteen minimal sizes, with the reduction
checked in Lean* (25 November 2026). Source: packing-optimality-certificates v1.0.0, commit `57aa64bd10`,
doi:10.5281/zenodo.24529459. Submitted in [#150](https://github.com/alejandrozu/platonic-packing/issues/150).

**Prepared by** Claude (Anthropic), working for the editor, Alejandro Zarzuelo. This review is AI-produced, like the
manuscript itself (its Section C). The decision is the editor's.

**State (29 November 2026, final).** All checks are done. **All nineteen main theorems are accepted by the Lean kernel,
and each has exactly the type of its claim in `Formal/Spec.lean`.** Each depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (2.2). Everything else is in the table below and in Section 3.

## 1. Summary of the claims

For two copies of a Platonic solid K of edge 1 in a Platonic container C, s\*(K, C, 2) is the smallest edge of C that
holds them. The paper settles the 19 ordered pairs that were still open. With Paper II and Hosono's cubincub, this
covers all 25 pairs (checked: the 19 + 5 + 1 cases are exactly the 25 ordered pairs).

* **Theorem 2.2:** closed forms in square roots for 13 pairs. In Lean: `IsMinEdge K C 2 s`, the full statement.
* **Theorem 2.3:** for 6 pairs, s\* = s0, where s0 is the unique root of an irreducible polynomial (degree 5 to 48)
  in a rational interval.
  * In Lean: only the enclosure `EdgeBetween K C 2 a b`, with b − a ≤ 6·10⁻¹⁰.
  * The equality itself is a computer-assisted proof in Python, with exact arithmetic in the number field and ball
    arithmetic for signs.

## 2. What was checked, and how

All submitted code ran only on GitHub-hosted runners with a read-only token (workflows `review150-*`, `review/150/`).
My own checks (`review/150/independent.py`, `galois_q5.py`, `dodintet_radicals.py`) read only the submission's data
files. They do not import or run its code.

| item | how | result |
|---|---|---|
| The statement: `Formal/Spec.lean` against Definition 2.1 | read line by line: solids (vertex lists, edge 1), proper motions, `Fits`, `IsMinEdge`, `EdgeBetween`, and the 19 propositions | correct (one wording point, 3.3) |
| Sources and certificates | SHA-256 sums of all Lean sources and certificates at the commit. The 258 generated dodintet modules of the release were checked against the sums stored in git. | all agree |
| Hidden code in the Lean build | search for commands that run while Lean compiles a file (`#eval`, `run_cmd`, `initialize`, macros, elaborators, `native_decide`, `implemented_by`, …) | none outside four hand-written files. I read those four. They define the axiom audit (`#assert_std_axioms`) and proof-search tactics (`pick_l`, `vclose`, `wf_tac`, `wf2`). These only build proof terms, which the kernel then checks. The review's own axiom check uses Lean's `#print axioms`, not the project's audit. |
| Python replays | `tests/replay_all.py`: one job per case, 30 cases, on Python 3.10 with the pinned requirements | **all 30 pass** |
| The six equalities s\* = s0 | `tests/replay_all.py <case>_eq` (the one-command chains of Section 6.7, Table 6) | **all 6 pass** (tetintet 4 min, cubindod 2 min, dodindod 6 min, octinoct 11 min, icoinico 12 min, dodintet 22 min) |
| Injected-error tests | `tests/run_python_tests.py`, 21 groups (shifted targets, wrong T, corrupted multipliers, wrong κ, removed leaves, …) | **all 21 pass**: every corrupted certificate is rejected |
| The six polynomials (Table 2) | my own code: python-flint factorisation over Z, rigorous isolation of the real roots (arb), exact Sturm counts (sympy), and 100-digit roots by exact bisection | all as stated (3.1) |
| Consistency with the catalogue | none of the 19 values may exceed the best record of the catalogue, since the record is a packing | consistent for all 19 (3.4) |
| The mathematics on paper | read Sections 2 to 7 and Appendix A. Re-derived Lemma 4.1, Lemma 4.2, Lemma 4.3, T2 (the translation tetrahedron: incentre, inradius, minimum of a linear form), T3, Lemma 4.4, Corollary 4.5, the square-root-free form, the fundamental domain D_n, Lemma 5.1, Section 5.2, Lemma 6.1, Lemma 6.2 (with the paired lifting), Lemma 6.3, and the logic of Section 6.7 (scale monotonicity, the cubes ρ₁ ≥ ρ₀ + ‖p\*‖, the non-strict Lemma Q) | no error found (3.2) |
| Code behind Section 6.7 | read the acceptance test of `f6_local_cubindod.py` and the premise checks of `f6_chain_cubindod.py` | correct; one wording point (3.3) |
| **Lean build** | the pinned Lean v4.36.0-rc2 compiles every module of the 19 main theorems' import closure. Each `decide +kernel` certificate is checked by the kernel when its module compiles. Then, for each case, a file written for this review states `theorem : PackLean.Formal.<case>_n02 := <main theorem>` and prints its axioms (2.2). | **all 19 confirmed**, standard axioms only. 4,404 modules (3,557 certificate modules) were compiled in 156 runner jobs (about 241 compile hours), and none failed. 496 modules were compiled in more than one job, on different runners, and their `.olean` files are byte-identical. |

### 2.1 The far segments of D44: same statements, a proof that fits in 16 GB

The far region of each D44 case (dodindod, cubindod, icoinico, octinoct) is checked as about 9,600 segment theorems
`r_i_j : stEq (runR P sbR toks s_i i j) s_j = true`, each proved by `decide +kernel`.

**The problem.** `runR` starts with `toks.drop i`, so the kernel walks the whole token list up to step i, and the
memory grows with i:
* 3 GB near the start;
* 13.4 GB at step 45,542 for cubindod;
* about 22 GB at the end of dodindod, in agreement with the paper's Table 8.

On the 16 GB runners these swap. A dodindod segment at step 100,032 took 69 minutes per theorem, with 15 GB of
memory and 19 GB of swap, and four jobs lost contact with their runner.

**What the review did** (`review/150/lean150.py split`, `review/150/lean/SegChunk.lean`). Every segment theorem keeps
its statement word for word, and gets a different proof:
1. The lemma `runR_in2` shows that the run from step i equals the run over the one or two chunks `toksNNN` of the
   token list (the list is a concatenation of chunks of 3,000) that hold steps i to j. It is proved from the
   definitions with `List.drop_drop`, `List.drop_append_of_le_length` and `List.take_append_of_le_length`.
2. A generated module per case, `Review150.Chunks.<case>`, gives the chunks' lengths (`by decide`) and the suffixes
   `toks.drop o_c`.
3. `decide +kernel` then evaluates the segment inside those chunks only.

**Result.** The kernel checks all of it, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. Measured
locally: six dodindod theorems at step 100,032 took 220 s in all, at 4.4 GB.

**What is and is not changed.** The theorems are also moved, in order, into part files named `_q<k>`. Their module
imports the parts and keeps the theorem that chains the segments. Nothing else of the submission changes. The final
check is the same: each main theorem is checked against its claim in `Formal/Spec.lean`, and its axioms are printed.

**What this means.** For these segments the review checks a proof of the same lemmas, not the submitted one. The
submitted proofs are correct exactly when the kernel can evaluate them, and they would need about 22 GB.

**Suggestion for the revision (optional).** Prove the segments through the chunks in this way. That would let anyone
check the far region on an ordinary 16 GB machine.

### 2.2 The nineteen theorems in Lean

The case assembly (`review150-case`, run 46306859550) compiled, for each case, the file
`PackLean/Review150/<case>.lean` written by `lean150.py`:

```lean
import PackLean.Formal.Spec
import <module of the main theorem>
theorem review150_<case> : PackLean.Formal.<case>_n02 := <main theorem>
#print axioms review150_<case>
#print axioms <main theorem>
```

All nineteen compile, with 1,695 modules rebuilt or loaded and none failed. Every printout reads
`depends on axioms: [propext, Classical.choice, Quot.sound]`: no `sorryAx` and no axiom of the project.

| case | main theorem | claim in Spec.lean |
|---|---|---|
| cubinoct | `Formal.Up.cubinoct_n02_proof` | `IsMinEdge cube octahedron 2 (1 + √2)` |
| icoincub, dodinico, icoinoct, icoindod, octindod, cubinico, octinico, dodincub, dodinoct | `Formal.Cases.*.<case>_n02_proof` | `IsMinEdge K C 2 s`, with the closed forms of Theorem 2.2 |
| icointet, cubintet, octintet | `Formal.Cases.*.<case>_n02_proof` | `IsMinEdge K tetrahedron 2 s` |
| tetintet, dodintet, cubindod, icoinico, dodindod, octinoct | `Formal.Cases.*.<case>_n02_proof` | `EdgeBetween K C 2 a b` (Theorem 2.3) |

The waves of the build are review150-lean runs 46201412794, 46201937254, 46246748702, 46269832561, 46297467269,
46300855548, 46302390778, 46304411642 and 46305713388. Their logs (`build_log.jsonl`, one line per module with its
`.olean` SHA-256, time and memory) are in the runs' artifacts.

## 3. Findings

### 3.1 The six algebraic values: all statements of Table 2 confirmed independently

| case | deg P | irreducible | real roots | roots in the interval | rank of s0 | s0 (40 digits) |
|---|---|---|---|---|---|---|
| tetintet | 5 | yes | 3 | 1 | largest | 1.953564244561580702920717120118231801788 |
| dodintet | 16 | yes | 16 (8 positive) | 1 | w0 = √2 s0 is the 2nd largest root of P_w | 8.477789736103879248059148361768938310797 |
| cubindod | 32 | yes | 4 | 1 | largest | 0.9155438531793994491639192187546859470477 |
| icoinico | 48 | yes | 14 | 1 | 2nd largest | 1.963086047134291036449610430903997562346 |
| dodindod | 28 | yes | 6 | 1 | 2nd largest | 1.987598085504994765106028712727488226803 |
| octinoct | 20 | yes | 8 (4 positive) | 1 | 2nd largest positive | 1.933119581160600360970996648451447091714 |

Also confirmed:

* The printed polynomials agree with the coefficient files: the quintic of Table 2, P_u, with P = P_u(s²), and P_w,
  with P(s) a constant times P_w(√2 s) P_w(−√2 s).
* The decimal expansions of Section 2.2 are correct.
* Every enclosure of `Formal/Spec.lean` contains s0, and b − a ≤ 6·10⁻¹⁰.
* The quintic factors mod 157 as 2+1+1+1, so its Galois group is S5.

### 3.2 Correctness

I found no mathematical error, and no gap between the arguments and what the code checks. Points I checked with care:

* **Lemma 4.1.** Strict separation for the open set int K′ not containing 0 is valid. −K′ = RK − t is a proper
  placement of K.
* **T2 and T3.** Re-derived:
  * Σ a_f a_fᵀ = (4/3)I gives c(R) = −(3/4) Σ h_f a_f.
  * The inradius is r(s − s₁).
  * min n·t = n·c − 3r(s − s₁)m(n).
  * 3r s₁ = (3/4) Σ h_f, so the lowest height is Φ − 3rs·m(n).
  * The square-root-free form is exactly the left side of (2), with c = s/(2√2).
* **Corollary 4.5** only needs m(±n) > 0, and m ≥ 1/3 holds.
* **Section 6.7, tetrahedral far region.** "A certificate at s_hi holds at s0" also holds for the type-M and type-S
  boxes of tetintet. The S-dependence of G̃_μ only helps: G̃_μ(s0) ≥ G̃_μ(s_hi), and Š(s0) > Š(s_hi).
* **Lemma 6.3 in its non-strict form.** This is the equality proof for icoinico, dodindod and octinoct. It is valid
  because Σ_j A_j^(k) > 0 whenever A^(k) ≥ 0, since A^(k) = −M⁻¹R(q)n₀ ≠ 0.

### 3.3 Corrections requested (minor)

1. **Reproducibility (needed).** With Python ≥ 3.10.7 or ≥ 3.11, four of the six equality chains (cubindod, icoinico,
   dodindod, octinoct) stop with `ValueError: Exceeds the limit (4300 digits) for integer string conversion`. The
   records hold integers of about 6,000 digits. Section B says "Python 3.10 or later". Please call
   `sys.set_int_max_str_digits(0)` in the checkers, or set `PYTHONINTMAXSTRDIGITS=0`, and say so. All six pass with
   the limit lifted.
2. **Section 6.7, cubindod.** "g is a lower bound of the first-order term" should say what the code bounds:
   g ≤ Σ_{i≥1} ρ^{i−1} G_i, the whole remainder (Φ − e)/ρ over the box, not only its linear part. The argument
   needs exactly this, and the code (`g_lower` in `f6_local_cubindod.py`) does it.
3. **Section 2.3.** The display "∀s ≥ 0, Fits K C n s ⇒ a ≤ s ∧ Fits K C n b" reads as if `Fits K C n b` were
   under the hypothesis. The Lean definition is (∀ s ≥ 0, Fits s → a ≤ s) ∧ Fits b, which is the intended one.
   Please add brackets.
4. **Section 9: the radicals question can now be answered.** The open problem asks which values of Theorem 2.3 can
   be expressed by radicals. The answer is: **only dodintet's**.
   * **dodintet.** P_w has a Galois group of order 16, a 2-group. Over 3,000 primes its factorisation patterns are
     4+4, 2⁴, 2²1⁴ and 1⁸, with frequencies 1/2, 5/16, 1/8 and 1/16. Over Q(√5) it splits into two quartics whose
     resolvent cubics split completely, which gives
     s0 = (√2/4)·(a + t₁√c₁ − t₂√c₂ − t₃√c₃), where
     * c₁ = 3(13 + √5)/2, c₂ = (35 + 9√5)/2 = c₁c₃/9, c₃ = 3(5 + √5)/2;
     * a = 55247105/8961058 + 11907671√5/4480529;
     * t₁ = (48351675 + 21592475√5)/17922116;
     * t₂ = 20942793/17922116 + 54619007√5/89610580;
     * t₃ = 3949581/17922116 − 1345863√5/89610580.

     Its minimal polynomial is exactly the degree-16 `s0_minpoly` of `d45_dodintet_step0.json`, and its value lies in
     [8.4777, 8.4778], so it is s0 (`review/150/dodintet_radicals.py`). So dodintet has a closed form in square
     roots, like the thirteen of Theorem 2.2.
   * **cubindod, dodindod, icoinico.** √5 lies in Q(s0) (checked exactly from the data). Over Q(√5) the minimal
     polynomial g of s0 has degree 16, 14 and 24. Factorisation patterns of g at primes above split primes give a 13-,
     11- and 17-cycle (patterns 13+2+1 above 31, 11+2+1 above 71, and 17+3+2+1+1 above 191). A transitive group with
     a prime cycle of length in (m/2, m − 3] is primitive, so by Jordan's theorem Gal(g/Q(√5)) contains A_m. These
     three values are not expressible by radicals (`review/150/galois_q5.py`).
   * **octinoct.** Gal(P_u) = S₁₀: P_u has a 10-cycle mod 59 and a 7-cycle mod 7, and its discriminant is not a
     square. So s0² is not expressible by radicals, and neither is s0. This was also reported in #151.
   * **tetintet.** S5, as stated.

   The abstract and Section 9 could say this. Optionally, dodintet could be stated with its closed form (outside
   Lean, as now).
5. **Acknowledgements.** "The values s0 proved optimal here are those of the best known configurations recorded in
   the catalogue." Strictly, the catalogue's packings are 10⁻⁸ to 7·10⁻⁸ above the proved values in twelve cases,
   because their coordinates are rounded. This includes cubindod, whose record has s_tight 0.915543919 against
   s0 = 0.9155438532. The attributions themselves match the catalogue.

### 3.4 Consistency with the catalogue

No catalogue packing beats any of the 19 values (table in `review/150/independent_results.json`).

* Every certified container s_full is above the proved value, by 6·10⁻⁸ to 3·10⁻⁷ relative.
* The touching limits s_tight are 10⁻¹⁵ to 7·10⁻⁸ above it. In three cases (cubinoct, icoinico, octinoct) the stored
  s_tight is below by less than 3.2·10⁻¹³, which is its rounding to 12 decimals.
* Every closed form conjectured in the catalogue for the 13 equals the proved value.
* The paper also proves the four n = 2 records that `docs/OPTIMALITY.md` still lists without a proof: octinoct,
  icoinico, dodindod and cubindod.

## 4. What this review does not establish

* **The six equalities rest on the Python checkers.** I ran them, read the acceptance logic of one case (cubindod)
  and the premise checks, and confirmed the polynomial facts independently. I did not re-implement the far and local
  certificate checks of the number fields. As the paper says, this part has no formal proof.
* **Lean itself is trusted:** Lean, Mathlib and the kernel. So is the match between `Formal/Spec.lean` and
  Definition 2.1, which is argued by reading (I agree with it).
* **The D44 far segments were checked through a different proof of the same lemmas** (2.1). The submitted proofs of
  those lemmas need about 22 GB to evaluate, and were not run to completion here.

## 5. Recommendation

**Accept after minor revisions** (3.3, items 1–3). The Lean build confirms the nineteen main theorems with only the
standard axioms. Items 4 and 5 of 3.3 and the chunked far-segment proofs of 2.1 are suggestions.

For the revision, as agreed with the author on #150:
* A Lean proof of the dodintet equality would be welcome. It is not a condition of acceptance, and can come in a later
  release of the certificates.
* If the revision adds Lean files, the editor builds the new modules on top of this build. If the Lean files do not
  change, nothing more needs to be built.
