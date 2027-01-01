# The Steinitz Constant of the Real Cube Has Order √d

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25579107
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25752226 (v2.0.1, 24 December 2026 (expanded 25 December 2026))
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/sharp-steinitz-constant-real-cube

## Mathematical Scope Summary

Self-contained Lean 4 specification and verified proof development showing the real-cube Steinitz constant S(l_infty^d) has order sqrt(d) (Theorem 1 uniform tracking <= C sqrt(d), Corollary 2 sharp constant bounds, and Section 3 Sylvester-Hadamard lower witnesses), Theorem 10 simultaneous cyclic-interval orderings (for arbitrary n with |L| <= exp(gamma d) and all subset sizes for n <= exp(gamma d)), Theorem 11 real-cube subset thresholds tau(d) and D({-1, 1}^d) - 1 <= tau(d), an explicit 1/64 Alon-Vu sign-kernel estimate for d >= 2, and Corollary 12 integer-box subadditivity counterexamples above floor((c sqrt(d))^d). Full proofs reside in `SharpSteinitz/` and `SharpSteinitzSolution.lean`.

## Structure

- `SharpSteinitz/` and `SharpSteinitz.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `SharpSteinitzChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `SharpSteinitzChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `SharpSteinitzSolution.lean`: solution module re-exporting `SharpSteinitz.Complete`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (17)

- `SharpSteinitz.thm_tracking`: Theorem 1: uniform tracking error <= C sqrt(d) across all closed intervals and cube families.
- `SharpSteinitz.tracking_supremum`: Pointwise supremum formulation of Theorem 1 (`supTrackingErr v t <= C sqrt(d)`).
- `SharpSteinitz.sharp_all_lengths`: Corollary 2: zero-sum supremum between c sqrt(d) and C sqrt(d), plus 2C sqrt(d) arbitrary-total bound.
- `SharpSteinitz.cor_sharp_constant`: Corollary 2 variant restricting positive-length zero-sum supremum with explicit lower/upper bounds.
- `SharpSteinitz.cor_sharp_orders`: Corollary 2 existential zero-sum and arbitrary-total permutation ordering formulations.
- `SharpSteinitz.cube_lower_witness`: Section 3: explicit zero-sum cube family with universal prefix norm >= sqrt(d+1)/(2 sqrt(2)).
- `SharpSteinitz.thm_lower_bound`: Section 3 equivalent finite-maximum form `sqrt(d+1)/(2 sqrt(2)) <= steinitzMin v`.
- `SharpSteinitz.lem_game_affine`: Lemma 3: compact convex minimax chord-affine duality bound up to R + delta.
- `SharpSteinitz.prop_local`: Proposition 5: single-vector local approximation (`1 <= N`, `s <= 2 b^6 d`, log cap, countable rows).
- `SharpSteinitz.lem_assign`: Lemma 6: finite-grid mark assignment (`1/(150000 n)` spacing, avoided set F, `10^-6` budget, `30004 p^12`).
- `SharpSteinitz.lem_support_sublist`: Lemma 7: arbitrary injection sublisting keeping `-3/4` scales and `10^-9` weighted 24th-power budget.
- `SharpSteinitz.lem_extract`: Lemma 8: `Nonempty ExtractionResult` yielding `Y = X R` and rank/squared bounds.
- `SharpSteinitz.prop_prior_uniform`: Proposition 9: full-grid prior inductive realization (`2q <= b^6 d`, `Q = 2 + q`, `C_0 = 10^9`).
- `SharpSteinitz.thm_intervals`: Theorem 10: cyclic-interval orderings, `|L| <= exp(gamma d)` obstructions, all-sizes `n <= exp(gamma d)`, and eta-K bound.
- `SharpSteinitz.thm_box`: Theorem 11: attainment of real-cube `boxTau d` in `[(c sqrt(d))^d, (C sqrt(d))^d]` and `signDavenport d - 1 <= boxTau d`.
- `SharpSteinitz.sign_kernel_ratio_explicit`: Explicit `1/64` Alon-Vu Prop. 3.4.3 sign-matrix rational kernel ratio for all `d >= 2`.
- `SharpSteinitz.cor_arity`: Corollary 12: integer-box counterexamples passing all tests through `floor((c sqrt(d))^d)` while failing a longer sum-r test.

## Alignment & Exclusions

The 17 targets above represent 11 of 12 numbered manuscript results (plus variants and supporting estimates). Lemma 4 (differentiability, gradient, second-order remainder, and coordinate-law-change bounds), unnumbered consequences (midpoint converse, fixed-length/arbitrary-total cyclic profiles, sign-only comparisons, and integer sufficiency through tau(d)), and full proof terms reside in `SharpSteinitz/` and `SharpSteinitzSolution.lean` (`Lean 4.35.0`, pinned `mathlib4`). Notice that MIT applies to this code branch while Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/) covers the companion Zenodo manuscript and bundled `main.tex`.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion Zenodo manuscript and bundled upstream `main.tex` remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
