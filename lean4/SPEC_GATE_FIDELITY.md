# Matching the real-cube statements to Lean 4

The theorem labels refer to *The Steinitz Constant of the Real Cube Has Order √d*. Manuscript line numbers in parentheses refer to the source with SHA-256 `6ad0d739952b649e9326ea94cc2fb1e2dc09a64441fec94f7a870b7029332e21`. The expanded manuscript keeps the statements of Theorem 1 and Corollary 2. Theorems 10 and 11 and Corollary 12 on intervals, box subsums and subadditivity lie outside the recorded development.

## The four closed targets

Names below are relative to `SharpSteinitz`. The reference columns give line numbers in the recorded source and evidence. The proof terms have the indicated proposition types without additional hypotheses. The closing term for the lower bound is also used in the ordering statement.

| Proposition | Definition | Proof term | Typed consumer in `ReadbackCheck.lean` | Inventory / axioms / readback log |
|---|---|---|---:|---|
| `SpecGate.tracking` | SpecGate 13–18 | `thm_tracking`, TreeEstimates 1175–1176 | 4 | 2776 / 1583 / 2 |
| `SpecGate.sharpOrders` | SpecGate 29–36 | `cor_sharp_orders`, TreeEstimates 1179–1180 | 5 | 2775 / 865 / 3 |
| `SpecGate.sharpConstant` | PaperGates 24–32 | `cor_sharp_constant`, TreeEstimates 1183–1184 | 6 | 2782 / 864 / 4 |
| `SpecGate.lower` | SpecGate 21–26 | `cube_lower_witness`, CubePrior 16–23 | 7 | 1682 / 882 / 5 |

The three definitions in `SpecGate.lean` use only Mathlib imports. The separate bridge `PaperGates.lean` imports `Spec` and `SpecGate`. The equalities `tracking_rfl`, `lower_rfl` and `orders_rfl` identify the primitive expressions with the project's notation. The equality `constant_rfl` identifies the value of the real supremum with `steinitzConst`. The full proposition `sharpConstant` has its own direct type check. The archived JSON names only the other three proofs in `closed_proofs`.

### Theorem 1, equation (1) (66–77)

A single $C>0$ precedes all $d\ge1$, all $n\ge0$ and all $v:\mathrm{Fin}\ n\to(\mathrm{Fin}\ d\to\mathbb R)$ with entries in $[-1,1]$. The marks form an injective function with image in $(0,1)$, chosen before every real $s\in[0,1]$. Each term at a mark uses the weak comparison $t_j\le s$. The norm on the finite real function space is the maximum norm. Repetitions, nonzero totals and the empty list are allowed.

The pointwise inequality is equivalent to the displayed supremum bound by `SharpSteinitz.supTrackingErr_le_iff` in Spec 240–247, with boundedness proved at 224–238. For small dimensions MarkTests 112–127 invokes CubePrior 205–222 at a fixed dimension cap. The paper's Section 14 instead uses the simultaneous row bound at bounded dimension.

### Corollary 2 (definition 78–81, statement 83–88)

For each positive length the value is the maximum over prefixes $0\le k\le n$ minimized over permutations of indices, then maximized by taking the supremum over zero-sum cube inputs. The outer real supremum is over positive lengths. Adding the empty family would only add the value zero. `SpecGate.realCubeConstant` is defined at PaperGates 12–20. Both suprema are on nonempty bounded ranges, as justified by CubePrior 137–179 and Spec 945–983. Thus the upper and lower inequalities concern the actual supremum.

The contract for `sharpConstant` uses $c,C>0$ chosen before $d$. The same $C$ bounds the cube constant by $C\sqrt d$ and the proportional-prefix error for all $n\ge1$ and arbitrary totals by $2C\sqrt d$. The contract for `sharpOrders` includes the lower witness and gives the orders themselves, with one order before all prefix tests in each clause. The two clauses need not use the same permutation. The reductions are `tracking_implies_perm_zero_sum` and `perm_zero_sum_implies_arbitrary_total` in Spec 805 and 868.

### The lower bound in the proof of Corollary 2 (94–104)

Writing $P_\pi(k)=\sum_{j=1}^k v_{\pi(j)}$, the exported consequence is

$$
\forall d\ge1\quad \exists n\ge1\quad \exists v\in([-1,1]^d)^n\quad
\sum_jv_j=0\quad\land\quad
\forall\pi\ \exists k\le n\quad
\|P_\pi(k)\|_\infty\ge\frac{\sqrt{d+1}}{2\sqrt2}.
$$

The construction in `thm_lower_bound` (Spec 660–799) uses the deleted constant row, $n=m=2^{\lfloor\log_2(d+1)\rfloor}$ and $k=m/2$ for every permutation. The matrix and fixed prefix are features of that proof. The exported consequence quantifies the length existentially. It gives no prescribed-length lower bound. A length-one zero-sum input is identically zero.

## Supporting statements and proof differences

| Manuscript | Correspondence | Scope |
|---|---|---|
| Lemma 3 | Games 1335–1347, Feedback 112–125 | Nonempty finite test set and nonempty compact convex strategy set. For each tolerance one strategy handles all selected tests. The selection depends on the law alone. |
| Lemma 4 | Price 1814–1822, 2128–2132 | Both comparisons of drops use the same forward entropy. The tangent estimate allows the second vector to reach the lower endpoint. |
| Proposition 5 | LocalCost 3425–3435, LocalRep 6050–6094 | Single lifts have no rank cap. The list result retains its length and rank constraints, including the rank-zero convention. Choices precede the comparison law. |
| Lemmas 6 and 7 | Profiles 2863–2883, 3421–3441, 3570–3575 | A fixed assignment works for all times and rows of the chosen list. For a restriction one may choose the marks afresh using the original support bounds. |
| Lemma 8 | Extract 2049–2091 | Triangular block support, right inverse and annihilation identities, squared length bounds and total-rank inequality include blocks of rank zero. |
| Proposition 9 | Prior 7711–7746, 8215–8230, 8240–8276 | The uniform-grid result fixes the grid before the prior and profiles. The marks may depend on the prior. Representatives may depend on the comparison law. |

The exported statements do not require line-by-line identity of the intermediate estimates. For example, the formal strategy uses scalar boxes inside a Euclidean control ball and separates the entry and exit charges in the tree estimate. The final absolute bound survives these choices. The checks of specific numerical examples in the paper are separate.

## Evidence boundary

The [verification summary](VERIFICATION_SUMMARY.md) identifies the recorded run. The four stages and the additional fresh replay use two kernel implementations. A separate Python source scan checks lexical restrictions. The recorded theorem axiom union is exactly `{propext, Classical.choice, Quot.sound}`. The map relies on the existing proof records and typed readback. It does not report a new kernel run or an independent reconstruction of the raw export.
