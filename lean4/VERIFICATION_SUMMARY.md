# Lean 4 verification of the real-cube Steinitz bound

**The Steinitz Constant of the Real Cube Has Order √d**  
Qian Peng and Peiwei Wu

The recorded development establishes Theorem 1 and Corollary 2 without additional mathematical hypotheses. The expanded manuscript also contains Theorem 10 on cyclic intervals, Theorem 11 on box subsums and Corollary 12 on subadditivity tests. Their analytic proofs and finite examples are outside this development.

## Statements established

* **Tracking.** One absolute positive constant works for every integer $d\ge1$ and every finite indexed real cube family of length $n\ge0$, with arbitrary total. The distinct interior marks are chosen before all real times in $[0,1]$ are tested.
* **Ordering and the supremum.** For every $d,n\ge1$, one permutation works at all prefixes for the centered bound $2C\sqrt d$. For zero total the bound is $C\sqrt d$. The actual real cube constant satisfies $c\sqrt d\le S(\ell_\infty^d)\le C\sqrt d$.
* **Lower witness.** For each $d\ge1$ there exists a positive length and a zero-sum family bad for every permutation. The proof uses $m=2^{\lfloor\log_2(d+1)\rfloor}$ columns and the half-prefix $m/2$. The exported lower statement allows the prefix to depend on the permutation. It supplies a lower bound for a supremum over lengths. At length one the zero-sum value is zero.

The [statement map](SPEC_GATE_FIDELITY.md) distinguishes the exported propositions from the constructions used to prove them.

## Evidence and scope

The archived run records four successful stages, using **two kernel implementations**, Lean 4 and Rust Nanoda. There is an additional fresh Lean replay.

| Recorded stage | Operation |
|---|---|
| K1 | Cold project build using Lean 4 and the specified dependency cache |
| K2 | Lean export replay using `leanchecker` |
| K3 | Lean export replay using the hardened `leanchecker-paranoid` |
| K4 | Rust Nanoda export check using `nanoda_bin` |
| Fresh | Lean replay of the imported environment into an empty environment |

K1, K2 and K3 share Lean's kernel. The hardened checker changes the runtime safeguards. A separate Python source scan in `check_lean.py` checks lexical restrictions after handling comments and literals. The replay checks elaborated declarations. The source scan, the declaration inventory and the axiom analysis answer different questions.

The recorded axiom union for the 1,635 distinct theorem names is exactly `{propext, Classical.choice, Quot.sound}`. The four public proof terms are among the inventoried theorem roots. The original JSON field `closed_proofs` lists three of them. The fourth, `SharpSteinitz.cor_sharp_constant`, has its own typed assignment in `ReadbackCheck.lean` (line 6), inventory entry (line 2782), axiom entry (line 864) and readback output (line 4). The three-key completion flag alone does not establish that assignment.

## Identification of the recorded run

| Input or record | Identity |
|---|---|
| Manuscript used for the original statement comparison | SHA-256 `6ad0d739952b649e9326ea94cc2fb1e2dc09a64441fec94f7a870b7029332e21` |
| Lean | `leanprover/lean4:v4.35.0`, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Toolchain file | SHA-256 `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| Recorded report `4k_replay_report.json` | SHA-256 `d0aba54d9c3a47e096f5428c222f400d463f66b0528efd140ac06d9062682282` |
| Export digest as recorded | SHA-256 `585e55b456ebb81d2b15190ae0cd6612133d8ff8cfe6e9edb3f09d653d20e5ab` |

These are results of the recorded run and the accompanying fidelity audit. This documentation update does not report a new compilation or replay. The summary and toolchain pin alone do not constitute a replay archive. A reproducibility package also needs the project sources, dependency pins, harness and matching evidence, including the standalone readback for the fourth target. The raw export is required to check its digest independently.

The bounded-dimension branch is in `MarkTests.lean` lines 112–127, using `CubePrior.lean` lines 205–222. The analytic proof in Section 14 uses a row bound instead. The resulting tracking statements agree.
