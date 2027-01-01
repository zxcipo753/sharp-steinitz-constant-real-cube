module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# SharpSteinitz.SpecDefs

Pure Mathlib-only specification definitions for *The Steinitz Constant of the Real Cube Has Order
$\sqrt{d}$* (`v2.0.0`, Zenodo `10.5281/zenodo.25634340`, `hexagon:2612.07577v2`).

**Pure-Specification Firewall**: This module imports ONLY Mathlib (`0` project imports) and
contains `0` `theorem`/`lemma` declarations.
-/

namespace SharpSteinitz.SpecDefs

open scoped BigOperators

/-- The fixed-length real-cube Steinitz constant `S_d(n)` (§15, remark after Theorem 10):
supremum over zero-sum cube families of length `n` in `[-1, 1]^d`. -/
noncomputable def fixedLengthSteinitzConst (d n : ℕ) : ℝ :=
  ⨆ v : {v : Fin n → Fin d → ℝ //
      (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0)},
    Finset.univ.inf' ⟨Equiv.refl _, Finset.mem_univ _⟩
      (fun π : Equiv.Perm (Fin n) =>
        Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
          (fun k : Fin (n + 1) =>
            ‖∑ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖))

/-- The interval profile `F_d(s) = min {s, √(s log(e d / s))}` for `s > 0` and `F_d(0) = 0`
(§15, Theorem 10). -/
noncomputable def intervalProfile (d s : ℕ) : ℝ :=
  if s = 0 then 0
  else min (s : ℝ) (Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))))

/-- Property defining `τ(d)` (§16, Theorem 11): every list of `n ≥ 2` vectors in `[-1, 1]^d`
with total in `[-1, 1]^d` admits a subset of between `2` and `l` indices with sum in `[-1, 1]^d`. -/
def boxSubsetProp (d l : ℕ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ v : Fin n → Fin d → ℝ,
    (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ i, (∑ j, v j) i ∈ Set.Icc (-1 : ℝ) 1) →
    ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ l ∧
      ∀ i, (∑ j ∈ S, v j) i ∈ Set.Icc (-1 : ℝ) 1

/-- The box-subset parameter `τ(d)` (§16, Theorem 11): least `l` satisfying `boxSubsetProp d l`. -/
noncomputable def boxTau (d : ℕ) : ℕ :=
  sInf {l : ℕ | boxSubsetProp d l}

/-- Existence of a minimal nonempty zero-sum list of `t` sign vectors in `{-1, 1}^d`
with no nonempty proper zero-sum sublist (§16, Theorem 11). -/
def IsMinimalZeroSumSignLen (d t : ℕ) : Prop :=
  1 ≤ t ∧ ∃ u : Fin t → Fin d → ℝ,
    (∀ j i, u j i = 1 ∨ u j i = -1) ∧
    (∑ j, u j = 0) ∧
    (∀ S : Finset (Fin t), S.Nonempty → S ≠ Finset.univ → ∑ j ∈ S, u j ≠ 0)

/-- The sign-cube Davenport constant `D({-1, 1}^d)` (§16, Theorem 11): maximum length of a
minimal nonempty zero-sum list of sign vectors in `{-1, 1}^d`. -/
noncomputable def signDavenport (d : ℕ) : ℕ :=
  sSup {t : ℕ | IsMinimalZeroSumSignLen d t}

/-- The integer box `I = [-N, N]^d ∩ ℤ^d` (§16.1, Corollary 12). -/
def IntBox (d N : ℕ) : Set (Fin d → ℤ) :=
  {x | ∀ i : Fin d, -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ)}

/-- A real function `f` on `ℤ^d` passes all subadditivity tests of lengths `1 ≤ k ≤ K` on
`IntBox d N` (with repetitions allowed, §16.1). -/
def PassesSubaddTests (d N K : ℕ) (f : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ K → ∀ x : Fin k → Fin d → ℤ,
    (∀ i, x i ∈ IntBox d N) → (∑ i, x i) ∈ IntBox d N →
    f (∑ i, x i) ≤ ∑ i, f (x i)

/-- A primitive nonnegative integral kernel relation `A w = 0` on `m` sign columns in `{-1, 1}^d`:
every integral relation `A z = 0` is an integer multiple of `w` (§16 & §16.1). -/
def IsPrimitiveNonnegSignRelation (d m : ℕ) (A : Fin d → Fin m → ℤ) (w : Fin m → ℕ) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = -1) ∧
  (∀ i, ∑ j : Fin m, A i j * (w j : ℤ) = 0) ∧
  (0 < ∑ j : Fin m, w j) ∧
  (∀ z : Fin m → ℤ, (∀ i, ∑ j : Fin m, A i j * z j = 0) →
    ∃ q : ℤ, ∀ j, z j = q * (w j : ℤ))

/-- Cited classical external theorem (Alon and Vũ, J. Combin. Theory Ser. A 79 (1997),
Proposition 3.4.3, as stated in `main.tex` §16): in every sufficiently large dimension `d`,
there is a `d`-by-`(d + 1)` sign matrix of rank `d` (unique 1-dimensional rational kernel
spanned by `u`) whose kernel vector has two nonzero coordinates with absolute ratio at least
`(c √d)^d`. -/
def AlonVuProp343 : Prop :=
  ∃ (c : ℝ) (d0 : ℕ), 0 < c ∧ 1 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
    ∃ (A : Fin d → Fin (d + 1) → ℤ) (u : Fin (d + 1) → ℚ),
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * u j = 0) ∧
      (∀ z : Fin (d + 1) → ℚ, (∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * z j = 0) →
        ∃ q : ℚ, ∀ j, z j = q * u j) ∧
      ∃ j₁ j₂ : Fin (d + 1), u j₂ ≠ 0 ∧
        (c * Real.sqrt (d : ℝ)) ^ d * |(u j₂ : ℝ)| ≤ |(u j₁ : ℝ)|

end SharpSteinitz.SpecDefs
