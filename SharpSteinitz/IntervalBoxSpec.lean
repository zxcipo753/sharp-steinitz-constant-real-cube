module

public import SharpSteinitz.SpecDefs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace SharpSteinitz.SpecGate

open scoped BigOperators

/-- Gate 05 (Theorem 10, Part 1, `eq:intervals`, §15): For every `d, n ≥ 1` and cube family
`v₁, ..., vₙ ∈ [-1, 1]^d` with mean `v̄`, one permutation `π` controls every cyclic interval of
length `k` (`0 ≤ k ≤ n`) within `C · F_d(min{k, n - k, d})`. -/
def cyclicIntervalsUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 1 ≤ d → (hn : 1 ≤ n) →
    ∀ v : Fin n → Fin d → ℝ, (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
      ∃ π : Equiv.Perm (Fin n), ∀ (start k : ℕ), k ≤ n →
        ‖∑ j : Fin k,
          (v (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩) -
            ((1 : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i))‖ ≤
          C * SpecDefs.intervalProfile d (min k (min (n - k) d))

/-- Gate 06 (Theorem 10, Part 2, §15): Simultaneous subset-sum lower bound for any prescribed
set `L ⊆ {1, ..., n - 1}` of cardinalities with `|L| ≤ exp(γ d)`, together with the specialization
to all `0 < k < n` when `n ≤ exp(γ d)`. -/
def cyclicIntervalsLower : Prop :=
  ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧
    (∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ L : Finset ℕ, (∀ k ∈ L, 1 ≤ k ∧ k < n) → (L.card : ℝ) ≤ Real.exp (γ * (d : ℝ)) →
        ∃ v : Fin n → Fin d → ℝ,
          (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
          ∀ k ∈ L, ∀ S : Finset (Fin n), S.card = k →
            c * SpecDefs.intervalProfile d (min k (min (n - k) d)) ≤ ‖∑ j ∈ S, v j‖) ∧
    (∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → (n : ℝ) ≤ Real.exp (γ * (d : ℝ)) →
      ∃ v : Fin n → Fin d → ℝ,
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∀ S : Finset (Fin n), S.card = k →
          c * SpecDefs.intervalProfile d (min k (min (n - k) d)) ≤ ‖∑ j ∈ S, v j‖)

/-- Gate 07 (Theorem 10, Part 3, §15): For any fixed `η > 0`, if a single zero-sum cube family
attains the `η · F_d(min{k, n - k, d})` lower bound at all sizes `0 < k < n`, then
`n ≤ exp(C_η d)`. -/
def cyclicIntervalsExpLimit : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 < Cη ∧
    ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ v : Fin n → Fin d → ℝ,
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) → (∑ j, v j = 0) →
        (∀ k : ℕ, 1 ≤ k → k < n → ∀ S : Finset (Fin n), S.card = k →
          η * SpecDefs.intervalProfile d (min k (min (n - k) d)) ≤ ‖∑ j ∈ S, v j‖) →
        (n : ℝ) ≤ Real.exp (Cη * (d : ℝ))

/-- Gate 08 (Remark after Theorem 10, §15): Exact order of the fixed-length Steinitz constant
`S_d(n) ≍ F_d(min{⌊n/2⌋, d})` for all `d ≥ 1, n ≥ 2`, and `S_d(1) = 0`. -/
def fixedLengthSteinitzOrder : Prop :=
  (∀ d : ℕ, 1 ≤ d → SpecDefs.fixedLengthSteinitzConst d 1 = 0) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d n : ℕ), 1 ≤ d → 2 ≤ n →
    c * SpecDefs.intervalProfile d (min (n / 2) d) ≤ SpecDefs.fixedLengthSteinitzConst d n ∧
    SpecDefs.fixedLengthSteinitzConst d n ≤ C * SpecDefs.intervalProfile d (min (n / 2) d)

/-- Gate 09 (Theorem 11, Parts 1 & 2, §16): Unconditional upper bound `τ(d) ≤ (C √d)^d`,
non-degenerate attainment of `τ(d)` and `D({-1, 1}^d)`, and exact comparison
`D({-1, 1}^d) - 1 ≤ τ(d)` for every `d ≥ 1`. -/
def boxUpperAndDavenport : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    SpecDefs.boxSubsetProp d (SpecDefs.boxTau d) ∧
    ((SpecDefs.boxTau d : ℝ) ≤ (C * Real.sqrt (d : ℝ)) ^ d)) ∧
  (∀ d : ℕ, 1 ≤ d →
    SpecDefs.IsMinimalZeroSumSignLen d (SpecDefs.signDavenport d) ∧
    (∀ t : ℕ, SpecDefs.IsMinimalZeroSumSignLen d t → t ≤ SpecDefs.signDavenport d) ∧
    SpecDefs.signDavenport d - 1 ≤ SpecDefs.boxTau d)

/-- Gate 10 (§16.1 & Corollary 12 unconditional engine):
(1) Subadditivity tests through length `τ(d)` suffice for validity on `IntBox d N`;
(2) Any primitive nonnegative sign relation of length `t ≥ 4` yields an explicit `(N, r, f)`
satisfying `f(r) = 1`, `f(-N e_j) = 0`, `f(x) + f(r - x) = 1` on `x, r - x ∈ I`, passing all
tests through length `t - 2` (with repetitions), yet failing on a list of length `t - 1`. -/
def subadditivitySufficiencyAndReduction : Prop :=
  (∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
    r ∈ SpecDefs.IntBox d N → f r = 1 →
    SpecDefs.PassesSubaddTests d N (SpecDefs.boxTau d) f →
    ∀ (m : ℕ) (x : Fin m → Fin d → ℤ), 1 ≤ m →
      (∀ i, x i ∈ SpecDefs.IntBox d N) → (∑ i, x i = r) →
      (1 : ℝ) ≤ ∑ i, f (x i)) ∧
  (∀ (d m : ℕ), 1 ≤ d → ∀ (A : Fin d → Fin m → ℤ) (w : Fin m → ℕ),
    SpecDefs.IsPrimitiveNonnegSignRelation d m A w →
    4 ≤ ∑ j : Fin m, w j →
    let t : ℕ := ∑ j : Fin m, w j
    ∃ (N : ℕ) (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
      1 ≤ N ∧ r ∈ SpecDefs.IntBox d N ∧ r ≠ 0 ∧ f r = 1 ∧
      (∀ j : Fin d, f (Pi.single j (-(N : ℤ))) = 0) ∧
      (∀ x : Fin d → ℤ, x ∈ SpecDefs.IntBox d N → r - x ∈ SpecDefs.IntBox d N →
        f x + f (r - x) = 1) ∧
      SpecDefs.PassesSubaddTests d N (t - 2) f ∧
      ∃ (L : ℕ) (x : Fin L → Fin d → ℤ),
        L = t - 1 ∧ (∀ i, x i ∈ SpecDefs.IntBox d N) ∧ (∑ i, x i = r) ∧
        (∑ i, f (x i)) < 1)

/-- Gate 11 (Theorem 11, numerical lower bound, §16 — exact reduction from cited Alon–Vũ
[AV, Proposition 3.4.3]): Given `AlonVuProp343`, `(c √d)^d ≤ τ(d)` for all `d ≥ 1`. -/
def boxLowerFromAlonVu : Prop :=
  SpecDefs.AlonVuProp343 →
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
      (c * Real.sqrt (d : ℝ)) ^ d ≤ (SpecDefs.boxTau d : ℝ)

/-- Gate 12 (Corollary 12, §16.1 — exact reduction from cited Alon–Vũ [AV, Proposition 3.4.3]):
Given `AlonVuProp343`, for all sufficiently large `d`, there exist `N, r, f` passing all
subadditivity tests through length `(c √d)^d` (with `f(-N e_j) = 0` and `f(x) + f(r - x) = 1`)
yet failing on a strictly longer list summing to `r`. -/
def corollaryArityFromAlonVu : Prop :=
  SpecDefs.AlonVuProp343 →
    ∃ (c : ℝ) (d0 : ℕ), 0 < c ∧ 1 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∃ (N : ℕ) (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
        1 ≤ N ∧ r ∈ SpecDefs.IntBox d N ∧ r ≠ 0 ∧ f r = 1 ∧
        (∀ j : Fin d, f (Pi.single j (-(N : ℤ))) = 0) ∧
        (∀ x : Fin d → ℤ, x ∈ SpecDefs.IntBox d N → r - x ∈ SpecDefs.IntBox d N →
          f x + f (r - x) = 1) ∧
        SpecDefs.PassesSubaddTests d N (Nat.floor ((c * Real.sqrt (d : ℝ)) ^ d)) f ∧
        ∃ (L : ℕ) (x : Fin L → Fin d → ℤ),
          Nat.floor ((c * Real.sqrt (d : ℝ)) ^ d) < L ∧
          (∀ i, x i ∈ SpecDefs.IntBox d N) ∧ (∑ i, x i = r) ∧
          (∑ i, f (x i)) < 1

end SharpSteinitz.SpecGate
