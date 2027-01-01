module

public import SharpSteinitz.Spec
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Section 2.2: Dyadic Nodes, Periodic Hat Interpolation, and Conditional Laws

Formalizes Section 2.2 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- Periodic fractional part `circFrac t = t - ⌊t⌋ ∈ [0, 1)` and circular distance `circDist x y`.
- Dyadic spacings encoded by `DyadicScale`: `zero` (`h = 0`, identity `I_0`) or `pow j`
  (`h = 2^{-j}`, `j ≥ 0`, with `j = 0` corresponding to `h = 1`).
- Periodic hat weights `hatWeight s t : Fin (gridSize s) → ℝ` and periodic linear interpolation
  `hatInterp s f t`.
- Exact composition law (`eq_hats`, Equation (4)): `I_h (I_{h'} f) = I_{max(h, h')} f`.
- Backwards Markov sampling kernel on finite grids, conditional law martingale property along
  increasing histories and nonincreasing spacings (including stopping times).
- Nodal minimization (`eq_node`, Equation (5)):
  `min_{|c|_2 ≤ P} ∑_ω ρ_ω ⟨m(μ_ω), A c(J_h(ω))⟩ = -P ∑_node P(node) |A^T m(ν_node)|_2`.
- Weight-`≥ 1/3` nearest-node lemma on intervals of length `≤ h / 6` (and weight `1` at `h = 1`).
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Part 1: Circle `[0, 1)` and Dyadic Scales -/

/-- Periodic fractional part `t - ⌊t⌋ ∈ [0, 1)`. -/
noncomputable def circFrac (t : ℝ) : ℝ := Int.fract t

lemma circFrac_nonneg (t : ℝ) : 0 ≤ circFrac t := Int.fract_nonneg t
lemma circFrac_lt_one (t : ℝ) : circFrac t < 1 := Int.fract_lt_one t

/-- Circular distance on `ℝ / ℤ`: `min(fract(x - y), 1 - fract(x - y))`. -/
noncomputable def circDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

lemma circDist_nonneg (x y : ℝ) : 0 ≤ circDist x y := by
  unfold circDist
  exact le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (x - y)])

lemma circDist_le_half (x y : ℝ) : circDist x y ≤ 1 / 2 := by
  unfold circDist
  by_cases h : Int.fract (x - y) ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma circDist_le_abs (x y : ℝ) : circDist x y ≤ |x - y| := by
  unfold circDist
  by_cases hlt : |x - y| ≥ 1 / 2
  · exact (circDist_le_half x y).trans hlt
  · push Not at hlt
    rw [abs_lt] at hlt
    by_cases hnn : 0 ≤ x - y
    · have hfl : ⌊x - y⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : Int.fract (x - y) = x - y := by simp [Int.fract, hfl]
      calc min (Int.fract (x - y)) (1 - Int.fract (x - y))
          ≤ Int.fract (x - y) := min_le_left _ _
        _ = x - y := hfr
        _ ≤ |x - y| := le_abs_self _
    · have hfl : ⌊x - y⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr : Int.fract (x - y) = x - y + 1 := by simp [Int.fract, hfl]
      calc min (Int.fract (x - y)) (1 - Int.fract (x - y))
          ≤ 1 - Int.fract (x - y) := min_le_right _ _
        _ = -(x - y) := by linarith
        _ ≤ |x - y| := neg_le_abs _

lemma circDist_symm (x y : ℝ) : circDist x y = circDist y x := by
  unfold circDist
  by_cases hz : Int.fract (x - y) = 0
  · have hint : ∃ k : ℤ, x - y = k := ⟨⌊x - y⌋, by linarith [Int.fract_add_floor (x - y)]⟩
    rcases hint with ⟨k, hk⟩
    have hyx : y - x = (-k : ℤ) := by push_cast; linarith
    have hz' : Int.fract (y - x) = 0 := by rw [hyx, Int.fract_intCast]
    rw [hz, hz']
  · have hsum : Int.fract (x - y) + Int.fract (y - x) = 1 := by
      have hneg : y - x = -(x - y) := by ring
      rw [hneg, Int.fract_neg hz]
      ring
    rw [show Int.fract (y - x) = 1 - Int.fract (x - y) by linarith,
      show 1 - (1 - Int.fract (x - y)) = Int.fract (x - y) by ring, min_comm]

lemma circDist_add_int (x y : ℝ) (k : ℤ) : circDist (x + k) y = circDist x y := by
  unfold circDist
  have : x + (k : ℝ) - y = (x - y) + (k : ℝ) := by ring
  rw [this, Int.fract_add_intCast]

/-- Dyadic scale `h`: either `h = 0` (`zero`, exact identity) or `h = 2^{-j}` (`dyadic j`, `j ≥ 0`). -/
inductive DyadicScale : Type
  | zero : DyadicScale
  | dyadic (j : ℕ) : DyadicScale
  deriving DecidableEq, Repr

/-- Real spacing value `h ∈ {0} ∪ {2^{-j} : j ≥ 0}`. -/
noncomputable def DyadicScale.spacing : DyadicScale → ℝ
  | .zero => 0
  | .dyadic j => (2 : ℝ) ^ (-(j : ℤ))

/-- Coarser of two dyadic scales `max(h, h')`. -/
def DyadicScale.coarser : DyadicScale → DyadicScale → DyadicScale
  | .zero, s => s
  | s, .zero => s
  | .dyadic j₁, .dyadic j₂ => .dyadic (min j₁ j₂)

lemma DyadicScale.spacing_coarser (s₁ s₂ : DyadicScale) :
    (s₁.coarser s₂).spacing = max s₁.spacing s₂.spacing := by
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero => simp [coarser, spacing]
    | dyadic j₂ =>
      simp only [coarser, spacing]
      exact (max_eq_right (by positivity)).symm
  | dyadic j₁ =>
    cases s₂ with
    | zero =>
      simp only [coarser, spacing]
      exact (max_eq_left (by positivity)).symm
    | dyadic j₂ =>
      simp only [coarser, spacing]
      by_cases h : j₁ ≤ j₂
      · rw [min_eq_left h]
        have hle : (2 : ℝ) ^ (-(j₂ : ℤ)) ≤ (2 : ℝ) ^ (-(j₁ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact (max_eq_left hle).symm
      · rw [min_eq_right (by omega)]
        have hle : (2 : ℝ) ^ (-(j₁ : ℤ)) ≤ (2 : ℝ) ^ (-(j₂ : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact (max_eq_right hle).symm

/-! ### Part 2: Periodic Linear Hat Interpolation `I_h` and Composition Law (Eq. (4)) -/

/-- The `k`-th grid node of the dyadic mesh of spacing `2^{-j}` (`k : Fin (2^j)`). -/
noncomputable def dyadicNode (j : ℕ) (k : Fin (2 ^ j)) : ℝ :=
  (k.1 : ℝ) / (2 ^ j : ℝ)

/-- Left grid index of `t` on mesh `2^{-j}`, in `Fin (2^j)`. -/
noncomputable def leftCellIdx (j : ℕ) (t : ℝ) : Fin (2 ^ j) :=
  let m : ℕ := 2 ^ j
  let u : ℝ := Int.fract t * (m : ℝ)
  ⟨Int.toNat ⌊u⌋, by
    have hm : 0 < m := pow_pos (by decide) j
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hu_nn : 0 ≤ u := mul_nonneg (Int.fract_nonneg t) hm_r.le
    have hu_lt : u < (m : ℝ) := by
      have := Int.fract_lt_one t
      nlinarith
    have hfl_nn : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu_nn
    have hfl_lt : ⌊u⌋ < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
    omega⟩

/-- Fractional position `θ ∈ [0, 1)` of `t` inside its `2^{-j}` cell. -/
noncomputable def cellFrac (j : ℕ) (t : ℝ) : ℝ :=
  Int.fract (Int.fract t * ((2 ^ j : ℕ) : ℝ))

lemma cellFrac_nonneg (j : ℕ) (t : ℝ) : 0 ≤ cellFrac j t := Int.fract_nonneg _
lemma cellFrac_lt_one (j : ℕ) (t : ℝ) : cellFrac j t < 1 := Int.fract_lt_one _

/-- Right grid index `(k + 1) mod 2^j` of `t` on mesh `2^{-j}`. -/
noncomputable def rightCellIdx (j : ℕ) (t : ℝ) : Fin (2 ^ j) :=
  let k := leftCellIdx j t
  ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩

/-- Periodic hat transition probability from `t ∈ ℝ` to node `k : Fin (2^j)` at spacing `2^{-j}`:
`(1 - θ)` at left node + `θ` at right node (combining into `1` when `j = 0`, where left = right = `0`). -/
noncomputable def hatWeight (j : ℕ) (t : ℝ) (k : Fin (2 ^ j)) : ℝ :=
  (if k = leftCellIdx j t then 1 - cellFrac j t else 0) +
  (if k = rightCellIdx j t then cellFrac j t else 0)

lemma hatWeight_nonneg (j : ℕ) (t : ℝ) (k : Fin (2 ^ j)) : 0 ≤ hatWeight j t k := by
  unfold hatWeight
  have h1 : 0 ≤ 1 - cellFrac j t := by linarith [cellFrac_lt_one j t]
  have h2 : 0 ≤ cellFrac j t := cellFrac_nonneg j t
  split_ifs <;> linarith

lemma hatWeight_sum_one (j : ℕ) (t : ℝ) : ∑ k : Fin (2 ^ j), hatWeight j t k = 1 := by
  unfold hatWeight
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma hatWeight_isProbVec (j : ℕ) (t : ℝ) : IsProbVec (hatWeight j t) :=
  ⟨hatWeight_nonneg j t, hatWeight_sum_one j t⟩

/-- Periodic linear interpolation operator `I_{2^{-j}}` acting on functions `f : ℝ → E`. -/
noncomputable def hatInterpDyadic {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  ∑ k : Fin (2 ^ j), hatWeight j t k • f (dyadicNode j k)

/-- General periodic linear interpolation operator `I_s` for any `DyadicScale s`. -/
noncomputable def hatInterp {E : Type*} [AddCommGroup E] [Module ℝ E] :
    DyadicScale → (ℝ → E) → (ℝ → E)
  | .zero, f => f
  | .dyadic j, f => hatInterpDyadic j f

lemma hatInterpDyadic_eq_cell {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (f : ℝ → E) (t : ℝ) :
    hatInterpDyadic j f t =
      (1 - cellFrac j t) • f (dyadicNode j (leftCellIdx j t)) +
      (cellFrac j t) • f (dyadicNode j (rightCellIdx j t)) := by
  unfold hatInterpDyadic hatWeight
  simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma hatInterpDyadic_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (t : ℝ) :
    hatInterpDyadic 0 f t = f 0 := by
  rw [hatInterpDyadic_eq_cell]
  have h0 : ∀ k : Fin (2 ^ 0), dyadicNode 0 k = 0 := fun k => by
    have hk : k.1 = 0 := by have := k.2; simp at this; omega
    simp [dyadicNode]
  rw [h0, h0, ← add_smul]
  norm_num

lemma hatInterpDyadic_at_node {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (f : ℝ → E) (k : Fin (2 ^ j)) :
    hatInterpDyadic j f (dyadicNode j k) = f (dyadicNode j k) := by
  rw [hatInterpDyadic_eq_cell]
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hk_lt : (k.1 : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast k.2
  have hfr : Int.fract (dyadicNode j k) = dyadicNode j k := by
    apply Int.fract_eq_self.mpr
    exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hk_lt⟩
  have hmul : Int.fract (dyadicNode j k) * ((2 ^ j : ℕ) : ℝ) = (k.1 : ℝ) := by
    rw [hfr, dyadicNode]; push_cast; field_simp
  have hcf : cellFrac j (dyadicNode j k) = 0 := by
    unfold cellFrac; rw [hmul]; exact Int.fract_natCast k.1
  have hl : leftCellIdx j (dyadicNode j k) = k := by
    ext; dsimp only [leftCellIdx]; rw [hmul, Int.floor_natCast]; simp
  rw [hcf, hl]; simp

/-- Exact composition law `I_h ∘ I_{h'} = I_{max(h, h')}` (Section 2.2, Equation (4)). -/
theorem eq_hats {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₁ s₂ : DyadicScale) (f : ℝ → E) (t : ℝ) :
    hatInterp s₁ (hatInterp s₂ f) t = hatInterp (s₁.coarser s₂) f t := by
  cases s₁ with
  | zero => simp [hatInterp, DyadicScale.coarser]
  | dyadic j₁ =>
    cases s₂ with
    | zero => simp [hatInterp, DyadicScale.coarser]
    | dyadic j₂ =>
      simp only [hatInterp, DyadicScale.coarser]
      by_cases h : j₁ ≤ j₂
      · -- Coarser outer `j₁`, finer inner `j₂`: every `j₁`-node is already a `j₂`-node!
        rw [min_eq_left h]
        change ∑ k : Fin (2 ^ j₁), hatWeight j₁ t k • hatInterpDyadic j₂ f (dyadicNode j₁ k) =
          ∑ k : Fin (2 ^ j₁), hatWeight j₁ t k • f (dyadicNode j₁ k)
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        let k' : Fin (2 ^ j₂) := ⟨k.1 * 2 ^ (j₂ - j₁), by
          have hk := k.2
          have hpow : 2 ^ j₁ * 2 ^ (j₂ - j₁) = 2 ^ j₂ := by
            rw [← pow_add, Nat.add_sub_of_le h]
          nlinarith [pow_pos (by decide : 0 < 2) (j₂ - j₁)]⟩
        have hnode : dyadicNode j₁ k = dyadicNode j₂ k' := by
          dsimp only [dyadicNode, k']
          have hpow : ((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ (j₂ - j₁) : ℕ) : ℝ) = ((2 ^ j₂ : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ^ j₁ * 2 ^ (j₂ - j₁) = 2 ^ j₂ by
              rw [← pow_add, Nat.add_sub_of_le h])
          push_cast
          have h1 : (2 : ℝ) ^ j₁ ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ j₂ ≠ 0 := by positivity
          rw [div_eq_div_iff h1 h2]
          have hpow' : (2 : ℝ) ^ j₁ * (2 : ℝ) ^ (j₂ - j₁) = (2 : ℝ) ^ j₂ := by
            simpa using hpow
          nlinarith
        rw [hnode, hatInterpDyadic_at_node]
      · -- Finer outer `j₁`, coarser inner `j₂`: `I_{j₂} f` is already affine on every `j₁`-cell!
        have hle : j₂ ≤ j₁ := by omega
        rw [min_eq_right hle]
        let q : ℕ := 2 ^ (j₁ - j₂)
        have hq_pos : 0 < q := pow_pos (by decide) _
        have hpow : 2 ^ j₂ * q = 2 ^ j₁ := by
          dsimp only [q]; rw [← pow_add, Nat.add_sub_of_le hle]
        let k₁ := leftCellIdx j₁ t
        let k₂ := leftCellIdx j₂ t
        let r₁ := rightCellIdx j₁ t
        let r₂ := rightCellIdx j₂ t
        let θ₁ := cellFrac j₁ t
        let θ₂ := cellFrac j₂ t
        have hm₁ : (0 : ℝ) < (2 ^ j₁ : ℝ) := by positivity
        have hm₂ : (0 : ℝ) < (2 ^ j₂ : ℝ) := by positivity
        have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        have hpow_r : (2 ^ j₂ : ℝ) * (q : ℝ) = (2 ^ j₁ : ℝ) := by exact_mod_cast hpow
        -- `k₁.1 = k₂.1 * q + rem` with `rem < q`.
        have hk₁_eq : (k₁.1 : ℝ) + θ₁ = Int.fract t * (2 ^ j₁ : ℝ) := by
          dsimp only [k₁, θ₁, leftCellIdx, cellFrac]
          have hu_nn : 0 ≤ Int.fract t * ((2 ^ j₁ : ℕ) : ℝ) :=
            mul_nonneg (Int.fract_nonneg t) (by positivity)
          have hcast : ((Int.toNat ⌊Int.fract t * ((2 ^ j₁ : ℕ) : ℝ)⌋ : ℕ) : ℝ) =
              (⌊Int.fract t * ((2 ^ j₁ : ℕ) : ℝ)⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
          rw [hcast]
          have := Int.fract_add_floor (Int.fract t * ((2 ^ j₁ : ℕ) : ℝ))
          push_cast at this ⊢; linarith
        have hk₂_eq : (k₂.1 : ℝ) + θ₂ = Int.fract t * (2 ^ j₂ : ℝ) := by
          dsimp only [k₂, θ₂, leftCellIdx, cellFrac]
          have hu_nn : 0 ≤ Int.fract t * ((2 ^ j₂ : ℕ) : ℝ) :=
            mul_nonneg (Int.fract_nonneg t) (by positivity)
          have hcast : ((Int.toNat ⌊Int.fract t * ((2 ^ j₂ : ℕ) : ℝ)⌋ : ℕ) : ℝ) =
              (⌊Int.fract t * ((2 ^ j₂ : ℕ) : ℝ)⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
          rw [hcast]
          have := Int.fract_add_floor (Int.fract t * ((2 ^ j₂ : ℕ) : ℝ))
          push_cast at this ⊢; linarith
        have hdiv_eq : k₁.1 / q = k₂.1 := by
          have h1 : (k₂.1 : ℝ) * (q : ℝ) ≤ (k₁.1 : ℝ) + θ₁ := by
            have := cellFrac_nonneg j₂ t
            nlinarith
          have h2 : (k₁.1 : ℝ) + θ₁ < ((k₂.1 + 1 : ℕ) : ℝ) * (q : ℝ) := by
            have := cellFrac_lt_one j₂ t
            push_cast; nlinarith
          have hθ₁_nn := cellFrac_nonneg j₁ t
          have hθ₁_lt := cellFrac_lt_one j₁ t
          have hlo : k₂.1 * q ≤ k₁.1 := by
            by_contra hlt
            have : k₁.1 + 1 ≤ k₂.1 * q := by omega
            have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) * (q : ℝ) := by exact_mod_cast this
            linarith
          have hhi : k₁.1 < (k₂.1 + 1) * q := by
            by_contra hge
            have : (k₂.1 + 1) * q ≤ k₁.1 := by omega
            have : ((k₂.1 + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast this
            linarith
          have hmod := Nat.div_add_mod k₁.1 q
          have hmlt := Nat.mod_lt k₁.1 hq_pos
          have hdiv_ge : k₂.1 ≤ k₁.1 / q := by
            by_contra hlt
            have hle' : k₁.1 / q + 1 ≤ k₂.1 := by omega
            have h1' : q * (k₁.1 / q + 1) ≤ q * k₂.1 := Nat.mul_le_mul_left q hle'
            nlinarith
          have hdiv_le : k₁.1 / q ≤ k₂.1 := by
            by_contra hgt
            have hge' : k₂.1 + 1 ≤ k₁.1 / q := by omega
            have h1' : q * (k₂.1 + 1) ≤ q * (k₁.1 / q) := Nat.mul_le_mul_left q hge'
            have h2' : q * (k₂.1 + 1) = (k₂.1 + 1) * q := mul_comm _ _
            omega
          omega
        let rem : ℕ := k₁.1 % q
        have hrem_lt : rem < q := Nat.mod_lt k₁.1 hq_pos
        have hk₁_decomp : k₁.1 = k₂.1 * q + rem := by
          have := Nat.div_add_mod k₁.1 q; rw [hdiv_eq] at this; dsimp only [rem]; linarith
        -- Evaluate `I_{j₂} f` at `dyadicNode j₁ k₁` and `dyadicNode j₁ r₁`.
        have hval_left :
            hatInterpDyadic j₂ f (dyadicNode j₁ k₁) =
              (1 - (rem : ℝ) / (q : ℝ)) • f (dyadicNode j₂ k₂) +
              ((rem : ℝ) / (q : ℝ)) • f (dyadicNode j₂ r₂) := by
          rw [hatInterpDyadic_eq_cell]
          have hfr : Int.fract (dyadicNode j₁ k₁) = dyadicNode j₁ k₁ :=
            Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm₁.le,
              (div_lt_one hm₁).mpr (by exact_mod_cast k₁.2)⟩
          have hprod : Int.fract (dyadicNode j₁ k₁) * ((2 ^ j₂ : ℕ) : ℝ) =
              (k₂.1 : ℝ) + (rem : ℝ) / (q : ℝ) := by
            rw [hfr, dyadicNode]
            have hk_r : (k₁.1 : ℝ) = (k₂.1 : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hk₁_decomp
            rw [hk_r, ← hpow_r]; push_cast; field_simp
          have hrem_frac_nn : 0 ≤ (rem : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_r.le
          have hrem_frac_lt : (rem : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_r).mpr (by exact_mod_cast hrem_lt)
          have hfl : ⌊Int.fract (dyadicNode j₁ k₁) * ((2 ^ j₂ : ℕ) : ℝ)⌋ = (k₂.1 : ℤ) := by
            rw [hprod]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hl_eq : leftCellIdx j₂ (dyadicNode j₁ k₁) = k₂ := by
            ext; dsimp only [leftCellIdx]; rw [hfl]; simp
          have hr_eq : rightCellIdx j₂ (dyadicNode j₁ k₁) = r₂ := by
            ext; dsimp only [rightCellIdx, r₂]; rw [hl_eq]
          have hcf_eq : cellFrac j₂ (dyadicNode j₁ k₁) = (rem : ℝ) / (q : ℝ) := by
            dsimp only [cellFrac]; rw [Int.fract, hfl, hprod]; push_cast; ring
          rw [hl_eq, hr_eq, hcf_eq]
        have hval_right :
            hatInterpDyadic j₂ f (dyadicNode j₁ r₁) =
              (1 - ((rem + 1 : ℕ) : ℝ) / (q : ℝ)) • f (dyadicNode j₂ k₂) +
              (((rem + 1 : ℕ) : ℝ) / (q : ℝ)) • f (dyadicNode j₂ r₂) := by
          by_cases htop : rem + 1 = q
          · -- `r₁` lands exactly on `dyadicNode j₂ r₂`!
            have hfrac1 : (((rem + 1 : ℕ) : ℝ) / (q : ℝ)) = 1 := by
              rw [htop, div_self (ne_of_gt hq_r)]
            rw [hfrac1, sub_self, zero_smul, zero_add, one_smul]
            have hr₁_node : dyadicNode j₁ r₁ = dyadicNode j₂ r₂ := by
              have hmod_eq : (k₁.1 + 1) % 2 ^ j₁ = ((k₂.1 + 1) % 2 ^ j₂) * q := by
                have h1 : k₁.1 + 1 = (k₂.1 + 1) * q := by nlinarith
                rw [h1, ← hpow, Nat.mul_mod_mul_right]
              dsimp only [dyadicNode, r₁, r₂, rightCellIdx]
              change (((k₁.1 + 1) % 2 ^ j₁ : ℕ) : ℝ) / (2 ^ j₁ : ℝ) =
                (((k₂.1 + 1) % 2 ^ j₂ : ℕ) : ℝ) / (2 ^ j₂ : ℝ)
              rw [hmod_eq, ← hpow_r]; push_cast; field_simp
            rw [hr₁_node, hatInterpDyadic_at_node]
          · -- `rem + 1 < q`, so `r₁` is inside the same `j₂`-cell!
            have hrem1_lt : rem + 1 < q := by omega
            have hr₁_val : r₁.1 = k₂.1 * q + (rem + 1) := by
              dsimp only [r₁, rightCellIdx]
              have hlt_m : k₁.1 + 1 < 2 ^ j₁ := by
                have hk2 := k₂.2
                nlinarith
              rw [Nat.mod_eq_of_lt hlt_m]
              omega
            rw [hatInterpDyadic_eq_cell]
            have hfr : Int.fract (dyadicNode j₁ r₁) = dyadicNode j₁ r₁ :=
              Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm₁.le,
                (div_lt_one hm₁).mpr (by exact_mod_cast r₁.2)⟩
            have hprod : Int.fract (dyadicNode j₁ r₁) * ((2 ^ j₂ : ℕ) : ℝ) =
                (k₂.1 : ℝ) + ((rem + 1 : ℕ) : ℝ) / (q : ℝ) := by
              rw [hfr, dyadicNode]
              have hr_r : (r₁.1 : ℝ) = (k₂.1 : ℝ) * (q : ℝ) + ((rem + 1 : ℕ) : ℝ) := by
                exact_mod_cast hr₁_val
              rw [hr_r, ← hpow_r]; push_cast; field_simp
            have hrem1_nn : 0 ≤ ((rem + 1 : ℕ) : ℝ) / (q : ℝ) := by positivity
            have hrem1_lt_r : ((rem + 1 : ℕ) : ℝ) / (q : ℝ) < 1 :=
              (div_lt_one hq_r).mpr (by exact_mod_cast hrem1_lt)
            have hfl : ⌊Int.fract (dyadicNode j₁ r₁) * ((2 ^ j₂ : ℕ) : ℝ)⌋ = (k₂.1 : ℤ) := by
              rw [hprod]
              refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
              · push_cast at hrem1_nn ⊢; linarith
              · push_cast at hrem1_lt_r ⊢; linarith
            have hl_eq : leftCellIdx j₂ (dyadicNode j₁ r₁) = k₂ := by
              ext; dsimp only [leftCellIdx]; rw [hfl]; simp
            have hr_eq : rightCellIdx j₂ (dyadicNode j₁ r₁) = r₂ := by
              ext; dsimp only [rightCellIdx, r₂]; rw [hl_eq]
            have hcf_eq : cellFrac j₂ (dyadicNode j₁ r₁) = ((rem + 1 : ℕ) : ℝ) / (q : ℝ) := by
              dsimp only [cellFrac]; rw [Int.fract, hfl, hprod]; push_cast; ring
            rw [hl_eq, hr_eq, hcf_eq]
        -- Combine linearly: `(1 - θ₁) * (rem / q) + θ₁ * ((rem + 1) / q) = θ₂`!
        have hθ₂_eq : θ₂ = ((rem : ℝ) + θ₁) / (q : ℝ) := by
          have hk_r : (k₁.1 : ℝ) = (k₂.1 : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hk₁_decomp
          have hmul : ((k₂.1 : ℝ) + θ₂) * (q : ℝ) = (k₁.1 : ℝ) + θ₁ := by
            rw [hk₁_eq, hk₂_eq, ← hpow_r]; ring
          rw [eq_div_iff (ne_of_gt hq_r)]
          linarith
        rw [hatInterpDyadic_eq_cell j₁ (hatInterpDyadic j₂ f)]
        dsimp only [k₁, r₁, k₂, r₂, θ₁, θ₂] at hval_left hval_right hθ₂_eq ⊢
        rw [hval_left, hval_right, hatInterpDyadic_eq_cell j₂ f,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hcomb1 :
            (1 - θ₁) * (1 - (rem : ℝ) / (q : ℝ)) + θ₁ * (1 - ((rem + 1 : ℕ) : ℝ) / (q : ℝ)) =
              1 - θ₂ := by
          dsimp only [θ₁, θ₂]; rw [hθ₂_eq]; push_cast; field_simp; ring
        have hcomb2 :
            (1 - θ₁) * ((rem : ℝ) / (q : ℝ)) + θ₁ * (((rem + 1 : ℕ) : ℝ) / (q : ℝ)) = θ₂ := by
          dsimp only [θ₁, θ₂]; rw [hθ₂_eq]; push_cast; field_simp; ring
        rw [add_add_add_comm, ← add_smul, ← add_smul, hcomb1, hcomb2]

/-! ### Part 3: Weight `≥ 1/3` Nearest-Node Lemma and Nodal Minimization (Eq. (5)) -/

/-- Every point `t` is within circular distance `2^{-j}` of both `leftCellIdx j t` and
`rightCellIdx j t` (in fact within `2^{-j}` of every node with positive `hatWeight`). -/
lemma circDist_le_spacing_of_hatWeight_pos (j : ℕ) (t : ℝ) (k : Fin (2 ^ j))
    (hpos : 0 < hatWeight j t k) :
    circDist t (dyadicNode j k) ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hsp : (2 : ℝ) ^ (-(j : ℤ)) = 1 / (2 ^ j : ℝ) := by rw [zpow_neg, zpow_natCast, one_div]
  rw [hsp]
  have hk_eq : ((leftCellIdx j t).1 : ℝ) + cellFrac j t = Int.fract t * (2 ^ j : ℝ) := by
    dsimp only [leftCellIdx, cellFrac]
    have hu_nn : 0 ≤ Int.fract t * ((2 ^ j : ℕ) : ℝ) :=
      mul_nonneg (Int.fract_nonneg t) (by positivity)
    have hcast : ((Int.toNat ⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℕ) : ℝ) =
        (⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
    rw [hcast]
    have := Int.fract_add_floor (Int.fract t * ((2 ^ j : ℕ) : ℝ))
    push_cast at this ⊢; linarith
  have hfl_shift : circDist t (dyadicNode j k) = circDist (Int.fract t) (dyadicNode j k) := by
    have h1 : t = Int.fract t + (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
    conv_lhs => rw [h1]
    exact circDist_add_int (Int.fract t) (dyadicNode j k) ⌊t⌋
  rw [hfl_shift]
  have hcases : k = leftCellIdx j t ∨ k = rightCellIdx j t := by
    by_contra hneither
    push Not at hneither
    simp [hatWeight, hneither.1, hneither.2] at hpos
  rcases hcases with rfl | rfl
  · refine (circDist_le_abs _ _).trans ?_
    have hdiff : Int.fract t - dyadicNode j (leftCellIdx j t) = cellFrac j t / (2 ^ j : ℝ) := by
      dsimp only [dyadicNode]; field_simp; linarith
    rw [hdiff, abs_of_nonneg (div_nonneg (cellFrac_nonneg j t) hm.le)]
    exact div_le_div_of_nonneg_right (cellFrac_lt_one j t).le hm.le
  · by_cases hwrap : (leftCellIdx j t).1 + 1 < 2 ^ j
    · refine (circDist_le_abs _ _).trans ?_
      have hr_val : (rightCellIdx j t).1 = (leftCellIdx j t).1 + 1 :=
        Nat.mod_eq_of_lt hwrap
      have hdiff : Int.fract t - dyadicNode j (rightCellIdx j t) =
          -(1 - cellFrac j t) / (2 ^ j : ℝ) := by
        dsimp only [dyadicNode]; rw [hr_val]; push_cast; field_simp; linarith
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith [cellFrac_lt_one j t]),
        abs_of_pos hm]
      exact div_le_div_of_nonneg_right (by linarith [cellFrac_nonneg j t]) hm.le
    · -- Wrap-around: `rightCellIdx j t = 0`, compare `Int.fract t` with `1 = 0 + 1`!
      have htop : (leftCellIdx j t).1 + 1 = 2 ^ j := by
        have := (leftCellIdx j t).2; omega
      have hr0 : dyadicNode j (rightCellIdx j t) = 0 := by
        dsimp only [dyadicNode, rightCellIdx]; rw [htop, Nat.mod_self]; simp
      rw [hr0]
      have hshift : circDist (Int.fract t) 0 = circDist (Int.fract t - 1) 0 := by
        have : Int.fract t = (Int.fract t - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [this]
        exact circDist_add_int _ 0 1
      rw [hshift]
      refine (circDist_le_abs _ _).trans ?_
      rw [sub_zero]
      have hdiff : Int.fract t - 1 = -(1 - cellFrac j t) / (2 ^ j : ℝ) := by
        have htop_r : ((leftCellIdx j t).1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast htop
        field_simp; linarith
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith [cellFrac_lt_one j t]),
        abs_of_pos hm]
      exact div_le_div_of_nonneg_right (by linarith [cellFrac_nonneg j t]) hm.le

/-- Nearest-node weight bound (Section 2.2):
if `u` is a mesh node of spacing `h = 2^{-j}` within circular distance `2h/3` of `t`, then
`hatWeight j t u ≥ 1/3` (and at `j = 0`, `hatWeight 0 t 0 = 1`). In particular, on any interval of
length `≤ h / 6`, the node nearest either endpoint or midpoint has weight `≥ 1/3` throughout! -/
theorem hatWeight_ge_one_third (j : ℕ) (t : ℝ) (k : Fin (2 ^ j))
    (hdist : circDist t (dyadicNode j k) ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) :
    (1 / 3 : ℝ) ≤ hatWeight j t k := by
  by_cases hj : j = 0
  · subst hj
    have hsum : hatWeight 0 t ⟨0, by norm_num⟩ = 1 := by
      have hs := hatWeight_sum_one 0 t
      have h1 : (∑ i : Fin (2 ^ 0), hatWeight 0 t i) = hatWeight 0 t ⟨0, by norm_num⟩ := by
        simp
      linarith
    have hk0 : k = ⟨0, by norm_num⟩ := Fin.ext (by have := k.2; simp at this; omega)
    rw [hk0, hsum]; norm_num
  · have hm_ge2 : 2 ≤ 2 ^ j := by
      have : 1 ≤ j := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) this
    have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hsp : (2 : ℝ) ^ (-(j : ℤ)) = 1 / (2 ^ j : ℝ) := by rw [zpow_neg, zpow_natCast, one_div]
    rw [hsp] at hdist
    -- Work with `x = Int.fract t ∈ [0, 1)` and `y = dyadicNode j k = k / 2^j ∈ [0, 1)`.
    have hfl_shift : circDist t (dyadicNode j k) = circDist (Int.fract t) (dyadicNode j k) := by
      have h1 : t = Int.fract t + (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
      conv_lhs => rw [h1]
      exact circDist_add_int (Int.fract t) (dyadicNode j k) ⌊t⌋
    rw [hfl_shift] at hdist
    let x := Int.fract t
    let y := dyadicNode j k
    let l := leftCellIdx j t
    let r := rightCellIdx j t
    let θ := cellFrac j t
    have hx_eq : x * (2 ^ j : ℝ) = (l.1 : ℝ) + θ := by
      dsimp only [x, l, θ, leftCellIdx, cellFrac]
      have hu_nn : 0 ≤ Int.fract t * ((2 ^ j : ℕ) : ℝ) :=
        mul_nonneg (Int.fract_nonneg t) (by positivity)
      have hcast : ((Int.toNat ⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℕ) : ℝ) =
          (⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
      rw [hcast]
      have := Int.fract_add_floor (Int.fract t * ((2 ^ j : ℕ) : ℝ))
      push_cast at this ⊢; linarith
    have hy_eq : y * (2 ^ j : ℝ) = (k.1 : ℝ) := by
      dsimp only [y, dyadicNode]; field_simp
    have hθ_nn : 0 ≤ θ := cellFrac_nonneg j t
    have hθ_lt : θ < 1 := cellFrac_lt_one j t
    -- Express `circDist x y` in units of `2^{-j}`: either `|x - y| ≤ 2 / (3 * 2^j)` or `1 - |x - y| ≤ 2 / (3 * 2^j)`.
    have hcirc_alt : |x - y| ≤ (2 / 3 : ℝ) * (1 / (2 ^ j : ℝ)) ∨
        1 - |x - y| ≤ (2 / 3 : ℝ) * (1 / (2 ^ j : ℝ)) := by
      have hx_nn : 0 ≤ x := Int.fract_nonneg t
      have hx_lt : x < 1 := Int.fract_lt_one t
      have hy_nn : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hm.le
      have hy_lt : y < 1 := (div_lt_one hm).mpr (by exact_mod_cast k.2)
      unfold circDist at hdist
      rcases min_le_iff.mp hdist with h1 | h2
      · by_cases hxy : y ≤ x
        · have hfr : Int.fract (x - y) = x - y :=
            Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          left; rw [abs_of_nonneg (by linarith)]; linarith
        · have hfl : ⌊x - y⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          have hfr : Int.fract (x - y) = x - y + 1 := by simp [Int.fract, hfl]
          right; rw [abs_of_neg (by linarith)]; linarith
      · by_cases hxy : y ≤ x
        · have hfr : Int.fract (x - y) = x - y :=
            Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          right; rw [abs_of_nonneg (by linarith)]; linarith
        · have hfl : ⌊x - y⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          have hfr : Int.fract (x - y) = x - y + 1 := by simp [Int.fract, hfl]
          left; rw [abs_of_neg (by linarith)]; linarith
    have hmul_dist : |(l.1 : ℝ) + θ - (k.1 : ℝ)| ≤ 2 / 3 ∨
        (2 ^ j : ℝ) - |(l.1 : ℝ) + θ - (k.1 : ℝ)| ≤ 2 / 3 := by
      rcases hcirc_alt with h1 | h2
      · left
        have h1' : |x - y| * (2 ^ j : ℝ) ≤ (2 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1 hm.le
          have hsimp : (2 / 3 : ℝ) * (1 / (2 ^ j : ℝ)) * (2 ^ j : ℝ) = 2 / 3 := by field_simp
          linarith
        have heq : |x - y| * (2 ^ j : ℝ) = |(l.1 : ℝ) + θ - (k.1 : ℝ)| := by
          rw [← abs_of_pos hm, ← abs_mul]; congr 1; linarith
        linarith
      · right
        have h2' : (1 - |x - y|) * (2 ^ j : ℝ) ≤ (2 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right h2 hm.le
          have hsimp : (2 / 3 : ℝ) * (1 / (2 ^ j : ℝ)) * (2 ^ j : ℝ) = 2 / 3 := by field_simp
          linarith
        have heq : |x - y| * (2 ^ j : ℝ) = |(l.1 : ℝ) + θ - (k.1 : ℝ)| := by
          rw [← abs_of_pos hm, ← abs_mul]; congr 1; linarith
        linarith
    have hl_ne_r : l ≠ r := by
      intro heq
      have hv : l.1 = (l.1 + 1) % 2 ^ j := congrArg Fin.val heq
      by_cases hw : l.1 + 1 < 2 ^ j
      · rw [Nat.mod_eq_of_lt hw] at hv; omega
      · have htop : l.1 + 1 = 2 ^ j := by have := l.2; omega
        rw [htop, Nat.mod_self] at hv; omega
    rcases hmul_dist with hnear | hwrap
    · rw [abs_le] at hnear
      by_cases hkl : k = l
      · rw [hkl] at hnear ⊢
        unfold hatWeight
        rw [ite_eq_left rfl, ite_eq_right hl_ne_r, add_zero]
        change 1 / 3 ≤ 1 - θ
        linarith
      · have hk_val : k.1 = l.1 + 1 := by
          have hne : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
          by_contra hne2
          by_cases hlt : k.1 < l.1
          · have : (k.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast hlt
            linarith
          · have : l.1 + 2 ≤ k.1 := by omega
            have : (l.1 : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast this
            linarith
        have hkr : k = r := by
          ext; dsimp only [r, rightCellIdx]
          have hlt : l.1 + 1 < 2 ^ j := by rw [← hk_val]; exact k.2
          rw [Nat.mod_eq_of_lt hlt, hk_val]
        rw [hkr]
        unfold hatWeight
        rw [ite_eq_right hl_ne_r.symm, ite_eq_left rfl, zero_add]
        have hk_r : (k.1 : ℝ) = (l.1 : ℝ) + 1 := by exact_mod_cast hk_val
        change 1 / 3 ≤ θ
        linarith
    · -- Wrap-around case: `l = 2^j - 1`, `k = 0 = r`, and `θ ≥ 1/3`!
      have hl_lt : (l.1 : ℝ) ≤ (2 ^ j : ℝ) - 1 := by
        have : l.1 + 1 ≤ 2 ^ j := l.2
        have : (l.1 : ℝ) + 1 ≤ (2 ^ j : ℝ) := by exact_mod_cast this
        linarith
      have hk_lt : (k.1 : ℝ) ≤ (2 ^ j : ℝ) - 1 := by
        have : k.1 + 1 ≤ 2 ^ j := k.2
        have : (k.1 : ℝ) + 1 ≤ (2 ^ j : ℝ) := by exact_mod_cast this
        linarith
      have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      have hl_nn : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _
      have hpos_diff : 0 ≤ (l.1 : ℝ) + θ - (k.1 : ℝ) := by
        by_contra hneg
        push Not at hneg
        rw [abs_of_neg hneg] at hwrap
        linarith
      rw [abs_of_nonneg hpos_diff] at hwrap
      have hk0 : k.1 = 0 := by
        by_contra hne
        have : 1 ≤ k.1 := by omega
        have : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast this
        linarith
      have hl_top : l.1 + 1 = 2 ^ j := by
        by_contra hne
        have : l.1 + 2 ≤ 2 ^ j := by have := l.2; omega
        have : (l.1 : ℝ) + 2 ≤ (2 ^ j : ℝ) := by exact_mod_cast this
        linarith
      have hkr : k = r := by
        ext; dsimp only [r, rightCellIdx]; rw [hl_top, Nat.mod_self, hk0]
      rw [hkr]
      unfold hatWeight
      rw [ite_eq_right hl_ne_r.symm, ite_eq_left rfl, zero_add]
      have hl_r : (l.1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast hl_top
      have hk_r : (k.1 : ℝ) = 0 := by exact_mod_cast hk0
      change 1 / 3 ≤ θ
      linarith

/-- Nodal minimization identity (Section 2.2, Equation (5)):
for any finite set of nodes `Node`, probability law `ρ` on `Ω`, node map `J : Ω → Node`,
signed-coordinate law `μ : Ω → (Fin d × Bool → ℝ)`, and linear map `A : Fin k → Fin d → ℝ`
(written via its rows `A^T m = fun r => dotProd (A r) m`), minimizing over nodal controls `c` in
the Euclidean ball `l2Norm (c u) ≤ P` gives `-P ∑_u P(J = u) |A^T m(ν_u)|_2`! -/
theorem eq_node {Ω Node : Type*} [Fintype Ω] [Fintype Node] [DecidableEq Node]
    {d k : ℕ} (ρ : Ω → ℝ) (_hρ : ∀ ω, 0 ≤ ρ ω)
    (J : Ω → Node) (μ : Ω → Fin d × Bool → ℝ)
    (A : Fin k → Fin d → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    let nodeSumMean : Node → Fin d → ℝ := fun u =>
      ∑ ω ∈ Finset.univ.filter (fun ω => J ω = u), ρ ω • lawMean (μ ω)
    let Atv : (Fin d → ℝ) → (Fin k → ℝ) := fun m r => dotProd (A r) m
    (∃ c : Node → Fin k → ℝ, (∀ u, l2Norm (c u) ≤ P) ∧
      ∑ ω : Ω, ρ ω * dotProd (Atv (lawMean (μ ω))) (c (J ω)) =
        -P * ∑ u : Node, l2Norm (Atv (nodeSumMean u))) ∧
    (∀ c : Node → Fin k → ℝ, (∀ u, l2Norm (c u) ≤ P) →
      -P * ∑ u : Node, l2Norm (Atv (nodeSumMean u)) ≤
        ∑ ω : Ω, ρ ω * dotProd (Atv (lawMean (μ ω))) (c (J ω))) := by
  intro nodeSumMean Atv
  have hgroup : ∀ c : Node → Fin k → ℝ,
      ∑ ω : Ω, ρ ω * dotProd (Atv (lawMean (μ ω))) (c (J ω)) =
        ∑ u : Node, dotProd (Atv (nodeSumMean u)) (c u) := by
    intro c
    rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hlin : ∀ u : Node,
        ∑ ω ∈ Finset.univ.filter (fun ω => J ω = u),
          ρ ω * dotProd (Atv (lawMean (μ ω))) (c (J ω)) =
        dotProd (Atv (nodeSumMean u)) (c u) := fun u => by
      have hsub : ∀ ω ∈ Finset.univ.filter (fun ω => J ω = u),
          ρ ω * dotProd (Atv (lawMean (μ ω))) (c (J ω)) =
          ρ ω * dotProd (Atv (lawMean (μ ω))) (c u) := fun ω hω => by
        rw [(Finset.mem_filter.mp hω).2]
      rw [Finset.sum_congr rfl hsub]
      dsimp only [dotProd, Atv, nodeSumMean]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hassoc : ∀ ω : Ω,
          ρ ω * ((∑ i : Fin d, A r i * lawMean (μ ω) i) * c u r) =
          (ρ ω * ∑ i : Fin d, A r i * lawMean (μ ω) i) * c u r := fun ω => by ring
      simp_rw [hassoc, ← Finset.sum_mul]
      congr 1
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    exact hlin u
  constructor
  · -- Optimal control: `c u = -(P / |g u|_2) • g u` if `|g u|_2 > 0`, else `0`.
    let g : Node → Fin k → ℝ := fun u => Atv (nodeSumMean u)
    let c : Node → Fin k → ℝ := fun u =>
      if h : l2Norm (g u) = 0 then 0 else (-(P / l2Norm (g u))) • g u
    refine ⟨c, fun u => ?_, ?_⟩
    · dsimp only [c]
      split_ifs with h
      · simp [l2Norm, l2NormSq, hP]
      · have hpos : 0 < l2Norm (g u) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h)
        have hsq : l2NormSq ((-(P / l2Norm (g u))) • g u) = P ^ 2 := by
          unfold l2NormSq
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          have h1 : (∑ i : Fin k, (g u i) ^ 2) = (l2Norm (g u)) ^ 2 := (l2Norm_sq (g u)).symm
          rw [h1]
          field_simp
        rw [l2Norm, hsq, Real.sqrt_sq hP]
    · rw [hgroup c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [c, g]
      split_ifs with h
      · have hg0 : ∀ r, Atv (nodeSumMean u) r = 0 := by
          have hsq0 : l2NormSq (Atv (nodeSumMean u)) = 0 := by
            have := l2Norm_sq (Atv (nodeSumMean u))
            rw [h] at this; linarith
          intro r
          have hle : (Atv (nodeSumMean u) r) ^ 2 ≤ 0 := by
            rw [← hsq0]
            exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
          nlinarith [sq_nonneg (Atv (nodeSumMean u) r)]
        simp [dotProd, h, hg0]
      · have hpos : 0 < l2Norm (Atv (nodeSumMean u)) :=
          lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h)
        have hdot : dotProd (Atv (nodeSumMean u))
            ((-(P / l2Norm (Atv (nodeSumMean u)))) • Atv (nodeSumMean u)) =
            -(P / l2Norm (Atv (nodeSumMean u))) * l2NormSq (Atv (nodeSumMean u)) := by
          unfold dotProd l2NormSq
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hdot, ← l2Norm_sq]
        field_simp
  · intro c hc
    rw [hgroup c, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hcs := abs_dotProd_le_l2 (Atv (nodeSumMean u)) (c u)
    have h1 : -(l2Norm (Atv (nodeSumMean u)) * l2Norm (c u)) ≤
        dotProd (Atv (nodeSumMean u)) (c u) := by
      linarith [(abs_le.mp hcs).1]
    have h2 : l2Norm (Atv (nodeSumMean u)) * l2Norm (c u) ≤
        l2Norm (Atv (nodeSumMean u)) * P :=
      mul_le_mul_of_nonneg_left (hc u) (l2Norm_nonneg _)
    linarith

/-! ### Part 4: Finite Martingale Law Identity (Section 2.2 & Section 3.4) -/

/-- Conditional expectation of a vector-valued random variable `X` given a discrete map `F : Ω → α`
under a nonnegative weight `ρ : Ω → ℝ`, with fallback `defaultVal` at zero-mass atoms. -/
noncomputable def condMean {Ω α E : Type*} [Fintype Ω] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E]
    (ρ : Ω → ℝ) (F : Ω → α) (X : Ω → E) (defaultVal : E) (a : α) : E :=
  let m := ∑ ω ∈ Finset.univ.filter (fun ω => F ω = a), ρ ω
  if m = 0 then defaultVal
  else (m⁻¹) • ∑ ω ∈ Finset.univ.filter (fun ω => F ω = a), ρ ω • X ω

private lemma condMean_linear_proj {Ω α γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ] {k : ℕ}
    (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (F₁ : Ω → α) (H : Ω → γ) (hmap : γ → α) (hcomp : ∀ ω, F₁ ω = hmap (H ω))
    (X : Ω → Fin k → ℝ) (d0 : Fin k → ℝ) (w : α → Fin k → ℝ) :
    ∑ ω : Ω, ρ ω * dotProd (w (F₁ ω)) (condMean ρ H X d0 (H ω)) =
      ∑ ω : Ω, ρ ω * dotProd (w (F₁ ω)) (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := H) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := H) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  let S := Finset.univ.filter (fun ω : Ω => H ω = c)
  let m := ∑ ω ∈ S, ρ ω
  by_cases hm : m = 0
  · have h0 : ∀ ω ∈ S, ρ ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => hρ ω')).mp hm
    have hL : ∑ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (X ω) = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [h0 ω hω, zero_mul]
    have hR : ∑ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (condMean ρ H X d0 (H ω)) = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [h0 ω hω, zero_mul]
    rw [hL, hR]
  · have hconst : ∀ ω ∈ S, w (F₁ ω) = w (hmap c) := fun ω hω => by
      rw [hcomp ω, (Finset.mem_filter.mp hω).2]
    have hR : ∑ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (condMean ρ H X d0 (H ω)) =
        m * dotProd (w (hmap c)) (condMean ρ H X d0 c) := by
      have h1 : ∀ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (condMean ρ H X d0 (H ω)) =
          ρ ω * dotProd (w (hmap c)) (condMean ρ H X d0 c) := fun ω hω => by
        rw [hconst ω hω, (Finset.mem_filter.mp hω).2]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    rw [hR]
    dsimp only [condMean]
    change ∑ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (X ω) =
      m * dotProd (w (hmap c)) (if m = 0 then d0 else m⁻¹ • ∑ ω ∈ S, ρ ω • X ω)
    rw [ite_eq_right hm]
    have hdot_smul : ∀ (a : ℝ) (u v : Fin k → ℝ), dotProd u (a • v) = a * dotProd u v :=
      fun a u v => by
        unfold dotProd; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot_smul, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    have hL : ∑ ω ∈ S, ρ ω * dotProd (w (F₁ ω)) (X ω) =
        ∑ ω ∈ S, ρ ω * dotProd (w (hmap c)) (X ω) :=
      Finset.sum_congr rfl fun ω hω => by rw [hconst ω hω]
    rw [hL]
    unfold dotProd
    simp_rw [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring

/-- Tower / martingale identity on finite probability spaces:
if `F₁` is coarser than `F₂` (i.e. `F₁ = g ∘ F₂`), then for any linear functional `L : E → ℝ`
depending on `F₁`, `∑ ρ ω * L (F₁ ω) (condMean F₂ X (F₂ ω) - condMean F₁ X (F₁ ω)) = 0`! -/
theorem finite_martingale_orthog {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ}
    (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (F₁ : Ω → α) (F₂ : Ω → β) (g : β → α) (hg : ∀ ω, F₁ ω = g (F₂ ω))
    (X : Ω → Fin k → ℝ) (d₁ d₂ : Fin k → ℝ)
    (w : α → Fin k → ℝ) :
    ∑ ω : Ω, ρ ω * dotProd (w (F₁ ω)) (condMean ρ F₂ X d₂ (F₂ ω) - condMean ρ F₁ X d₁ (F₁ ω)) = 0 := by
  have hsub : ∀ ω : Ω,
      ρ ω * dotProd (w (F₁ ω)) (condMean ρ F₂ X d₂ (F₂ ω) - condMean ρ F₁ X d₁ (F₁ ω)) =
      ρ ω * dotProd (w (F₁ ω)) (condMean ρ F₂ X d₂ (F₂ ω)) -
      ρ ω * dotProd (w (F₁ ω)) (condMean ρ F₁ X d₁ (F₁ ω)) := fun ω => by
    unfold dotProd
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp_rw [hsub, Finset.sum_sub_distrib]
  rw [condMean_linear_proj ρ hρ F₁ F₂ g hg X d₂ w,
    condMean_linear_proj ρ hρ F₁ F₁ id (fun _ => rfl) X d₁ w, sub_self]

end SharpSteinitz
