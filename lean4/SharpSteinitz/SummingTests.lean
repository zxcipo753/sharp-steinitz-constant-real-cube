module

public import SharpSteinitz.SmallBand

@[expose] public section

/-!
# Section 13 (`SummingTests`): Cross-Space Martingale Summation (`eq:summation`), 3-Color Stopping Intervals, Projection Estimates (`eq:projection`), Subtree Absorption (`eq:tree`), and Dimension-Class Summation

Formalizes the complete analytic and martingale summation engine of Sections 13 and 14 of
*"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
1. **Part 1 (`PriceFunc`, `eq_summation_cross_space`, `eq_summation_stopped_intervals`)**:
   Cross-space law-change (`eq:lawchange`) and stopped martingale summation (`eq:summation`,
   Section 13.2) for arbitrary pointwise-decreasing price sequences across DIFFERENT `ExtSpace`s.
2. **Part 2 (`k_color_stopping_intervals`)**:
   Adapted greedy `k`-coloring of bounded-overlap stopping intervals (used with `k = 3` for the
   delayed-jump intervals `[max(0, i - 2), σ_i)` of Section 13.4).
3. **Part 3 (`eq_projection`, `root_dv_pairing_le`)**:
   Augmented-suffix projection estimate (`eq:projection`, Section 13.1) from `dualNormK_aug_suffix`,
   plus the root `d_v` pairing bound `≤ 1` (requiring no `N_{H_v}` at the root!).
4. **Part 4 (`ChargeTree`, `eq_tree_absorption`)**:
   Bottom-up inductive subtree projection absorption (`eq:charges` → `eq:tree`, Section 13.5),
   showing all projection terms across the entire subdivision tree are completely absorbed by the
   negative nodal control penalties `-T(q_{v'})^{100} B_{v'}` when `J_root = 0`.
5. **Part 5 (`eq_class_sum_total`)**:
   Total dimension-class sum (`eq:interface` + `eq:boundary`, Section 14) bounded by
   `C_class_total * d` for an absolute constant `C_class_total` independent of `d` and tree depth!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Cross-Space Price Functions & Stopped Martingale Summation (`eq:summation`, Section 13.2) -/

/-- Abstract price function `Γ : (Fin d → ℝ) → ℝ` satisfying `eq:tangent` and `0 ≤ Γ(u(ν)) ≤ 2430 d`
(instantiated by `extGamma E H` for ANY extended space `E` and subspace `H`!). -/
structure PriceFunc (d : ℕ) where
  val : (Fin d → ℝ) → ℝ
  grad : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ
  val_bounds : ∀ ν : Fin d × Bool → ℝ, IsProbVec ν → 0 ≤ val (lawU ν) ∧ val (lawU ν) ≤ 2430 * (d : ℝ)
  grad_bound : ∀ u : Fin d → ℝ, (∀ j, 1 < u j) → ∀ j : Fin d, |grad u (Pi.single j 1)| ≤ 1029 / (priceG (u j)) ^ 2
  rem_bound : ∀ u v : Fin d → ℝ, (∀ j, 1 < u j) → (∀ j, 1 ≤ v j) →
    |val v - val u - grad u (v - u)| ≤ 1000 * ∑ j : Fin d, phiRem (u j) (v j)

/-- Canonical `PriceFunc` attached to any extended space `E` and subspace `H`. -/
noncomputable def PriceFunc.ofExtSpace {d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ)) : PriceFunc d :=
  let hvar := extGamma_variation hd E H
  { val := extGamma E H
    grad := Classical.choose hvar
    val_bounds := fun ν hν => by
      have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
        unfold lawU lawUnsigned
        linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
      have hnb := extGamma_nonneg_le hd E H hu
      have hsum_u : ∑ j : Fin d, lawU ν j = 3 * (d : ℝ) := by
        unfold lawU lawUnsigned
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hprob : ∑ j : Fin d, (ν (j, true) + ν (j, false)) = 1 := by
          rw [← hν.2, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => by simp
        rw [hprob]; ring
      refine ⟨hnb.1, hnb.2.trans ?_⟩
      rw [hsum_u]; linarith only []
    grad_bound := (Classical.choose_spec hvar).2.1
    rem_bound := fun u v hu hv => ((Classical.choose_spec hvar).2.2 u v hu hv).1 }

/-- Zero `PriceFunc` (identically `0`). -/
noncomputable def PriceFunc.zero (d : ℕ) : PriceFunc d where
  val := fun _ => 0
  grad := fun _ => 0
  val_bounds := fun _ _ => ⟨le_rfl, by positivity⟩
  grad_bound := fun u hu j => by simp; positivity
  rem_bound := fun u v hu hv => by
    have h0 : (0 : (Fin d → ℝ) →L[ℝ] ℝ) (v - u) = 0 := rfl
    rw [h0, sub_self, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => phiRem_nonneg (le_of_lt (hu j)) (hv j))

/-- **Cross-space forward & reverse law-change (`eq:lawchange` for different `ExtSpace`s)**:
for ANY two `PriceFunc`s `Γ₁, Γ₂` with `Γ₂.val u ≤ Γ₁.val u` for all `u ≥ 1`, their difference
`D = Γ₁ - Γ₂` satisfies both forward (`≤ 2 D(ν) + 1500000 ℰ`) and reverse (`≤ 2 D(μ) + 6000000 ℰ`)
law-change! -/
theorem PriceFunc.lawchange_cross {d : ℕ} {Γ₁ Γ₂ : PriceFunc d}
    (hdec : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → Γ₂.val u ≤ Γ₁.val u)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    (Γ₁.val (lawU μ) - Γ₂.val (lawU μ) ≤
      2 * (Γ₁.val (lawU ν) - Γ₂.val (lawU ν)) + 1500000 * priceEntropy ν μ) ∧
    (Γ₁.val (lawU ν) - Γ₂.val (lawU ν) ≤
      2 * (Γ₁.val (lawU μ) - Γ₂.val (lawU μ)) + 6000000 * priceEntropy ν μ) := by
  have huν : ∀ j, 2 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have huμ : ∀ j, 2 ≤ lawU μ j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hμ.1 (j, true)) (hμ.1 (j, false)))]
  let gradD : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun u => (Γ₁.grad u - Γ₂.grad u).toLinearMap
  have hgrad_b : ∀ u, (∀ j, 2 ≤ u j) → ∀ j, |gradD u (Pi.single j 1)| ≤ 2058 / (priceG (u j)) ^ 2 := fun u hu j => by
    change |Γ₁.grad u (Pi.single j 1) - Γ₂.grad u (Pi.single j 1)| ≤ _
    have h1 := Γ₁.grad_bound u (fun i => by linarith only [hu i]) j
    have h2 := Γ₂.grad_bound u (fun i => by linarith only [hu i]) j
    calc |Γ₁.grad u (Pi.single j 1) - Γ₂.grad u (Pi.single j 1)|
        ≤ |Γ₁.grad u (Pi.single j 1)| + |Γ₂.grad u (Pi.single j 1)| := abs_sub _ _
      _ ≤ 1029 / (priceG (u j)) ^ 2 + 1029 / (priceG (u j)) ^ 2 := add_le_add h1 h2
      _ = 2058 / (priceG (u j)) ^ 2 := by ring
  have hlc := law_change_abstract (fun u => Γ₁.val u - Γ₂.val u) gradD (M₁ := 2058) (M₂ := 2000)
    (by norm_num) (by norm_num) (fun u hu => sub_nonneg.mpr (hdec u hu)) hgrad_b
    (fun u v hu hv => by
      have h1 := Γ₁.rem_bound u v (fun i => by linarith only [hu i]) hv
      have h2 := Γ₂.rem_bound u v (fun i => by linarith only [hu i]) hv
      have hrew : (Γ₁.val v - Γ₂.val v) - (Γ₁.val u - Γ₂.val u) - gradD u (v - u) =
          (Γ₁.val v - Γ₁.val u - Γ₁.grad u (v - u)) - (Γ₂.val v - Γ₂.val u - Γ₂.grad u (v - u)) := by
        dsimp only [gradD]; simp; ring
      rw [hrew]
      calc _ ≤ |Γ₁.val v - Γ₁.val u - Γ₁.grad u (v - u)| + |Γ₂.val v - Γ₂.val u - Γ₂.grad u (v - u)| := abs_sub _ _
        _ ≤ 1000 * ∑ j, phiRem (u j) (v j) + 1000 * ∑ j, phiRem (u j) (v j) := add_le_add h1 h2
        _ = 2000 * ∑ j, phiRem (u j) (v j) := by ring)
    huν huμ
  have hent := sum_unsigned_phiRem_le_two_entropy hν hμ
  have hnn : 0 ≤ ∑ j : Fin d, phiRem (lawU ν j) (lawU μ j) :=
    Finset.sum_nonneg fun j _ => phiRem_nonneg (by linarith only [huν j]) (by linarith only [huμ j])
  constructor
  · have h1 := hlc.1
    have hconst : (360 * (2058 : ℝ) + 4 * 2000) * 2 ≤ 1500000 := by norm_num
    nlinarith only [h1, hent, hnn, hconst]
  · have h2 := hlc.2
    have hconst : (1440 * (2058 : ℝ) + 16 * 2000) * 2 ≤ 6000000 := by norm_num
    nlinarith only [h2, hent, hnn, hconst]

/-- Absolute constant `C_summation = 32010000` for cross-space martingale summation `eq:summation`. -/
def C_summation : ℝ := 32010000

/-- **Cross-Space Filtration Summation (`eq_summation_cross_space`, Section 13.2, `eq:summation`)**:
for ANY finite filtration `F : FiniteFiltration Ω T`, law martingale `μ`, and adapted sequence
`Γ : Fin (T + 1) → Ω → PriceFunc d` satisfying pointwise decrease `Γ_{t+1}(u) ≤ Γ_t(u)` (even when
each stage lives in a DIFFERENT `ExtSpace`!):
`∑_{t < T} E[(Γ_t(μ_t) - Γ_{t+1}(μ_t)) + ℰ(μ_t, μ_{t+1})] ≤ C_summation * d`! -/
theorem eq_summation_cross_space {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (Γ : Fin (T + 1) → Ω → PriceFunc d)
    (hΓ_ad : ∀ t, IsAdapted F t (Γ t))
    (hΓ_dec : ∀ (t : Fin T) ω (u : Fin d → ℝ), (∀ j, 1 ≤ u j) → (Γ t.succ ω).val u ≤ (Γ t.castSucc ω).val u) :
    ∑ t : Fin T, ∑ ω : Ω, F.p ω *
        (((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω))) +
         priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ≤
      C_summation * (d : ℝ) := by
  classical
  have hu_ge2 : ∀ t ω j, 2 ≤ lawU (μ t ω) j := fun t ω j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (add_nonneg ((hM.prob t ω).1 (j, true)) ((hM.prob t ω).1 (j, false)))]
  -- Pick any reference law `ν_star` (from any `ω₀ : Ω`, since `∑ F.p = 1` implies `Nonempty Ω`):
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    have h0 : ∑ ω : Ω, F.p ω = 0 := Finset.sum_eq_zero fun ω _ => (h ⟨ω⟩).elim
    linarith only [h0, F.hp_sum]
  obtain ⟨ω₀⟩ := hΩ_ne
  let ν_star : Fin d × Bool → ℝ := μ 0 ω₀
  have hν_star : IsProbVec ν_star := hM.prob 0 ω₀
  -- Step 1: Per-step bound using `PriceFunc.lawchange_cross` + martingale zero-expectation of tangent:
  have hstep : ∀ t : Fin T,
      ∑ ω : Ω, F.p ω * ((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω))) ≤
        2 * ((∑ ω : Ω, F.p ω * (Γ t.castSucc ω).val (lawU (μ t.castSucc ω))) -
             (∑ ω : Ω, F.p ω * (Γ t.succ ω).val (lawU (μ t.succ ω)))) +
        6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := fun t => by
    let Lt : Ω → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun ω => ((Γ t.castSucc ω).grad (lawU (μ t.castSucc ω))).toLinearMap
    have hLt_ad : IsAdapted F t.castSucc Lt := fun ω₁ ω₂ hω => by
      dsimp only [Lt]; rw [hΓ_ad t.castSucc ω₁ ω₂ hω, hM.adapted t.castSucc ω₁ ω₂ hω]
    have hzero := martingale_diff_expect_zero hM t Lt hLt_ad
    have hpt : ∀ ω : Ω,
        (Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω)) ≤
          2 * ((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.succ ω))) +
          2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
          6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := fun ω => by
      have hlc := (PriceFunc.lawchange_cross (hΓ_dec t ω) (hM.prob t.castSucc ω) (hM.prob t.succ ω)).2
      have hrem := (abs_le.mp ((Γ t.castSucc ω).rem_bound (lawU (μ t.castSucc ω)) (lawU (μ t.succ ω))
        (fun j => by linarith only [hu_ge2 t.castSucc ω j]) (fun j => by linarith only [hu_ge2 t.succ ω j]))).2
      have hent := sum_unsigned_phiRem_le_two_entropy (hM.prob t.castSucc ω) (hM.prob t.succ ω)
      have hLt_eq : Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) =
          (Γ t.castSucc ω).grad (lawU (μ t.castSucc ω)) (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) := rfl
      linarith only [hlc, hrem, hent, hLt_eq]
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt ω) (F.hp_nn ω)
    have hrhs : ∑ ω : Ω, F.p ω * (2 * ((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) -
            (Γ t.succ ω).val (lawU (μ t.succ ω))) +
          2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
          6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
        2 * ((∑ ω : Ω, F.p ω * (Γ t.castSucc ω).val (lawU (μ t.castSucc ω))) -
             (∑ ω : Ω, F.p ω * (Γ t.succ ω).val (lawU (μ t.succ ω)))) +
        2 * (∑ ω : Ω, F.p ω * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω))) +
        6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (F.p _) 2, mul_comm (F.p _) 6004000,
        mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hrhs, hzero, mul_zero, add_zero] at hsum
    exact hsum
  -- Step 2: Telescope `Γ` and `priceEntropy` over `t : Fin T`!
  have htele_Γ : ∑ t : Fin T,
      ((∑ ω : Ω, F.p ω * (Γ t.castSucc ω).val (lawU (μ t.castSucc ω))) -
       (∑ ω : Ω, F.p ω * (Γ t.succ ω).val (lawU (μ t.succ ω)))) =
      (∑ ω : Ω, F.p ω * (Γ 0 ω).val (lawU (μ 0 ω))) -
      (∑ ω : Ω, F.p ω * (Γ (Fin.last T) ω).val (lawU (μ (Fin.last T) ω))) := by
    let g : Fin (T + 1) → ℝ := fun k => ∑ ω : Ω, F.p ω * (Γ k ω).val (lawU (μ k ω))
    have hrec : ∀ n (hn : n ≤ T),
        ∑ t : Fin n, (g ⟨t.1, by omega⟩ - g ⟨t.1 + 1, by omega⟩) = g 0 - g ⟨n, by omega⟩ := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; ring
    exact hrec T le_rfl
  have htele_E : ∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) =
      (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) -
      (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)) := by
    let e : Fin (T + 1) → ℝ := fun k => ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ k ω)
    have hstep_e : ∀ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) = e t.succ - e t.castSucc := fun t => by
      have h := entropy_martingale_step hM t hν_star
      dsimp only [e]; linarith only [h]
    simp_rw [hstep_e]
    have hrec : ∀ n (hn : n ≤ T),
        ∑ t : Fin n, (e ⟨t.1 + 1, by omega⟩ - e ⟨t.1, by omega⟩) = e ⟨n, by omega⟩ - e 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; ring
    exact hrec T le_rfl
  have hΓ0_le : ∑ ω : Ω, F.p ω * (Γ 0 ω).val (lawU (μ 0 ω)) ≤ 2430 * (d : ℝ) := by
    calc ∑ ω : Ω, F.p ω * (Γ 0 ω).val (lawU (μ 0 ω))
        ≤ ∑ ω : Ω, F.p ω * (2430 * (d : ℝ)) := Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left ((Γ 0 ω).val_bounds _ (hM.prob 0 ω)).2 (F.hp_nn ω)
      _ = (∑ ω : Ω, F.p ω) * (2430 * (d : ℝ)) := (Finset.sum_mul ..).symm
      _ = 2430 * (d : ℝ) := by rw [F.hp_sum, one_mul]
  have hΓT_nn : 0 ≤ ∑ ω : Ω, F.p ω * (Γ (Fin.last T) ω).val (lawU (μ (Fin.last T) ω)) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (F.hp_nn ω) ((Γ (Fin.last T) ω).val_bounds _ (hM.prob (Fin.last T) ω)).1
  have hE0_nn : 0 ≤ ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (F.hp_nn ω) (priceEntropy_nonneg hν_star (hM.prob 0 ω))
  have hET_le : ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω) ≤ 2 * (d : ℝ) := by
    calc ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)
        ≤ ∑ ω : Ω, F.p ω * (2 * (d : ℝ)) := Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (priceEntropy_le_two_mul_d hν_star (hM.prob (Fin.last T) ω)) (F.hp_nn ω)
      _ = (∑ ω : Ω, F.p ω) * (2 * (d : ℝ)) := (Finset.sum_mul ..).symm
      _ = 2 * (d : ℝ) := by rw [F.hp_sum, one_mul]
  have hsum_all : ∑ t : Fin T, ∑ ω : Ω, F.p ω *
        (((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω))) +
         priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
      (∑ t : Fin T, ∑ ω : Ω, F.p ω * ((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω)))) +
      (∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum_all]
  have hsum_step : ∑ t : Fin T, ∑ ω : Ω, F.p ω *
        ((Γ t.castSucc ω).val (lawU (μ t.castSucc ω)) - (Γ t.succ ω).val (lawU (μ t.castSucc ω))) ≤
      2 * ((∑ ω : Ω, F.p ω * (Γ 0 ω).val (lawU (μ 0 ω))) -
           (∑ ω : Ω, F.p ω * (Γ (Fin.last T) ω).val (lawU (μ (Fin.last T) ω)))) +
      6004000 * ∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
    calc _ ≤ ∑ t : Fin T, (2 * ((∑ ω : Ω, F.p ω * (Γ t.castSucc ω).val (lawU (μ t.castSucc ω))) -
              (∑ ω : Ω, F.p ω * (Γ t.succ ω).val (lawU (μ t.succ ω)))) +
            6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := Finset.sum_le_sum fun t _ => hstep t
      _ = 2 * (∑ t : Fin T, ((∑ ω : Ω, F.p ω * (Γ t.castSucc ω).val (lawU (μ t.castSucc ω))) -
              (∑ ω : Ω, F.p ω * (Γ t.succ ω).val (lawU (μ t.succ ω))))) +
          6004000 * ∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [htele_Γ]
  have hE_tot : ∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) ≤ 2 * (d : ℝ) := by
    rw [htele_E]; linarith only [hET_le, hE0_nn]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  unfold C_summation
  linarith only [hsum_step, hΓ0_le, hΓT_nn, hE_tot, hd_nn]

private def stoppedSeqRec {Ω : Type*} {T m_int : ℕ}
    (start : Fin m_int → Fin (T + 1)) (active : Fin m_int → Ω → Bool)
    (σ : Fin m_int → Ω → Fin (T + 1)) : (r : ℕ) → r ≤ 2 * m_int → Ω → Fin (T + 1)
  | 0, _, _ => 0
  | r + 1, hr, ω =>
    let prev := stoppedSeqRec start active σ r (by omega) ω
    let i : Fin m_int := ⟨r / 2, by omega⟩
    if r % 2 = 0 then
      max prev (start i)
    else
      if active i ω = true then max prev (σ i ω) else prev

/-- **Cross-Space Disjoint Stopping-Interval Summation (`eq_summation_stopped_intervals`, Section 13.2)**:
for ANY finite family of disjoint stopping intervals `[start i, σ i)` (`start` monotone,
`active i` `ℱ_{start i}`-adapted, `σ i` a stopping time with `start i ≤ σ i ω`, and active intervals
mutually disjoint: `i₁ < i₂ → σ i₁ ω ≤ start i₂`) and ANY cross-space decreasing adapted `PriceFunc`
sequence `Γ`:
`∑_i E[1_{active i} * ((Γ_{start i}(μ_{start i}) - Γ_{σ i}(μ_{start i})) + ℰ(μ_{start i}, μ_{σ i}))] ≤ C_summation * d`! -/
theorem eq_summation_stopped_intervals {Ω : Type*} [Fintype Ω] {T m_int d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (Γ : Fin (T + 1) → Ω → PriceFunc d)
    (hΓ_ad : ∀ t, IsAdapted F t (Γ t))
    (hΓ_dec : ∀ (t : Fin T) ω (u : Fin d → ℝ), (∀ j, 1 ≤ u j) → (Γ t.succ ω).val u ≤ (Γ t.castSucc ω).val u)
    (start : Fin m_int → Fin (T + 1))
    (hstart_mono : Monotone start)
    (active : Fin m_int → Ω → Bool)
    (hact_ad : ∀ i : Fin m_int, IsAdapted F (start i) (active i))
    (σ : Fin m_int → Ω → Fin (T + 1))
    (hσ_stop : ∀ i : Fin m_int, IsStoppingTime F (σ i))
    (hσ_ge : ∀ (i : Fin m_int) ω, start i ≤ σ i ω)
    (hdisj : ∀ (ω : Ω) (i₁ i₂ : Fin m_int),
      active i₁ ω = true → active i₂ ω = true → i₁.1 < i₂.1 → (σ i₁ ω).1 ≤ (start i₂).1) :
    ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
        (if active i ω = true then
          ((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
          priceEntropy (μ (start i) ω) (μ (σ i ω) ω)
        else 0) ≤
      C_summation * (d : ℝ) := by
  classical
  have hΓ_anti : ∀ {a b : Fin (T + 1)}, a ≤ b → ∀ ω (u : Fin d → ℝ), (∀ j, 1 ≤ u j) →
      (Γ b ω).val u ≤ (Γ a ω).val u := by
    intro a b hab ω u hu
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    have hle : av ≤ bv := hab
    induction hle with
    | refl => exact le_rfl
    | @step k hlk ih =>
      have h1 : (Γ ⟨k + 1, hb⟩ ω).val u ≤ (Γ ⟨k, by omega⟩ ω).val u := hΓ_dec ⟨k, by omega⟩ ω u hu
      exact h1.trans (ih (by omega) hlk)
  -- Unconditional odd step `stoppedSeqRec (2 i + 1) ω = max (stoppedSeqRec (2 i) ω) (start i)` ensures
  -- `start i ≤ stoppedSeqRec (2 i + 1) ω` ALWAYS, so at even step `2 i + 2`, `{stoppedSeqRec (2 i + 2) = t}`
  -- ALWAYS implies `start i ≤ t` (`active i` is measurable!).
  let Srec := stoppedSeqRec start active σ
  have hSrec_congr : ∀ {r₁ r₂ : ℕ} (h₁ : r₁ ≤ 2 * m_int) (h₂ : r₂ ≤ 2 * m_int) (ω : Ω),
      r₁ = r₂ → Srec r₁ h₁ ω = Srec r₂ h₂ ω := by
    rintro r₁ r₂ h₁ h₂ ω rfl; rfl
  have hSrec_mono : ∀ (r : ℕ) (hr : r + 1 ≤ 2 * m_int) (ω : Ω),
      Srec r (by omega) ω ≤ Srec (r + 1) hr ω := by
    intro r hr ω; dsimp only [Srec]; rw [stoppedSeqRec]
    split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
  have hSrec_odd_ge : ∀ (i : Fin m_int) (ω : Ω),
      start i ≤ Srec (2 * i.1 + 1) (by omega) ω := fun i ω => by
    dsimp only [Srec]; rw [stoppedSeqRec]; rw [ite_eq_left (by omega)]
    have hfi : (⟨2 * i.1 / 2, by omega⟩ : Fin m_int) = i := Fin.ext (by dsimp only; omega)
    rw [hfi]; exact le_max_right _ _
  have hSrec_bound : ∀ (k : ℕ) (hk : k ≤ m_int) (ω : Ω),
      ∀ i : Fin m_int, k ≤ i.1 → active i ω = true → Srec (2 * k) (by omega) ω ≤ start i := by
    intro k hk ω
    induction k with
    | zero => intro i _ _; dsimp only [Srec]; rw [stoppedSeqRec]; exact Fin.zero_le _
    | succ k ih =>
      intro i hki hi_act
      have hk_lt : k < m_int := by omega
      have h1 : Srec (2 * k + 1) (by omega) ω = max (Srec (2 * k) (by omega) ω) (start ⟨k, hk_lt⟩) := by
        dsimp only [Srec]; rw [stoppedSeqRec]; rw [ite_eq_left (by omega)]
        have hfi : (⟨2 * k / 2, by omega⟩ : Fin m_int) = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hfi]
      have h2 : Srec (2 * k + 2) (by omega) ω =
          if active ⟨k, hk_lt⟩ ω = true then max (Srec (2 * k + 1) (by omega) ω) (σ ⟨k, hk_lt⟩ ω)
          else Srec (2 * k + 1) (by omega) ω := by
        dsimp only [Srec]; rw [stoppedSeqRec]; rw [ite_eq_right (by omega)]
        have hfi : (⟨(2 * k + 1) / 2, by omega⟩ : Fin m_int) = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hfi]
      change Srec (2 * k + 2) (by omega) ω ≤ start i
      rw [h2, h1]
      by_cases hk_act : active ⟨k, hk_lt⟩ ω = true
      · rw [ite_eq_left hk_act]
        have hprev_le : Srec (2 * k) (by omega) ω ≤ start ⟨k, hk_lt⟩ := ih (by omega) ⟨k, hk_lt⟩ le_rfl hk_act
        rw [max_eq_right hprev_le, max_eq_right (hσ_ge ⟨k, hk_lt⟩ ω)]
        exact hdisj ω ⟨k, hk_lt⟩ i hk_act hi_act (show k < i.1 by omega)
      · rw [ite_eq_right hk_act]
        exact max_le (ih (by omega) i (by omega) hi_act) (hstart_mono (show (⟨k, hk_lt⟩ : Fin m_int) ≤ i from by
          change k ≤ i.1; omega))
  have hSrec_act : ∀ (i : Fin m_int) (ω : Ω), active i ω = true →
      Srec (2 * i.1 + 1) (by omega) ω = start i ∧ Srec (2 * i.1 + 2) (by omega) ω = σ i ω := fun i ω hi => by
    have h1 : Srec (2 * i.1 + 1) (by omega) ω = max (Srec (2 * i.1) (by omega) ω) (start i) := by
      dsimp only [Srec]; rw [stoppedSeqRec]; rw [ite_eq_left (by omega)]
      have hfi : (⟨2 * i.1 / 2, by omega⟩ : Fin m_int) = i := Fin.ext (by dsimp only; omega)
      rw [hfi]
    have hprev := hSrec_bound i.1 (le_of_lt i.2) ω i le_rfl hi
    have hs1 : Srec (2 * i.1 + 1) (by omega) ω = start i := by rw [h1, max_eq_right hprev]
    have h2 : Srec (2 * i.1 + 2) (by omega) ω = max (Srec (2 * i.1 + 1) (by omega) ω) (σ i ω) := by
      dsimp only [Srec]; rw [stoppedSeqRec]; rw [ite_eq_right (by omega)]
      have hfi : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m_int) = i := Fin.ext (by dsimp only; omega)
      rw [hfi, ite_eq_left hi]
    exact ⟨hs1, by rw [h2, hs1, max_eq_right (hσ_ge i ω)]⟩
  have hSrec_stop : ∀ (r : ℕ) (hr : r ≤ 2 * m_int), IsStoppingTime F (Srec r hr) := by
    intro r
    induction r with
    | zero => intro hr t ω₁ ω₂ _; dsimp only [Srec]; rw [stoppedSeqRec, stoppedSeqRec]
    | succ r ih =>
      intro hr
      have hprev_stop := ih (by omega)
      intro t ω₁ ω₂ hmem
      have hrec_eq : ∀ ω, Srec (r + 1) hr ω =
          if r % 2 = 0 then
            max (Srec r (by omega) ω) (start ⟨r / 2, by omega⟩)
          else
            if active ⟨r / 2, by omega⟩ ω = true then
              max (Srec r (by omega) ω) (σ ⟨r / 2, by omega⟩ ω)
            else Srec r (by omega) ω := fun ω => by dsimp only [Srec]; rw [stoppedSeqRec]
      have hdir : ∀ a b : Ω, b ∈ F.atom t a → Srec (r + 1) hr a = t → Srec (r + 1) hr b = t := fun a b hab ha_eq => by
        rw [hrec_eq a] at ha_eq; rw [hrec_eq b]
        by_cases hpar : r % 2 = 0
        · rw [ite_eq_left hpar] at ha_eq ⊢
          have hprev_le : Srec r (by omega) a ≤ t := ha_eq ▸ le_max_left _ _
          have hb_prev : Srec r (by omega) b = Srec r (by omega) a :=
            (hprev_stop (Srec r (by omega) a) a b (finiteFiltration_atom_mono F hprev_le a hab)).mp rfl
          rw [hb_prev]; exact ha_eq
        · rw [ite_eq_right hpar] at ha_eq ⊢
          let i : Fin m_int := ⟨r / 2, by omega⟩
          have hr_eq : r = 2 * i.1 + 1 := by dsimp only [i]; omega
          have hst_le_prev : start i ≤ Srec r (by omega) a := by
            rw [hSrec_congr (by omega) (by omega) a hr_eq]
            exact hSrec_odd_ge i a
          have hprev_le : Srec r (by omega) a ≤ t := by
            by_cases ha_act : active i a = true
            · rw [ite_eq_left ha_act] at ha_eq; exact ha_eq ▸ le_max_left _ _
            · rw [ite_eq_right ha_act] at ha_eq; exact ha_eq.le
          have hst_le : start i ≤ t := hst_le_prev.trans hprev_le
          have hb_prev : Srec r (by omega) b = Srec r (by omega) a :=
            (hprev_stop (Srec r (by omega) a) a b (finiteFiltration_atom_mono F hprev_le a hab)).mp rfl
          have hb_act_eq : active i b = active i a :=
            hact_ad i a b (finiteFiltration_atom_mono F hst_le a hab)
          by_cases ha_act : active i a = true
          · rw [ite_eq_left ha_act] at ha_eq
            have hσ_le : σ i a ≤ t := ha_eq ▸ le_max_right _ _
            have hb_σ : σ i b = σ i a :=
              (hσ_stop i (σ i a) a b (finiteFiltration_atom_mono F hσ_le a hab)).mp rfl
            rw [ite_eq_left (hb_act_eq.trans ha_act), hb_prev, hb_σ]; exact ha_eq
          · rw [ite_eq_right ha_act] at ha_eq
            rw [ite_eq_right (by rw [hb_act_eq]; exact ha_act), hb_prev]; exact ha_eq
      exact ⟨hdir ω₁ ω₂ hmem, hdir ω₂ ω₁ (F.atom_eq t ω₁ ω₂ hmem ▸ F.atom_mem t ω₁)⟩
  let S : Fin (2 * m_int + 1) → Ω → Fin (T + 1) := fun r ω => Srec r.1 (Nat.le_of_lt_succ r.2) ω
  have hS_stop : ∀ r, IsStoppingTime F (S r) := fun r => hSrec_stop r.1 (Nat.le_of_lt_succ r.2)
  have hS_mono : ∀ (r : Fin (2 * m_int)) ω, S r.castSucc ω ≤ S r.succ ω := fun r ω =>
    hSrec_mono r.1 r.2 ω
  let F_stop := stoppedFiltration F S hS_stop hS_mono
  let μ_stop : Fin (2 * m_int + 1) → Ω → (Fin d × Bool → ℝ) := fun r ω => μ (S r ω) ω
  let Γ_stop : Fin (2 * m_int + 1) → Ω → PriceFunc d := fun r ω => Γ (S r ω) ω
  have hM_stop : IsLawMartingale F_stop μ_stop := isLawMartingale_stopped hM S hS_stop hS_mono
  have hΓ_stop_ad : ∀ r, IsAdapted F_stop r (Γ_stop r) := fun r ω₁ ω₂ hmem => by
    have hSeq : S r ω₂ = S r ω₁ := (hS_stop r (S r ω₁) ω₁ ω₂ hmem).mp rfl
    dsimp only [Γ_stop]; rw [hSeq, hΓ_ad (S r ω₁) ω₁ ω₂ hmem]
  have hΓ_stop_dec : ∀ (r : Fin (2 * m_int)) ω (u : Fin d → ℝ), (∀ j, 1 ≤ u j) →
      (Γ_stop r.succ ω).val u ≤ (Γ_stop r.castSucc ω).val u := fun r ω u hu =>
    hΓ_anti (hS_mono r ω) ω u hu
  have hmain := eq_summation_cross_space hM_stop Γ_stop hΓ_stop_ad hΓ_stop_dec
  have hu_ge1 : ∀ t ω j, 1 ≤ lawU (μ t ω) j := fun t ω j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (add_nonneg ((hM.prob t ω).1 (j, true)) ((hM.prob t ω).1 (j, false)))]
  have hterm_nn : ∀ (r : Fin (2 * m_int)) (ω : Ω),
      0 ≤ F.p ω * (((Γ_stop r.castSucc ω).val (lawU (μ_stop r.castSucc ω)) -
        (Γ_stop r.succ ω).val (lawU (μ_stop r.castSucc ω))) +
        priceEntropy (μ_stop r.castSucc ω) (μ_stop r.succ ω)) := fun r ω =>
    mul_nonneg (F.hp_nn ω) (add_nonneg
      (sub_nonneg.mpr (hΓ_stop_dec r ω _ (hu_ge1 _ ω)))
      (priceEntropy_nonneg (hM.prob _ ω) (hM.prob _ ω)))
  let oddIdx : Fin m_int → Fin (2 * m_int) := fun i => ⟨2 * i.1 + 1, by omega⟩
  have hodd_inj : Function.Injective oddIdx := fun i₁ i₂ h => by
    have hv := congrArg Fin.val h; dsimp only [oddIdx] at hv; exact Fin.ext (by omega)
  have hsub_le : ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
        (((Γ_stop (oddIdx i).castSucc ω).val (lawU (μ_stop (oddIdx i).castSucc ω)) -
          (Γ_stop (oddIdx i).succ ω).val (lawU (μ_stop (oddIdx i).castSucc ω))) +
         priceEntropy (μ_stop (oddIdx i).castSucc ω) (μ_stop (oddIdx i).succ ω)) ≤
      ∑ r : Fin (2 * m_int), ∑ ω : Ω, F.p ω *
        (((Γ_stop r.castSucc ω).val (lawU (μ_stop r.castSucc ω)) -
          (Γ_stop r.succ ω).val (lawU (μ_stop r.castSucc ω))) +
         priceEntropy (μ_stop r.castSucc ω) (μ_stop r.succ ω)) := by
    rw [← Finset.sum_image (f := fun r : Fin (2 * m_int) => ∑ ω : Ω, F.p ω *
        (((Γ_stop r.castSucc ω).val (lawU (μ_stop r.castSucc ω)) -
          (Γ_stop r.succ ω).val (lawU (μ_stop r.castSucc ω))) +
         priceEntropy (μ_stop r.castSucc ω) (μ_stop r.succ ω)))
      (fun a _ b _ h => hodd_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun r _ _ => Finset.sum_nonneg fun ω _ => hterm_nn r ω
  have hlhs_le : ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
        (if active i ω = true then
          ((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
          priceEntropy (μ (start i) ω) (μ (σ i ω) ω)
        else 0) ≤
      ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
        (((Γ_stop (oddIdx i).castSucc ω).val (lawU (μ_stop (oddIdx i).castSucc ω)) -
          (Γ_stop (oddIdx i).succ ω).val (lawU (μ_stop (oddIdx i).castSucc ω))) +
         priceEntropy (μ_stop (oddIdx i).castSucc ω) (μ_stop (oddIdx i).succ ω)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ => ?_
    by_cases hi : active i ω = true
    · rw [ite_eq_left hi]
      obtain ⟨h1, h2⟩ := hSrec_act i ω hi
      have hs1 : S (oddIdx i).castSucc ω = start i := h1
      have hs2 : S (oddIdx i).succ ω = σ i ω := h2
      dsimp only [Γ_stop, μ_stop]
      rw [hs1, hs2]
    · rw [ite_eq_right hi, mul_zero]; exact hterm_nn (oddIdx i) ω
  exact (hlhs_le.trans hsub_le).trans hmain

/-! ### Part 2: Adapted Greedy `k`-Coloring of Bounded-Overlap Stopping Intervals (Section 13.4) -/

private noncomputable def greedyColorRec {Ω : Type*} {T m_int k : ℕ}
    (start : Fin m_int → Fin (T + 1)) (σ : Fin m_int → Ω → Fin (T + 1))
    (hopen_fin_lt : ∀ (ω : Ω) (j : ℕ) (hj : j < m_int),
      (Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω).1).card < k)
    (j : ℕ) (hj : j < m_int) (ω : Ω) : Fin k :=
  let openSet := Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω).1
  let used : Finset (Fin k) := openSet.image fun i => greedyColorRec start σ hopen_fin_lt i.1 (by omega) ω
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have h1 : k ≤ used.card := by
      have := Finset.card_le_card hsub; simpa only [Finset.card_univ, Fintype.card_fin] using this
    have h2 : used.card ≤ openSet.card := Finset.card_image_le
    have h3 : openSet.card < k := hopen_fin_lt ω j hj
    omega
  (Finset.univ \ used).min' hne

/-- **Adapted greedy `k`-coloring of stopping-time intervals (`k_color_stopping_intervals`, Section 13.4)**:
given monotone start times `start : Fin m_int → Fin (T + 1)` and stopping times `σ i ≥ start i` such that
at every stage `j` strictly fewer than `k` earlier intervals `[start i, σ i)` (`i < j`) remain open past
`start j`, adapted greedy coloring assigns `col i : Ω → Fin k` (`ℱ_{start i}`-adapted) such that each
color class `c : Fin k` consists of pairwise disjoint intervals (`σ i₁ ω ≤ start i₂`)!
Used at `k = 3` for the delayed-jump intervals `[max(0, i - 2), σ_i)` of Section 13.4. -/
theorem k_color_stopping_intervals {Ω : Type*} [Fintype Ω] {T m_int k : ℕ}
    (F : FiniteFiltration Ω T)
    (start : Fin m_int → Fin (T + 1)) (hstart_mono : Monotone start)
    (σ : Fin m_int → Ω → Fin (T + 1))
    (hσ_stop : ∀ i : Fin m_int, IsStoppingTime F (σ i))
    (hopen_lt : ∀ (ω : Ω) (j : Fin m_int),
      (Finset.univ.filter fun i : Fin m_int => i.1 < j.1 ∧ (start j).1 < (σ i ω).1).card < k) :
    ∃ col : Fin m_int → Ω → Fin k,
      (∀ i : Fin m_int, IsAdapted F (start i) (col i)) ∧
      (∀ (c : Fin k) (ω : Ω) (i₁ i₂ : Fin m_int),
        col i₁ ω = c → col i₂ ω = c → i₁.1 < i₂.1 → (σ i₁ ω).1 ≤ (start i₂).1) := by
  classical
  have hopen_fin_lt : ∀ (ω : Ω) (j : ℕ) (hj : j < m_int),
      (Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω).1).card < k := by
    intro ω j hj
    let S₁ := Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω).1
    let S₂ := Finset.univ.filter fun i : Fin m_int => i.1 < j ∧ (start ⟨j, hj⟩).1 < (σ i ω).1
    have hcard : S₁.card ≤ S₂.card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin j => (⟨i.1, by omega⟩ : Fin m_int)) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨i.2, hi⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    exact lt_of_le_of_lt hcard (hopen_lt ω ⟨j, hj⟩)
  let colAux := greedyColorRec start σ hopen_fin_lt
  have hcol_ad : ∀ (j : ℕ) (hj : j < m_int), IsAdapted F (start ⟨j, hj⟩) (colAux j hj) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj ω₁ ω₂ hmem
      have hopen_iff : ∀ i : Fin j,
          (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₁).1 ↔ (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₂).1 := fun i => by
        have hle_iff : (σ ⟨i.1, by omega⟩ ω₁).1 ≤ (start ⟨j, hj⟩).1 ↔
            (σ ⟨i.1, by omega⟩ ω₂).1 ≤ (start ⟨j, hj⟩).1 := by
          constructor
          · intro h1
            have hle : σ ⟨i.1, by omega⟩ ω₁ ≤ start ⟨j, hj⟩ := h1
            have heq := (hσ_stop ⟨i.1, by omega⟩ _ ω₁ ω₂ (finiteFiltration_atom_mono F hle ω₁ hmem)).mp rfl
            rw [heq]; exact h1
          · intro h2
            have hle : σ ⟨i.1, by omega⟩ ω₂ ≤ start ⟨j, hj⟩ := h2
            have heq := (hσ_stop ⟨i.1, by omega⟩ _ ω₁ ω₂ (finiteFiltration_atom_mono F hle ω₁ hmem)).mpr rfl
            rw [heq]; exact h2
        omega
      have hopen_eq : (Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₂).1) =
          (Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₁).1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hopen_iff i).symm
      have hcol_eq : ∀ i : Fin j, colAux i.1 (by omega) ω₂ = colAux i.1 (by omega) ω₁ := fun i =>
        ih i.1 i.2 (by omega) ω₁ ω₂
          (finiteFiltration_atom_mono F
            (hstart_mono (show (⟨i.1, by omega⟩ : Fin m_int) ≤ ⟨j, hj⟩ from Nat.le_of_lt i.2)) ω₁ hmem)
      have hused_eq :
          ((Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₂).1).image
            fun i => colAux i.1 (by omega) ω₂) =
          ((Finset.univ.filter fun i : Fin j => (start ⟨j, hj⟩).1 < (σ ⟨i.1, by omega⟩ ω₁).1).image
            fun i => colAux i.1 (by omega) ω₁) := by
        rw [hopen_eq]
        exact Finset.image_congr fun i _ => hcol_eq i
      dsimp only [colAux] at hused_eq ⊢
      rw [greedyColorRec, greedyColorRec]
      simp only [hused_eq]
  refine ⟨fun i ω => colAux i.1 i.2 ω, fun i => hcol_ad i.1 i.2, fun c ω i₁ i₂ hc1 hc2 hlt => ?_⟩
  by_contra hgt
  push Not at hgt
  have hmem_open : (⟨i₁.1, hlt⟩ : Fin i₂.1) ∈
      Finset.univ.filter (fun i : Fin i₂.1 => (start i₂).1 < (σ ⟨i.1, by omega⟩ ω).1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgt
  have hmem_used : c ∈
      ((Finset.univ.filter fun i : Fin i₂.1 => (start i₂).1 < (σ ⟨i.1, by omega⟩ ω).1).image
        fun i => colAux i.1 (by omega) ω) := by
    refine Finset.mem_image.mpr ⟨⟨i₁.1, hlt⟩, hmem_open, hc1⟩
  have hnot_used : colAux i₂.1 i₂.2 ω ∉
      ((Finset.univ.filter fun i : Fin i₂.1 => (start i₂).1 < (σ ⟨i.1, by omega⟩ ω).1).image
        fun i => colAux i.1 (by omega) ω) := by
    dsimp only [colAux]; rw [greedyColorRec]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2
  exact hnot_used (hc2 ▸ hmem_used)

/-- **Cross-Space `k`-Overlap Stopping-Interval Summation (Section 13.4)**:
combines `k_color_stopping_intervals` + `eq_summation_stopped_intervals` across all `k` color classes,
bounding the sum of ALL `m_int` overlapping stopping intervals by `k * C_summation * d`! -/
theorem eq_summation_k_overlap_intervals {Ω : Type*} [Fintype Ω] {T m_int k d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (Γ : Fin (T + 1) → Ω → PriceFunc d)
    (hΓ_ad : ∀ t, IsAdapted F t (Γ t))
    (hΓ_dec : ∀ (t : Fin T) ω (u : Fin d → ℝ), (∀ j, 1 ≤ u j) → (Γ t.succ ω).val u ≤ (Γ t.castSucc ω).val u)
    (start : Fin m_int → Fin (T + 1)) (hstart_mono : Monotone start)
    (σ : Fin m_int → Ω → Fin (T + 1))
    (hσ_stop : ∀ i : Fin m_int, IsStoppingTime F (σ i))
    (hσ_ge : ∀ (i : Fin m_int) ω, start i ≤ σ i ω)
    (hopen_lt : ∀ (ω : Ω) (j : Fin m_int),
      (Finset.univ.filter fun i : Fin m_int => i.1 < j.1 ∧ (start j).1 < (σ i ω).1).card < k) :
    ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
        (((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
         priceEntropy (μ (start i) ω) (μ (σ i ω) ω)) ≤
      (k : ℝ) * C_summation * (d : ℝ) := by
  classical
  obtain ⟨col, hcol_ad, hcol_disj⟩ := k_color_stopping_intervals F start hstart_mono σ hσ_stop hopen_lt
  have hcolor_bd : ∀ c : Fin k,
      ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
          (if decide (col i ω = c) = true then
            ((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
            priceEntropy (μ (start i) ω) (μ (σ i ω) ω)
          else 0) ≤
        C_summation * (d : ℝ) := fun c =>
    eq_summation_stopped_intervals hM Γ hΓ_ad hΓ_dec start hstart_mono
      (fun i ω => decide (col i ω = c))
      (fun i ω₁ ω₂ hmem => by dsimp only; rw [hcol_ad i ω₁ ω₂ hmem])
      σ hσ_stop hσ_ge
      (fun ω i₁ i₂ h1 h2 hlt => hcol_disj c ω i₁ i₂ (of_decide_eq_true h1) (of_decide_eq_true h2) hlt)
  have hpart : ∀ (i : Fin m_int) (ω : Ω) (val : ℝ),
      val = ∑ c : Fin k, (if decide (col i ω = c) = true then val else 0) := fun i ω val => by
    simp only [decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
          (((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
           priceEntropy (μ (start i) ω) (μ (σ i ω) ω))
      = ∑ i : Fin m_int, ∑ ω : Ω, ∑ c : Fin k, F.p ω *
          (if decide (col i ω = c) = true then
            ((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
            priceEntropy (μ (start i) ω) (μ (σ i ω) ω)
          else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum, ← hpart i ω]
    _ = ∑ c : Fin k, ∑ i : Fin m_int, ∑ ω : Ω, F.p ω *
          (if decide (col i ω = c) = true then
            ((Γ (start i) ω).val (lawU (μ (start i) ω)) - (Γ (σ i ω) ω).val (lawU (μ (start i) ω))) +
            priceEntropy (μ (start i) ω) (μ (σ i ω) ω)
          else 0) := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
        exact Finset.sum_comm
    _ ≤ ∑ _c : Fin k, (C_summation * (d : ℝ)) := Finset.sum_le_sum fun c _ => hcolor_bd c
    _ = (k : ℝ) * C_summation * (d : ℝ) := by simp [mul_assoc]

/-! ### Part 3: Projection Estimates (`eq:projection`, Section 13.1) & Root `d_v` Pairing -/

/-- Monotonicity of `dualNormK` in the subspace `K₁ ≤ K₂`. -/
lemma dualNormK_mono_subspace {d m : ℕ} {E : ExtSpace d m} {K₁ K₂ : Submodule ℝ (Fin m → ℝ)}
    (h12 : K₁ ≤ K₂) (hK₂ : PosDefOnΛ E K₂) (z : Fin d → ℝ) :
    dualNormK E K₁ z ≤ dualNormK E K₂ z := by
  have hK₁ : PosDefOnΛ E K₁ := posDefOnΛ_mono h12 hK₂
  rw [dualNormK_le_iff hK₁ z (dualNormK_nonneg hK₂ z)]
  intro w hw hΛ
  exact (dualNormK_le_iff hK₂ z (dualNormK_nonneg hK₂ z)).mp le_rfl w (h12 hw) hΛ

/-- **Child-space projection estimate (`eq:projection`, Section 13.1)**:
specialization of `dualNormK_aug_suffix` when `C_S * C_Y ≤ √wPen`, yielding factor `≤ 2` on `N_K(z)`. -/
theorem eq_projection_child {d m q k : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    {C_S C_Y : ℝ} (hCS : 0 ≤ C_S) (hCY : 0 ≤ C_Y)
    (hS_Λ : ∀ c : Fin q → ℝ, extSeminorm E (S c) ≤ C_S * l2Norm c)
    (hY_op : ∀ z : Fin k → ℝ, l2Norm (Y.mulVec z) ≤ C_Y * l2Norm z)
    (wPen : ℝ) (hw : 0 < wPen) (hCSY : C_S * C_Y ≤ Real.sqrt wPen)
    (suppU : Finset (Fin k))
    (U : Submodule ℝ (Fin k → ℝ)) (hU_supp : ∀ y ∈ U, ∀ a : Fin k, a ∉ suppU → y a = 0)
    (z : Fin d → ℝ) :
    dualNormK (augExtSpace E S Y wPen hw) (augSubspace K U) z ≤
      (1 / Real.sqrt wPen) * Real.sqrt (∑ a ∈ suppU, (dotProduct z (E.V.mulVec (S (fun c => Y c a)))) ^ 2) +
      2 * dualNormK E K z := by
  have h := dualNormK_aug_suffix hK S Y hCS hCY hS_Λ hY_op wPen hw suppU U hU_supp z
  have hdiv : C_S * C_Y / Real.sqrt wPen ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hw)).mpr hCSY
  have hN_nn := dualNormK_nonneg hK z
  nlinarith only [h, hdiv, hN_nn]

/-- **Root residual pairing bound (Section 13.1)**:
at the root (`E.V = 1 : Matrix (Fin d) (Fin d) ℝ`), ANY vector `x` with `extStarNorm E x ≤ B`
(`B ≥ 0`) satisfies `|lawMean μ · E.V *ᵥ x| ≤ B` for EVERY probability law `μ` — ZERO `N_{H_root}` term! -/
theorem root_dv_pairing_le {d : ℕ} (E : ExtSpace d d) (hV : E.V = 1)
    {x : Fin d → ℝ} {B : ℝ} (hB : 0 ≤ B) (hx : extStarNorm E x ≤ B)
    {μ : Fin d × Bool → ℝ} (hμ : IsProbVec μ) :
    |dotProduct (lawMean μ) (E.V.mulVec x)| ≤ B := by
  have hinf : ∀ j : Fin d, |E.V.mulVec x j| ≤ B :=
    (extOutputInf_le_iff hB).mp ((le_max_left _ _).trans hx)
  have hsum_m : ∑ j : Fin d, |lawMean μ j| ≤ 1 := by
    calc ∑ j : Fin d, |μ (j, true) - μ (j, false)|
        ≤ ∑ j : Fin d, (μ (j, true) + μ (j, false)) := Finset.sum_le_sum fun j _ => by
          rw [abs_le]; constructor <;> linarith only [hμ.1 (j, true), hμ.1 (j, false)]
      _ = ∑ s : Fin d × Bool, μ s := by rw [Fintype.sum_prod_type]; simp
      _ = 1 := hμ.2
  have _ := hV
  unfold dotProduct
  calc |∑ j : Fin d, lawMean μ j * E.V.mulVec x j|
      ≤ ∑ j : Fin d, |lawMean μ j * E.V.mulVec x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |lawMean μ j| * |E.V.mulVec x j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin d, |lawMean μ j| * B := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hinf j) (abs_nonneg _)
    _ = (∑ j : Fin d, |lawMean μ j|) * B := (Finset.sum_mul ..).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_m hB
    _ = B := one_mul B

/-! ### Part 4: Bottom-Up Subtree Projection Absorption (`eq:charges` → `eq:tree`, Section 13.5) -/

/-- Child-to-parent `T(r)^60 ≤ q` bound (`eq:hierarchy`, Section 13.5) for any child node `r < 2 * bandB q`. -/
theorem bandT_child_pow60_le {q r : ℕ} (hq : IsLargeBandDim q) (hr_lt : r < 2 * bandB q) :
    (bandT r) ^ (60 : ℕ) ≤ (q : ℝ) := by
  have hq2 : 2 ≤ q := q_pos_of_largeBandDim hq
  by_cases hr0 : r = 0
  · subst hr0
    have hL0 : bandL 0 = 0 := by unfold bandL; simp
    have hT0 : bandT 0 = 1 := by unfold bandT; rw [hL0]; simp
    rw [hT0, one_pow]
    exact_mod_cast (by omega : 1 ≤ q)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hLr1 : 1 ≤ bandL r := by
      unfold bandL
      have : 2 ^ 0 < 2 * r := by omega
      exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr this
    have hT_le_D : bandT r ≤ bandD r := by
      unfold bandT bandD
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hLr_r : (1 : ℝ) ≤ (bandL r : ℝ) := by exact_mod_cast hLr1
      exact pow_le_pow_right₀ hLr_r (by decide : 4 ≤ 300)
    have hT_nn : 0 ≤ bandT r := Real.rpow_nonneg (by norm_num) _
    have hD60 : (bandD r) ^ (60 : ℝ) ≤ (q : ℝ) :=
      ((eq_hierarchy hq).2.2.2.2 r hr1 (Nat.le_of_lt hr_lt)).2 60 (by norm_num) (by norm_num)
    calc (bandT r) ^ (60 : ℕ) ≤ (bandD r) ^ (60 : ℕ) := pow_le_pow_left₀ hT_nn hT_le_D 60
      _ = (bandD r) ^ (60 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ (q : ℝ) := hD60

/-- Abstract projection-charge tree for Section 13.5 (`eq:charges` → `eq:tree`). -/
inductive ChargeTree : Type
  | node (q : ℕ) (B J C_loc : ℝ) (children : List ChargeTree) : ChargeTree

def ChargeTree.rootQ : ChargeTree → ℕ
  | .node q _ _ _ _ => q

def ChargeTree.rootJ : ChargeTree → ℝ
  | .node _ _ J _ _ => J

def ChargeTree.totalCharge : ChargeTree → ℝ
  | .node _ _ _ C_loc children => C_loc + (children.map ChargeTree.totalCharge).sum

noncomputable def ChargeTree.totalPenalty (p : ℕ) : ChargeTree → ℝ
  | .node q B _ _ children => (bandT q) ^ p * B + (children.map (ChargeTree.totalPenalty p)).sum

/-- Validity invariant of a `ChargeTree` encoding `eq:charges`, child `J_w ≤ T^4 (B_v + J_v)`,
child count `≤ 100 q`, and child `T(q_w)^60 ≤ q`. -/
def ChargeTree.Valid : ChargeTree → Prop
  | .node q B J C_loc children =>
      IsLargeBandDim q ∧
      0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ C_loc ∧
      C_loc ≤ (bandT q) ^ (50 : ℕ) * (B + J) ∧
      (children.length : ℝ) ≤ 100 * (q : ℝ) ∧
      ∀ w ∈ children,
        w.Valid ∧
        (bandT w.rootQ) ^ (60 : ℕ) ≤ (q : ℝ) ∧
        w.rootJ ≤ (bandT q) ^ (4 : ℕ) * (B + J)

/-- Structural induction principle for the nested inductive `ChargeTree`. -/
theorem ChargeTree.ind {P : ChargeTree → Prop}
    (hnode : ∀ q B J C_loc children, (∀ w ∈ children, P w) → P (.node q B J C_loc children)) :
    ∀ t : ChargeTree, P t := by
  intro t
  match t with
  | .node q B J C_loc children =>
    apply hnode
    intro w hw
    have : sizeOf w < sizeOf (ChargeTree.node q B J C_loc children) := by
      have h1 := List.sizeOf_lt_of_mem hw
      simp only [ChargeTree.node.sizeOf_spec]
      omega
    exact ChargeTree.ind hnode w
termination_by t => sizeOf t

/-- **Bottom-up subtree projection absorption (`eq:tree`, Section 13.5)**:
for EVERY valid `ChargeTree` `t`,
`t.totalCharge ≤ t.totalPenalty 90 + (bandT t.rootQ)^60 * t.rootJ`! -/
theorem eq_tree_absorption (t : ChargeTree) (ht : t.Valid) :
    t.totalCharge ≤ t.totalPenalty 90 + (bandT t.rootQ) ^ (60 : ℕ) * t.rootJ := by
  induction t using ChargeTree.ind with
  | hnode q B J C_loc children ih =>
    unfold ChargeTree.Valid at ht
    rcases ht with ⟨hq, hB, hJ, _, hCloc, hlen, hch⟩
    simp only [ChargeTree.totalCharge, ChargeTree.totalPenalty, ChargeTree.rootQ, ChargeTree.rootJ]
    -- Apply IH to every child `w ∈ children`:
    have hch_sum : (children.map ChargeTree.totalCharge).sum ≤
        (children.map (ChargeTree.totalPenalty 90)).sum +
        (children.length : ℝ) * ((q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J))) := by
      have h1 : ∀ w ∈ children, w.totalCharge ≤ w.totalPenalty 90 + (q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J)) := by
        intro w hw
        have hih := ih w hw (hch w hw).1
        have hT60 := (hch w hw).2.1
        have hJw := (hch w hw).2.2
        have hJw_nn : 0 ≤ w.rootJ := by
          cases w with
          | node _ _ Jw _ _ =>
            have hv := (hch _ hw).1
            unfold ChargeTree.Valid at hv
            exact hv.2.2.1
        have hmul : (bandT w.rootQ) ^ (60 : ℕ) * w.rootJ ≤ (q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J)) :=
          mul_le_mul hT60 hJw hJw_nn (Nat.cast_nonneg q)
        linarith only [hih, hmul]
      clear ih hCloc hlen hch
      induction children with
      | nil => simp
      | cons w ws ihws =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hw1 := h1 w (List.mem_cons_self ..)
        have hws := ihws fun u hu => h1 u (List.mem_cons_of_mem _ hu)
        linarith only [hw1, hws]
    -- Show `100 * q^2 * T^4 ≤ T^50` and `2 * T^50 ≤ T^60 ≤ T^90`:
    have hT_ge : (2 : ℝ) ^ (1000 : ℕ) ≤ bandT q := bandT_ge_two_pow_1000 hq
    have hT_ge2 : (2 : ℝ) ≤ bandT q :=
      ((pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 1000))).trans hT_ge
    have hq_le_T : (q : ℝ) ≤ bandT q := by
      have h1 := (two_pow_bandL_bounds (q_pos_of_largeBandDim hq)).2
      have hL_le : bandL q ≤ (bandL q) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
      have h2 : (q : ℝ) ≤ (2 : ℝ) ^ (bandL q) := by simpa [Real.rpow_natCast] using h1
      have h3 : (2 : ℝ) ^ (bandL q) ≤ bandT q := by
        unfold bandT
        rw [← Real.rpow_natCast (2 : ℝ) (bandL q)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact_mod_cast hL_le
      exact h2.trans h3
    have h100_le_T : (100 : ℝ) ≤ bandT q :=
      ((by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 7 ≤ 1000))).trans hT_ge
    have hch_coeff : (children.length : ℝ) * ((q : ℝ) * (bandT q) ^ (4 : ℕ)) ≤ (bandT q) ^ (50 : ℕ) := by
      have h1 : (children.length : ℝ) * ((q : ℝ) * (bandT q) ^ (4 : ℕ)) ≤
          (100 * (q : ℝ)) * ((q : ℝ) * (bandT q) ^ (4 : ℕ)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
      have h2 : (100 * (q : ℝ)) * ((q : ℝ) * (bandT q) ^ (4 : ℕ)) ≤
          (bandT q * bandT q) * (bandT q * (bandT q) ^ (4 : ℕ)) := by
        refine mul_le_mul (mul_le_mul h100_le_T hq_le_T (Nat.cast_nonneg q) (by linarith only [hT_ge2]))
          (mul_le_mul_of_nonneg_right hq_le_T (by positivity)) (by positivity) (by positivity)
      have h3 : (bandT q * bandT q) * (bandT q * (bandT q) ^ (4 : ℕ)) = (bandT q) ^ (7 : ℕ) := by ring
      have h4 : (bandT q) ^ (7 : ℕ) ≤ (bandT q) ^ (50 : ℕ) :=
        pow_le_pow_right₀ (by linarith only [hT_ge2]) (by norm_num)
      exact (h1.trans h2).trans (h3.le.trans h4)
    have h2T50 : 2 * (bandT q) ^ (50 : ℕ) ≤ (bandT q) ^ (60 : ℕ) := by
      have h2_le : (2 : ℝ) ≤ (bandT q) ^ (10 : ℕ) :=
        hT_ge2.trans ((pow_one (bandT q)).symm.trans_le (pow_le_pow_right₀ (by linarith only [hT_ge2]) (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_right h2_le (by positivity : 0 ≤ (bandT q) ^ (50 : ℕ))
      rwa [show (bandT q) ^ (10 : ℕ) * (bandT q) ^ (50 : ℕ) = (bandT q) ^ (60 : ℕ) by ring] at hmul
    have hT60_le_T90 : (bandT q) ^ (60 : ℕ) ≤ (bandT q) ^ (90 : ℕ) :=
      pow_le_pow_right₀ (by linarith only [hT_ge2]) (by norm_num)
    have hBJ_nn : 0 ≤ B + J := add_nonneg hB hJ
    have hmul_ch : (children.length : ℝ) * ((q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J))) ≤
        (bandT q) ^ (50 : ℕ) * (B + J) := by
      have hrew : (children.length : ℝ) * ((q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J))) =
          ((children.length : ℝ) * ((q : ℝ) * (bandT q) ^ (4 : ℕ))) * (B + J) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hch_coeff hBJ_nn
    have hcomb : C_loc + (children.length : ℝ) * ((q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J))) ≤
        (bandT q) ^ (90 : ℕ) * B + (bandT q) ^ (60 : ℕ) * J := by
      calc C_loc + (children.length : ℝ) * ((q : ℝ) * ((bandT q) ^ (4 : ℕ) * (B + J)))
          ≤ (bandT q) ^ (50 : ℕ) * (B + J) + (bandT q) ^ (50 : ℕ) * (B + J) := add_le_add hCloc hmul_ch
        _ = (2 * (bandT q) ^ (50 : ℕ)) * (B + J) := by ring
        _ ≤ (bandT q) ^ (60 : ℕ) * (B + J) := mul_le_mul_of_nonneg_right h2T50 hBJ_nn
        _ = (bandT q) ^ (60 : ℕ) * B + (bandT q) ^ (60 : ℕ) * J := by ring
        _ ≤ (bandT q) ^ (90 : ℕ) * B + (bandT q) ^ (60 : ℕ) * J :=
            add_le_add (mul_le_mul_of_nonneg_right hT60_le_T90 hB) le_rfl
    linarith only [hch_sum, hcomb]

/-- **Root absorption corollary (Section 13.5)**:
when `t.Valid` and `t.rootJ = 0`, the negative nodal penalties `-T(q_{v'})^{100} B_{v'}` completely
absorb the entire subtree projection charge: `t.totalCharge - t.totalPenalty 100 ≤ 0`! -/
theorem eq_tree_absorption_root (t : ChargeTree) (ht : t.Valid) (hJ0 : t.rootJ = 0) :
    t.totalCharge - t.totalPenalty 100 ≤ 0 := by
  have habs := eq_tree_absorption t ht
  rw [hJ0, mul_zero, add_zero] at habs
  have hpen_le : ∀ s : ChargeTree, s.Valid → s.totalPenalty 90 ≤ s.totalPenalty 100 := by
    intro s hs
    induction s using ChargeTree.ind with
    | hnode q B _ _ children ih =>
      unfold ChargeTree.Valid at hs
      rcases hs with ⟨hq, hB, _, _, _, hlen, hch⟩
      simp only [ChargeTree.totalPenalty]
      have hT1 : (1 : ℝ) ≤ bandT q :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (bandT_ge_two_pow_1000 hq)
      have hhead : (bandT q) ^ (90 : ℕ) * B ≤ (bandT q) ^ (100 : ℕ) * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 (by norm_num)) hB
      have htail : (children.map (ChargeTree.totalPenalty 90)).sum ≤
          (children.map (ChargeTree.totalPenalty 100)).sum := by
        have h1 : ∀ w ∈ children, w.totalPenalty 90 ≤ w.totalPenalty 100 :=
          fun w hw => ih w hw (hch w hw).1
        clear ih hhead hch hlen
        induction children with
        | nil => simp
        | cons w ws ihws =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (h1 w (List.mem_cons_self ..))
            (ihws fun u hu => h1 u (List.mem_cons_of_mem _ hu))
      exact add_le_add hhead htail
  linarith only [habs, hpen_le t ht]

/-! ### Part 5: Total Dimension-Class Summation (`eq:interface` + `eq:boundary`, Section 14) -/

/-- Absolute constant bounding the total sum of dimension-class costs across ALL classes `l : ℕ`. -/
noncomputable def C_class_total : ℝ := C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (100 : ℕ) + 20000

lemma C_class_total_pos : 0 < C_class_total := by
  unfold C_class_total
  have h1 : 0 < C_prior_final := by
    unfold C_prior_final
    exact mul_pos C_prior_base_pos (pow_pos (by linarith only [C_prior_step_ge_one]) 4)
  positivity

private lemma sum_inv_sq_range_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    have htele : ∑ k ∈ Finset.range m, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
        1 - 1 / ((m + 1 : ℕ) : ℝ) := by
      induction m with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]; ring
    have hsplit : ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
        1 + ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ', add_comm]
      exact congrArg₂ (· + ·) (by norm_num) (Finset.sum_congr rfl fun k _ => by push_cast; ring)
    rw [hsplit]
    have hle : ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range m, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hdiff : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        field_simp [hk1.ne', hk2.ne']; push_cast; ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk2) ?_
      have h12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      nlinarith only [hk1, hk2, h12]
    have hinv_nn : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith only [hle, htele, hinv_nn]

private lemma logStar_le_natLog_add_one (n : ℕ) : logStar n ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · rw [logStar_le_two hn]; omega
    · push Not at hn
      rw [logStar_gt_two hn]
      have hih := ih (Nat.clog 2 n) (nat_clog_two_lt_self hn)
      by_cases hn8 : n < 8
      · have hc3 : Nat.clog 2 n ≤ 3 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
        have hls3 : logStar 3 ≤ 1 := by
          rw [logStar_gt_two (by decide)]
          have hc2 : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
          rw [logStar_le_two hc2]
        have hls_le1 : logStar (Nat.clog 2 n) ≤ 1 := (logStar_mono hc3).trans hls3
        have hlog1 : 1 ≤ Nat.log 2 n := by
          have := Nat.log_mono_right (b := 2) (show 2 ^ 1 ≤ n by omega)
          rwa [Nat.log_pow (by decide)] at this
        omega
      · push Not at hn8
        have hm3 : 3 ≤ Nat.log 2 n := by
          have := Nat.log_mono_right (b := 2) (show 2 ^ 3 ≤ n by omega)
          rwa [Nat.log_pow (by norm_num)] at this
        have h2m : ∀ m, 3 ≤ m → 2 * (m + 1) ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ihk => rw [pow_succ']; omega
        have hclog_le : Nat.clog 2 n * 2 ≤ n := by
          have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
            (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
          have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
          have h3 := h2m (Nat.log 2 n) hm3
          omega
        have hcpos : 1 ≤ Nat.clog 2 n := by
          by_contra h0; have hc0 : Nat.clog 2 n = 0 := by omega
          have := Nat.le_pow_clog Nat.one_lt_two n; rw [hc0] at this; omega
        have hdrop : Nat.log 2 (Nat.clog 2 n) + 1 ≤ Nat.log 2 n := by
          have h1 := Nat.log_mono_right (b := 2) hclog_le
          rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at h1
          exact h1
        omega

private lemma C_prior_final_le_two_pow_2_36 :
    C_prior_final ≤ (2 : ℝ) ^ ((2 ^ 36 : ℕ) : ℝ) := by
  unfold C_prior_final C_prior_base C_prior_step
  have hstep4 : ((10 : ℝ) ^ (80 : ℕ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (35 : ℝ)) := by
    have h1 : ((10 : ℝ) ^ (80 : ℕ)) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (320 : ℕ) := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 320
    have h2 : ((2 : ℝ) ^ (4 : ℕ)) ^ (320 : ℕ) = (2 : ℝ) ^ (1280 : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast]; norm_num
    rw [h2] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hmul : (2 : ℝ) ^ ((2 : ℝ) ^ (35 : ℝ)) * ((10 : ℝ) ^ (80 : ℕ)) ^ (4 : ℕ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (35 : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) ^ (35 : ℝ)) :=
    mul_le_mul_of_nonneg_left hstep4 (by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  have hexp : (2 : ℝ) ^ (35 : ℝ) + (2 : ℝ) ^ (35 : ℝ) = ((2 ^ 36 : ℕ) : ℝ) := by norm_num
  rwa [hexp] at hmul

/-- **Total Dimension-Class Summation (`eq:interface` + `eq:boundary`, Section 14)**:
for ANY finite upper bound `L_max : ℕ` and ANY `d : ℕ`:
`∑_{l < L_max} C_prior_final^{1 + logStar (2 + 2^{l+1})} * ((classB l)^{-2} * (9600/(1+l)^{256} + 64/(1+l)^{4000} + 2/2^l) + classB l) * d ≤ C_class_total * d`! -/
theorem eq_class_sum_total (L_max d : ℕ) :
    ∑ l ∈ Finset.range L_max,
        C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
        ((classB l) ^ (-2 : ℤ) *
          (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
           2 / (2 : ℝ) ^ l) +
         classB l) * (d : ℝ) ≤
      C_class_total * (d : ℝ) := by
  have hC1 : 1 ≤ C_prior_final := by
    unfold C_prior_final
    have hbase : 1 ≤ C_prior_base := Real.one_le_rpow (by norm_num) (by positivity)
    exact one_le_mul_of_one_le_of_one_le hbase (one_le_pow₀ C_prior_step_ge_one)
  -- Elementary bound `(1 + l)^12 ≤ 2^84 * 2^l` for ALL `l`, and `(1 + l)^12 ≤ 2^l` for `l ≥ 100`:
  have hpow12_big : ∀ l : ℕ, 100 ≤ l → (1 + l) ^ 12 ≤ 2 ^ l := fun l hl => by
    have h := pow12_lt_two_pow hl
    have hle : (1 + l) ^ 12 ≤ (l + 4) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    omega
  have hpow12_all : ∀ l : ℕ, (1 + l) ^ 12 ≤ 2 ^ 84 * 2 ^ l := fun l => by
    by_cases hl : 100 ≤ l
    · exact (hpow12_big l hl).trans (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 : 1 + l ≤ 2 ^ 7 := by omega
      have h2 : (1 + l) ^ 12 ≤ (2 ^ 7) ^ 12 := Nat.pow_le_pow_left h1 12
      rw [← pow_mul] at h2
      exact h2.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow l 2 (by norm_num)))
  -- Per-class geometric term bound:
  -- For ALL `l`: bracket `≤ (9665 + 2 * 2^84) / (1 + l)^4`; for `l ≥ 100`: bracket `≤ 9667 / (1 + l)^4`!
  have hbr_le : ∀ l : ℕ,
      (classB l) ^ (-2 : ℤ) *
        (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
         64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
         2 / (2 : ℝ) ^ l) +
       classB l ≤
      (if 100 ≤ l then (9667 : ℝ) else 9665 + 2 * (2 : ℝ) ^ (84 : ℕ)) / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := fun l => by
    have hl1 : (1 : ℝ) ≤ ((1 + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + l)
    have hl_pos : (0 : ℝ) < ((1 + l : ℕ) : ℝ) := by linarith only [hl1]
    have hcb : classB l = 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      unfold classB
      rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) by rfl, one_div]
    have hcb_inv : (classB l) ^ (-2 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) := by
      unfold classB; rw [← zpow_mul]; norm_num
    rw [hcb_inv, hcb]
    have ht1 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ)) ≤
        9600 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      have h256 : ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (248 : ℕ) := by
        rw [show (256 : ℕ) = 8 + 248 by decide, pow_add]
      rw [h256, mul_div_assoc', mul_div_mul_left _ _ (pow_pos hl_pos 8).ne']
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hl_pos 4) (pow_le_pow_right₀ hl1 (by decide))
    have ht2 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ)) ≤
        64 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      have h4000 : ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (3992 : ℕ) := by
        rw [show (4000 : ℕ) = 8 + 3992 by decide, pow_add]
      rw [h4000, mul_div_assoc', mul_div_mul_left _ _ (pow_pos hl_pos 8).ne']
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hl_pos 4) (pow_le_pow_right₀ hl1 (by decide))
    have ht3 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (2 / (2 : ℝ) ^ l) ≤
        (if 100 ≤ l then (2 : ℝ) else 2 * (2 : ℝ) ^ (84 : ℕ)) / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      split_ifs with hl
      · have h12 : ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ l := by exact_mod_cast hpow12_big l hl
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hrew : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * 2 * ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = 2 * ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) := by ring
        rw [hrew]; linarith only [h12]
      · have h12 : ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ (84 : ℕ) * (2 : ℝ) ^ l := by
          exact_mod_cast hpow12_all l
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hrew : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * 2 * ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = 2 * ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) := by ring
        rw [hrew]; linarith only [h12]
    split_ifs at ht3 ⊢
    · have hadd := add_le_add (add_le_add ht1 ht2) ht3
      ring_nf at hadd ⊢; linarith only [hadd]
    · have hadd := add_le_add (add_le_add ht1 ht2) ht3
      ring_nf at hadd ⊢; linarith only [hadd]
  -- Split `l` by `Nat.log 2 (1 + l) < 2 ^ 44` (low classes) vs `2 ^ 44 ≤ Nat.log 2 (1 + l)` (high classes)!
  -- Notice we NEVER even construct the giant integer `2 ^ (2 ^ 44)`!
  have hlow_ls : ∀ l : ℕ, Nat.log 2 (1 + l) < 2 ^ 44 → 1 + logStar (2 + 2 ^ (l + 1)) ≤ 8 := fun l hl => by
    have h1 : 2 + 2 ^ (l + 1) ≤ 2 ^ (l + 2) := by
      have h2 : 2 ≤ 2 ^ (l + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ']; omega
    have hc1 : Nat.clog 2 (2 + 2 ^ (l + 1)) ≤ l + 2 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1
    have hgt1 : 2 < 2 + 2 ^ (l + 1) := by
      have := Nat.one_le_pow (l + 1) 2 (by norm_num); omega
    have hstep1 : logStar (2 + 2 ^ (l + 1)) ≤ 1 + logStar (l + 2) := by
      rw [logStar_gt_two hgt1]; exact Nat.add_le_add_left (logStar_mono hc1) 1
    -- Step down `logStar (l + 2)` via `Nat.clog 2`:
    have hc2 : Nat.clog 2 (l + 2) ≤ 2 ^ 44 + 1 := by
      have h1 : Nat.clog 2 (l + 2) ≤ Nat.log 2 (l + 2) + 1 :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two (l + 2)).le
      have h2 : Nat.log 2 (l + 2) ≤ Nat.log 2 ((1 + l) * 2) := Nat.log_mono_right (by omega)
      rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at h2
      omega
    have hls2 : logStar (l + 2) ≤ 1 + logStar (2 ^ 44 + 1) := by
      by_cases h2 : l + 2 ≤ 2
      · rw [logStar_le_two h2]; omega
      · rw [logStar_gt_two (by omega)]; exact Nat.add_le_add_left (logStar_mono hc2) 1
    have h44 : 2 ^ 44 + 1 ≤ 2 ^ 45 := by
      have h1 : 2 ^ 45 = 2 * 2 ^ 44 := by rw [pow_succ']
      have h2 : 1 ≤ 2 ^ 44 := Nat.one_le_pow 44 2 (by norm_num)
      omega
    have hls45 : logStar (2 ^ 44 + 1) ≤ 5 := by
      have hstepA : logStar (2 ^ 44 + 1) ≤ 1 + logStar 45 := by
        have hgt : 2 < 2 ^ 44 + 1 := by
          have : 2 ≤ 2 ^ 44 := (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          omega
        rw [logStar_gt_two hgt]
        exact Nat.add_le_add_left (logStar_mono ((Nat.clog_le_iff_le_pow (by norm_num)).mpr h44)) 1
      have h45 : logStar 45 ≤ 4 := by
        have hc45 : Nat.clog 2 45 ≤ 6 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
        have hc6 : Nat.clog 2 6 ≤ 3 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
        have hc3 : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
        have h1 : logStar 45 ≤ 1 + logStar 6 := by
          rw [logStar_gt_two (by decide)]; exact Nat.add_le_add_left (logStar_mono hc45) 1
        have h2 : logStar 6 ≤ 1 + logStar 3 := by
          rw [logStar_gt_two (by decide)]; exact Nat.add_le_add_left (logStar_mono hc6) 1
        have h3 : logStar 3 ≤ 1 + logStar 2 := by
          rw [logStar_gt_two (by decide)]; exact Nat.add_le_add_left (logStar_mono hc3) 1
        have h4 : logStar 2 = 0 := logStar_le_two le_rfl
        omega
      omega
    omega
  have hhigh_C : ∀ l : ℕ, 2 ^ 44 ≤ Nat.log 2 (1 + l) →
      C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) ≤ ((1 + l : ℕ) : ℝ) := fun l hl => by
    set u := Nat.log 2 (1 + l)
    have hu_ge : 2 ^ 44 ≤ u := hl
    have h1 : 2 + 2 ^ (l + 1) ≤ 2 ^ (l + 2) := by
      have : 2 ≤ 2 ^ (l + 1) := (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ']; omega
    have hgt1 : 2 < 2 + 2 ^ (l + 1) := by have := Nat.one_le_pow (l + 1) 2 (by norm_num); omega
    have hls_step1 : logStar (2 + 2 ^ (l + 1)) ≤ 1 + logStar (l + 2) := by
      rw [logStar_gt_two hgt1]
      exact Nat.add_le_add_left (logStar_mono ((Nat.clog_le_iff_le_pow (by norm_num)).mpr h1)) 1
    have hl2_le : l + 2 ≤ 2 ^ (u + 2) := by
      have hlt : 1 + l < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) (1 + l)
      have h2 : 2 ^ (u + 2) = 2 * 2 ^ (u + 1) := by rw [pow_succ']
      have hpos : 1 ≤ 2 ^ (u + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hls_step2 : logStar (l + 2) ≤ 1 + logStar (u + 2) := by
      by_cases h2 : l + 2 ≤ 2
      · rw [logStar_le_two h2]; omega
      · rw [logStar_gt_two (by omega)]
        exact Nat.add_le_add_left (logStar_mono ((Nat.clog_le_iff_le_pow (by norm_num)).mpr hl2_le)) 1
    have hls_u := logStar_le_natLog_add_one (u + 2)
    have hls_tot : 1 + logStar (2 + 2 ^ (l + 1)) ≤ 4 + Nat.log 2 (u + 2) := by omega
    -- Show `2^36 * (4 + Nat.log 2 (u + 2)) ≤ u` by 4-line induction on `k = Nat.log 2 (u + 2) ≥ 44`!
    set k := Nat.log 2 (u + 2)
    have hk_ge : 44 ≤ k := by
      have := Nat.log_mono_right (b := 2) (show 2 ^ 44 ≤ u + 2 by omega)
      rwa [Nat.log_pow (by norm_num)] at this
    have hdom_all : ∀ k' : ℕ, 44 ≤ k' → 2 ^ 36 * (4 + k') + 2 ≤ 2 ^ k' := by
      intro k' hk'
      induction k', hk' using Nat.le_induction with
      | base =>
        have h1 : 2 ^ 44 = 256 * 2 ^ 36 := by
          rw [show (44 : ℕ) = 8 + 36 by norm_num, pow_add]; norm_num
        have h2 : 2 ≤ 2 ^ 36 := (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
        have h3 : 2 ^ 36 * (4 + 44) = 48 * 2 ^ 36 := by ring
        omega
      | succ m hm ihm =>
        have h36 : 2 ^ 36 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ']
        have hrew : 2 ^ 36 * (4 + (m + 1)) = 2 ^ 36 * (4 + m) + 2 ^ 36 := by ring
        omega
    have hk_dom : 2 ^ 36 * (4 + k) + 2 ≤ 2 ^ k := hdom_all k hk_ge
    have hk_le_u2 : 2 ^ k ≤ u + 2 := Nat.pow_log_le_self 2 (by omega)
    have hexp_le : 2 ^ 36 * (1 + logStar (2 + 2 ^ (l + 1))) ≤ u := by
      have h1 : 2 ^ 36 * (1 + logStar (2 + 2 ^ (l + 1))) ≤ 2 ^ 36 * (4 + k) :=
        Nat.mul_le_mul_left (2 ^ 36) hls_tot
      omega
    calc C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1)))
        ≤ ((2 : ℝ) ^ ((2 ^ 36 : ℕ) : ℝ)) ^ (1 + logStar (2 + 2 ^ (l + 1))) :=
          pow_le_pow_left₀ (by linarith only [hC1]) C_prior_final_le_two_pow_2_36 _
      _ = (2 : ℝ) ^ (((2 ^ 36 * (1 + logStar (2 + 2 ^ (l + 1))) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 ^ 36 : ℕ) : ℝ)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rfl
      _ ≤ (2 : ℝ) ^ (u : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexp_le)
      _ = ((2 ^ u : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ ((1 + l : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : 1 + l ≠ 0)
  -- Per-term bound `≤ (C_prior_final ^ 8 * 2^99 + 10000) / (1 + l)^2 * d` for EVERY `l : ℕ`!
  have hterm : ∀ l : ℕ,
      C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
        ((classB l) ^ (-2 : ℤ) *
          (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
           2 / (2 : ℝ) ^ l) +
         classB l) ≤
      (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) := fun l => by
    have hl1 : (1 : ℝ) ≤ ((1 + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + l)
    have hl_eq : ((1 + l : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    have hbr := hbr_le l
    by_cases hlow : Nat.log 2 (1 + l) < 2 ^ 44
    · have hC_le : C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) ≤ C_prior_final ^ (8 : ℕ) :=
        pow_le_pow_right₀ hC1 (hlow_ls l hlow)
      have hbr_num : (if 100 ≤ l then (9667 : ℝ) else 9665 + 2 * (2 : ℝ) ^ (84 : ℕ)) ≤ (2 : ℝ) ^ (99 : ℕ) := by
        split_ifs <;> norm_num
      have hbr2 : (classB l) ^ (-2 : ℤ) *
          (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
           2 / (2 : ℝ) ^ l) + classB l ≤ (2 : ℝ) ^ (99 : ℕ) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) := by
        have hpow24 : ((1 + l : ℕ) : ℝ) ^ (2 : ℕ) ≤ ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_right₀ hl1 (by norm_num)
        calc _ ≤ (if 100 ≤ l then (9667 : ℝ) else 9665 + 2 * (2 : ℝ) ^ (84 : ℕ)) / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := hbr
          _ ≤ (2 : ℝ) ^ (99 : ℕ) / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) :=
              div_le_div_of_nonneg_right hbr_num (by positivity)
          _ ≤ (2 : ℝ) ^ (99 : ℕ) / ((1 + l : ℕ) : ℝ) ^ (2 : ℕ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow24
          _ = (2 : ℝ) ^ (99 : ℕ) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) := by rw [hl_eq, mul_one_div]
      have hbr_nn : 0 ≤ (classB l) ^ (-2 : ℤ) *
          (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
           2 / (2 : ℝ) ^ l) + classB l := by
        unfold classB; positivity
      calc _ ≤ C_prior_final ^ (8 : ℕ) * ((2 : ℝ) ^ (99 : ℕ) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul hC_le hbr2 hbr_nn (by positivity)
        _ ≤ (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
    · push Not at hlow
      have hl100 : 100 ≤ l := by
        by_contra hlt; push Not at hlt
        have h1 : 1 + l < 2 ^ 7 := by omega
        have h2 : Nat.log 2 (1 + l) < 7 := Nat.log_lt_of_lt_pow (by omega) h1
        have h3 : 7 ≤ 2 ^ 44 := (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
        omega
      rw [ite_eq_left hl100] at hbr
      have hC_le := hhigh_C l hlow
      have hbr_nn : 0 ≤ (classB l) ^ (-2 : ℤ) *
          (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
           2 / (2 : ℝ) ^ l) + classB l := by
        unfold classB; positivity
      have hpow3 : ((1 + l : ℕ) : ℝ) ^ (2 : ℕ) ≤ ((1 + l : ℕ) : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_right₀ hl1 (by norm_num)
      calc _ ≤ ((1 + l : ℕ) : ℝ) * (9667 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ)) :=
            mul_le_mul hC_le hbr hbr_nn (by positivity)
        _ = 9667 / ((1 + l : ℕ) : ℝ) ^ (3 : ℕ) := by
            have h4 : ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = ((1 + l : ℕ) : ℝ) * ((1 + l : ℕ) : ℝ) ^ (3 : ℕ) := by ring
            rw [h4, mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
        _ ≤ 10000 / ((1 + l : ℕ) : ℝ) ^ (2 : ℕ) :=
            (div_le_div_of_nonneg_right (by norm_num : (9667 : ℝ) ≤ 10000) (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow3)
        _ = 10000 * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) := by rw [hl_eq, mul_one_div]
        _ ≤ (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) by positivity]) (by positivity)
  calc ∑ l ∈ Finset.range L_max,
          C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
          ((classB l) ^ (-2 : ℤ) *
            (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
             64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
             2 / (2 : ℝ) ^ l) +
           classB l) * (d : ℝ)
      ≤ ∑ l ∈ Finset.range L_max,
          ((C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * (1 / ((l + 1 : ℕ) : ℝ) ^ 2)) * (d : ℝ) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hterm l) (Nat.cast_nonneg d)
    _ = (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) *
          (∑ l ∈ Finset.range L_max, (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2) * (d : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * 2 * (d : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two L_max) (by positivity))
          (Nat.cast_nonneg d)
    _ = C_class_total * (d : ℝ) := by
        unfold C_class_total
        have h2 : (2 : ℝ) ^ (99 : ℕ) * 2 = (2 : ℝ) ^ (100 : ℕ) := by norm_num
        linarith only [show (C_prior_final ^ (8 : ℕ) * (2 : ℝ) ^ (99 : ℕ) + 10000) * 2 * (d : ℝ) =
          (C_prior_final ^ (8 : ℕ) * ((2 : ℝ) ^ (99 : ℕ) * 2) + 20000) * (d : ℝ) by ring, h2]

end SharpSteinitz
