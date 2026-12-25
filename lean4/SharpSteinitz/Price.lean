module

public import SharpSteinitz.Spec
public import SharpSteinitz.Hats
public import SharpSteinitz.PriceScalar

@[expose] public section

/-!
# Section 3 (Part B): Nested-Subspace Price Potential, Variation, Extended Space, and Filtration Summation

Formalizes Section 3 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **1D curve calculus for `restrictedInv H (B s)`** and `tr(W(s) P(H, B(s)))` (1st and 2nd
  derivatives via the exact resolvent identity).
- **Base price potential `baseGamma Λ H u`, `baseG Λ H u`, `baseDelta Λ H K u`** (Eq. (eq:price)),
  minimizer existence, uniqueness of optimal `P_*(u)`, continuity, and `eq_pricemax`
  (`0 ≤ dim H - dim K ≤ Δ ≤ G ≤ 2431 d`).
- **Lemma 4 (`lem_variation`, Variation of the price)**: `C¹` regularity on `u > 1`, exact gradient
  formula `∂_j G = w'(u_j) P_{jj} - a'(u_j) (P W P)_{jj}`, gradient bound `|∂_j G| ≤ 1029 / g(u_j)^2`,
  and two-sided tangent remainder bound `|G(v) - G(u) - ∇G(u)·(v - u)| ≤ 1000 ∑ D_φ(u_j, v_j)`
  (`u > 1, v ≥ 1`).
- **Forward and reverse law-change comparisons** (`eq_lawchange`, `eq_lawchange_rev`) paying
  `Δ(H, K; μ)` by `Δ(H, K; ν) + E(ν, μ)` and conversely with the *same* forward remainder `E(ν, μ)`.
- **Additional linear coordinates** (`extGamma`, `extG`, `extDelta`, Eq. (eq:extended)), effective
  quadratic form reduction `extGamma_eq_baseGamma` (immediately lifting Lemma 4, `eq_pricemax`,
  `eq_lawchange`, and `eq_lawchange_rev` to arbitrary ambient dimension `m`), and output-preserving
  seminorm-increasing monotonicity (`extGamma_le_of_output_preserving`).
- **Summation under conditioning** (`eq_filtration`, `eq_filtration_stopped`, Section 3.4),
  definitions of `costCb` (`C_b`, Eq. (eq:cost)) and `costIb` (`I_b`, Eq. (eq:individual)), and
  the selected-subcollection bound `eq_selected` (`≤ C (b^{-2} r + b d)`).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Matrix Inverse Continuity and 1D Curve Calculus for `restrictedInv` -/

/-- Continuity of `M ↦ M⁻¹` at any invertible matrix `M : Matrix (Fin r) (Fin r) ℝ`. -/
lemma continuousAt_matrix_inv {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hdet : M.det ≠ 0) :
    ContinuousAt (fun A : Matrix (Fin r) (Fin r) ℝ => A⁻¹) M := by
  -- Use `A⁻¹ = (det A)⁻¹ • adjugate A` on the open neighborhood `{A | A.det ≠ 0}`!
  have hopen : IsOpen {A : Matrix (Fin r) (Fin r) ℝ | A.det ≠ 0} :=
    isOpen_ne.preimage continuous_id.matrix_det
  have hmem : {A : Matrix (Fin r) (Fin r) ℝ | A.det ≠ 0} ∈ nhds M :=
    hopen.mem_nhds hdet
  have heq : (fun A : Matrix (Fin r) (Fin r) ℝ => A⁻¹) =ᶠ[nhds M]
      (fun A : Matrix (Fin r) (Fin r) ℝ => (A.det)⁻¹ • A.adjugate) := by
    filter_upwards [hmem] with A hA
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [continuousAt_congr heq]
  have hadj : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => A.adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hrew : (fun A : Matrix (Fin r) (Fin r) ℝ => A.adjugate i j) =
        fun A => (Matrix.of fun a b => if a = j then Pi.single i (1 : ℝ) b else A a b).det := by
      ext A; rw [Matrix.adjugate_apply]; congr 1; ext a b
      by_cases h : a = j
      · subst h; simp [Matrix.updateRow_self]
      · simp [h]
    rw [hrew]
    refine continuous_id.matrix_det.comp (continuous_pi fun a => continuous_pi fun b => ?_)
    by_cases haj : a = j
    · simp only [Matrix.of_apply, haj, ↓reduceIte]; exact continuous_const
    · simp only [Matrix.of_apply, haj, ↓reduceIte]; exact (continuous_apply b).comp (continuous_apply a)
  exact ((continuous_id.matrix_det.continuousAt.inv₀ hdet).smul hadj.continuousAt)

/-- Continuity of `B ↦ restrictedInv H B` at any `B` with `PosDefOn H B`. -/
lemma continuousAt_restrictedInv {m : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn H B) :
    ContinuousAt (fun A : Matrix (Fin m) (Fin m) ℝ => restrictedInv H A) B := by
  let U := subspaceBasisMat H
  have hM_pd := restrictedInv_inner_posDef hB
  have hcomp_cont : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => Uᵀ * A * U) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hinv_cont : ContinuousAt (fun A : Matrix (Fin m) (Fin m) ℝ => (Uᵀ * A * U)⁻¹) B :=
    (continuousAt_matrix_inv hM_pd.det_pos.ne').comp (f := fun A => Uᵀ * A * U) hcomp_cont.continuousAt
  have hmul_cont : Continuous (fun X : Matrix (Fin (Module.finrank ℝ H)) (Fin (Module.finrank ℝ H)) ℝ => U * X * Uᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  unfold restrictedInv
  exact hmul_cont.continuousAt.comp (f := fun A => (Uᵀ * A * U)⁻¹) hinv_cont

/-- Exact 1st derivative of `s ↦ restrictedInv H (B s)` along any smooth curve of symmetric matrices
strictly positive definite on `H`: `P'(s₀) = -P(s₀) B'(s₀) P(s₀)` (Section 3.2). -/
lemma hasDerivAt_restrictedInv {m : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (B : ℝ → Matrix (Fin m) (Fin m) ℝ) (B' : Matrix (Fin m) (Fin m) ℝ) {s₀ : ℝ}
    (hpos_ev : ∀ᶠ s in nhds s₀, PosDefOn H (B s))
    (hB_deriv : ∀ i j : Fin m, HasDerivAt (fun s => B s i j) (B' i j) s₀) :
    ∀ i j : Fin m,
      HasDerivAt (fun s => restrictedInv H (B s) i j)
        (-(restrictedInv H (B s₀) * B' * restrictedInv H (B s₀)) i j) s₀ := by
  intro i j
  have hB0 : PosDefOn H (B s₀) := hpos_ev.self_of_nhds
  have hB_cont : ContinuousAt B s₀ :=
    continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => (hB_deriv a b).continuousAt
  have hP_cont : ContinuousAt (fun s => restrictedInv H (B s)) s₀ :=
    (continuousAt_restrictedInv H hB0).comp hB_cont
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq :
      (fun s => slope (fun t => restrictedInv H (B t) i j) s₀ s) =ᶠ[nhdsWithin s₀ {s₀}ᶜ]
      (fun s => -∑ a : Fin m, ∑ b : Fin m,
        restrictedInv H (B s₀) i a * slope (fun t => B t a b) s₀ s * restrictedInv H (B s) b j) := by
    filter_upwards [nhdsWithin_le_nhds hpos_ev, self_mem_nhdsWithin] with s hBs hne
    have hres := restrictedInv_resolvent hB0 hBs
    have hrij := congrFun (congrFun hres i) j
    simp only [slope_def_field, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hrij ⊢
    rw [hrij, neg_div, Finset.sum_div]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  -- Rewrite the target value as `-∑_a ∑_b P(s₀)_{ia} * B'_{ab} * P(s₀)_{bj}`!
  have htarget : -(restrictedInv H (B s₀) * B' * restrictedInv H (B s₀)) i j =
      -∑ a : Fin m, ∑ b : Fin m, restrictedInv H (B s₀) i a * B' a b * restrictedInv H (B s₀) b j := by
    simp only [Matrix.mul_apply]
    congr 1
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  -- Actually `Finset.sum_comm` swaps `a` and `b` cleanly!
  have hlim : Filter.Tendsto
      (fun s => -∑ a : Fin m, ∑ b : Fin m,
        restrictedInv H (B s₀) i a * slope (fun t => B t a b) s₀ s * restrictedInv H (B s) b j)
      (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (-∑ a : Fin m, ∑ b : Fin m,
        restrictedInv H (B s₀) i a * B' a b * restrictedInv H (B s₀) b j)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ => ?_)
    have hsB : Filter.Tendsto (slope (fun t => B t a b) s₀) (nhdsWithin s₀ {s₀}ᶜ) (nhds (B' a b)) :=
      hasDerivAt_iff_tendsto_slope.mp (hB_deriv a b)
    have hcont_bj : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M b j) :=
      (continuous_apply j).comp (continuous_apply b)
    have hsP : Filter.Tendsto (fun s => restrictedInv H (B s) b j) (nhdsWithin s₀ {s₀}ᶜ)
        (nhds (restrictedInv H (B s₀) b j)) :=
      (hcont_bj.continuousAt.comp hP_cont).tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.mul hsB).mul hsP
  rw [htarget]
  exact hlim.congr' hslope_eq.symm

/-- Exact 1st and 2nd derivatives of `s ↦ tr(W(s) * P(H, B(s)))` along a `C²` curve! -/
lemma hasDerivAt_trace_W_P {m : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (W W' W'' B B' B'' : ℝ → Matrix (Fin m) (Fin m) ℝ) {s₀ : ℝ}
    (hpos_ev : ∀ᶠ s in nhds s₀, PosDefOn H (B s))
    (hW1 : ∀ᶠ s in nhds s₀, ∀ i j, HasDerivAt (fun t => W t i j) (W' s i j) s)
    (hW2 : ∀ i j, HasDerivAt (fun t => W' t i j) (W'' s₀ i j) s₀)
    (hB1 : ∀ᶠ s in nhds s₀, ∀ i j, HasDerivAt (fun t => B t i j) (B' s i j) s)
    (hB2 : ∀ i j, HasDerivAt (fun t => B' t i j) (B'' s₀ i j) s₀) :
    let P := fun s => restrictedInv H (B s)
    let f := fun s => (W s * P s).trace
    let f' := fun s => (W' s * P s).trace - (W s * P s * B' s * P s).trace
    HasDerivAt f (f' s₀) s₀ ∧
    HasDerivAt f'
      ((W'' s₀ * P s₀).trace - (W s₀ * P s₀ * B'' s₀ * P s₀).trace -
        2 * (W' s₀ * P s₀ * B' s₀ * P s₀).trace +
        2 * (W s₀ * P s₀ * B' s₀ * P s₀ * B' s₀ * P s₀).trace) s₀ := by
  intro P f f'
  have hP_d : ∀ i j, HasDerivAt (fun t => P t i j) (-(P s₀ * B' s₀ * P s₀) i j) s₀ :=
    hasDerivAt_restrictedInv H B (B' s₀) hpos_ev (hB1.self_of_nhds)
  -- Helper: matrix product rule for `HasDerivAt` entrywise!
  have hmat_mul : ∀ (A A' C C' : ℝ → Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, HasDerivAt (fun t => A t i j) (A' s₀ i j) s₀) →
      (∀ i j, HasDerivAt (fun t => C t i j) (C' s₀ i j) s₀) →
      ∀ i j, HasDerivAt (fun t => (A t * C t) i j) ((A' s₀ * C s₀ + A s₀ * C' s₀) i j) s₀ := by
    intro A A' C C' hA hC i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA i k).mul (hC k j)
    simpa [Finset.sum_add_distrib] using hsum
  have htr_d : ∀ (A A' : ℝ → Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, HasDerivAt (fun t => A t i j) (A' s₀ i j) s₀) →
      HasDerivAt (fun t => (A t).trace) (A' s₀).trace s₀ := fun A A' hA => by
    simp only [Matrix.trace, Matrix.diag]
    exact HasDerivAt.fun_sum fun i _ => hA i i
  -- Derivative of `W * P`: `W' * P - W * P * B' * P`!
  have hWP_d := hmat_mul W W' P (fun s => -(P s * B' s * P s)) (hW1.self_of_nhds) hP_d
  have hf1 : HasDerivAt f (f' s₀) s₀ := by
    have h := htr_d (fun s => W s * P s) (fun s => W' s * P s + W s * (-(P s * B' s * P s))) hWP_d
    convert h using 1
    dsimp only [f']
    rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  refine ⟨hf1, ?_⟩
  -- Derivative of `f'`: term 1 is `(W' * P).trace`, term 2 is `(W * P * B' * P).trace`!
  have hT1_d : HasDerivAt (fun s => (W' s * P s).trace)
      ((W'' s₀ * P s₀).trace - (W' s₀ * P s₀ * B' s₀ * P s₀).trace) s₀ := by
    have h := htr_d (fun s => W' s * P s) (fun s => W'' s * P s + W' s * (-(P s * B' s * P s)))
      (hmat_mul W' W'' P (fun s => -(P s * B' s * P s)) hW2 hP_d)
    convert h using 1
    rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  have hWPB_d := hmat_mul (fun s => W s * P s) (fun s => W' s * P s + W s * (-(P s * B' s * P s)))
    B' B'' hWP_d hB2
  have hWPBP_d := hmat_mul (fun s => W s * P s * B' s)
    (fun s => (W' s * P s + W s * (-(P s * B' s * P s))) * B' s + (W s * P s) * B'' s)
    P (fun s => -(P s * B' s * P s)) hWPB_d hP_d
  have hT2_d := htr_d (fun s => W s * P s * B' s * P s)
    (fun s => ((W' s * P s + W s * -(P s * B' s * P s)) * B' s + W s * P s * B'' s) * P s +
      W s * P s * B' s * -(P s * B' s * P s)) hWPBP_d
  have hcomb := hT1_d.sub hT2_d
  convert hcomb using 1
  simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg,
    Matrix.mul_assoc]
  ring

/-! ### Part 2: Base Price Potential `baseGamma`, `baseG`, `baseDelta`, and `eq:pricemax` -/

/-- Matrix `B(u, t) = diag(a(u) + t) + d • Λ` (Eq. (eq:price)). -/
noncomputable def priceB {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ) (u t : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j => priceA (u j) + t j) + (d : ℝ) • Λ

lemma priceB_posDef {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    {u t : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) (ht : ∀ j, 0 ≤ t j) :
    (priceB Λ u t).PosDef := by
  have hD : (Matrix.diagonal (fun j => priceA (u j) + t j)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => by linarith [priceA_pos (hu j), ht j]
  exact hD.add_posSemidef (hΛ.smul (Nat.cast_nonneg d))

/-- Diagonal minimization objective `∑ t_j + tr(W(u) * P(H, B(u, t)))` (Eq. (eq:price)). -/
noncomputable def priceObj {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H : Submodule ℝ (Fin d → ℝ)) (u t : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, t j) + (Matrix.diagonal (fun j => priceW (u j)) * restrictedInv H (priceB Λ u t)).trace

/-- Optimal `Γ_Λ(H, u) = inf_{t ≥ 0} priceObj Λ H u t`. -/
noncomputable def baseGamma {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H : Submodule ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  sInf (priceObj Λ H u '' {t : Fin d → ℝ | ∀ j, 0 ≤ t j})

/-- Price potential `G_Λ(H, u) = dim H + Γ_Λ(H, u)` (Eq. (eq:price)). -/
noncomputable def baseG {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H : Submodule ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  (Module.finrank ℝ H : ℝ) + baseGamma Λ H u

/-- Price drop `Δ_Λ(H, K; u) = G_Λ(H, u) - G_Λ(K, u)` (Section 3.1). -/
noncomputable def baseDelta {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H K : Submodule ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  baseG Λ H u - baseG Λ K u

lemma trace_diag_mul_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) :
    0 ≤ (Matrix.diagonal w * P).trace := by
  have heq : (Matrix.diagonal w * P).trace = ∑ j : Fin d, w j * P j j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (hw j) ?_
  have h1 := hP.dotProduct_mulVec_nonneg (Pi.single j 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1

lemma priceObj_zero_le {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    priceObj Λ H u 0 ≤ 810 * ∑ j : Fin d, u j := by
  unfold priceObj
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
  have htr : (Matrix.diagonal (fun j => priceW (u j)) * restrictedInv H (priceB Λ u 0)).trace =
      ∑ j : Fin d, priceW (u j) * restrictedInv H (priceB Λ u 0) j j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hB0 : PosDefOn H (priceB Λ u 0) := posDefOn_of_posDef H (priceB_posDef hΛ hu (fun _ => le_rfl))
  have hPjj : restrictedInv H (priceB Λ u 0) j j ≤ (priceA (u j))⁻¹ := by
    refine restrictedInv_le_inv_diag hB0 (fun i => priceA_pos (hu i)) (fun h _ => ?_) j
    dsimp only [priceB]
    rw [Matrix.add_mulVec, dotProduct_add]
    have hD : dotProduct h ((Matrix.diagonal (fun i => priceA (u i) + (0 : Fin d → ℝ) i)).mulVec h) =
        ∑ i : Fin d, priceA (u i) * (h i) ^ 2 := by
      simp only [Pi.zero_apply, add_zero, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hΛnn : 0 ≤ dotProduct h (((d : ℝ) • Λ).mulVec h) :=
      (hΛ.smul (Nat.cast_nonneg d)).dotProduct_mulVec_nonneg h
    linarith
  calc priceW (u j) * restrictedInv H (priceB Λ u 0) j j
      ≤ priceW (u j) * (priceA (u j))⁻¹ := mul_le_mul_of_nonneg_left hPjj (priceW_pos (hu j)).le
    _ = priceW (u j) / priceA (u j) := (div_eq_mul_inv _ _).symm
    _ ≤ 810 * u j := priceW_div_priceA_le (hu j)

lemma continuousOn_priceObj_pair {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) => priceObj Λ H p.1 p.2)
      {p | (∀ j, 1 ≤ p.1 j) ∧ (∀ j, 0 ≤ p.2 j)} := by
  intro p hp
  rcases p with ⟨u, t⟩
  rcases hp with ⟨hu, ht⟩
  have hB_pd := priceB_posDef hΛ hu ht
  have hcoord_u : ∀ i : Fin d, ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i) (u, t) :=
    fun i => ((continuous_apply i).comp continuous_fst).continuousAt
  have hcoord_t : ∀ i : Fin d, ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.2 i) (u, t) :=
    fun i => ((continuous_apply i).comp continuous_snd).continuousAt
  have hB_cont : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => priceB Λ q.1 q.2) (u, t) := by
    refine ContinuousAt.add ?_ continuousAt_const
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hA_c : ContinuousAt priceA ((u, t).1 i) := (hasDerivAt_priceA (hu i)).continuousAt
      exact (hA_c.comp (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i) (hcoord_u i)).add (hcoord_t i)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuousAt_const
  have hP_cont : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => restrictedInv H (priceB Λ q.1 q.2)) (u, t) :=
    (continuousAt_restrictedInv H (posDefOn_of_posDef H hB_pd)).comp
      (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => priceB Λ q.1 q.2) hB_cont
  have hW_cont : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => Matrix.diagonal (fun j => priceW (q.1 j))) (u, t) := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hW_c : ContinuousAt priceW ((u, t).1 i) := (hasDerivAt_priceW (by linarith [hu i])).continuousAt
      exact hW_c.comp (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i) (hcoord_u i)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuousAt_const
  unfold priceObj
  have hsum_c : ContinuousAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ∑ j : Fin d, q.2 j) (u, t) :=
    (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).comp continuous_snd).continuousAt
  have htr : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => (q.1 * q.2).trace) :=
    (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).comp (continuous_apply i)).comp
      (continuous_fst.matrix_mul continuous_snd)
  exact (hsum_c.add (htr.continuousAt.comp (hW_cont.prodMk hP_cont))).continuousWithinAt

/-- Existence of a minimizer `t_* ≥ 0` attaining `baseGamma Λ H u`, with `∑ t_* ≤ 810 ∑ u_j`,
first-order condition `(P W P)_{jj} ≤ 1`, and uniqueness of `P = restrictedInv H (priceB Λ u t_*)`! -/
theorem baseGamma_minimizer_props {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    (∃ t : Fin d → ℝ, (∀ j, 0 ≤ t j) ∧ (∑ j, t j ≤ 810 * ∑ j, u j) ∧
      priceObj Λ H u t = baseGamma Λ H u) ∧
    (∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → baseGamma Λ H u ≤ priceObj Λ H u t) ∧
    (∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → priceObj Λ H u t = baseGamma Λ H u →
      let P := restrictedInv H (priceB Λ u t)
      let W := Matrix.diagonal (fun j => priceW (u j))
      (∀ j : Fin d, (P * W * P) j j ≤ 1) ∧
      (∀ t' : Fin d → ℝ, (∀ j, 0 ≤ t' j) → priceObj Λ H u t' = baseGamma Λ H u →
        restrictedInv H (priceB Λ u t') = P)) := by
  let R : ℝ := 810 * ∑ j : Fin d, u j
  have hR_nn : 0 ≤ R := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by linarith [hu j])
  let Box : Set (Fin d → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j : Fin d, t j ≤ R}
  have hBox_comp : IsCompact Box := by
    have hcl : IsClosed Box := by
      have heq : Box = (⋂ j : Fin d, {t : Fin d → ℝ | 0 ≤ t j}) ∩ {t : Fin d → ℝ | ∑ j, t j ≤ R} := by
        ext t; simp [Box]
      rw [heq]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)
    have hsub : Box ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R := fun t ht j _ =>
      ⟨ht.1 j, (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ j)).trans ht.2⟩
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hBox_ne : Box.Nonempty := ⟨0, fun _ => le_rfl, by simpa using hR_nn⟩
  have hcont_t : ContinuousOn (priceObj Λ H u) {t | ∀ j, 0 ≤ t j} := by
    have hc := (continuousOn_priceObj_pair hΛ H).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hu, ht⟩)
    exact hc
  obtain ⟨t0, ht0_box, ht0_min⟩ := hBox_comp.exists_isMinOn hBox_ne (hcont_t.mono fun _ h => h.1)
  have hmin_all : ∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → priceObj Λ H u t0 ≤ priceObj Λ H u t := by
    intro t ht
    by_cases hsum : ∑ j, t j ≤ R
    · exact ht0_min ⟨ht, hsum⟩
    · push Not at hsum
      have h0 : priceObj Λ H u t0 ≤ priceObj Λ H u 0 := ht0_min ⟨fun _ => le_rfl, by simpa using hR_nn⟩
      have h0le := priceObj_zero_le hΛ H hu
      have htr_nn : 0 ≤ (Matrix.diagonal (fun j => priceW (u j)) * restrictedInv H (priceB Λ u t)).trace :=
        trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le)
          (restrictedInv_props (posDefOn_of_posDef H (priceB_posDef hΛ hu ht))).2.1
      have ht_ge : R < priceObj Λ H u t := by unfold priceObj; linarith
      dsimp only [R] at ht_ge
      linarith
  have hinf_eq : baseGamma Λ H u = priceObj Λ H u t0 := by
    unfold baseGamma
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨t0, ht0_box.1, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      unfold priceObj
      have hs_nn : 0 ≤ ∑ j : Fin d, t j := Finset.sum_nonneg fun j _ => ht j
      have htr_nn := trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le)
        (restrictedInv_props (posDefOn_of_posDef H (priceB_posDef hΛ hu ht))).2.1
      linarith
    · refine le_csInf ⟨priceObj Λ H u t0, t0, ht0_box.1, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact hmin_all t ht
  refine ⟨⟨t0, ht0_box.1, ht0_box.2, hinf_eq.symm⟩, fun t ht => hinf_eq.le.trans (hmin_all t ht), ?_⟩
  intro t ht ht_opt P W
  -- Part A: First-order condition `(P W P)_{jj} ≤ 1` via right derivative along `t + s e_j`!
  have hFOC : ∀ j : Fin d, (P * W * P) j j ≤ 1 := by
    intro j
    let ej : Fin d → ℝ := Pi.single j (1 : ℝ)
    let Bcur : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => priceB Λ u (t + s • ej)
    let Ej : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ej
    have hpos_ev : ∀ᶠ s in nhds (0 : ℝ), PosDefOn H (Bcur s) := by
      have hopen : Set.Ioo (-(priceA (u j) / 2)) (priceA (u j) / 2) ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [priceA_pos (hu j)]) (by linarith [priceA_pos (hu j)])
      filter_upwards [hopen] with s hs
      refine posDefOn_of_posDef H ((Matrix.posDef_diagonal_iff.mpr fun i => ?_).add_posSemidef
        (hΛ.smul (Nat.cast_nonneg d)))
      by_cases hij : i = j
      · subst hij; simp only [ej, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith [priceA_pos (hu i), ht i, hs.1]
      · simp only [ej, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij, smul_eq_mul, mul_zero, add_zero]
        linarith [priceA_pos (hu i), ht i]
    have hB1 : ∀ᶠ s in nhds (0 : ℝ), ∀ a b, HasDerivAt (fun r => Bcur r a b) (Ej a b) s := by
      refine Filter.Eventually.of_forall fun s a b => ?_
      dsimp only [Bcur, priceB, Ej, ej]
      by_cases hab : a = b
      · subst hab
        by_cases haj : a = j
        · subst haj
          simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one]
          exact (((hasDerivAt_const s (priceA (u a))).fun_add
            ((hasDerivAt_const s (t a)).fun_add (hasDerivAt_id' s))).fun_add
            (hasDerivAt_const s (((d : ℝ) • Λ) a a))).congr_deriv (by ring)
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_of_ne haj, smul_eq_mul, mul_zero, add_zero]
          exact hasDerivAt_const s _
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hab]
        exact hasDerivAt_const s _
    have htr_d := (hasDerivAt_trace_W_P H (fun _ => W) (fun _ => 0) (fun _ => 0)
      Bcur (fun _ => Ej) (fun _ => 0) hpos_ev
      (Filter.Eventually.of_forall fun s a b => hasDerivAt_const s _)
      (fun a b => hasDerivAt_const 0 _) hB1 (fun a b => hasDerivAt_const 0 _)).1
    have hsum_d : HasDerivAt (fun s : ℝ => ∑ i : Fin d, (t + s • ej) i) 1 0 := by
      have hrew : (fun s : ℝ => ∑ i : Fin d, (t + s • ej) i) = fun s => (∑ i, t i) + s := by
        ext s; simp only [ej, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib]; simp [Pi.single_apply]
      rw [hrew]; exact ((hasDerivAt_const (0 : ℝ) (∑ i, t i)).fun_add (hasDerivAt_id' 0)).congr_deriv (by ring)
    have hobj_d : HasDerivAt (fun s : ℝ => priceObj Λ H u (t + s • ej))
        (1 - (W * P * Ej * P).trace) 0 := by
      have h := hsum_d.fun_add htr_d
      refine h.congr_deriv ?_
      have hB0 : Bcur 0 = priceB Λ u t := by simp [Bcur]
      simp [hB0, P, sub_eq_add_neg]
    have htr_eq : (W * P * Ej * P).trace = (P * W * P) j j := by
      calc (W * P * Ej * P).trace = (P * (W * P * Ej)).trace := Matrix.trace_mul_comm _ _
        _ = ((P * W * P) * Ej).trace := by simp only [Matrix.mul_assoc]
        _ = (P * W * P) j j := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Ej, ej, Matrix.diagonal_apply,
              Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [htr_eq] at hobj_d
    -- For all `s > 0`, `t + s e_j ≥ 0`, so `obj(s) ≥ obj(0)`, hence right derivative `≥ 0`!
    have hge0 : 0 ≤ 1 - (P * W * P) j j := by
      have hslope : Filter.Tendsto (fun s : ℝ => s⁻¹ • (priceObj Λ H u (t + (0 + s) • ej) - priceObj Λ H u (t + (0 : ℝ) • ej)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - (P * W * P) j j)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hobj_d).mono_left
          (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun _ h => ne_of_gt h)
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s := hs
      rw [zero_add]
      have hfeas : ∀ i, 0 ≤ (t + s • ej) i := fun i => by
        by_cases hij : i = j
        · subst hij; simp only [ej, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          linarith [ht i]
        · simp only [ej, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij, smul_eq_mul, mul_zero, add_zero]
          exact ht i
      have hle : priceObj Λ H u t ≤ priceObj Λ H u (t + s • ej) := by
        rw [ht_opt, hinf_eq]; exact hmin_all _ hfeas
      have h0eq : priceObj Λ H u (t + (0 : ℝ) • ej) = priceObj Λ H u t := by simp
      rw [smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hs_pos).le (by linarith)
    linarith
  refine ⟨hFOC, fun t' ht' ht'_opt => ?_⟩
  -- Part B: Uniqueness of `P`: along `t(s) = t + s (t' - t)`, `f(s) = priceObj Λ H u (t(s))` is
  -- convex on `[0, 1]` and minimized at BOTH `0` and `1`, hence constant on `[0, 1]`, so
  -- `f''(0) = 2 tr(W P B' P B' P) = 0`, forcing `P B' P = 0`, forcing `Uᵀ B' U = 0`, forcing `P' = P`!
  by_cases hd0 : d = 0
  · subst hd0; ext i; exact i.elim0
  let Δt : Fin d → ℝ := t' - t
  let B' : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal Δt
  let Bcur : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => priceB Λ u (t + s • Δt)
  -- For `s` in an open interval `(-δ, 1 + δ)` containing `[0, 1]`, `priceB Λ u (t + s • Δt)` is PosDef!
  have hpos_open : ∃ δ > 0, ∀ s ∈ Set.Ioo (-δ) (1 + δ), PosDefOn H (Bcur s) := by
    let M : ℝ := 1 + ∑ j : Fin d, |Δt j|
    let aMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ (fun j => priceA (u j))
    have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff _).mpr fun j _ => priceA_pos (hu j)
    refine ⟨aMin / (2 * M), div_pos haMin_pos (by positivity), fun s hs => ?_⟩
    refine posDefOn_of_posDef H ((Matrix.posDef_diagonal_iff.mpr fun j => ?_).add_posSemidef
      (hΛ.smul (Nat.cast_nonneg d)))
    have ha_ge : aMin ≤ priceA (u j) := Finset.inf'_le (fun i => priceA (u i)) (Finset.mem_univ j)
    have hΔ_le : |Δt j| ≤ M := by
      have : |Δt j| ≤ ∑ i : Fin d, |Δt i| :=
        Finset.single_le_sum (f := fun i => |Δt i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have hval : (t + s • Δt) j = (1 - s) * t j + s * t' j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δt, Pi.sub_apply]; ring
    by_cases hs0 : s < 0
    · have h1 : -(aMin / 2) < s * |Δt j| := by
        have hM_pos : 0 < M := by positivity
        have h1' : -s < aMin / (2 * M) := by linarith [hs.1]
        have h2' : (-s) * |Δt j| ≤ (aMin / (2 * M)) * M :=
          mul_le_mul h1'.le hΔ_le (abs_nonneg _) (div_pos haMin_pos (by positivity)).le
        have h3' : (aMin / (2 * M)) * M = aMin / 2 := by field_simp
        have h4' : (-s) * |Δt j| < aMin / 2 := by
          by_cases h0Δ : |Δt j| = 0
          · rw [h0Δ, mul_zero]; linarith
          · have hposΔ : 0 < |Δt j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0Δ)
            have := mul_lt_mul_of_pos_right h1' hposΔ
            have : (aMin / (2 * M)) * |Δt j| ≤ (aMin / (2 * M)) * M :=
              mul_le_mul_of_nonneg_left hΔ_le (div_pos haMin_pos (by positivity)).le
            linarith
        linarith
      have h2 : s * Δt j ≥ s * |Δt j| := by
        have := mul_le_mul_of_nonpos_left (le_abs_self (Δt j)) hs0.le; linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [ht j]
    · by_cases hs1 : s ≤ 1
      · rw [hval]; nlinarith [ht j, ht' j]
      · push Not at hs1
        have h1 : (s - 1) * |Δt j| < aMin / 2 := by
          have h1' : s - 1 < aMin / (2 * M) := by linarith [hs.2]
          by_cases h0Δ : |Δt j| = 0
          · rw [h0Δ, mul_zero]; linarith
          · have hposΔ : 0 < |Δt j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0Δ)
            have hlt' := mul_lt_mul_of_pos_right h1' hposΔ
            have hle' : (aMin / (2 * M)) * |Δt j| ≤ (aMin / (2 * M)) * M :=
              mul_le_mul_of_nonneg_left hΔ_le (div_pos haMin_pos (by positivity)).le
            have hM_pos : 0 < M := by positivity
            have h3' : (aMin / (2 * M)) * M = aMin / 2 := by field_simp
            linarith
        have hrew : (t + s • Δt) j = t' j + (s - 1) * Δt j := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δt, Pi.sub_apply]; ring
        have h2 : -((s - 1) * |Δt j|) ≤ (s - 1) * Δt j := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (Δt j)) (by linarith : 0 ≤ s - 1); linarith
        rw [hrew]; linarith [ht' j]
  obtain ⟨δ, hδ_pos, hpos_I⟩ := hpos_open
  let f : ℝ → ℝ := fun s => priceObj Λ H u (t + s • Δt)
  let f' : ℝ → ℝ := fun s => (∑ j, Δt j) - (W * restrictedInv H (Bcur s) * B' * restrictedInv H (Bcur s)).trace
  let f'' : ℝ → ℝ := fun s => 2 * (W * restrictedInv H (Bcur s) * B' * restrictedInv H (Bcur s) * B' * restrictedInv H (Bcur s)).trace
  have hf_d : ∀ s ∈ Set.Ioo (-δ) (1 + δ), HasDerivAt f (f' s) s ∧ HasDerivAt f' (f'' s) s := by
    intro s hs
    have hpos_ev : ∀ᶠ r in nhds s, PosDefOn H (Bcur r) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hpos_I
    have hB1 : ∀ᶠ r in nhds s, ∀ a b, HasDerivAt (fun x => Bcur x a b) (B' a b) r := by
      refine Filter.Eventually.of_forall fun r a b => ?_
      dsimp only [Bcur, priceB, B']
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (((hasDerivAt_const r (priceA (u a))).fun_add
          ((hasDerivAt_const r (t a)).fun_add ((hasDerivAt_id' r).mul_const (Δt a)))).fun_add
          (hasDerivAt_const r (((d : ℝ) • Λ) a a))).congr_deriv (by ring)
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hab]; exact hasDerivAt_const r _
    obtain ⟨hd1, hd2⟩ := hasDerivAt_trace_W_P H (fun _ => W) (fun _ => 0) (fun _ => 0)
      Bcur (fun _ => B') (fun _ => 0) hpos_ev
      (Filter.Eventually.of_forall fun r a b => hasDerivAt_const r _)
      (fun a b => hasDerivAt_const s _) hB1 (fun a b => hasDerivAt_const s _)
    have hsum_d : HasDerivAt (fun x : ℝ => ∑ j : Fin d, (t + x • Δt) j) (∑ j, Δt j) s := by
      have hrew : (fun x : ℝ => ∑ j : Fin d, (t + x • Δt) j) = fun x => (∑ j, t j) + x * ∑ j, Δt j := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hrew]
      exact ((hasDerivAt_const s (∑ j, t j)).fun_add ((hasDerivAt_id' s).mul_const (∑ j, Δt j))).congr_deriv (by ring)
    constructor
    · exact (hsum_d.fun_add hd1).congr_deriv (by dsimp only [f']; simp [sub_eq_add_neg])
    · have h' := (hasDerivAt_const s (∑ j, Δt j)).fun_add hd2
      have hfeq : (fun r => (∑ j, Δt j) + ((0 * restrictedInv H (Bcur r)).trace -
          (W * restrictedInv H (Bcur r) * B' * restrictedInv H (Bcur r)).trace)) = f' := by
        ext r; dsimp only [f']; simp [sub_eq_add_neg]
      rw [hfeq] at h'
      exact h'.congr_deriv (by dsimp only [f'']; simp)
  -- Show `0 ≤ f'' s` for all `s ∈ (-δ, 1 + δ)` (since `tr(W P B' P B' P) = ‖W^{1/2} P B' P^{1/2}‖_F^2 ≥ 0`)!
  have hf''_nn : ∀ s ∈ Set.Ioo (-δ) (1 + δ), 0 ≤ f'' s := by
    intro s hs
    let Ps := restrictedInv H (Bcur s)
    have hPs_psd := (restrictedInv_props (hpos_I s hs)).2.1
    have hB'_herm : B'.IsHermitian := by
      dsimp only [B']; rw [Matrix.IsHermitian, real_conjTranspose_eq_transpose, Matrix.diagonal_transpose]
    have hcs := trace_cauchy_schwarz_price hPs_psd hB'_herm (w := fun j => priceW (u j)) (w' := 0)
      (fun j => priceW_pos (hu j))
    simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), zero_div, Matrix.diagonal_zero,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero, zero_add] at hcs
    have hcs0 : 0 ≤ 2 * (Matrix.diagonal (fun j => priceW (u j)) * Ps * B' * Ps * B' * Ps).trace := by
      have hdiag0 : Matrix.diagonal (0 : Fin d → ℝ) = 0 := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero,
        abs_zero, mul_zero] at hcs
      exact hcs
    exact hcs0
  -- Therefore `f` is convex on `[0, 1]`; since `f(s) ≥ f(0) = f(1)` on `[0, 1]`, `f` is CONSTANT on `[0, 1]`!
  have hf_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = f 0 := by
    have hconv := convexOn_Icc_of_hasDeriv2_nonneg zero_le_one (f := f) (f' := f') (f'' := f'')
      (fun s hs => (hf_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.continuousAt.continuousWithinAt)
      (fun s hs => (hf_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.continuousAt.continuousWithinAt)
      (fun s hs => (hf_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
      (fun s hs => (hf_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
      (fun s hs => hf''_nn s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    intro s hs
    have hfeas : ∀ j, 0 ≤ (t + s • Δt) j := fun j => by
      have : (t + s • Δt) j = (1 - s) * t j + s * t' j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δt, Pi.sub_apply]; ring
      rw [this]; nlinarith [ht j, ht' j, hs.1, hs.2]
    have hge : f 0 ≤ f s := by
      have h0 : f 0 = baseGamma Λ H u := by dsimp only [f]; simpa using ht_opt
      rw [h0, hinf_eq]; exact hmin_all _ hfeas
    have h1eq : f 1 = f 0 := by
      have h1 : t + (1 : ℝ) • Δt = t' := by ext j; simp [Δt]
      dsimp only [f]; rw [h1, zero_smul, add_zero, ht'_opt, ht_opt]
    have hle : f s ≤ f 0 := by
      have hc := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
      rw [h1eq] at hc; linarith
    exact le_antisymm hle hge
  -- Constant on `[0, 1]` implies `f'(s) = 0` on `(0, 1)` and `f''(1/2) = 0`!
  have hf''_half : f'' (1 / 2) = 0 := by
    have hf'_zero : ∀ s ∈ Set.Ioo (0 : ℝ) 1, f' s = 0 := fun s hs => by
      have hev : f =ᶠ[nhds s] fun _ => f 0 :=
        Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hf_const
      exact ((hf_d s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.congr_of_eventuallyEq hev.symm).unique
        (hasDerivAt_const s (f 0))
    have hev' : f' =ᶠ[nhds (1 / 2 : ℝ)] fun _ => 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hf'_zero
    exact ((hf_d (1 / 2) ⟨by linarith, by linarith⟩).2.congr_of_eventuallyEq hev'.symm).unique
      (hasDerivAt_const (1 / 2 : ℝ) 0)
  -- From `f''(1/2) = 0`, deduce `Uᵀ B' U = 0`, hence `Uᵀ B(t') U = Uᵀ B(t) U`, hence `P' = P`!
  let Ph : Matrix (Fin d) (Fin d) ℝ := restrictedInv H (Bcur (1 / 2))
  have hPh_psd := (restrictedInv_props (hpos_I (1 / 2) ⟨by linarith, by linarith⟩)).2.1
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Ph
  have hS_sq : S * S = Ph := by rw [← sq]; exact CFC.sq_sqrt Ph hPh_psd.nonneg
  have hS_tr : Sᵀ = S := by
    rw [← real_conjTranspose_eq_transpose]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ph)).isHermitian.eq
  have hPh_tr : Phᵀ = Ph := by rw [← real_conjTranspose_eq_transpose, hPh_psd.isHermitian.eq]
  have hB'_tr : B'ᵀ = B' := by dsimp only [B']; rw [Matrix.diagonal_transpose]
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) * Ph * B' * S
  have hCC : (∑ i : Fin d, ∑ j : Fin d, (C i j) ^ 2) = 0 := by
    have h1 : ∑ i : Fin d, ∑ j : Fin d, (C i j) ^ 2 = (C * Cᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    have hCt : Cᵀ = S * B' * Ph * Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) := by
      dsimp only [C]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hS_tr, hB'_tr, hPh_tr, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
    have hdiagW : Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) *
        Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) = W := by
      ext i j; by_cases h : i = j
      · subst h; simp [W, Real.mul_self_sqrt (priceW_pos (hu i)).le]
      · simp [W, h]
    have htr : (C * Cᵀ).trace = (W * Ph * B' * Ph * B' * Ph).trace := by
      calc (C * Cᵀ).trace
          = ((Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) * Ph * B' * (S * S) * B' * Ph) *
              Matrix.diagonal (fun j => Real.sqrt (priceW (u j)))).trace := by
              dsimp only [C]; rw [hCt]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) *
              (Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) * Ph * B' * Ph * B' * Ph)).trace := by
              rw [Matrix.trace_mul_comm, hS_sq]
        _ = (W * Ph * B' * Ph * B' * Ph).trace := by simp only [← Matrix.mul_assoc, hdiagW]
    rw [h1, htr]; dsimp only [f'', Ph] at hf''_half; linarith
  have hC0 : C = 0 := by
    ext i j
    have hle : (C i j) ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (C a b) ^ 2 := by
      have h1 : (C i j) ^ 2 ≤ ∑ b : Fin d, (C i b) ^ 2 :=
        Finset.single_le_sum (f := fun b => (C i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ b : Fin d, (C i b) ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (C a b) ^ 2 :=
        Finset.single_le_sum (f := fun a => ∑ b : Fin d, (C a b) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    have hsq0 : (C i j) ^ 2 = 0 := le_antisymm (hCC ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  -- From `C = 0`, multiply on left by `diag(1/√w)` and on right by `S`: `Ph * B' * Ph = 0`!
  have hPhBPh : Ph * B' * Ph = 0 := by
    have h1 := congrArg (fun M => Matrix.diagonal (fun j => (Real.sqrt (priceW (u j)))⁻¹) * M * S) hC0
    have hinvD : Matrix.diagonal (fun j => (Real.sqrt (priceW (u j)))⁻¹) *
        Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (priceW_pos (hu i))).ne']
      · simp [h]
    have hL : Matrix.diagonal (fun j => (Real.sqrt (priceW (u j)))⁻¹) * C * S = Ph * B' * Ph := by
      dsimp only [C]
      calc Matrix.diagonal (fun j => (Real.sqrt (priceW (u j)))⁻¹) *
            (Matrix.diagonal (fun j => Real.sqrt (priceW (u j))) * Ph * B' * S) * S
          = (Matrix.diagonal (fun j => (Real.sqrt (priceW (u j)))⁻¹) *
              Matrix.diagonal (fun j => Real.sqrt (priceW (u j)))) * Ph * B' * (S * S) := by
              simp only [Matrix.mul_assoc]
        _ = Ph * B' * Ph := by rw [hinvD, Matrix.one_mul, hS_sq]
    rw [hL, Matrix.mul_zero, Matrix.zero_mul] at h1
    exact h1
  -- Multiply `Ph * B' * Ph = 0` by `Uᵀ` on left and `U` on right: `M_h⁻¹ (Uᵀ B' U) M_h⁻¹ = 0`, so `Uᵀ B' U = 0`!
  let U := subspaceBasisMat H
  obtain ⟨hUU, _, _⟩ := subspaceBasisMat_orthonormal H
  let Mh := Uᵀ * Bcur (1 / 2) * U
  have hMh_pd : Mh.PosDef := restrictedInv_inner_posDef (hpos_I (1 / 2) ⟨by linarith, by linarith⟩)
  have hMh_unit : IsUnit Mh.det := isUnit_iff_ne_zero.mpr hMh_pd.det_pos.ne'
  have hUBU0 : Uᵀ * B' * U = 0 := by
    have h1 : Mh⁻¹ * (Uᵀ * B' * U) * Mh⁻¹ = 0 := by
      have h2 : Uᵀ * (Ph * B' * Ph) * U = Mh⁻¹ * (Uᵀ * B' * U) * Mh⁻¹ := by
        dsimp only [Ph, restrictedInv, Mh, U]
        calc Uᵀ * (U * (Uᵀ * Bcur (1 / 2) * U)⁻¹ * Uᵀ * B' * (U * (Uᵀ * Bcur (1 / 2) * U)⁻¹ * Uᵀ)) * U
            = (Uᵀ * U) * (Uᵀ * Bcur (1 / 2) * U)⁻¹ * (Uᵀ * B' * U) *
              (Uᵀ * Bcur (1 / 2) * U)⁻¹ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = (Uᵀ * Bcur (1 / 2) * U)⁻¹ * (Uᵀ * B' * U) * (Uᵀ * Bcur (1 / 2) * U)⁻¹ := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one]
      rw [← h2, hPhBPh, Matrix.mul_zero, Matrix.zero_mul]
    calc Uᵀ * B' * U = 1 * (Uᵀ * B' * U) * 1 := by simp
      _ = (Mh * Mh⁻¹) * (Uᵀ * B' * U) * (Mh⁻¹ * Mh) := by
          rw [Matrix.mul_nonsing_inv Mh hMh_unit, Matrix.nonsing_inv_mul Mh hMh_unit]
      _ = Mh * (Mh⁻¹ * (Uᵀ * B' * U) * Mh⁻¹) * Mh := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  -- Since `priceB Λ u t' - priceB Λ u t = B'`, we have `Uᵀ * priceB Λ u t' * U = Uᵀ * priceB Λ u t * U`!
  have hBeq : Uᵀ * priceB Λ u t' * U = Uᵀ * priceB Λ u t * U := by
    have hdiff : priceB Λ u t' - priceB Λ u t = B' := by
      ext i j; by_cases h : i = j
      · subst h; simp [priceB, B', Δt]
      · simp [priceB, B', h]
    have hsub : Uᵀ * priceB Λ u t' * U - Uᵀ * priceB Λ u t * U = 0 := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, hUBU0]
    exact sub_eq_zero.mp hsub
  dsimp only [P, restrictedInv]
  rw [hBeq]

/-- Bounds of Eq. (eq:pricemax) and monotonicity in `H` and `Λ`! -/
theorem eq_pricemax {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    {K H : Submodule ℝ (Fin d → ℝ)} (hKH : K ≤ H)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    0 ≤ (Module.finrank ℝ H - Module.finrank ℝ K : ℝ) ∧
    (Module.finrank ℝ H - Module.finrank ℝ K : ℝ) ≤ baseDelta Λ H K (lawU ν) ∧
    baseDelta Λ H K (lawU ν) ≤ baseG Λ H (lawU ν) ∧
    baseG Λ H (lawU ν) ≤ 2431 * (d : ℝ) := by
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hsum_u : ∑ j : Fin d, lawU ν j = 3 * (d : ℝ) := by
    unfold lawU lawUnsigned
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hprob : ∑ j : Fin d, (ν (j, true) + ν (j, false)) = 1 := by
      rw [← hν.2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hprob]; ring
  have hfin_le : Module.finrank ℝ K ≤ Module.finrank ℝ H := Submodule.finrank_mono hKH
  have hGamma_mono : baseGamma Λ K (lawU ν) ≤ baseGamma Λ H (lawU ν) := by
    obtain ⟨⟨tH, htH, _, htH_opt⟩, _, _⟩ := baseGamma_minimizer_props hΛ H hu
    have hK_le := (baseGamma_minimizer_props hΛ K hu).2.1 tH htH
    have hobj_le : priceObj Λ K (lawU ν) tH ≤ priceObj Λ H (lawU ν) tH := by
      unfold priceObj
      have hB := posDefOn_of_posDef H (priceB_posDef hΛ hu htH)
      have htr : ∀ (L : Submodule ℝ (Fin d → ℝ)),
          (Matrix.diagonal (fun j => priceW (lawU ν j)) * restrictedInv L (priceB Λ (lawU ν) tH)).trace =
          ∑ j : Fin d, priceW (lawU ν j) * restrictedInv L (priceB Λ (lawU ν) tH) j j := fun L => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [htr K, htr H]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (priceW_pos (hu j)).le)
      have hm := restrictedInv_mono_subspace hKH hB (Pi.single j 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hm
    linarith
  have hGK_nn : 0 ≤ baseG Λ K (lawU ν) := by
    obtain ⟨⟨tK, htK, _, htK_opt⟩, _, _⟩ := baseGamma_minimizer_props hΛ K hu
    unfold baseG
    have hobj_nn : 0 ≤ priceObj Λ K (lawU ν) tK := by
      unfold priceObj
      have hs_nn : 0 ≤ ∑ j : Fin d, tK j := Finset.sum_nonneg fun j _ => htK j
      have htr_nn := trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le)
        (restrictedInv_props (posDefOn_of_posDef K (priceB_posDef hΛ hu htK))).2.1
      linarith
    have hfr_nn : (0 : ℝ) ≤ (Module.finrank ℝ K : ℝ) := Nat.cast_nonneg _
    linarith
  have hGH_le : baseG Λ H (lawU ν) ≤ 2431 * (d : ℝ) := by
    unfold baseG
    have hfr_le : (Module.finrank ℝ H : ℝ) ≤ (d : ℝ) := by
      have : Module.finrank ℝ H ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le H
      rw [Module.finrank_fin_fun] at this; exact_mod_cast this
    have hG_le : baseGamma Λ H (lawU ν) ≤ priceObj Λ H (lawU ν) 0 :=
      (baseGamma_minimizer_props hΛ H hu).2.1 0 (fun _ => le_rfl)
    have h0_le := priceObj_zero_le hΛ H hu
    rw [hsum_u] at h0_le
    linarith
  have hfr_diff_nn : 0 ≤ (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) := by
    have hle : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by exact_mod_cast hfin_le
    linarith
  refine ⟨hfr_diff_nn, ?_, ?_, hGH_le⟩
  · unfold baseDelta baseG; linarith
  · unfold baseDelta; linarith

/-- Monotonicity when increasing `Λ` by a PSD matrix `Λ'` vanishing on `K` (Section 3.1, line 407):
`Δ_{Λ + Λ'}(H, K; u) ≤ Δ_Λ(H, K; u)`. -/
lemma baseDelta_antitone_add_vanishing {d : ℕ}
    {Λ Λ' : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef) (hΛ' : Λ'.PosSemidef)
    {K H : Submodule ℝ (Fin d → ℝ)}
    (hvan : ∀ k ∈ K, Λ'.mulVec k = 0) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    baseDelta (Λ + Λ') H K u ≤ baseDelta Λ H K u := by
  have hΛsum : (Λ + Λ').PosSemidef := hΛ.add hΛ'
  -- Step 1: `baseGamma (Λ + Λ') K u = baseGamma Λ K u` since `B_{Λ+Λ'}` agrees with `B_Λ` on `K`!
  have hK_eq : baseGamma (Λ + Λ') K u = baseGamma Λ K u := by
    have hP_eq : ∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) →
        restrictedInv K (priceB (Λ + Λ') u t) = restrictedInv K (priceB Λ u t) := fun t ht => by
      let U := subspaceBasisMat K
      obtain ⟨_, hU_mem, _⟩ := subspaceBasisMat_orthonormal K
      have hUΛ' : Uᵀ * ((d : ℝ) • Λ') * U = 0 := by
        ext a b
        have hcol : (fun i => U i b) ∈ K := by
          have : (fun i => U i b) = U.mulVec (Pi.single b 1) := by
            ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [this]; exact hU_mem _
        have hv0 := hvan _ hcol
        have h1 : ∀ i : Fin d, (((d : ℝ) • Λ') * U) i b = 0 := fun i => by
          have hrow : ∑ x : Fin d, Λ' i x * U x b = 0 := by
            have := congrFun hv0 i
            simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using this
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
          have hfac : ∑ x : Fin d, (d : ℝ) * Λ' i x * U x b = (d : ℝ) * ∑ x : Fin d, Λ' i x * U x b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
          rw [hfac, hrow, mul_zero]
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
      have hM_eq : Uᵀ * priceB (Λ + Λ') u t * U = Uᵀ * priceB Λ u t * U := by
        have hBadd : priceB (Λ + Λ') u t = priceB Λ u t + (d : ℝ) • Λ' := by
          unfold priceB; rw [smul_add, add_assoc]
        rw [hBadd, Matrix.mul_add, Matrix.add_mul, hUΛ', add_zero]
      dsimp only [restrictedInv]; rw [hM_eq]
    have hobj_eq : ∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → priceObj (Λ + Λ') K u t = priceObj Λ K u t :=
      fun t ht => by unfold priceObj; rw [hP_eq t ht]
    unfold baseGamma
    congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hobj_eq t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hobj_eq t ht⟩
  -- Step 2: `baseGamma (Λ + Λ') H u ≤ baseGamma Λ H u` since `B_{Λ+Λ'} ≥ B_Λ`!
  have hH_le : baseGamma (Λ + Λ') H u ≤ baseGamma Λ H u := by
    obtain ⟨⟨tH, htH, _, htH_opt⟩, _, _⟩ := baseGamma_minimizer_props hΛ H hu
    have h1 := (baseGamma_minimizer_props hΛsum H hu).2.1 tH htH
    have hobj_le : priceObj (Λ + Λ') H u tH ≤ priceObj Λ H u tH := by
      unfold priceObj
      have htr : ∀ M : Matrix (Fin d) (Fin d) ℝ,
          (Matrix.diagonal (fun j => priceW (u j)) * M).trace = ∑ j : Fin d, priceW (u j) * M j j := fun M => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [htr, htr]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (priceW_pos (hu j)).le)
      have hB1 := posDefOn_of_posDef H (priceB_posDef hΛ hu htH)
      have hB2 := posDefOn_of_posDef H (priceB_posDef hΛsum hu htH)
      have hleB : ∀ h ∈ H, dotProduct h ((priceB Λ u tH).mulVec h) ≤ dotProduct h ((priceB (Λ + Λ') u tH).mulVec h) :=
        fun h _ => by
          have hBadd : priceB (Λ + Λ') u tH = priceB Λ u tH + (d : ℝ) • Λ' := by
            unfold priceB; rw [smul_add, add_assoc]
          rw [hBadd, Matrix.add_mulVec, dotProduct_add]
          have hnn : 0 ≤ dotProduct h (((d : ℝ) • Λ').mulVec h) := by
            simpa only [star_trivial] using (hΛ'.smul (Nat.cast_nonneg d)).dotProduct_mulVec_nonneg h
          exact le_add_of_nonneg_right hnn
      have hm := restrictedInv_antitone_matrix hB1 hB2 hleB (Pi.single j 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hm
    linarith
  unfold baseDelta baseG; linarith

/-! ### Part 3: Lemma 4 (`lem_variation`, Variation of the Price) & Law Change (`eq:lawchange`) -/

open Classical in
/-- Canonical optimal `P_*(u) = restrictedInv H (priceB Λ u t_*)` (well-defined by uniqueness!). -/
noncomputable def optP {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H : Submodule ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if hu : ∀ j, 1 ≤ u j then
    if hΛ : Λ.PosSemidef then
      restrictedInv H (priceB Λ u (Classical.choose (baseGamma_minimizer_props hΛ H hu).1))
    else 0
  else 0

lemma optP_eq_of_min {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) {u t : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j)
    (ht : ∀ j, 0 ≤ t j) (hopt : priceObj Λ H u t = baseGamma Λ H u) :
    optP Λ H u = restrictedInv H (priceB Λ u t) := by
  classical
  unfold optP
  rw [dite_eq_left hu, dite_eq_left hΛ]
  have hspec := Classical.choose_spec (baseGamma_minimizer_props hΛ H hu).1
  exact ((baseGamma_minimizer_props hΛ H hu).2.2 t ht hopt).2 _ hspec.1 hspec.2.2

/-- Exact gradient map `∇G_Λ(H, u) · h = ∑_j (w'(u_j) P_*(u)_{jj} - a'(u_j) (P_*(u) W(u) P_*(u))_{jj}) h_j`. -/
noncomputable def priceGrad {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℝ)
    (H : Submodule ℝ (Fin d → ℝ)) (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  let P := optP Λ H u
  let W := Matrix.diagonal (fun j => priceW (u j))
  LinearMap.toContinuousLinearMap
    { toFun := fun h => ∑ j : Fin d, (priceW' (u j) * P j j - priceA' (u j) * (P * W * P) j j) * h j
      map_add' := fun h₁ h₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; congr 1; ext j; ring }

/-- Continuity of `u ↦ optP Λ H u` on `{u | ∀ j, 1 ≤ u j}`! -/
lemma continuousOn_optP {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    ContinuousOn (optP Λ H) {u | ∀ j, 1 ≤ u j} := by
  let S : Set (Fin d → ℝ) := {u | ∀ j, 1 ≤ u j}
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  by_contra hno
  push Not at hno
  have hex_seq : ∀ k : ℕ, ∃ v ∈ S, dist v u < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (optP Λ H v a b) (optP Λ H u a b) :=
    fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose seq hseqS hseq_dist hseq_far using hex_seq
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => (hseq_dist k).trans_le ?_⟩
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  let R : ℝ := 810 * ((∑ j : Fin d, u j) + (d : ℝ))
  have ht_ex : ∀ k : ℕ, ∃ t : Fin d → ℝ,
      (∀ j, 0 ≤ t j) ∧ (∑ j, t j ≤ R) ∧ priceObj Λ H (seq k) t = baseGamma Λ H (seq k) := by
    intro k
    obtain ⟨t, ht0, htsum, htopt⟩ := (baseGamma_minimizer_props hΛ H (hseqS k)).1
    refine ⟨t, ht0, htsum.trans ?_, htopt⟩
    have hsum_le : ∑ j : Fin d, seq k j ≤ (∑ j : Fin d, u j) + (d : ℝ) := by
      have h1 : ∀ j : Fin d, seq k j ≤ u j + 1 := fun j => by
        have hd := (dist_le_pi_dist (seq k) u j).trans_lt (hseq_dist k)
        rw [Real.dist_eq] at hd
        have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith [(abs_lt.mp (hd.trans_le hle1)).2]
      calc ∑ j : Fin d, seq k j ≤ ∑ j : Fin d, (u j + 1) := Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ j : Fin d, u j) + (d : ℝ) := by rw [Finset.sum_add_distrib]; simp
    dsimp only [R]; linarith
  choose tSeq htSeq_nn htSeq_sum htSeq_opt using ht_ex
  let Box : Set (Fin d → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ R}
  have hBox_comp : IsCompact Box := by
    have hcl : IsClosed Box := by
      have heq : Box = (⋂ j : Fin d, {t : Fin d → ℝ | 0 ≤ t j}) ∩ {t : Fin d → ℝ | ∑ j, t j ≤ R} := by
        ext t; simp [Box]
      rw [heq]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset hcl
      fun t ht j _ => ⟨ht.1 j, (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ j)).trans ht.2⟩
  obtain ⟨tLim, htLim_box, φ, hφ_mono, htLim_lim⟩ :=
    hBox_comp.tendsto_subseq (fun k => ⟨htSeq_nn k, htSeq_sum k⟩)
  have htLim_opt : priceObj Λ H u tLim = baseGamma Λ H u := by
    have hle_all : ∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → priceObj Λ H u tLim ≤ priceObj Λ H u t := by
      intro t ht
      have hpair_lim : Filter.Tendsto (fun k => (seq (φ k), tSeq (φ k))) Filter.atTop (nhds (u, tLim)) :=
        (hseq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds htLim_lim
      have hLHS : Filter.Tendsto (fun k => priceObj Λ H (seq (φ k)) (tSeq (φ k))) Filter.atTop
          (nhds (priceObj Λ H u tLim)) :=
        ((continuousOn_priceObj_pair hΛ H) (u, tLim) ⟨hu, htLim_box.1⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
            (Filter.Eventually.of_forall fun k => ⟨hseqS (φ k), htSeq_nn (φ k)⟩))
      have hRHS : Filter.Tendsto (fun k => priceObj Λ H (seq (φ k)) t) Filter.atTop
          (nhds (priceObj Λ H u t)) :=
        ((continuousOn_priceObj_pair hΛ H) (u, t) ⟨hu, ht⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hseq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
            (Filter.Eventually.of_forall fun k => ⟨hseqS (φ k), ht⟩))
      refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k => ?_)
      dsimp only; rw [htSeq_opt (φ k)]
      exact (baseGamma_minimizer_props hΛ H (hseqS (φ k))).2.1 t ht
    refine le_antisymm ?_ ((baseGamma_minimizer_props hΛ H hu).2.1 tLim htLim_box.1)
    obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ H hu).1
    rw [← ht0_opt]; exact hle_all t0 ht0
  have hP_lim : Filter.Tendsto (fun k => optP Λ H (seq (φ k))) Filter.atTop (nhds (optP Λ H u)) := by
    have heq_seq : ∀ k, optP Λ H (seq (φ k)) = restrictedInv H (priceB Λ (seq (φ k)) (tSeq (φ k))) := fun k =>
      optP_eq_of_min hΛ H (hseqS (φ k)) (htSeq_nn (φ k)) (htSeq_opt (φ k))
    have heq_u : optP Λ H u = restrictedInv H (priceB Λ u tLim) :=
      optP_eq_of_min hΛ H hu htLim_box.1 htLim_opt
    simp_rw [heq_seq, heq_u]
    have hB_lim : Filter.Tendsto (fun k => priceB Λ (seq (φ k)) (tSeq (φ k))) Filter.atTop
        (nhds (priceB Λ u tLim)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      dsimp only [priceB]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
        have hA_c : ContinuousAt priceA (u i) := (hasDerivAt_priceA (hu i)).continuousAt
        have hu_i : Filter.Tendsto (fun k => seq (φ k) i) Filter.atTop (nhds (u i)) :=
          (continuous_apply i).continuousAt.tendsto.comp (hseq_lim.comp hφ_mono.tendsto_atTop)
        have ht_i : Filter.Tendsto (fun k => tSeq (φ k) i) Filter.atTop (nhds (tLim i)) :=
          (continuous_apply i).continuousAt.tendsto.comp htLim_lim
        exact ((hA_c.tendsto.comp hu_i).add ht_i).add tendsto_const_nhds
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij]
        exact tendsto_const_nhds
    exact (continuousAt_restrictedInv H (posDefOn_of_posDef H (priceB_posDef hΛ hu htLim_box.1))).tendsto.comp hB_lim
  have hcont_ab : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hP_lim_ab : Filter.Tendsto (fun k => optP Λ H (seq (φ k)) a b) Filter.atTop (nhds (optP Λ H u a b)) :=
    hcont_ab.continuousAt.tendsto.comp hP_lim
  have hdist_lim : Filter.Tendsto (fun k => dist (optP Λ H (seq (φ k)) a b) (optP Λ H u a b)) Filter.atTop (nhds 0) := by
    simpa only [dist_self] using hP_lim_ab.dist (tendsto_const_nhds (x := optP Λ H u a b))
  have hge_lim : ε ≤ 0 := ge_of_tendsto' hdist_lim (fun k => hseq_far (φ k))
  linarith

/-- Continuity of `u ↦ baseGamma Λ H u` on `{u | ∀ j, 1 ≤ u j}`! -/
lemma continuousOn_baseGamma {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    ContinuousOn (baseGamma Λ H) {u | ∀ j, 1 ≤ u j} := by
  let S : Set (Fin d → ℝ) := {u | ∀ j, 1 ≤ u j}
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  by_contra hno
  push Not at hno
  have hex_seq : ∀ k : ℕ, ∃ v ∈ S, dist v u < 1 / ((k : ℝ) + 1) ∧
      ε ≤ dist (baseGamma Λ H v) (baseGamma Λ H u) := fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose seq hseqS hseq_dist hseq_far using hex_seq
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => (hseq_dist k).trans_le ?_⟩
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  let R : ℝ := 810 * ((∑ j : Fin d, u j) + (d : ℝ))
  have ht_ex : ∀ k : ℕ, ∃ t : Fin d → ℝ,
      (∀ j, 0 ≤ t j) ∧ (∑ j, t j ≤ R) ∧ priceObj Λ H (seq k) t = baseGamma Λ H (seq k) := by
    intro k
    obtain ⟨t, ht0, htsum, htopt⟩ := (baseGamma_minimizer_props hΛ H (hseqS k)).1
    refine ⟨t, ht0, htsum.trans ?_, htopt⟩
    have hsum_le : ∑ j : Fin d, seq k j ≤ (∑ j : Fin d, u j) + (d : ℝ) := by
      have h1 : ∀ j : Fin d, seq k j ≤ u j + 1 := fun j => by
        have hd := (dist_le_pi_dist (seq k) u j).trans_lt (hseq_dist k)
        rw [Real.dist_eq] at hd
        have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith [(abs_lt.mp (hd.trans_le hle1)).2]
      calc ∑ j : Fin d, seq k j ≤ ∑ j : Fin d, (u j + 1) := Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ j : Fin d, u j) + (d : ℝ) := by rw [Finset.sum_add_distrib]; simp
    dsimp only [R]; linarith
  choose tSeq htSeq_nn htSeq_sum htSeq_opt using ht_ex
  let Box : Set (Fin d → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ R}
  have hBox_comp : IsCompact Box := by
    have hcl : IsClosed Box := by
      have heq : Box = (⋂ j : Fin d, {t : Fin d → ℝ | 0 ≤ t j}) ∩ {t : Fin d → ℝ | ∑ j, t j ≤ R} := by
        ext t; simp [Box]
      rw [heq]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset hcl
      fun t ht j _ => ⟨ht.1 j, (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ j)).trans ht.2⟩
  obtain ⟨tLim, htLim_box, φ, hφ_mono, htLim_lim⟩ :=
    hBox_comp.tendsto_subseq (fun k => ⟨htSeq_nn k, htSeq_sum k⟩)
  have hpair_lim : Filter.Tendsto (fun k => (seq (φ k), tSeq (φ k))) Filter.atTop (nhds (u, tLim)) :=
    (hseq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds htLim_lim
  have hobj_lim : Filter.Tendsto (fun k => priceObj Λ H (seq (φ k)) (tSeq (φ k))) Filter.atTop
      (nhds (priceObj Λ H u tLim)) :=
    ((continuousOn_priceObj_pair hΛ H) (u, tLim) ⟨hu, htLim_box.1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
        (Filter.Eventually.of_forall fun k => ⟨hseqS (φ k), htSeq_nn (φ k)⟩))
  have htLim_opt : priceObj Λ H u tLim = baseGamma Λ H u := by
    obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ H hu).1
    have hRHS : Filter.Tendsto (fun k => priceObj Λ H (seq (φ k)) t0) Filter.atTop (nhds (priceObj Λ H u t0)) :=
      ((continuousOn_priceObj_pair hΛ H) (u, t0) ⟨hu, ht0⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hseq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
          (Filter.Eventually.of_forall fun k => ⟨hseqS (φ k), ht0⟩))
    have hle : priceObj Λ H u tLim ≤ priceObj Λ H u t0 :=
      le_of_tendsto_of_tendsto hobj_lim hRHS (Filter.Eventually.of_forall fun k => by
        dsimp only; rw [htSeq_opt (φ k)]; exact (baseGamma_minimizer_props hΛ H (hseqS (φ k))).2.1 t0 ht0)
    exact le_antisymm (hle.trans_eq ht0_opt) ((baseGamma_minimizer_props hΛ H hu).2.1 tLim htLim_box.1)
  have hG_lim : Filter.Tendsto (fun k => baseGamma Λ H (seq (φ k))) Filter.atTop (nhds (baseGamma Λ H u)) := by
    simpa [htSeq_opt, htLim_opt] using hobj_lim
  have hdist_lim : Filter.Tendsto (fun k => dist (baseGamma Λ H (seq (φ k))) (baseGamma Λ H u)) Filter.atTop (nhds 0) := by
    simpa only [dist_self] using hG_lim.dist (tendsto_const_nhds (x := baseGamma Λ H u))
  have hge_lim : ε ≤ 0 := ge_of_tendsto' hdist_lim (fun k => hseq_far (φ k))
  linarith

/-- Continuity of `u ↦ baseGamma Λ H u` and `u ↦ optP Λ H u` on `{u | ∀ j, 1 ≤ u j}`! -/
lemma continuousOn_baseGamma_and_optP {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    ContinuousOn (baseGamma Λ H) {u | ∀ j, 1 ≤ u j} ∧
    ContinuousOn (optP Λ H) {u | ∀ j, 1 ≤ u j} :=
  ⟨continuousOn_baseGamma hΛ H, continuousOn_optP hΛ H⟩

/-- Helper 1 for `lem_variation`: 1st and 2nd derivatives of `s ↦ priceObj Λ H (u + s • Δu) (t + s • Δt)`. -/
private lemma lem_variation_line_deriv {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) (u Δu t Δt : Fin d → ℝ) (s₀ : ℝ)
    (hus₀ : ∀ j, 1 < u j + s₀ * Δu j) (hts₀ : ∀ j, 0 ≤ t j + s₀ * Δt j) :
    let us := fun s j => u j + s * Δu j
    let ts := fun s j => t j + s * Δt j
    let P := fun s => restrictedInv H (priceB Λ (us s) (ts s))
    let W := fun s => Matrix.diagonal (fun j => priceW (us s j))
    let W' := fun s => Matrix.diagonal (fun j => priceW' (us s j) * Δu j)
    let W'' := fun s => Matrix.diagonal (fun j => priceW'' (us s j) * (Δu j) ^ 2)
    let B' := fun s => Matrix.diagonal (fun j => priceA' (us s j) * Δu j + Δt j)
    let B'' := fun s => Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2)
    HasDerivAt (fun s => priceObj Λ H (us s) (ts s))
      ((∑ j, Δt j) + (W' s₀ * P s₀).trace - (W s₀ * P s₀ * B' s₀ * P s₀).trace) s₀ ∧
    HasDerivAt (fun s => (∑ j, Δt j) + (W' s * P s).trace - (W s * P s * B' s * P s).trace)
      ((W'' s₀ * P s₀).trace - (W s₀ * P s₀ * B'' s₀ * P s₀).trace -
        2 * (W' s₀ * P s₀ * B' s₀ * P s₀).trace +
        2 * (W s₀ * P s₀ * B' s₀ * P s₀ * B' s₀ * P s₀).trace) s₀ := by
  intro us ts P W W' W'' B' B''
  have hus_ev : ∀ᶠ s in nhds s₀, ∀ j : Fin d, 1 < us s j := by
    have : ∀ j : Fin d, ∀ᶠ s in nhds s₀, 1 < us s j := fun j =>
      (isOpen_Ioi.preimage (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds (hus₀ j)
    exact Filter.eventually_all.mpr this
  have hpos_ev : ∀ᶠ s in nhds s₀, PosDefOn H (priceB Λ (us s) (ts s)) := by
    have hmin_a : ∀ j : Fin d, ∀ᶠ s in nhds s₀, 0 < priceA (us s j) + ts s j := fun j => by
      have h_us : Continuous (fun s : ℝ => us s j) := continuous_const.add (continuous_id.mul continuous_const)
      have h_ts : Continuous (fun s : ℝ => ts s j) := continuous_const.add (continuous_id.mul continuous_const)
      have hc : ContinuousAt (fun s => priceA (us s j) + ts s j) s₀ :=
        ((hasDerivAt_priceA (hus₀ j).le).continuousAt.comp (f := fun s => us s j) h_us.continuousAt).add h_ts.continuousAt
      have h1 : 1 < us s₀ j := hus₀ j
      have h2 : 0 ≤ ts s₀ j := hts₀ j
      have hpos0 : (0 : ℝ) < priceA (us s₀ j) + ts s₀ j := by linarith [priceA_pos h1.le]
      exact hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos0)
    filter_upwards [Filter.eventually_all.mpr hmin_a] with s hs
    exact posDefOn_of_posDef H ((Matrix.posDef_diagonal_iff.mpr hs).add_posSemidef (hΛ.smul (Nat.cast_nonneg d)))
  have hW1 : ∀ᶠ s in nhds s₀, ∀ i j, HasDerivAt (fun r => W r i j) (W' s i j) s := by
    filter_upwards [hus_ev] with s hs i j
    dsimp only [W, W']
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hd_u : HasDerivAt (fun r => us r i) (Δu i) s :=
        ((hasDerivAt_const s (u i)).fun_add ((hasDerivAt_id' s).mul_const (Δu i))).congr_deriv (by ring)
      exact (hasDerivAt_priceW (by linarith [hs i])).comp s hd_u
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const s 0
  have hW2 : ∀ i j, HasDerivAt (fun r => W' r i j) (W'' s₀ i j) s₀ := fun i j => by
    dsimp only [W', W'']
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hd_u : HasDerivAt (fun r => us r i) (Δu i) s₀ :=
        ((hasDerivAt_const s₀ (u i)).fun_add ((hasDerivAt_id' s₀).mul_const (Δu i))).congr_deriv (by ring)
      exact (((hasDerivAt_priceW' (by linarith [hus₀ i])).comp s₀ hd_u).mul_const (Δu i)).congr_deriv (by ring)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const s₀ 0
  have hB1 : ∀ᶠ s in nhds s₀, ∀ i j, HasDerivAt (fun r => priceB Λ (us r) (ts r) i j) (B' s i j) s := by
    filter_upwards [hus_ev] with s hs i j
    dsimp only [priceB, B']
    by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      have hd_u : HasDerivAt (fun r => us r i) (Δu i) s :=
        ((hasDerivAt_const s (u i)).fun_add ((hasDerivAt_id' s).mul_const (Δu i))).congr_deriv (by ring)
      have hd_t : HasDerivAt (fun r => ts r i) (Δt i) s :=
        ((hasDerivAt_const s (t i)).fun_add ((hasDerivAt_id' s).mul_const (Δt i))).congr_deriv (by ring)
      exact ((((hasDerivAt_priceA (hs i).le).comp s hd_u).fun_add hd_t).fun_add
        (hasDerivAt_const s (((d : ℝ) • Λ) i i))).congr_deriv (by ring)
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const s _
  have hB2 : ∀ i j, HasDerivAt (fun r => B' r i j) (B'' s₀ i j) s₀ := fun i j => by
    dsimp only [B', B'']
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hd_u : HasDerivAt (fun r => us r i) (Δu i) s₀ :=
        ((hasDerivAt_const s₀ (u i)).fun_add ((hasDerivAt_id' s₀).mul_const (Δu i))).congr_deriv (by ring)
      have h1 := ((((hasDerivAt_priceA' (hus₀ i).le).comp s₀ hd_u).mul_const (Δu i)).add_const (Δt i)).congr_deriv
        (by ring : priceA'' (us s₀ i) * Δu i * Δu i = priceA'' (us s₀ i) * (Δu i) ^ 2)
      exact h1
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const s₀ 0
  obtain ⟨hd1, hd2⟩ := hasDerivAt_trace_W_P H W W' W'' (fun s => priceB Λ (us s) (ts s)) B' B''
    hpos_ev hW1 hW2 hB1 hB2
  have hsum_d : HasDerivAt (fun r => ∑ j : Fin d, ts r j) (∑ j, Δt j) s₀ := by
    have hrew : (fun r => ∑ j : Fin d, ts r j) = fun r => (∑ j, t j) + r * ∑ j, Δt j := by
      ext r; unfold ts; rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hrew]
    exact ((hasDerivAt_const s₀ (∑ j, t j)).fun_add ((hasDerivAt_id' s₀).mul_const (∑ j, Δt j))).congr_deriv (by ring)
  constructor
  · exact (hsum_d.fun_add hd1).congr_deriv (by ring)
  · have hfun : (fun s => (∑ j, Δt j) + ((W' s * P s).trace - (W s * P s * B' s * P s).trace)) =
        (fun s => (∑ j, Δt j) + (W' s * P s).trace - (W s * P s * B' s * P s).trace) := by
      ext s; ring
    rw [← hfun]
    exact ((hasDerivAt_const s₀ (∑ j, Δt j)).fun_add hd2).congr_deriv (by ring)

/-- Helper 2 for `lem_variation`: convexity of `baseGamma Λ H u + 633 * ∑ j, pricePhi (u j)`. -/
private lemma lem_variation_lower_convex {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) (hu : ∀ j, 1 < u j) (hv : ∀ j, 1 < v j)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    baseGamma Λ H ((1 - θ) • u + θ • v) + 633 * ∑ j, pricePhi (((1 - θ) • u + θ • v) j) ≤
      (1 - θ) * (baseGamma Λ H u + 633 * ∑ j, pricePhi (u j)) +
      θ * (baseGamma Λ H v + 633 * ∑ j, pricePhi (v j)) := by
  obtain ⟨t₁, ht₁, _, ht₁_opt⟩ := (baseGamma_minimizer_props hΛ H (fun j => (hu j).le)).1
  obtain ⟨t₂, ht₂, _, ht₂_opt⟩ := (baseGamma_minimizer_props hΛ H (fun j => (hv j).le)).1
  let Δu : Fin d → ℝ := v - u
  let Δt : Fin d → ℝ := t₂ - t₁
  let us : ℝ → Fin d → ℝ := fun s j => u j + s * Δu j
  let ts : ℝ → Fin d → ℝ := fun s j => t₁ j + s * Δt j
  have hus_gt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 1 < us s j := fun s hs j => by
    dsimp only [us, Δu]; simp only [Pi.sub_apply]
    by_cases hs0 : s = 0
    · subst hs0; linarith [hu j]
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      nlinarith [hu j, hv j, hs.2]
  have hts_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ ts s j := fun s hs j => by
    dsimp only [ts, Δt]; simp only [Pi.sub_apply]; nlinarith [ht₁ j, ht₂ j, hs.1, hs.2]
  let F : ℝ → ℝ := fun s => priceObj Λ H (us s) (ts s) + 633 * ∑ j, pricePhi (us s j)
  let F' : ℝ → ℝ := fun s =>
    (∑ j, Δt j) +
    (Matrix.diagonal (fun j => priceW' (us s j) * Δu j) * restrictedInv H (priceB Λ (us s) (ts s))).trace -
    (Matrix.diagonal (fun j => priceW (us s j)) * restrictedInv H (priceB Λ (us s) (ts s)) *
      Matrix.diagonal (fun j => priceA' (us s j) * Δu j + Δt j) * restrictedInv H (priceB Λ (us s) (ts s))).trace +
    633 * ∑ j, pricePhi' (us s j) * Δu j
  let F'' : ℝ → ℝ := fun s =>
    let Ps := restrictedInv H (priceB Λ (us s) (ts s))
    let Ws := Matrix.diagonal (fun j => priceW (us s j))
    let W's := Matrix.diagonal (fun j => priceW' (us s j) * Δu j)
    let W''s := Matrix.diagonal (fun j => priceW'' (us s j) * (Δu j) ^ 2)
    let B's := Matrix.diagonal (fun j => priceA' (us s j) * Δu j + Δt j)
    let B''s := Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2)
    (W''s * Ps).trace - (Ws * Ps * B''s * Ps).trace - 2 * (W's * Ps * B's * Ps).trace +
    2 * (Ws * Ps * B's * Ps * B's * Ps).trace + 633 * ∑ j, pricePhi'' (us s j) * (Δu j) ^ 2
  have hF_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' s) s ∧ HasDerivAt F' (F'' s) s := by
    intro s hs
    obtain ⟨hd1, hd2⟩ := lem_variation_line_deriv hΛ H u Δu t₁ Δt s (hus_gt1 s hs) (hts_nn s hs)
    have hphi1 : HasDerivAt (fun r => 633 * ∑ j, pricePhi (us r j)) (633 * ∑ j, pricePhi' (us s j) * Δu j) s := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 633
      have hdu : HasDerivAt (fun r => us r j) (Δu j) s :=
        ((hasDerivAt_const s (u j)).fun_add ((hasDerivAt_id' s).mul_const (Δu j))).congr_deriv (by ring)
      exact (hasDerivAt_pricePhi (hus_gt1 s hs j)).comp s hdu
    have hphi2 : HasDerivAt (fun r => 633 * ∑ j, pricePhi' (us r j) * Δu j)
        (633 * ∑ j, pricePhi'' (us s j) * (Δu j) ^ 2) s := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 633
      have hdu : HasDerivAt (fun r => us r j) (Δu j) s :=
        ((hasDerivAt_const s (u j)).fun_add ((hasDerivAt_id' s).mul_const (Δu j))).congr_deriv (by ring)
      have hd := (((hasDerivAt_pricePhi' (hus_gt1 s hs j).le).comp s hdu).mul_const (Δu j)).congr_deriv
        (by ring : pricePhi'' (us s j) * Δu j * Δu j = pricePhi'' (us s j) * (Δu j) ^ 2)
      exact hd
    exact ⟨hd1.fun_add hphi1, hd2.fun_add hphi2⟩
  have hF''_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F'' s := by
    intro s hs
    have hss : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hu1 : ∀ j, 1 ≤ us s j := fun j => (hus_gt1 s hss j).le
    let Ps := restrictedInv H (priceB Λ (us s) (ts s))
    have hBs := posDefOn_of_posDef H (priceB_posDef hΛ hu1 (hts_nn s hss))
    have hPs_psd := (restrictedInv_props hBs).2.1
    have hT1 : 0 ≤ (Matrix.diagonal (fun j => priceW'' (us s j) * (Δu j) ^ 2) * Ps).trace :=
      trace_diag_mul_nonneg (fun j => mul_nonneg (priceW''_nonneg (hu1 j)) (sq_nonneg _)) hPs_psd
    have hT2 : 0 ≤ -(Matrix.diagonal (fun j => priceW (us s j)) * Ps *
        Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) * Ps).trace := by
      have hPWP_psd : (Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps).PosSemidef := by
        have hW_psd : (Matrix.diagonal (fun j => priceW (us s j))).PosSemidef :=
          Matrix.posSemidef_diagonal_iff.mpr fun j => (priceW_pos (hu1 j)).le
        have : Psᴴ * Matrix.diagonal (fun j => priceW (us s j)) * Ps =
            Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps := by rw [hPs_psd.isHermitian.eq]
        rw [← this]; exact hW_psd.conjTranspose_mul_mul_same Ps
      have hcomm : -(Matrix.diagonal (fun j => priceW (us s j)) * Ps *
            Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) * Ps).trace =
          (Matrix.diagonal (fun j => (-priceA'' (us s j)) * (Δu j) ^ 2) *
            (Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps)).trace := by
        have h1 : (Matrix.diagonal (fun j => priceW (us s j)) * Ps *
            Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) * Ps).trace =
            (Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) *
            (Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps)).trace := by
          calc (Matrix.diagonal (fun j => priceW (us s j)) * Ps *
                  Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) * Ps).trace
              = (Ps * (Matrix.diagonal (fun j => priceW (us s j)) * Ps *
                  Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2))).trace := Matrix.trace_mul_comm _ _
            _ = ((Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps) *
                  Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2)).trace := by simp only [Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun j => priceA'' (us s j) * (Δu j) ^ 2) *
                  (Ps * Matrix.diagonal (fun j => priceW (us s j)) * Ps)).trace := Matrix.trace_mul_comm _ _
        rw [h1, ← Matrix.trace_neg, ← Matrix.neg_mul]
        congr 2; ext i j; by_cases h : i = j <;> simp [h]
      rw [hcomm]
      exact trace_diag_mul_nonneg (fun j => mul_nonneg (by linarith [priceA''_nonpos (hu1 j)]) (sq_nonneg _)) hPWP_psd
    have hB'_herm : (Matrix.diagonal (fun j => priceA' (us s j) * Δu j + Δt j)).IsHermitian := by
      rw [Matrix.IsHermitian, real_conjTranspose_eq_transpose, Matrix.diagonal_transpose]
    have hcs := trace_cauchy_schwarz_price hPs_psd hB'_herm
      (w := fun j => priceW (us s j)) (w' := fun j => priceW' (us s j) * Δu j)
      (fun j => priceW_pos (hu1 j))
    have hX_le : (Matrix.diagonal (fun j => (priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * Ps).trace ≤
        1266 * ∑ j : Fin d, pricePhi'' (us s j) * (Δu j) ^ 2 := by
      have htr : (Matrix.diagonal (fun j => (priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * Ps).trace =
          ∑ j : Fin d, ((priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * Ps j j := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [htr, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hPjj : Ps j j ≤ (priceA (us s j))⁻¹ := by
        refine restrictedInv_le_inv_diag hBs (fun i => priceA_pos (hu1 i)) (fun h _ => ?_) j
        dsimp only [priceB]
        rw [Matrix.add_mulVec, dotProduct_add]
        have hD : dotProduct h ((Matrix.diagonal (fun i => priceA (us s i) + ts s i)).mulVec h) =
            ∑ i : Fin d, (priceA (us s i) + ts s i) * (h i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i : Fin d, priceA (us s i) * (h i) ^ 2 ≤
            ∑ i : Fin d, (priceA (us s i) + ts s i) * (h i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by nlinarith [hts_nn s hss i, sq_nonneg (h i)]
        have hnn : 0 ≤ dotProduct h (((d : ℝ) • Λ).mulVec h) := by
          simpa only [star_trivial] using (hΛ.smul (Nat.cast_nonneg d)).dotProduct_mulVec_nonneg h
        rw [hD]; exact le_add_of_le_of_nonneg h1 hnn
      have hbound := priceW'_sq_div_priceW_priceA_le (hu1 j)
      have hrew : ((priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * (priceA (us s j))⁻¹ =
          ((priceW' (us s j)) ^ 2 / (priceW (us s j) * priceA (us s j))) * (Δu j) ^ 2 := by
        rw [mul_pow]; ring
      calc ((priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * Ps j j
          ≤ ((priceW' (us s j) * Δu j) ^ 2 / priceW (us s j)) * (priceA (us s j))⁻¹ :=
            mul_le_mul_of_nonneg_left hPjj (div_nonneg (sq_nonneg _) (priceW_pos (hu1 j)).le)
        _ = ((priceW' (us s j)) ^ 2 / (priceW (us s j) * priceA (us s j))) * (Δu j) ^ 2 := hrew
        _ ≤ (1266 * pricePhi'' (us s j)) * (Δu j) ^ 2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
        _ = 1266 * (pricePhi'' (us s j) * (Δu j) ^ 2) := by ring
    have habs_le := le_abs_self ((Matrix.diagonal (fun j => priceW' (us s j) * Δu j) * Ps *
      Matrix.diagonal (fun j => priceA' (us s j) * Δu j + Δt j) * Ps).trace)
    dsimp only [F'']
    linarith
  have hconv := convexOn_Icc_of_hasDeriv2_nonneg zero_le_one
    (fun s hs => (hF_d s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hF_d s hs).2.continuousAt.continuousWithinAt)
    (fun s hs => (hF_d s ⟨hs.1.le, hs.2.le⟩).1)
    (fun s hs => (hF_d s ⟨hs.1.le, hs.2.le⟩).2)
    hF''_nn
  have hc := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have hus_θ : us θ = (1 - θ) • u + θ • v := by ext j; simp [us, Δu]; ring
  have hus_0 : us 0 = u := by ext j; simp [us]
  have hus_1 : us 1 = v := by ext j; simp [us, Δu]
  have hts_0 : ts 0 = t₁ := by ext j; simp [ts]
  have hts_1 : ts 1 = t₂ := by ext j; simp [ts, Δt]
  have hmin_θ : baseGamma Λ H ((1 - θ) • u + θ • v) ≤ priceObj Λ H (us θ) (ts θ) := by
    rw [← hus_θ]
    exact (baseGamma_minimizer_props hΛ H (fun j => (hus_gt1 θ hθ j).le)).2.1 (ts θ) (hts_nn θ hθ)
  dsimp only [F] at hc
  rw [hus_θ] at hmin_θ
  rw [hus_θ, hus_0, hus_1, hts_0, hts_1, ht₁_opt, ht₂_opt] at hc
  linarith

/-- Helper 3 for `lem_variation`: concavity of `baseGamma Λ H u - 1000 * ∑ j, pricePhi (u j)`. -/
private lemma lem_variation_upper_concave {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) (hu : ∀ j, 1 < u j) (hv : ∀ j, 1 < v j)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) * (baseGamma Λ H u - 1000 * ∑ j, pricePhi (u j)) +
    θ * (baseGamma Λ H v - 1000 * ∑ j, pricePhi (v j)) ≤
      baseGamma Λ H ((1 - θ) • u + θ • v) - 1000 * ∑ j, pricePhi (((1 - θ) • u + θ • v) j) := by
  let Δu : Fin d → ℝ := v - u
  let us : ℝ → Fin d → ℝ := fun s j => u j + s * Δu j
  have hus_gt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 1 < us s j := fun s hs j => by
    dsimp only [us, Δu]; simp only [Pi.sub_apply]
    by_cases hs0 : s = 0
    · subst hs0; linarith [hu j]
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      nlinarith [hu j, hv j, hs.2]
  let F : ℝ → ℝ := fun s => baseGamma Λ H (us s) - 1000 * ∑ j, pricePhi (us s j)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have hus_cont : Continuous us := continuous_pi fun j => continuous_const.add (continuous_id.mul continuous_const)
    have h1 : ContinuousOn (fun s => baseGamma Λ H (us s)) (Set.Icc 0 1) :=
      (continuousOn_baseGamma hΛ H).comp hus_cont.continuousOn (fun s hs j => (hus_gt1 s hs j).le)
    have h2 : ContinuousOn (fun s => 1000 * ∑ j, pricePhi (us s j)) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ =>
        continuousOn_pricePhi.comp ((continuous_apply j).comp hus_cont).continuousOn (fun s hs => (hus_gt1 s hs j).le))
    exact h1.sub h2
  have hconc := concaveOn_Icc_of_upper_barrier zero_le_one hF_cont fun s₀ hs₀ => by
    have hs₀I : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
    obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ H (fun j => (hus_gt1 s₀ hs₀I j).le)).1
    let ψ : ℝ → ℝ := fun s => priceObj Λ H (us s) t0 - 1000 * ∑ j, pricePhi (us s j)
    let ψ' : ℝ → ℝ := fun s =>
      (Matrix.diagonal (fun j => priceW' (us s j) * Δu j) * restrictedInv H (priceB Λ (us s) t0)).trace -
      (Matrix.diagonal (fun j => priceW (us s j)) * restrictedInv H (priceB Λ (us s) t0) *
        Matrix.diagonal (fun j => priceA' (us s j) * Δu j) * restrictedInv H (priceB Λ (us s) t0)).trace -
      1000 * ∑ j, pricePhi' (us s j) * Δu j
    let Ps := restrictedInv H (priceB Λ (us s₀) t0)
    let Ws := Matrix.diagonal (fun j => priceW (us s₀ j))
    let W's := Matrix.diagonal (fun j => priceW' (us s₀ j) * Δu j)
    let W''s := Matrix.diagonal (fun j => priceW'' (us s₀ j) * (Δu j) ^ 2)
    let B's := Matrix.diagonal (fun j => priceA' (us s₀ j) * Δu j)
    let B''s := Matrix.diagonal (fun j => priceA'' (us s₀ j) * (Δu j) ^ 2)
    let c2 : ℝ :=
      (W''s * Ps).trace - (Ws * Ps * B''s * Ps).trace - 2 * (W's * Ps * B's * Ps).trace +
      2 * (Ws * Ps * B's * Ps * B's * Ps).trace - 1000 * ∑ j, pricePhi'' (us s₀ j) * (Δu j) ^ 2
    refine ⟨ψ, ψ', c2, fun s hs => ?_, by dsimp only [ψ, F]; rw [ht0_opt], fun s hs => ?_, ?_, ?_⟩
    · dsimp only [ψ, F]
      linarith [(baseGamma_minimizer_props hΛ H (fun j => (hus_gt1 s hs j).le)).2.1 t0 ht0]
    · have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have hd1 := (lem_variation_line_deriv hΛ H u Δu t0 0 s (hus_gt1 s hsI) (by simpa using ht0)).1
      have hphi1 : HasDerivAt (fun r => 1000 * ∑ j, pricePhi (us r j)) (1000 * ∑ j, pricePhi' (us s j) * Δu j) s := by
        refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 1000
        have hdu : HasDerivAt (fun r => us r j) (Δu j) s :=
          ((hasDerivAt_const s (u j)).fun_add ((hasDerivAt_id' s).mul_const (Δu j))).congr_deriv (by ring)
        exact (hasDerivAt_pricePhi (hus_gt1 s hsI j)).comp s hdu
      have hsub := hd1.fun_sub hphi1
      have hfun : (fun r => priceObj Λ H (fun j => u j + r * Δu j) (fun j => t0 j + r * (0 : Fin d → ℝ) j) -
          1000 * ∑ j, pricePhi (us r j)) = ψ := by
        ext r; simp [ψ, us]
      rw [hfun] at hsub
      exact hsub.congr_deriv (by simp [ψ', us])
    · have hd2 := (lem_variation_line_deriv hΛ H u Δu t0 0 s₀ (hus_gt1 s₀ hs₀I) (by simpa using ht0)).2
      have hphi2 : HasDerivAt (fun r => 1000 * ∑ j, pricePhi' (us r j) * Δu j)
          (1000 * ∑ j, pricePhi'' (us s₀ j) * (Δu j) ^ 2) s₀ := by
        refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 1000
        have hdu : HasDerivAt (fun r => us r j) (Δu j) s₀ :=
          ((hasDerivAt_const s₀ (u j)).fun_add ((hasDerivAt_id' s₀).mul_const (Δu j))).congr_deriv (by ring)
        have hd := (((hasDerivAt_pricePhi' (hus_gt1 s₀ hs₀I j).le).comp s₀ hdu).mul_const (Δu j)).congr_deriv
          (by ring : pricePhi'' (us s₀ j) * Δu j * Δu j = pricePhi'' (us s₀ j) * (Δu j) ^ 2)
        exact hd
      have hsub := hd2.fun_sub hphi2
      have hfun : (fun r => (∑ j : Fin d, (0 : Fin d → ℝ) j) +
          (Matrix.diagonal (fun j => priceW' (us r j) * Δu j) *
            restrictedInv H (priceB Λ (us r) (fun j => t0 j + r * (0 : Fin d → ℝ) j))).trace -
          (Matrix.diagonal (fun j => priceW (us r j)) *
            restrictedInv H (priceB Λ (us r) (fun j => t0 j + r * (0 : Fin d → ℝ) j)) *
            Matrix.diagonal (fun j => priceA' (us r j) * Δu j + (0 : Fin d → ℝ) j) *
            restrictedInv H (priceB Λ (us r) (fun j => t0 j + r * (0 : Fin d → ℝ) j))).trace -
          1000 * ∑ j, pricePhi' (us r j) * Δu j) = ψ' := by
        ext r; simp [ψ', us]
      rw [hfun] at hsub
      exact hsub.congr_deriv (by simp [c2, Ps, Ws, W's, W''s, B's, B''s, us])
    · have hu1 : ∀ j, 1 ≤ us s₀ j := fun j => (hus_gt1 s₀ hs₀I j).le
      have hBs := posDefOn_of_posDef H (priceB_posDef hΛ hu1 ht0)
      have hPs_psd := (restrictedInv_props hBs).2.1
      have hFOC := ((baseGamma_minimizer_props hΛ H hu1).2.2 t0 ht0 ht0_opt).1
      have hP_le_Dinv : ∀ j : Fin d, Ps j j ≤ (priceA (us s₀ j))⁻¹ := fun j => by
        refine restrictedInv_le_inv_diag hBs (fun i => priceA_pos (hu1 i)) (fun h _ => ?_) j
        dsimp only [priceB]; rw [Matrix.add_mulVec, dotProduct_add]
        have hD : dotProduct h ((Matrix.diagonal (fun i => priceA (us s₀ i) + t0 i)).mulVec h) =
            ∑ i : Fin d, (priceA (us s₀ i) + t0 i) * (h i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i : Fin d, priceA (us s₀ i) * (h i) ^ 2 ≤
            ∑ i : Fin d, (priceA (us s₀ i) + t0 i) * (h i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by nlinarith [ht0 i, sq_nonneg (h i)]
        have hnn : 0 ≤ dotProduct h (((d : ℝ) • Λ).mulVec h) := by
          simpa only [star_trivial] using (hΛ.smul (Nat.cast_nonneg d)).dotProduct_mulVec_nonneg h
        rw [hD]; exact le_add_of_le_of_nonneg h1 hnn
      have hY_le : (Ws * Ps * B's * Ps * B's * Ps).trace ≤
          ∑ j : Fin d, ((priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j)) * (Δu j) ^ 2 := by
        let Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j => (priceA (us s₀ j))⁻¹)
        have hDP_psd : (Dinv - Ps).PosSemidef := by
          have hD_pd : (Matrix.diagonal (fun j => priceA (us s₀ j))).PosDef :=
            Matrix.posDef_diagonal_iff.mpr fun j => priceA_pos (hu1 j)
          have hDinv_eq : Dinv = restrictedInv (⊤ : Submodule ℝ (Fin d → ℝ))
              (Matrix.diagonal (fun j => priceA (us s₀ j))) := by
            obtain ⟨_, _, _, hTeq, _, _⟩ := restrictedInv_props (posDefOn_of_posDef ⊤ hD_pd)
            have hmul : Matrix.diagonal (fun j => priceA (us s₀ j)) *
                restrictedInv ⊤ (Matrix.diagonal (fun j => priceA (us s₀ j))) = 1 := by
              ext i k
              have h := hTeq (Pi.single i 1) Submodule.mem_top (Pi.single k 1)
              have hL : dotProduct (Pi.single i (1 : ℝ)) ((Matrix.diagonal (fun j => priceA (us s₀ j))).mulVec
                  ((restrictedInv ⊤ (Matrix.diagonal (fun j => priceA (us s₀ j)))).mulVec (Pi.single k 1))) =
                  (Matrix.diagonal (fun j => priceA (us s₀ j)) *
                    restrictedInv ⊤ (Matrix.diagonal (fun j => priceA (us s₀ j)))) i k := by
                rw [Matrix.mulVec_mulVec]; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
              have hR : dotProduct (Pi.single i (1 : ℝ)) (Pi.single k 1) = (1 : Matrix (Fin d) (Fin d) ℝ) i k := by
                simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
              linarith
            have hinv1 := Matrix.inv_eq_right_inv hmul
            have hinv2 : (Matrix.diagonal (fun j => priceA (us s₀ j)))⁻¹ = Dinv := by
              refine Matrix.inv_eq_right_inv ?_
              ext i k; by_cases h : i = k
              · subst h; simp [Dinv, mul_inv_cancel₀ (priceA_pos (hu1 i)).ne']
              · simp [Dinv, h]
            rw [← hinv2, hinv1]
          refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
            ⟨(Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)).sub hPs_psd.isHermitian, fun x => ?_⟩
          simp only [star_trivial]
          rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, hDinv_eq]
          have h1 := restrictedInv_antitone_matrix (posDefOn_of_posDef H hD_pd) hBs (fun h _ => by
            dsimp only [priceB]; rw [Matrix.add_mulVec, dotProduct_add]
            have hD1 : dotProduct h ((Matrix.diagonal (fun i => priceA (us s₀ i))).mulVec h) =
                ∑ i, priceA (us s₀ i) * (h i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
            have hD2 : dotProduct h ((Matrix.diagonal (fun i => priceA (us s₀ i) + t0 i)).mulVec h) =
                ∑ i, (priceA (us s₀ i) + t0 i) * (h i) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
            have hle : ∑ i, priceA (us s₀ i) * (h i) ^ 2 ≤ ∑ i, (priceA (us s₀ i) + t0 i) * (h i) ^ 2 :=
              Finset.sum_le_sum fun i _ => by nlinarith [ht0 i, sq_nonneg (h i)]
            have hnn : 0 ≤ dotProduct h (((d : ℝ) • Λ).mulVec h) := by
              simpa only [star_trivial] using (hΛ.smul (Nat.cast_nonneg d)).dotProduct_mulVec_nonneg h
            rw [hD1, hD2]; exact le_add_of_le_of_nonneg hle hnn) x
          have h2 := restrictedInv_mono_subspace (le_top : H ≤ ⊤) (posDefOn_of_posDef ⊤ hD_pd) x
          exact h1.trans h2
        let M : Matrix (Fin d) (Fin d) ℝ := B's * Ps * Ws * Ps * B's
        have hM_psd : M.PosSemidef := by
          have hW_psd : Ws.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun j => (priceW_pos (hu1 j)).le
          have hPsB_h : (Ps * B's)ᴴ = B's * Ps := by
            rw [Matrix.conjTranspose_mul, hPs_psd.isHermitian.eq, real_conjTranspose_eq_transpose,
              Matrix.diagonal_transpose]
          have hM_eq : M = (Ps * B's)ᴴ * Ws * (Ps * B's) := by
            rw [hPsB_h]; dsimp only [M]; simp only [Matrix.mul_assoc]
          rw [hM_eq]; exact hW_psd.conjTranspose_mul_mul_same (Ps * B's)
        have htr_ge : 0 ≤ (M * (Dinv - Ps)).trace := by
          let SM := CFC.sqrt M
          have hSM_sq : SM * SM = M := by rw [← sq]; exact CFC.sq_sqrt M hM_psd.nonneg
          have hSM_h : SM.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
          have htr1 : (M * (Dinv - Ps)).trace = (SMᴴ * (Dinv - Ps) * SM).trace := by
            rw [hSM_h.eq]
            calc (M * (Dinv - Ps)).trace = ((SM * SM) * (Dinv - Ps)).trace := by rw [hSM_sq]
              _ = (SM * (SM * (Dinv - Ps))).trace := by rw [Matrix.mul_assoc]
              _ = ((SM * (Dinv - Ps)) * SM).trace := Matrix.trace_mul_comm _ _
          rw [htr1]; exact (hDP_psd.conjTranspose_mul_mul_same SM).trace_nonneg
        have htr_M_P : (M * Ps).trace = (Ws * Ps * B's * Ps * B's * Ps).trace := by
          calc (M * Ps).trace = ((B's * Ps) * (Ws * Ps * B's * Ps)).trace := by dsimp only [M]; simp only [Matrix.mul_assoc]
            _ = ((Ws * Ps * B's * Ps) * (B's * Ps)).trace := Matrix.trace_mul_comm _ _
            _ = (Ws * Ps * B's * Ps * B's * Ps).trace := by simp only [Matrix.mul_assoc]
        have htr_M_D : (M * Dinv).trace =
            ∑ j : Fin d, (Ps * Ws * Ps) j j * ((priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j)) * (Δu j) ^ 2 := by
          have h1 : (M * Dinv).trace = ∑ j : Fin d, M j j * (priceA (us s₀ j))⁻¹ := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dinv, Matrix.diagonal_apply, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hMjj : M j j = (priceA' (us s₀ j) * Δu j) ^ 2 * (Ps * Ws * Ps) j j := by
            have hM_eq : M = B's * (Ps * Ws * Ps) * B's := by dsimp only [M]; simp only [Matrix.mul_assoc]
            rw [hM_eq]
            simp only [Matrix.mul_apply, B's, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rw [hMjj, div_eq_mul_inv]; ring
        have htr_le : (Ws * Ps * B's * Ps * B's * Ps).trace ≤ (M * Dinv).trace := by
          rw [Matrix.mul_sub, Matrix.trace_sub, htr_M_P] at htr_ge; linarith
        rw [htr_M_D] at htr_le
        refine htr_le.trans (Finset.sum_le_sum fun j _ => ?_)
        have h1 := hFOC j
        have hnn : 0 ≤ ((priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j)) * (Δu j) ^ 2 :=
          mul_nonneg (div_nonneg (sq_nonneg _) (priceA_pos (hu1 j)).le) (sq_nonneg _)
        nlinarith
      have hB'_herm : B's.IsHermitian := by
        dsimp only [B's]; rw [Matrix.IsHermitian, real_conjTranspose_eq_transpose, Matrix.diagonal_transpose]
      have hcs := trace_cauchy_schwarz_price hPs_psd hB'_herm
        (w := fun j => priceW (us s₀ j)) (w' := fun j => priceW' (us s₀ j) * Δu j)
        (fun j => priceW_pos (hu1 j))
      have hX_le : (Matrix.diagonal (fun j => (priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * Ps).trace ≤
          1266 * ∑ j : Fin d, pricePhi'' (us s₀ j) * (Δu j) ^ 2 := by
        have htr : (Matrix.diagonal (fun j => (priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * Ps).trace =
            ∑ j : Fin d, ((priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * Ps j j := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [htr, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hbound := priceW'_sq_div_priceW_priceA_le (hu1 j)
        have hrew : ((priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * (priceA (us s₀ j))⁻¹ =
            ((priceW' (us s₀ j)) ^ 2 / (priceW (us s₀ j) * priceA (us s₀ j))) * (Δu j) ^ 2 := by
          rw [mul_pow]; ring
        calc ((priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * Ps j j
            ≤ ((priceW' (us s₀ j) * Δu j) ^ 2 / priceW (us s₀ j)) * (priceA (us s₀ j))⁻¹ :=
              mul_le_mul_of_nonneg_left (hP_le_Dinv j) (div_nonneg (sq_nonneg _) (priceW_pos (hu1 j)).le)
          _ = ((priceW' (us s₀ j)) ^ 2 / (priceW (us s₀ j) * priceA (us s₀ j))) * (Δu j) ^ 2 := hrew
          _ ≤ (1266 * pricePhi'' (us s₀ j)) * (Δu j) ^ 2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
          _ = 1266 * (pricePhi'' (us s₀ j) * (Δu j) ^ 2) := by ring
      have hW''_le : (W''s * Ps).trace ≤ ∑ j : Fin d, (priceW'' (us s₀ j) / priceA (us s₀ j)) * (Δu j) ^ 2 := by
        have htr : (W''s * Ps).trace = ∑ j : Fin d, priceW'' (us s₀ j) * (Δu j) ^ 2 * Ps j j := by
          simp only [W''s, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [htr]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (hP_le_Dinv j) (mul_nonneg (priceW''_nonneg (hu1 j)) (sq_nonneg (Δu j)))
        simpa only [div_eq_mul_inv, mul_right_comm] using this
      have hB''_le : -(Ws * Ps * B''s * Ps).trace ≤ ∑ j : Fin d, |priceA'' (us s₀ j)| * (Δu j) ^ 2 := by
        have hcomm : -(Ws * Ps * B''s * Ps).trace =
            ∑ j : Fin d, (Ps * Ws * Ps) j j * (|priceA'' (us s₀ j)| * (Δu j) ^ 2) := by
          have h1 : (Ws * Ps * B''s * Ps).trace = (B''s * (Ps * Ws * Ps)).trace := by
            calc (Ws * Ps * B''s * Ps).trace = (Ps * (Ws * Ps * B''s)).trace := Matrix.trace_mul_comm _ _
              _ = ((Ps * Ws * Ps) * B''s).trace := by simp only [Matrix.mul_assoc]
              _ = (B''s * (Ps * Ws * Ps)).trace := Matrix.trace_mul_comm _ _
          rw [h1]
          have h2 : (B''s * (Ps * Ws * Ps)).trace = ∑ j : Fin d, priceA'' (us s₀ j) * (Δu j) ^ 2 * (Ps * Ws * Ps) j j := by
            simp only [B''s, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_of_nonpos (priceA''_nonpos (hu1 j))]; ring
        rw [hcomm]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := hFOC j
        have hnn : 0 ≤ |priceA'' (us s₀ j)| * (Δu j) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
        nlinarith
      have hcomb_sum : (∑ j : Fin d, (priceW'' (us s₀ j) / priceA (us s₀ j)) * (Δu j) ^ 2) +
          (∑ j : Fin d, |priceA'' (us s₀ j)| * (Δu j) ^ 2) +
          4 * (∑ j : Fin d, ((priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j)) * (Δu j) ^ 2) ≤
          (278 + 48) * ∑ j : Fin d, pricePhi'' (us s₀ j) * (Δu j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := price_second_deriv_upper_bound (hu1 j)
        have h3 : (priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j) ≤ 16 * pricePhi'' (us s₀ j) := by
          have ha' := priceA'_bounds (hu1 j)
          have hHb := priceH_bounds (hu1 j)
          have hH1 := priceH_ge_one (hu1 j)
          have ha'_le : priceA' (us s₀ j) ≤ 1 / (priceH (us s₀ j)) ^ 2 := by
            unfold priceA'
            rw [div_le_div_iff₀ (pow_pos (priceH_pos (hu1 j)) 3) (pow_pos (priceH_pos (hu1 j)) 2)]
            nlinarith
          have hsq : (priceA' (us s₀ j)) ^ 2 ≤ 1 / (priceH (us s₀ j)) ^ 4 := by
            have := pow_le_pow_left₀ ha'.1.le ha'_le 2
            simpa [div_pow, ← pow_mul] using this
          have h1' : (priceA' (us s₀ j)) ^ 2 / priceA (us s₀ j) ≤ (1 / (priceH (us s₀ j)) ^ 4) / priceA (us s₀ j) :=
            div_le_div_of_nonneg_right hsq (priceA_pos (hu1 j)).le
          have h2' : (1 / (priceH (us s₀ j)) ^ 4) / priceA (us s₀ j) = 1 / (us s₀ j * (priceH (us s₀ j)) ^ 2) := by
            unfold priceA
            have hHne : priceH (us s₀ j) ≠ 0 := (priceH_pos (hu1 j)).ne'
            have hune : us s₀ j ≠ 0 := by linarith [hu1 j]
            field_simp
          have h3' : 1 / (us s₀ j * (priceH (us s₀ j)) ^ 2) ≤ 16 * pricePhi'' (us s₀ j) := by
            unfold pricePhi''
            rw [← div_eq_mul_inv, div_le_div_iff₀ (by have := priceH_pos (hu1 j); have := hu1 j; positivity)
              (by have := priceG_pos (hu1 j); have := hu1 j; positivity)]
            have hG2 : (priceG (us s₀ j)) ^ 2 ≤ 16 * (priceH (us s₀ j)) ^ 2 := by
              nlinarith [hHb.1, priceG_pos (hu1 j), priceH_pos (hu1 j)]
            nlinarith [hu1 j]
          exact h1'.trans (h2'.trans_le h3')
        have hsq_nn : 0 ≤ (Δu j) ^ 2 := sq_nonneg _
        nlinarith
      have hcs_lo := neg_le_abs ((W's * Ps * B's * Ps).trace)
      have hsum_nn : 0 ≤ ∑ j : Fin d, pricePhi'' (us s₀ j) * (Δu j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (pricePhi''_pos (hu1 j)).le (sq_nonneg _)
      dsimp only [c2, W's, Ws, Ps, B's] at *
      linarith
  have hc := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have hus_θ : us θ = (1 - θ) • u + θ • v := by ext j; simp [us, Δu]; ring
  have hus_0 : us 0 = u := by ext j; simp [us]
  have hus_1 : us 1 = v := by ext j; simp [us, Δu]
  dsimp only [F] at hc
  rw [hus_θ, hus_0, hus_1] at hc
  linarith

/-- Helper 4 for `lem_variation`: strict interior two-sided tangent remainder bound `u, v > 1`. -/
private lemma lem_variation_rem_gt1 {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) (hu : ∀ j, 1 < u j) (hv : ∀ j, 1 < v j) :
    |baseGamma Λ H v - baseGamma Λ H u - priceGrad Λ H u (v - u)| ≤
      1000 * ∑ j : Fin d, phiRem (u j) (v j) := by
  obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ H (fun j => (hu j).le)).1
  let Δu : Fin d → ℝ := v - u
  have hgrad_eq : priceGrad Λ H u Δu =
      (Matrix.diagonal (fun j => priceW' (u j) * Δu j) * optP Λ H u).trace -
      (Matrix.diagonal (fun j => priceW (u j)) * optP Λ H u *
        Matrix.diagonal (fun j => priceA' (u j) * Δu j) * optP Λ H u).trace := by
    let P := optP Λ H u
    let W := Matrix.diagonal (fun j => priceW (u j))
    have h1 : (Matrix.diagonal (fun j => priceW' (u j) * Δu j) * P).trace =
        ∑ j : Fin d, priceW' (u j) * P j j * Δu j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (W * P * Matrix.diagonal (fun j => priceA' (u j) * Δu j) * P).trace =
        ∑ j : Fin d, priceA' (u j) * (P * W * P) j j * Δu j := by
      have hcomm : (W * P * Matrix.diagonal (fun j => priceA' (u j) * Δu j) * P).trace =
          (Matrix.diagonal (fun j => priceA' (u j) * Δu j) * (P * W * P)).trace := by
        calc (W * P * Matrix.diagonal (fun j => priceA' (u j) * Δu j) * P).trace
            = (P * (W * P * Matrix.diagonal (fun j => priceA' (u j) * Δu j))).trace := Matrix.trace_mul_comm _ _
          _ = ((P * W * P) * Matrix.diagonal (fun j => priceA' (u j) * Δu j)).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun j => priceA' (u j) * Δu j) * (P * W * P)).trace := Matrix.trace_mul_comm _ _
      rw [hcomm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    dsimp only [priceGrad, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, P, W]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd_bar : HasDerivAt (fun s => priceObj Λ H (fun j => u j + s * Δu j) t0) (priceGrad Λ H u Δu) 0 := by
    have h := (lem_variation_line_deriv hΛ H u Δu t0 0 0 (by simpa using hu) (by simpa using ht0)).1
    have hP0 : restrictedInv H (priceB Λ u t0) = optP Λ H u :=
      (optP_eq_of_min hΛ H (fun j => (hu j).le) ht0 ht0_opt).symm
    convert h using 1
    · ext s; simp
    · simp only [zero_mul, add_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add]
      rw [hP0, hgrad_eq]
  have hphi_d : HasDerivAt (fun s => ∑ j : Fin d, pricePhi (u j + s * Δu j))
      (∑ j : Fin d, pricePhi' (u j) * Δu j) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hdu : HasDerivAt (fun s => u j + s * Δu j) (Δu j) 0 :=
      ((hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id' 0).mul_const (Δu j))).congr_deriv (by ring)
    have h1 := (hasDerivAt_pricePhi (by simpa using hu j : 1 < u j + 0 * Δu j)).comp 0 hdu
    simpa only [Function.comp_def, zero_mul, add_zero] using h1
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin d, 1 < u j - ε * Δu j := by
    let M : ℝ := 1 + ∑ j : Fin d, |Δu j|
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨1, zero_lt_one, fun j => j.elim0⟩
    let uMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ (fun j => u j - 1)
    have huMin_pos : 0 < uMin := (Finset.lt_inf'_iff _).mpr fun j _ => by linarith [hu j]
    refine ⟨uMin / (2 * M), div_pos huMin_pos (by positivity), fun j => ?_⟩
    have h1 : uMin ≤ u j - 1 := Finset.inf'_le (fun i => u i - 1) (Finset.mem_univ j)
    have h2 : |Δu j| ≤ M := by
      have : |Δu j| ≤ ∑ i : Fin d, |Δu i| :=
        Finset.single_le_sum (f := fun i => |Δu i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have h3 : (uMin / (2 * M)) * |Δu j| ≤ uMin / 2 := by
      have hM_pos : 0 < M := by positivity
      calc (uMin / (2 * M)) * |Δu j| ≤ (uMin / (2 * M)) * M :=
            mul_le_mul_of_nonneg_left h2 (div_pos huMin_pos (by positivity)).le
        _ = uMin / 2 := by field_simp
    have h4 : (uMin / (2 * M)) * Δu j ≤ (uMin / (2 * M)) * |Δu j| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos huMin_pos (by positivity)).le
    linarith
  obtain ⟨ε, hε_pos, hε_gt1⟩ := hex_eps
  have hupper_rem : baseGamma Λ H v - baseGamma Λ H u - priceGrad Λ H u Δu ≤
      1000 * ∑ j : Fin d, phiRem (u j) (v j) := by
    let ψ : ℝ → ℝ := fun s =>
      priceObj Λ H (fun j => u j + s * Δu j) t0 - 1000 * ∑ j, pricePhi (u j + s * Δu j)
    have hψ_d : HasDerivAt ψ (priceGrad Λ H u Δu - 1000 * ∑ j, pricePhi' (u j) * Δu j) 0 :=
      hd_bar.sub (hphi_d.const_mul 1000)
    have hslope : Filter.Tendsto (fun s : ℝ => s⁻¹ * (ψ s - ψ 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (priceGrad Λ H u Δu - 1000 * ∑ j, pricePhi' (u j) * Δu j)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_d).mono_left
        (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun x (hx : 0 < x) => ne_of_gt hx)
      simpa only [zero_add, smul_eq_mul] using h
    have hle_slope : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (baseGamma Λ H v - 1000 * ∑ j, pricePhi (v j)) - (baseGamma Λ H u - 1000 * ∑ j, pricePhi (u j)) ≤
          s⁻¹ * (ψ s - ψ 0) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with s hs1 hs0
      have hs_pos : 0 < s := hs0
      have hs_I : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs1.le⟩
      have hconc := lem_variation_upper_concave hΛ H u v hu hv hs_I
      have hseg : (1 - s) • u + s • v = fun j => u j + s * Δu j := by ext j; simp [Δu]; ring
      rw [hseg] at hconc
      have hbar : baseGamma Λ H (fun j => u j + s * Δu j) ≤ priceObj Λ H (fun j => u j + s * Δu j) t0 :=
        (baseGamma_minimizer_props hΛ H (fun j => by
          dsimp only [Δu]; simp only [Pi.sub_apply]; nlinarith [hu j, hv j, hs_I.1, hs_I.2])).2.1 t0 ht0
      have hψ0 : ψ 0 = baseGamma Λ H u - 1000 * ∑ j, pricePhi (u j) := by simp [ψ, ht0_opt]
      rw [le_inv_mul_iff₀ hs_pos, hψ0]
      dsimp only [ψ]; linarith
    have hlim_le := ge_of_tendsto hslope hle_slope
    have hrem_sum : ∑ j : Fin d, phiRem (u j) (v j) =
        (∑ j, pricePhi (v j)) - (∑ j, pricePhi (u j)) - ∑ j, pricePhi' (u j) * Δu j := by
      unfold phiRem; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; rfl
    rw [hrem_sum]; linarith
  have hlower_rem : -(633 * ∑ j : Fin d, phiRem (u j) (v j)) ≤
      baseGamma Λ H v - baseGamma Λ H u - priceGrad Λ H u Δu := by
    let ψ : ℝ → ℝ := fun s =>
      priceObj Λ H (fun j => u j + s * Δu j) t0 + 633 * ∑ j, pricePhi (u j + s * Δu j)
    have hψ_d : HasDerivAt ψ (priceGrad Λ H u Δu + 633 * ∑ j, pricePhi' (u j) * Δu j) 0 :=
      hd_bar.add (hphi_d.const_mul 633)
    have hslope_left : Filter.Tendsto (fun s : ℝ => s⁻¹ * (ψ 0 - ψ (-s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (priceGrad Λ H u Δu + 633 * ∑ j, pricePhi' (u j) * Δu j)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_d).mono_left
        (nhdsWithin_mono 0 fun _ h => ne_of_lt h)
      have hcomp : Filter.Tendsto (fun s : ℝ => -s) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_lt_zero.mpr hs
      have h2 := h1.comp hcomp
      refine h2.congr' (Filter.Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_neg]; ring
    have hge_slope : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        s⁻¹ * (ψ 0 - ψ (-s)) ≤
          (baseGamma Λ H v + 633 * ∑ j, pricePhi (v j)) - (baseGamma Λ H u + 633 * ∑ j, pricePhi (u j)) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε_pos), self_mem_nhdsWithin] with s hsε hs0
      have hs_pos : 0 < s := hs0
      let w : Fin d → ℝ := fun j => u j - s * Δu j
      have hw_gt1 : ∀ j : Fin d, 1 < w j := fun j => by
        have hεj := hε_gt1 j
        dsimp only [w]
        have h0 : 0 < s / ε := div_pos hs_pos hε_pos
        have h1 : s / ε ≤ 1 := (div_le_one hε_pos).mpr hsε.le
        have hseg : u j - s * Δu j = (1 - s / ε) * u j + (s / ε) * (u j - ε * Δu j) := by
          have hne : ε ≠ 0 := hε_pos.ne'
          field_simp
          ring
        rw [hseg]; nlinarith [hu j, hεj]
      let μ : ℝ := s / (1 + s)
      have hμ_I : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
      have hcomb : (1 - μ) • w + μ • v = u := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, μ, Δu, Pi.sub_apply]
        have hne : 1 + s ≠ 0 := by linarith
        field_simp
        ring
      have hconv := lem_variation_lower_convex hΛ H w v hw_gt1 hv hμ_I
      rw [hcomb] at hconv
      have hbar : baseGamma Λ H w ≤ priceObj Λ H w t0 :=
        (baseGamma_minimizer_props hΛ H (fun j => (hw_gt1 j).le)).2.1 t0 ht0
      have hψ0 : ψ 0 = baseGamma Λ H u + 633 * ∑ j, pricePhi (u j) := by simp [ψ, ht0_opt]
      have hψms : ψ (-s) = priceObj Λ H w t0 + 633 * ∑ j, pricePhi (w j) := by
        dsimp only [ψ, w]; congr 1
        · congr 1; ext j; ring
        · congr 1; exact Finset.sum_congr rfl fun j _ => by congr 1; ring
      have h1m : 1 - μ = 1 / (1 + s) := by
        dsimp only [μ]
        have hne : 1 + s ≠ 0 := by linarith
        field_simp
        ring
      rw [h1m] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (by linarith : (0 : ℝ) ≤ 1 + s)
      have hne : 1 + s ≠ 0 := by linarith
      have hsimp1 : (1 + s) * ((1 / (1 + s)) * (baseGamma Λ H w + 633 * ∑ j, pricePhi (w j)) +
          (s / (1 + s)) * (baseGamma Λ H v + 633 * ∑ j, pricePhi (v j))) =
          (baseGamma Λ H w + 633 * ∑ j, pricePhi (w j)) +
          s * (baseGamma Λ H v + 633 * ∑ j, pricePhi (v j)) := by field_simp
      rw [hsimp1] at hmul
      rw [inv_mul_le_iff₀ hs_pos, hψ0, hψms]
      linarith
    have hlim_ge := le_of_tendsto hslope_left hge_slope
    have hrem_sum : ∑ j : Fin d, phiRem (u j) (v j) =
        (∑ j, pricePhi (v j)) - (∑ j, pricePhi (u j)) - ∑ j, pricePhi' (u j) * Δu j := by
      unfold phiRem; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; rfl
    rw [hrem_sum]; linarith
  have hrem_nn : 0 ≤ ∑ j : Fin d, phiRem (u j) (v j) :=
    Finset.sum_nonneg fun j _ => phiRem_nonneg (hu j).le (hv j).le
  rw [abs_le]; exact ⟨by linarith, hupper_rem⟩

/-- Continuity of `priceGrad Λ H` on `{u | ∀ j, 1 < u j}` (extracted for heartbeat cleanliness). -/
private lemma continuousOn_priceGrad {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    ContinuousOn (priceGrad Λ H) {u | ∀ j, 1 < u j} := by
  have hrew : priceGrad Λ H = fun u =>
      ∑ j : Fin d, (priceW' (u j) * optP Λ H u j j -
        priceA' (u j) * (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j) •
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) →L[ℝ] ℝ) := by
    ext u h
    simp [priceGrad]
  rw [hrew]
  have hP_c : ContinuousOn (optP Λ H) {u | ∀ i, 1 < u i} :=
    (continuousOn_baseGamma_and_optP hΛ H).2.mono fun u hu i => (hu i).le
  have hW_c : ContinuousOn (fun u : Fin d → ℝ => Matrix.diagonal (fun i => priceW (u i))) {u | ∀ i, 1 < u i} := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    by_cases hab : a = b
    · subst hab; simp only [Matrix.diagonal_apply_eq]
      intro u hu
      exact ((hasDerivAt_priceW (by linarith [hu a])).continuousAt.comp
        (f := fun v : Fin d → ℝ => v a) (continuous_apply a).continuousAt).continuousWithinAt
    · simp only [Matrix.diagonal_apply_ne _ hab]; exact continuousOn_const
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  refine ContinuousOn.smul
    (f := fun u : Fin d → ℝ => priceW' (u j) * optP Λ H u j j -
      priceA' (u j) * (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j)
    ?_ continuousOn_const
  have hW'_c : ContinuousOn (fun u : Fin d → ℝ => priceW' (u j)) {u | ∀ i, 1 < u i} := fun u hu =>
    ((hasDerivAt_priceW' (by linarith [hu j])).continuousAt.comp
      (f := fun v : Fin d → ℝ => v j) (continuous_apply j).continuousAt).continuousWithinAt
  have hA'_c : ContinuousOn (fun u : Fin d → ℝ => priceA' (u j)) {u | ∀ i, 1 < u i} := fun u hu =>
    ((hasDerivAt_priceA' (hu j).le).continuousAt.comp
      (f := fun v : Fin d → ℝ => v j) (continuous_apply j).continuousAt).continuousWithinAt
  have hcoord : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) :=
    (continuous_apply j).comp (continuous_apply j)
  have hPjj : ContinuousOn (fun u : Fin d → ℝ => optP Λ H u j j) {u | ∀ i, 1 < u i} :=
    hcoord.continuousOn.comp hP_c (Set.mapsTo_univ _ _)
  have hPWPjj : ContinuousOn (fun u : Fin d → ℝ =>
      (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j) {u | ∀ i, 1 < u i} := by
    have hrew_pwp : (fun u : Fin d → ℝ =>
        (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j) =
        fun u => ∑ a : Fin d, (optP Λ H u j a * priceW (u a)) * optP Λ H u a j := by
      funext u
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hrew_pwp]
    refine continuousOn_finsetSum Finset.univ fun a _ => ?_
    have hPja : ContinuousOn (fun u : Fin d → ℝ => optP Λ H u j a) {u | ∀ i, 1 < u i} :=
      ((continuous_apply a).comp (continuous_apply j) : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M j a)).continuousOn.comp
        hP_c (Set.mapsTo_univ _ _)
    have hPaj : ContinuousOn (fun u : Fin d → ℝ => optP Λ H u a j) {u | ∀ i, 1 < u i} :=
      ((continuous_apply j).comp (continuous_apply a) : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M a j)).continuousOn.comp
        hP_c (Set.mapsTo_univ _ _)
    have hWa : ContinuousOn (fun u : Fin d → ℝ => priceW (u a)) {u | ∀ i, 1 < u i} := fun u hu =>
      ((hasDerivAt_priceW (by linarith [hu a])).continuousAt.comp
        (f := fun v : Fin d → ℝ => v a) (continuous_apply a).continuousAt).continuousWithinAt
    exact (hPja.mul hWa).mul hPaj
  exact (hW'_c.mul hPjj).sub (hA'_c.mul hPWPjj)

/-- **Lemma 4 (`lem:variation`, Variation of the price, Section 3.2)**:
For any `Λ ≥ 0` and subspace `H ≤ ℝ^d`:
1. `baseG Λ H` is continuously differentiable on `{u | ∀ j, 1 < u j}` with derivative `priceGrad Λ H u`.
2. Gradient bound: `|priceGrad Λ H u (Pi.single j 1)| ≤ 1029 / (priceG (u j))^2` for all `u ≥ 1`.
3. Two-sided tangent remainder bound (`eq:tangent`): for ALL `u` with `∀ j, 1 < u j` and ALL `v`
   with `∀ j, 1 ≤ v j`:
   `|baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)| ≤ 1000 * ∑ j, phiRem (u j) (v j)`! -/
theorem lem_variation {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    (H : Submodule ℝ (Fin d → ℝ)) :
    (∀ u : Fin d → ℝ, (∀ j, 1 < u j) → HasFDerivAt (baseG Λ H) (priceGrad Λ H u) u) ∧
    ContinuousOn (priceGrad Λ H) {u | ∀ j, 1 < u j} ∧
    (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → ∀ j : Fin d,
      |priceGrad Λ H u (Pi.single j 1)| ≤ 1029 / (priceG (u j)) ^ 2) ∧
    (∀ u v : Fin d → ℝ, (∀ j, 1 < u j) → (∀ j, 1 ≤ v j) →
      |baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)| ≤
        1000 * ∑ j : Fin d, phiRem (u j) (v j)) := by
  -- Extend `lem_variation_rem_gt1` down to `v_j ≥ 1` by continuity along `(1 - ε) v + ε u` (`ε → 0+`)!
  have hrem_all : ∀ u v : Fin d → ℝ, (∀ j, 1 < u j) → (∀ j, 1 ≤ v j) →
      |baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)| ≤
        1000 * ∑ j : Fin d, phiRem (u j) (v j) := by
    intro u v hu hv
    have hGdiff : baseG Λ H v - baseG Λ H u = baseGamma Λ H v - baseGamma Λ H u := by
      unfold baseG; ring
    rw [hGdiff]
    let vSeq : ℕ → Fin d → ℝ := fun k j => (1 - 1 / ((k : ℝ) + 2)) * v j + (1 / ((k : ℝ) + 2)) * u j
    have hvSeq_gt1 : ∀ k j, 1 < vSeq k j := fun k j => by
      dsimp only [vSeq]
      have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have hlt1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [hv j, hu j]
    have hvSeq_lim : Filter.Tendsto vSeq Filter.atTop (nhds v) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul (tendsto_const_nhds (x := v j))).add
        (h0.mul (tendsto_const_nhds (x := u j)))
      simpa [vSeq] using h1
    have hLHS : Filter.Tendsto (fun k => |baseGamma Λ H (vSeq k) - baseGamma Λ H u - priceGrad Λ H u (vSeq k - u)|)
        Filter.atTop (nhds |baseGamma Λ H v - baseGamma Λ H u - priceGrad Λ H u (v - u)|) := by
      have hG_lim : Filter.Tendsto (fun k => baseGamma Λ H (vSeq k)) Filter.atTop (nhds (baseGamma Λ H v)) :=
        ((continuousOn_baseGamma hΛ H) v hv).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvSeq_lim
            (Filter.Eventually.of_forall fun k j => (hvSeq_gt1 k j).le))
      have hL_lim : Filter.Tendsto (fun k => priceGrad Λ H u (vSeq k - u)) Filter.atTop (nhds (priceGrad Λ H u (v - u))) :=
        (priceGrad Λ H u).continuous.tendsto _ |>.comp (hvSeq_lim.sub tendsto_const_nhds)
      exact ((hG_lim.sub tendsto_const_nhds).sub hL_lim).abs
    have hRHS : Filter.Tendsto (fun k => 1000 * ∑ j : Fin d, phiRem (u j) (vSeq k j))
        Filter.atTop (nhds (1000 * ∑ j : Fin d, phiRem (u j) (v j))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ => ?_)
      have hj_lim : Filter.Tendsto (fun k => vSeq k j) Filter.atTop (nhds (v j)) :=
        (continuous_apply j).continuousAt.tendsto.comp hvSeq_lim
      have hphi_lim : Filter.Tendsto (fun k => pricePhi (vSeq k j)) Filter.atTop (nhds (pricePhi (v j))) :=
        (continuousOn_pricePhi (v j) (hv j)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hj_lim
            (Filter.Eventually.of_forall fun k => (hvSeq_gt1 k j).le))
      unfold phiRem
      exact (hphi_lim.sub tendsto_const_nhds).sub (tendsto_const_nhds.mul (hj_lim.sub tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun k =>
      lem_variation_rem_gt1 hΛ H u (vSeq k) hu (hvSeq_gt1 k))
  -- Deduce `HasFDerivAt`, `ContinuousOn (priceGrad Λ H)`, and the gradient bound!
  refine ⟨?fderiv, continuousOn_priceGrad hΛ H, ?gradBound, hrem_all⟩
  case fderiv =>
    intro u hu
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc_pos
    by_cases hd0 : d = 0
    · subst hd0
      refine Filter.Eventually.of_forall fun h => ?_
      have hu0 : u = 0 := funext fun j => j.elim0
      have h0 : h = 0 := funext fun j => j.elim0
      subst hu0; subst h0; simp [priceGrad]; positivity
    let uMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩ (fun j => u j - 1)
    have huMin_pos : 0 < uMin := (Finset.lt_inf'_iff _).mpr fun j _ => by linarith [hu j]
    let δ : ℝ := min uMin (c / (1000 * (d : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min huMin_pos (div_pos hc_pos (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have huh : ∀ j : Fin d, 1 ≤ u j + h j := fun j => by
      have hj : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h j
      have hmin : uMin ≤ u j - 1 := Finset.inf'_le (fun i => u i - 1) (Finset.mem_univ j)
      have hlt : ‖h‖ < uMin := hh.trans_le (min_le_left _ _)
      linarith [(abs_le.mp hj).1]
    have hrem := hrem_all u (u + h) hu huh
    have hsub : u + h - u = h := by abel
    rw [hsub] at hrem
    have hphi_sq : ∀ j : Fin d, phiRem (u j) (u j + h j) ≤ ‖h‖ ^ 2 := fun j => by
      rw [phiRem_eq_integral (hu j).le (huh j)]
      have hsub' : u j + h j - u j = h j := by ring
      rw [hsub']
      have hconst : ∫ _s in (0 : ℝ)..1, ‖h‖ ^ 2 = ‖h‖ ^ 2 := by simp
      rw [← hconst]
      have hint : IntervalIntegrable
          (fun s => (1 - s) * pricePhi'' (u j + s * h j) * (h j) ^ 2) MeasureTheory.volume 0 1 := by
        have hseg : Continuous (fun s : ℝ => u j + s * h j) := by fun_prop
        have hc' : ContinuousOn (fun s => (1 - s) * pricePhi'' (u j + s * h j) * (h j) ^ 2) (Set.Icc 0 1) := by
          intro s hs
          have hsg : 1 ≤ u j + s * h j := by nlinarith [hu j, huh j, hs.1, hs.2]
          have hsg_pos : 0 < u j + s * h j := by linarith
          have hG0 : 1 + Real.log (u j + s * h j) ≠ 0 := (priceG_pos hsg).ne'
          have hp2 : ContinuousAt pricePhi'' (u j + s * h j) := by
            unfold pricePhi'' priceG
            exact (continuousAt_id.mul ((continuousAt_const.add (Real.continuousAt_log hsg_pos.ne')).pow 2)).inv₀
              (mul_ne_zero hsg_pos.ne' (pow_ne_zero 2 hG0))
          exact ((continuousAt_const.sub continuousAt_id).mul (hp2.comp (f := fun s => u j + s * h j) hseg.continuousAt)).mul
            continuousAt_const |>.continuousWithinAt
        exact (hc'.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun s hs => ?_
      have hsg : 1 ≤ u j + s * h j := by nlinarith [hu j, huh j, hs.1, hs.2]
      have hp2_le1 : pricePhi'' (u j + s * h j) ≤ 1 := by
        unfold pricePhi''
        have hG1 := priceG_ge_one hsg
        exact inv_le_one_of_one_le₀ (by nlinarith)
      have hhj : (h j) ^ 2 ≤ ‖h‖ ^ 2 := by
        have : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h j
        rw [← sq_abs (h j)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
      calc (1 - s) * pricePhi'' (u j + s * h j) * (h j) ^ 2
          ≤ 1 * 1 * ‖h‖ ^ 2 := by
            refine mul_le_mul (mul_le_mul h1s_le hp2_le1 (pricePhi''_pos hsg).le zero_le_one)
              hhj (sq_nonneg _) (by norm_num)
        _ = ‖h‖ ^ 2 := by ring
    have hsum_le : 1000 * ∑ j : Fin d, phiRem (u j) (u j + h j) ≤ 1000 * (d : ℝ) * ‖h‖ ^ 2 := by
      calc 1000 * ∑ j : Fin d, phiRem (u j) (u j + h j)
          ≤ 1000 * ∑ _j : Fin d, ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hphi_sq j) (by norm_num)
        _ = 1000 * (d : ℝ) * ‖h‖ ^ 2 := by simp; ring
    have hnorm_lt : 1000 * (d : ℝ) * ‖h‖ ≤ c := by
      have h1 : ‖h‖ ≤ c / (1000 * (d : ℝ) + 1) := hh.le.trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * (d : ℝ) + 1)).mp h1
      nlinarith [norm_nonneg h]
    rw [Real.norm_eq_abs]
    calc |baseG Λ H (u + h) - baseG Λ H u - priceGrad Λ H u h|
        ≤ 1000 * (d : ℝ) * ‖h‖ ^ 2 := hrem.trans hsum_le
      _ = (1000 * (d : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hnorm_lt (norm_nonneg h)
  case gradBound =>
    intro u hu j
    obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ H hu).1
    have hPeq : optP Λ H u = restrictedInv H (priceB Λ u t0) := optP_eq_of_min hΛ H hu ht0 ht0_opt
    have hBs := posDefOn_of_posDef H (priceB_posDef hΛ hu ht0)
    have hP_psd := (restrictedInv_props hBs).2.1
    have hFOC := ((baseGamma_minimizer_props hΛ H hu).2.2 t0 ht0 ht0_opt).1 j
    have hPjj_nn : 0 ≤ optP Λ H u j j := by
      rw [hPeq]; simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hP_psd.dotProduct_mulVec_nonneg (Pi.single j 1)
    have hPjj_le : optP Λ H u j j ≤ (priceA (u j))⁻¹ := by
      rw [hPeq]
      refine restrictedInv_le_inv_diag hBs (fun i => priceA_pos (hu i)) (fun h _ => ?_) j
      dsimp only [priceB]; rw [Matrix.add_mulVec, dotProduct_add]
      have hD : dotProduct h ((Matrix.diagonal (fun i => priceA (u i) + t0 i)).mulVec h) =
          ∑ i, (priceA (u i) + t0 i) * (h i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
      have hle : ∑ i, priceA (u i) * (h i) ^ 2 ≤ ∑ i, (priceA (u i) + t0 i) * (h i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by nlinarith [ht0 i, sq_nonneg (h i)]
      have hΛnn : 0 ≤ dotProduct h (((d : ℝ) • Λ).mulVec h) := by
        simpa only [star_trivial] using (hΛ.smul (Nat.cast_nonneg (α := ℝ) d)).dotProduct_mulVec_nonneg h
      linarith
    have hPWP_nn : 0 ≤ (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j := by
      rw [hPeq]
      have hW_psd : (Matrix.diagonal (fun i => priceW (u i))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun i => (priceW_pos (hu i)).le
      have hpsd : (restrictedInv H (priceB Λ u t0) * Matrix.diagonal (fun i => priceW (u i)) *
          restrictedInv H (priceB Λ u t0)).PosSemidef := by
        have hP_herm := hP_psd.isHermitian.eq
        simpa only [hP_herm] using hW_psd.conjTranspose_mul_mul_same (restrictedInv H (priceB Λ u t0))
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpsd.dotProduct_mulVec_nonneg (Pi.single j 1)
    have hval : priceGrad Λ H u (Pi.single j 1) =
        priceW' (u j) * optP Λ H u j j -
        priceA' (u j) * (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j := by
      simp [priceGrad, Pi.single_apply]
    rw [hval]
    have hW'_nn : 0 ≤ priceW' (u j) := by
      unfold priceW'; have := hu j; positivity
    have h1 : 0 ≤ priceW' (u j) * optP Λ H u j j := mul_nonneg hW'_nn hPjj_nn
    have h2 : priceW' (u j) * optP Λ H u j j ≤ 1013 / (priceG (u j)) ^ 2 := by
      calc priceW' (u j) * optP Λ H u j j
          ≤ priceW' (u j) * (priceA (u j))⁻¹ := mul_le_mul_of_nonneg_left hPjj_le hW'_nn
        _ = priceW' (u j) / priceA (u j) := (div_eq_mul_inv _ _).symm
        _ ≤ 1013 / (priceG (u j)) ^ 2 := priceW'_div_priceA_le (hu j)
    have h3 : 0 ≤ priceA' (u j) * (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j :=
      mul_nonneg (priceA'_bounds (hu j)).1.le hPWP_nn
    have h4 : priceA' (u j) * (optP Λ H u * Matrix.diagonal (fun i => priceW (u i)) * optP Λ H u) j j ≤
        16 / (priceG (u j)) ^ 2 := by
      rw [hPeq]
      calc priceA' (u j) * (restrictedInv H (priceB Λ u t0) * Matrix.diagonal (fun i => priceW (u i)) *
            restrictedInv H (priceB Λ u t0)) j j
          ≤ priceA' (u j) * 1 := mul_le_mul_of_nonneg_left hFOC (priceA'_bounds (hu j)).1.le
        _ = priceA' (u j) := mul_one _
        _ ≤ 16 / (priceG (u j)) ^ 2 := (priceA'_bounds (hu j)).2
    have hadd : (1013 : ℝ) / (priceG (u j)) ^ 2 + 16 / (priceG (u j)) ^ 2 = 1029 / (priceG (u j)) ^ 2 := by ring
    rw [abs_le]; constructor <;> linarith

/-- General forward & reverse law-change comparison (Section 3.2, `eq:lawchange` and its reverse):
for ANY nonnegative `F : (Fin d → ℝ) → ℝ` on `{u | ∀ j, 1 ≤ u j}` with linear gradient map
`gradF` satisfying `|gradF u (Pi.single j 1)| ≤ M₁ / g(u_j)^2` and
`|F v - F u - gradF u (v - u)| ≤ M₂ ∑ D_φ(u_j, v_j)` (`u > 1, v ≥ 1`), for ALL `u, v ≥ 2`:
- Forward: `F v ≤ 2 * F u + (28 * M₂ + 320 * M₁) * ∑ j, phiRem (u j) (v j)`
- Reverse: `F u ≤ 2 * F v + (110 * M₂ + 1280 * M₁) * ∑ j, phiRem (u j) (v j)`! -/
theorem law_change_abstract {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (gradF : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_nn : ∀ u, (∀ j, 1 ≤ u j) → 0 ≤ F u)
    (hgrad : ∀ u, (∀ j, 2 ≤ u j) → ∀ j : Fin d, |gradF u (Pi.single j 1)| ≤ M₁ / (priceG (u j)) ^ 2)
    (hrem : ∀ u v, (∀ j, 2 ≤ u j) → (∀ j, 1 ≤ v j) →
      |F v - F u - gradF u (v - u)| ≤ M₂ * ∑ j : Fin d, phiRem (u j) (v j))
    {u v : Fin d → ℝ} (hu : ∀ j, 2 ≤ u j) (hv : ∀ j, 2 ≤ v j) :
    F v ≤ 2 * F u + (28 * M₂ + 320 * M₁) * ∑ j : Fin d, phiRem (u j) (v j) ∧
    F u ≤ 2 * F v + (110 * M₂ + 1280 * M₁) * ∑ j : Fin d, phiRem (u j) (v j) := by
  classical
  have hgrad_exp : ∀ w : Fin d → ℝ, gradF u w = ∑ j : Fin d, w j * gradF u (Pi.single j 1) := fun w => by
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  let h : Fin d → ℝ := v - u
  have hrem_uv := abs_le.mp (hrem u v hu (fun j => by linarith [hv j]))
  constructor
  · -- Forward comparison: split `h = h₀ + h₁` at threshold `|h j| ≤ u j / 2`!
    let h₀ : Fin d → ℝ := fun j => if |h j| ≤ u j / 2 then h j else 0
    let h₁ : Fin d → ℝ := fun j => h j - h₀ j
    have hsplit : h = h₀ + h₁ := by ext j; simp [h₁]
    have humh₀ : ∀ j : Fin d, 1 ≤ u j - h₀ j := fun j => by
      dsimp only [h₀]; by_cases hs : |h j| ≤ u j / 2
      · rw [ite_eq_left hs]; linarith [(abs_le.mp hs).2, hu j]
      · rw [ite_eq_right hs]; linarith [hu j]
    have hnn_neg := hF_nn (u - h₀) humh₀
    have hrem_neg := (abs_le.mp (hrem u (u - h₀) hu humh₀)).2
    have hdiff_neg : u - h₀ - u = -h₀ := by abel
    rw [hdiff_neg, map_neg] at hrem_neg
    have hphi_neg : ∑ j : Fin d, phiRem (u j) (u j - h₀ j) ≤ 27 * ∑ j : Fin d, phiRem (u j) (v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [h₀]; by_cases hs : |h j| ≤ u j / 2
      · rw [ite_eq_left hs]
        have hcmp := phiRem_compare_segment (hu j) (c := -1) (by norm_num) (by simpa using hs)
        have h1 : u j + (-1) * h j = u j - h j := by ring
        have h2 : u j + h j = v j := by dsimp only [h]; simp only [Pi.sub_apply]; ring
        rw [h1, h2] at hcmp; norm_num at hcmp; exact hcmp
      · rw [ite_eq_right hs, sub_zero, phiRem_self]
        exact mul_nonneg (by norm_num) (phiRem_nonneg (by linarith [hu j]) (by linarith [hv j]))
    have hgrad_h₀ : gradF u h₀ ≤ F u + 27 * M₂ * ∑ j : Fin d, phiRem (u j) (v j) := by
      have hphi_neg' : ∑ j : Fin d, phiRem (u j) ((u - h₀) j) ≤ 27 * ∑ j : Fin d, phiRem (u j) (v j) := by
        simpa using hphi_neg
      have : M₂ * ∑ j, phiRem (u j) ((u - h₀) j) ≤ 27 * M₂ * ∑ j, phiRem (u j) (v j) := by
        have := mul_le_mul_of_nonneg_left hphi_neg' hM₂; linarith
      linarith
    have hgrad_h₁ : gradF u h₁ ≤ 320 * M₁ * ∑ j : Fin d, phiRem (u j) (v j) := by
      rw [hgrad_exp, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [h₁, h₀]
      by_cases hs : |h j| ≤ u j / 2
      · rw [ite_eq_left hs, sub_self, zero_mul]
        exact mul_nonneg (by positivity) (phiRem_nonneg (by linarith [hu j]) (by linarith [hv j]))
      · push Not at hs
        rw [ite_eq_right (not_le_of_gt hs), sub_zero]
        have hbig : (1 / 2 : ℝ) * u j ≤ |v j - u j| := by
          dsimp only [h] at hs; simp only [Pi.sub_apply] at hs; linarith
        have hlb := phiRem_large_step_lower (hu j) (by linarith [hv j]) (α := 1 / 2) (by norm_num) le_rfl hbig
        calc h j * gradF u (Pi.single j 1)
            ≤ |h j| * |gradF u (Pi.single j 1)| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ |v j - u j| * (M₁ / (priceG (u j)) ^ 2) :=
              mul_le_mul_of_nonneg_left (hgrad u hu j) (abs_nonneg _)
          _ = 320 * M₁ * ((1 / 2 / 160) * |v j - u j| / (priceG (u j)) ^ 2) := by ring
          _ ≤ 320 * M₁ * phiRem (u j) (v j) := mul_le_mul_of_nonneg_left hlb (by positivity)
    have hgrad_sum : gradF u h = gradF u h₀ + gradF u h₁ := by rw [hsplit, map_add]
    linarith
  · -- Reverse comparison: split `h = h₀ + h₁` at threshold `|h j| ≤ u j / 4`, evaluate at `u + 2 h₀`!
    let h₀ : Fin d → ℝ := fun j => if |h j| ≤ u j / 4 then h j else 0
    let h₁ : Fin d → ℝ := fun j => h j - h₀ j
    have hsplit : h = h₀ + h₁ := by ext j; simp [h₁]
    have hu2h₀ : ∀ j : Fin d, 1 ≤ u j + 2 * h₀ j := fun j => by
      dsimp only [h₀]; by_cases hs : |h j| ≤ u j / 4
      · rw [ite_eq_left hs]; linarith [(abs_le.mp hs).1, hu j]
      · rw [ite_eq_right hs]; linarith [hu j]
    have hnn_2 := hF_nn (u + (2 : ℝ) • h₀) (fun j => by simpa using hu2h₀ j)
    have hrem_2 := (abs_le.mp (hrem u (u + (2 : ℝ) • h₀) hu (fun j => by simpa using hu2h₀ j))).2
    have hdiff_2 : u + (2 : ℝ) • h₀ - u = (2 : ℝ) • h₀ := by abel
    rw [hdiff_2, map_smul, smul_eq_mul] at hrem_2
    have hphi_2 : ∑ j : Fin d, phiRem (u j) (u j + 2 * h₀ j) ≤ 108 * ∑ j : Fin d, phiRem (u j) (v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [h₀]; by_cases hs : |h j| ≤ u j / 4
      · rw [ite_eq_left hs]
        have hcmp := phiRem_compare_segment (hu j) (h := h j) (c := 2) (by norm_num) (by
          have hmax : max (1 : ℝ) |(2 : ℝ)| = 2 := by norm_num
          rw [hmax]; linarith [hs])
        have h2 : u j + h j = v j := by dsimp only [h]; simp only [Pi.sub_apply]; ring
        rw [h2] at hcmp; norm_num at hcmp; exact hcmp
      · rw [ite_eq_right hs, mul_zero, add_zero, phiRem_self]
        exact mul_nonneg (by norm_num) (phiRem_nonneg (by linarith [hu j]) (by linarith [hv j]))
    have hgrad_h₀ : -(gradF u h₀) ≤ F u / 2 + 54 * M₂ * ∑ j : Fin d, phiRem (u j) (v j) := by
      have hphi_2' : ∑ j : Fin d, phiRem (u j) ((u + (2 : ℝ) • h₀) j) ≤ 108 * ∑ j, phiRem (u j) (v j) := by
        simpa using hphi_2
      have : M₂ * ∑ j, phiRem (u j) ((u + (2 : ℝ) • h₀) j) ≤ 108 * M₂ * ∑ j, phiRem (u j) (v j) := by
        have := mul_le_mul_of_nonneg_left hphi_2' hM₂; linarith
      linarith
    have hgrad_h₁ : -(gradF u h₁) ≤ 640 * M₁ * ∑ j : Fin d, phiRem (u j) (v j) := by
      rw [hgrad_exp, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [h₁, h₀]
      by_cases hs : |h j| ≤ u j / 4
      · rw [ite_eq_left hs, sub_self, zero_mul, neg_zero]
        exact mul_nonneg (by positivity) (phiRem_nonneg (by linarith [hu j]) (by linarith [hv j]))
      · push Not at hs
        rw [ite_eq_right (not_le_of_gt hs), sub_zero]
        have hbig : (1 / 4 : ℝ) * u j ≤ |v j - u j| := by
          dsimp only [h] at hs; simp only [Pi.sub_apply] at hs; linarith
        have hlb := phiRem_large_step_lower (hu j) (by linarith [hv j]) (α := 1 / 4) (by norm_num) (by norm_num) hbig
        calc -(h j * gradF u (Pi.single j 1))
            ≤ |h j| * |gradF u (Pi.single j 1)| := by rw [← abs_mul]; exact neg_le_abs _
          _ ≤ |v j - u j| * (M₁ / (priceG (u j)) ^ 2) :=
              mul_le_mul_of_nonneg_left (hgrad u hu j) (abs_nonneg _)
          _ = 640 * M₁ * ((1 / 4 / 160) * |v j - u j| / (priceG (u j)) ^ 2) := by ring
          _ ≤ 640 * M₁ * phiRem (u j) (v j) := mul_le_mul_of_nonneg_left hlb (by positivity)
    have hgrad_sum : gradF u h = gradF u h₀ + gradF u h₁ := by rw [hsplit, map_add]
    linarith

/-- Concrete forward & reverse `eq:lawchange` for `baseDelta` (and `baseGamma H - baseGamma K`)! -/
theorem eq_lawchange {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    {K H : Submodule ℝ (Fin d → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    baseDelta Λ H K (lawU μ) ≤ 2 * baseDelta Λ H K (lawU ν) + 1500000 * priceEntropy ν μ ∧
    baseDelta Λ H K (lawU ν) ≤ 2 * baseDelta Λ H K (lawU μ) + 6000000 * priceEntropy ν μ := by
  have huν : ∀ j, 2 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have huμ : ∀ j, 2 ≤ lawU μ j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hμ.1 (j, true)) (hμ.1 (j, false)))]
  have hvarH := lem_variation hΛ H
  have hvarK := lem_variation hΛ K
  let gradF : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun u => (priceGrad Λ H u - priceGrad Λ K u).toLinearMap
  have hnn : ∀ u, (∀ j, 1 ≤ u j) → 0 ≤ baseDelta Λ H K u := fun u hu => by
    unfold baseDelta baseG
    have hfr : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by exact_mod_cast Submodule.finrank_mono hKH
    obtain ⟨tH, htH, _, htH_opt⟩ := (baseGamma_minimizer_props hΛ H hu).1
    have hK_le := (baseGamma_minimizer_props hΛ K hu).2.1 tH htH
    have hobj_le : priceObj Λ K u tH ≤ priceObj Λ H u tH := by
      unfold priceObj
      have hB := posDefOn_of_posDef H (priceB_posDef hΛ hu htH)
      have htr : ∀ L, (Matrix.diagonal (fun j => priceW (u j)) * restrictedInv L (priceB Λ u tH)).trace =
          ∑ j, priceW (u j) * restrictedInv L (priceB Λ u tH) j j := fun L => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [htr K, htr H]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (priceW_pos (hu j)).le)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using restrictedInv_mono_subspace hKH hB (Pi.single j 1)
    linarith
  have hlc := law_change_abstract (baseDelta Λ H K) gradF (M₁ := 2058) (M₂ := 2000)
    (by norm_num) (by norm_num) hnn
    (fun u hu j => by
      dsimp only [gradF, ContinuousLinearMap.coe_coe]
      rw [sub_apply]
      have h1 := hvarH.2.2.1 u (fun i => by linarith [hu i]) j
      have h2 := hvarK.2.2.1 u (fun i => by linarith [hu i]) j
      calc |priceGrad Λ H u (Pi.single j 1) - priceGrad Λ K u (Pi.single j 1)|
          ≤ |priceGrad Λ H u (Pi.single j 1)| + |priceGrad Λ K u (Pi.single j 1)| := abs_sub _ _
        _ ≤ 1029 / (priceG (u j)) ^ 2 + 1029 / (priceG (u j)) ^ 2 := add_le_add h1 h2
        _ = 2058 / (priceG (u j)) ^ 2 := by ring)
    (fun u v hu hv => by
      have h1 := hvarH.2.2.2 u v (fun i => by linarith [hu i]) hv
      have h2 := hvarK.2.2.2 u v (fun i => by linarith [hu i]) hv
      have hrew : baseDelta Λ H K v - baseDelta Λ H K u - gradF u (v - u) =
          (baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)) -
          (baseG Λ K v - baseG Λ K u - priceGrad Λ K u (v - u)) := by
        unfold baseDelta; dsimp only [gradF]; simp; ring
      rw [hrew]
      calc |(baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)) -
            (baseG Λ K v - baseG Λ K u - priceGrad Λ K u (v - u))|
          ≤ |baseG Λ H v - baseG Λ H u - priceGrad Λ H u (v - u)| +
            |baseG Λ K v - baseG Λ K u - priceGrad Λ K u (v - u)| := abs_sub _ _
        _ ≤ 1000 * ∑ j, phiRem (u j) (v j) + 1000 * ∑ j, phiRem (u j) (v j) := add_le_add h1 h2
        _ = 2000 * ∑ j, phiRem (u j) (v j) := by ring)
    huν huμ
  have hus := sum_unsigned_phiRem_le_two_entropy hν hμ
  have hEnn := priceEntropy_nonneg hν hμ
  exact ⟨by linarith [hlc.1], by linarith [hlc.2]⟩

/-! ### Part 4: Additional Linear Coordinates (`eq:extended`, Section 3.3) -/

/-- Extended coordinate data `(F = ℝ^m, V : ℝ^m → ℝ^d, Λ : ℝ^{m×m})` with norm condition
`‖x‖_* = max(‖Vx‖_∞, ‖x‖_Λ)` (i.e., `V x = 0 ∧ xᵀ Λ x = 0 → x = 0`, Section 3.3). -/
structure ExtSpace (d m : ℕ) where
  V : Matrix (Fin d) (Fin m) ℝ
  Λ : Matrix (Fin m) (Fin m) ℝ
  hΛ : Λ.PosSemidef
  hNorm : ∀ x : Fin m → ℝ, x ≠ 0 → V.mulVec x ≠ 0 ∨ 0 < dotProduct x (Λ.mulVec x)

/-- Extended seminorm `‖x‖_Λ = √(xᵀ Λ x)` and full norm `‖x‖_* = max(‖Vx‖_∞, ‖x‖_Λ)`. -/
noncomputable def extSeminorm {d m : ℕ} (E : ExtSpace d m) (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (E.Λ.mulVec x))

/-- Output `ℓ_∞` norm `‖y‖_∞` for `y : Fin d → ℝ` (equals `0` when `d = 0`). -/
noncomputable def extOutputInf {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  Finset.univ.sup (fun i : Fin d => (⟨|y i|, abs_nonneg _⟩ : NNReal)) |>.1

/-- Clean `extStarNorm E x = max (‖V x‖_∞) (‖x‖_Λ)` for all `d, m : ℕ`! -/
noncomputable def extStarNorm {d m : ℕ} (E : ExtSpace d m) (x : Fin m → ℝ) : ℝ :=
  max (extOutputInf (E.V.mulVec x)) (extSeminorm E x)

lemma extOutputInf_le_iff {d : ℕ} {y : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    extOutputInf y ≤ r ↔ ∀ i : Fin d, |y i| ≤ r := by
  unfold extOutputInf
  have h1 : (Finset.univ.sup (fun i : Fin d => (⟨|y i|, abs_nonneg _⟩ : NNReal)) ≤ (⟨r, hr⟩ : NNReal)) ↔
      ∀ i : Fin d, |y i| ≤ r := by
    rw [Finset.sup_le_iff]
    exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩
  exact h1

/-- Extended matrix `B_E(u, t) = Vᵀ diag(a(u) + t) V + d • Λ` (Eq. (eq:extended)). -/
noncomputable def extB {d m : ℕ} (E : ExtSpace d m) (u t : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  E.Vᵀ * Matrix.diagonal (fun j => priceA (u j) + t j) * E.V + (d : ℝ) • E.Λ

lemma extB_posDef {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {u t : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) (ht : ∀ j, 0 ≤ t j) :
    (extB E u t).PosDef := by
  have hD_pd : (Matrix.diagonal (fun j => priceA (u j) + t j)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => by linarith [priceA_pos (hu j), ht j]
  have hV_psd : (E.Vᵀ * Matrix.diagonal (fun j => priceA (u j) + t j) * E.V).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hD_pd.posSemidef.conjTranspose_mul_mul_same E.V
  have hsum_psd : (extB E u t).PosSemidef := hV_psd.add (E.hΛ.smul (Nat.cast_nonneg d))
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsum_psd.isHermitian, fun x hx => ?_⟩
  simp only [star_trivial]
  dsimp only [extB]
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 : dotProduct x ((E.Vᵀ * Matrix.diagonal (fun j => priceA (u j) + t j) * E.V).mulVec x) =
      dotProduct (E.V.mulVec x) ((Matrix.diagonal (fun j => priceA (u j) + t j)).mulVec (E.V.mulVec x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have h2 : dotProduct x (((d : ℝ) • E.Λ).mulVec x) = (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1_nn : 0 ≤ dotProduct (E.V.mulVec x) ((Matrix.diagonal (fun j => priceA (u j) + t j)).mulVec (E.V.mulVec x)) := by
    simpa only [star_trivial] using hD_pd.posSemidef.dotProduct_mulVec_nonneg (E.V.mulVec x)
  have h2_nn : 0 ≤ (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
    have := E.hΛ.dotProduct_mulVec_nonneg x; simp only [star_trivial] at this; exact mul_nonneg hd_pos.le this
  rw [h1, h2]
  rcases E.hNorm x hx with hVx | hΛx
  · have hpos1 : 0 < dotProduct (E.V.mulVec x) ((Matrix.diagonal (fun j => priceA (u j) + t j)).mulVec (E.V.mulVec x)) := by
      simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hVx
    linarith
  · have hpos2 : 0 < (d : ℝ) * dotProduct x (E.Λ.mulVec x) := mul_pos hd_pos hΛx
    linarith

/-- Extended objective, `extGamma`, `extG`, and `extDelta` (Eq. (eq:extended)). -/
noncomputable def extObj {d m : ℕ} (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ)) (u t : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, t j) +
  (Matrix.diagonal (fun j => priceW (u j)) * (E.V * restrictedInv H (extB E u t) * E.Vᵀ)).trace

noncomputable def extGamma {d m : ℕ} (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ)) (u : Fin d → ℝ) : ℝ :=
  sInf (extObj E H u '' {t : Fin d → ℝ | ∀ j, 0 ≤ t j})

noncomputable def extG {d m : ℕ} (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ)) (u : Fin d → ℝ) : ℝ :=
  (Module.finrank ℝ H : ℝ) + extGamma E H u

noncomputable def extDelta {d m : ℕ} (E : ExtSpace d m) (H K : Submodule ℝ (Fin m → ℝ)) (u : Fin d → ℝ) : ℝ :=
  extG E H u - extG E K u

/-- **Effective Quadratic Form Reduction (Section 3.3, lines 551–558)**:
For any `ExtSpace d m` (`d ≥ 1`) and subspace `H ≤ ℝ^m`, there exists a PSD matrix `Λ_eff` on `ℝ^d`
such that for EVERY diagonal `D > 0` (`D = diag(a + t)`):
`E.V * restrictedInv H (E.Vᵀ * D * E.V + d • E.Λ) * E.Vᵀ = restrictedInv (Submodule.map E.V.mulVecLin H) (D + d • Λ_eff)`!
Consequently `extGamma E H u = baseGamma Λ_eff (Submodule.map E.V.mulVecLin H) u` IDENTICALLY for all `u ≥ 1`! -/
theorem extSpace_effective_reduction {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (H : Submodule ℝ (Fin m → ℝ)) :
    let VH : Submodule ℝ (Fin d → ℝ) := Submodule.map E.V.mulVecLin H
    ∃ Λ_eff : Matrix (Fin d) (Fin d) ℝ,
      Λ_eff.PosSemidef ∧
      (∀ (D : Matrix (Fin d) (Fin d) ℝ), D.PosDef →
        E.V * restrictedInv H (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ) * E.Vᵀ =
          restrictedInv VH (D + (d : ℝ) • Λ_eff)) ∧
      (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → extGamma E H u = baseGamma Λ_eff VH u) := by
  classical
  intro VH
  -- Define `K0 = H ⊓ ker V`. On `K0`, `E.Λ` is strictly positive definite (`PosDefOn K0 E.Λ`)!
  let K0 : Submodule ℝ (Fin m → ℝ) := H ⊓ LinearMap.ker E.V.mulVecLin
  have hΛ_K0 : PosDefOn K0 E.Λ := ⟨E.hΛ.isHermitian, fun x hxK hxne => by
    have hVx0 : E.V.mulVec x = 0 := hxK.2
    rcases E.hNorm x hxne with h | h
    · exact (h hVx0).elim
    · exact h⟩
  let PK0 : Matrix (Fin m) (Fin m) ℝ := restrictedInv K0 E.Λ
  obtain ⟨_, _, hPK0_mem, hPK0_eq, _, _⟩ := restrictedInv_props hΛ_K0
  -- Choose any linear section `S0 : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)` mapping `VH` into `H` with `V (S0 w) = w` on `VH`.
  -- Specifically, pick a basis of `VH` (or `projVH`), lift each basis vector to `H`, and extend by `0` on a complement!
  obtain ⟨C_VH, hCVH⟩ := Submodule.exists_isCompl VH
  let projVH : (Fin d → ℝ) →ₗ[ℝ] VH := Submodule.projectionOnto VH C_VH hCVH
  let bVH := Module.finBasis ℝ VH
  have hlift_ex : ∀ i : Fin (Module.finrank ℝ VH), ∃ x ∈ H, E.V.mulVec x = (bVH i : Fin d → ℝ) := fun i => by
    rcases Submodule.mem_map.mp (bVH i).2 with ⟨x, hxH, hxV⟩
    exact ⟨x, hxH, hxV⟩
  choose lift0 hlift0_H hlift0_V using hlift_ex
  let S0 : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w => ∑ i : Fin (Module.finrank ℝ VH), bVH.repr (projVH w) i • lift0 i
      map_add' := fun w₁ w₂ => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hS0_H : ∀ w, S0 w ∈ H := fun w => H.sum_mem (t := Finset.univ) fun i _ => H.smul_mem _ (hlift0_H i)
  have hS0_V : ∀ w ∈ VH, E.V.mulVec (S0 w) = w := fun w hw => by
    have hproj : projVH w = ⟨w, hw⟩ := Submodule.projectionOnto_apply_left hCVH ⟨w, hw⟩
    have hsum : E.V.mulVec (S0 w) = ∑ i : Fin (Module.finrank ℝ VH), bVH.repr ⟨w, hw⟩ i • (bVH i : Fin d → ℝ) := by
      dsimp only [S0]
      change E.V.mulVecLin (∑ i, bVH.repr (projVH w) i • lift0 i) = _
      rw [hproj, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (_ • ·) (hlift0_V i)
    rw [hsum]
    have hrepr := congrArg Subtype.val (bVH.sum_repr ⟨w, hw⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrepr
  -- Canonical minimal-`Λ` lift `L(w) = (1 - PK0 * E.Λ) (S0 w)`!
  let Lmat : Matrix (Fin m) (Fin d) ℝ :=
    ((1 : Matrix (Fin m) (Fin m) ℝ) - PK0 * E.Λ) * LinearMap.toMatrix' S0
  have hL_apply : ∀ w : Fin d → ℝ, Lmat.mulVec w = S0 w - PK0.mulVec (E.Λ.mulVec (S0 w)) := fun w => by
    have hS0_mat : (LinearMap.toMatrix' S0).mulVec w = S0 w := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    dsimp only [Lmat]
    rw [← Matrix.mulVec_mulVec, hS0_mat, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hL_H : ∀ w, Lmat.mulVec w ∈ H := fun w => by
    rw [hL_apply]; exact H.sub_mem (hS0_H w) (hPK0_mem _).1
  have hL_V : ∀ w ∈ VH, E.V.mulVec (Lmat.mulVec w) = w := fun w hw => by
    rw [hL_apply, Matrix.mulVec_sub, hS0_V w hw]
    have h0 : E.V.mulVec (PK0.mulVec (E.Λ.mulVec (S0 w))) = 0 := (hPK0_mem _).2
    rw [h0, sub_zero]
  -- Key minimality property: for EVERY `w ∈ VH` and EVERY `x ∈ H` with `V x = w`,
  -- `(L w)ᵀ Λ (L w) ≤ xᵀ Λ x`!
  have hL_min : ∀ w ∈ VH, ∀ x ∈ H, E.V.mulVec x = w →
      dotProduct (Lmat.mulVec w) (E.Λ.mulVec (Lmat.mulVec w)) ≤ dotProduct x (E.Λ.mulVec x) := by
    intro w hw x hxH hxV
    let Lw := Lmat.mulVec w
    let k : Fin m → ℝ := x - Lw
    have hkK0 : k ∈ K0 := ⟨H.sub_mem hxH (hL_H w), by
      change E.V.mulVec (x - Lw) = 0
      rw [Matrix.mulVec_sub, hxV, hL_V w hw, sub_self]⟩
    have horth : dotProduct k (E.Λ.mulVec Lw) = 0 := by
      dsimp only [Lw]; rw [hL_apply, Matrix.mulVec_sub, dotProduct_sub]
      have h1 := hPK0_eq k hkK0 (E.Λ.mulVec (S0 w))
      linarith
    have hsym : dotProduct Lw (E.Λ.mulVec k) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
        E.hΛ.isHermitian.eq, dotProduct_comm, horth]
    have hx_eq : x = Lw + k := by dsimp only [k]; abel
    have hnn : 0 ≤ dotProduct k (E.Λ.mulVec k) := by
      simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg k
    rw [hx_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, horth, hsym]
    dsimp only [Lw] at *
    linarith only [hnn]
  -- Define `Λ_eff := Lmatᵀ * E.Λ * Lmat`!
  let Λ_eff : Matrix (Fin d) (Fin d) ℝ := Lmatᵀ * E.Λ * Lmat
  have hΛeff_psd : Λ_eff.PosSemidef := by
    have : Lmatᵀ = Lmatᴴ := rfl
    dsimp only [Λ_eff]; rw [this]; exact E.hΛ.conjTranspose_mul_mul_same Lmat
  have hΛeff_quad : ∀ w : Fin d → ℝ,
      dotProduct w (Λ_eff.mulVec w) = dotProduct (Lmat.mulVec w) (E.Λ.mulVec (Lmat.mulVec w)) := fun w => by
    dsimp only [Λ_eff]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hmatEq : ∀ (D : Matrix (Fin d) (Fin d) ℝ), D.PosDef →
      E.V * restrictedInv H (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ) * E.Vᵀ =
        restrictedInv VH (D + (d : ℝ) • Λ_eff) := by
    intro D hD
    have hB_pd : (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ).PosDef := by
      have hV_psd : (E.Vᵀ * D * E.V).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hD.posSemidef.conjTranspose_mul_mul_same E.V
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hV_psd.add (E.hΛ.smul (Nat.cast_nonneg d))).isHermitian, fun x hx => ?_⟩
      simp only [star_trivial]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct x ((E.Vᵀ * D * E.V).mulVec x) = dotProduct (E.V.mulVec x) (D.mulVec (E.V.mulVec x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have h1_nn : 0 ≤ dotProduct (E.V.mulVec x) (D.mulVec (E.V.mulVec x)) := by
        simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (E.V.mulVec x)
      have h2_nn : 0 ≤ (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
        have := E.hΛ.dotProduct_mulVec_nonneg x; simp only [star_trivial] at this; exact mul_nonneg hd_pos.le this
      rw [h1]
      rcases E.hNorm x hx with hVx | hΛx
      · have hpos1 : 0 < dotProduct (E.V.mulVec x) (D.mulVec (E.V.mulVec x)) := by
          simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hVx
        linarith
      · linarith [mul_pos hd_pos hΛx]
    have hBeff_pd : (D + (d : ℝ) • Λ_eff).PosDef := hD.add_posSemidef (hΛeff_psd.smul (Nat.cast_nonneg d))
    let LHS : Matrix (Fin d) (Fin d) ℝ := E.V * restrictedInv H (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ) * E.Vᵀ
    let RHS : Matrix (Fin d) (Fin d) ℝ := restrictedInv VH (D + (d : ℝ) • Λ_eff)
    have hLHS_h : LHS.IsHermitian := by
      have hP_h := (restrictedInv_props (posDefOn_of_posDef H hB_pd)).1
      dsimp only [LHS]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_h.eq,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, ← Matrix.mul_assoc]
    have hRHS_h : RHS.IsHermitian := (restrictedInv_props (posDefOn_of_posDef VH hBeff_pd)).1
    have hquad_eq : ∀ y : Fin d → ℝ, dotProduct y (LHS.mulVec y) = dotProduct y (RHS.mulVec y) := by
      intro y
      obtain ⟨_, _, hHmem, _, hHmax, hHatt⟩ := restrictedInv_props (posDefOn_of_posDef H hB_pd)
      obtain ⟨_, _, hVmem, _, hVmax, hVatt⟩ := restrictedInv_props (posDefOn_of_posDef VH hBeff_pd)
      have hLHS_val : dotProduct y (LHS.mulVec y) =
          dotProduct (E.Vᵀ.mulVec y) ((restrictedInv H (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ)).mulVec (E.Vᵀ.mulVec y)) := by
        dsimp only [LHS]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      refine le_antisymm ?_ ?_
      · let x := (restrictedInv H (E.Vᵀ * D * E.V + (d : ℝ) • E.Λ)).mulVec (E.Vᵀ.mulVec y)
        have hxH : x ∈ H := hHmem _
        let w := E.V.mulVec x
        have hwVH : w ∈ VH := Submodule.mem_map.mpr ⟨x, hxH, rfl⟩
        have h1 : dotProduct y (LHS.mulVec y) =
            2 * dotProduct y w - dotProduct w (D.mulVec w) - (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
          rw [hLHS_val, ← hHatt (E.Vᵀ.mulVec y)]
          have hxy : dotProduct (E.Vᵀ.mulVec y) x = dotProduct y w := by
            dsimp only [w]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          have hxBx : dotProduct x ((E.Vᵀ * D * E.V + (d : ℝ) • E.Λ).mulVec x) =
              dotProduct w (D.mulVec w) + (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
            rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
            congr 1
            dsimp only [w]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [hxy, hxBx]; ring
        have h2 := hVmax y w hwVH
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hΛeff_quad w] at h2
        have hmin := hL_min w hwVH x hxH rfl
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      · let w := RHS.mulVec y
        have hwVH : w ∈ VH := hVmem y
        let x := Lmat.mulVec w
        have hxH : x ∈ H := hL_H w
        have hVx : E.V.mulVec x = w := hL_V w hwVH
        have h1 : dotProduct y (RHS.mulVec y) =
            2 * dotProduct y w - dotProduct w (D.mulVec w) - (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
          have h := hVatt y
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            hΛeff_quad (RHS.mulVec y)] at h
          dsimp only [w, x]
          linarith
        have h2 := hHmax (E.Vᵀ.mulVec y) x hxH
        have hxy : dotProduct (E.Vᵀ.mulVec y) x = dotProduct y w := by
          rw [← hVx, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        have hxBx : dotProduct x ((E.Vᵀ * D * E.V + (d : ℝ) • E.Λ).mulVec x) =
            dotProduct w (D.mulVec w) + (d : ℝ) * dotProduct x (E.Λ.mulVec x) := by
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1
          rw [← hVx, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hxy, hxBx] at h2
        rw [hLHS_val]; linarith
    ext i j
    have hpolar : ∀ (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian →
        M i j = (dotProduct (Pi.single i 1 + Pi.single j 1) (M.mulVec (Pi.single i 1 + Pi.single j 1)) -
                 dotProduct (Pi.single i 1) (M.mulVec (Pi.single i 1)) -
                 dotProduct (Pi.single j 1) (M.mulVec (Pi.single j 1))) / 2 := fun M hM => by
      have hsym : M j i = M i j := by
        have := congrFun (congrFun hM.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have hij : ∀ a b : Fin d, dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b 1)) = M a b := fun a b => by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hij i i, hij i j, hij j i, hij j j, hsym]; ring
    change LHS i j = RHS i j
    rw [hpolar LHS hLHS_h, hpolar RHS hRHS_h, hquad_eq, hquad_eq, hquad_eq]
  refine ⟨Λ_eff, hΛeff_psd, hmatEq, fun u hu => ?_⟩
  unfold extGamma baseGamma
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  unfold extObj priceObj extB priceB
  have hD_pd : (Matrix.diagonal (fun j => priceA (u j) + t j)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j => by linarith [priceA_pos (hu j), ht j]
  rw [hmatEq _ hD_pd]

/-- Nonnegativity and upper bound `0 ≤ extGamma E H u ≤ 810 * ∑ j, u j` (Section 3.3). -/
theorem extGamma_nonneg_le {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (H : Submodule ℝ (Fin m → ℝ)) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    0 ≤ extGamma E H u ∧ extGamma E H u ≤ 810 * ∑ j : Fin d, u j := by
  obtain ⟨Λ_eff, hΛ_eff, _, hgam⟩ := extSpace_effective_reduction hd E H
  rw [hgam u hu]
  obtain ⟨t0, ht0, _, ht0_opt⟩ := (baseGamma_minimizer_props hΛ_eff (Submodule.map E.V.mulVecLin H) hu).1
  constructor
  · rw [← ht0_opt]; unfold priceObj
    have hB := posDefOn_of_posDef (Submodule.map E.V.mulVecLin H) (priceB_posDef hΛ_eff hu ht0)
    have hP_psd := (restrictedInv_props hB).2.1
    exact add_nonneg (Finset.sum_nonneg fun j _ => ht0 j)
      (trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le) hP_psd)
  · exact ((baseGamma_minimizer_props hΛ_eff (Submodule.map E.V.mulVecLin H) hu).2.1 0 (fun _ => le_rfl)).trans
      (priceObj_zero_le hΛ_eff (Submodule.map E.V.mulVecLin H) hu)

/-- Output-preserving seminorm-decreasing linear maps decrease `extGamma` (Section 3.3, lines 564–571):
if `T : ℝ^{m₁} →ₗ ℝ^{m₂}` maps `H₁` into `H₂`, preserves `V` (`E₂.V (T x) = E₁.V x` on `H₁`), and
does not increase `Λ` (`(T x)ᵀ E₂.Λ (T x) ≤ xᵀ E₁.Λ x` on `H₁`), then `extGamma E₁ H₁ u ≤ extGamma E₂ H₂ u`! -/
theorem extGamma_le_of_output_preserving {d m₁ m₂ : ℕ} (hd : 1 ≤ d)
    (E₁ : ExtSpace d m₁) (E₂ : ExtSpace d m₂)
    (H₁ : Submodule ℝ (Fin m₁ → ℝ)) (H₂ : Submodule ℝ (Fin m₂ → ℝ))
    (T : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ))
    (hTH : ∀ x ∈ H₁, T x ∈ H₂)
    (hTV : ∀ x ∈ H₁, E₂.V.mulVec (T x) = E₁.V.mulVec x)
    (hTΛ : ∀ x ∈ H₁, dotProduct (T x) (E₂.Λ.mulVec (T x)) ≤ dotProduct x (E₁.Λ.mulVec x))
    {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    extGamma E₁ H₁ u ≤ extGamma E₂ H₂ u := by
  have hobj_le : ∀ t : Fin d → ℝ, (∀ j, 0 ≤ t j) → extObj E₁ H₁ u t ≤ extObj E₂ H₂ u t := by
    intro t ht
    unfold extObj
    have hB₁ := posDefOn_of_posDef H₁ (extB_posDef hd E₁ hu ht)
    have hB₂ := posDefOn_of_posDef H₂ (extB_posDef hd E₂ hu ht)
    obtain ⟨_, _, h1mem, _, _, h1att⟩ := restrictedInv_props hB₁
    obtain ⟨_, _, _, _, h2max, _⟩ := restrictedInv_props hB₂
    have hquad : ∀ y : Fin d → ℝ,
        dotProduct y ((E₁.V * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ).mulVec y) ≤
        dotProduct y ((E₂.V * restrictedInv H₂ (extB E₂ u t) * E₂.Vᵀ).mulVec y) := by
      intro y
      let x₁ := (restrictedInv H₁ (extB E₁ u t)).mulVec (E₁.Vᵀ.mulVec y)
      have hx₁H : x₁ ∈ H₁ := h1mem _
      have hL : dotProduct y ((E₁.V * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ).mulVec y) =
          2 * dotProduct y (E₁.V.mulVec x₁) - dotProduct x₁ ((extB E₁ u t).mulVec x₁) := by
        have h1 : dotProduct y ((E₁.V * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ).mulVec y) =
            dotProduct (E₁.Vᵀ.mulVec y) ((restrictedInv H₁ (extB E₁ u t)).mulVec (E₁.Vᵀ.mulVec y)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [h1, ← h1att (E₁.Vᵀ.mulVec y)]
        have hxy : dotProduct (E₁.Vᵀ.mulVec y) x₁ = dotProduct y (E₁.V.mulVec x₁) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [hxy]
      have hR : 2 * dotProduct y (E₂.V.mulVec (T x₁)) - dotProduct (T x₁) ((extB E₂ u t).mulVec (T x₁)) ≤
          dotProduct y ((E₂.V * restrictedInv H₂ (extB E₂ u t) * E₂.Vᵀ).mulVec y) := by
        have h1 : dotProduct y ((E₂.V * restrictedInv H₂ (extB E₂ u t) * E₂.Vᵀ).mulVec y) =
            dotProduct (E₂.Vᵀ.mulVec y) ((restrictedInv H₂ (extB E₂ u t)).mulVec (E₂.Vᵀ.mulVec y)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hxy : dotProduct (E₂.Vᵀ.mulVec y) (T x₁) = dotProduct y (E₂.V.mulVec (T x₁)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [h1, ← hxy]
        exact h2max (E₂.Vᵀ.mulVec y) (T x₁) (hTH x₁ hx₁H)
      have hB_le : dotProduct (T x₁) ((extB E₂ u t).mulVec (T x₁)) ≤
          dotProduct x₁ ((extB E₁ u t).mulVec x₁) := by
        unfold extB
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hV1 : dotProduct x₁ ((E₁.Vᵀ * Matrix.diagonal (fun j => priceA (u j) + t j) * E₁.V).mulVec x₁) =
            dotProduct (E₁.V.mulVec x₁) ((Matrix.diagonal (fun j => priceA (u j) + t j)).mulVec (E₁.V.mulVec x₁)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        have hV2 : dotProduct (T x₁) ((E₂.Vᵀ * Matrix.diagonal (fun j => priceA (u j) + t j) * E₂.V).mulVec (T x₁)) =
            dotProduct (E₂.V.mulVec (T x₁)) ((Matrix.diagonal (fun j => priceA (u j) + t j)).mulVec (E₂.V.mulVec (T x₁))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hV1, hV2, hTV x₁ hx₁H]
        linarith [mul_le_mul_of_nonneg_left (hTΛ x₁ hx₁H) (Nat.cast_nonneg (α := ℝ) d)]
      rw [hTV x₁ hx₁H] at hR
      linarith
    have htr : ∀ (M : Matrix (Fin d) (Fin d) ℝ),
        (Matrix.diagonal (fun j => priceW (u j)) * M).trace =
        ∑ j : Fin d, priceW (u j) * dotProduct (Pi.single j 1) (M.mulVec (Pi.single j 1)) := fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [htr, htr]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hquad (Pi.single j 1)) (priceW_pos (hu j)).le)
  have hbdd1 : BddBelow (extObj E₁ H₁ u '' {t : Fin d → ℝ | ∀ j, 0 ≤ t j}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    unfold extObj
    have hB₁ := posDefOn_of_posDef H₁ (extB_posDef hd E₁ hu ht)
    have hVPV_psd : (E₁.V * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ).PosSemidef := by
      have hP := (restrictedInv_props hB₁).2.1
      have : E₁.V * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ = (E₁.Vᵀ)ᴴ * restrictedInv H₁ (extB E₁ u t) * E₁.Vᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [this]; exact hP.conjTranspose_mul_mul_same E₁.Vᵀ
    exact add_nonneg (Finset.sum_nonneg fun j _ => ht j)
      (trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le) hVPV_psd)
  unfold extGamma
  refine le_csInf ⟨extObj E₂ H₂ u 0, ⟨0, fun _ => le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (csInf_le hbdd1 ⟨t, ht, rfl⟩).trans (hobj_le t ht)

/-- Nested-subspace monotonicity for `extGamma` and `extG` (Section 3.3). -/
theorem extGamma_mono_subspace {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    extGamma E K u ≤ extGamma E H u ∧ 0 ≤ extDelta E H K u := by
  have hgam : extGamma E K u ≤ extGamma E H u :=
    extGamma_le_of_output_preserving hd E E K H LinearMap.id
      (fun x hx => hKH hx) (fun _ _ => rfl) (fun _ _ => le_rfl) hu
  have hfr : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by
    exact_mod_cast Submodule.finrank_mono hKH
  exact ⟨hgam, by unfold extDelta extG; linarith⟩

/-- Variation / tangent remainder (Lemma 4) for `extGamma E H` and `extG E H` (Section 3.3)! -/
theorem extGamma_variation {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (H : Submodule ℝ (Fin m → ℝ)) :
    ∃ L : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ,
      (∀ u : Fin d → ℝ, (∀ j, 1 < u j) →
        HasFDerivAt (extGamma E H) (L u) u ∧ HasFDerivAt (extG E H) (L u) u) ∧
      (∀ u : Fin d → ℝ, (∀ j, 1 < u j) → ∀ j : Fin d, |L u (Pi.single j 1)| ≤ 1029 / (priceG (u j)) ^ 2) ∧
      (∀ u v : Fin d → ℝ, (∀ j, 1 < u j) → (∀ j, 1 ≤ v j) →
        |extGamma E H v - extGamma E H u - L u (v - u)| ≤ 1000 * ∑ j : Fin d, phiRem (u j) (v j) ∧
        |extG E H v - extG E H u - L u (v - u)| ≤ 1000 * ∑ j : Fin d, phiRem (u j) (v j)) := by
  obtain ⟨Λ_eff, hΛ_eff, _, hgam⟩ := extSpace_effective_reduction hd E H
  let VH := Submodule.map E.V.mulVecLin H
  have hvar := lem_variation hΛ_eff VH
  refine ⟨priceGrad Λ_eff VH, fun u hu => ?_, fun u hu j => hvar.2.2.1 u (fun i => (hu i).le) j, fun u v hu hv => ?_⟩
  · have hopen : IsOpen {w : Fin d → ℝ | ∀ j, 1 < w j} := by
      have heq : {w : Fin d → ℝ | ∀ j, 1 < w j} = ⋂ j : Fin d, (fun w : Fin d → ℝ => w j) ⁻¹' Set.Ioi 1 := by
        ext w; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
    have hnhds : {w : Fin d → ℝ | ∀ j, 1 < w j} ∈ nhds u := hopen.mem_nhds hu
    have hev_gam : extGamma E H =ᶠ[nhds u] fun w => baseG Λ_eff VH w - (Module.finrank ℝ VH : ℝ) :=
      Filter.mem_of_superset hnhds fun w hw => by
        show extGamma E H w = baseG Λ_eff VH w - (Module.finrank ℝ VH : ℝ)
        rw [hgam w (fun j => (hw j).le)]; unfold baseG; ring
    have hd_gam : HasFDerivAt (extGamma E H) (priceGrad Λ_eff VH u) u :=
      (((hvar.1 u hu).fun_sub (hasFDerivAt_const ((Module.finrank ℝ VH : ℝ)) u)).congr_of_eventuallyEq hev_gam).congr_fderiv
        (by simp)
    have hd_G : HasFDerivAt (extG E H) (priceGrad Λ_eff VH u) u := by
      unfold extG
      exact ((hasFDerivAt_const ((Module.finrank ℝ H : ℝ)) u).fun_add hd_gam).congr_fderiv (by simp)
    exact ⟨hd_gam, hd_G⟩
  · have hdiff_gam : extGamma E H v - extGamma E H u = baseG Λ_eff VH v - baseG Λ_eff VH u := by
      rw [hgam v hv, hgam u (fun j => (hu j).le)]; unfold baseG; ring
    have hdiff_G : extG E H v - extG E H u = baseG Λ_eff VH v - baseG Λ_eff VH u := by
      unfold extG; linarith
    have hrem := hvar.2.2.2 u v hu hv
    rw [hdiff_gam, hdiff_G]; exact ⟨hrem, hrem⟩

/-- Forward & reverse `eq:lawchange` for BOTH `extDelta E H K` and `extGamma E H - extGamma E K` (Section 3.3)! -/
theorem ext_lawchange {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    (extDelta E H K (lawU μ) ≤ 2 * extDelta E H K (lawU ν) + 1500000 * priceEntropy ν μ ∧
     extDelta E H K (lawU ν) ≤ 2 * extDelta E H K (lawU μ) + 6000000 * priceEntropy ν μ) ∧
    (extGamma E H (lawU μ) - extGamma E K (lawU μ) ≤
       2 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)) + 1500000 * priceEntropy ν μ ∧
     extGamma E H (lawU ν) - extGamma E K (lawU ν) ≤
       2 * (extGamma E H (lawU μ) - extGamma E K (lawU μ)) + 6000000 * priceEntropy ν μ) := by
  have huν : ∀ j, 2 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have huμ : ∀ j, 2 ≤ lawU μ j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hμ.1 (j, true)) (hμ.1 (j, false)))]
  obtain ⟨LH, _, hLH_b, hLH_r⟩ := extGamma_variation hd E H
  obtain ⟨LK, _, hLK_b, hLK_r⟩ := extGamma_variation hd E K
  let gradF : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun u => (LH u - LK u).toLinearMap
  have hgrad_b : ∀ u, (∀ j, 2 ≤ u j) → ∀ j, |gradF u (Pi.single j 1)| ≤ 2058 / (priceG (u j)) ^ 2 := fun u hu j => by
    dsimp only [gradF, ContinuousLinearMap.coe_coe]
    rw [sub_apply]
    have h1 := hLH_b u (fun i => by linarith [hu i]) j
    have h2 := hLK_b u (fun i => by linarith [hu i]) j
    calc |LH u (Pi.single j 1) - LK u (Pi.single j 1)|
        ≤ |LH u (Pi.single j 1)| + |LK u (Pi.single j 1)| := abs_sub _ _
      _ ≤ 1029 / (priceG (u j)) ^ 2 + 1029 / (priceG (u j)) ^ 2 := add_le_add h1 h2
      _ = 2058 / (priceG (u j)) ^ 2 := by ring
  have hlc_D := law_change_abstract (extDelta E H K) gradF (M₁ := 2058) (M₂ := 2000)
    (by norm_num) (by norm_num) (fun u hu => (extGamma_mono_subspace hd E hKH hu).2) hgrad_b
    (fun u v hu hv => by
      have h1 := (hLH_r u v (fun i => by linarith [hu i]) hv).2
      have h2 := (hLK_r u v (fun i => by linarith [hu i]) hv).2
      have hrew : extDelta E H K v - extDelta E H K u - gradF u (v - u) =
          (extG E H v - extG E H u - LH u (v - u)) - (extG E K v - extG E K u - LK u (v - u)) := by
        unfold extDelta; dsimp only [gradF]; simp; ring
      rw [hrew]
      calc |(extG E H v - extG E H u - LH u (v - u)) - (extG E K v - extG E K u - LK u (v - u))|
          ≤ |extG E H v - extG E H u - LH u (v - u)| + |extG E K v - extG E K u - LK u (v - u)| := abs_sub _ _
        _ ≤ 1000 * ∑ j, phiRem (u j) (v j) + 1000 * ∑ j, phiRem (u j) (v j) := add_le_add h1 h2
        _ = 2000 * ∑ j, phiRem (u j) (v j) := by ring)
    huν huμ
  have hlc_G := law_change_abstract (fun u => extGamma E H u - extGamma E K u) gradF (M₁ := 2058) (M₂ := 2000)
    (by norm_num) (by norm_num) (fun u hu => sub_nonneg.mpr (extGamma_mono_subspace hd E hKH hu).1) hgrad_b
    (fun u v hu hv => by
      have h1 := (hLH_r u v (fun i => by linarith [hu i]) hv).1
      have h2 := (hLK_r u v (fun i => by linarith [hu i]) hv).1
      have hrew : (extGamma E H v - extGamma E K v) - (extGamma E H u - extGamma E K u) - gradF u (v - u) =
          (extGamma E H v - extGamma E H u - LH u (v - u)) - (extGamma E K v - extGamma E K u - LK u (v - u)) := by
        dsimp only [gradF]; simp; ring
      rw [hrew]
      calc |(extGamma E H v - extGamma E H u - LH u (v - u)) - (extGamma E K v - extGamma E K u - LK u (v - u))|
          ≤ |extGamma E H v - extGamma E H u - LH u (v - u)| + |extGamma E K v - extGamma E K u - LK u (v - u)| := abs_sub _ _
        _ ≤ 1000 * ∑ j, phiRem (u j) (v j) + 1000 * ∑ j, phiRem (u j) (v j) := add_le_add h1 h2
        _ = 2000 * ∑ j, phiRem (u j) (v j) := by ring)
    huν huμ
  have hus := sum_unsigned_phiRem_le_two_entropy hν hμ
  have hEnn := priceEntropy_nonneg hν hμ
  exact ⟨⟨by linarith [hlc_D.1], by linarith [hlc_D.2]⟩, ⟨by linarith [hlc_G.1], by linarith [hlc_G.2]⟩⟩

/-! ### Part 5: Summation Under Conditioning (`eq:filtration`, `eq:cost`, `eq:individual`, `eq:selected`, Section 3.4) -/

/-- A finite filtration on a finite probability space `(Ω, p)` of length `T` (`t = 0, ..., T`),
represented by refining partition atoms `atom t ω ⊆ Ω`. -/
structure FiniteFiltration (Ω : Type*) [Fintype Ω] (T : ℕ) where
  p : Ω → ℝ
  hp_nn : ∀ ω, 0 ≤ p ω
  hp_sum : ∑ ω : Ω, p ω = 1
  atom : Fin (T + 1) → Ω → Finset Ω
  atom_mem : ∀ t ω, ω ∈ atom t ω
  atom_eq : ∀ t ω₁ ω₂, ω₂ ∈ atom t ω₁ → atom t ω₂ = atom t ω₁
  atom_refine : ∀ (t : Fin T) ω, atom t.succ ω ⊆ atom t.castSucc ω

/-- A random variable `f : Ω → α` is adapted (measurable) at stage `t` if constant on `atom t ω`. -/
def IsAdapted {Ω : Type*} [Fintype Ω] {T : ℕ} (F : FiniteFiltration Ω T)
    (t : Fin (T + 1)) {α : Type*} (f : Ω → α) : Prop :=
  ∀ ω₁ ω₂ : Ω, ω₂ ∈ F.atom t ω₁ → f ω₂ = f ω₁

/-- A martingale of probability laws `μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)` on `F`. -/
structure IsLawMartingale {Ω : Type*} [Fintype Ω] {T d : ℕ}
    (F : FiniteFiltration Ω T) (μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)) : Prop where
  prob : ∀ t ω, IsProbVec (μ t ω)
  adapted : ∀ t, IsAdapted F t (μ t)
  mart : ∀ (t : Fin T) (ω : Ω) (s : Fin d × Bool),
    (∑ ω' ∈ F.atom t.castSucc ω, F.p ω') * μ t.castSucc ω s =
      ∑ ω' ∈ F.atom t.castSucc ω, F.p ω' * μ t.succ ω' s

/-- Partition identity on a finite filtration: any sum over `Ω` splits cleanly over the distinct
equivalence classes `F.atom t ω`! -/
lemma filtration_sum_atoms {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}
    (F : FiniteFiltration Ω T) (t : Fin (T + 1)) (g : Ω → ℝ) :
    let atoms : Finset (Finset Ω) := Finset.univ.image (F.atom t)
    ∑ ω : Ω, g ω = ∑ A ∈ atoms, ∑ ω ∈ A, g ω := by
  intro atoms
  have hdisj : Set.PairwiseDisjoint (atoms : Set (Finset Ω)) id := by
    intro A hA B hB hAB
    show Disjoint A B
    rw [Finset.disjoint_left]
    intro ω hωA hωB
    rcases Finset.mem_image.mp hA with ⟨ω₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨ω₂, _, rfl⟩
    have h1 := F.atom_eq t ω₁ ω hωA
    have h2 := F.atom_eq t ω₂ ω hωB
    exact hAB (h1.symm.trans h2)
  have hunion : atoms.biUnion id = Finset.univ := by
    ext ω; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨F.atom t ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω), F.atom_mem t ω⟩
  conv_lhs => rw [← hunion]
  exact Finset.sum_biUnion hdisj

/-- Zero-expectation martingale difference for ANY `ℱ_t`-measurable linear functional of `u(μ_{t+1}) - u(μ_t)`! -/
lemma martingale_diff_expect_zero {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ) (t : Fin T)
    (L : Ω → (Fin d → ℝ) →ₗ[ℝ] ℝ) (hL : IsAdapted F t.castSucc L) :
    ∑ ω : Ω, F.p ω * L ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) = 0 := by
  classical
  rw [filtration_sum_atoms F t.castSucc]
  refine Finset.sum_eq_zero fun A hA => ?_
  rcases Finset.mem_image.mp hA with ⟨ω₀, _, rfl⟩
  have hconstL : ∀ ω ∈ F.atom t.castSucc ω₀, L ω = L ω₀ := fun ω hω => hL ω₀ ω hω
  have hconstμ : ∀ ω ∈ F.atom t.castSucc ω₀, μ t.castSucc ω = μ t.castSucc ω₀ :=
    fun ω hω => hM.adapted t.castSucc ω₀ ω hω
  have hrew : ∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * L ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) =
      L ω₀ (∑ ω ∈ F.atom t.castSucc ω₀, F.p ω • (lawU (μ t.succ ω) - lawU (μ t.castSucc ω₀))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω hω => by rw [hconstL ω hω, hconstμ ω hω, map_smul, smul_eq_mul]
  rw [hrew]
  have hvec0 : ∑ ω ∈ F.atom t.castSucc ω₀, F.p ω • (lawU (μ t.succ ω) - lawU (μ t.castSucc ω₀)) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    unfold lawU lawUnsigned
    have h1 := hM.mart t ω₀ (j, true)
    have h2 := hM.mart t ω₀ (j, false)
    have hsum_rew : ∑ ω ∈ F.atom t.castSucc ω₀,
        F.p ω * ((2 + (d : ℝ) * (μ t.succ ω (j, true) + μ t.succ ω (j, false))) -
                 (2 + (d : ℝ) * (μ t.castSucc ω₀ (j, true) + μ t.castSucc ω₀ (j, false)))) =
        (d : ℝ) * ((∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * μ t.succ ω (j, true)) -
                   (∑ ω ∈ F.atom t.castSucc ω₀, F.p ω) * μ t.castSucc ω₀ (j, true) +
                   ((∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * μ t.succ ω (j, false)) -
                   (∑ ω ∈ F.atom t.castSucc ω₀, F.p ω) * μ t.castSucc ω₀ (j, false))) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hsum_rew, ← h1, ← h2]; ring
  rw [hvec0, map_zero]

/-- Exact Bregman/entropy martingale telescoping step (Section 3.4, lines 595–602):
for ANY fixed reference law `ν₀`, `E[ℰ(ν₀, μ_{t+1})] = E[ℰ(ν₀, μ_t)] + E[ℰ(μ_t, μ_{t+1})]`! -/
theorem entropy_martingale_step {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ) (t : Fin T)
    {ν₀ : Fin d × Bool → ℝ} (_hν₀ : IsProbVec ν₀) :
    ∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.succ ω) =
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.castSucc ω)) +
      ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
  classical
  -- Pointwise Bregman 3-point identity:
  -- `D_φ(u0, u2) - D_φ(u0, u1) - D_φ(u1, u2) = (φ'(u1) - φ'(u0)) * (u2 - u1)`!
  have h3pt : ∀ ω : Ω,
      priceEntropy ν₀ (μ t.succ ω) - priceEntropy ν₀ (μ t.castSucc ω) -
        priceEntropy (μ t.castSucc ω) (μ t.succ ω) =
      ∑ s : Fin d × Bool,
        (pricePhi' (2 + (d : ℝ) * μ t.castSucc ω s) - pricePhi' (2 + (d : ℝ) * ν₀ s)) *
        ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s)) := fun ω => by
    unfold priceEntropy phiRem
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hdiff0 : ∑ ω : Ω, F.p ω * (priceEntropy ν₀ (μ t.succ ω) - priceEntropy ν₀ (μ t.castSucc ω) -
      priceEntropy (μ t.castSucc ω) (μ t.succ ω)) = 0 := by
    simp_rw [h3pt]
    rw [filtration_sum_atoms F t.castSucc]
    refine Finset.sum_eq_zero fun A hA => ?_
    rcases Finset.mem_image.mp hA with ⟨ω₀, _, rfl⟩
    have hconstμ : ∀ ω ∈ F.atom t.castSucc ω₀, μ t.castSucc ω = μ t.castSucc ω₀ :=
      fun ω hω => hM.adapted t.castSucc ω₀ ω hω
    have hrew : ∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * ∑ s : Fin d × Bool,
        (pricePhi' (2 + (d : ℝ) * μ t.castSucc ω s) - pricePhi' (2 + (d : ℝ) * ν₀ s)) *
        ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s)) =
        ∑ s : Fin d × Bool,
          (pricePhi' (2 + (d : ℝ) * μ t.castSucc ω₀ s) - pricePhi' (2 + (d : ℝ) * ν₀ s)) * (d : ℝ) *
          ((∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * μ t.succ ω s) -
           (∑ ω ∈ F.atom t.castSucc ω₀, F.p ω) * μ t.castSucc ω₀ s) := by
      have h1 : ∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * ∑ s : Fin d × Bool,
            (pricePhi' (2 + (d : ℝ) * μ t.castSucc ω s) - pricePhi' (2 + (d : ℝ) * ν₀ s)) *
            ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s)) =
          ∑ ω ∈ F.atom t.castSucc ω₀, ∑ s : Fin d × Bool,
            F.p ω * ((pricePhi' (2 + (d : ℝ) * μ t.castSucc ω₀ s) - pricePhi' (2 + (d : ℝ) * ν₀ s)) *
            ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω₀ s))) :=
        Finset.sum_congr rfl fun ω hω => by rw [Finset.mul_sum, hconstμ ω hω]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hrew]
    refine Finset.sum_eq_zero fun s _ => by rw [← hM.mart t ω₀ s]; ring
  have hexp : ∑ ω : Ω, F.p ω * (priceEntropy ν₀ (μ t.succ ω) - priceEntropy ν₀ (μ t.castSucc ω) -
      priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.succ ω)) -
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.castSucc ω)) -
      (∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  linarith

/-- Telescoping of `priceEntropy` along an entire finite law martingale `0 .. T`! -/
private lemma fin_sum_sub_telescope {T : ℕ} (f : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (f t.castSucc - f t.succ) = f 0 - f (Fin.last T) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at h1 ⊢
    have hsucc_last : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hsucc_last]; linarith

theorem entropy_martingale_telescope {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) :
    ∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) =
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ (Fin.last T) ω)) -
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ 0 ω)) := by
  have hstep : ∀ t : Fin T,
      ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) =
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.succ ω)) -
      (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.castSucc ω)) := fun t => by
    linarith [entropy_martingale_step hM t hν₀]
  simp_rw [hstep]
  let f : Fin (T + 1) → ℝ := fun k => -(∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ k ω))
  have htel := fin_sum_sub_telescope f
  dsimp only [f] at htel
  have hrew : ∑ t : Fin T,
      ((∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.succ ω)) -
       (∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.castSucc ω))) =
      ∑ t : Fin T, (-(∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.castSucc ω)) -
                    -(∑ ω : Ω, F.p ω * priceEntropy ν₀ (μ t.succ ω))) :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hrew, htel]; ring

/-- **Summation under conditioning — Adapted/Stopped version (`eq:filtration` & stopped lists, Section 3.4)**:
holds for ANY decreasing adapted subspaces `H : Fin (T + 1) → Ω → Submodule ℝ (Fin m → ℝ)`
(`H_t` is `ℱ_t`-measurable, `H_{t+1}` need NOT be known at stage `t`!), with fixed top `H 0 ω = H_top`
and bottom `H T ω = K_bot`, and ANY fixed reference law `ν_*` (allowing random initial law `μ 0 ω`)!
Proved simultaneously for BOTH `extDelta` (with rank) and `extGamma` alone (without rank)! -/
theorem eq_filtration_stopped {Ω : Type*} [Fintype Ω] {T d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m)
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (H : Fin (T + 1) → Ω → Submodule ℝ (Fin m → ℝ))
    (H_top K_bot : Submodule ℝ (Fin m → ℝ))
    (hH_ad : ∀ t, IsAdapted F t (H t))
    (hH_dec : ∀ (t : Fin T) ω, H t.succ ω ≤ H t.castSucc ω)
    (hH_0 : ∀ ω, H 0 ω = H_top)
    (hH_T : ∀ ω, H (Fin.last T) ω = K_bot)
    {ν_star : Fin d × Bool → ℝ} (hν_star : IsProbVec ν_star) :
    (∑ t : Fin T, ∑ ω : Ω, F.p ω *
        (extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.castSucc ω)) +
         priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ≤
      4 * extDelta E H_top K_bot (lawU ν_star) +
      16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) ∧
    (∑ t : Fin T, ∑ ω : Ω, F.p ω *
        ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
          extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
         priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ≤
      4 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
      16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) := by
  classical
  have hKH_glob : K_bot ≤ H_top := by
    by_cases hΩ : Nonempty Ω
    · obtain ⟨ω₀⟩ := hΩ
      have hmono : ∀ k : Fin (T + 1), H k ω₀ ≤ H 0 ω₀ := fun k => by
        rcases k with ⟨val, hlt⟩
        induction val with
        | zero => exact le_rfl
        | succ v ihv =>
          have hlt' : v < T := by omega
          exact (hH_dec ⟨v, hlt'⟩ ω₀).trans (ihv (by omega))
      rw [← hH_T ω₀, ← hH_0 ω₀]; exact hmono (Fin.last T)
    · -- Impossible since `∑ p = 1`!
      have h0 : ∑ ω : Ω, F.p ω = 0 := Finset.sum_eq_zero fun ω _ => (hΩ ⟨ω⟩).elim
      linarith [F.hp_sum]
  -- Pick canonical tangent gradients `L_sub S` for every subspace `S` via `extGamma_variation`!
  choose Lsub _ _ hLsub_rem using fun S : Submodule ℝ (Fin m → ℝ) => extGamma_variation hd E S
  have hu_ge2 : ∀ t ω j, 2 ≤ lawU (μ t ω) j := fun t ω j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (add_nonneg ((hM.prob t ω).1 (j, true)) ((hM.prob t ω).1 (j, false)))]
  -- Step 1: For EVERY step `t : Fin T`, using reverse `eq:lawchange` (at `μ_{t+1}`) + tangent bound
  -- for the `ℱ_t`-measurable space `H_t` (`E[L_{H_t}(u_{t+1} - u_t)] = 0`), we bound:
  -- `E[Δ(H_t, H_{t+1}; μ_t)] ≤ 2 E[G(H_t, μ_t) - G(H_{t+1}, μ_{t+1})] + 6004000 E[ℰ(μ_t, μ_{t+1})]`
  -- AND the exact same inequality for `extGamma` alone!
  have hstep_G : ∀ t : Fin T,
      (∑ ω : Ω, F.p ω * extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.castSucc ω)) ≤
        2 * ((∑ ω : Ω, F.p ω * extG E (H t.castSucc ω) (lawU (μ t.castSucc ω))) -
             (∑ ω : Ω, F.p ω * extG E (H t.succ ω) (lawU (μ t.succ ω)))) +
        6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ∧
      (∑ ω : Ω, F.p ω * (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
                         extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) ≤
        2 * ((∑ ω : Ω, F.p ω * extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω))) -
             (∑ ω : Ω, F.p ω * extGamma E (H t.succ ω) (lawU (μ t.succ ω)))) +
        6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
    intro t
    -- Zero expectation of tangent term `Lsub (H t.castSucc ω) (lawU (μ t.castSucc ω))`!
    let Lt : Ω → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun ω => (Lsub (H t.castSucc ω) (lawU (μ t.castSucc ω))).toLinearMap
    have hLt_ad : IsAdapted F t.castSucc Lt := fun ω₁ ω₂ hω => by
      dsimp only [Lt]; rw [hH_ad t.castSucc ω₁ ω₂ hω, hM.adapted t.castSucc ω₁ ω₂ hω]
    have hzero := martingale_diff_expect_zero hM t Lt hLt_ad
    -- Pointwise reverse law-change + tangent on `H t.castSucc ω`:
    have hpt : ∀ ω : Ω,
        (extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.castSucc ω)) ≤
          2 * (extG E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
               extG E (H t.succ ω) (lawU (μ t.succ ω))) +
          2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
          6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ∧
        (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
         extGamma E (H t.succ ω) (lawU (μ t.castSucc ω)) ≤
          2 * (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
               extGamma E (H t.succ ω) (lawU (μ t.succ ω))) +
          2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
          6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := fun ω => by
      have hlc := ext_lawchange hd E (hH_dec t ω) (hM.prob t.castSucc ω) (hM.prob t.succ ω)
      have hrem := hLsub_rem (H t.castSucc ω) (lawU (μ t.castSucc ω)) (lawU (μ t.succ ω))
        (fun j => by linarith [hu_ge2 t.castSucc ω j]) (fun j => by linarith [hu_ge2 t.succ ω j])
      have hent := sum_unsigned_phiRem_le_two_entropy (hM.prob t.castSucc ω) (hM.prob t.succ ω)
      have hrem_gam := (abs_le.mp hrem.1).2
      have hrem_G := (abs_le.mp hrem.2).2
      have hD_def : extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.succ ω)) =
          extG E (H t.castSucc ω) (lawU (μ t.succ ω)) - extG E (H t.succ ω) (lawU (μ t.succ ω)) := rfl
      have hLt_eq : Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) =
          Lsub (H t.castSucc ω) (lawU (μ t.castSucc ω)) (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) := rfl
      constructor
      · linarith [hlc.1.2, hrem_G, hent, hD_def, hLt_eq]
      · linarith [hlc.2.2, hrem_gam, hent, hLt_eq]
    constructor
    · have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt ω).1 (F.hp_nn ω)
      have hrhs : ∑ ω : Ω, F.p ω * (2 * (extG E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extG E (H t.succ ω) (lawU (μ t.succ ω))) +
            2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
            6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
          2 * ((∑ ω : Ω, F.p ω * extG E (H t.castSucc ω) (lawU (μ t.castSucc ω))) -
               (∑ ω : Ω, F.p ω * extG E (H t.succ ω) (lawU (μ t.succ ω)))) +
          2 * (∑ ω : Ω, F.p ω * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω))) +
          6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hrhs, hzero, mul_zero, add_zero] at hsum; exact hsum
    · have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt ω).2 (F.hp_nn ω)
      have hrhs : ∑ ω : Ω, F.p ω * (2 * (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.succ ω))) +
            2 * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) +
            6004000 * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
          2 * ((∑ ω : Ω, F.p ω * extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω))) -
               (∑ ω : Ω, F.p ω * extGamma E (H t.succ ω) (lawU (μ t.succ ω)))) +
          2 * (∑ ω : Ω, F.p ω * Lt ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω))) +
          6004000 * ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hrhs, hzero, mul_zero, add_zero] at hsum; exact hsum
  -- Step 2: Telescope the `G` / `Gamma` sums over `t : Fin T` AND telescope the entropy sum!
  have htelesc_sum : ∀ (f : Fin (T + 1) → ℝ),
      ∑ t : Fin T, (f t.castSucc - f t.succ) = f 0 - f (Fin.last T) := fun f => fin_sum_sub_telescope f
  -- Step 3: Compare `E[G(K_bot, μ_0) - G(K_bot, μ_T)]` (which has zero linear term over the whole martingale
  -- since `K_bot` is deterministic and `E[μ_T | ℱ_0] = μ_0`!) — wait, prove `E[u(μ_T) - u(μ_0) | ℱ_0] = 0`!
  have hmart_0T : ∀ (L : Ω → (Fin d → ℝ) →ₗ[ℝ] ℝ), IsAdapted F 0 L →
      ∑ ω : Ω, F.p ω * L ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) = 0 := by
    intro L hL
    have hsplit : ∀ ω : Ω,
        L ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) =
        ∑ t : Fin T, L ω (lawU (μ t.succ ω) - lawU (μ t.castSucc ω)) := fun ω => by
      rw [← map_sum]
      congr 1; ext j
      simp only [Finset.sum_apply, Pi.sub_apply]
      have ht := htelesc_sum (fun k => -lawU (μ k ω) j)
      simp only [sub_neg_eq_add, neg_add_eq_sub] at ht
      linarith
    simp_rw [hsplit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    -- `L` is adapted at `0`, hence adapted at `t.castSucc` since `atom t.castSucc ⊆ atom 0`!
    have hsub0 : ∀ (k : Fin (T + 1)) ω, F.atom k ω ⊆ F.atom 0 ω := fun k ω => by
      rcases k with ⟨v, hv⟩
      induction v with
      | zero => exact Finset.Subset.refl _
      | succ r ihr =>
        have hr : r < T := by omega
        exact (F.atom_refine ⟨r, hr⟩ ω).trans (ihr (by omega))
    have hLt : IsAdapted F t.castSucc L := fun ω₁ ω₂ hω => hL ω₁ ω₂ (hsub0 t.castSucc ω₁ hω)
    exact martingale_diff_expect_zero hM t L hLt
  -- Now compare `E[G(K_bot, μ_0) - G(K_bot, μ_T)] ≤ 2000 E[ℰ(μ_0, μ_T)]` and use `eq:lawchange` from `ν_star` to `μ_0`!
  have hK_diff :
      (∑ ω : Ω, F.p ω * (extG E K_bot (lawU (μ 0 ω)) - extG E K_bot (lawU (μ (Fin.last T) ω))) ≤
        2000 * ((∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) -
                (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)))) ∧
      (∑ ω : Ω, F.p ω * (extGamma E K_bot (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ (Fin.last T) ω))) ≤
        2000 * ((∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) -
                (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)))) := by
    let L0 : Ω → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun ω => (Lsub K_bot (lawU (μ 0 ω))).toLinearMap
    have hL0_ad : IsAdapted F 0 L0 := fun ω₁ ω₂ hω => by dsimp only [L0]; rw [hM.adapted 0 ω₁ ω₂ hω]
    have hzero0 := hmart_0T L0 hL0_ad
    have hent_0T : ∑ ω : Ω, F.p ω * priceEntropy (μ 0 ω) (μ (Fin.last T) ω) =
        (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) -
        (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)) := by
      -- Same 3-point identity as `entropy_martingale_step`, using `E[μ_T - μ_0 | ℱ_0] = 0`!
      have h3pt : ∀ ω : Ω,
          priceEntropy ν_star (μ (Fin.last T) ω) - priceEntropy ν_star (μ 0 ω) -
            priceEntropy (μ 0 ω) (μ (Fin.last T) ω) =
          ∑ s : Fin d × Bool,
            (pricePhi' (2 + (d : ℝ) * μ 0 ω s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
            ((d : ℝ) * (μ (Fin.last T) ω s - μ 0 ω s)) := fun ω => by
        unfold priceEntropy phiRem
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hsum0 : ∑ ω : Ω, F.p ω * (priceEntropy ν_star (μ (Fin.last T) ω) - priceEntropy ν_star (μ 0 ω) -
          priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) = 0 := by
        -- Telescope `μ (Fin.last T) - μ 0 = ∑_t (μ t.succ - μ t.castSucc)` and sum over `t`!
        have hsplit : ∀ ω : Ω,
            (∑ s : Fin d × Bool,
              (pricePhi' (2 + (d : ℝ) * μ 0 ω s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
              ((d : ℝ) * (μ (Fin.last T) ω s - μ 0 ω s))) =
            ∑ t : Fin T, ∑ s : Fin d × Bool,
              (pricePhi' (2 + (d : ℝ) * μ 0 ω s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
              ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s)) := fun ω => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          have ht := htelesc_sum (fun k => -μ k ω s)
          simp only [sub_neg_eq_add, neg_add_eq_sub] at ht; linarith
        simp_rw [h3pt, hsplit, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [filtration_sum_atoms F t.castSucc]
        refine Finset.sum_eq_zero fun A hA => ?_
        rcases Finset.mem_image.mp hA with ⟨ω₀, _, rfl⟩
        have hsub0 : ∀ (k : Fin (T + 1)) ω, F.atom k ω ⊆ F.atom 0 ω := fun k ω => by
          rcases k with ⟨v, hv⟩
          induction v with
          | zero => exact Finset.Subset.refl _
          | succ r ihr => exact (F.atom_refine ⟨r, by omega⟩ ω).trans (ihr (by omega))
        have hconst0 : ∀ ω ∈ F.atom t.castSucc ω₀, μ 0 ω = μ 0 ω₀ := fun ω hω =>
          hM.adapted 0 ω₀ ω (hsub0 t.castSucc ω₀ hω)
        have hrew : ∑ ω ∈ F.atom t.castSucc ω₀, ∑ s : Fin d × Bool,
              F.p ω * ((pricePhi' (2 + (d : ℝ) * μ 0 ω s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
              ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s))) =
            ∑ s : Fin d × Bool,
              (pricePhi' (2 + (d : ℝ) * μ 0 ω₀ s) - pricePhi' (2 + (d : ℝ) * ν_star s)) * (d : ℝ) *
              ((∑ ω ∈ F.atom t.castSucc ω₀, F.p ω * μ t.succ ω s) -
               (∑ ω ∈ F.atom t.castSucc ω₀, F.p ω) * μ t.castSucc ω₀ s) := by
          have h1 : ∑ ω ∈ F.atom t.castSucc ω₀, ∑ s : Fin d × Bool,
                F.p ω * ((pricePhi' (2 + (d : ℝ) * μ 0 ω s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
                ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω s))) =
              ∑ ω ∈ F.atom t.castSucc ω₀, ∑ s : Fin d × Bool,
                F.p ω * ((pricePhi' (2 + (d : ℝ) * μ 0 ω₀ s) - pricePhi' (2 + (d : ℝ) * ν_star s)) *
                ((d : ℝ) * (μ t.succ ω s - μ t.castSucc ω₀ s))) :=
            Finset.sum_congr rfl fun ω hω => by
              rw [hconst0 ω hω, hM.adapted t.castSucc ω₀ ω hω]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
        rw [hrew]
        refine Finset.sum_eq_zero fun s _ => by rw [← hM.mart t ω₀ s]; ring
      have hexp : ∑ ω : Ω, F.p ω * (priceEntropy ν_star (μ (Fin.last T) ω) - priceEntropy ν_star (μ 0 ω) -
          priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) =
          (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω)) -
          (∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)) -
          (∑ ω : Ω, F.p ω * priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      linarith
    have hptK : ∀ ω : Ω,
        (extG E K_bot (lawU (μ 0 ω)) - extG E K_bot (lawU (μ (Fin.last T) ω)) ≤
          -L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) + 2000 * priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) ∧
        (extGamma E K_bot (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ (Fin.last T) ω)) ≤
          -L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) + 2000 * priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) := fun ω => by
      have hrem := hLsub_rem K_bot (lawU (μ 0 ω)) (lawU (μ (Fin.last T) ω))
        (fun j => by linarith [hu_ge2 0 ω j]) (fun j => by linarith [hu_ge2 (Fin.last T) ω j])
      have hent := sum_unsigned_phiRem_le_two_entropy (hM.prob 0 ω) (hM.prob (Fin.last T) ω)
      have hL0_eq : L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) =
          Lsub K_bot (lawU (μ 0 ω)) (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) := rfl
      exact ⟨by linarith [(abs_le.mp hrem.2).1, hent, hL0_eq], by linarith [(abs_le.mp hrem.1).1, hent, hL0_eq]⟩
    constructor
    · have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hptK ω).1 (F.hp_nn ω)
      have h2 : ∑ ω : Ω, F.p ω * (-L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) +
            2000 * priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) =
          -(∑ ω : Ω, F.p ω * L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω))) +
          2000 * ∑ ω : Ω, F.p ω * priceEntropy (μ 0 ω) (μ (Fin.last T) ω) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [h2, hzero0, neg_zero, zero_add, hent_0T] at h1; exact h1
    · have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hptK ω).2 (F.hp_nn ω)
      have h2 : ∑ ω : Ω, F.p ω * (-L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω)) +
            2000 * priceEntropy (μ 0 ω) (μ (Fin.last T) ω)) =
          -(∑ ω : Ω, F.p ω * L0 ω (lawU (μ (Fin.last T) ω) - lawU (μ 0 ω))) +
          2000 * ∑ ω : Ω, F.p ω * priceEntropy (μ 0 ω) (μ (Fin.last T) ω) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [h2, hzero0, neg_zero, zero_add, hent_0T] at h1; exact h1
  -- Step 4: Combine everything!
  have htelE := entropy_martingale_telescope hM hν_star
  have hE0_nn : 0 ≤ ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (F.hp_nn ω) (priceEntropy_nonneg hν_star (hM.prob 0 ω))
  have hET_nn : 0 ≤ ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (F.hp_nn ω) (priceEntropy_nonneg hν_star (hM.prob (Fin.last T) ω))
  have h0_lc :
      (∑ ω : Ω, F.p ω * extDelta E H_top K_bot (lawU (μ 0 ω)) ≤
        2 * extDelta E H_top K_bot (lawU ν_star) + 1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)) ∧
      (∑ ω : Ω, F.p ω * (extGamma E H_top (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ 0 ω))) ≤
        2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
        1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω)) := by
    have hpt0 : ∀ ω : Ω,
        (extDelta E H_top K_bot (lawU (μ 0 ω)) ≤
          2 * extDelta E H_top K_bot (lawU ν_star) + 1500000 * priceEntropy ν_star (μ 0 ω)) ∧
        (extGamma E H_top (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ 0 ω)) ≤
          2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
          1500000 * priceEntropy ν_star (μ 0 ω)) := fun ω => by
      have h := ext_lawchange hd E hKH_glob hν_star (hM.prob 0 ω)
      exact ⟨h.1.1, h.2.1⟩
    constructor
    · have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt0 ω).1 (F.hp_nn ω)
      have h2 : ∑ ω : Ω, F.p ω * (2 * extDelta E H_top K_bot (lawU ν_star) + 1500000 * priceEntropy ν_star (μ 0 ω)) =
          2 * extDelta E H_top K_bot (lawU ν_star) + 1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) := by
        have : ∑ ω : Ω, F.p ω * (2 * extDelta E H_top K_bot (lawU ν_star) + 1500000 * priceEntropy ν_star (μ 0 ω)) =
            (∑ ω : Ω, F.p ω) * (2 * extDelta E H_top K_bot (lawU ν_star)) +
            1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
        rw [this, F.hp_sum, one_mul]
      linarith
    · have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpt0 ω).2 (F.hp_nn ω)
      have h2 : ∑ ω : Ω, F.p ω * (2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
            1500000 * priceEntropy ν_star (μ 0 ω)) =
          2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
          1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) := by
        have : ∑ ω : Ω, F.p ω * (2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star)) +
              1500000 * priceEntropy ν_star (μ 0 ω)) =
            (∑ ω : Ω, F.p ω) * (2 * (extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star))) +
            1500000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ 0 ω) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ω _ => by ring
        rw [this, F.hp_sum, one_mul]
      linarith
  constructor
  · have hsum_G := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => (hstep_G t).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htelesc_sum (fun k => ∑ ω : Ω, F.p ω * extG E (H k ω) (lawU (μ k ω))), htelE] at hsum_G
    have hsplit_0T :
        (∑ ω : Ω, F.p ω * extG E (H 0 ω) (lawU (μ 0 ω))) -
        (∑ ω : Ω, F.p ω * extG E (H (Fin.last T) ω) (lawU (μ (Fin.last T) ω))) =
        (∑ ω : Ω, F.p ω * extDelta E H_top K_bot (lawU (μ 0 ω))) +
        (∑ ω : Ω, F.p ω * (extG E K_bot (lawU (μ 0 ω)) - extG E K_bot (lawU (μ (Fin.last T) ω)))) := by
      simp_rw [hH_0, hH_T, extDelta]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have hadd : ∑ t : Fin T, ∑ ω : Ω, F.p ω *
          (extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.castSucc ω)) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
        (∑ t : Fin T, ∑ ω : Ω, F.p ω * extDelta E (H t.castSucc ω) (H t.succ ω) (lawU (μ t.castSucc ω))) +
        (∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hadd, htelE]
    linarith [hsum_G, hsplit_0T, h0_lc.1, hK_diff.1]
  · have hsum_G := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => (hstep_G t).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htelesc_sum (fun k => ∑ ω : Ω, F.p ω * extGamma E (H k ω) (lawU (μ k ω))), htelE] at hsum_G
    have hsplit_0T :
        (∑ ω : Ω, F.p ω * extGamma E (H 0 ω) (lawU (μ 0 ω))) -
        (∑ ω : Ω, F.p ω * extGamma E (H (Fin.last T) ω) (lawU (μ (Fin.last T) ω))) =
        (∑ ω : Ω, F.p ω * (extGamma E H_top (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ 0 ω)))) +
        (∑ ω : Ω, F.p ω * (extGamma E K_bot (lawU (μ 0 ω)) - extGamma E K_bot (lawU (μ (Fin.last T) ω)))) := by
      simp_rw [hH_0, hH_T]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    have hadd : ∑ t : Fin T, ∑ ω : Ω, F.p ω *
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
        (∑ t : Fin T, ∑ ω : Ω, F.p ω *
          (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
           extGamma E (H t.succ ω) (lawU (μ t.castSucc ω)))) +
        (∑ t : Fin T, ∑ ω : Ω, F.p ω * priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hadd, htelE]
    linarith [hsum_G, hsplit_0T, h0_lc.2, hK_diff.2]

/-- Total cost functional `𝒞_b` (`eq:cost`, Equation (6)) and individual-input cost `ℐ_b`
(`eq:individual`, Equation (7)) for `b ∈ [d^{-1/32}, 1]`. -/
noncomputable def costCb {d m : ℕ} (E : ExtSpace d m) (b : ℝ)
    (H K : Submodule ℝ (Fin m → ℝ)) (ν μ : Fin d × Bool → ℝ) : ℝ :=
  b ^ (-2 : ℤ) * ((Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ)) +
  b * (extDelta E H K (lawU ν) + priceEntropy ν μ)

noncomputable def costIb {d m : ℕ} (E : ExtSpace d m) (b : ℝ)
    (H K : Submodule ℝ (Fin m → ℝ)) (ν μ : Fin d × Bool → ℝ) : ℝ :=
  b ^ (-2 : ℤ) +
  b * ((extGamma E H (lawU ν) - extGamma E K (lawU ν)) + priceEntropy ν μ)

lemma costCb_nonneg {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m) {b : ℝ} (hb : 0 < b)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    0 ≤ costCb E b H K ν μ := by
  unfold costCb
  have hfr : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by
    exact_mod_cast Submodule.finrank_mono hKH
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hD := (extGamma_mono_subspace hd E hKH hu).2
  have hE := priceEntropy_nonneg hν hμ
  exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hb.le (by linarith))

lemma costIb_nonneg {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m) {b : ℝ} (hb : 0 < b)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    0 ≤ costIb E b H K ν μ := by
  unfold costIb
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hG := (extGamma_mono_subspace hd E hKH hu).1
  have hE := priceEntropy_nonneg hν hμ
  exact add_nonneg (by positivity) (mul_nonneg hb.le (by linarith))

/-- Selected subcollection bound (`eq:selected`, Equation (8), Section 3.4):
on any stopped filtration, retaining any random subcollection `sel ω ⊆ Fin T` of total rank drop
at most `r` (for `costCb`) or cardinality at most `r` (for `costIb`) has total expected cost at most
`b^{-2} r + b * (48 d + 16000000 * E[ℰ(ν_*, μ_T)])` (when `E[ℰ(ν_*, μ_T)] ≤ C d`, this is `C(b^{-2} r + b d)`)! -/
theorem eq_selected {Ω : Type*} [Fintype Ω] {T d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) {b : ℝ} (hb : 0 < b)
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (H : Fin (T + 1) → Ω → Submodule ℝ (Fin m → ℝ))
    (H_top K_bot : Submodule ℝ (Fin m → ℝ))
    (hH_ad : ∀ t, IsAdapted F t (H t))
    (hH_dec : ∀ (t : Fin T) ω, H t.succ ω ≤ H t.castSucc ω)
    (hH_0 : ∀ ω, H 0 ω = H_top)
    (hH_T : ∀ ω, H (Fin.last T) ω = K_bot)
    {ν_star : Fin d × Bool → ℝ} (hν_star : IsProbVec ν_star)
    (sel : Ω → Finset (Fin T)) (r : ℝ)
    (hr_rank : ∀ ω, ∑ t ∈ sel ω, ((Module.finrank ℝ (H t.castSucc ω) : ℝ) -
        (Module.finrank ℝ (H t.succ ω) : ℝ)) ≤ r)
    (hr_card : ∀ ω, ((sel ω).card : ℝ) ≤ r) :
    (∑ ω : Ω, F.p ω * ∑ t ∈ sel ω, costCb E b (H t.castSucc ω) (H t.succ ω) (μ t.castSucc ω) (μ t.succ ω) ≤
      (b ^ (-2 : ℤ) + b) * r +
      b * (9720 * (d : ℝ) + 16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω))) ∧
    (∑ ω : Ω, F.p ω * ∑ t ∈ sel ω, costIb E b (H t.castSucc ω) (H t.succ ω) (μ t.castSucc ω) (μ t.succ ω) ≤
      b ^ (-2 : ℤ) * r +
      b * (9720 * (d : ℝ) + 16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω))) := by
  have hfilt := eq_filtration_stopped hd E hM H H_top K_bot hH_ad hH_dec hH_0 hH_T hν_star
  have hu_star : ∀ j, 1 ≤ lawU ν_star j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν_star.1 (j, true)) (hν_star.1 (j, false)))]
  have hsum_u_star : ∑ j : Fin d, lawU ν_star j = 3 * (d : ℝ) := by
    unfold lawU lawUnsigned
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hprob : ∑ j : Fin d, (ν_star (j, true) + ν_star (j, false)) = 1 := by
      rw [← hν_star.2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hprob]; ring
  have hGtop := extGamma_nonneg_le hd E H_top hu_star
  have hGbot := extGamma_nonneg_le hd E K_bot hu_star
  have hGdiff : extGamma E H_top (lawU ν_star) - extGamma E K_bot (lawU ν_star) ≤ 2430 * (d : ℝ) := by
    rw [hsum_u_star] at hGtop; linarith
  have hterm_nn : ∀ (t : Fin T) (ω : Ω), 0 ≤ (extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
        extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) + priceEntropy (μ t.castSucc ω) (μ t.succ ω) := fun t ω => by
    have hu : ∀ j, 1 ≤ lawU (μ t.castSucc ω) j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
        (add_nonneg ((hM.prob t.castSucc ω).1 (j, true)) ((hM.prob t.castSucc ω).1 (j, false)))]
    linarith [(extGamma_mono_subspace hd E (hH_dec t ω) hu).1,
      priceEntropy_nonneg (hM.prob t.castSucc ω) (hM.prob t.succ ω)]
  have hsum_gam_all : ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
      ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
        extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
       priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ≤
      9720 * (d : ℝ) + 16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω) := by
    have h1 : ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) ≤
        ∑ ω : Ω, F.p ω * ∑ t : Fin T,
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hterm_nn t ω) (F.hp_nn ω)
    have h2 : ∑ ω : Ω, F.p ω * ∑ t : Fin T,
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) =
        ∑ t : Fin T, ∑ ω : Ω, F.p ω *
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    linarith [hfilt.2]
  constructor
  · -- `costCb`: decompose `extDelta = (finrank H - finrank K) + (extGamma H - extGamma K)`!
    have hrew : ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          costCb E b (H t.castSucc ω) (H t.succ ω) (μ t.castSucc ω) (μ t.succ ω) =
        (b ^ (-2 : ℤ) + b) * ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          ((Module.finrank ℝ (H t.castSucc ω) : ℝ) - (Module.finrank ℝ (H t.succ ω) : ℝ)) +
        b * ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
      unfold costCb extDelta extG
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have : (b ^ (-2 : ℤ) + b) * (F.p ω * ∑ t ∈ sel ω,
            ((Module.finrank ℝ (H t.castSucc ω) : ℝ) - (Module.finrank ℝ (H t.succ ω) : ℝ))) +
          b * (F.p ω * ∑ t ∈ sel ω,
            ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
              extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
             priceEntropy (μ t.castSucc ω) (μ t.succ ω))) =
          F.p ω * ((b ^ (-2 : ℤ) + b) * ∑ t ∈ sel ω,
              ((Module.finrank ℝ (H t.castSucc ω) : ℝ) - (Module.finrank ℝ (H t.succ ω) : ℝ)) +
            b * ∑ t ∈ sel ω,
              ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
                extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
               priceEntropy (μ t.castSucc ω) (μ t.succ ω))) := by ring
      rw [this]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hrew]
    have hrank_le : ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
        ((Module.finrank ℝ (H t.castSucc ω) : ℝ) - (Module.finrank ℝ (H t.succ ω) : ℝ)) ≤ r := by
      calc ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
              ((Module.finrank ℝ (H t.castSucc ω) : ℝ) - (Module.finrank ℝ (H t.succ ω) : ℝ))
          ≤ ∑ ω : Ω, F.p ω * r := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hr_rank ω) (F.hp_nn ω)
        _ = (∑ ω : Ω, F.p ω) * r := (Finset.sum_mul ..).symm
        _ = r := by rw [F.hp_sum, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hrank_le (by positivity : 0 ≤ b ^ (-2 : ℤ) + b)
    have h2 := mul_le_mul_of_nonneg_left hsum_gam_all hb.le
    linarith
  · -- `costIb`!
    have hrew : ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          costIb E b (H t.castSucc ω) (H t.succ ω) (μ t.castSucc ω) (μ t.succ ω) =
        b ^ (-2 : ℤ) * (∑ ω : Ω, F.p ω * ((sel ω).card : ℝ)) +
        b * ∑ ω : Ω, F.p ω * ∑ t ∈ sel ω,
          ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
            extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
           priceEntropy (μ t.castSucc ω) (μ t.succ ω)) := by
      unfold costIb
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have : b ^ (-2 : ℤ) * (F.p ω * ((sel ω).card : ℝ)) +
          b * (F.p ω * ∑ t ∈ sel ω,
            ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
              extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
             priceEntropy (μ t.castSucc ω) (μ t.succ ω))) =
          F.p ω * (∑ _t ∈ sel ω, b ^ (-2 : ℤ) +
            b * ∑ t ∈ sel ω,
              ((extGamma E (H t.castSucc ω) (lawU (μ t.castSucc ω)) -
                extGamma E (H t.succ ω) (lawU (μ t.castSucc ω))) +
               priceEntropy (μ t.castSucc ω) (μ t.succ ω))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      rw [this]; congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hrew]
    have hcard_le : ∑ ω : Ω, F.p ω * ((sel ω).card : ℝ) ≤ r := by
      calc ∑ ω : Ω, F.p ω * ((sel ω).card : ℝ)
          ≤ ∑ ω : Ω, F.p ω * r := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hr_card ω) (F.hp_nn ω)
        _ = (∑ ω : Ω, F.p ω) * r := (Finset.sum_mul ..).symm
        _ = r := by rw [F.hp_sum, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ b ^ (-2 : ℤ))
    have h2 := mul_le_mul_of_nonneg_left hsum_gam_all hb.le
    linarith

end SharpSteinitz

