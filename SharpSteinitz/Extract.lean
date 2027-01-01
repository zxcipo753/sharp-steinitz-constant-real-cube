module

public import SharpSteinitz.Spec
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Section 6: Independent Correction Coordinates, Auerbach Max-Det Basis, and Coefficient Extraction

Formalizes Section 6 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **Spectral log-det tangent & first-order optimality inequalities**:
  - `log_det_sub_le_trace`: `log det C₂ - log det C₁ ≤ tr(C₁⁻¹ (C₂ - C₁))` for `C₁, C₂ > 0`.
  - `log_det_add_gt_of_trace_pos`: `log det(C + t H) > log det C` for small `t > 0` when
    `tr(C⁻¹ H) > 0`.
- **Maximum-determinant Auerbach basis and linear section** (`eq_basis`, Equation (12)).
- **Single-step capped D-optimal design + leverage trimming + spectral SVD extraction**
  (`extract_one_group`, Sections 6.1–6.2), giving the exact algebraic identities `X = Y Z + E`,
  `Z R = I`, `E R = 0`, norm bounds (`eq:coefficients`), and determinant growth `(1 + T^2)^r`.
- **Lemma 8 (`lem_extract`, Coefficient extraction)**: iterates `extract_one_group` to produce
  the partition into groups of increasing sizes `n_i / n_{i+1} ≤ 2 D_0 / P`, exact block-triangular
  factorization (`eq:factor`), coefficient/error/operator bounds (`eq:coefficients`), and rank bound
  (`eq:rank`).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Spectral Log-Det Inequalities and Matrix PosDef Utilities -/

lemma real_conjTranspose_eq_transpose {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := rfl

lemma det_nonsing_inv_real {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) : M⁻¹.det = M.det⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

lemma posSemidef_finset_sum {q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin q) (Fin q) ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

lemma eigenvectorBasis_dotProduct_self {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (i : Fin q) :
    dotProduct (hM.eigenvectorBasis i : Fin q → ℝ) (hM.eigenvectorBasis i : Fin q → ℝ) = 1 := by
  have h1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h2
  have h3 : ∑ j : Fin q, ‖(hM.eigenvectorBasis i : Fin q → ℝ) j‖ ^ 2 =
      dotProduct (hM.eigenvectorBasis i : Fin q → ℝ) (hM.eigenvectorBasis i : Fin q → ℝ) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  linarith

lemma spectral_theorem_real {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ) *
        Matrix.diagonal hM.eigenvalues *
        (hM.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, real_conjTranspose_eq_transpose] using h

lemma dotProduct_mulVec_sandwich {q : ℕ} {S M : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.IsHermitian) (v : Fin q → ℝ) :
    dotProduct v ((S * M * S).mulVec v) = dotProduct (S.mulVec v) (M.mulVec (S.mulVec v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose, hS.eq]

lemma posDef_sqrt_inv_props {q : ℕ} {C : Matrix (Fin q) (Fin q) ℝ} (hC : C.PosDef) :
    let S := CFC.sqrt C⁻¹
    S * S = C⁻¹ ∧ S.PosSemidef ∧ S.IsHermitian ∧ 0 < S.det ∧ IsUnit S ∧ S * C * S = 1 := by
  intro S
  have hCinv : C⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hC
  have hS_sq : S * S = C⁻¹ := by
    rw [← sq]
    exact CFC.sq_sqrt C⁻¹ hCinv.posSemidef.nonneg
  have hS_pos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C⁻¹)
  have hS_herm : S.IsHermitian := hS_pos.isHermitian
  have hS_det_pos : 0 < S.det := by
    have hdet : S.det = Real.sqrt C⁻¹.det := by simpa using hCinv.posSemidef.det_sqrt
    rw [hdet]; exact Real.sqrt_pos.mpr hCinv.det_pos
  have hS_unit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det_pos.ne')
  have hSCS : S * C * S = 1 := by
    have h1 : S * (S * C * S) = S := by
      calc S * (S * C * S) = (S * S) * C * S := by simp [Matrix.mul_assoc]
        _ = C⁻¹ * C * S := by rw [hS_sq]
        _ = 1 * S := by rw [Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')]
        _ = S := Matrix.one_mul S
    have hSinvS : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
    calc S * C * S = 1 * (S * C * S) := (Matrix.one_mul _).symm
      _ = (S⁻¹ * S) * (S * C * S) := by rw [hSinvS]
      _ = S⁻¹ * (S * (S * C * S)) := by simp [Matrix.mul_assoc]
      _ = S⁻¹ * S := by rw [h1]
      _ = 1 := hSinvS
  exact ⟨hS_sq, hS_pos, hS_herm, hS_det_pos, hS_unit, hSCS⟩

/-- Tangent upper bound for `log det` (Section 6.1):
for any two real positive definite matrices `C₁, C₂`,
`log det C₂ - log det C₁ ≤ tr(C₁⁻¹ (C₂ - C₁))`. -/
theorem log_det_sub_le_trace {q : ℕ} {C₁ C₂ : Matrix (Fin q) (Fin q) ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    Real.log C₂.det - Real.log C₁.det ≤ (C₁⁻¹ * (C₂ - C₁)).trace := by
  let S : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt C₁⁻¹
  obtain ⟨hS_sq, _, hS_herm, _, hS_unit, _⟩ := posDef_sqrt_inv_props hC₁
  let M : Matrix (Fin q) (Fin q) ℝ := S * C₂ * S
  have hM_pd : M.PosDef := by
    have heq : M = Sᴴ * C₂ * S := by rw [hS_herm.eq]
    rw [heq]
    exact hC₂.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
  have hM_det : M.det = C₂.det / C₁.det := by
    have h1 : M.det = S.det * C₂.det * S.det := by simp [M, Matrix.det_mul]
    have h2 : S.det * S.det = C₁⁻¹.det := by rw [← Matrix.det_mul, hS_sq]
    have h3 : C₁⁻¹.det = C₁.det⁻¹ := det_nonsing_inv_real C₁
    rw [h1, mul_right_comm, h2, h3, div_eq_mul_inv, mul_comm]
  have hlogM : Real.log M.det = Real.log C₂.det - Real.log C₁.det := by
    rw [hM_det, Real.log_div hC₂.det_pos.ne' hC₁.det_pos.ne']
  have heig_prod : M.det = ∏ i : Fin q, hM_pd.isHermitian.eigenvalues i := by
    simpa using hM_pd.isHermitian.det_eq_prod_eigenvalues
  have heig_sum : M.trace = ∑ i : Fin q, hM_pd.isHermitian.eigenvalues i := by
    simpa using hM_pd.isHermitian.trace_eq_sum_eigenvalues
  have hlog_sum : Real.log M.det = ∑ i : Fin q, Real.log (hM_pd.isHermitian.eigenvalues i) := by
    rw [heig_prod]
    exact Real.log_prod fun i _ => (hM_pd.eigenvalues_pos i).ne'
  have hle_sum : ∑ i : Fin q, Real.log (hM_pd.isHermitian.eigenvalues i) ≤
      ∑ i : Fin q, (hM_pd.isHermitian.eigenvalues i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hM_pd.eigenvalues_pos i)
  have htr_eq : ∑ i : Fin q, (hM_pd.isHermitian.eigenvalues i - 1) = (C₁⁻¹ * (C₂ - C₁)).trace := by
    rw [Finset.sum_sub_distrib, ← heig_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hM_tr : M.trace = (C₁⁻¹ * C₂).trace := by
      calc M.trace = ((S * C₂) * S).trace := rfl
        _ = (S * (S * C₂)).trace := Matrix.trace_mul_comm _ _
        _ = ((S * S) * C₂).trace := by rw [Matrix.mul_assoc]
        _ = (C₁⁻¹ * C₂).trace := by rw [hS_sq]
    have h1_tr : (C₁⁻¹ * C₁).trace = (q : ℝ) := by
      rw [Matrix.nonsing_inv_mul C₁ (isUnit_iff_ne_zero.mpr hC₁.det_pos.ne')]
      simp [Matrix.trace]
    rw [Matrix.mul_sub, Matrix.trace_sub, hM_tr, h1_tr]
  linarith

/-- Elementary quadratic lower bound: for all `y ≥ -1/2`, `y - 2 y^2 ≤ log(1 + y)`. -/
private lemma sub_two_sq_le_log_one_add {y : ℝ} (hy : -1 / 2 ≤ y) :
    y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
  have hpos : 0 < 1 + y := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h1 : y / (1 + y) ≤ Real.log (1 + y) := by
    have : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    linarith
  have h2 : y - 2 * y ^ 2 ≤ y / (1 + y) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg y]
  linarith

/-- First-order strict increase of `log det`: if `C > 0`, `H` is symmetric, and `tr(C⁻¹ H) > 0`,
then for all sufficiently small `t > 0`, `C + t • H > 0` and `log det(C + t • H) > log det C`. -/
theorem log_det_add_gt_of_trace_pos {q : ℕ} {C H : Matrix (Fin q) (Fin q) ℝ}
    (hC : C.PosDef) (hH : H.IsHermitian) (htr : 0 < (C⁻¹ * H).trace) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (C + t • H).PosDef ∧ Real.log C.det < Real.log (C + t • H).det := by
  let S : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt C⁻¹
  obtain ⟨hS_sq, _, hS_herm, hS_det_pos, hS_unit, hSCS⟩ := posDef_sqrt_inv_props hC
  let A : Matrix (Fin q) (Fin q) ℝ := S * H * S
  have hA_herm : A.IsHermitian := by
    dsimp only [A, Matrix.IsHermitian]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hH.eq, Matrix.mul_assoc]
  have hA_tr : A.trace = (C⁻¹ * H).trace := by
    calc A.trace = ((S * H) * S).trace := rfl
      _ = (S * (S * H)).trace := Matrix.trace_mul_comm _ _
      _ = ((S * S) * H).trace := by rw [Matrix.mul_assoc]
      _ = (C⁻¹ * H).trace := by rw [hS_sq]
  let μ : Fin q → ℝ := hA_herm.eigenvalues
  have hμ_sum : ∑ i : Fin q, μ i = A.trace := by
    simpa [μ] using hA_herm.trace_eq_sum_eigenvalues.symm
  let Q : ℝ := ∑ i : Fin q, (μ i) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let M_eig : ℝ := ∑ i : Fin q, |μ i|
  have hM_nn : 0 ≤ M_eig := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let t₀ : ℝ := min (1 / (2 * (M_eig + 1))) (A.trace / (4 * (Q + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  refine ⟨t₀, ht₀_pos, fun t ht_pos ht_le => ?_⟩
  have hμ_bound : ∀ i : Fin q, -1 / 2 ≤ t * μ i := fun i => by
    have habs_le : |μ i| ≤ M_eig :=
      Finset.single_le_sum (f := fun j => |μ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have ht1 : t ≤ 1 / (2 * (M_eig + 1)) := ht_le.trans (min_le_left _ _)
    have hprod : t * |μ i| ≤ 1 / 2 := by
      have h1 : t * |μ i| ≤ (1 / (2 * (M_eig + 1))) * (M_eig + 1) :=
        mul_le_mul ht1 (by linarith) (abs_nonneg _) (by positivity)
      have h2 : (1 / (2 * (M_eig + 1))) * (M_eig + 1) = 1 / 2 := by field_simp
      linarith
    linarith [neg_abs_le (μ i), mul_le_mul_of_nonneg_left (neg_abs_le (μ i)) ht_pos.le]
  -- Spectral diagonalization of `1 + t • A = U (diag (1 + t μ)) Uᴴ`.
  let U : Matrix (Fin q) (Fin q) ℝ := hA_herm.eigenvectorUnitary
  have hU_unit : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
    ⟨Matrix.mem_unitaryGroup_iff.mp hA_herm.eigenvectorUnitary.2,
     Matrix.mem_unitaryGroup_iff'.mp hA_herm.eigenvectorUnitary.2⟩
  have hA_spec : A = U * Matrix.diagonal μ * Uᴴ := by
    simpa [U, μ, real_conjTranspose_eq_transpose] using spectral_theorem_real hA_herm
  have h1tA : (1 : Matrix (Fin q) (Fin q) ℝ) + t • A =
      U * Matrix.diagonal (fun i => 1 + t * μ i) * Uᴴ := by
    have hdiag : (1 : Matrix (Fin q) (Fin q) ℝ) + t • Matrix.diagonal μ =
        Matrix.diagonal (fun i => 1 + t * μ i) := by
      ext i j; by_cases h : i = j <;> simp [h]
    calc (1 : Matrix (Fin q) (Fin q) ℝ) + t • A
        = U * 1 * Uᴴ + U * (t • Matrix.diagonal μ) * Uᴴ := by
            rw [Matrix.mul_one, hU_unit.1, hA_spec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (1 + t • Matrix.diagonal μ) * Uᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => 1 + t * μ i) * Uᴴ := by rw [hdiag]
  have h1tA_pd : ((1 : Matrix (Fin q) (Fin q) ℝ) + t • A).PosDef := by
    rw [h1tA]
    have hd_pd : (Matrix.diagonal (fun i : Fin q => 1 + t * μ i)).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i; linarith [hμ_bound i]
    have hU_inj : Function.Injective Uᴴ.mulVec := by
      intro x y hxy
      have := congrArg U.mulVec hxy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU_unit.1, Matrix.one_mulVec, Matrix.one_mulVec] at this
      exact this
    simpa [Matrix.conjTranspose_conjTranspose] using hd_pd.conjTranspose_mul_mul_same hU_inj
  have hCtH_eq : S * (C + t • H) * S = 1 + t • A := by
    calc S * (C + t • H) * S = S * C * S + t • (S * H * S) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + t • A := by rw [hSCS]
  have hCtH_pd : (C + t • H).PosDef := by
    have hSinv_unit : IsUnit S⁻¹ :=
      (Matrix.isUnit_iff_isUnit_det S⁻¹).mpr (by rw [det_nonsing_inv_real]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hS_det_pos.ne'))
    have hSinv_herm : S⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
    have hrec : C + t • H = S⁻¹ᴴ * (1 + t • A) * S⁻¹ := by
      rw [hSinv_herm.eq, ← hCtH_eq]
      have hl : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (Matrix.isUnit_iff_isUnit_det S |>.mp hS_unit)
      have hr : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (Matrix.isUnit_iff_isUnit_det S |>.mp hS_unit)
      calc C + t • H = 1 * (C + t • H) * 1 := by simp
        _ = (S⁻¹ * S) * (C + t • H) * (S * S⁻¹) := by rw [hl, hr]
        _ = S⁻¹ * (S * (C + t • H) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
    rw [hrec]
    exact h1tA_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSinv_unit)
  refine ⟨hCtH_pd, ?_⟩
  have hdet_eq : (1 + t • A).det = (C + t • H).det / C.det := by
    rw [← hCtH_eq]
    have h1 : (S * (C + t • H) * S).det = S.det * (C + t • H).det * S.det := by
      simp [Matrix.det_mul]
    have h2 : S.det * S.det = C⁻¹.det := by rw [← Matrix.det_mul, hS_sq]
    rw [h1, mul_right_comm, h2, det_nonsing_inv_real, div_eq_mul_inv, mul_comm]
  have hdet_prod : (1 + t • A).det = ∏ i : Fin q, (1 + t * μ i) := by
    rw [h1tA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU_unit.1, Matrix.det_one]
    calc U.det * (∏ i : Fin q, (1 + t * μ i)) * Uᴴ.det
        = (U.det * Uᴴ.det) * ∏ i : Fin q, (1 + t * μ i) := by ring
      _ = ∏ i : Fin q, (1 + t * μ i) := by rw [hUU, one_mul]
  have hlog_diff : Real.log (C + t • H).det - Real.log C.det =
      ∑ i : Fin q, Real.log (1 + t * μ i) := by
    rw [← Real.log_div hCtH_pd.det_pos.ne' hC.det_pos.ne', ← hdet_eq, hdet_prod]
    exact Real.log_prod fun i _ => by linarith [hμ_bound i]
  have hlog_ge : t * A.trace - 2 * t ^ 2 * Q ≤ ∑ i : Fin q, Real.log (1 + t * μ i) := by
    calc t * A.trace - 2 * t ^ 2 * Q
        = ∑ i : Fin q, (t * μ i - 2 * (t * μ i) ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum]
            simp_rw [mul_pow, ← mul_assoc, ← Finset.mul_sum]; rfl
      _ ≤ ∑ i : Fin q, Real.log (1 + t * μ i) :=
            Finset.sum_le_sum fun i _ => sub_two_sq_le_log_one_add (hμ_bound i)
  have ht2 : t ≤ A.trace / (4 * (Q + 1)) := ht_le.trans (min_le_right _ _)
  have hpos_diff : 0 < t * A.trace - 2 * t ^ 2 * Q := by
    have h1 : 4 * t * (Q + 1) ≤ A.trace := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Q + 1))).mp ht2
      linarith
    nlinarith
  linarith

/-- Quadratic form `x^T (B + t • u u^T) x` helper and rank-1 outer product `vecMulVec x x`. -/
lemma trace_mul_vecMulVec {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    (M * Matrix.vecMulVec x x).trace = dotProduct x (M.mulVec x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Part 2: Maximum-Determinant Auerbach Basis and Linear Section (Eq. (12)) -/

/-- Maximum-determinant basis and section on a finite-dimensional normed quotient (`eq:basis`,
Section 6): given a subspace `K ≤ H` of `ℝ^m` with `finrank (H / K) = q ≥ 1` and a seminorm `N`
that is a norm on `H` (equivalent to Euclidean norm on `H`, i.e., `c₁ ‖x‖ ≤ N x ≤ c₂ ‖x‖`),
for any radius `a₀ > 0` there exist linear coordinate map `coord : (Fin m → ℝ) → (Fin q → ℝ)`
vanishing on `K` and linear section `S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)` landing in `H` such that:
1. `S (coord x) - x ∈ K` for all `x ∈ H` (so `S` is a section of `H → H/K`);
2. `∀ x ∈ H, (∃ w ∈ K, N (x + w) ≤ a₀) → l2Norm (coord x) ≤ √q` (in fact `‖coord x‖ ≤ 1`);
3. `∀ c : Fin q → ℝ, N (S c) ≤ a₀ * √q * l2Norm c`. -/
theorem eq_basis {m q : ℕ} (_hq : 1 ≤ q)
    (H K : Submodule ℝ (Fin m → ℝ)) (hKH : K ≤ H)
    (hdim : Module.finrank ℝ (H ⧸ K.submoduleOf H) = q)
    (N : (Fin m → ℝ) → ℝ)
    (hN_nn : ∀ x, 0 ≤ N x)
    (hN_add : ∀ x y, N (x + y) ≤ N x + N y)
    (hN_smul : ∀ (c : ℝ) x, N (c • x) = |c| * N x)
    (hN_eq : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x ∈ H, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      (∀ w ∈ K, coord w = 0) ∧
      (∀ c, S c ∈ H) ∧
      (∀ c, coord (S c) = c) ∧
      (∀ x ∈ H, S (coord x) - x ∈ K) ∧
      (∀ x ∈ H, (∃ w ∈ K, N (x + w) ≤ a₀) →
        (∀ j : Fin q, |coord x j| ≤ 1) ∧ l2Norm (coord x) ≤ Real.sqrt (q : ℝ)) ∧
      (∀ c : Fin q → ℝ, N (S c) ≤ a₀ * Real.sqrt (q : ℝ) * l2Norm c) := by
  classical
  -- Step 1: Fix an initial linear map `π₀ : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)` with `ker(π₀|_H) = K`
  -- and surjective onto `Fin q → ℝ`, together with a right inverse `σ₀ : (Fin q → ℝ) →ₗ[ℝ] H`.
  let Q := H ⧸ K.submoduleOf H
  let eQ : Q ≃ₗ[ℝ] (Fin q → ℝ) :=
    LinearEquiv.ofFinrankEq Q (Fin q → ℝ) (by rw [hdim, Module.finrank_fin_fun])
  -- Extend `H.subtype` with a linear projection `P_H : (Fin m → ℝ) →ₗ[ℝ] H`.
  obtain ⟨P_H, hPH⟩ := Submodule.exists_isCompl H
  -- Build `π₀ : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)` by projecting onto `H` along complement `P_H`.
  let projH : (Fin m → ℝ) →ₗ[ℝ] H := Submodule.projectionOnto H P_H hPH
  let mkQ : H →ₗ[ℝ] Q := (K.submoduleOf H).mkQ
  let π₀ : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) := eQ.toLinearMap.comp (mkQ.comp projH)
  have hπ₀_K : ∀ w ∈ K, π₀ w = 0 := fun w hw => by
    have hwH : w ∈ H := hKH hw
    have hproj : projH w = ⟨w, hwH⟩ := Submodule.projectionOnto_apply_left hPH ⟨w, hwH⟩
    simp only [π₀, LinearMap.comp_apply, hproj, mkQ]
    have hmem : (⟨w, hwH⟩ : H) ∈ K.submoduleOf H := hw
    change eQ (Submodule.Quotient.mk ⟨w, hwH⟩) = 0
    rw [(Submodule.Quotient.mk_eq_zero (K.submoduleOf H)).mpr hmem, map_zero]
  have hπ₀_ker : ∀ x ∈ H, π₀ x = 0 → x ∈ K := fun x hxH h0 => by
    have hproj : projH x = ⟨x, hxH⟩ := Submodule.projectionOnto_apply_left hPH ⟨x, hxH⟩
    simp only [π₀, LinearMap.comp_apply, hproj, mkQ, LinearEquiv.coe_coe, map_eq_zero_iff _ eQ.injective] at h0
    exact (Submodule.Quotient.mk_eq_zero (K.submoduleOf H)).mp h0
  have hπ₀_surj : ∀ y : Fin q → ℝ, ∃ x ∈ H, π₀ x = y := fun y => by
    obtain ⟨⟨x, hxH⟩, hx⟩ := Submodule.Quotient.mk_surjective (K.submoduleOf H) (eQ.symm y)
    refine ⟨x, hxH, ?_⟩
    have hproj : projH x = ⟨x, hxH⟩ := Submodule.projectionOnto_apply_left hPH ⟨x, hxH⟩
    simp only [π₀, LinearMap.comp_apply, hproj, mkQ, LinearEquiv.coe_coe]
    change eQ (Submodule.Quotient.mk ⟨x, hxH⟩) = y
    rw [hx, LinearEquiv.apply_symm_apply]
  -- Step 2: The ball `B_H = {x ∈ H | N x ≤ a₀}` is compact, hence `B_Q = π₀ '' B_H` is compact!
  obtain ⟨c₁, c₂, hc₁, hc₂, hN_b⟩ := hN_eq
  let BH : Set (Fin m → ℝ) := {x | x ∈ H ∧ N x ≤ a₀}
  have hN_cont : ContinuousOn N H := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / c₂, div_pos hε hc₂, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    have hsub : y - x ∈ H := H.sub_mem hy hx
    have hxy : N y ≤ N x + N (y - x) := by
      have h := hN_add x (y - x); simpa using h
    have hyx : N x ≤ N y + N (x - y) := by
      have h := hN_add y (x - y); simpa using h
    have hsym : N (x - y) = N (y - x) := by
      have : x - y = (-1 : ℝ) • (y - x) := by simp
      rw [this, hN_smul]; norm_num
    have hnorm : N (y - x) ≤ c₂ * ‖y - x‖ := (hN_b (y - x) hsub).2
    rw [dist_eq_norm] at hdist
    have hlt : c₂ * ‖y - x‖ < ε := by
      have := (lt_div_iff₀ hc₂).mp hdist; linarith
    rw [abs_lt]; constructor <;> linarith
  have hBH_closed : IsClosed BH := by
    have hH_closed : IsClosed (H : Set (Fin m → ℝ)) := Submodule.closed_of_finiteDimensional H
    -- `BH = {x ∈ H | N x ≤ a₀}` is closed in `Fin m → ℝ` since `H` is closed and `N` is continuous on `H`.
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro x hx
    rw [Metric.mem_closure_iff] at hx
    have hxH : x ∈ H := by
      change x ∈ (H : Set (Fin m → ℝ))
      rw [← hH_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε; obtain ⟨y, hy, hdist⟩ := hx ε hε; exact ⟨y, hy.1, hdist⟩
    refine ⟨hxH, ?_⟩
    by_contra hgt
    push Not at hgt
    have hε : 0 < N x - a₀ := by linarith
    rw [Metric.continuousOn_iff] at hN_cont
    obtain ⟨δ, hδ, hcont⟩ := hN_cont x hxH ((N x - a₀) / 2) (by linarith)
    obtain ⟨y, hy, hdist⟩ := hx δ hδ
    rw [dist_comm] at hdist
    have hdy := hcont y hy.1 hdist
    rw [Real.dist_eq, abs_lt] at hdy
    linarith [hy.2]
  have hBH_bdd : Bornology.IsBounded BH := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨a₀ / c₁, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc₁]
    linarith [(hN_b x hx.1).1, hx.2]
  have hBH_comp : IsCompact BH := Metric.isCompact_of_isClosed_isBounded hBH_closed hBH_bdd
  have hπ₀_cont : Continuous π₀ := LinearMap.continuous_of_finiteDimensional π₀
  let BQ : Set (Fin q → ℝ) := π₀ '' BH
  have hBQ_comp : IsCompact BQ := hBH_comp.image hπ₀_cont
  have hBQ_ne : BQ.Nonempty := ⟨0, ⟨0, ⟨H.zero_mem, by
    have : N 0 = 0 := by simpa using hN_smul 0 (0 : Fin m → ℝ)
    linarith⟩, map_zero π₀⟩⟩
  -- Step 3: Maximize `|det(B)|` over `B : Fin q → Fin q → ℝ` with columns in `BQ`!
  let ProdBQ : Set (Fin q → Fin q → ℝ) := Set.pi Set.univ (fun _ => BQ)
  have hProd_comp : IsCompact ProdBQ := isCompact_univ_pi fun _ => hBQ_comp
  have hProd_ne : ProdBQ.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hBQ_ne
    exact ⟨fun _ => y₀, fun _ _ => hy₀⟩
  let detAbs : (Fin q → Fin q → ℝ) → ℝ := fun M => |Matrix.det (Matrix.of fun i j => M j i)|
  have hdet_cont : Continuous detAbs := by
    have hmat : Continuous (fun M : Fin q → Fin q → ℝ => Matrix.of fun i j => M j i) :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
    exact continuous_abs.comp (continuous_id.matrix_det.comp hmat)
  obtain ⟨B, hB_mem, hB_max⟩ := hProd_comp.exists_isMaxOn hProd_ne hdet_cont.continuousOn
  -- Show `detAbs B > 0` by exhibiting a scaled standard basis in `BQ`!
  have hdet_pos : 0 < detAbs B := by
    have hex_e : ∀ j : Fin q, ∃ x ∈ H, π₀ x = Pi.single j (1 : ℝ) := fun j =>
      hπ₀_surj (Pi.single j 1)
    choose xe hxeH hxeπ using hex_e
    let R : ℝ := 1 + ∑ j : Fin q, N (xe j)
    have hR_pos : 0 < R := by
      have hsum_nn : 0 ≤ ∑ j : Fin q, N (xe j) := Finset.sum_nonneg fun j _ => hN_nn (xe j)
      linarith
    let scale : ℝ := a₀ / R
    have hscale_pos : 0 < scale := div_pos ha₀ hR_pos
    let M₀ : Fin q → Fin q → ℝ := fun j => scale • Pi.single j 1
    have hM₀_mem : M₀ ∈ ProdBQ := by
      intro j _
      refine ⟨scale • xe j, ⟨H.smul_mem scale (hxeH j), ?_⟩, ?_⟩
      · rw [hN_smul, abs_of_pos hscale_pos]
        have hNj : N (xe j) ≤ R := by
          have : N (xe j) ≤ ∑ i : Fin q, N (xe i) :=
            Finset.single_le_sum (fun i _ => hN_nn (xe i)) (Finset.mem_univ j)
          linarith
        calc (a₀ / R) * N (xe j) ≤ (a₀ / R) * R := mul_le_mul_of_nonneg_left hNj (div_pos ha₀ hR_pos).le
          _ = a₀ := div_mul_cancel₀ a₀ hR_pos.ne'
      · rw [map_smul, hxeπ j]
    have hM₀_det : detAbs M₀ = scale ^ q := by
      have hdiag : (Matrix.of fun i j : Fin q => M₀ j i) = Matrix.diagonal (fun _ => scale) := by
        ext i j; simp only [Matrix.of_apply, M₀, Pi.smul_apply, smul_eq_mul, Matrix.diagonal]
        by_cases h : i = j
        · subst h; simp [Pi.single_eq_same]
        · simp [h]
      dsimp only [detAbs]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        abs_of_pos (pow_pos hscale_pos q)]
    have hle : detAbs M₀ ≤ detAbs B := hB_max hM₀_mem
    linarith [pow_pos hscale_pos q]
  -- Step 4: Invert `A = (B j i)` to define `coord = A⁻¹ ∘ π₀` and lift columns `B j` to `S`!
  let A : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j => B j i
  have hA_det_ne : A.det ≠ 0 := by
    intro h0; dsimp only [detAbs] at hdet_pos; change 0 < |A.det| at hdet_pos
    rw [h0, abs_zero] at hdet_pos; linarith
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
  let coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) := (Matrix.mulVecLin A⁻¹).comp π₀
  -- Lift each column `B j ∈ BQ` to `lift j ∈ BH`.
  have hlift_ex : ∀ j : Fin q, ∃ u ∈ BH, π₀ u = B j := fun j => hB_mem j (Set.mem_univ j)
  choose lift hlift_BH hlift_π using hlift_ex
  let S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c => ∑ j : Fin q, c j • lift j
      map_add' := fun c₁ c₂ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hπ₀_S : ∀ c : Fin q → ℝ, π₀ (S c) = A.mulVec c := by
    intro c
    ext i
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hlift_π,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcoord_S : ∀ c : Fin q → ℝ, coord (S c) = c := fun c => by
    simp only [coord, LinearMap.comp_apply, Matrix.mulVecLin_apply, hπ₀_S,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
  refine ⟨coord, S, ?_, ?_, hcoord_S, ?_, ?_, ?_⟩
  · intro w hw; simp [coord, hπ₀_K w hw]
  · intro c; change ∑ j : Fin q, c j • lift j ∈ H; exact H.sum_mem fun j _ => H.smul_mem (c j) (hlift_BH j).1
  · intro x hxH
    have hmemH : S (coord x) - x ∈ H :=
      H.sub_mem (show ∑ j : Fin q, (coord x j) • lift j ∈ H from H.sum_mem fun j _ => H.smul_mem _ (hlift_BH j).1) hxH
    apply hπ₀_ker _ hmemH
    rw [map_sub, hπ₀_S]
    simp only [coord, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec, sub_self]
  · -- Coordinate bound `|coord x j| ≤ 1` for every `x` with `x + w ∈ BH`, by Cramer's rule!
    intro x hxH ⟨w, hwK, hxwN⟩
    have hy_mem : π₀ x ∈ BQ := by
      refine ⟨x + w, ⟨H.add_mem hxH (hKH hwK), hxwN⟩, ?_⟩
      rw [map_add, hπ₀_K w hwK, add_zero]
    let c : Fin q → ℝ := coord x
    have hAc : A.mulVec c = π₀ x := by
      simp only [c, coord, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
    have hcoord_le1 : ∀ j : Fin q, |c j| ≤ 1 := by
      intro j
      let B' : Fin q → Fin q → ℝ := Function.update B j (π₀ x)
      have hB'_mem : B' ∈ ProdBQ := by
        intro i _
        by_cases hij : i = j
        · subst hij; simp [B', hy_mem]
        · simp [B', hij]; exact hB_mem i (Set.mem_univ i)
      let A' : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i k => B' k i
      -- `A' = A * E_j(c)` where `E_j(c)` replaces column `j` of `1` by `c`, so `det A' = c j * det A`!
      let Ej : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun r k => if k = j then c r else (1 : Matrix (Fin q) (Fin q) ℝ) r k
      have hA'_eq : A' = A * Ej := by
        ext i k
        by_cases hk : k = j
        · subst hk
          simp only [A', B', Matrix.of_apply, Function.update_self, Matrix.mul_apply, Ej, ite_true]
          have := congrFun hAc i
          simpa [Matrix.mulVec, dotProduct] using this.symm
        · simp only [A', B', Matrix.of_apply, Function.update_of_ne hk, Matrix.mul_apply, Ej,
            ite_eq_right hk, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
      have hEj_det : Ej.det = c j := by
        have hperm : ∀ σ : Equiv.Perm (Fin q),
            (∏ r : Fin q, Ej (σ r) r) = if σ = 1 then c j else 0 := by
          intro σ
          by_cases h1 : σ = 1
          · subst h1
            simp only [ite_true, Equiv.Perm.coe_one, id_eq]
            have hprod : ∏ r : Fin q, Ej r r = Ej j j * ∏ r ∈ Finset.univ.erase j, Ej r r :=
              (Finset.mul_prod_erase Finset.univ (fun r => Ej r r) (Finset.mem_univ j)).symm
            rw [hprod]
            have h1' : ∏ r ∈ Finset.univ.erase j, Ej r r = 1 :=
              Finset.prod_eq_one fun r hr => by
                have hne : r ≠ j := (Finset.mem_erase.mp hr).1
                simp [Ej, hne]
            rw [h1', mul_one]; simp [Ej]
          · rw [ite_eq_right h1]
            have hex : ∃ k : Fin q, k ≠ j ∧ σ k ≠ k := by
              by_contra hall
              push Not at hall
              apply h1; ext r
              change (σ r).1 = r.1
              by_cases hr : r = j
              · subst hr
                by_contra hne
                have hne' : σ r ≠ r := fun h => hne (congrArg Fin.val h)
                have hfix := hall (σ r) hne'
                exact hne' (σ.injective hfix)
              · exact congrArg Fin.val (hall r hr)
            obtain ⟨k, hkj, hσk⟩ := hex
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            simp [Ej, hkj, hσk]
        rw [Matrix.det_apply]
        have hsum : ∑ σ : Equiv.Perm (Fin q), (Equiv.Perm.sign σ) • ∏ r : Fin q, Ej (σ r) r =
            ∑ σ : Equiv.Perm (Fin q), if σ = 1 then c j else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hperm σ]
          by_cases h1 : σ = 1
          · subst h1; simp
          · simp [h1]
        rw [hsum]; simp
      have hdet' : detAbs B' = |c j| * detAbs B := by
        change |A'.det| = |c j| * |A.det|
        rw [hA'_eq, Matrix.det_mul, hEj_det, abs_mul, mul_comm]
      have hmax : detAbs B' ≤ detAbs B := hB_max hB'_mem
      rw [hdet'] at hmax
      nlinarith
    refine ⟨hcoord_le1, ?_⟩
    rw [l2Norm]
    apply Real.sqrt_le_sqrt
    calc l2NormSq c = ∑ j : Fin q, (c j) ^ 2 := rfl
      _ ≤ ∑ _j : Fin q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hcoord_le1 j
          rw [← sq_abs]; nlinarith [abs_nonneg (c j)]
      _ = (q : ℝ) := by simp
  · -- Section norm bound `N (S c) ≤ a₀ * √q * l2Norm c`!
    intro c
    have htri : ∀ (s : Finset (Fin q)), N (∑ j ∈ s, c j • lift j) ≤ ∑ j ∈ s, |c j| * N (lift j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : N 0 = 0 := by simpa using hN_smul 0 (0 : Fin m → ℝ)
        linarith
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        calc N (c a • lift a + ∑ j ∈ s, c j • lift j)
            ≤ N (c a • lift a) + N (∑ j ∈ s, c j • lift j) := hN_add _ _
          _ = |c a| * N (lift a) + N (∑ j ∈ s, c j • lift j) := by rw [hN_smul]
          _ ≤ |c a| * N (lift a) + ∑ j ∈ s, |c j| * N (lift j) := by linarith
    have hcs : ∑ j : Fin q, |c j| ≤ Real.sqrt (q : ℝ) * l2Norm c := by
      have hsq : (∑ j : Fin q, |c j|) ^ 2 ≤ (q : ℝ) * l2NormSq c := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) (fun j => |c j|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at h
        exact h
      have hnn : 0 ≤ Real.sqrt (q : ℝ) * l2Norm c := mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)
      have hsq2 : (∑ j : Fin q, |c j|) ^ 2 ≤ (Real.sqrt (q : ℝ) * l2Norm c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2Norm_sq]; exact hsq
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (c j)]
    calc N (S c) = N (∑ j : Fin q, c j • lift j) := rfl
      _ ≤ ∑ j : Fin q, |c j| * N (lift j) := htri Finset.univ
      _ ≤ ∑ j : Fin q, |c j| * a₀ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlift_BH j).2 (abs_nonneg _)
      _ = a₀ * ∑ j : Fin q, |c j| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ a₀ * (Real.sqrt (q : ℝ) * l2Norm c) := mul_le_mul_of_nonneg_left hcs ha₀.le
      _ = a₀ * Real.sqrt (q : ℝ) * l2Norm c := by ring

/-! ### Part 3: Single-Step Capped D-Optimal Design, Leverage Trimming, and SVD Extraction -/

/-- The capped D-optimal design constraint set `{α : Fin n → ℝ | (∀ j, 0 ≤ α j ∧ α j ≤ ρ) ∧ ∑ j, α j ≤ 1}`. -/
def CappedDesignSet (n : ℕ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {α | (∀ j : Fin n, 0 ≤ α j ∧ α j ≤ ρ) ∧ ∑ j : Fin n, α j ≤ 1}

lemma isCompact_cappedDesignSet (n : ℕ) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    IsCompact (CappedDesignSet n ρ) := by
  have hcl : IsClosed (CappedDesignSet n ρ) := by
    have heq : CappedDesignSet n ρ =
        (⋂ j : Fin n, {α : Fin n → ℝ | 0 ≤ α j}) ∩
        (⋂ j : Fin n, {α : Fin n → ℝ | α j ≤ ρ}) ∩
        {α : Fin n → ℝ | ∑ j : Fin n, α j ≤ 1} := by
      ext α; simp [CappedDesignSet, forall_and]
    rw [heq]
    exact ((isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const)).inter
      (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)
  have hsub : CappedDesignSet n ρ ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) ρ) :=
    fun α hα j _ => hα.1 j
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

/-- Weighted covariance matrix `B + ∑_j α_j x_j x_j^T`. -/
def designCov {q n : ℕ} (B : Matrix (Fin q) (Fin q) ℝ) (X : Fin n → Fin q → ℝ)
    (α : Fin n → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  B + ∑ j : Fin n, α j • Matrix.vecMulVec (X j) (X j)

lemma designCov_posDef {q n : ℕ} {B : Matrix (Fin q) (Fin q) ℝ} (hB : B.PosDef)
    (X : Fin n → Fin q → ℝ) {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    (designCov B X α).PosDef := by
  have hsum_psd : (∑ j : Fin n, α j • Matrix.vecMulVec (X j) (X j)).PosSemidef := by
    refine posSemidef_finset_sum Finset.univ _ fun j _ => ?_
    exact (Matrix.posSemidef_vecMulVec_self_star (X j)).smul (hα j)
  exact hB.add_posSemidef hsum_psd

/-- Phase 1 (Section 6.1): capped D-optimal design + iterative leverage trimming. -/
private theorem extract_trim_phase {q k_prev n₀ : ℕ} (hq : 2 ≤ q) (hn₀ : 1 ≤ n₀)
    {ε T P : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1) (_hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (Yplus : Matrix (Fin q) (Fin k_prev) ℝ)
    (X : Fin n₀ → Fin q → ℝ) (hX : ∀ j : Fin n₀, l2NormSq (X j) ≤ (q : ℝ)) :
    let B : Matrix (Fin q) (Fin q) ℝ :=
      (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ)
    let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
    let ρ : ℝ := min 1 (P / (n₀ : ℝ))
    ∃ (keep : Finset (Fin n₀)) (α : Fin n₀ → ℝ),
      α ∈ CappedDesignSet n₀ ρ ∧
      (∀ j ∉ keep, α j = 0) ∧
      (∀ j ∈ keep, dotProduct (X j) ((designCov B X α)⁻¹.mulVec (X j)) ≤ 2 * (q : ℝ)) ∧
      (((Finset.univ \ keep).card : ℝ) ≤ (n₀ : ℝ) * D₀ / P) ∧
      ((n₀ : ℝ) ≤ P → keep = Finset.univ) := by
  classical
  intro B D₀ ρ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hD₀_pos : 0 < D₀ := by
    have hpos : 0 < (q : ℝ) / ε ^ 2 := by positivity
    exact Real.log_pos (by linarith)
  have hP_pos : 0 < P := by linarith
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hP_pos hn₀_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hB_pd : B.PosDef := by
    have h1 : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (sq_pos_of_pos hε0)
    have h2 : ((T ^ 2) • (Yplus * Yplusᵀ)).PosSemidef := by
      have : Yplus * Yplusᵀ = Yplus * Yplusᴴ := rfl
      rw [this]; exact (Matrix.posSemidef_self_mul_conjTranspose Yplus).smul (sq_nonneg T)
    exact h1.add_posSemidef h2
  -- Step 1: Iterative trimming on subsets `S ⊆ Finset.univ` maximizing `log det(designCov B X_S α)`.
  -- For any subset `S : Finset (Fin n₀)`, define `optVal S` = maximum of `log det(designCov B X α)`
  -- over `α ∈ CappedDesignSet n₀ ρ` supported on `S` (`∀ j ∉ S, α j = 0`).
  let Feas (S : Finset (Fin n₀)) : Set (Fin n₀ → ℝ) :=
    {α ∈ CappedDesignSet n₀ ρ | ∀ j, j ∉ S → α j = 0}
  have hFeas_comp : ∀ S, IsCompact (Feas S) := fun S => by
    have hcl : IsClosed {α : Fin n₀ → ℝ | ∀ j, j ∉ S → α j = 0} := by
      have : {α : Fin n₀ → ℝ | ∀ j, j ∉ S → α j = 0} =
          ⋂ (j : Fin n₀) (_ : j ∉ S), {α : Fin n₀ → ℝ | α j = 0} := by ext α; simp
      rw [this]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    exact (isCompact_cappedDesignSet n₀ hρ_pos.le).of_isClosed_subset
      ((isCompact_cappedDesignSet n₀ hρ_pos.le).isClosed.inter hcl) (fun _ h => h.1)
  have hFeas_ne : ∀ S, (Feas S).Nonempty := fun S =>
    ⟨0, ⟨⟨fun _ => ⟨le_rfl, hρ_pos.le⟩, by simp⟩, fun _ _ => rfl⟩⟩
  let obj : (Fin n₀ → ℝ) → ℝ := fun α => Real.log (designCov B X α).det
  have hobj_cont : ∀ S, ContinuousOn obj (Feas S) := fun S => by
    have hcov_cont : Continuous (designCov B X) := by
      unfold designCov
      refine continuous_const.add (continuous_finsetSum Finset.univ fun j _ => ?_)
      exact (continuous_apply j).smul continuous_const
    have hdet_cont : Continuous (fun α => (designCov B X α).det) :=
      continuous_id.matrix_det.comp hcov_cont
    intro α hα
    exact (Real.continuousAt_log (designCov_posDef hB_pd X (fun j => (hα.1.1 j).1)).det_pos.ne').comp_continuousWithinAt
      (f := fun β => (designCov B X β).det) hdet_cont.continuousWithinAt
  have hex_opt : ∀ S, ∃ α ∈ Feas S, ∀ β ∈ Feas S, obj β ≤ obj α := fun S =>
    (hFeas_comp S).exists_isMaxOn (hFeas_ne S) (hobj_cont S)
  -- Initial upper bound: `obj α - log B.det ≤ q * D₀` for EVERY `α ∈ CappedDesignSet n₀ ρ`!
  have hopt_upper : ∀ α ∈ CappedDesignSet n₀ ρ, obj α - Real.log B.det ≤ (q : ℝ) * D₀ := by
    intro α hα
    let C := designCov B X α
    have hC_pd : C.PosDef := designCov_posDef hB_pd X (fun j => (hα.1 j).1)
    let Ssqrt : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt B⁻¹
    obtain ⟨hS_sq, _, hS_herm, _, hS_unit, hSBS⟩ := posDef_sqrt_inv_props hB_pd
    let M : Matrix (Fin q) (Fin q) ℝ := Ssqrt * C * Ssqrt
    have hM_pd : M.PosDef := by
      have heq : M = Ssqrtᴴ * C * Ssqrt := by rw [hS_herm.eq]
      rw [heq]; exact hC_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
    -- Every eigenvalue of `M` is `≤ 1 + q / ε^2`!
    have heig_le : ∀ i : Fin q, hM_pd.isHermitian.eigenvalues i ≤ 1 + (q : ℝ) / ε ^ 2 := by
      intro i
      let v : Fin q → ℝ := hM_pd.isHermitian.eigenvectorBasis i
      have hv_norm : dotProduct v v = 1 := eigenvectorBasis_dotProduct_self hM_pd.isHermitian i
      have heig_eq : hM_pd.isHermitian.eigenvalues i = dotProduct v (M.mulVec v) := by
        simpa [v] using hM_pd.isHermitian.eigenvalues_eq i
      rw [heig_eq]
      let u : Fin q → ℝ := Ssqrt.mulVec v
      have hvMv : dotProduct v (M.mulVec v) = dotProduct u (C.mulVec u) :=
        dotProduct_mulVec_sandwich hS_herm v
      have huBu : dotProduct u (B.mulVec u) = 1 := by
        calc dotProduct u (B.mulVec u) = dotProduct v ((Ssqrt * B * Ssqrt).mulVec v) :=
              (dotProduct_mulVec_sandwich hS_herm v).symm
          _ = dotProduct v v := by rw [hSBS, Matrix.one_mulVec]
          _ = 1 := hv_norm
      have hu_norm_le : l2NormSq u ≤ 1 / ε ^ 2 := by
        have hB_ge : ε ^ 2 * l2NormSq u ≤ dotProduct u (B.mulVec u) := by
          dsimp only [B]
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
            Matrix.one_mulVec, smul_eq_mul]
          have hpsd : 0 ≤ dotProduct u (((T ^ 2) • (Yplus * Yplusᵀ)).mulVec u) := by
            have h2 : ((T ^ 2) • (Yplus * Yplusᵀ)).PosSemidef := by
              have : Yplus * Yplusᵀ = Yplus * Yplusᴴ := rfl
              rw [this]; exact (Matrix.posSemidef_self_mul_conjTranspose Yplus).smul (sq_nonneg T)
            simpa using h2.dotProduct_mulVec_nonneg u
          have hdot : dotProduct u u = l2NormSq u := by
            unfold dotProduct l2NormSq; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
          rw [hdot]; linarith
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]; linarith
      have huCu : dotProduct u (C.mulVec u) ≤ 1 + (q : ℝ) * l2NormSq u := by
        dsimp only [C, designCov]
        rw [Matrix.add_mulVec, dotProduct_add, huBu]
        have hsum_le : dotProduct u ((∑ j : Fin n₀, α j • Matrix.vecMulVec (X j) (X j)).mulVec u) ≤
            (q : ℝ) * l2NormSq u := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          calc ∑ j : Fin n₀, dotProduct u ((α j • Matrix.vecMulVec (X j) (X j)).mulVec u)
              = ∑ j : Fin n₀, α j * (dotProd (X j) u) ^ 2 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
                  congr 1
                  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, dotProd, sq]
                  rw [Finset.sum_mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            _ ≤ ∑ j : Fin n₀, α j * ((q : ℝ) * l2NormSq u) := by
                  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hα.1 j).1
                  have hcs := abs_dotProd_le_l2 (X j) u
                  have hsq : (dotProd (X j) u) ^ 2 ≤ l2NormSq (X j) * l2NormSq u := by
                    have h1 : |dotProd (X j) u| ^ 2 ≤ (l2Norm (X j) * l2Norm u) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) hcs 2
                    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq] at h1; exact h1
                  exact hsq.trans (mul_le_mul_of_nonneg_right (hX j) (l2NormSq_nonneg u))
            _ = (∑ j : Fin n₀, α j) * ((q : ℝ) * l2NormSq u) := by rw [← Finset.sum_mul]
            _ ≤ 1 * ((q : ℝ) * l2NormSq u) :=
                  mul_le_mul_of_nonneg_right hα.2 (mul_nonneg hq_pos.le (l2NormSq_nonneg u))
            _ = (q : ℝ) * l2NormSq u := one_mul _
        linarith
      rw [hvMv]
      calc dotProduct u (C.mulVec u) ≤ 1 + (q : ℝ) * l2NormSq u := huCu
        _ ≤ 1 + (q : ℝ) * (1 / ε ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hu_norm_le hq_pos.le]
        _ = 1 + (q : ℝ) / ε ^ 2 := by ring
    have hM_det : M.det = C.det / B.det := by
      have h1 : M.det = Ssqrt.det * C.det * Ssqrt.det := by simp [M, Matrix.det_mul]
      have h2 : Ssqrt.det * Ssqrt.det = B⁻¹.det := by rw [← Matrix.det_mul, hS_sq]
      rw [h1, mul_right_comm, h2, det_nonsing_inv_real, div_eq_mul_inv, mul_comm]
    have hlogM : Real.log M.det = obj α - Real.log B.det := by
      dsimp only [obj]
      rw [hM_det, Real.log_div hC_pd.det_pos.ne' hB_pd.det_pos.ne']
    rw [← hlogM, show M.det = ∏ i : Fin q, hM_pd.isHermitian.eigenvalues i by
      simpa using hM_pd.isHermitian.det_eq_prod_eigenvalues]
    rw [Real.log_prod fun i _ => (hM_pd.eigenvalues_pos i).ne']
    calc ∑ i : Fin q, Real.log (hM_pd.isHermitian.eigenvalues i)
        ≤ ∑ _i : Fin q, D₀ :=
          Finset.sum_le_sum fun i _ => Real.log_le_log (hM_pd.eigenvalues_pos i) (heig_le i)
      _ = (q : ℝ) * D₀ := by simp [D₀]
  -- Step 2: Single trimming step lemma!
  -- At an optimum `α` on `S`, if `j₀ ∈ S` has leverage `l_{j₀} > 2 q`, then:
  -- (a) `α j₀ = ρ` (and in particular `ρ < 1`, i.e., `P < n₀`);
  -- (b) any optimum `α'` on `S.erase j₀` has `obj α' ≤ obj α - q * ρ`!
  have htrim_step : ∀ (S : Finset (Fin n₀)) (α : Fin n₀ → ℝ),
      α ∈ Feas S → (∀ β ∈ Feas S, obj β ≤ obj α) →
      ∀ j₀ ∈ S,
        let C := designCov B X α
        let lev : Fin n₀ → ℝ := fun j => dotProduct (X j) (C⁻¹.mulVec (X j))
        2 * (q : ℝ) < lev j₀ →
        α j₀ = ρ ∧ ρ < 1 ∧ ∀ β ∈ Feas (S.erase j₀), obj β ≤ obj α - (q : ℝ) * ρ := by
    intro S α hα hα_max j₀ hj₀S C lev hlev_gt
    have hC_pd : C.PosDef := designCov_posDef hB_pd X (fun j => (hα.1.1 j).1)
    have hCinv_pd : C⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hC_pd
    have hlev_nn : ∀ j, 0 ≤ lev j := fun j => by
      simpa [lev] using hCinv_pd.posSemidef.dotProduct_mulVec_nonneg (X j)
    -- `∑_{j ∈ S} α_j l_j = tr(I - C⁻¹ B) ≤ q`!
    have hsum_lev : ∑ j ∈ S, α j * lev j ≤ (q : ℝ) := by
      have h1 : ∑ j : Fin n₀, α j * lev j = (C⁻¹ * (C - B)).trace := by
        have hCB : C - B = ∑ j : Fin n₀, α j • Matrix.vecMulVec (X j) (X j) := by
          simp [C, designCov]
        rw [hCB, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]
      have h2 : (C⁻¹ * (C - B)).trace = (q : ℝ) - (C⁻¹ * B).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub,
          Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne')]
        simp [Matrix.trace]
      have h3 : 0 ≤ (C⁻¹ * B).trace := by
        let Ssqrt := CFC.sqrt C⁻¹
        obtain ⟨hS_sq, _, hS_herm, _, _, _⟩ := posDef_sqrt_inv_props hC_pd
        have hM : (Ssqrt * B * Ssqrt).PosSemidef := by
          have : Ssqrtᴴ * B * Ssqrt = Ssqrt * B * Ssqrt := by rw [hS_herm.eq]
          rw [← this]; exact hB_pd.posSemidef.conjTranspose_mul_mul_same Ssqrt
        have htr : (C⁻¹ * B).trace = (Ssqrt * B * Ssqrt).trace := by
          calc (C⁻¹ * B).trace = ((Ssqrt * Ssqrt) * B).trace := by rw [hS_sq]
            _ = (Ssqrt * (Ssqrt * B)).trace := by rw [Matrix.mul_assoc]
            _ = ((Ssqrt * B) * Ssqrt).trace := Matrix.trace_mul_comm _ _
        rw [htr]; exact hM.trace_nonneg
      have hsub : ∑ j ∈ S, α j * lev j = ∑ j : Fin n₀, α j * lev j :=
        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by rw [hα.2 j hj, zero_mul]
      linarith
    -- First-order optimality helper:
    -- (i) If `∑ α < 1`, then EVERY `j ∈ S` with `α j < ρ` has `lev j = 0`!
    have hunsat_lt1 : ∑ j : Fin n₀, α j < 1 → ∀ j ∈ S, α j < ρ → lev j = 0 := by
      intro hlt1 j hjS hltρ
      by_contra hne
      have hpos : 0 < lev j := lt_of_le_of_ne (hlev_nn j) (Ne.symm hne)
      let H : Matrix (Fin q) (Fin q) ℝ := Matrix.vecMulVec (X j) (X j)
      have hH_herm : H.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star (X j)).isHermitian
      have htr_pos : 0 < (C⁻¹ * H).trace := by rw [trace_mul_vecMulVec]; exact hpos
      obtain ⟨t₀, ht₀, hinc⟩ := log_det_add_gt_of_trace_pos hC_pd hH_herm htr_pos
      let t : ℝ := min t₀ (min (ρ - α j) (1 - ∑ k : Fin n₀, α k))
      have ht_pos : 0 < t := lt_min ht₀ (lt_min (by linarith) (by linarith))
      let β : Fin n₀ → ℝ := Function.update α j (α j + t)
      have hβ_feas : β ∈ Feas S := by
        refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
        · by_cases hkj : k = j
          · subst hkj; simp only [β, Function.update_self]
            have hleρ : t ≤ ρ - α k := (min_le_right _ _).trans (min_le_left _ _)
            exact ⟨by linarith [(hα.1.1 k).1], by linarith⟩
          · simp only [β, Function.update_of_ne hkj]; exact hα.1.1 k
        · have hsumβ : ∑ k : Fin n₀, β k = (∑ k : Fin n₀, α k) + t := by
            dsimp only [β]
            rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.erase_eq]
            have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
            linarith
          have hle1 : t ≤ 1 - ∑ k : Fin n₀, α k := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        · have hkj : k ≠ j := fun h => hk (h ▸ hjS)
          simp only [β, Function.update_of_ne hkj]; exact hα.2 k hk
      have hcovβ : designCov B X β = C + t • H := by
        have hsum_eq : (∑ k : Fin n₀, β k • Matrix.vecMulVec (X k) (X k)) =
            (∑ k : Fin n₀, α k • Matrix.vecMulVec (X k) (X k)) + t • H := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun k => β k • Matrix.vecMulVec (X k) (X k)) (Finset.mem_univ j)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun k => α k • Matrix.vecMulVec (X k) (X k)) (Finset.mem_univ j)
          have herase : ∑ k ∈ Finset.univ.erase j, β k • Matrix.vecMulVec (X k) (X k) =
              ∑ k ∈ Finset.univ.erase j, α k • Matrix.vecMulVec (X k) (X k) :=
            Finset.sum_congr rfl fun k hk => by
              simp only [β, Function.update_of_ne (Finset.mem_erase.mp hk).1]
          have hbj : β j = α j + t := Function.update_self j (α j + t) α
          rw [← h1, ← h2, herase, hbj, add_smul]
          dsimp only [H]; abel
        show B + (∑ k : Fin n₀, β k • Matrix.vecMulVec (X k) (X k)) =
            (B + ∑ k : Fin n₀, α k • Matrix.vecMulVec (X k) (X k)) + t • H
        rw [hsum_eq]; dsimp only [B]; abel
      have hgt := (hinc t ht_pos (min_le_left _ _)).2
      rw [← hcovβ] at hgt
      linarith [hα_max β hβ_feas]
    -- (ii) For ANY `j ∈ S` with `α j < ρ` and ANY `k ∈ S` with `0 < α k`, `lev j ≤ lev k`!
    have htransfer : ∀ j ∈ S, α j < ρ → ∀ k ∈ S, 0 < α k → lev j ≤ lev k := by
      intro j hjS hltρ k hkS hposk
      by_contra hgt
      push Not at hgt
      have hjk : j ≠ k := fun h => by subst h; linarith
      let H : Matrix (Fin q) (Fin q) ℝ :=
        Matrix.vecMulVec (X j) (X j) - Matrix.vecMulVec (X k) (X k)
      have hH_herm : H.IsHermitian :=
        (Matrix.posSemidef_vecMulVec_self_star (X j)).isHermitian.sub
          (Matrix.posSemidef_vecMulVec_self_star (X k)).isHermitian
      have htr_pos : 0 < (C⁻¹ * H).trace := by
        dsimp only [H]
        rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_vecMulVec, trace_mul_vecMulVec]
        linarith
      obtain ⟨t₀, ht₀, hinc⟩ := log_det_add_gt_of_trace_pos hC_pd hH_herm htr_pos
      let t : ℝ := min t₀ (min (ρ - α j) (α k))
      have ht_pos : 0 < t := lt_min ht₀ (lt_min (by linarith) hposk)
      let β : Fin n₀ → ℝ := Function.update (Function.update α j (α j + t)) k (α k - t)
      have hβ_feas : β ∈ Feas S := by
        refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
        · by_cases hik : i = k
          · subst hik; simp only [β, Function.update_self]
            have hlet : t ≤ α i := (min_le_right _ _).trans (min_le_right _ _)
            exact ⟨by linarith, by linarith [(hα.1.1 i).2]⟩
          · simp only [β, Function.update_of_ne hik]
            by_cases hij : i = j
            · subst hij; simp only [Function.update_self]
              have hlet : t ≤ ρ - α i := (min_le_right _ _).trans (min_le_left _ _)
              exact ⟨by linarith [(hα.1.1 i).1], by linarith⟩
            · simp only [Function.update_of_ne hij]; exact hα.1.1 i
        · have hsumβ : ∑ i : Fin n₀, β i = ∑ i : Fin n₀, α i := by
            dsimp only [β]
            rw [Finset.sum_update_of_mem (Finset.mem_univ k), ← Finset.erase_eq]
            have h1 := Finset.add_sum_erase Finset.univ
              (Function.update α j (α j + t)) (Finset.mem_univ k)
            have h2 := Finset.sum_update_of_mem (Finset.mem_univ j) α (α j + t)
            rw [← Finset.erase_eq] at h2
            have h3 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
            have hk_val : Function.update α j (α j + t) k = α k :=
              Function.update_of_ne hjk.symm _ _
            linarith
          rw [hsumβ]; exact hα.1.2
        · have hik : i ≠ k := fun h => hi (h ▸ hkS)
          have hij : i ≠ j := fun h => hi (h ▸ hjS)
          simp only [β, Function.update_of_ne hik, Function.update_of_ne hij]; exact hα.2 i hi
      have hcovβ : designCov B X β = C + t • H := by
        have hdiff : (∑ i : Fin n₀, β i • Matrix.vecMulVec (X i) (X i)) -
            (∑ i : Fin n₀, α i • Matrix.vecMulVec (X i) (X i)) = t • H := by
          rw [← Finset.sum_sub_distrib]
          have hpair : ∑ i : Fin n₀,
              (β i • Matrix.vecMulVec (X i) (X i) - α i • Matrix.vecMulVec (X i) (X i)) =
              ∑ i ∈ ({j, k} : Finset (Fin n₀)),
                (β i • Matrix.vecMulVec (X i) (X i) - α i • Matrix.vecMulVec (X i) (X i)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [β, Function.update_of_ne hi.2, Function.update_of_ne hi.1]
          rw [hpair, Finset.sum_pair hjk]
          simp only [β, H, Function.update_self, Function.update_of_ne hjk, add_smul, sub_smul,
            smul_sub]
          abel
        have hsum_eq : (∑ i : Fin n₀, β i • Matrix.vecMulVec (X i) (X i)) =
            (∑ i : Fin n₀, α i • Matrix.vecMulVec (X i) (X i)) + t • H :=
          eq_add_of_sub_eq' hdiff
        show B + (∑ i : Fin n₀, β i • Matrix.vecMulVec (X i) (X i)) =
            (B + ∑ i : Fin n₀, α i • Matrix.vecMulVec (X i) (X i)) + t • H
        rw [hsum_eq]; dsimp only [B]; abel
      have hgt := (hinc t ht_pos (min_le_left _ _)).2
      rw [← hcovβ] at hgt
      linarith [hα_max β hβ_feas]
    -- Deduce `α j₀ = ρ`: if `α j₀ < ρ`, then either `∑ α < 1` (forcing `lev j₀ = 0`, contradiction!)
    -- or `∑ α = 1`, in which case there exists `k ∈ S` with `α k > 0` and `lev k ≤ q` (since
    -- `∑ α_k lev_k ≤ q = q ∑ α_k`), forcing `lev j₀ ≤ lev k ≤ q < 2q`, contradiction!
    have hαj₀_eq : α j₀ = ρ := by
      by_contra hne
      have hltρ : α j₀ < ρ := lt_of_le_of_ne (hα.1.1 j₀).2 hne
      by_cases hsum1 : ∑ j : Fin n₀, α j < 1
      · have := hunsat_lt1 hsum1 j₀ hj₀S hltρ; linarith
      · have hsum_eq1 : ∑ j ∈ S, α j = 1 := by
          have heq : ∑ j ∈ S, α j = ∑ j : Fin n₀, α j :=
            Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hα.2 j hj
          linarith [hα.1.2]
        have hex_k : ∃ k ∈ S, 0 < α k ∧ lev k ≤ (q : ℝ) := by
          by_contra hall
          push Not at hall
          have hstrict : ∑ k ∈ S, α k * (q : ℝ) < ∑ k ∈ S, α k * lev k := by
            have hne_pos : ∃ k ∈ S, 0 < α k := by
              by_contra h0; push Not at h0
              have hz : ∑ k ∈ S, α k = 0 :=
                Finset.sum_eq_zero fun k hk => le_antisymm (h0 k hk) (hα.1.1 k).1
              linarith
            obtain ⟨k₀, hk₀S, hk₀pos⟩ := hne_pos
            refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k₀, hk₀S, ?_⟩
            · by_cases hpos : 0 < α k
              · exact mul_le_mul_of_nonneg_left (hall k hk hpos).le (hα.1.1 k).1
              · have hz : α k = 0 := le_antisymm (le_of_not_gt hpos) (hα.1.1 k).1
                rw [hz, zero_mul, zero_mul]
            · exact mul_lt_mul_of_pos_left (hall k₀ hk₀S hk₀pos) hk₀pos
          rw [← Finset.sum_mul, hsum_eq1, one_mul] at hstrict
          linarith
        obtain ⟨k, hkS, hkpos, hkle⟩ := hex_k
        have := htransfer j₀ hj₀S hltρ k hkS hkpos
        linarith
    have hρ_lt1 : ρ < 1 := by
      by_contra hge
      have hρ1 : ρ = 1 := le_antisymm hρ_le1 (le_of_not_gt hge)
      have hterm : ρ * lev j₀ ≤ ∑ j ∈ S, α j * lev j := by
        rw [← hαj₀_eq]
        exact Finset.single_le_sum (fun j _ => mul_nonneg (hα.1.1 j).1 (hlev_nn j)) hj₀S
      rw [hρ1, one_mul] at hterm
      linarith
    -- Now prove the drop `obj β ≤ obj α - q * ρ` for EVERY `β ∈ Feas (S.erase j₀)`!
    refine ⟨hαj₀_eq, hρ_lt1, fun β hβ => ?_⟩
    have hβ_S : β ∈ Feas S := ⟨hβ.1, fun j hj => hβ.2 j (fun h => hj (Finset.mem_erase.mp h).2)⟩
    have hβj₀ : β j₀ = 0 := hβ.2 j₀ (Finset.notMem_erase j₀ S)
    let Cβ := designCov B X β
    have hCβ_pd : Cβ.PosDef := designCov_posDef hB_pd X (fun j => (hβ.1.1 j).1)
    have htan : obj β - obj α ≤ ∑ j ∈ S, (β j - α j) * lev j := by
      have h1 := log_det_sub_le_trace hC_pd hCβ_pd
      have hdiff : Cβ - C = ∑ j : Fin n₀, (β j - α j) • Matrix.vecMulVec (X j) (X j) := by
        dsimp only [Cβ, C, designCov]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
      have htr : (C⁻¹ * (Cβ - C)).trace = ∑ j ∈ S, (β j - α j) * lev j := by
        rw [hdiff, Matrix.mul_sum, Matrix.trace_sum]
        symm
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).trans ?_
        · rw [hβ_S.2 j hj, hα.2 j hj, sub_self, zero_mul]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]
      simpa [obj, Cβ, C, htr] using h1
    -- Choose comparison level `L ≤ q`: `0` if `∑ α < 1`, or `min_{k ∈ S, α k > 0} lev k` if `∑ α = 1`!
    have hex_L : ∃ L : ℝ, 0 ≤ L ∧ L ≤ (q : ℝ) ∧
        (∀ j ∈ S, β j > α j → lev j ≤ L) ∧
        (∀ j ∈ S, β j < α j → L ≤ lev j) ∧
        L * (∑ j ∈ S, (β j - α j)) ≤ 0 := by
      by_cases hsum1 : ∑ j : Fin n₀, α j < 1
      · refine ⟨0, le_rfl, hq_pos.le, fun j hjS hgt => ?_, fun j _ _ => hlev_nn j, by simp⟩
        have hltρ : α j < ρ := lt_of_lt_of_le hgt (hβ.1.1 j).2
        rw [hunsat_lt1 hsum1 j hjS hltρ]
      · have hsum_eq1 : ∑ j ∈ S, α j = 1 := by
          have heq : ∑ j ∈ S, α j = ∑ j : Fin n₀, α j :=
            Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hα.2 j hj
          linarith [hα.1.2]
        let Spos := S.filter (fun k => 0 < α k)
        have hSpos_ne : Spos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, by linarith⟩⟩
        obtain ⟨kmin, hkmin_mem, hkmin⟩ := Spos.exists_min_image lev hSpos_ne
        let L := lev kmin
        have hkminS : kmin ∈ S := (Finset.mem_filter.mp hkmin_mem).1
        have hkmin_pos : 0 < α kmin := (Finset.mem_filter.mp hkmin_mem).2
        have hL_le_q : L ≤ (q : ℝ) := by
          have h1 : L * ∑ k ∈ S, α k ≤ ∑ k ∈ S, α k * lev k := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            by_cases hpos : 0 < α k
            · have := hkmin k (Finset.mem_filter.mpr ⟨hk, hpos⟩)
              nlinarith
            · have hz : α k = 0 := le_antisymm (le_of_not_gt hpos) (hα.1.1 k).1
              rw [hz]; ring_nf; exact le_rfl
          rw [hsum_eq1, mul_one] at h1
          linarith
        refine ⟨L, hlev_nn kmin, hL_le_q, fun j hjS hgt => ?_, fun j hjS hlt => ?_, ?_⟩
        · exact htransfer j hjS (lt_of_lt_of_le hgt (hβ.1.1 j).2) kmin hkminS hkmin_pos
        · exact hkmin j (Finset.mem_filter.mpr ⟨hjS, lt_of_le_of_lt (hβ.1.1 j).1 hlt⟩)
        · have hβ_sum : ∑ j ∈ S, β j ≤ 1 := by
            have : ∑ j ∈ S, β j = ∑ j : Fin n₀, β j :=
              Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hβ_S.2 j hj
            rw [this]; exact hβ.1.2
          rw [Finset.sum_sub_distrib, hsum_eq1]
          exact mul_nonpos_of_nonneg_of_nonpos (hlev_nn kmin) (by linarith)
    obtain ⟨L, _, hL_le_q, hL_inc, hL_dec, hL_tot⟩ := hex_L
    have hbound : ∑ j ∈ S, (β j - α j) * (lev j - L) ≤ -(q : ℝ) * ρ := by
      have hterm_le : ∀ j ∈ S, (β j - α j) * (lev j - L) ≤ if j = j₀ then -(q : ℝ) * ρ else 0 := by
        intro j hjS
        by_cases hj : j = j₀
        · subst hj; rw [ite_eq_left rfl, hβj₀, hαj₀_eq]
          nlinarith
        · rw [ite_eq_right hj]
          rcases lt_trichotomy (β j) (α j) with hlt | heq | hgt
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hL_dec j hjS hlt])
          · rw [heq, sub_self, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hL_inc j hjS hgt])
      calc ∑ j ∈ S, (β j - α j) * (lev j - L)
          ≤ ∑ j ∈ S, (if j = j₀ then -(q : ℝ) * ρ else 0) := Finset.sum_le_sum hterm_le
        _ = -(q : ℝ) * ρ := by simp [hj₀S]
    have hsplit : ∑ j ∈ S, (β j - α j) * lev j =
        (∑ j ∈ S, (β j - α j) * (lev j - L)) + L * ∑ j ∈ S, (β j - α j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 3: Strong induction on `S.card` to find `keep` with all leverages `≤ 2 q` and
  -- `obj α_keep ≤ obj α_univ - |univ \ keep| * q * ρ`!
  have htrim_loop : ∀ (k : ℕ) (S : Finset (Fin n₀)), S.card = k →
      ∃ (keep : Finset (Fin n₀)) (α : Fin n₀ → ℝ),
        keep ⊆ S ∧ α ∈ Feas keep ∧
        (∀ j ∈ keep, dotProduct (X j) ((designCov B X α)⁻¹.mulVec (X j)) ≤ 2 * (q : ℝ)) ∧
        (∀ β ∈ Feas S, obj α + ((S \ keep).card : ℝ) * ((q : ℝ) * ρ) ≤
          obj (Classical.choose (hex_opt S))) ∧
        (S = keep ∨ ρ < 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hScard
      let αS := Classical.choose (hex_opt S)
      have hαS_feas : αS ∈ Feas S := (Classical.choose_spec (hex_opt S)).1
      have hαS_max : ∀ β ∈ Feas S, obj β ≤ obj αS := (Classical.choose_spec (hex_opt S)).2
      by_cases hex : ∃ j₀ ∈ S, 2 * (q : ℝ) < dotProduct (X j₀) ((designCov B X αS)⁻¹.mulVec (X j₀))
      · obtain ⟨j₀, hj₀S, hlev_gt⟩ := hex
        obtain ⟨_, hρ_lt1, hdrop⟩ := htrim_step S αS hαS_feas hαS_max j₀ hj₀S hlev_gt
        have hcard' : (S.erase j₀).card < k := by
          rw [← hScard]; exact Finset.card_erase_lt_of_mem hj₀S
        obtain ⟨keep, α, hsub, hα_feas, hlev_le, hdrop_rec, _⟩ :=
          ih (S.erase j₀).card hcard' (S.erase j₀) rfl
        have hsubS : keep ⊆ S := hsub.trans (Finset.erase_subset j₀ S)
        have hcard_diff : (S \ keep).card = ((S.erase j₀) \ keep).card + 1 := by
          have hj₀_not : j₀ ∉ keep := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          have heq : S \ keep = insert j₀ ((S.erase j₀) \ keep) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            by_cases h : x = j₀
            · subst h; simp [hj₀S, hj₀_not]
            · simp [h]
          rw [heq, Finset.card_insert_of_notMem (by simp)]
        have hα_er := hdrop_rec (Classical.choose (hex_opt (S.erase j₀)))
          (Classical.choose_spec (hex_opt (S.erase j₀))).1
        have hα_er2 := hdrop (Classical.choose (hex_opt (S.erase j₀)))
          (Classical.choose_spec (hex_opt (S.erase j₀))).1
        refine ⟨keep, α, hsubS, hα_feas, hlev_le, fun _ _ => ?_, Or.inr hρ_lt1⟩
        rw [hcard_diff, Nat.cast_add, Nat.cast_one]
        linarith
      · push Not at hex
        refine ⟨S, αS, Finset.Subset.refl S, hαS_feas, hex, fun _ _ => by simp [αS], Or.inl rfl⟩
  obtain ⟨keep, α, _, hα_feas, hlev_le, hdrop_all, hρ_case⟩ := htrim_loop n₀ Finset.univ (by simp)
  -- Verify trim count bound `|univ \ keep| ≤ n₀ D₀ / P` and `n₀ ≤ P → keep = univ`!
  have hkeep_eq_of_le : (n₀ : ℝ) ≤ P → keep = Finset.univ := fun hle => by
    have hρ1 : ρ = 1 := min_eq_left (by rw [le_div_iff₀ hn₀_pos]; linarith)
    rcases hρ_case with heq | hlt
    · exact heq.symm
    · linarith
  have htrim_card : ((Finset.univ \ keep).card : ℝ) ≤ (n₀ : ℝ) * D₀ / P := by
    by_cases hle : (n₀ : ℝ) ≤ P
    · rw [hkeep_eq_of_le hle, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hle
      have hρ_eq : ρ = P / (n₀ : ℝ) := min_eq_right (by rw [div_le_one hn₀_pos]; linarith)
      have hB_le_α : Real.log B.det ≤ obj α := by
        have hC_pd := designCov_posDef hB_pd X (fun j => (hα_feas.1.1 j).1)
        have htan := log_det_sub_le_trace hC_pd hB_pd
        have hneg : (designCov B X α)⁻¹ * (B - designCov B X α) =
            -((designCov B X α)⁻¹ * ∑ j : Fin n₀, α j • Matrix.vecMulVec (X j) (X j)) := by
          dsimp only [designCov]; rw [sub_add_cancel_left, Matrix.mul_neg]
        have htr_nonpos : ((designCov B X α)⁻¹ * (B - designCov B X α)).trace ≤ 0 := by
          rw [hneg, Matrix.trace_neg, neg_nonpos, Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_nonneg fun j _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]
          exact mul_nonneg (hα_feas.1.1 j).1
            ((Matrix.posDef_inv_iff.mpr hC_pd).posSemidef.dotProduct_mulVec_nonneg (X j))
        dsimp only [obj]; linarith
      have h1 := hdrop_all 0 ⟨⟨fun _ => ⟨le_rfl, hρ_pos.le⟩, by simp⟩, fun _ _ => rfl⟩
      have h2 := hopt_upper (Classical.choose (hex_opt Finset.univ))
        (Classical.choose_spec (hex_opt Finset.univ)).1.1
      have hmul : ((Finset.univ \ keep).card : ℝ) * ((q : ℝ) * ρ) ≤ (q : ℝ) * D₀ := by linarith
      rw [hρ_eq] at hmul
      rw [le_div_iff₀ hP_pos]
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      have hn₀_ne : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
      have h3 : ((Finset.univ \ keep).card : ℝ) * P / (n₀ : ℝ) ≤ D₀ := by
        have : ((Finset.univ \ keep).card : ℝ) * (P / (n₀ : ℝ)) ≤ D₀ := by nlinarith
        simpa [mul_div_assoc] using this
      rw [div_le_iff₀ hn₀_pos] at h3
      linarith
  exact ⟨keep, α, hα_feas.1, hα_feas.2, hlev_le, htrim_card, hkeep_eq_of_le⟩

/-- Single-step capped D-optimal trimming + spectral SVD extraction (Sections 6.1–6.2):
given `B = ε^2 I + T^2 Y_+ Y_+^T`, `q ≥ 2`, `0 < ε ≤ 1`, `T ≥ 2`, `P ≥ 4(1 + D₀)`, and `n₀ ≥ 1`
columns `X : Fin n₀ → Fin q → ℝ` of Euclidean length `≤ √q`, produces a retained subset
`keep ⊆ Finset.univ` (`trim = univ \ keep` of size `≤ n₀ D₀ / P`, empty if `n₀ ≤ P`), rank `r`,
and matrices `R, Z_diag, Z_later, E_mat` satisfying ALL algebraic, norm, operator, and determinant
estimates of Sections 6.1–6.2! -/
theorem extract_one_group {q k_prev n₀ : ℕ} (hq : 2 ≤ q) (hn₀ : 1 ≤ n₀)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (Yplus : Matrix (Fin q) (Fin k_prev) ℝ)
    (X : Fin n₀ → Fin q → ℝ) (hX : ∀ j : Fin n₀, l2NormSq (X j) ≤ (q : ℝ)) :
    let B : Matrix (Fin q) (Fin q) ℝ :=
      (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ)
    let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
    let ρ : ℝ := min 1 (P / (n₀ : ℝ))
    ∃ (keep : Finset (Fin n₀)) (r : ℕ)
      (R : Fin n₀ → Fin r → ℝ)
      (Zdiag : Fin r → Fin n₀ → ℝ)
      (Zlater : Fin k_prev → Fin n₀ → ℝ)
      (Emat : Fin q → Fin n₀ → ℝ),
      (((Finset.univ \ keep).card : ℝ) ≤ (n₀ : ℝ) * D₀ / P) ∧
      ((n₀ : ℝ) ≤ P → keep = Finset.univ) ∧
      (∀ j ∉ keep, ∀ a : Fin r, R j a = 0) ∧
      let Ynew : Matrix (Fin q) (Fin r) ℝ := Matrix.of fun i a => ∑ j ∈ keep, X j i * R j a
      (∀ j ∈ keep, ∀ i : Fin q,
        X j i = (∑ a : Fin r, Ynew i a * Zdiag a j) +
                (∑ b : Fin k_prev, Yplus i b * Zlater b j) + Emat i j) ∧
      (∀ a b : Fin r, ∑ j ∈ keep, Zdiag a j * R j b = if a = b then 1 else 0) ∧
      (∀ b : Fin k_prev, ∀ a : Fin r, ∑ j ∈ keep, Zlater b j * R j a = 0) ∧
      (∀ i : Fin q, ∀ a : Fin r, ∑ j ∈ keep, Emat i j * R j a = 0) ∧
      (∀ j ∈ keep, l2NormSq (fun a => Zdiag a j) ≤ 4 * (q : ℝ)) ∧
      (∀ j ∈ keep,
        l2NormSq (fun b => Zlater b j) / T ^ 2 + l2NormSq (fun i => Emat i j) / ε ^ 2 ≤ 4 * (q : ℝ)) ∧
      (∀ u : Fin r → ℝ,
        (∑ j ∈ keep, |∑ a : Fin r, R j a * u a|) ≤ l2Norm u ∧
        (∀ j ∈ keep, |∑ a : Fin r, R j a * u a| ≤ 2 * Real.sqrt (q : ℝ) * ρ * l2Norm u) ∧
        (∑ j ∈ keep, (∑ a : Fin r, R j a * u a) ^ 2) ≤ ρ * l2NormSq u) ∧
      (∀ u : Fin r → ℝ, l2NormSq (Ynew.mulVec u) ≤ (q : ℝ) * l2NormSq u) ∧
      ((1 + T ^ 2) ^ r * B.det ≤ (B + (T ^ 2) • (Ynew * Ynewᵀ)).det) := by
  classical
  intro B D₀ ρ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hD₀_pos : 0 < D₀ := by
    have hpos : 0 < (q : ℝ) / ε ^ 2 := by positivity
    exact Real.log_pos (by linarith)
  have hP_pos : 0 < P := by linarith
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hP_pos hn₀_pos)
  have hB_pd : B.PosDef := by
    have h1 : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (sq_pos_of_pos hε0)
    have h2 : ((T ^ 2) • (Yplus * Yplusᵀ)).PosSemidef := by
      have : Yplus * Yplusᵀ = Yplus * Yplusᴴ := rfl
      rw [this]; exact (Matrix.posSemidef_self_mul_conjTranspose Yplus).smul (sq_nonneg T)
    exact h1.add_posSemidef h2
  obtain ⟨keep, α, hα_cap, hα_off, hlev_le, htrim_card, hkeep_eq_of_le⟩ :=
    extract_trim_phase hq hn₀ hε0 hε1 hT hP Yplus X hX
  have hα_feas : α ∈ CappedDesignSet n₀ ρ ∧ ∀ j ∉ keep, α j = 0 := ⟨hα_cap, hα_off⟩
  -- Step 4: Section 6.2 Spectral SVD Extraction on `keep`!
  let SB : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt B⁻¹
  obtain ⟨hSB_sq, _, hSB_herm, _, hSB_unit, hSBS⟩ := posDef_sqrt_inv_props hB_pd
  let SBinv : Matrix (Fin q) (Fin q) ℝ := SB⁻¹
  have hSBinv_herm : SBinv.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hSB_herm.eq]
  have hSB_mul_inv : SB * SBinv = 1 :=
    Matrix.mul_nonsing_inv SB (Matrix.isUnit_iff_isUnit_det SB |>.mp hSB_unit)
  have hSBinv_mul : SBinv * SB = 1 :=
    Matrix.nonsing_inv_mul SB (Matrix.isUnit_iff_isUnit_det SB |>.mp hSB_unit)
  have hSBinv_sq : SBinv * SBinv = B := by
    have h1 : B⁻¹ * (SBinv * SBinv) = 1 := by
      calc B⁻¹ * (SBinv * SBinv) = (SB * SB) * (SBinv * SBinv) := by rw [hSB_sq]
        _ = SB * (SB * SBinv) * SBinv := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hSB_mul_inv, Matrix.mul_one, hSB_mul_inv]
    have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne')
    calc SBinv * SBinv = 1 * (SBinv * SBinv) := (Matrix.one_mul _).symm
      _ = (B * B⁻¹) * (SBinv * SBinv) := by rw [hBB]
      _ = B * (B⁻¹ * (SBinv * SBinv)) := by simp [Matrix.mul_assoc]
      _ = B * 1 := by rw [h1]
      _ = B := Matrix.mul_one B
  -- Whitened columns `w_j = SB *ᵥ X j`, and symmetric PSD `K = ∑_{j ∈ keep} α_j w_j w_j^T`.
  let W : Fin n₀ → Fin q → ℝ := fun j => SB.mulVec (X j)
  let K : Matrix (Fin q) (Fin q) ℝ := ∑ j ∈ keep, α j • Matrix.vecMulVec (W j) (W j)
  have hK_psd : K.PosSemidef := posSemidef_finset_sum keep _ fun j _ =>
    (Matrix.posSemidef_vecMulVec_self_star (W j)).smul (hα_feas.1.1 j).1
  have hK_herm : K.IsHermitian := hK_psd.isHermitian
  let lam : Fin q → ℝ := hK_herm.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hK_psd.eigenvalues_nonneg i
  let Ufull : Matrix (Fin q) (Fin q) ℝ := hK_herm.eigenvectorUnitary
  have hU_mul : Ufull * Ufullᵀ = 1 ∧ Ufullᵀ * Ufull = 1 :=
    ⟨Matrix.mem_unitaryGroup_iff.mp hK_herm.eigenvectorUnitary.2,
     Matrix.mem_unitaryGroup_iff'.mp hK_herm.eigenvectorUnitary.2⟩
  have hK_spec : K = Ufull * Matrix.diagonal lam * Ufullᵀ := spectral_theorem_real hK_herm
  -- Key relation: `SB * designCov B X α * SB = 1 + K`!
  have hC_white : SB * designCov B X α * SB = 1 + K := by
    have hSBS : SB * B * SB = 1 := by
      rw [← hSBinv_sq]
      calc SB * (SBinv * SBinv) * SB = (SB * SBinv) * (SBinv * SB) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hSB_mul_inv, hSBinv_mul, Matrix.mul_one]
    have hsum_eq : SB * (∑ j : Fin n₀, α j • Matrix.vecMulVec (X j) (X j)) * SB = K := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hsub : ∑ j : Fin n₀, SB * (α j • Matrix.vecMulVec (X j) (X j)) * SB =
          ∑ j ∈ keep, SB * (α j • Matrix.vecMulVec (X j) (X j)) * SB := by
        symm
        exact Finset.sum_subset (Finset.subset_univ keep) fun j _ hj => by
          rw [hα_feas.2 j hj, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, W, Matrix.mulVec, dotProduct]
      have hSsym : ∀ c, SB c b = SB b c := fun c => by
        have h := congrFun (congrFun hSB_herm.eq b) c
        simpa [SB, Matrix.conjTranspose_apply] using h
      simp_rw [hSsym]
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    dsimp only [designCov]
    rw [Matrix.mul_add, Matrix.add_mul, hSBS, hsum_eq]
  -- Select eigenvalues `lam i ≥ 1` (singular values `σ = √lam ≥ 1`)!
  let topIdx : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => 1 ≤ lam i)
  let r : ℕ := topIdx.card
  let emb : Fin r ↪o Fin q := topIdx.orderEmbOfFin rfl
  have hlam_top : ∀ a : Fin r, 1 ≤ lam (emb a) := fun a =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem topIdx rfl a)).2
  let σval : Fin r → ℝ := fun a => Real.sqrt (lam (emb a))
  have hσ_ge1 : ∀ a : Fin r, 1 ≤ σval a := fun a => by
    dsimp only [σval]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlam_top a)
  have hσ_sq : ∀ a : Fin r, (σval a) ^ 2 = lam (emb a) := fun a =>
    Real.sq_sqrt (by linarith [hlam_top a])
  -- Define `u_a` = `emb a`-th column of `Ufull`, i.e., `uvec a i = Ufull i (emb a)`.
  let uvec : Fin r → Fin q → ℝ := fun a i => Ufull i (emb a)
  have huvec_orth : ∀ a b : Fin r, dotProduct (uvec a) (uvec b) = if a = b then 1 else 0 := by
    intro a b
    have h1 := congrFun (congrFun hU_mul.2 (emb a)) (emb b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
    have heq : (emb a = emb b) ↔ a = b := ⟨fun h => emb.injective h, fun h => h ▸ rfl⟩
    simpa [uvec, dotProduct, heq] using h1
  have hKu : ∀ a : Fin r, K.mulVec (uvec a) = lam (emb a) • uvec a := by
    intro a
    ext i
    rw [hK_spec]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    have hinner : ∀ c : Fin q, ∑ d : Fin q, Ufull d c * uvec a d = if c = emb a then 1 else 0 := by
      intro c
      have h1 := congrFun (congrFun hU_mul.2 c) (emb a)
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, uvec] using h1
    calc ∑ d : Fin q, (∑ c : Fin q, (∑ e : Fin q, Ufull i e * if e = c then lam e else 0) * Ufull d c) * uvec a d
        = ∑ c : Fin q, (Ufull i c * lam c) * (∑ d : Fin q, Ufull d c * uvec a d) := by
            have hsimp : ∀ c : Fin q,
                ∑ e : Fin q, Ufull i e * (if e = c then lam e else 0) = Ufull i c * lam c := fun c => by
              simp [mul_ite]
            simp_rw [hsimp, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
      _ = lam (emb a) * Ufull i (emb a) := by
            simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
  -- Now define `Zdiag`, `R`, `Ynew`, `Zlater`, `Emat` directly!
  -- `Zdiag a j = (σval a)⁻¹ * dotProduct (uvec a) (W j)`
  -- `R j a = if j ∈ keep then α j * Zdiag a j else 0`  (note: `R = Γ Z_{ii}^T = Γ^{1/2} V`!)
  let Zdiag : Fin r → Fin n₀ → ℝ := fun a j => (σval a)⁻¹ * dotProduct (uvec a) (W j)
  let R : Fin n₀ → Fin r → ℝ := fun j a => if j ∈ keep then α j * Zdiag a j else 0
  let Ynew : Matrix (Fin q) (Fin r) ℝ := Matrix.of fun i a => ∑ j ∈ keep, X j i * R j a
  -- Key identity: `SB *ᵥ (Ynew col a) = σval a • uvec a`, i.e., `Ynew col a = σval a • SBinv *ᵥ uvec a`!
  have hSBY : ∀ a : Fin r, SB.mulVec (fun i => Ynew i a) = σval a • uvec a := by
    intro a
    have h1 : SB.mulVec (fun i => Ynew i a) = (σval a)⁻¹ • K.mulVec (uvec a) := by
      ext i
      simp only [Ynew, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        R, Zdiag, K, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, W]
      have hinner : ∀ j ∈ keep, (if j ∈ keep then α j * ((σval a)⁻¹ * ∑ c, uvec a c *
          ∑ d, SB c d * X j d) else 0) = α j * ((σval a)⁻¹ * ∑ c, uvec a c * ∑ d, SB c d * X j d) :=
        fun j hj => ite_eq_left hj
      calc ∑ d : Fin q, SB i d * ∑ j ∈ keep, X j d *
              (if j ∈ keep then α j * ((σval a)⁻¹ * ∑ c, uvec a c * ∑ e, SB c e * X j e) else 0)
          = ∑ d : Fin q, ∑ j ∈ keep, SB i d * (X j d * (α j * ((σval a)⁻¹ *
              ∑ c, uvec a c * ∑ e, SB c e * X j e))) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
        _ = ∑ j ∈ keep, (σval a)⁻¹ * (α j * (∑ d, SB i d * X j d) *
              (∑ c, uvec a c * ∑ e, SB c e * X j e)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hfac : ∀ d : Fin q, SB i d * (X j d * (α j * ((σval a)⁻¹ *
                  ∑ c, uvec a c * ∑ e, SB c e * X j e))) =
                  (SB i d * X j d) * ((σval a)⁻¹ * α j *
                  ∑ c, uvec a c * ∑ e, SB c e * X j e) := fun d => by ring
              simp_rw [hfac, ← Finset.sum_mul]; ring
        _ = (σval a)⁻¹ * ∑ c : Fin q, (∑ j ∈ keep, α j * ((∑ d, SB i d * X j d) *
              (∑ e, SB c e * X j e))) * uvec a c := by
              rw [← Finset.mul_sum]
              congr 1
              have hL : ∑ j ∈ keep, α j * (∑ d, SB i d * X j d) * (∑ c, uvec a c * ∑ e, SB c e * X j e) =
                  ∑ j ∈ keep, ∑ c : Fin q, α j * (∑ d, SB i d * X j d) * (uvec a c * ∑ e, SB c e * X j e) :=
                Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
              have hR : ∑ c : Fin q, (∑ j ∈ keep, α j * ((∑ d, SB i d * X j d) * (∑ e, SB c e * X j e))) * uvec a c =
                  ∑ c : Fin q, ∑ j ∈ keep, α j * ((∑ d, SB i d * X j d) * (∑ e, SB c e * X j e)) * uvec a c :=
                Finset.sum_congr rfl fun c _ => Finset.sum_mul ..
              rw [hL, hR, Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
    rw [h1, hKu a, smul_smul]
    have hσ_pos : 0 < σval a := by linarith [hσ_ge1 a]
    have hcancel : (σval a)⁻¹ * lam (emb a) = σval a := by
      rw [← hσ_sq a]; field_simp
    rw [hcancel]
  -- Exact identity `Zdiag * R = I`!
  have hZR : ∀ a b : Fin r, ∑ j ∈ keep, Zdiag a j * R j b = if a = b then 1 else 0 := by
    intro a b
    have h1 : ∑ j ∈ keep, Zdiag a j * R j b =
        (σval a)⁻¹ * dotProduct (uvec a) (SB.mulVec (fun i => Ynew i b)) := by
      simp only [Ynew, Matrix.of_apply, Matrix.mulVec, dotProduct, Zdiag, W]
      have hL : ∑ j ∈ keep, (σval a)⁻¹ * (∑ c, uvec a c * ∑ d, SB c d * X j d) * R j b =
          ∑ j ∈ keep, ∑ c : Fin q, ∑ d : Fin q, (σval a)⁻¹ * uvec a c * SB c d * X j d * R j b := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
      have hR : (σval a)⁻¹ * ∑ c : Fin q, uvec a c * ∑ d : Fin q, SB c d * ∑ j ∈ keep, X j d * R j b =
          ∑ c : Fin q, ∑ d : Fin q, ∑ j ∈ keep, (σval a)⁻¹ * uvec a c * SB c d * X j d * R j b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    rw [h1, hSBY b, dotProduct_smul, smul_eq_mul, huvec_orth a b]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, mul_one, inv_mul_cancel₀ (by linarith [hσ_ge1 a])]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  -- Define remaining vector `rem j = X j - Ynew *ᵥ (Zdiag · j)`, and split via `B⁻¹`:
  -- `Zlater b j = T^2 * (Yplusᵀ * B⁻¹ * rem j) b`, `Emat i j = ε^2 * (B⁻¹ * rem j) i`!
  let rem : Fin n₀ → Fin q → ℝ := fun j i => X j i - ∑ a : Fin r, Ynew i a * Zdiag a j
  let Zlater : Fin k_prev → Fin n₀ → ℝ := fun b j =>
    T ^ 2 * (Yplusᵀ.mulVec (B⁻¹.mulVec (rem j))) b
  let Emat : Fin q → Fin n₀ → ℝ := fun i j =>
    ε ^ 2 * (B⁻¹.mulVec (rem j)) i
  -- Verify `rem * R = 0`!
  have hremR : ∀ i : Fin q, ∀ b : Fin r, ∑ j ∈ keep, rem j i * R j b = 0 := by
    intro i b
    simp only [rem, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ j ∈ keep, (∑ a : Fin r, Ynew i a * Zdiag a j) * R j b = Ynew i b := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ a : Fin r, ∑ j ∈ keep, Ynew i a * Zdiag a j * R j b =
          Ynew i a * (if a = b then 1 else 0) := fun a => by
        rw [← hZR a b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h2]; simp [Ynew]
  -- Verify `X = Ynew Zdiag + Yplus Zlater + Emat` (since `B * B⁻¹ = 1` and `B = ε^2 I + T^2 Yplus Yplusᵀ`)!
  have hfactor : ∀ j ∈ keep, ∀ i : Fin q,
      X j i = (∑ a : Fin r, Ynew i a * Zdiag a j) +
              (∑ b : Fin k_prev, Yplus i b * Zlater b j) + Emat i j := by
    intro j _ i
    have hBB : B.mulVec (B⁻¹.mulVec (rem j)) = rem j := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'),
        Matrix.one_mulVec]
    have hBBi := congrFun hBB i
    dsimp only [B] at hBBi
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Matrix.mulVec_mulVec] at hBBi
    have hZsum : ∑ b : Fin k_prev, Yplus i b * Zlater b j =
        T ^ 2 * (Yplus.mulVec (Yplusᵀ.mulVec (B⁻¹.mulVec (rem j)))) i := by
      dsimp only [Zlater]
      change _ = T ^ 2 * ∑ b : Fin k_prev, Yplus i b * (Yplusᵀ.mulVec (B⁻¹.mulVec (rem j))) b
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    dsimp only [Emat]
    have hremi : rem j i = X j i - ∑ a : Fin r, Ynew i a * Zdiag a j := rfl
    linarith
  -- Verify `Zlater * R = 0` and `Emat * R = 0` by linearity from `hremR`!
  have hBinv_remR : ∀ i : Fin q, ∀ a : Fin r, ∑ j ∈ keep, (B⁻¹.mulVec (rem j)) i * R j a = 0 := by
    intro i a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : ∑ j ∈ keep, B⁻¹ i c * rem j c * R j a = B⁻¹ i c * ∑ j ∈ keep, rem j c * R j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hremR c a, mul_zero]
  have hZR_later : ∀ b : Fin k_prev, ∀ a : Fin r, ∑ j ∈ keep, Zlater b j * R j a = 0 := by
    intro b a
    have hexp : ∀ j : Fin n₀, Zlater b j * R j a =
        ∑ c : Fin q, (T ^ 2 * Yplus c b) * ((B⁻¹.mulVec (rem j)) c * R j a) := fun j => by
      dsimp only [Zlater]
      change T ^ 2 * (∑ c : Fin q, Yplus c b * (B⁻¹.mulVec (rem j)) c) * R j a = _
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, hBinv_remR c a, mul_zero]
  have hER : ∀ i : Fin q, ∀ a : Fin r, ∑ j ∈ keep, Emat i j * R j a = 0 := by
    intro i a
    simp only [Emat]
    have : ∑ j ∈ keep, ε ^ 2 * (B⁻¹.mulVec (rem j)) i * R j a =
        ε ^ 2 * ∑ j ∈ keep, (B⁻¹.mulVec (rem j)) i * R j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hBinv_remR i a, mul_zero]
  -- Now verify column norm bounds (3) using the spectral expansion of `(1 + K)⁻¹`!
  -- For any `j ∈ keep`, `lev j = dotProduct (W j) ((1 + K)⁻¹.mulVec (W j)) ≤ 2 q`!
  have hwhite_lev : ∀ j ∈ keep,
      ∑ c : Fin q, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) ≤ 2 * (q : ℝ) := by
    intro j hj
    have hC_pd := designCov_posDef hB_pd X (fun k => (hα_feas.1.1 k).1)
    have h1K_spec : (1 : Matrix (Fin q) (Fin q) ℝ) + K =
        Ufull * Matrix.diagonal (fun c => 1 + lam c) * Ufullᵀ := by
      have hdiag : (1 : Matrix (Fin q) (Fin q) ℝ) + Matrix.diagonal lam =
          Matrix.diagonal (fun c => 1 + lam c) := by
        ext a b; by_cases h : a = b <;> simp [h]
      calc (1 : Matrix (Fin q) (Fin q) ℝ) + K
          = Ufull * 1 * Ufullᵀ + Ufull * Matrix.diagonal lam * Ufullᵀ := by
              rw [Matrix.mul_one, hU_mul.1, hK_spec]
        _ = Ufull * (1 + Matrix.diagonal lam) * Ufullᵀ := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = Ufull * Matrix.diagonal (fun c => 1 + lam c) * Ufullᵀ := by rw [hdiag]
    have h1K_inv : ((1 : Matrix (Fin q) (Fin q) ℝ) + K)⁻¹ =
        Ufull * Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ := by
      have hmul : (1 + K) * (Ufull * Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ) = 1 := by
        rw [h1K_spec]
        calc Ufull * Matrix.diagonal (fun c => 1 + lam c) * Ufullᵀ *
              (Ufull * Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ)
            = Ufull * Matrix.diagonal (fun c => 1 + lam c) * (Ufullᵀ * Ufull) *
              Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ := by simp [Matrix.mul_assoc]
          _ = Ufull * (Matrix.diagonal (fun c => 1 + lam c) *
              Matrix.diagonal (fun c => (1 + lam c)⁻¹)) * Ufullᵀ := by
              rw [hU_mul.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = Ufull * 1 * Ufullᵀ := by
              congr 2; ext a b; by_cases h : a = b
              · subst h
                have hne : 1 + lam a ≠ 0 := by linarith [hlam_nn a]
                simp [mul_inv_cancel₀ hne]
              · simp [h]
          _ = 1 := by rw [Matrix.mul_one, hU_mul.1]
      exact Matrix.inv_eq_right_inv hmul
    -- Relate `C⁻¹` to `SB * (1 + K)⁻¹ * SB`!
    have hCinv_eq : (designCov B X α)⁻¹ = SB * ((1 + K)⁻¹) * SB := by
      have hmul : designCov B X α * (SB * (1 + K)⁻¹ * SB) = 1 := by
        have hC_rec : designCov B X α = SBinv * (1 + K) * SBinv := by
          rw [← hC_white]
          calc designCov B X α = (SBinv * SB) * designCov B X α * (SB * SBinv) := by
                  rw [hSBinv_mul, hSB_mul_inv, Matrix.one_mul, Matrix.mul_one]
            _ = SBinv * (SB * designCov B X α * SB) * SBinv := by simp [Matrix.mul_assoc]
        have h1K_unit : IsUnit (1 + K).det := by
          rw [h1K_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
          have hUU : Ufull.det * Ufullᵀ.det = 1 := by
            rw [← Matrix.det_mul, hU_mul.1, Matrix.det_one]
          have hprod_pos : 0 < ∏ c : Fin q, (1 + lam c) :=
            Finset.prod_pos fun c _ => by linarith [hlam_nn c]
          have hdet_eq : Ufull.det * (∏ c, (1 + lam c)) * Ufullᵀ.det = ∏ c, (1 + lam c) := by
            calc Ufull.det * (∏ c, (1 + lam c)) * Ufullᵀ.det
                = (Ufull.det * Ufullᵀ.det) * ∏ c, (1 + lam c) := by ring
              _ = ∏ c, (1 + lam c) := by rw [hUU, one_mul]
          rw [hdet_eq]; exact isUnit_iff_ne_zero.mpr hprod_pos.ne'
        rw [hC_rec]
        calc SBinv * (1 + K) * SBinv * (SB * (1 + K)⁻¹ * SB)
            = SBinv * (1 + K) * (SBinv * SB) * (1 + K)⁻¹ * SB := by simp [Matrix.mul_assoc]
          _ = SBinv * ((1 + K) * (1 + K)⁻¹) * SB := by rw [hSBinv_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = SBinv * 1 * SB := by rw [Matrix.mul_nonsing_inv _ h1K_unit]
          _ = 1 := by rw [Matrix.mul_one, hSBinv_mul]
      exact Matrix.inv_eq_right_inv hmul
    have hquad : dotProduct (X j) ((designCov B X α)⁻¹.mulVec (X j)) =
        ∑ c : Fin q, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) := by
      rw [hCinv_eq, h1K_inv]
      have h1 : dotProduct (X j) ((SB * (Ufull * Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ) * SB).mulVec (X j)) =
          dotProduct (Ufullᵀ.mulVec (W j))
            ((Matrix.diagonal (fun c => (1 + lam c)⁻¹)).mulVec (Ufullᵀ.mulVec (W j))) := by
        rw [dotProduct_mulVec_sandwich hSB_herm]
        change dotProduct (W j) ((Ufull * Matrix.diagonal (fun c => (1 + lam c)⁻¹) * Ufullᵀ).mulVec (W j)) = _
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1]
      change ∑ c : Fin q, (Ufullᵀ.mulVec (W j)) c *
        ((Matrix.diagonal (fun c => (1 + lam c)⁻¹)).mulVec (Ufullᵀ.mulVec (W j))) c = _
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mulVec_diagonal]
      have hU : (Ufullᵀ.mulVec (W j)) c = dotProduct (fun i => Ufull i c) (W j) := rfl
      rw [hU]; ring
    rw [← hquad]
    exact hlev_le j hj
  -- Bound (3a): `l2NormSq (Zdiag · j) ≤ 4 q` (for `a : Fin r`, `1 / lam ≥ 1 / (2 (1 + lam))`? Even better:
  -- since `lam (emb a) ≥ 1`, `(1 + lam) / lam ≤ 2`, so `1 / lam ≤ 2 / (1 + lam)`!).
  have hZdiag_norm : ∀ j ∈ keep, l2NormSq (fun a => Zdiag a j) ≤ 4 * (q : ℝ) := by
    intro j hj
    unfold l2NormSq
    have hterm : ∀ a : Fin r, (Zdiag a j) ^ 2 ≤
        2 * ((dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 / (1 + lam (emb a))) := fun a => by
      dsimp only [Zdiag, uvec]
      rw [mul_pow, inv_pow, hσ_sq a]
      have hlam1 : 1 ≤ lam (emb a) := hlam_top a
      have hpos1 : 0 < lam (emb a) := by linarith
      have hpos2 : 0 < 1 + lam (emb a) := by linarith
      have hinv_le : (lam (emb a))⁻¹ ≤ 2 / (1 + lam (emb a)) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]; linarith
      calc (lam (emb a))⁻¹ * (dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2
          ≤ (2 / (1 + lam (emb a))) * (dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
        _ = 2 * ((dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 / (1 + lam (emb a))) := by ring
    calc ∑ a : Fin r, (Zdiag a j) ^ 2
        ≤ ∑ a : Fin r, 2 * ((dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 / (1 + lam (emb a))) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = 2 * ∑ a : Fin r, (dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 / (1 + lam (emb a)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ c : Fin q, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun c : Fin q => (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c))
            (Finset.subset_univ topIdx) (fun c _ _ => div_nonneg (sq_nonneg _) (by linarith [hlam_nn c]))
          have hbij : ∑ a : Fin r, (dotProduct (fun i => Ufull i (emb a)) (W j)) ^ 2 / (1 + lam (emb a)) =
              ∑ c ∈ topIdx, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) := by
            refine Finset.sum_bij (fun (a : Fin r) _ => emb a)
              (fun a _ => Finset.orderEmbOfFin_mem topIdx rfl a)
              (fun a₁ _ a₂ _ h => emb.injective h)
              (fun c hc => by
                have hmem : c ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hc
                rcases hmem with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩)
              (fun _ _ => rfl)
          rw [hbij]; exact hsub
      _ ≤ 2 * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left (hwhite_lev j hj) (by norm_num)
      _ = 4 * (q : ℝ) := by ring
  -- Bound (3b): `|Zlater_j|^2 / T^2 + |Emat_j|^2 / ε^2 = rem_j^T B⁻¹ rem_j ≤ 4 q`!
  have hZlater_E_norm : ∀ j ∈ keep,
      l2NormSq (fun b => Zlater b j) / T ^ 2 + l2NormSq (fun i => Emat i j) / ε ^ 2 ≤ 4 * (q : ℝ) := by
    intro j hj
    -- First check the exact quadratic identity `|Zlater|^2 / T^2 + |Emat|^2 / ε^2 = (SB *ᵥ rem j)^2`!
    have hquad_id : l2NormSq (fun b => Zlater b j) / T ^ 2 + l2NormSq (fun i => Emat i j) / ε ^ 2 =
        l2NormSq (SB.mulVec (rem j)) := by
      let v := B⁻¹.mulVec (rem j)
      have hv_T : l2NormSq (fun b => Zlater b j) / T ^ 2 =
          T ^ 2 * dotProduct v ((Yplus * Yplusᵀ).mulVec v) := by
        have hTne : T ^ 2 ≠ 0 := by positivity
        unfold l2NormSq
        have hsum_eq : ∑ b : Fin k_prev, (Zlater b j) ^ 2 = (T ^ 2) ^ 2 * ∑ b : Fin k_prev, (Yplusᵀ.mulVec v b) ^ 2 := by
          dsimp only [Zlater, v]; simp_rw [mul_pow, ← Finset.mul_sum]
        have hdot : ∑ b : Fin k_prev, (Yplusᵀ.mulVec v b) ^ 2 = dotProduct v ((Yplus * Yplusᵀ).mulVec v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          unfold dotProduct; exact Finset.sum_congr rfl fun _ _ => sq _
        rw [hsum_eq, hdot]; field_simp
      have hv_E : l2NormSq (fun i => Emat i j) / ε ^ 2 = ε ^ 2 * dotProduct v v := by
        have hεne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε0).ne'
        unfold l2NormSq
        have hsum_eq : ∑ i : Fin q, (Emat i j) ^ 2 = (ε ^ 2) ^ 2 * dotProduct v v := by
          dsimp only [Emat, v]; simp_rw [mul_pow, ← Finset.mul_sum]; congr 1
          unfold dotProduct; exact Finset.sum_congr rfl fun _ _ => sq _
        rw [hsum_eq]; field_simp
      have hsum_v : T ^ 2 * dotProduct v ((Yplus * Yplusᵀ).mulVec v) + ε ^ 2 * dotProduct v v =
          dotProduct v (B.mulVec v) := by
        dsimp only [B]
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_smul, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, smul_eq_mul]
        ring
      have hvBv : dotProduct v (B.mulVec v) = l2NormSq (SB.mulVec (rem j)) := by
        have hBv : B.mulVec v = rem j := by
          dsimp only [v]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'),
            Matrix.one_mulVec]
        rw [hBv]
        have h2 : dotProduct (B⁻¹.mulVec (rem j)) (rem j) = dotProduct (SB.mulVec (rem j)) (SB.mulVec (rem j)) := by
          rw [← hSB_sq, dotProduct_comm]
          have h3 := dotProduct_mulVec_sandwich (M := (1 : Matrix (Fin q) (Fin q) ℝ)) hSB_herm (rem j)
          simpa [Matrix.mul_one, Matrix.one_mulVec] using h3
        dsimp only [v]
        rw [h2]
        unfold dotProduct l2NormSq
        exact Finset.sum_congr rfl fun _ _ => (sq _).symm
      linarith
    rw [hquad_id]
    -- Now compute `SB *ᵥ rem j = W j - ∑_a ⟨uvec a, W j⟩ uvec a` (orthogonal projection onto `lam < 1`!)
    have hSBrem : SB.mulVec (rem j) = W j - ∑ a : Fin r, (dotProduct (uvec a) (W j)) • uvec a := by
      have hlin : rem j = X j - ∑ a : Fin r, Zdiag a j • (fun i => Ynew i a) := by
        ext i; simp only [rem, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_smul, hSBY a, smul_smul]
      dsimp only [Zdiag]
      have hcancel : (σval a)⁻¹ * dotProduct (uvec a) (W j) * σval a = dotProduct (uvec a) (W j) := by
        have hpos : σval a ≠ 0 := by linarith [hσ_ge1 a]
        field_simp
      rw [hcancel]
    -- Expand in the orthonormal basis `Ufull`: components in `topIdx` vanish, remaining have `lam < 1`,
    -- so `1 ≤ 2 / (1 + lam)`!
    have horth_norm : l2NormSq (SB.mulVec (rem j)) =
        ∑ c ∈ Finset.univ \ topIdx, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 := by
      -- For any vector `z`, `l2NormSq z = ∑ c, ⟨U_c, z⟩^2` since `Ufull * Ufullᵀ = 1`!
      have hparseval : ∀ z : Fin q → ℝ, l2NormSq z = ∑ c : Fin q, (dotProduct (fun i => Ufull i c) z) ^ 2 := by
        intro z
        have h1 : dotProduct (Ufullᵀ.mulVec z) (Ufullᵀ.mulVec z) = dotProduct z z := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            hU_mul.1, Matrix.one_mulVec]
        have h2 : l2NormSq z = dotProduct z z := by
          unfold l2NormSq dotProduct; exact Finset.sum_congr rfl fun _ _ => sq _
        rw [h2, ← h1]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun c _ => (sq _).symm
      rw [hparseval (SB.mulVec (rem j)), hSBrem]
      have hcomp : ∀ c : Fin q,
          dotProduct (fun i => Ufull i c) (W j - ∑ a : Fin r, (dotProduct (uvec a) (W j)) • uvec a) =
          if c ∈ topIdx then 0 else dotProduct (fun i => Ufull i c) (W j) := by
        intro c
        rw [dotProduct_sub, dotProduct_sum]
        have hterm : ∀ a : Fin r,
            dotProduct (fun i => Ufull i c) ((dotProduct (uvec a) (W j)) • uvec a) =
            if c = emb a then dotProduct (fun i => Ufull i c) (W j) else 0 := fun a => by
          rw [dotProduct_smul, smul_eq_mul]
          have horth_c : dotProduct (fun i => Ufull i c) (uvec a) = if c = emb a then 1 else 0 := by
            have h1 := congrFun (congrFun hU_mul.2 c) (emb a)
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, uvec, dotProduct] using h1
          rw [horth_c]
          by_cases hc : c = emb a
          · subst hc; simp [uvec]
          · simp [hc]
        simp_rw [hterm]
        by_cases hc : c ∈ topIdx
        · rw [ite_eq_left hc]
          have hmem : c ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hc
          rcases hmem with ⟨a₀, ha₀⟩
          have hsum_eq : ∑ a : Fin r, (if c = emb a then dotProduct (fun i => Ufull i c) (W j) else 0) =
              dotProduct (fun i => Ufull i c) (W j) := by
            have hpred : ∀ a : Fin r, (c = emb a) ↔ a = a₀ := fun a => by
              rw [← ha₀]; exact ⟨fun h => (emb.injective h).symm, fun h => h ▸ rfl⟩
            simp_rw [hpred]; simp
          rw [hsum_eq, sub_self]
        · rw [ite_eq_right hc]
          have hsum0 : ∑ a : Fin r, (if c = emb a then dotProduct (fun i => Ufull i c) (W j) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by
              have hne : c ≠ emb a := fun h => hc (h ▸ Finset.orderEmbOfFin_mem topIdx rfl a)
              simp [hne]
          rw [hsum0, sub_zero]
      simp_rw [hcomp]
      rw [← Finset.sum_sdiff (Finset.subset_univ topIdx)]
      have h1 : ∑ c ∈ topIdx, ((if c ∈ topIdx then (0 : ℝ) else dotProduct (fun i => Ufull i c) (W j)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun c hc => by simp [hc]
      have h2 : ∑ c ∈ Finset.univ \ topIdx,
          ((if c ∈ topIdx then (0 : ℝ) else dotProduct (fun i => Ufull i c) (W j)) ^ 2) =
          ∑ c ∈ Finset.univ \ topIdx, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 :=
        Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_sdiff.mp hc).2]
      rw [h1, h2, add_zero]
    rw [horth_norm]
    calc ∑ c ∈ Finset.univ \ topIdx, (dotProduct (fun i => Ufull i c) (W j)) ^ 2
        ≤ ∑ c ∈ Finset.univ \ topIdx, 2 * ((dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hlt1 : lam c < 1 := by
            have hnot : c ∉ topIdx := (Finset.mem_sdiff.mp hc).2
            simp only [topIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hpos : 0 < 1 + lam c := by linarith [hlam_nn c]
          rw [← mul_div_assoc, le_div_iff₀ hpos]
          nlinarith [sq_nonneg (dotProduct (fun i => Ufull i c) (W j))]
      _ = 2 * ∑ c ∈ Finset.univ \ topIdx, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ c : Fin q, (dotProduct (fun i => Ufull i c) (W j)) ^ 2 / (1 + lam c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => div_nonneg (sq_nonneg _) (by linarith [hlam_nn c]))
      _ ≤ 2 * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left (hwhite_lev j hj) (by norm_num)
      _ = 4 * (q : ℝ) := by ring
  -- Bound (4): Operator & entry bounds on `R`!
  -- Notice `V j a = √(α j) * Zdiag a j` has ORTHONORMAL columns: `∑_{j ∈ keep} V j a * V j b = δ_{ab}`!
  -- Indeed `∑_{j ∈ keep} α j * Zdiag a j * Zdiag b j = ∑_{j ∈ keep} Zdiag a j * R j b = δ_{ab}`!
  have hV_isom : ∀ u : Fin r → ℝ,
      ∑ j ∈ keep, α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2 = l2NormSq u := by
    intro u
    have hexp : ∀ j ∈ keep, α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, (u a * u b) * (Zdiag a j * R j b) := fun j hj => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by
        dsimp only [R]; rw [ite_eq_left hj]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hswap : ∑ a : Fin r, ∑ j ∈ keep, ∑ b : Fin r, (u a * u b) * (Zdiag a j * R j b) =
        ∑ a : Fin r, ∑ b : Fin r, (u a * u b) * ∑ j ∈ keep, Zdiag a j * R j b :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp only [hZR, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    unfold l2NormSq; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hR_bounds : ∀ u : Fin r → ℝ,
      (∑ j ∈ keep, |∑ a : Fin r, R j a * u a|) ≤ l2Norm u ∧
      (∀ j ∈ keep, |∑ a : Fin r, R j a * u a| ≤ 2 * Real.sqrt (q : ℝ) * ρ * l2Norm u) ∧
      (∑ j ∈ keep, (∑ a : Fin r, R j a * u a) ^ 2) ≤ ρ * l2NormSq u := by
    intro u
    have hRu_eq : ∀ j ∈ keep, ∑ a : Fin r, R j a * u a = α j * ∑ a : Fin r, Zdiag a j * u a :=
      fun j hj => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
          dsimp only [R]; rw [ite_eq_left hj]; ring
    refine ⟨?_, ?_, ?_⟩
    · -- `ℓ_1` norm bound via Cauchy-Schwarz on `√(α j)` and `√(α j) |∑ Zdiag a j u a|`.
      have hsq : (∑ j ∈ keep, |∑ a : Fin r, R j a * u a|) ^ 2 ≤ l2NormSq u := by
        have hrew : ∑ j ∈ keep, |∑ a : Fin r, R j a * u a| =
            ∑ j ∈ keep, Real.sqrt (α j) * (Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hRu_eq j hj, abs_mul, abs_of_nonneg (hα_feas.1.1 j).1, ← mul_assoc,
            Real.mul_self_sqrt (hα_feas.1.1 j).1]
        rw [hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq keep
          (fun j => Real.sqrt (α j))
          (fun j => Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|)
        have h1 : ∑ j ∈ keep, (Real.sqrt (α j)) ^ 2 ≤ 1 := by
          have heq : ∑ j ∈ keep, (Real.sqrt (α j)) ^ 2 = ∑ j ∈ keep, α j :=
            Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hα_feas.1.1 j).1
          rw [heq]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ keep)
            (fun j _ _ => (hα_feas.1.1 j).1)).trans hα_feas.1.2
        have h2 : ∑ j ∈ keep, (Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|) ^ 2 = l2NormSq u := by
          have heq : ∑ j ∈ keep, (Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|) ^ 2 =
              ∑ j ∈ keep, α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by
              rw [mul_pow, Real.sq_sqrt (hα_feas.1.1 j).1, sq_abs]
          rw [heq, hV_isom u]
        calc (∑ j ∈ keep, Real.sqrt (α j) * (Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|)) ^ 2
            ≤ (∑ j ∈ keep, (Real.sqrt (α j)) ^ 2) *
              (∑ j ∈ keep, (Real.sqrt (α j) * |∑ a : Fin r, Zdiag a j * u a|) ^ 2) := hcs
          _ ≤ 1 * l2NormSq u := by rw [h2]; exact mul_le_mul_of_nonneg_right h1 (l2NormSq_nonneg u)
          _ = l2NormSq u := one_mul _
      have hnn : 0 ≤ ∑ j ∈ keep, |∑ a : Fin r, R j a * u a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq2 : (∑ j ∈ keep, |∑ a : Fin r, R j a * u a|) ^ 2 ≤ (l2Norm u) ^ 2 := by
        rw [l2Norm_sq]; exact hsq
      nlinarith [l2Norm_nonneg u]
    · -- `ℓ_∞` entry bound from `R_j = α_j Z_{ii, j}^T` and `|Z_{ii, j}|_2 ≤ 2 √q`.
      intro j hj
      rw [hRu_eq j hj, abs_mul, abs_of_nonneg (hα_feas.1.1 j).1]
      have hcs := abs_dotProd_le_l2 (fun a => Zdiag a j) u
      have hZle : l2Norm (fun a => Zdiag a j) ≤ 2 * Real.sqrt (q : ℝ) := by
        rw [l2Norm]
        calc Real.sqrt (l2NormSq (fun a => Zdiag a j))
            ≤ Real.sqrt (4 * (q : ℝ)) := Real.sqrt_le_sqrt (hZdiag_norm j hj)
          _ = 2 * Real.sqrt (q : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have h1 : |∑ a : Fin r, Zdiag a j * u a| ≤ 2 * Real.sqrt (q : ℝ) * l2Norm u :=
        hcs.trans (mul_le_mul_of_nonneg_right hZle (l2Norm_nonneg u))
      calc α j * |∑ a : Fin r, Zdiag a j * u a|
          ≤ ρ * (2 * Real.sqrt (q : ℝ) * l2Norm u) :=
            mul_le_mul (hα_feas.1.1 j).2 h1 (abs_nonneg _) hρ_pos.le
        _ = 2 * Real.sqrt (q : ℝ) * ρ * l2Norm u := by ring
    · -- `ℓ_2` operator norm bound `|R u|_2^2 ≤ ρ |u|_2^2`!
      calc ∑ j ∈ keep, (∑ a : Fin r, R j a * u a) ^ 2
          = ∑ j ∈ keep, α j * (α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2) :=
            Finset.sum_congr rfl fun j hj => by rw [hRu_eq j hj]; ring
        _ ≤ ∑ j ∈ keep, ρ * (α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hα_feas.1.1 j).2
                (mul_nonneg (hα_feas.1.1 j).1 (sq_nonneg _))
        _ = ρ * ∑ j ∈ keep, α j * (∑ a : Fin r, Zdiag a j * u a) ^ 2 := by rw [← Finset.mul_sum]
        _ = ρ * l2NormSq u := by rw [hV_isom u]
  -- Bound (5): `|Ynew u|_2 ≤ √q |u|_2` (from `Ynew u = ∑_{j ∈ keep} (R u)_j X_j` and `‖R u‖_1 ≤ |u|_2`)!
  have hYnew_op : ∀ u : Fin r → ℝ, l2NormSq (Ynew.mulVec u) ≤ (q : ℝ) * l2NormSq u := by
    intro u
    let c : Fin n₀ → ℝ := fun j => ∑ a : Fin r, R j a * u a
    have hYc : Ynew.mulVec u = fun i => ∑ j ∈ keep, c j * X j i := by
      ext i
      simp only [Ynew, Matrix.mulVec, dotProduct, Matrix.of_apply, c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_congr rfl fun a _ => by ring
    -- Triangle inequality for Euclidean norm: `|∑ c_j X_j|_2 ≤ ∑ |c_j| |X_j|_2 ≤ √q ∑ |c_j| ≤ √q |u|_2`!
    have hnorm_le : l2Norm (Ynew.mulVec u) ≤ Real.sqrt (q : ℝ) * l2Norm u := by
      have hsq : l2NormSq (Ynew.mulVec u) ≤ (∑ j ∈ keep, |c j| * l2Norm (X j)) ^ 2 := by
        rw [hYc]
        unfold l2NormSq
        have hexp : ∑ i : Fin q, (∑ j ∈ keep, c j * X j i) ^ 2 =
            ∑ j₁ ∈ keep, ∑ j₂ ∈ keep, c j₁ * c j₂ * dotProd (X j₁) (X j₂) := by
          have h1 : ∀ i : Fin q, (∑ j ∈ keep, c j * X j i) ^ 2 =
              ∑ j₁ ∈ keep, ∑ j₂ ∈ keep, c j₁ * c j₂ * (X j₁ i * X j₂ i) := fun i => by
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [← Finset.mul_sum]; rfl
        rw [hexp, sq, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
        calc c j₁ * c j₂ * dotProd (X j₁) (X j₂)
            ≤ |c j₁ * c j₂ * dotProd (X j₁) (X j₂)| := le_abs_self _
          _ = |c j₁| * |c j₂| * |dotProd (X j₁) (X j₂)| := by rw [abs_mul, abs_mul]
          _ ≤ |c j₁| * |c j₂| * (l2Norm (X j₁) * l2Norm (X j₂)) :=
              mul_le_mul_of_nonneg_left (abs_dotProd_le_l2 (X j₁) (X j₂)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (|c j₁| * l2Norm (X j₁)) * (|c j₂| * l2Norm (X j₂)) := by ring
      have hsum_le : ∑ j ∈ keep, |c j| * l2Norm (X j) ≤ Real.sqrt (q : ℝ) * l2Norm u := by
        calc ∑ j ∈ keep, |c j| * l2Norm (X j)
            ≤ ∑ j ∈ keep, |c j| * Real.sqrt (q : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hX j)) (abs_nonneg _)
          _ = Real.sqrt (q : ℝ) * ∑ j ∈ keep, |c j| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ Real.sqrt (q : ℝ) * l2Norm u :=
              mul_le_mul_of_nonneg_left (hR_bounds u).1 (Real.sqrt_nonneg _)
      have hsum_nn : 0 ≤ ∑ j ∈ keep, |c j| * l2Norm (X j) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (l2Norm_nonneg _)
      have hsq2 : l2NormSq (Ynew.mulVec u) ≤ (Real.sqrt (q : ℝ) * l2Norm u) ^ 2 :=
        hsq.trans (pow_le_pow_left₀ hsum_nn hsum_le 2)
      rw [l2Norm]
      exact (Real.sqrt_le_sqrt hsq2).trans (by rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg u))])
    have hsq3 := pow_le_pow_left₀ (l2Norm_nonneg _) hnorm_le 2
    rw [l2Norm_sq, mul_pow, Real.sq_sqrt hq_pos.le, l2Norm_sq] at hsq3
    exact hsq3
  -- Bound (6): Determinant growth `(B + T^2 Ynew Ynewᵀ).det ≥ (1 + T^2)^r * B.det`!
  have hdet_grow : (1 + T ^ 2) ^ r * B.det ≤ (B + (T ^ 2) • (Ynew * Ynewᵀ)).det := by
    -- Compute `SB * (B + T^2 Ynew Ynewᵀ) * SB = 1 + T^2 * ∑_{a : Fin r} lam (emb a) • uvec a (uvec a)ᵀ`!
    have hSBS : SB * B * SB = 1 := by
      rw [← hSBinv_sq]
      calc SB * (SBinv * SBinv) * SB = (SB * SBinv) * (SBinv * SB) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hSB_mul_inv, hSBinv_mul, Matrix.mul_one]
    have hSYY : SB * (Ynew * Ynewᵀ) * SB =
        Ufull * Matrix.diagonal (fun c => if c ∈ topIdx then lam c else 0) * Ufullᵀ := by
      ext i k
      have hL : (SB * (Ynew * Ynewᵀ) * SB) i k =
          ∑ a : Fin r, (SB.mulVec (fun p => Ynew p a) i) * (SB.mulVec (fun p => Ynew p a) k) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        have hSsym : ∀ d, SB d k = SB k d := fun d => by
          have h := congrFun (congrFun hSB_herm.eq k) d
          simpa [SB, Matrix.conjTranspose_apply] using h
        simp_rw [hSsym]
        have h1 : ∑ d : Fin q, (∑ e : Fin q, SB i e * ∑ a : Fin r, Ynew e a * Ynew d a) * SB k d =
            ∑ d : Fin q, ∑ e : Fin q, ∑ a : Fin r, SB i e * (Ynew e a * Ynew d a) * SB k d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1, Finset.sum_comm]
        have h2 : ∀ e : Fin q, ∑ d : Fin q, ∑ a : Fin r, SB i e * (Ynew e a * Ynew d a) * SB k d =
            ∑ a : Fin r, ∑ d : Fin q, SB i e * (Ynew e a * Ynew d a) * SB k d :=
          fun _ => Finset.sum_comm
        simp_rw [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hL]
      simp_rw [hSBY, Pi.smul_apply, smul_eq_mul]
      have hR : (Ufull * Matrix.diagonal (fun c => if c ∈ topIdx then lam c else 0) * Ufullᵀ) i k =
          ∑ c ∈ topIdx, lam c * (Ufull i c * Ufull k c) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin q => c ∈ topIdx)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin q => x ∉ topIdx),
            (if x ∈ topIdx then Ufull i x * lam x else 0) * Ufull k x = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [h0, add_zero]
        have hfilt : Finset.univ.filter (fun c : Fin q => c ∈ topIdx) = topIdx := by ext c; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun c hc => by simp [hc]; ring
      rw [hR]
      refine Finset.sum_bij (fun (a : Fin r) _ => emb a)
        (fun a _ => Finset.orderEmbOfFin_mem topIdx rfl a)
        (fun a₁ _ a₂ _ h => emb.injective h)
        (fun c hc => by
          have hmem : c ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hc
          rcases hmem with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩)
        (fun a _ => by
          have hsq : σval a * σval a = lam (emb a) := by rw [← sq, hσ_sq a]
          dsimp only [uvec]; rw [← hsq]; ring)
    have hdiag_tot : SB * (B + (T ^ 2) • (Ynew * Ynewᵀ)) * SB =
        Ufull * Matrix.diagonal (fun c => 1 + if c ∈ topIdx then T ^ 2 * lam c else 0) * Ufullᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, hSBS, Matrix.mul_smul, Matrix.smul_mul, hSYY]
      calc (1 : Matrix (Fin q) (Fin q) ℝ) +
            (T ^ 2) • (Ufull * Matrix.diagonal (fun c => if c ∈ topIdx then lam c else 0) * Ufullᵀ)
          = Ufull * 1 * Ufullᵀ +
            Ufull * ((T ^ 2) • Matrix.diagonal (fun c => if c ∈ topIdx then lam c else 0)) * Ufullᵀ := by
              rw [Matrix.mul_one, hU_mul.1, Matrix.mul_smul, Matrix.smul_mul]
        _ = Ufull * (1 + (T ^ 2) • Matrix.diagonal (fun c => if c ∈ topIdx then lam c else 0)) * Ufullᵀ := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = Ufull * Matrix.diagonal (fun c => 1 + if c ∈ topIdx then T ^ 2 * lam c else 0) * Ufullᵀ := by
              congr 2; ext a b; by_cases h : a = b
              · subst h; by_cases ha : a ∈ topIdx <;> simp [ha]
              · simp [h]
    have hdet_eq : (B + (T ^ 2) • (Ynew * Ynewᵀ)).det / B.det =
        ∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by
      have h1 : (SB * (B + (T ^ 2) • (Ynew * Ynewᵀ)) * SB).det =
          (B + (T ^ 2) • (Ynew * Ynewᵀ)).det / B.det := by
        have ha : (SB * (B + (T ^ 2) • (Ynew * Ynewᵀ)) * SB).det =
            SB.det * (B + (T ^ 2) • (Ynew * Ynewᵀ)).det * SB.det := by simp [Matrix.det_mul]
        have hb : SB.det * SB.det = B⁻¹.det := by rw [← Matrix.det_mul, hSB_sq]
        rw [ha, mul_right_comm, hb, det_nonsing_inv_real, div_eq_mul_inv, mul_comm]
      rw [← h1, hdiag_tot, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hUU : Ufull.det * Ufullᵀ.det = 1 := by rw [← Matrix.det_mul, hU_mul.1, Matrix.det_one]
      calc Ufull.det * (∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0)) * Ufullᵀ.det
          = (Ufull.det * Ufullᵀ.det) * ∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by ring
        _ = ∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by rw [hUU, one_mul]
    have hprod_ge : (1 + T ^ 2) ^ r ≤ ∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by
      calc (1 + T ^ 2) ^ r = ∏ _c ∈ topIdx, (1 + T ^ 2) := by rw [Finset.prod_const]
        _ ≤ ∏ c ∈ topIdx, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by
            refine finset_prod_le_prod_real topIdx _ _ (fun _ _ => by positivity) fun c hc => ?_
            rw [ite_eq_left hc]
            have h1 : 1 ≤ lam c := (Finset.mem_filter.mp hc).2
            nlinarith [sq_nonneg T]
        _ = ∏ c : Fin q, (1 + if c ∈ topIdx then T ^ 2 * lam c else 0) := by
            refine Finset.prod_subset (Finset.subset_univ topIdx) fun c _ hc => by simp [hc]
    rw [← le_div_iff₀ hB_pd.det_pos]
    exact hprod_ge.trans_eq hdet_eq.symm
  exact ⟨keep, r, R, Zdiag, Zlater, Emat, htrim_card, hkeep_eq_of_le,
    fun j hj _ => ite_eq_right hj, hfactor, hZR, hZR_later, hER, hZdiag_norm,
    hZlater_E_norm, hR_bounds, hYnew_op, hdet_grow⟩

/-! ### Part 4: Lemma 8 (`lem:extract`, Full Multi-Group Coefficient Extraction) -/

/-- Final rank bound (`eq:rank`, Equation (15)):
if `k = ∑ r_i` and `(1 + T^2)^k * ε^{2q} ≤ det(ε^2 I + T^2 Y Y^T)` where each of the `k` columns
of `Y` (or each group block) contributes at most `q` to the trace of `Y Y^T`, then
`(1 + T^2)^k ≤ (1 + k q T^2 / ε^2)^q`. -/
theorem eq_rank_of_det_bound {q k : ℕ} {ε T : ℝ} (hε : 0 < ε) (_hT : 0 ≤ T)
    (Y : Matrix (Fin q) (Fin k) ℝ)
    (hcol : ∀ a : Fin k, l2NormSq (fun i => Y i a) ≤ (q : ℝ))
    (hdet : (1 + T ^ 2) ^ k * (ε ^ 2) ^ q ≤ ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Y * Yᵀ)).det) :
    (1 + T ^ 2) ^ k ≤ (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q := by
  let B : Matrix (Fin q) (Fin q) ℝ := (ε ^ 2) • 1 + (T ^ 2) • (Y * Yᵀ)
  have hB_pd : B.PosDef := by
    have h1 : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (sq_pos_of_pos hε)
    have h2 : ((T ^ 2) • (Y * Yᵀ)).PosSemidef := by
      have : Y * Yᵀ = Y * Yᴴ := rfl
      rw [this]; exact (Matrix.posSemidef_self_mul_conjTranspose Y).smul (sq_nonneg T)
    exact h1.add_posSemidef h2
  -- Every eigenvalue of `B` is `≤ ε^2 + k q T^2` (since `tr(Y Yᵀ) = ∑_a |Y_a|_2^2 ≤ k q`!).
  have heig_le : ∀ i : Fin q, hB_pd.isHermitian.eigenvalues i ≤ ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2 := by
    intro i
    let v : Fin q → ℝ := hB_pd.isHermitian.eigenvectorBasis i
    have hv_norm : dotProduct v v = 1 := eigenvectorBasis_dotProduct_self hB_pd.isHermitian i
    have heig_eq : hB_pd.isHermitian.eigenvalues i = dotProduct v (B.mulVec v) := by
      simpa [v] using hB_pd.isHermitian.eigenvalues_eq i
    rw [heig_eq]
    dsimp only [B]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul, mul_one]
    have hYY : dotProduct v ((Y * Yᵀ).mulVec v) ≤ (k : ℝ) * (q : ℝ) := by
      have hdot : dotProduct v ((Y * Yᵀ).mulVec v) = ∑ a : Fin k, (dotProd (fun r => Y r a) v) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, dotProd]
        exact Finset.sum_congr rfl fun a _ => (sq _).symm
      rw [hdot]
      calc ∑ a : Fin k, (dotProd (fun r => Y r a) v) ^ 2
          ≤ ∑ a : Fin k, l2NormSq (fun r => Y r a) * l2NormSq v := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hcs := abs_dotProd_le_l2 (fun r => Y r a) v
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq] at hsq; exact hsq
        _ ≤ ∑ _a : Fin k, (q : ℝ) * 1 := by
            have hv1 : l2NormSq v = 1 := by
              rw [← hv_norm]; unfold l2NormSq dotProduct
              exact Finset.sum_congr rfl fun _ _ => sq _
            rw [hv1]
            exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcol a) zero_le_one
        _ = (k : ℝ) * (q : ℝ) := by simp
    nlinarith [sq_nonneg T]
  have hB_det_le : B.det ≤ (ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2) ^ q := by
    rw [show B.det = ∏ i : Fin q, hB_pd.isHermitian.eigenvalues i by
      simpa using hB_pd.isHermitian.det_eq_prod_eigenvalues]
    calc ∏ i : Fin q, hB_pd.isHermitian.eigenvalues i
        ≤ ∏ _i : Fin q, (ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2) :=
          finset_prod_le_prod_real Finset.univ _ _ (fun i _ => (hB_pd.eigenvalues_pos i).le) (fun i _ => heig_le i)
      _ = (ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2) ^ q := by simp
  have hε2q_pos : 0 < (ε ^ 2) ^ q := pow_pos (sq_pos_of_pos hε) q
  have hdiv : (ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2) ^ q / (ε ^ 2) ^ q =
      (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q := by
    rw [← div_pow]; congr 1
    have hεne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    field_simp
  have hle : (1 + T ^ 2) ^ k * (ε ^ 2) ^ q ≤ (ε ^ 2 + (k : ℝ) * (q : ℝ) * T ^ 2) ^ q :=
    hdet.trans hB_det_le
  rw [← hdiv, le_div_iff₀ hε2q_pos]
  exact hle

/-- Structured output of Lemma 8 (`lem:extract`, Coefficient extraction):
a partition of `n` columns into `m` groups of increasing sizes with block-triangular factorization
`X = Y Z + E`, exact right inverse `Z R = I`, exact annihilation `E R = 0`, norm bounds
(`eq:coefficients`), and rank bound (`eq:rank`). -/
structure ExtractionResult (q n : ℕ) (ε T P : ℝ) (X : Fin n → Fin q → ℝ) where
  m : ℕ
  groupOf : Fin n → Fin m
  grpCard : Fin m → ℕ
  grpCard_eq : ∀ i : Fin m, grpCard i = (Finset.univ.filter (fun j => groupOf j = i)).card
  grpCard_pos : ∀ i : Fin m, 1 ≤ grpCard i
  grpCard_ratio : ∀ i : Fin m, (hi : i.1 + 1 < m) →
    (grpCard i : ℝ) / (grpCard ⟨i.1 + 1, hi⟩ : ℝ) ≤ 2 * Real.log (1 + (q : ℝ) / ε ^ 2) / P
  r : Fin m → ℕ
  k : ℕ
  k_eq : k = ∑ i : Fin m, r i
  blockOf : Fin k → Fin m
  blockCard : ∀ i : Fin m, (Finset.univ.filter (fun a : Fin k => blockOf a = i)).card = r i
  R : Fin n → Fin k → ℝ
  Z : Fin k → Fin n → ℝ
  E : Fin q → Fin n → ℝ
  R_block_diag : ∀ (j : Fin n) (a : Fin k), blockOf a ≠ groupOf j → R j a = 0
  Z_lower_tri : ∀ (a : Fin k) (j : Fin n), (blockOf a).1 < (groupOf j).1 → Z a j = 0
  factor : ∀ (j : Fin n) (c : Fin q),
    X j c = (∑ a : Fin k, (∑ l : Fin n, X l c * R l a) * Z a j) + E c j
  ZR_id : ∀ a b : Fin k, ∑ j : Fin n, Z a j * R j b = if a = b then 1 else 0
  ER_zero : ∀ (c : Fin q) (a : Fin k), ∑ j : Fin n, E c j * R j a = 0
  Z_diag_norm : ∀ j : Fin n,
    (∑ a ∈ Finset.univ.filter (fun a : Fin k => blockOf a = groupOf j), (Z a j) ^ 2) ≤ 4 * (q : ℝ)
  Z_full_norm : ∀ j : Fin n, l2NormSq (fun a => Z a j) ≤ 16 * T ^ 2 * (q : ℝ)
  E_norm : ∀ j : Fin n, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2
  R_l1 : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin n, |∑ a : Fin k, R j a * u a|) ≤ l2Norm u
  R_linf : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    ∀ j : Fin n, |∑ a : Fin k, R j a * u a| ≤
      (2 * Real.sqrt (q : ℝ) * P / (grpCard i : ℝ)) * l2Norm u
  R_op : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin n, (∑ a : Fin k, R j a * u a) ^ 2) ≤ (P / (grpCard i : ℝ)) * l2NormSq u
  rank_bound : (1 + T ^ 2) ^ k ≤ (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q

/-- Lemma 8 (`lem:extract`, Coefficient extraction):
every matrix `X` of `n` columns in `ℝ^q` (`q ≥ 2`) with Euclidean column lengths `≤ √q` admits an
`ExtractionResult` satisfying Equations (13), (14), and (15). -/
theorem lem_extract {q n : ℕ} (hq : 2 ≤ q)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (X : Fin n → Fin q → ℝ) (hX : ∀ j : Fin n, l2NormSq (X j) ≤ (q : ℝ)) :
    Nonempty (ExtractionResult q n ε T P X) := by
  classical
  -- Prove by strong induction on the remaining column set `S ⊆ Finset.univ` (tracking already
  -- extracted faster groups from largest down to smallest, then reversing group numbering!).
  -- More cleanly: prove an inductive helper `extract_aux` on `n_rem = S.card` given any previously
  -- extracted faster groups `Yplus : Matrix (Fin q) (Fin k_prev) ℝ` satisfying the determinant
  -- invariant `(1 + T^2)^{k_prev} * ε^{2q} ≤ det(ε^2 I + T^2 Yplus Yplus^T)` and column bound `≤ q`!
  let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD₀_pos : 0 < D₀ := by
    have hpos : 0 < (q : ℝ) / ε ^ 2 := by positivity
    exact Real.log_pos (by linarith)
  have hP_pos : 0 < P := by linarith
  have hD₀_lt_P : D₀ / P ≤ 1 / 4 := by
    rw [div_le_iff₀ hP_pos]; linarith
  -- Inductive statement over the number of remaining columns `s : ℕ`:
  -- Given `X_rem : Fin s → Fin q → ℝ` (columns ≤ √q) and `Yplus : Matrix (Fin q) (Fin k_prev) ℝ`
  -- (each column of `Yplus` has `l2NormSq ≤ q`, and `B = ε^2 I + T^2 Yplus Yplusᵀ` satisfies
  -- `(1 + T^2)^{k_prev} * ε^{2q} ≤ B.det`), produces `m` groups (numbered smallest to largest!),
  -- `k_new` new correction columns, `R_new, Z_new, Z_to_plus, E_new`, such that:
  -- - if `s > 0`, `m ≥ 1` and the largest group (`Fin.last (m - 1)`) has size `≥ s * (1 - D₀ / P)` (and `≤ s`),
  -- - successive group sizes satisfy `n_i / n_{i+1} ≤ 2 D₀ / P`,
  -- - `X_rem = Y_new Z_new + Yplus Z_to_plus + E_new`, `Z_new R_new = I`, `Z_to_plus R_new = 0`, `E_new R_new = 0`,
  -- - norm & operator bounds + combined determinant growth!
  have hrec : ∀ (s : ℕ) (Xrem : Fin s → Fin q → ℝ) (_hXr : ∀ j, l2NormSq (Xrem j) ≤ (q : ℝ))
      (k_prev : ℕ) (Yplus : Matrix (Fin q) (Fin k_prev) ℝ)
      (_hYp : ∀ b : Fin k_prev, l2NormSq (fun i => Yplus i b) ≤ (q : ℝ)),
      let B0 := (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ)
      ∃ (m : ℕ) (groupOf : Fin s → Fin m) (k_new : ℕ) (blockOf : Fin k_new → Fin m)
        (R : Fin s → Fin k_new → ℝ) (Z : Fin k_new → Fin s → ℝ)
        (Zto : Fin k_prev → Fin s → ℝ) (E : Fin q → Fin s → ℝ),
        (∀ i : Fin m, 1 ≤ (Finset.univ.filter (fun j => groupOf j = i)).card) ∧
        (∀ i : Fin m, (hi : i.1 + 1 < m) →
          ((Finset.univ.filter (fun j => groupOf j = i)).card : ℝ) /
          ((Finset.univ.filter (fun j => groupOf j = ⟨i.1 + 1, hi⟩)).card : ℝ) ≤ 2 * D₀ / P) ∧
        (s > 0 → ∃ hm : 0 < m,
          (1 - D₀ / P) * (s : ℝ) ≤ ((Finset.univ.filter (fun j => groupOf j = ⟨m - 1, by omega⟩)).card : ℝ)) ∧
        (∀ j a, blockOf a ≠ groupOf j → R j a = 0) ∧
        (∀ a j, (blockOf a).1 < (groupOf j).1 → Z a j = 0) ∧
        let Ynew : Matrix (Fin q) (Fin k_new) ℝ := Matrix.of fun c a => ∑ l : Fin s, Xrem l c * R l a
        (∀ j c, Xrem j c = (∑ a : Fin k_new, Ynew c a * Z a j) +
            (∑ b : Fin k_prev, Yplus c b * Zto b j) + E c j) ∧
        (∀ a b : Fin k_new, ∑ j : Fin s, Z a j * R j b = if a = b then 1 else 0) ∧
        (∀ b : Fin k_prev, ∀ a : Fin k_new, ∑ j : Fin s, Zto b j * R j a = 0) ∧
        (∀ c : Fin q, ∀ a : Fin k_new, ∑ j : Fin s, E c j * R j a = 0) ∧
        (∀ j : Fin s,
          (∑ a ∈ Finset.univ.filter (fun a : Fin k_new => blockOf a = groupOf j), (Z a j) ^ 2) ≤ 4 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun a => Z a j) + l2NormSq (fun b => Zto b j) ≤ 16 * T ^ 2 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2) ∧
        (∀ (i : Fin m) (u : Fin k_new → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
          (∑ j : Fin s, |∑ a : Fin k_new, R j a * u a|) ≤ l2Norm u ∧
          (∀ j : Fin s, |∑ a : Fin k_new, R j a * u a| ≤
            (2 * Real.sqrt (q : ℝ) * P / ((Finset.univ.filter (fun j => groupOf j = i)).card : ℝ)) * l2Norm u) ∧
          (∑ j : Fin s, (∑ a : Fin k_new, R j a * u a) ^ 2) ≤
            (P / ((Finset.univ.filter (fun j => groupOf j = i)).card : ℝ)) * l2NormSq u) ∧
        (∀ a : Fin k_new, l2NormSq (fun c => Ynew c a) ≤ (q : ℝ)) ∧
        ((1 + T ^ 2) ^ k_new * B0.det ≤ (B0 + (T ^ 2) • (Ynew * Ynewᵀ)).det) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro Xrem hXr k_prev Yplus hYp B0
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨0, Fin.elim0, 0, Fin.elim0, fun j => j.elim0, fun a => a.elim0,
          fun _ j => j.elim0, fun _ j => j.elim0,
          fun i => i.elim0, fun i => i.elim0, fun h => by omega,
          fun j => j.elim0, fun a => a.elim0, fun j => j.elim0,
          fun a => a.elim0, fun _ a => a.elim0, fun _ a => a.elim0,
          fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
          fun i => i.elim0, fun a => a.elim0, ?_⟩
        have hY0 : ∀ (A : Matrix (Fin q) (Fin 0) ℝ), A * Aᵀ = 0 := fun A => by
          ext i j; simp [Matrix.mul_apply]
        rw [hY0, smul_zero, add_zero, pow_zero, one_mul]
      · have hs_pos : 1 ≤ s := by omega
        obtain ⟨keep, r_top, R_top, Zdiag_top, Zlater_top, E_top,
          htrim_card, hkeep_full, hR_supp, hfac_top, hZR_top, hZlR_top, hER_top,
          hZd_norm, hZlE_norm, hR_b, hY_op, hdet_top⟩ :=
          extract_one_group hq hs_pos hε0 hε1 hT hP Yplus Xrem hXr
        let Ytop : Matrix (Fin q) (Fin r_top) ℝ := Matrix.of fun c a => ∑ j ∈ keep, Xrem j c * R_top j a
        -- `keep` is nonempty since `|univ \ keep| ≤ s D₀ / P ≤ s / 4 < s`!
        let trim := Finset.univ \ keep
        have htrim_lt : trim.card < s := by
          have h1 : (trim.card : ℝ) ≤ (s : ℝ) / 4 := by
            have h2 : (s : ℝ) * D₀ / P = (s : ℝ) * (D₀ / P) := by ring
            rw [h2] at htrim_card
            nlinarith [show (0 : ℝ) < (s : ℝ) from by exact_mod_cast hs_pos]
          have h3 : (trim.card : ℝ) < (s : ℝ) := by
            have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
            linarith
          exact_mod_cast h3
        have hkeep_pos : 1 ≤ keep.card := by
          have hsum : keep.card + trim.card = s := by
            have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keep)
            rw [Finset.card_univ, Fintype.card_fin] at h
            dsimp only [trim]; omega
          omega
        have hkeep_ge : (1 - D₀ / P) * (s : ℝ) ≤ (keep.card : ℝ) := by
          have hsum : (keep.card : ℝ) + (trim.card : ℝ) = (s : ℝ) := by
            exact_mod_cast (show keep.card + trim.card = s by
              have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keep)
              rw [Finset.card_univ, Fintype.card_fin] at h
              dsimp only [trim]; omega)
          have h2 : (s : ℝ) * D₀ / P = (D₀ / P) * (s : ℝ) := by ring
          linarith
        -- Form enlarged `Yplus' = [Ytop, Yplus] : Matrix (Fin q) (Fin (r_top + k_prev)) ℝ`!
        let Yplus' : Matrix (Fin q) (Fin (r_top + k_prev)) ℝ :=
          Matrix.of fun c idx => Fin.addCases (fun a => Ytop c a) (fun b => Yplus c b) idx
        have hYp' : ∀ idx : Fin (r_top + k_prev), l2NormSq (fun c => Yplus' c idx) ≤ (q : ℝ) := by
          intro idx
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · have hcol_eq : (fun c => Yplus' c (Fin.castAdd k_prev a)) = Ytop.mulVec (Pi.single a 1) := by
              ext c
              simp only [Yplus', Matrix.of_apply, Fin.addCases_left, Matrix.mulVec, dotProduct,
                Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hcol_eq]
            have hu1 : l2NormSq (Pi.single a (1 : ℝ)) = 1 := by
              unfold l2NormSq
              simp [Pi.single_apply]
            simpa [hu1] using hY_op (Pi.single a 1)
          · simpa [Yplus', Fin.addCases_right] using hYp b
        -- Apply induction hypothesis to `trim` (size `s' = trim.card < s`)!
        let s' := trim.card
        let eTrim : Fin s' ↪o Fin s := trim.orderEmbOfFin rfl
        let Xtrim : Fin s' → Fin q → ℝ := fun j => Xrem (eTrim j)
        obtain ⟨m', groupOf', k_low, blockOf', R_low, Z_low, Zto_low, E_low,
          hgrp_pos', hgrp_rat', hlargest', hR_bd', hZ_lt', hfac_low, hZR_low, hZtoR_low, hER_low,
          hZd_low, hZtot_low, hE_low, hR_b_low, hY_low_col, hdet_low⟩ :=
          ih s' htrim_lt Xtrim (fun j => hXr (eTrim j)) (r_top + k_prev) Yplus' hYp'
        -- Assemble `m = m' + 1` groups (low groups `0 .. m' - 1` from `trim`, top group `m'` = `keep`)
        -- and `k_new = k_low + r_top` blocks (low blocks `0 .. k_low - 1`, top blocks `k_low .. k_low + r_top - 1`)!
        -- Map `j : Fin s` to `Option (Fin s')` (Some if `j ∈ trim`, None if `j ∈ keep`).
        have htrim_mem : ∀ j : Fin s, j ∈ trim ↔ ∃ u : Fin s', eTrim u = j := fun j => by
          rw [← Set.mem_range, Finset.range_orderEmbOfFin]; rfl
        let toTrim : (j : Fin s) → j ∈ trim → Fin s' := fun j hj =>
          Classical.choose ((htrim_mem j).mp hj)
        have htoTrim_eq : ∀ (j : Fin s) (hj : j ∈ trim), eTrim (toTrim j hj) = j := fun j hj =>
          Classical.choose_spec ((htrim_mem j).mp hj)
        have heTrim_mem : ∀ (u : Fin s'), eTrim u ∈ trim :=
          fun u => Finset.orderEmbOfFin_mem trim rfl u
        have htoTrim_eTrim : ∀ (u : Fin s'), toTrim (eTrim u) (heTrim_mem u) = u :=
          fun u => eTrim.injective (htoTrim_eq (eTrim u) (heTrim_mem u))
        let groupOf : Fin s → Fin (m' + 1) := fun j =>
          if hj : j ∈ trim then (groupOf' (toTrim j hj)).castSucc else Fin.last m'
        let blockOf : Fin (k_low + r_top) → Fin (m' + 1) := fun idx =>
          Fin.addCases (fun a => (blockOf' a).castSucc) (fun _ => Fin.last m') idx
        let R : Fin s → Fin (k_low + r_top) → ℝ := fun j idx =>
          Fin.addCases
            (fun a => if hj : j ∈ trim then R_low (toTrim j hj) a else 0)
            (fun a => R_top j a) idx
        let Z : Fin (k_low + r_top) → Fin s → ℝ := fun idx j =>
          Fin.addCases
            (fun a => if hj : j ∈ trim then Z_low a (toTrim j hj) else 0)
            (fun a => if hj : j ∈ trim then Zto_low (Fin.castAdd k_prev a) (toTrim j hj) else Zdiag_top a j) idx
        let Zto : Fin k_prev → Fin s → ℝ := fun b j =>
          if hj : j ∈ trim then Zto_low (Fin.natAdd r_top b) (toTrim j hj) else Zlater_top b j
        let E : Fin q → Fin s → ℝ := fun c j =>
          if hj : j ∈ trim then E_low c (toTrim j hj) else E_top c j
        -- Identify group cardinalities cleanly!
        have hcard_low : ∀ i : Fin m',
            (Finset.univ.filter (fun j : Fin s => groupOf j = i.castSucc)).card =
            (Finset.univ.filter (fun u : Fin s' => groupOf' u = i)).card := by
          intro i
          refine (Finset.card_bij (fun (u : Fin s') _ => eTrim u) ?_ ?_ ?_).symm
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            dsimp only [groupOf]
            rw [dite_eq_left (Finset.orderEmbOfFin_mem trim rfl u), htoTrim_eTrim, hu]
          · intro u₁ _ u₂ _ h; exact eTrim.injective h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp only [groupOf] at hj
            by_cases hjt : j ∈ trim
            · rw [dite_eq_left hjt] at hj
              exact ⟨toTrim j hjt, by simp [Fin.castSucc_injective _ hj], htoTrim_eq j hjt⟩
            · rw [dite_eq_right hjt] at hj
              exact (Fin.castSucc_ne_last i hj.symm).elim
        have hcard_top :
            (Finset.univ.filter (fun j : Fin s => groupOf j = Fin.last m')).card = keep.card := by
          have heq : Finset.univ.filter (fun j : Fin s => groupOf j = Fin.last m') = keep := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupOf]
            by_cases hjt : j ∈ trim
            · rw [dite_eq_left hjt]
              have hnk : j ∉ keep := (Finset.mem_sdiff.mp hjt).2
              simp [Fin.castSucc_ne_last, hnk]
            · rw [dite_eq_right hjt]
              have hk : j ∈ keep := by
                by_contra hnk; exact hjt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)
              simp [hk]
          rw [heq]
        -- Identify `Ynew` blocks: left `k_low` columns = `Ylow`, right `r_top` columns = `Ytop`!
        let Ylow : Matrix (Fin q) (Fin k_low) ℝ := Matrix.of fun c a => ∑ u : Fin s', Xtrim u c * R_low u a
        have hY_left : ∀ c a, ∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a) = Ylow c a := by
          intro c a
          have hsub : ∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a) =
              ∑ l ∈ trim, Xrem l c * R l (Fin.castAdd r_top a) := by
            symm; refine Finset.sum_subset (Finset.subset_univ trim) fun l _ hl => ?_
            simp [R, Fin.addCases_left, hl]
          rw [hsub]
          refine (Finset.sum_bij (fun (u : Fin s') _ => eTrim u)
            (fun u _ => heTrim_mem u)
            (fun u₁ _ u₂ _ h => eTrim.injective h)
            (fun l hl => ⟨toTrim l hl, Finset.mem_univ _, htoTrim_eq l hl⟩)
            (fun u _ => by
              simp [R, Fin.addCases_left, heTrim_mem u, htoTrim_eTrim, Xtrim])).symm
        have hY_right : ∀ c a, ∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a) = Ytop c a := by
          intro c a
          dsimp only [Ytop, Matrix.of_apply, R]
          simp only [Fin.addCases_right]
          symm
          refine Finset.sum_subset (Finset.subset_univ keep) fun l _ hl => ?_
          simp [hR_supp l hl a]
        refine ⟨m' + 1, groupOf, k_low + r_top, blockOf, R, Z, Zto, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `grpCard_pos`
          intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [hcard_top]; exact hkeep_pos
          · rw [hcard_low i']; exact hgrp_pos' i'
        · -- `grpCard_ratio`
          intro i hi
          by_cases hlt : i.1 + 1 < m'
          · have hi_lt : i.1 < m' := by omega
            let i' : Fin m' := ⟨i.1, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            have hi1_eq : (⟨i.1 + 1, hi⟩ : Fin (m' + 1)) = (⟨i'.1 + 1, hlt⟩ : Fin m').castSucc := Fin.ext rfl
            have hc1 : (Finset.univ.filter (fun j : Fin s => groupOf j = i)).card =
                (Finset.univ.filter (fun u : Fin s' => groupOf' u = i')).card := by
              rw [hi_eq, hcard_low i']
            have hc2 : (Finset.univ.filter (fun j : Fin s => groupOf j = ⟨i.1 + 1, hi⟩)).card =
                (Finset.univ.filter (fun u : Fin s' => groupOf' u = ⟨i'.1 + 1, hlt⟩)).card := by
              rw [hi1_eq, hcard_low ⟨i'.1 + 1, hlt⟩]
            rw [hc1, hc2]
            exact hgrp_rat' i' hlt
          · -- Boundary step: `i = (m' - 1).castSucc` vs `Fin.last m'`!
            have hm'_pos : 0 < m' := by omega
            have hi_val : i.1 = m' - 1 := by omega
            let iLast : Fin m' := ⟨m' - 1, Nat.sub_lt hm'_pos zero_lt_one⟩
            have hi_eq : i = iLast.castSucc := Fin.ext (by simp [iLast, hi_val])
            have hi1_eq : (⟨i.1 + 1, hi⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext (by simp; omega)
            have hc1 : (Finset.univ.filter (fun j : Fin s => groupOf j = i)).card =
                (Finset.univ.filter (fun u : Fin s' => groupOf' u = iLast)).card := by
              rw [hi_eq, hcard_low iLast]
            have hc2 : (Finset.univ.filter (fun j : Fin s => groupOf j = ⟨i.1 + 1, hi⟩)).card =
                keep.card := by
              rw [hi1_eq, hcard_top]
            rw [hc1, hc2]
            have hnum_le : ((Finset.univ.filter (fun u : Fin s' => groupOf' u = iLast)).card : ℝ) ≤ (s' : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin s')
            have hden_ge : (s : ℝ) / 2 ≤ (keep.card : ℝ) := by
              have h1 : (1 - D₀ / P) ≥ 1 / 2 := by linarith
              have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
              nlinarith
            have hkeep_pos_r : (0 : ℝ) < (keep.card : ℝ) := by exact_mod_cast hkeep_pos
            rw [div_le_iff₀ hkeep_pos_r]
            have htrim_eq : (s' : ℝ) ≤ (s : ℝ) * D₀ / P := htrim_card
            have h2 : (2 * D₀ / P) * ((s : ℝ) / 2) = (s : ℝ) * D₀ / P := by ring
            have h3 : (2 * D₀ / P) * ((s : ℝ) / 2) ≤ (2 * D₀ / P) * (keep.card : ℝ) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
            linarith
        · -- Largest group bound
          intro _
          refine ⟨Nat.succ_pos m', ?_⟩
          have hlast : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext (by simp)
          rw [hlast, hcard_top]
          exact hkeep_ge
        · -- `R_block_diag`
          intro j idx
          refine Fin.addCases (fun a hne => ?_) (fun a hne => ?_) idx
          · simp only [R, Fin.addCases_left]
            by_cases hjt : j ∈ trim
            · rw [dite_eq_left hjt]
              have hne' : blockOf' a ≠ groupOf' (toTrim j hjt) := fun heq => by
                apply hne; simp [blockOf, groupOf, hjt, heq]
              exact hR_bd' (toTrim j hjt) a hne'
            · rw [dite_eq_right hjt]
          · simp only [R, Fin.addCases_right]
            have hnk : j ∉ keep := by
              intro hjk
              have hjt : j ∉ trim := fun h => (Finset.mem_sdiff.mp h).2 hjk
              apply hne; simp [blockOf, groupOf, hjt]
            exact hR_supp j hnk a
        · -- `Z_lower_tri`
          intro idx j
          refine Fin.addCases (fun a hlt => ?_) (fun a hlt => ?_) idx
          · simp only [Z, Fin.addCases_left]
            by_cases hjt : j ∈ trim
            · rw [dite_eq_left hjt]
              have hlt' : (blockOf' a).1 < (groupOf' (toTrim j hjt)).1 := by
                simpa [blockOf, groupOf, hjt] using hlt
              exact hZ_lt' a (toTrim j hjt) hlt'
            · rw [dite_eq_right hjt]
          · exfalso
            simp only [blockOf, Fin.addCases_right, Fin.val_last] at hlt
            have := (groupOf j).2; omega
        · -- `factor`: `Xrem = Ynew Z + Yplus Zto + E`!
          intro j c
          simp only [Matrix.of_apply]
          rw [Fin.sum_univ_add]
          have hL1 : ∑ a : Fin k_low, (∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a)) *
              Z (Fin.castAdd r_top a) j =
              ∑ a : Fin k_low, Ylow c a * Z (Fin.castAdd r_top a) j :=
            Finset.sum_congr rfl fun a _ => by rw [hY_left c a]
          have hL2 : ∑ a : Fin r_top, (∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a)) *
              Z (Fin.natAdd k_low a) j =
              ∑ a : Fin r_top, Ytop c a * Z (Fin.natAdd k_low a) j :=
            Finset.sum_congr rfl fun a _ => by rw [hY_right c a]
          rw [hL1, hL2]
          by_cases hjt : j ∈ trim
          · have hj_eq : Xrem j c = Xtrim (toTrim j hjt) c := by simp [Xtrim, htoTrim_eq j hjt]
            rw [hj_eq, hfac_low (toTrim j hjt) c, Fin.sum_univ_add]
            simp only [Z, Zto, E, Fin.addCases_left, Fin.addCases_right, dite_eq_left hjt, Yplus',
              Matrix.of_apply, Ylow]
            ring
          · have hjk : j ∈ keep := by
              by_contra hnk; exact hjt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)
            have h0 : ∑ a : Fin k_low, Ylow c a * Z (Fin.castAdd r_top a) j = 0 :=
              Finset.sum_eq_zero fun a _ => by simp [Z, Fin.addCases_left, hjt]
            rw [h0, zero_add]
            simp only [Z, Zto, E, Fin.addCases_right, dite_eq_right hjt]
            exact hfac_top j hjk c
        · -- `ZR_id`
          intro idx₁ idx₂
          refine Fin.addCases (fun a => ?_) (fun a => ?_) idx₁
          · refine Fin.addCases (fun b => ?_) (fun b => ?_) idx₂
            · have hsub : ∑ j : Fin s, Z (Fin.castAdd r_top a) j * R j (Fin.castAdd r_top b) =
                  ∑ j ∈ trim, Z (Fin.castAdd r_top a) j * R j (Fin.castAdd r_top b) := by
                symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by
                  simp [Z, Fin.addCases_left, hj]
              rw [hsub]
              have hbij : ∑ j ∈ trim, Z (Fin.castAdd r_top a) j * R j (Fin.castAdd r_top b) =
                  ∑ u : Fin s', Z_low a u * R_low u b :=
                (Finset.sum_bij (fun (u : Fin s') _ => eTrim u)
                  (fun u _ => heTrim_mem u)
                  (fun u₁ _ u₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun u _ => by
                    simp [Z, R, Fin.addCases_left, heTrim_mem u, htoTrim_eTrim])).symm
              rw [hbij, hZR_low a b]
              by_cases h : a = b
              · subst h; simp
              · have h' : Fin.castAdd r_top a ≠ Fin.castAdd r_top b := fun heq =>
                  h (Fin.ext (by simpa using congrArg Fin.val heq))
                simp [h, h']
            · have hne : Fin.castAdd r_top a ≠ Fin.natAdd k_low b := fun heq => by
                have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
              rw [ite_eq_right hne]
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hjt : j ∈ trim
              · have hnk : j ∉ keep := (Finset.mem_sdiff.mp hjt).2
                simp [R, Fin.addCases_right, hR_supp j hnk b]
              · simp [Z, Fin.addCases_left, hjt]
          · refine Fin.addCases (fun b => ?_) (fun b => ?_) idx₂
            · have hne : Fin.natAdd k_low a ≠ Fin.castAdd r_top b := fun heq => by
                have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
              rw [ite_eq_right hne]
              have hsub : ∑ j : Fin s, Z (Fin.natAdd k_low a) j * R j (Fin.castAdd r_top b) =
                  ∑ j ∈ trim, Z (Fin.natAdd k_low a) j * R j (Fin.castAdd r_top b) := by
                symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by
                  simp [R, Fin.addCases_left, hj]
              rw [hsub]
              have hbij : ∑ j ∈ trim, Z (Fin.natAdd k_low a) j * R j (Fin.castAdd r_top b) =
                  ∑ u : Fin s', Zto_low (Fin.castAdd k_prev a) u * R_low u b :=
                (Finset.sum_bij (fun (u : Fin s') _ => eTrim u)
                  (fun u _ => heTrim_mem u)
                  (fun u₁ _ u₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun u _ => by
                    simp [Z, R, Fin.addCases_left, Fin.addCases_right,
                      heTrim_mem u, htoTrim_eTrim])).symm
              rw [hbij, hZtoR_low (Fin.castAdd k_prev a) b]
            · have hsub : ∑ j : Fin s, Z (Fin.natAdd k_low a) j * R j (Fin.natAdd k_low b) =
                  ∑ j ∈ keep, Zdiag_top a j * R_top j b := by
                symm
                refine (Finset.sum_congr rfl fun j hj => ?_).trans
                  (Finset.sum_subset (Finset.subset_univ keep) fun j _ hjk => ?_)
                · have hjt : j ∉ trim := fun h => (Finset.mem_sdiff.mp h).2 hj
                  simp [Z, R, Fin.addCases_right, hjt]
                · simp [R, Fin.addCases_right, hR_supp j hjk b]
              rw [hsub, hZR_top a b]
              by_cases h : a = b
              · subst h; simp
              · have h' : Fin.natAdd k_low a ≠ Fin.natAdd k_low b := fun heq =>
                  h (Fin.ext (by have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this; omega))
                simp [h, h']
        · -- `Zto * R = 0`
          intro b idx
          refine Fin.addCases (fun a => ?_) (fun a => ?_) idx
          · have hsub : ∑ j : Fin s, Zto b j * R j (Fin.castAdd r_top a) =
                ∑ j ∈ trim, Zto b j * R j (Fin.castAdd r_top a) := by
              symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by
                simp [R, Fin.addCases_left, hj]
            rw [hsub]
            have hbij : ∑ j ∈ trim, Zto b j * R j (Fin.castAdd r_top a) =
                ∑ u : Fin s', Zto_low (Fin.natAdd r_top b) u * R_low u a :=
              (Finset.sum_bij (fun (u : Fin s') _ => eTrim u)
                (fun u _ => heTrim_mem u)
                (fun u₁ _ u₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun u _ => by
                  simp [Zto, R, Fin.addCases_left, heTrim_mem u, htoTrim_eTrim])).symm
            rw [hbij, hZtoR_low (Fin.natAdd r_top b) a]
          · have hsub : ∑ j : Fin s, Zto b j * R j (Fin.natAdd k_low a) =
                ∑ j ∈ keep, Zlater_top b j * R_top j a := by
              symm
              refine (Finset.sum_congr rfl fun j hj => ?_).trans
                (Finset.sum_subset (Finset.subset_univ keep) fun j _ hjk => ?_)
              · have hjt : j ∉ trim := fun h => (Finset.mem_sdiff.mp h).2 hj
                simp [Zto, R, Fin.addCases_right, hjt]
              · simp [R, Fin.addCases_right, hR_supp j hjk a]
            rw [hsub, hZlR_top b a]
        · -- `E * R = 0`
          intro c idx
          refine Fin.addCases (fun a => ?_) (fun a => ?_) idx
          · have hsub : ∑ j : Fin s, E c j * R j (Fin.castAdd r_top a) =
                ∑ j ∈ trim, E c j * R j (Fin.castAdd r_top a) := by
              symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by
                simp [R, Fin.addCases_left, hj]
            rw [hsub]
            have hbij : ∑ j ∈ trim, E c j * R j (Fin.castAdd r_top a) =
                ∑ u : Fin s', E_low c u * R_low u a :=
              (Finset.sum_bij (fun (u : Fin s') _ => eTrim u)
                (fun u _ => heTrim_mem u)
                (fun u₁ _ u₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun u _ => by
                  simp [E, R, Fin.addCases_left, heTrim_mem u, htoTrim_eTrim])).symm
            rw [hbij, hER_low c a]
          · have hsub : ∑ j : Fin s, E c j * R j (Fin.natAdd k_low a) =
                ∑ j ∈ keep, E_top c j * R_top j a := by
              symm
              refine (Finset.sum_congr rfl fun j hj => ?_).trans
                (Finset.sum_subset (Finset.subset_univ keep) fun j _ hjk => ?_)
              · have hjt : j ∉ trim := fun h => (Finset.mem_sdiff.mp h).2 hj
                simp [E, R, Fin.addCases_right, hjt]
              · simp [R, Fin.addCases_right, hR_supp j hjk a]
            rw [hsub, hER_top c a]
        · -- `Z_diag_norm`
          intro j
          by_cases hjt : j ∈ trim
          · have heq : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k_low + r_top) => blockOf idx = groupOf j),
                (Z idx j) ^ 2 =
                ∑ a ∈ Finset.univ.filter (fun a : Fin k_low => blockOf' a = groupOf' (toTrim j hjt)),
                (Z_low a (toTrim j hjt)) ^ 2 := by
              refine (Finset.sum_bij (fun (a : Fin k_low) _ => Fin.castAdd r_top a) ?_ ?_ ?_ ?_).symm
              · intro a ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                simp [blockOf, groupOf, hjt, ha]
              · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro idx
                refine Fin.addCases (fun a hidx => ?_) (fun a hidx => ?_) idx
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    blockOf, groupOf, Fin.addCases_left, dite_eq_left hjt] at hidx
                  exact ⟨a, by simp [Fin.castSucc_injective _ hidx], rfl⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    blockOf, groupOf, Fin.addCases_right, dite_eq_left hjt] at hidx
                  exact (Fin.castSucc_ne_last _ hidx.symm).elim
              · intro a _; simp [Z, Fin.addCases_left, hjt]
            rw [heq]; exact hZd_low (toTrim j hjt)
          · have hjk : j ∈ keep := by
              by_contra hnk; exact hjt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)
            have heq : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k_low + r_top) => blockOf idx = groupOf j),
                (Z idx j) ^ 2 = ∑ a : Fin r_top, (Zdiag_top a j) ^ 2 := by
              refine (Finset.sum_bij (fun (a : Fin r_top) _ => Fin.natAdd k_low a) ?_ ?_ ?_ ?_).symm
              · intro a _; simp [blockOf, groupOf, hjt]
              · intro a₁ _ a₂ _ h
                exact Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega)
              · intro idx
                refine Fin.addCases (fun a hidx => ?_) (fun a _ => ?_) idx
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    blockOf, groupOf, Fin.addCases_left, dite_eq_right hjt] at hidx
                  exact (Fin.castSucc_ne_last _ hidx).elim
                · exact ⟨a, Finset.mem_univ a, rfl⟩
              · intro a _; simp [Z, Fin.addCases_right, hjt]
            rw [heq]; exact hZd_norm j hjk
        · -- `Z_full_norm`: `|Z_j|^2 + |Zto_j|^2 ≤ 16 T^2 q`!
          intro j
          unfold l2NormSq
          rw [Fin.sum_univ_add]
          by_cases hjt : j ∈ trim
          · have h1 := hZtot_low (toTrim j hjt)
            unfold l2NormSq at h1
            rw [Fin.sum_univ_add] at h1
            simp only [Z, Zto, Fin.addCases_left, Fin.addCases_right, dite_eq_left hjt]
            linarith
          · have hjk : j ∈ keep := by
              by_contra hnk; exact hjt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)
            simp only [Z, Zto, Fin.addCases_left, Fin.addCases_right, dite_eq_right hjt,
              zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
            have h1 : ∑ a : Fin r_top, (Zdiag_top a j) ^ 2 ≤ 4 * (q : ℝ) := hZd_norm j hjk
            have h2 := hZlE_norm j hjk
            have h3 : l2NormSq (fun b => Zlater_top b j) / T ^ 2 ≤ 4 * (q : ℝ) := by
              have hnn : 0 ≤ l2NormSq (fun i => E_top i j) / ε ^ 2 :=
                div_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
              linarith
            have h4 : ∑ b : Fin k_prev, (Zlater_top b j) ^ 2 ≤ 4 * (q : ℝ) * T ^ 2 := by
              have hT2 : 0 < T ^ 2 := by positivity
              exact (div_le_iff₀ hT2).mp h3
            nlinarith [show (4 : ℝ) ≤ T ^ 2 by nlinarith]
        · -- `E_norm`
          intro j
          by_cases hjt : j ∈ trim
          · simpa [E, hjt] using hE_low (toTrim j hjt)
          · have hjk : j ∈ keep := by
              by_contra hnk; exact hjt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)
            have h1 := hZlE_norm j hjk
            have h2 : l2NormSq (fun c => E_top c j) / ε ^ 2 ≤ 4 * (q : ℝ) := by
              have hnn : 0 ≤ l2NormSq (fun b => Zlater_top b j) / T ^ 2 :=
                div_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
              linarith
            have h3 : l2NormSq (fun c => E_top c j) ≤ 4 * (q : ℝ) * ε ^ 2 :=
              (div_le_iff₀ (sq_pos_of_pos hε0)).mp h2
            simpa [E, hjt] using h3
        · -- `R_l1, R_linf, R_op`
          intro i
          refine Fin.lastCases (fun u hu => ?_) (fun i' u hu => ?_) i
          · -- Top group `Fin.last m'`: `u` is supported on `Fin.natAdd k_low`!
            let u_top : Fin r_top → ℝ := fun a => u (Fin.natAdd k_low a)
            have hu_low0 : ∀ a : Fin k_low, u (Fin.castAdd r_top a) = 0 := fun a =>
              hu (Fin.castAdd r_top a) (by simp [blockOf, Fin.castSucc_ne_last])
            have hu_norm : l2NormSq u = l2NormSq u_top := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin k_low, (u (Fin.castAdd r_top a)) ^ 2 = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_low0 a]; norm_num
              rw [h0, zero_add]
            have hRu : ∀ j : Fin s, ∑ idx : Fin (k_low + r_top), R j idx * u idx =
                ∑ a : Fin r_top, R_top j a * u_top a := fun j => by
              rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin k_low, R j (Fin.castAdd r_top a) * u (Fin.castAdd r_top a) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_low0 a, mul_zero]
              rw [h0, zero_add]
              exact Finset.sum_congr rfl fun a _ => by simp [R, Fin.addCases_right, u_top]
            have hRu_off : ∀ j ∉ keep, ∑ a : Fin r_top, R_top j a * u_top a = 0 := fun j hjk =>
              Finset.sum_eq_zero fun a _ => by rw [hR_supp j hjk a, zero_mul]
            have hsum_abs : ∑ j : Fin s, |∑ idx, R j idx * u idx| =
                ∑ j ∈ keep, |∑ a : Fin r_top, R_top j a * u_top a| := by
              simp_rw [hRu]; symm
              exact Finset.sum_subset (Finset.subset_univ keep) fun j _ hjk => by rw [hRu_off j hjk, abs_zero]
            have hsum_sq : ∑ j : Fin s, (∑ idx, R j idx * u idx) ^ 2 =
                ∑ j ∈ keep, (∑ a : Fin r_top, R_top j a * u_top a) ^ 2 := by
              simp_rw [hRu]; symm
              exact Finset.sum_subset (Finset.subset_univ keep) fun j _ hjk => by rw [hRu_off j hjk]; norm_num
            have hρ_le : min 1 (P / (s : ℝ)) ≤ P / (keep.card : ℝ) := by
              have h1 : min 1 (P / (s : ℝ)) ≤ P / (s : ℝ) := min_le_right _ _
              have h2 : P / (s : ℝ) ≤ P / (keep.card : ℝ) :=
                div_le_div_of_nonneg_left hP_pos.le (by exact_mod_cast hkeep_pos)
                  (by exact_mod_cast (Finset.card_le_univ keep).trans_eq (Fintype.card_fin s))
              exact h1.trans h2
            obtain ⟨hb1, hb2, hb3⟩ := hR_b u_top
            rw [hcard_top, hsum_abs, hsum_sq]
            refine ⟨by simpa [l2Norm, hu_norm] using hb1, fun j => ?_, ?_⟩
            · rw [hRu j]
              by_cases hjk : j ∈ keep
              · calc |∑ a, R_top j a * u_top a|
                    ≤ 2 * Real.sqrt (q : ℝ) * min 1 (P / (s : ℝ)) * l2Norm u_top := hb2 j hjk
                  _ ≤ 2 * Real.sqrt (q : ℝ) * (P / (keep.card : ℝ)) * l2Norm u_top := by
                      have hnn : 0 ≤ 2 * Real.sqrt (q : ℝ) * l2Norm u_top :=
                        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (l2Norm_nonneg _)
                      nlinarith
                  _ = (2 * Real.sqrt (q : ℝ) * P / (keep.card : ℝ)) * l2Norm u := by
                      rw [l2Norm, l2Norm, hu_norm]; ring
              · rw [hRu_off j hjk, abs_zero]
                exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                  (Real.sqrt_nonneg _)) hP_pos.le) (Nat.cast_nonneg _)) (l2Norm_nonneg _)
            · calc ∑ j ∈ keep, (∑ a, R_top j a * u_top a) ^ 2
                  ≤ min 1 (P / (s : ℝ)) * l2NormSq u_top := hb3
                _ ≤ (P / (keep.card : ℝ)) * l2NormSq u := by
                    rw [hu_norm]; exact mul_le_mul_of_nonneg_right hρ_le (l2NormSq_nonneg _)
          · -- Low group `i'.castSucc`: `u` is supported on `Fin.castAdd r_top`!
            let u_low : Fin k_low → ℝ := fun a => u (Fin.castAdd r_top a)
            have hu_top0 : ∀ a : Fin r_top, u (Fin.natAdd k_low a) = 0 := fun a =>
              hu (Fin.natAdd k_low a) (by simp [blockOf, (Fin.castSucc_ne_last i').symm])
            have hu_low_supp : ∀ a : Fin k_low, blockOf' a ≠ i' → u_low a = 0 := fun a hne =>
              hu (Fin.castAdd r_top a) (fun h => hne (Fin.castSucc_injective _ (by simpa [blockOf] using h)))
            have hu_norm : l2NormSq u = l2NormSq u_low := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin r_top, (u (Fin.natAdd k_low a)) ^ 2 = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_top0 a]; norm_num
              rw [h0, add_zero]
            have hRu : ∀ j : Fin s, ∑ idx : Fin (k_low + r_top), R j idx * u idx =
                if hj : j ∈ trim then ∑ a : Fin k_low, R_low (toTrim j hj) a * u_low a else 0 := fun j => by
              rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin r_top, R j (Fin.natAdd k_low a) * u (Fin.natAdd k_low a) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_top0 a, mul_zero]
              rw [h0, add_zero]
              by_cases hjt : j ∈ trim
              · rw [dite_eq_left hjt]; exact Finset.sum_congr rfl fun a _ => by simp [R, Fin.addCases_left, hjt, u_low]
              · rw [dite_eq_right hjt]; exact Finset.sum_eq_zero fun a _ => by simp [R, Fin.addCases_left, hjt]
            obtain ⟨hb1, hb2, hb3⟩ := hR_b_low i' u_low hu_low_supp
            rw [hcard_low i']
            have hsum_abs : ∑ j : Fin s, |∑ idx, R j idx * u idx| =
                ∑ v : Fin s', |∑ a : Fin k_low, R_low v a * u_low a| := by
              simp_rw [hRu]
              have hsub : ∑ j : Fin s, |if hj : j ∈ trim then ∑ a, R_low (toTrim j hj) a * u_low a else 0| =
                  ∑ j ∈ trim, |if hj : j ∈ trim then ∑ a, R_low (toTrim j hj) a * u_low a else 0| := by
                symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by simp [hj]
              rw [hsub]
              exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                (fun v _ => heTrim_mem v)
                (fun v₁ _ v₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun v _ => by simp [heTrim_mem v, htoTrim_eTrim])).symm
            have hsum_sq : ∑ j : Fin s, (∑ idx, R j idx * u idx) ^ 2 =
                ∑ v : Fin s', (∑ a : Fin k_low, R_low v a * u_low a) ^ 2 := by
              simp_rw [hRu]
              have hsub : ∑ j : Fin s, (if hj : j ∈ trim then ∑ a, R_low (toTrim j hj) a * u_low a else 0) ^ 2 =
                  ∑ j ∈ trim, (if hj : j ∈ trim then ∑ a, R_low (toTrim j hj) a * u_low a else 0) ^ 2 := by
                symm; refine Finset.sum_subset (Finset.subset_univ trim) fun j _ hj => by simp [hj]
              rw [hsub]
              exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                (fun v _ => heTrim_mem v)
                (fun v₁ _ v₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun v _ => by simp [heTrim_mem v, htoTrim_eTrim])).symm
            rw [hsum_abs, hsum_sq]
            refine ⟨by simpa [l2Norm, hu_norm] using hb1, fun j => ?_, by simpa [hu_norm] using hb3⟩
            rw [hRu j]
            by_cases hjt : j ∈ trim
            · rw [dite_eq_left hjt]; simpa [l2Norm, hu_norm] using hb2 (toTrim j hjt)
            · rw [dite_eq_right hjt, abs_zero]
              exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                (Real.sqrt_nonneg _)) hP_pos.le) (Nat.cast_nonneg _)) (l2Norm_nonneg _)
        · -- Column norms of `Ynew` ≤ `q`!
          intro idx
          refine Fin.addCases (fun a => ?_) (fun a => ?_) idx
          · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a)) = fun c => Ylow c a :=
              funext fun c => hY_left c a
            simpa [Ylow, hcol] using hY_low_col a
          · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a)) = fun c => Ytop c a :=
              funext fun c => hY_right c a
            simpa [hcol, Yplus', Fin.addCases_left] using hYp' (Fin.castAdd k_prev a)
        · -- Determinant growth telescopes: `(1 + T^2)^{k_low + r_top} B0.det ≤ det(B0 + T^2 Ynew Ynewᵀ)`!
          have hYY_split : (Matrix.of fun c (a : Fin (k_low + r_top)) => ∑ l : Fin s, Xrem l c * R l a) *
              (Matrix.of fun c (a : Fin (k_low + r_top)) => ∑ l : Fin s, Xrem l c * R l a)ᵀ =
              Ylow * Ylowᵀ + Ytop * Ytopᵀ := by
            ext c₁ c₂
            simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
            rw [Fin.sum_univ_add]
            congr 1
            · exact Finset.sum_congr rfl fun a _ => by rw [hY_left c₁ a, hY_left c₂ a]
            · exact Finset.sum_congr rfl fun a _ => by rw [hY_right c₁ a, hY_right c₂ a]
          have hB1_eq : (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus' * Yplus'ᵀ) =
              B0 + (T ^ 2) • (Ytop * Ytopᵀ) := by
            have hYp_split : Yplus' * Yplus'ᵀ = Ytop * Ytopᵀ + Yplus * Yplusᵀ := by
              ext c₁ c₂
              simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Yplus', Matrix.of_apply]
              rw [Fin.sum_univ_add]
              simp only [Fin.addCases_left, Fin.addCases_right]
            rw [hYp_split, smul_add]; dsimp only [B0]; abel
          rw [hYY_split, smul_add, pow_add]
          have h1 := hdet_low
          rw [hB1_eq] at h1
          have hmul : (1 + T ^ 2) ^ k_low * ((1 + T ^ 2) ^ r_top * B0.det) ≤
              (1 + T ^ 2) ^ k_low * (B0 + (T ^ 2) • (Ytop * Ytopᵀ)).det :=
            mul_le_mul_of_nonneg_left hdet_top (by positivity)
          have hcomm : B0 + ((T ^ 2) • (Ylow * Ylowᵀ) + (T ^ 2) • (Ytop * Ytopᵀ)) =
              B0 + (T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Ylow * Ylowᵀ) := by abel
          rw [hcomm]; linarith
  -- Apply `hrec` with `k_prev = 0` and empty `Yplus`!
  let Y0 : Matrix (Fin q) (Fin 0) ℝ := Matrix.of fun _ a => a.elim0
  obtain ⟨m, groupOf, k, blockOf, R, Z, _, E,
    hgrp_pos, hgrp_rat, _, hR_bd, hZ_lt, hfac, hZR, _, hER, hZd_norm, hZtot_norm,
    hE_norm, hR_b, hY_col, hdet⟩ := hrec n X hX 0 Y0 (fun a => a.elim0)
  let Y : Matrix (Fin q) (Fin k) ℝ := Matrix.of fun c a => ∑ l : Fin n, X l c * R l a
  have hY0_zero : Y0 * Y0ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  have hB0_det : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Y0 * Y0ᵀ)).det = (ε ^ 2) ^ q := by
    rw [hY0_zero, smul_zero, add_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdet' : (1 + T ^ 2) ^ k * (ε ^ 2) ^ q ≤
      ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Y * Yᵀ)).det := by
    rw [← hB0_det]
    simpa [hY0_zero] using hdet
  refine ⟨{
    m := m
    groupOf := groupOf
    grpCard := fun i => (Finset.univ.filter (fun j => groupOf j = i)).card
    grpCard_eq := fun _ => rfl
    grpCard_pos := hgrp_pos
    grpCard_ratio := hgrp_rat
    r := fun i => (Finset.univ.filter (fun a : Fin k => blockOf a = i)).card
    k := k
    k_eq := by
      have h := Finset.card_eq_sum_card_fiberwise (f := blockOf) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using h
    blockOf := blockOf
    blockCard := fun _ => rfl
    R := R
    Z := Z
    E := E
    R_block_diag := hR_bd
    Z_lower_tri := hZ_lt
    factor := fun j c => by simpa [Finset.sum_empty] using hfac j c
    ZR_id := hZR
    ER_zero := hER
    Z_diag_norm := hZd_norm
    Z_full_norm := fun j => by simpa [l2NormSq] using hZtot_norm j
    E_norm := hE_norm
    R_l1 := fun i u hu => (hR_b i u hu).1
    R_linf := fun i u hu => (hR_b i u hu).2.1
    R_op := fun i u hu => (hR_b i u hu).2.2
    rank_bound := eq_rank_of_det_bound hε0 (by linarith) Y hY_col hdet' }⟩

end SharpSteinitz

