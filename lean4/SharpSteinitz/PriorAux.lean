module

public import SharpSteinitz.LocalRep
public import SharpSteinitz.ExtractExt
public import SharpSteinitz.Profiles
public import SharpSteinitz.Hats
public import SharpSteinitz.Periods
public import SharpSteinitz.Games
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Section 8 Foundations (`PriorAux`): Symmetric-Law Reduction, Augmented Spaces, Dual Norms, Log-Star Recursion, and Separated Candidate Grids

Reusable analytic and combinatorial machinery shared by Section 8 (`Prior.lean`) and Sections 9–14
(`Bands.lean`, `LargeBand.lean`, `SmallBand.lean`, `JointGame.lean`, `SummingTests.lean`):
1. **Symmetric-Law Reduction (`eq:sym`)**: `symAvgLaw`, `symMixLaw`, `pricePhi''_le_four_mul`,
   `eq_sym`, `costCb_sym_le`, `costIb_sym_le`, and sign-reversal invariance `costCb_sym_lawNeg`.
2. **Augmented Space (`eq:augmented`)**: `augExtSpace`, `augSubspace`, `augSuffixSubspace`,
   exact `finrank`, `extGamma_aug_le_top`, `extGamma_aug_eq_bot`, and positive-definiteness transfer.
3. **Dual Seminorm `dualNormK` & Terminal Allowance**: `dualNormK`, compactness attainment,
   subadditivity/convexity, conditional Jensen at arbitrary stopping times, `terminal_allowance_adjust`,
   `dualNormK_aug_suffix` (`eq:suffix`), and `single_input_residual_bound` (`eq:residual`).
4. **Log-Star Recursion, Rank Bound `k ≤ 2 q`, and Universal Finite Candidate Grids**:
   `priorR`, `priorDepth`, `priorDepth_le_logStar`, `rank_le_two_q_of_det_bound`, and
   `exists_finite_grid_avoiding` / `greedy_choose_from_grid`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Symmetric-Law Reduction (`eq:sym`) -/

/-- Symmetrized reference law `ν₀ = (ν + lawNeg ν) / 2` (zero mean, identical `lawU`). -/
noncomputable def symAvgLaw {d : ℕ} (ν : Fin d × Bool → ℝ) : Fin d × Bool → ℝ :=
  fun s => (ν s + lawNeg ν s) / 2

/-- Half-mixed comparison law `μ̃ = (μ + lawNeg ν) / 2` (`lawMean μ̃ = (lawMean μ - lawMean ν) / 2`). -/
noncomputable def symMixLaw {d : ℕ} (ν μ : Fin d × Bool → ℝ) : Fin d × Bool → ℝ :=
  fun s => (μ s + lawNeg ν s) / 2

lemma isProbVec_symMixLaw {d : ℕ} {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) : IsProbVec (symMixLaw ν μ) := by
  have hneg := isProbVec_lawNeg hν
  refine ⟨fun s => div_nonneg (add_nonneg (hμ.1 s) (hneg.1 s)) (by norm_num), ?_⟩
  unfold symMixLaw
  rw [← Finset.sum_div, Finset.sum_add_distrib, hμ.2, hneg.2]; norm_num

lemma isProbVec_symAvgLaw {d : ℕ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    IsProbVec (symAvgLaw ν) := isProbVec_symMixLaw hν hν

lemma lawMean_symMixLaw {d : ℕ} (ν μ : Fin d × Bool → ℝ) :
    lawMean (symMixLaw ν μ) = (1 / 2 : ℝ) • (lawMean μ - lawMean ν) := by
  ext j
  simp only [lawMean, symMixLaw, lawNeg, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Bool.not_true,
    Bool.not_false]
  ring

lemma lawMean_symAvgLaw {d : ℕ} (ν : Fin d × Bool → ℝ) :
    lawMean (symAvgLaw ν) = 0 := by
  change lawMean (symMixLaw ν ν) = 0
  rw [lawMean_symMixLaw, sub_self, smul_zero]

lemma lawU_symAvgLaw {d : ℕ} (ν : Fin d × Bool → ℝ) :
    lawU (symAvgLaw ν) = lawU ν := by
  ext j
  simp only [lawU, lawUnsigned, symAvgLaw, lawNeg, Bool.not_true, Bool.not_false]
  ring

lemma lawNeg_symAvgLaw {d : ℕ} (ν : Fin d × Bool → ℝ) :
    lawNeg (symAvgLaw ν) = symAvgLaw ν := by
  ext ⟨j, b⟩
  cases b <;> simp [lawNeg, symAvgLaw] <;> ring

lemma priceEntropy_lawNeg_sym {d : ℕ} (ν μ : Fin d × Bool → ℝ) :
    priceEntropy (symAvgLaw ν) (lawNeg μ) = priceEntropy (symAvgLaw ν) μ := by
  unfold priceEntropy
  let e : Equiv.Perm (Fin d × Bool) :=
    { toFun := fun p => (p.1, !p.2)
      invFun := fun p => (p.1, !p.2)
      left_inv := fun ⟨j, b⟩ => by simp
      right_inv := fun ⟨j, b⟩ => by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨j, b⟩ _ => ?_
  have hsym : symAvgLaw ν (j, !b) = symAvgLaw ν (j, b) := by
    have := congrFun (lawNeg_symAvgLaw ν) (j, b)
    simpa [lawNeg] using this
  simp [e, lawNeg, hsym]

lemma costCb_sym_lawNeg {d m : ℕ} (E : ExtSpace d m) (b : ℝ)
    (H K : Submodule ℝ (Fin m → ℝ)) (ν μ : Fin d × Bool → ℝ) :
    costCb E b H K (symAvgLaw ν) (lawNeg μ) = costCb E b H K (symAvgLaw ν) μ := by
  unfold costCb; rw [priceEntropy_lawNeg_sym]

lemma pricePhi''_antitone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    pricePhi'' y ≤ pricePhi'' x := by
  unfold pricePhi''
  have hy : 1 ≤ y := hx.trans hxy
  have hGx : 0 < priceG x := priceG_pos hx
  have hGy : priceG x ≤ priceG y := by
    unfold priceG; linarith [Real.log_le_log (by linarith) hxy]
  have hmul : x * (priceG x) ^ 2 ≤ y * (priceG y) ^ 2 :=
    mul_le_mul hxy (pow_le_pow_left₀ hGx.le hGy 2) (sq_nonneg _) (by linarith)
  exact inv_anti₀ (mul_pos (by linarith) (sq_pos_of_pos hGx)) hmul

/-- Key scalar comparison in `eq:sym`: for `x ≥ 2` and `y ≥ max 2 (x / 2)`,
`pricePhi'' y ≤ 4 * pricePhi'' x` (since `2 * (1 + log 2 / (1 + log 2))^2 < 4`). -/
lemma pricePhi''_le_four_mul {x y : ℝ} (hx : 2 ≤ x) (hy2 : 2 ≤ y) (hyx : x / 2 ≤ y) :
    pricePhi'' y ≤ 4 * pricePhi'' x := by
  have hx1 : 1 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hGy_ge : 1 + Real.log 2 ≤ priceG y := by
    unfold priceG; linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy2]
  have hGy_pos : 0 < priceG y := priceG_pos hy1
  have hGx_pos : 0 < priceG x := priceG_pos hx1
  have hGx_le : priceG x ≤ priceG y + Real.log 2 := by
    unfold priceG
    have hx_le_2y : x ≤ 2 * y := by linarith
    have hlog := Real.log_le_log (by linarith : 0 < x) hx_le_2y
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog
    linarith
  have hratio : priceG x ≤ (1.41 : ℝ) * priceG y := by
    have h1 : Real.log 2 ≤ (0.41 : ℝ) * (1 + Real.log 2) := by nlinarith
    nlinarith
  have hsq : (priceG x) ^ 2 ≤ 2 * (priceG y) ^ 2 := by
    have h1 : (priceG x) ^ 2 ≤ ((1.41 : ℝ) * priceG y) ^ 2 :=
      pow_le_pow_left₀ hGx_pos.le hratio 2
    have h2 : ((1.41 : ℝ) * priceG y) ^ 2 = (1.41 : ℝ) ^ 2 * (priceG y) ^ 2 := by ring
    rw [h2] at h1
    nlinarith [sq_nonneg (priceG y)]
  unfold pricePhi''
  rw [show 4 * (x * (priceG x) ^ 2)⁻¹ = 4 / (x * (priceG x) ^ 2) by ring,
    ← one_div, div_le_div_iff₀ (mul_pos (by linarith) (sq_pos_of_pos hGy_pos))
      (mul_pos (by linarith) (sq_pos_of_pos hGx_pos))]
  have hxy2 : x ≤ 2 * y := by linarith
  have hprod : x * (priceG x) ^ 2 ≤ (2 * y) * (2 * (priceG y) ^ 2) :=
    mul_le_mul hxy2 hsq (sq_nonneg _) (by linarith)
  linarith

/-- **Symmetric-law entropy contraction (`eq:sym`, Section 8.1)**:
`priceEntropy (symAvgLaw ν) (symMixLaw ν μ) ≤ priceEntropy ν μ` with exact constant `1`! -/
theorem eq_sym {d : ℕ} {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    priceEntropy (symAvgLaw ν) (symMixLaw ν μ) ≤ priceEntropy ν μ := by
  unfold priceEntropy
  refine Finset.sum_le_sum fun s _ => ?_
  have hneg := isProbVec_lawNeg hν
  let x : ℝ := 2 + (d : ℝ) * ν s
  let x' : ℝ := 2 + (d : ℝ) * lawNeg ν s
  let y : ℝ := 2 + (d : ℝ) * μ s
  have hx : 2 ≤ x := by dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 s)]
  have hx' : 2 ≤ x' := by dsimp only [x']; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hneg.1 s)]
  have hy : 2 ≤ y := by dsimp only [y]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 s)]
  have hxa : 2 + (d : ℝ) * symAvgLaw ν s = (x + x') / 2 := by dsimp only [symAvgLaw, x, x']; ring
  have hya : 2 + (d : ℝ) * symMixLaw ν μ s = (y + x') / 2 := by dsimp only [symMixLaw, y, x']; ring
  rw [hxa, hya, phiRem_eq_integral (by linarith) (by linarith), phiRem_eq_integral (by linarith) (by linarith)]
  have hint_cont : ∀ (a b : ℝ), 1 ≤ a → 1 ≤ b →
      IntervalIntegrable (fun t => (1 - t) * pricePhi'' (a + t * (b - a)) * (b - a) ^ 2)
        MeasureTheory.volume 0 1 := fun a b ha hb => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hseg : 1 ≤ a + t * (b - a) := by nlinarith [ht.1, ht.2]
    have hcont_seg : Continuous (fun s : ℝ => a + s * (b - a)) := by fun_prop
    have hphi2 : ContinuousAt pricePhi'' (a + t * (b - a)) := by
      unfold pricePhi'' priceG
      have hG0 : 1 + Real.log (a + t * (b - a)) ≠ 0 := (priceG_pos hseg).ne'
      have h0 : a + t * (b - a) ≠ 0 := by linarith
      exact (continuousAt_id.mul ((continuousAt_const.add (Real.continuousAt_log h0)).pow 2)).inv₀
        (mul_ne_zero h0 (pow_ne_zero 2 hG0))
    exact (((continuousAt_const.sub continuousAt_id).mul
      (ContinuousAt.comp (f := fun s : ℝ => a + s * (b - a)) (g := pricePhi'') hphi2 hcont_seg.continuousAt)).mul
      continuousAt_const).continuousWithinAt
  refine intervalIntegral.integral_mono_on zero_le_one
    (hint_cont ((x + x') / 2) ((y + x') / 2) (by linarith) (by linarith))
    (hint_cont x y (by linarith) (by linarith)) fun t ht => ?_
  have hdiff : (y + x') / 2 - (x + x') / 2 = (y - x) / 2 := by ring
  rw [hdiff]
  have hseg_old : 2 ≤ x + t * (y - x) := by nlinarith [ht.1, ht.2]
  have hseg_new_eq : (x + x') / 2 + t * ((y - x) / 2) = (x + t * (y - x) + x') / 2 := by ring
  rw [hseg_new_eq]
  have hphi_le : pricePhi'' ((x + t * (y - x) + x') / 2) ≤ 4 * pricePhi'' (x + t * (y - x)) :=
    pricePhi''_le_four_mul hseg_old (by linarith) (by linarith)
  have hsq : ((y - x) / 2) ^ 2 = (1 / 4 : ℝ) * (y - x) ^ 2 := by ring
  rw [hsq]
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le h1t)
    (by positivity : 0 ≤ (1 / 4 : ℝ) * (y - x) ^ 2)
  change (1 - t) * pricePhi'' ((x + t * (y - x) + x') / 2) * ((1 / 4 : ℝ) * (y - x) ^ 2) ≤
    (1 - t) * pricePhi'' (x + t * (y - x)) * (y - x) ^ 2
  linarith only [hmul, show (1 - t) * (4 * pricePhi'' (x + t * (y - x))) * ((1 / 4 : ℝ) * (y - x) ^ 2) =
    (1 - t) * pricePhi'' (x + t * (y - x)) * (y - x) ^ 2 by ring]

lemma costCb_sym_le {d m : ℕ} (E : ExtSpace d m) {b : ℝ} (hb : 0 ≤ b)
    (H K : Submodule ℝ (Fin m → ℝ)) {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    costCb E b H K (symAvgLaw ν) (symMixLaw ν μ) ≤ costCb E b H K ν μ := by
  unfold costCb
  rw [lawU_symAvgLaw]
  have hE := eq_sym hν hμ
  nlinarith

lemma costIb_sym_le {d m : ℕ} (E : ExtSpace d m) {b : ℝ} (hb : 0 ≤ b)
    (H K : Submodule ℝ (Fin m → ℝ)) {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    costIb E b H K (symAvgLaw ν) (symMixLaw ν μ) ≤ costIb E b H K ν μ := by
  unfold costIb
  rw [lawU_symAvgLaw]
  have hE := eq_sym hν hμ
  nlinarith

/-! ### Part 2: Augmented Coefficient Space (`eq:augmented`) -/

/-- Left projection `Fin (m + k) → Fin m`. -/
def augLeft {m k : ℕ} (x : Fin (m + k) → ℝ) : Fin m → ℝ :=
  fun i => x (Fin.castAdd k i)

/-- Right projection `Fin (m + k) → Fin k`. -/
def augRight {m k : ℕ} (x : Fin (m + k) → ℝ) : Fin k → ℝ :=
  fun a => x (Fin.natAdd m a)

/-- Direct-sum constructor `(w, z) ↦ Fin.addCases w z : Fin (m + k) → ℝ`. -/
def augJoin {m k : ℕ} (w : Fin m → ℝ) (z : Fin k → ℝ) : Fin (m + k) → ℝ :=
  Fin.addCases w z

lemma augLeft_augJoin {m k : ℕ} (w : Fin m → ℝ) (z : Fin k → ℝ) :
    augLeft (augJoin w z) = w := funext fun i => by simp [augLeft, augJoin]

lemma augRight_augJoin {m k : ℕ} (w : Fin m → ℝ) (z : Fin k → ℝ) :
    augRight (augJoin w z) = z := funext fun a => by simp [augRight, augJoin]

lemma augJoin_augLeft_augRight {m k : ℕ} (x : Fin (m + k) → ℝ) :
    augJoin (augLeft x) (augRight x) = x :=
  funext (Fin.addCases (fun i => by simp [augLeft, augJoin]) (fun a => by simp [augRight, augJoin]))

lemma augJoin_add {m k : ℕ} (w₁ w₂ : Fin m → ℝ) (z₁ z₂ : Fin k → ℝ) :
    augJoin (w₁ + w₂) (z₁ + z₂) = augJoin w₁ z₁ + augJoin w₂ z₂ :=
  funext (Fin.addCases (fun i => by simp [augJoin]) (fun a => by simp [augJoin]))

lemma augJoin_smul {m k : ℕ} (t : ℝ) (w : Fin m → ℝ) (z : Fin k → ℝ) :
    augJoin (t • w) (t • z) = t • augJoin w z :=
  funext (Fin.addCases (fun i => by simp [augJoin]) (fun a => by simp [augJoin]))

lemma augJoin_zero {m k : ℕ} : augJoin (0 : Fin m → ℝ) (0 : Fin k → ℝ) = 0 :=
  funext (Fin.addCases (fun i => by simp [augJoin]) (fun a => by simp [augJoin]))

/-- Linear map `Φ(w, z) = w + S (Y z)` from `Fin (m + k) → ℝ` to `Fin m → ℝ` (`eq:augmented`). -/
def augPhi {m q k : ℕ} (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y : Matrix (Fin q) (Fin k) ℝ) : (Fin (m + k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x := augLeft x + S (Y.mulVec (augRight x))
  map_add' x y := by
    have hL : augLeft (x + y) = augLeft x + augLeft y := rfl
    have hR : augRight (x + y) = augRight x + augRight y := rfl
    rw [hL, hR, Matrix.mulVec_add, map_add]; abel
  map_smul' t x := by
    have hL : augLeft (t • x) = t • augLeft x := rfl
    have hR : augRight (t • x) = t • augRight x := rfl
    rw [hL, hR, Matrix.mulVec_smul, map_smul, RingHom.id_apply, smul_add]

lemma augPhi_augJoin {m q k : ℕ} (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y : Matrix (Fin q) (Fin k) ℝ) (w : Fin m → ℝ) (z : Fin k → ℝ) :
    augPhi S Y (augJoin w z) = w + S (Y.mulVec z) := by
  simp [augPhi, augLeft_augJoin, augRight_augJoin]

/-- Matrix representation `Φ_mat : Matrix (Fin m) (Fin (m + k)) ℝ` of `augPhi S Y`. -/
def augPhiMat {m q k : ℕ} (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y : Matrix (Fin q) (Fin k) ℝ) : Matrix (Fin m) (Fin (m + k)) ℝ :=
  Matrix.of fun i j => augPhi S Y (Pi.single j 1) i

lemma augPhiMat_mulVec {m q k : ℕ} (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Y : Matrix (Fin q) (Fin k) ℝ) (x : Fin (m + k) → ℝ) :
    (augPhiMat S Y).mulVec x = augPhi S Y x := by
  have hx : x = ∑ j : Fin (m + k), x j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, augPhiMat, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Right-block diagonal penalty matrix `diag(0_m, wPen • I_k)` on `Fin (m + k)`. -/
def augPenMat (m k : ℕ) (wPen : ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  Matrix.diagonal (Fin.addCases (fun _ => (0 : ℝ)) (fun _ => wPen))

lemma augPenMat_quad {m k : ℕ} (wPen : ℝ) (x : Fin (m + k) → ℝ) :
    dotProduct x ((augPenMat m k wPen).mulVec x) = wPen * l2NormSq (augRight x) := by
  unfold augPenMat l2NormSq augRight dotProduct
  simp only [Matrix.mulVec_diagonal]
  rw [Fin.sum_univ_add]
  have hL : ∑ i : Fin m, x (Fin.castAdd k i) * (Fin.addCases (fun _ => (0 : ℝ)) (fun _ => wPen) (Fin.castAdd k i) *
      x (Fin.castAdd k i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  rw [hL, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by simp [Fin.addCases_right]; ring

lemma augPenMat_posSemidef {m k : ℕ} {wPen : ℝ} (hw : 0 ≤ wPen) :
    (augPenMat m k wPen).PosSemidef := by
  rw [augPenMat, Matrix.posSemidef_diagonal_iff]
  exact Fin.addCases (fun _ => by simp) (fun _ => by simp [hw])

/-- Augmented extended space `E_hat` (`eq:augmented`, Section 8.2 & Sections 10–14):
`V_hat = E.V * Φ_mat`, `Λ_hat = Φ_matᵀ * E.Λ * Φ_mat + diag(0_m, wPen • I_k)`. -/
def augExtSpace {d m q k : ℕ} (E : ExtSpace d m)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) : ExtSpace d (m + k) where
  V := E.V * augPhiMat S Y
  Λ := (augPhiMat S Y)ᵀ * E.Λ * augPhiMat S Y + augPenMat m k wPen
  hΛ := by
    have h1 : ((augPhiMat S Y)ᵀ * E.Λ * augPhiMat S Y).PosSemidef := by
      simpa only [real_conjTranspose_eq_transpose, Matrix.mul_assoc] using
        E.hΛ.conjTranspose_mul_mul_same (augPhiMat S Y)
    exact h1.add (augPenMat_posSemidef hw.le)
  hNorm := fun x hx => by
    by_contra h
    push Not at h
    have hV0 : E.V.mulVec (augPhi S Y x) = 0 := by
      rw [← augPhiMat_mulVec, Matrix.mulVec_mulVec]; exact h.1
    have hquad_eq : dotProduct x (((augPhiMat S Y)ᵀ * E.Λ * augPhiMat S Y + augPenMat m k wPen).mulVec x) =
        dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) + wPen * l2NormSq (augRight x) := by
      rw [Matrix.add_mulVec, dotProduct_add, augPenMat_quad]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, augPhiMat_mulVec]
    have hQ1 : 0 ≤ dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) := by
      simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (augPhi S Y x)
    have hQ2 : 0 ≤ wPen * l2NormSq (augRight x) := mul_nonneg hw.le (l2NormSq_nonneg _)
    have hQ_le0 : dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) + wPen * l2NormSq (augRight x) ≤ 0 := by
      rw [← hquad_eq]; exact h.2
    have hR0 : l2NormSq (augRight x) = 0 := by nlinarith
    have hRight0 : augRight x = 0 := by
      ext a
      have ha : (augRight x a) ^ 2 ≤ 0 := by
        have hle := Finset.single_le_sum (f := fun b : Fin k => (augRight x b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        unfold l2NormSq at hR0; linarith
      exact sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _))
    have hPhi_eq : augPhi S Y x = augLeft x := by
      simp [augPhi, hRight0]
    have hLeft0 : augLeft x = 0 := by
      by_contra hne
      rcases E.hNorm (augLeft x) hne with hVn | hΛp
      · exact hVn (hPhi_eq ▸ hV0)
      · rw [hPhi_eq] at hQ_le0; linarith
    exact hx (by rw [← augJoin_augLeft_augRight x, hLeft0, hRight0, augJoin_zero])

lemma augExtSpace_V_mulVec {d m q k : ℕ} (E : ExtSpace d m)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) (x : Fin (m + k) → ℝ) :
    (augExtSpace E S Y wPen hw).V.mulVec x = E.V.mulVec (augPhi S Y x) := by
  dsimp only [augExtSpace]; rw [← Matrix.mulVec_mulVec, augPhiMat_mulVec]

lemma augExtSpace_quad {d m q k : ℕ} (E : ExtSpace d m)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) (x : Fin (m + k) → ℝ) :
    dotProduct x ((augExtSpace E S Y wPen hw).Λ.mulVec x) =
      dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) + wPen * l2NormSq (augRight x) := by
  dsimp only [augExtSpace]
  rw [Matrix.add_mulVec, dotProduct_add, augPenMat_quad]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, augPhiMat_mulVec]

lemma augExtSpace_seminorm_bounds {d m q k : ℕ} (E : ExtSpace d m)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) (x : Fin (m + k) → ℝ) :
    extSeminorm E (augPhi S Y x) ≤ extSeminorm (augExtSpace E S Y wPen hw) x ∧
    Real.sqrt wPen * l2Norm (augRight x) ≤ extSeminorm (augExtSpace E S Y wPen hw) x := by
  have hq := augExtSpace_quad E S Y wPen hw x
  have h1 : 0 ≤ dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) := by
    simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (augPhi S Y x)
  have h2 : 0 ≤ wPen * l2NormSq (augRight x) := mul_nonneg hw.le (l2NormSq_nonneg _)
  constructor
  · unfold extSeminorm; rw [hq]; exact Real.sqrt_le_sqrt (by linarith)
  · unfold extSeminorm l2Norm; rw [hq, ← Real.sqrt_mul hw.le]; exact Real.sqrt_le_sqrt (by linarith)

/-- Direct-sum subspace `K ⊕ U ⊆ Fin (m + k) → ℝ`. -/
def augSubspace {m k : ℕ} (K : Submodule ℝ (Fin m → ℝ))
    (U : Submodule ℝ (Fin k → ℝ)) : Submodule ℝ (Fin (m + k) → ℝ) where
  carrier := {x | augLeft x ∈ K ∧ augRight x ∈ U}
  add_mem' ha hb := ⟨K.add_mem ha.1 hb.1, U.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨K.zero_mem, U.zero_mem⟩
  smul_mem' t _ hx := ⟨K.smul_mem t hx.1, U.smul_mem t hx.2⟩

lemma mem_augSubspace {m k : ℕ} {K : Submodule ℝ (Fin m → ℝ)}
    {U : Submodule ℝ (Fin k → ℝ)} {x : Fin (m + k) → ℝ} :
    x ∈ augSubspace K U ↔ augLeft x ∈ K ∧ augRight x ∈ U := Iff.rfl

lemma augJoin_mem_augSubspace {m k : ℕ} {K : Submodule ℝ (Fin m → ℝ)}
    {U : Submodule ℝ (Fin k → ℝ)} {w : Fin m → ℝ} {z : Fin k → ℝ} :
    augJoin w z ∈ augSubspace K U ↔ w ∈ K ∧ z ∈ U := by
  simp [mem_augSubspace, augLeft_augJoin, augRight_augJoin]

lemma augSubspace_mono {m k : ℕ} {K₁ K₂ : Submodule ℝ (Fin m → ℝ)}
    {U₁ U₂ : Submodule ℝ (Fin k → ℝ)} (hK : K₁ ≤ K₂) (hU : U₁ ≤ U₂) :
    augSubspace K₁ U₁ ≤ augSubspace K₂ U₂ := fun _ hx => ⟨hK hx.1, hU hx.2⟩

lemma augSubspace_finrank {m k : ℕ} (K : Submodule ℝ (Fin m → ℝ))
    (U : Submodule ℝ (Fin k → ℝ)) :
    Module.finrank ℝ (augSubspace K U) = Module.finrank ℝ K + Module.finrank ℝ U := by
  let e : (K × U) ≃ₗ[ℝ] augSubspace K U :=
    { toFun := fun p => ⟨augJoin p.1.1 p.2.1, augJoin_mem_augSubspace.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun x => (⟨augLeft x.1, x.2.1⟩, ⟨augRight x.1, x.2.2⟩)
      map_add' := fun p q => Subtype.ext (augJoin_add p.1.1 q.1.1 p.2.1 q.2.1)
      map_smul' := fun t p => Subtype.ext (augJoin_smul t p.1.1 p.2.1)
      left_inv := fun ⟨⟨w, _⟩, ⟨z, _⟩⟩ => Prod.ext (Subtype.ext (augLeft_augJoin w z)) (Subtype.ext (augRight_augJoin w z))
      right_inv := fun ⟨x, _⟩ => Subtype.ext (augJoin_augLeft_augRight x) }
  rw [← e.finrank_eq, Module.finrank_prod]

/-- Price upper comparison for the top augmented space: `extGamma E_hat (K ⊕ ⊤) u ≤ extGamma E H u`
(`eq:augmented`, Section 8.2 & Section 13.2). -/
theorem extGamma_aug_le_top {d m q k : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (Y : Matrix (Fin q) (Fin k) ℝ) (wPen : ℝ) (hw : 0 < wPen)
    {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    extGamma (augExtSpace E S Y wPen hw) (augSubspace K ⊤) u ≤ extGamma E H u :=
  extGamma_le_of_output_preserving hd (augExtSpace E S Y wPen hw) E (augSubspace K ⊤) H (augPhi S Y)
    (fun x hx => H.add_mem (hKH hx.1) (hSH _))
    (fun x _ => (augExtSpace_V_mulVec E S Y wPen hw x).symm)
    (fun x _ => by
      rw [augExtSpace_quad]; linarith [mul_nonneg hw.le (l2NormSq_nonneg (augRight x))])
    hu

/-- Price exact equality for the bottom augmented space: `extGamma E_hat (K ⊕ ⊥) u = extGamma E K u`. -/
theorem extGamma_aug_eq_bot {d m q k : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (K : Submodule ℝ (Fin m → ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    extGamma (augExtSpace E S Y wPen hw) (augSubspace K ⊥) u = extGamma E K u := by
  apply le_antisymm
  · exact extGamma_le_of_output_preserving hd (augExtSpace E S Y wPen hw) E (augSubspace K ⊥) K (augPhi S Y)
      (fun x hx => by
        have hz : augRight x = 0 := (Submodule.mem_bot ℝ).mp hx.2
        have hphi : augPhi S Y x = augLeft x := by simp [augPhi, hz]
        rw [hphi]; exact hx.1)
      (fun x _ => (augExtSpace_V_mulVec E S Y wPen hw x).symm)
      (fun x _ => by
        rw [augExtSpace_quad]; linarith [mul_nonneg hw.le (l2NormSq_nonneg (augRight x))])
      hu
  · let emb : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + k) → ℝ) :=
      { toFun := fun w => augJoin w 0
        map_add' := fun w₁ w₂ => by rw [← augJoin_add, add_zero]
        map_smul' := fun t w => by simp [← augJoin_smul] }
    exact extGamma_le_of_output_preserving hd E (augExtSpace E S Y wPen hw) K (augSubspace K ⊥) emb
      (fun w hwK => augJoin_mem_augSubspace.mpr ⟨hwK, Submodule.zero_mem _⟩)
      (fun w _ => by
        dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [augExtSpace_V_mulVec, augPhi_augJoin, Matrix.mulVec_zero, map_zero, add_zero])
      (fun w _ => by
        dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [augExtSpace_quad, augPhi_augJoin, augRight_augJoin, Matrix.mulVec_zero, map_zero, add_zero]
        have h0 : l2NormSq (0 : Fin k → ℝ) = 0 := by unfold l2NormSq; simp
        rw [h0, mul_zero, add_zero])
      hu

/-- Suffix subspace `U_i = {z : Fin k → ℝ | ∀ a, (blockOf a).1 < i → z a = 0}` in coefficient space. -/
def augSuffixSubspace {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) (i : ℕ) :
    Submodule ℝ (Fin k → ℝ) where
  carrier := {z | ∀ a : Fin k, (blockOf a).1 < i → z a = 0}
  add_mem' ha hb a hlt := by simp [ha a hlt, hb a hlt]
  zero_mem' _ _ := rfl
  smul_mem' t _ hz a hlt := by simp [hz a hlt]

lemma augSuffixSubspace_antitone {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) {i j : ℕ} (hij : i ≤ j) :
    augSuffixSubspace blockOf j ≤ augSuffixSubspace blockOf i :=
  fun _ hz a hlt => hz a (lt_of_lt_of_le hlt hij)

lemma augSuffixSubspace_zero {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) :
    augSuffixSubspace blockOf 0 = ⊤ := by
  ext z; simp [augSuffixSubspace]

lemma augSuffixSubspace_last {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) :
    augSuffixSubspace blockOf m_grp = ⊥ := by
  ext z; simp only [augSuffixSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot]
  exact ⟨fun h => funext fun a => h a (blockOf a).2, fun h a _ => by rw [h]; rfl⟩

lemma augSuffixSubspace_finrank {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) (i : ℕ) :
    Module.finrank ℝ (augSuffixSubspace blockOf i) =
      (Finset.univ.filter fun a : Fin k => i ≤ (blockOf a).1).card := by
  let S : Finset (Fin k) := Finset.univ.filter fun a : Fin k => i ≤ (blockOf a).1
  let e : (S → ℝ) ≃ₗ[ℝ] augSuffixSubspace blockOf i :=
    { toFun := fun f =>
        ⟨fun a => if h : a ∈ S then f ⟨a, h⟩ else 0, fun a hlt => by
          have hna : a ∉ S := by simp [S]; omega
          simp only [hna, ↓reduceDIte]⟩
      invFun := fun z p => z.1 p.1
      map_add' := fun f g => Subtype.ext (funext fun a => by dsimp; split_ifs <;> simp)
      map_smul' := fun t f => Subtype.ext (funext fun a => by dsimp; split_ifs <;> simp)
      left_inv := fun f => funext fun ⟨a, ha⟩ => by simp [ha]
      right_inv := fun ⟨z, hz⟩ => Subtype.ext (funext fun a => by
        by_cases ha : a ∈ S
        · simp [ha]
        · have hlt : (blockOf a).1 < i := by simp [S] at ha; omega
          simp [ha, hz a hlt]) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

lemma augSuffixSubspace_finrank_step {k m_grp : ℕ} (blockOf : Fin k → Fin m_grp) (i : Fin m_grp) :
    Module.finrank ℝ (augSuffixSubspace blockOf i.1) =
      Module.finrank ℝ (augSuffixSubspace blockOf (i.1 + 1)) +
      (Finset.univ.filter fun a : Fin k => blockOf a = i).card := by
  rw [augSuffixSubspace_finrank, augSuffixSubspace_finrank]
  have hdisj : Disjoint (Finset.univ.filter fun a : Fin k => i.1 + 1 ≤ (blockOf a).1)
      (Finset.univ.filter fun a : Fin k => blockOf a = i) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := congrArg Fin.val (Finset.mem_filter.mp h2).2
    omega
  have hunion : (Finset.univ.filter fun a : Fin k => i.1 + 1 ≤ (blockOf a).1) ∪
      (Finset.univ.filter fun a : Fin k => blockOf a = i) =
      (Finset.univ.filter fun a : Fin k => i.1 ≤ (blockOf a).1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · omega
      · rw [h]
    · intro h
      by_cases hEq : (blockOf a).1 = i.1
      · exact Or.inr (Fin.ext hEq)
      · exact Or.inl (by omega)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ### Part 3: Dual Seminorm `dualNormK`, Positive Definiteness, and Terminal Allowance -/

/-- Positive definiteness of `E.Λ` restricted to `K` (the premise of Proposition 9 and Sections 12–13;
vacuously true when `K = ⊥`). -/
def PosDefOnΛ {d m : ℕ} (E : ExtSpace d m) (K : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∀ w ∈ K, w ≠ 0 → 0 < dotProduct w (E.Λ.mulVec w)

lemma posDefOnΛ_bot {d m : ℕ} (E : ExtSpace d m) : PosDefOnΛ E ⊥ :=
  fun _ hw hne => (hne ((Submodule.mem_bot ℝ).mp hw)).elim

lemma posDefOnΛ_mono {d m : ℕ} {E : ExtSpace d m} {K₁ K₂ : Submodule ℝ (Fin m → ℝ)}
    (h : K₁ ≤ K₂) (hK₂ : PosDefOnΛ E K₂) : PosDefOnΛ E K₁ :=
  fun w hw hne => hK₂ w (h hw) hne

lemma posDefOnΛ_aug {d m q k : ℕ} (E : ExtSpace d m) {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (U : Submodule ℝ (Fin k → ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    (wPen : ℝ) (hw : 0 < wPen) :
    PosDefOnΛ (augExtSpace E S Y wPen hw) (augSubspace K U) := by
  intro x hx hne
  rw [augExtSpace_quad]
  have hQ1 : 0 ≤ dotProduct (augPhi S Y x) (E.Λ.mulVec (augPhi S Y x)) := by
    simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (augPhi S Y x)
  by_cases hR : augRight x = 0
  · have hPhi : augPhi S Y x = augLeft x := by simp [augPhi, hR]
    have hLne : augLeft x ≠ 0 := by
      intro hL0; exact hne (by rw [← augJoin_augLeft_augRight x, hL0, hR, augJoin_zero])
    rw [hPhi]
    linarith [hK (augLeft x) hx.1 hLne, mul_nonneg hw.le (l2NormSq_nonneg (augRight x))]
  · have hpos : 0 < l2NormSq (augRight x) := by
      have hex : ∃ a : Fin k, augRight x a ≠ 0 := by
        by_contra hall; push Not at hall; exact hR (funext hall)
      obtain ⟨a, ha⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
        (Finset.single_le_sum (f := fun b : Fin k => (augRight x b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    linarith [mul_pos hw hpos]

/-- Compactness of the `extSeminorm E`-unit ball `{w ∈ K | extSeminorm E w ≤ 1}` when `PosDefOnΛ E K`. -/
lemma isCompact_K_seminorm_ball {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (R : ℝ) :
    IsCompact {w : Fin m → ℝ | w ∈ K ∧ extSeminorm E w ≤ R} := by
  have hS_cont : Continuous (extSeminorm E) := by
    unfold extSeminorm; refine Real.continuous_sqrt.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  have hK_closed : IsClosed (K : Set (Fin m → ℝ)) := Submodule.closed_of_finiteDimensional K
  have hclosed : IsClosed {w : Fin m → ℝ | w ∈ K ∧ extSeminorm E w ≤ R} :=
    hK_closed.inter (isClosed_le hS_cont continuous_const)
  -- Show boundedness via lower bound `c * ‖w‖ ≤ extSeminorm E w` on `K`!
  have hbd : Bornology.IsBounded {w : Fin m → ℝ | w ∈ K ∧ extSeminorm E w ≤ R} := by
    let S_sph : Set (Fin m → ℝ) := (K : Set (Fin m → ℝ)) ∩ Metric.sphere 0 1
    by_cases hne : S_sph.Nonempty
    · have hcomp_sph : IsCompact S_sph := (isCompact_sphere (0 : Fin m → ℝ) 1).inter_left hK_closed
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcomp_sph.exists_isMinOn hne hS_cont.continuousOn
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0; have := hw₀_mem.2; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at this
        norm_num at this
      have hc_pos : 0 < extSeminorm E w₀ := Real.sqrt_pos.mpr (hK w₀ hw₀_mem.1 hw₀_ne)
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 0 R / extSeminorm E w₀, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]; exact div_nonneg (le_max_left _ _) hc_pos.le
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hu : ‖w‖⁻¹ • w ∈ S_sph := ⟨K.smul_mem _ hw.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']⟩
        have hhom : extSeminorm E (‖w‖⁻¹ • w) = ‖w‖⁻¹ * extSeminorm E w := by
          rw [(extSeminorm_props E).2.2.2.1, abs_of_pos (inv_pos.mpr hnw)]
        have hmin : extSeminorm E w₀ ≤ ‖w‖⁻¹ * extSeminorm E w := by rw [← hhom]; exact hw₀_min hu
        have hle : extSeminorm E w₀ * ‖w‖ ≤ extSeminorm E w := by
          have := mul_le_mul_of_nonneg_right hmin hnw.le
          rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hnw.ne'] at this
        rw [le_div_iff₀' hc_pos]
        exact hle.trans (hw.2.trans (le_max_right _ _))
    · -- Only `w = 0` lies in `K`!
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨0, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]
      · exfalso; apply hne
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        exact ⟨‖w‖⁻¹ • w, K.smul_mem _ hw.1, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

/-- Dual seminorm `N_K(z) = sup { |z · V w| : w ∈ K, ‖w‖_Λ ≤ 1 }` (Section 8.4 & Section 13.1). -/
noncomputable def dualNormK {d m : ℕ} (E : ExtSpace d m) (K : Submodule ℝ (Fin m → ℝ))
    (z : Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w ∈ K, extSeminorm E w ≤ 1 ∧ r = |dotProduct z (E.V.mulVec w)|}

lemma dualNormK_attained {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) :
    ∃ w ∈ K, extSeminorm E w ≤ 1 ∧
      |dotProduct z (E.V.mulVec w)| = dualNormK E K z ∧
      dotProduct z (E.V.mulVec w) = dualNormK E K z := by
  let B : Set (Fin m → ℝ) := {w : Fin m → ℝ | w ∈ K ∧ extSeminorm E w ≤ 1}
  have hBne : B.Nonempty := ⟨0, K.zero_mem, by rw [(extSeminorm_props E).2.1]; norm_num⟩
  have hBcomp : IsCompact B := isCompact_K_seminorm_ball hK 1
  let f : (Fin m → ℝ) → ℝ := fun w => |dotProduct z (E.V.mulVec w)|
  have hf_cont : Continuous f := by
    unfold f; refine continuous_abs.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ := hBcomp.exists_isMaxOn hBne hf_cont.continuousOn
  have hsup : dualNormK E K z = f wStar := by
    unfold dualNormK
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨0, K.zero_mem, by rw [(extSeminorm_props E).2.1]; norm_num, by simp⟩⟩ ?_
      rintro r ⟨w, hwK, hwΛ, rfl⟩
      exact hwStar_max ⟨hwK, hwΛ⟩
    · refine le_csSup ?_ ⟨wStar, hwStar_mem.1, hwStar_mem.2, rfl⟩
      refine ⟨f wStar, ?_⟩
      rintro r ⟨w, hwK, hwΛ, rfl⟩
      exact hwStar_max ⟨hwK, hwΛ⟩
  by_cases hge : 0 ≤ dotProduct z (E.V.mulVec wStar)
  · refine ⟨wStar, hwStar_mem.1, hwStar_mem.2, hsup.symm, ?_⟩
    rw [hsup]; exact (abs_of_nonneg hge).symm
  · refine ⟨-wStar, K.neg_mem hwStar_mem.1, ?_, ?_, ?_⟩
    · rw [(extSeminorm_props E).2.2.1]; exact hwStar_mem.2
    · rw [Matrix.mulVec_neg, dotProduct_neg, abs_neg]; exact hsup.symm
    · rw [Matrix.mulVec_neg, dotProduct_neg, hsup]; exact (abs_of_neg (not_le.mp hge)).symm

lemma dualNormK_nonneg {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) : 0 ≤ dualNormK E K z := by
  obtain ⟨w, _, _, hEq, _⟩ := dualNormK_attained hK z
  rw [← hEq]; exact abs_nonneg _

lemma abs_dotProduct_le_dualNormK {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) {w : Fin m → ℝ} (hw : w ∈ K) :
    |dotProduct z (E.V.mulVec w)| ≤ extSeminorm E w * dualNormK E K z := by
  by_cases hw0 : w = 0
  · subst hw0; simp [(extSeminorm_props E).2.1]
  · have hSpos : 0 < extSeminorm E w := Real.sqrt_pos.mpr (hK w hw hw0)
    let u : Fin m → ℝ := (extSeminorm E w)⁻¹ • w
    have huK : u ∈ K := K.smul_mem _ hw
    have huΛ : extSeminorm E u ≤ 1 := by
      dsimp only [u]; rw [(extSeminorm_props E).2.2.2.1, abs_of_pos (inv_pos.mpr hSpos), inv_mul_cancel₀ hSpos.ne']
    have hle : |dotProduct z (E.V.mulVec u)| ≤ dualNormK E K z := by
      unfold dualNormK
      refine le_csSup ?_ ⟨u, huK, huΛ, rfl⟩
      let f : (Fin m → ℝ) → ℝ := fun v => |dotProduct z (E.V.mulVec v)|
      have hf_cont : Continuous f := by
        unfold f; refine continuous_abs.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
      obtain ⟨x0, _, hx0⟩ := (isCompact_K_seminorm_ball hK 1).exists_isMaxOn
        ⟨0, K.zero_mem, by rw [(extSeminorm_props E).2.1]; norm_num⟩ hf_cont.continuousOn
      exact ⟨f x0, by rintro t ⟨y, hy1, hy2, rfl⟩; exact hx0 ⟨hy1, hy2⟩⟩
    dsimp only [u] at hle
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hSpos)] at hle
    have := mul_le_mul_of_nonneg_left hle hSpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul] at this

lemma dualNormK_le_iff {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) {B : ℝ} (_hB : 0 ≤ B) :
    dualNormK E K z ≤ B ↔ ∀ w ∈ K, extSeminorm E w ≤ 1 → |dotProduct z (E.V.mulVec w)| ≤ B := by
  constructor
  · intro h w hw hΛ
    exact (abs_dotProduct_le_dualNormK hK z hw).trans
      ((mul_le_mul_of_nonneg_right hΛ (dualNormK_nonneg hK z)).trans (by linarith))
  · intro h
    obtain ⟨w, hwK, hwΛ, hEq, _⟩ := dualNormK_attained hK z
    rw [← hEq]; exact h w hwK hwΛ

lemma dualNormK_zero {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) : dualNormK E K 0 = 0 := by
  apply le_antisymm _ (dualNormK_nonneg hK 0)
  rw [dualNormK_le_iff hK 0 le_rfl]; intro _ _ _; simp

lemma dualNormK_bot {d m : ℕ} (E : ExtSpace d m) (z : Fin d → ℝ) :
    dualNormK E ⊥ z = 0 := by
  apply le_antisymm _ (dualNormK_nonneg (posDefOnΛ_bot E) z)
  rw [dualNormK_le_iff (posDefOnΛ_bot E) z le_rfl]
  intro w hw _; rw [(Submodule.mem_bot ℝ).mp hw]; simp

lemma dualNormK_neg {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) : dualNormK E K (-z) = dualNormK E K z := by
  apply le_antisymm
  · rw [dualNormK_le_iff hK (-z) (dualNormK_nonneg hK z)]
    intro w hw hΛ
    rw [neg_dotProduct, abs_neg]
    exact (dualNormK_le_iff hK z (dualNormK_nonneg hK z)).mp le_rfl w hw hΛ
  · rw [dualNormK_le_iff hK z (dualNormK_nonneg hK (-z))]
    intro w hw hΛ
    have h := (dualNormK_le_iff hK (-z) (dualNormK_nonneg hK (-z))).mp le_rfl w hw hΛ
    rwa [neg_dotProduct, abs_neg] at h

lemma dualNormK_smul {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (t : ℝ) (z : Fin d → ℝ) :
    dualNormK E K (t • z) = |t| * dualNormK E K z := by
  apply le_antisymm
  · rw [dualNormK_le_iff hK (t • z) (mul_nonneg (abs_nonneg t) (dualNormK_nonneg hK z))]
    intro w hw hΛ
    rw [smul_dotProduct, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((dualNormK_le_iff hK z (dualNormK_nonneg hK z)).mp le_rfl w hw hΛ) (abs_nonneg t)
  · obtain ⟨w, hwK, hwΛ, hEq, _⟩ := dualNormK_attained hK z
    rw [← hEq, ← abs_mul]
    have h1 := (dualNormK_le_iff hK (t • z) (dualNormK_nonneg hK (t • z))).mp le_rfl w hwK hwΛ
    simpa [smul_dotProduct, smul_eq_mul] using h1

lemma dualNormK_add_le {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z₁ z₂ : Fin d → ℝ) :
    dualNormK E K (z₁ + z₂) ≤ dualNormK E K z₁ + dualNormK E K z₂ := by
  rw [dualNormK_le_iff hK (z₁ + z₂) (add_nonneg (dualNormK_nonneg hK z₁) (dualNormK_nonneg hK z₂))]
  intro w hw hΛ
  rw [add_dotProduct]
  exact (abs_add_le _ _).trans (add_le_add
    ((dualNormK_le_iff hK z₁ (dualNormK_nonneg hK z₁)).mp le_rfl w hw hΛ)
    ((dualNormK_le_iff hK z₂ (dualNormK_nonneg hK z₂)).mp le_rfl w hw hΛ))

lemma dualNormK_sub_le {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z₁ z₂ : Fin d → ℝ) :
    dualNormK E K (z₁ - z₂) ≤ dualNormK E K z₁ + dualNormK E K z₂ := by
  rw [sub_eq_add_neg]; exact (dualNormK_add_le hK z₁ (-z₂)).trans_eq (by rw [dualNormK_neg hK])

lemma dualNormK_sum_le {d m : ℕ} {ι : Type*} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (S : Finset ι) (f : ι → (Fin d → ℝ)) :
    dualNormK E K (∑ i ∈ S, f i) ≤ ∑ i ∈ S, dualNormK E K (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [dualNormK_zero hK]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dualNormK_add_le hK _ _).trans (add_le_add le_rfl ih)

lemma dualNormK_continuous {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) : Continuous (dualNormK E K) := by
  -- Lipschitz from `dualNormK (z₁ - z₂) ≤ C * ‖z₁ - z₂‖`!
  let C : ℝ := ∑ j : Fin d, dualNormK E K (Pi.single j 1)
  have hlip : ∀ z₁ z₂ : Fin d → ℝ, |dualNormK E K z₁ - dualNormK E K z₂| ≤ C * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    have hbd : ∀ z : Fin d → ℝ, dualNormK E K z ≤ C * ‖z‖ := fun z => by
      have hz : z = ∑ j : Fin d, z j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      calc dualNormK E K (∑ j : Fin d, z j • Pi.single j 1)
          ≤ ∑ j : Fin d, dualNormK E K (z j • Pi.single j 1) := dualNormK_sum_le hK _ _
        _ = ∑ j : Fin d, |z j| * dualNormK E K (Pi.single j 1) :=
            Finset.sum_congr rfl fun j _ => dualNormK_smul hK _ _
        _ ≤ ∑ j : Fin d, ‖z‖ * dualNormK E K (Pi.single j 1) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j) (dualNormK_nonneg hK _)
        _ = C * ‖z‖ := by rw [← Finset.mul_sum]; ring
    rw [abs_le]
    constructor
    · have h1 : dualNormK E K z₂ ≤ dualNormK E K z₁ + dualNormK E K (z₂ - z₁) := by
        simpa [add_sub_cancel] using dualNormK_add_le hK z₁ (z₂ - z₁)
      have h2 := hbd (z₂ - z₁)
      rw [norm_sub_rev] at h2; linarith
    · have h1 : dualNormK E K z₁ ≤ dualNormK E K z₂ + dualNormK E K (z₁ - z₂) := by
        simpa [add_sub_cancel] using dualNormK_add_le hK z₂ (z₁ - z₂)
      linarith [hbd (z₁ - z₂)]
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => dualNormK_nonneg hK _
  refine ⟨ε / (C + 1), by positivity, fun z hz => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  calc |dualNormK E K z - dualNormK E K z₀|
      ≤ C * ‖z - z₀‖ := hlip z z₀
    _ ≤ (C + 1) * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hz (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Law martingale telescoping to the terminal stage `Fin.last T`:
for any stage `t : Fin (T + 1)` and atom `F.atom t ω₀`,
`(∑ ω ∈ F.atom t ω₀, F.p ω) * μ t ω₀ s = ∑ ω ∈ F.atom t ω₀, F.p ω * μ (Fin.last T) ω s`! -/
lemma isLawMartingale_mart_last {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ) (t : Fin (T + 1)) (ω₀ : Ω) (s : Fin d × Bool) :
    (∑ ω ∈ F.atom t ω₀, F.p ω) * μ t ω₀ s =
      ∑ ω ∈ F.atom t ω₀, F.p ω * μ (Fin.last T) ω s := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ t.2)
  induction k generalizing t ω₀ with
  | zero =>
    have ht : t = Fin.last T := Fin.ext (by simp only [Fin.val_last]; omega)
    subst ht
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω hω => by rw [hM.adapted (Fin.last T) ω₀ ω hω]
  | succ k ih =>
    have hlt : t.1 < T := by omega
    let t0 : Fin T := ⟨t.1, hlt⟩
    have ht_eq : t = t0.castSucc := Fin.ext rfl
    rw [ht_eq, hM.mart t0 ω₀ s]
    -- Partition `F.atom t0.castSucc ω₀` into `F.atom t0.succ`-atoms!
    let A := F.atom t0.castSucc ω₀
    let subAtoms : Finset (Finset Ω) := A.image (F.atom t0.succ)
    have hsub_le : ∀ ω ∈ A, F.atom t0.succ ω ⊆ A := fun ω hω => by
      have h1 := F.atom_refine t0 ω
      rwa [F.atom_eq t0.castSucc ω₀ ω hω] at h1
    have hpart : A = subAtoms.biUnion id := by
      ext ω
      simp only [Finset.mem_biUnion, id_eq, subAtoms, Finset.mem_image]
      constructor
      · intro hω; exact ⟨F.atom t0.succ ω, ⟨ω, hω, rfl⟩, F.atom_mem t0.succ ω⟩
      · rintro ⟨_, ⟨ω₁, hω₁, rfl⟩, hω⟩; exact hsub_le ω₁ hω₁ hω
    have hdisj : (subAtoms : Set (Finset Ω)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp hB₁ with ⟨ω₁, _, rfl⟩
      rcases Finset.mem_image.mp hB₂ with ⟨ω₂, _, rfl⟩
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]; intro ω h1 h2
      exact hne ((F.atom_eq t0.succ ω₁ ω h1).symm.trans (F.atom_eq t0.succ ω₂ ω h2))
    change ∑ ω ∈ A, F.p ω * μ t0.succ ω s = ∑ ω ∈ A, F.p ω * μ (Fin.last T) ω s
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun B hB => ?_
    rcases Finset.mem_image.mp hB with ⟨ω₁, _, rfl⟩
    have hconst : ∑ ω ∈ F.atom t0.succ ω₁, F.p ω * μ t0.succ ω s =
        (∑ ω ∈ F.atom t0.succ ω₁, F.p ω) * μ t0.succ ω₁ s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω hω => by rw [hM.adapted t0.succ ω₁ ω hω]
    simp only [id_eq]
    rw [hconst]
    exact ih t0.succ ω₁ (by simp only [Fin.val_succ, t0]; omega)

/-- Conditional Jensen inequality for `dualNormK` along a `FiniteFiltration` law martingale `μ`,
for ANY adapted stopping time `σ : Ω → Fin (T + 1)`! -/
theorem dualNormK_martingale_stopped_le {Ω : Type*} [Fintype Ω] {T d m : ℕ}
    {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)} (hK : PosDefOnΛ E K)
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (σ : Ω → Fin (T + 1))
    (hσ : ∀ (t : Fin (T + 1)) (ω₁ ω₂ : Ω), ω₂ ∈ F.atom t ω₁ → (σ ω₁ = t ↔ σ ω₂ = t)) :
    ∑ ω : Ω, F.p ω * dualNormK E K (lawMean (μ (σ ω) ω)) ≤
      ∑ ω : Ω, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) := by
  classical
  have hsplit : ∀ f : Ω → ℝ, ∑ ω : Ω, F.p ω * f ω =
      ∑ t : Fin (T + 1), ∑ ω ∈ Finset.univ.filter (fun ω => σ ω = t), F.p ω * f ω := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit (fun ω => dualNormK E K (lawMean (μ (σ ω) ω))),
    hsplit (fun ω => dualNormK E K (lawMean (μ (Fin.last T) ω)))]
  refine Finset.sum_le_sum fun t _ => ?_
  have hmean_atom : ∀ (ω₀ : Ω),
      (∑ ω ∈ F.atom t ω₀, F.p ω) • lawMean (μ t ω₀) =
        ∑ ω ∈ F.atom t ω₀, F.p ω • lawMean (μ (Fin.last T) ω) := fun ω₀ => by
    ext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, lawMean]
    have h1 := isLawMartingale_mart_last hM t ω₀ (j, true)
    have h2 := isLawMartingale_mart_last hM t ω₀ (j, false)
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hatom_ineq : ∀ ω₀ : Ω,
      ∑ ω ∈ F.atom t ω₀, F.p ω * dualNormK E K (lawMean (μ t ω)) ≤
        ∑ ω ∈ F.atom t ω₀, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) := fun ω₀ => by
    have hconst : ∑ ω ∈ F.atom t ω₀, F.p ω * dualNormK E K (lawMean (μ t ω)) =
        (∑ ω ∈ F.atom t ω₀, F.p ω) * dualNormK E K (lawMean (μ t ω₀)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [hM.adapted t ω₀ ω hω]
    rw [hconst]
    have hsum_nn : 0 ≤ ∑ ω ∈ F.atom t ω₀, F.p ω := Finset.sum_nonneg fun ω _ => F.hp_nn ω
    rw [← abs_of_nonneg hsum_nn, ← dualNormK_smul hK, hmean_atom ω₀]
    calc dualNormK E K (∑ ω ∈ F.atom t ω₀, F.p ω • lawMean (μ (Fin.last T) ω))
        ≤ ∑ ω ∈ F.atom t ω₀, dualNormK E K (F.p ω • lawMean (μ (Fin.last T) ω)) :=
          dualNormK_sum_le hK _ _
      _ = ∑ ω ∈ F.atom t ω₀, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) :=
          Finset.sum_congr rfl fun ω _ => by rw [dualNormK_smul hK, abs_of_nonneg (F.hp_nn ω)]
  let S : Finset Ω := Finset.univ.filter fun ω => σ ω = t
  let atomsS : Finset (Finset Ω) := S.image (F.atom t)
  have hpart : S = atomsS.biUnion id := by
    ext ω
    simp only [Finset.mem_biUnion, id_eq, atomsS, Finset.mem_image]
    constructor
    · intro hω; exact ⟨F.atom t ω, ⟨ω, hω, rfl⟩, F.atom_mem t ω⟩
    · rintro ⟨_, ⟨ω₀, hω₀, rfl⟩, hω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (hσ t ω₀ ω hω).mp (Finset.mem_filter.mp hω₀).2⟩
  have hdisj : (atomsS : Set (Finset Ω)).PairwiseDisjoint id := by
    intro A₁ hA₁ A₂ hA₂ hne
    rcases Finset.mem_image.mp hA₁ with ⟨ω₁, _, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨ω₂, _, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]; intro ω h1 h2
    exact hne ((F.atom_eq t ω₁ ω h1).symm.trans (F.atom_eq t ω₂ ω h2))
  have hLHS : ∑ ω ∈ S, F.p ω * dualNormK E K (lawMean (μ (σ ω) ω)) =
      ∑ A ∈ atomsS, ∑ ω ∈ A, F.p ω * dualNormK E K (lawMean (μ t ω)) := by
    have hrew : ∑ ω ∈ S, F.p ω * dualNormK E K (lawMean (μ (σ ω) ω)) =
        ∑ ω ∈ S, F.p ω * dualNormK E K (lawMean (μ t ω)) :=
      Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    rw [hrew, hpart, Finset.sum_biUnion hdisj]; rfl
  have hRHS : ∑ ω ∈ S, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) =
      ∑ A ∈ atomsS, ∑ ω ∈ A, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) := by
    rw [hpart, Finset.sum_biUnion hdisj]; rfl
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun A hA => ?_
  rcases Finset.mem_image.mp hA with ⟨ω₀, _, rfl⟩
  exact hatom_ineq ω₀

/-- Constant-time conditional Jensen for `dualNormK`:
`E[N_K(m(μ_t))] ≤ E[N_K(m(μ_T))]` for every stage `t : Fin (T + 1)`. -/
lemma dualNormK_martingale_le {Ω : Type*} [Fintype Ω] {T d m : ℕ}
    {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)} (hK : PosDefOnΛ E K)
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ) (t : Fin (T + 1)) :
    ∑ ω : Ω, F.p ω * dualNormK E K (lawMean (μ t ω)) ≤
      ∑ ω : Ω, F.p ω * dualNormK E K (lawMean (μ (Fin.last T) ω)) :=
  dualNormK_martingale_stopped_le hK hM (fun _ => t) (fun _ _ _ _ => Iff.rfl)

/-- **Terminal allowance adjustment (Section 8.4)**:
if `PosDefOnΛ E K`, `B ≥ 0`, `P₀ ≥ 0`, and `|z · V x| ≤ B + P₀ * dualNormK E K z`,
then there exists `w ∈ K` with `extSeminorm E w ≤ P₀` such that `|z · V (x + w)| ≤ B`! -/
theorem terminal_allowance_adjust {d m : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K) (z : Fin d → ℝ) (x : Fin m → ℝ)
    {B P₀ : ℝ} (hB : 0 ≤ B) (hP₀ : 0 ≤ P₀)
    (hbd : |dotProduct z (E.V.mulVec x)| ≤ B + P₀ * dualNormK E K z) :
    ∃ w ∈ K, extSeminorm E w ≤ P₀ ∧ |dotProduct z (E.V.mulVec (x + w))| ≤ B := by
  by_cases hok : |dotProduct z (E.V.mulVec x)| ≤ B
  · exact ⟨0, K.zero_mem, by rw [(extSeminorm_props E).2.1]; exact hP₀, by simpa using hok⟩
  · push Not at hok
    obtain ⟨w₀, hw₀K, hw₀Λ, _, hw₀_dot⟩ := dualNormK_attained hK z
    have hN_pos : 0 < dualNormK E K z := by
      by_contra hle; push Not at hle
      have h0 : dualNormK E K z = 0 := le_antisymm hle (dualNormK_nonneg hK z)
      rw [h0, mul_zero, add_zero] at hbd; linarith
    set a := dotProduct z (E.V.mulVec x)
    let t : ℝ := if 0 ≤ a then -((a - B) / dualNormK E K z) else (-a - B) / dualNormK E K z
    have ht_abs : |t| ≤ P₀ := by
      dsimp only [t]
      split_ifs with ha
      · rw [abs_neg, abs_of_pos (div_pos (by rw [abs_of_nonneg ha] at hok; linarith) hN_pos),
          div_le_iff₀ hN_pos]
        rw [abs_of_nonneg ha] at hbd; linarith
      · rw [abs_of_pos (div_pos (by rw [abs_of_neg (not_le.mp ha)] at hok; linarith) hN_pos),
          div_le_iff₀ hN_pos]
        rw [abs_of_neg (not_le.mp ha)] at hbd; linarith
    refine ⟨t • w₀, K.smul_mem t hw₀K, ?_, ?_⟩
    · rw [(extSeminorm_props E).2.2.2.1]
      exact (mul_le_mul ht_abs hw₀Λ ((extSeminorm_props E).1 w₀) hP₀).trans_eq (mul_one P₀)
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hw₀_dot]
      dsimp only [t]
      split_ifs with ha
      · have hval : a + -((a - B) / dualNormK E K z) * dualNormK E K z = B := by
          rw [neg_mul, div_mul_cancel₀ _ hN_pos.ne']; ring
        rw [hval, abs_of_nonneg hB]
      · have hval : a + (-a - B) / dualNormK E K z * dualNormK E K z = -B := by
          rw [div_mul_cancel₀ _ hN_pos.ne']; ring
        rw [hval, abs_neg, abs_of_nonneg hB]

/-- **Dual norm on an augmented suffix space (`eq:suffix`, Section 13.1)**:
for `E_hat = augExtSpace E S Y wPen hw` and `H_U = augSubspace K U`, if `U` is a coordinate subspace
supported on `suppU : Finset (Fin k)`, `‖S c‖_Λ ≤ C_S * ‖c‖_2`, and `‖Y z‖_2 ≤ C_Y * ‖z‖_2`:
`dualNormK E_hat H_U z ≤ (1 / √wPen) * ‖(V S Y|_U)ᵀ z‖_2 + (1 + C_S * C_Y / √wPen) * dualNormK E K z`! -/
theorem dualNormK_aug_suffix {d m q k : ℕ} {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)}
    (hK : PosDefOnΛ E K)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Y : Matrix (Fin q) (Fin k) ℝ)
    {C_S C_Y : ℝ} (hCS : 0 ≤ C_S) (hCY : 0 ≤ C_Y)
    (hS_Λ : ∀ c : Fin q → ℝ, extSeminorm E (S c) ≤ C_S * l2Norm c)
    (hY_op : ∀ z : Fin k → ℝ, l2Norm (Y.mulVec z) ≤ C_Y * l2Norm z)
    (wPen : ℝ) (hw : 0 < wPen)
    (suppU : Finset (Fin k))
    (U : Submodule ℝ (Fin k → ℝ)) (hU_supp : ∀ y ∈ U, ∀ a : Fin k, a ∉ suppU → y a = 0)
    (z : Fin d → ℝ) :
    let L_U : ℝ := Real.sqrt (∑ a ∈ suppU, (dotProduct z (E.V.mulVec (S (fun c => Y c a)))) ^ 2)
    dualNormK (augExtSpace E S Y wPen hw) (augSubspace K U) z ≤
      (1 / Real.sqrt wPen) * L_U + (1 + C_S * C_Y / Real.sqrt wPen) * dualNormK E K z := by
  intro L_U
  have hL_nn : 0 ≤ L_U := Real.sqrt_nonneg _
  have hN_nn : 0 ≤ dualNormK E K z := dualNormK_nonneg hK z
  have hRHS_nn : 0 ≤ (1 / Real.sqrt wPen) * L_U + (1 + C_S * C_Y / Real.sqrt wPen) * dualNormK E K z := by
    positivity
  rw [dualNormK_le_iff (posDefOnΛ_aug E hK U S Y wPen hw) z hRHS_nn]
  intro x hx hΛ1
  obtain ⟨hPhiΛ, hR_bd⟩ := augExtSpace_seminorm_bounds E S Y wPen hw x
  have hR_le : l2Norm (augRight x) ≤ 1 / Real.sqrt wPen := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hw)]; linarith
  have hSY_Λ : extSeminorm E (S (Y.mulVec (augRight x))) ≤ C_S * C_Y / Real.sqrt wPen := by
    calc extSeminorm E (S (Y.mulVec (augRight x)))
        ≤ C_S * l2Norm (Y.mulVec (augRight x)) := hS_Λ _
      _ ≤ C_S * (C_Y * l2Norm (augRight x)) := mul_le_mul_of_nonneg_left (hY_op _) hCS
      _ ≤ C_S * (C_Y * (1 / Real.sqrt wPen)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_le hCY) hCS
      _ = C_S * C_Y / Real.sqrt wPen := by ring
  have hw_Λ : extSeminorm E (augLeft x) ≤ 1 + C_S * C_Y / Real.sqrt wPen := by
    have heq : augLeft x = augPhi S Y x + (-(S (Y.mulVec (augRight x)))) := by
      simp [augPhi]
    rw [heq]
    have htri := (extSeminorm_props E).2.2.2.2.1 (augPhi S Y x) (-(S (Y.mulVec (augRight x))))
    have hneg : extSeminorm E (-(S (Y.mulVec (augRight x)))) = extSeminorm E (S (Y.mulVec (augRight x))) :=
      (extSeminorm_props E).2.2.1 _
    rw [hneg] at htri
    linarith [hPhiΛ.trans hΛ1]
  have hsplit : dotProduct z ((augExtSpace E S Y wPen hw).V.mulVec x) =
      dotProduct z (E.V.mulVec (augLeft x)) + dotProduct z (E.V.mulVec (S (Y.mulVec (augRight x)))) := by
    rw [augExtSpace_V_mulVec, augPhi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add, dotProduct_add]
  have hterm1 : |dotProduct z (E.V.mulVec (augLeft x))| ≤
      (1 + C_S * C_Y / Real.sqrt wPen) * dualNormK E K z :=
    (abs_dotProduct_le_dualNormK hK z hx.1).trans (mul_le_mul_of_nonneg_right hw_Λ hN_nn)
  have hterm2 : |dotProduct z (E.V.mulVec (S (Y.mulVec (augRight x))))| ≤ (1 / Real.sqrt wPen) * L_U := by
    have hexp : dotProduct z (E.V.mulVec (S (Y.mulVec (augRight x)))) =
        ∑ a ∈ suppU, dotProduct z (E.V.mulVec (S (fun c => Y c a))) * augRight x a := by
      have hYz : Y.mulVec (augRight x) = ∑ a ∈ suppU, augRight x a • (fun c => Y c a) := by
        ext c
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_subset (Finset.subset_univ suppU) fun a _ ha => by
          rw [hU_supp (augRight x) hx.2 a ha, mul_zero]]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hYz, map_sum]
      have hVsum : E.V.mulVec (∑ a ∈ suppU, S (augRight x a • (fun c => Y c a))) =
          ∑ a ∈ suppU, augRight x a • E.V.mulVec (S (fun c => Y c a)) := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hVsum]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    let g₁ : Fin k → ℝ := fun a => if a ∈ suppU then dotProduct z (E.V.mulVec (S (fun c => Y c a))) else 0
    have hdot_eq : ∑ a ∈ suppU, dotProduct z (E.V.mulVec (S (fun c => Y c a))) * augRight x a =
        dotProd g₁ (augRight x) := by
      unfold dotProd g₁
      rw [← Finset.sum_subset (Finset.subset_univ suppU) fun a _ ha => by rw [ite_eq_right ha, zero_mul]]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
    have hg₁_norm : l2Norm g₁ = L_U := by
      unfold l2Norm l2NormSq g₁ L_U; congr 1
      rw [← Finset.sum_subset (Finset.subset_univ suppU) fun a _ ha => by
        rw [ite_eq_right ha, zero_pow (by norm_num)]]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
    rw [hdot_eq]
    calc |dotProd g₁ (augRight x)| ≤ l2Norm g₁ * l2Norm (augRight x) := abs_dotProd_le_l2 g₁ (augRight x)
      _ = L_U * l2Norm (augRight x) := by rw [hg₁_norm]
      _ ≤ L_U * (1 / Real.sqrt wPen) := mul_le_mul_of_nonneg_left hR_le hL_nn
      _ = (1 / Real.sqrt wPen) * L_U := mul_comm _ _
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Pointwise single-input residual bound (`eq:residual`, Section 8.5)**:
for any `x ∈ H` with `extStarNorm E x ≤ R_x` (`R_x ≥ 0`) and symmetric prior `ν₀` (`lawMean ν₀ = 0`):
`|m(μ) · V x| ≤ 10^{30} R_x costIb(H, K; ν₀, μ) / √d + 51 R_x N_K(m(μ))`! -/
theorem single_input_residual_bound {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) (hK : PosDefOnΛ E K)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) (hν₀_mean : lawMean ν₀ = 0)
    {x : Fin m → ℝ} (hxH : x ∈ H) {R_x : ℝ} (hRx : 0 ≤ R_x) (hx_norm : extStarNorm E x ≤ R_x)
    {μ : Fin d × Bool → ℝ} (hμ : IsProbVec μ) :
    |dotProduct (lawMean μ) (E.V.mulVec x)| ≤
      (10 : ℝ) ^ (30 : ℕ) * R_x * costIb E b H K ν₀ μ / Real.sqrt (d : ℝ) +
      51 * R_x * dualNormK E K (lawMean μ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  by_cases hRx0 : R_x = 0
  · subst hRx0
    have hxV : E.V.mulVec x = 0 := funext fun j =>
      abs_eq_zero.mp (le_antisymm ((extOutputInf_le_iff le_rfl).mp ((le_max_left _ _).trans hx_norm) j) (abs_nonneg _))
    rw [hxV, dotProduct_zero, abs_zero]; simp
  · have hRx_pos : 0 < R_x := lt_of_le_of_ne hRx (Ne.symm hRx0)
    let x' : Fin m → ℝ := R_x⁻¹ • x
    have hx'H : x' ∈ H := H.smul_mem _ hxH
    have hx'_norm : extStarNorm E x' ≤ 1 := by
      dsimp only [x']; rw [(extStarNorm_props E).2.1, abs_of_pos (inv_pos.mpr hRx_pos)]
      exact (mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr hRx_pos.le)).trans_eq (inv_mul_cancel₀ hRx_pos.ne')
    obtain ⟨e', he'H, he'K, he'Λ, he'Pair⟩ := prop_local_single hd E hKH hb_lo hb1 hν₀ hx'H hx'_norm
    have hxe'_K : x' - e' ∈ K := by
      have := K.neg_mem he'K; simpa [neg_sub] using this
    have hxe'_Λ : extSeminorm E (x' - e') ≤ 51 := by
      rw [sub_eq_add_neg]
      have htri := (extSeminorm_props E).2.2.2.2.1 x' (-e')
      have hneg : extSeminorm E (-e') = extSeminorm E e' := (extSeminorm_props E).2.2.1 e'
      have hx'Λ : extSeminorm E x' ≤ 1 := (le_max_right _ _).trans hx'_norm
      rw [hneg] at htri
      have he'Λ' : extSeminorm E e' ≤ 50 := he'Λ
      linarith
    have hsplit : dotProduct (lawMean μ) (E.V.mulVec x') =
        dotProduct (lawMean μ - lawMean ν₀) (E.V.mulVec e') +
        dotProduct (lawMean μ) (E.V.mulVec (x' - e')) := by
      rw [hν₀_mean, sub_zero, Matrix.mulVec_sub, dotProduct_sub]; ring
    have hbd' : |dotProduct (lawMean μ) (E.V.mulVec x')| ≤
        (10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν₀ μ / Real.sqrt (d : ℝ) +
        51 * dualNormK E K (lawMean μ) := by
      rw [hsplit]
      have h1 := he'Pair hμ
      have h2 : |dotProduct (lawMean μ) (E.V.mulVec (x' - e'))| ≤ 51 * dualNormK E K (lawMean μ) :=
        (abs_dotProduct_le_dualNormK hK (lawMean μ) hxe'_K).trans
          (mul_le_mul_of_nonneg_right hxe'_Λ (dualNormK_nonneg hK _))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hscale : dotProduct (lawMean μ) (E.V.mulVec x) =
        R_x * dotProduct (lawMean μ) (E.V.mulVec x') := by
      dsimp only [x']
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hRx_pos.ne', one_mul]
    rw [hscale, abs_mul, abs_of_pos hRx_pos]
    have := mul_le_mul_of_nonneg_left hbd' hRx_pos.le
    linarith [show R_x * ((10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν₀ μ / Real.sqrt (d : ℝ) +
        51 * dualNormK E K (lawMean μ)) =
        (10 : ℝ) ^ (30 : ℕ) * R_x * costIb E b H K ν₀ μ / Real.sqrt (d : ℝ) +
        51 * R_x * dualNormK E K (lawMean μ) by ring]

/-! ### Part 4: Log-Star Recursion `priorR` / `priorDepth` and Rank Bound `k ≤ 2 q` -/

/-- Recursive threshold `R(q) = ⌈log_2(4 q + 2)⌉^12` for Section 8 induction (`prop_prior`). -/
def priorR (q : ℕ) : ℕ := (Nat.clog 2 (4 * q + 2)) ^ 12

/-- Elementary exponential-vs-polynomial dominance: `(m + 4)^12 < 2^m` for all `m ≥ 100`. -/
lemma pow12_lt_two_pow {m : ℕ} (hm : 100 ≤ m) : (m + 4) ^ 12 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    -- Notice `(k + 5)^12 ≤ 2 * (k + 4)^12` since `(1 + 1/104)^12 < 2` (`105^12 < 2 * 104^12`)!
    have hstep : (k + 1 + 4) ^ 12 ≤ 2 * (k + 4) ^ 12 := by
      have h104 : 104 ≤ k + 4 := by omega
      have h1 : (k + 5) * 104 ≤ (k + 4) * 105 := by omega
      have h2 : ((k + 5) * 104) ^ 12 ≤ ((k + 4) * 105) ^ 12 := Nat.pow_le_pow_left h1 12
      rw [mul_pow, mul_pow] at h2
      have h105 : 105 ^ 12 < 2 * 104 ^ 12 := by norm_num
      have h3 : (k + 5) ^ 12 * 104 ^ 12 < (k + 4) ^ 12 * (2 * 104 ^ 12) :=
        lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left h105 (by positivity))
      have h4 : (k + 4) ^ 12 * (2 * 104 ^ 12) = (2 * (k + 4) ^ 12) * 104 ^ 12 := by ring
      rw [h4] at h3
      exact (Nat.lt_of_mul_lt_mul_right h3).le
    calc (k + 1 + 4) ^ 12 ≤ 2 * (k + 4) ^ 12 := hstep
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

lemma nat_clog_four_mul_add_two_le (q : ℕ) (hq : 1 ≤ q) :
    Nat.clog 2 (4 * q + 2) ≤ Nat.log 2 q + 4 := by
  have hlt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hle : 4 * q + 2 ≤ 2 ^ (Nat.log 2 q + 4) := by
    have : 2 ^ (Nat.log 2 q + 4) = 8 * 2 ^ (Nat.log 2 q + 1) := by ring
    omega
  exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle

lemma priorR_lt_self {q : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q) : priorR q < q := by
  have hq1 : 1 ≤ q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    subst this; simp at hq
  have hpow : 2 ^ (Nat.log 2 q) ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hclog := nat_clog_four_mul_add_two_le q hq1
  have h1 : priorR q ≤ (Nat.log 2 q + 4) ^ 12 := Nat.pow_le_pow_left hclog 12
  have h2 : (Nat.log 2 q + 4) ^ 12 < 2 ^ (Nat.log 2 q) := pow12_lt_two_pow (by omega)
  omega

/-- Exact recursion depth for `prop_prior`, stopping at `Nat.log 2 q < 2 ^ 30`. -/
def priorDepth (q : ℕ) : ℕ :=
  if h : Nat.log 2 q < 2 ^ 30 then 0
  else 1 + priorDepth (priorR q)
termination_by q
decreasing_by
  exact priorR_lt_self (not_lt.mp h)

lemma priorDepth_eq_zero {q : ℕ} (hq : Nat.log 2 q < 2 ^ 30) : priorDepth q = 0 := by
  rw [priorDepth, dite_eq_left hq]

lemma priorDepth_eq_succ {q : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q) :
    priorDepth q = 1 + priorDepth (priorR q) := by
  rw [priorDepth, dite_eq_right (not_lt.mpr hq)]

lemma priorDepth_mono_aux {q r : ℕ} (hr : r ≤ q) : priorDepth r ≤ priorDepth q := by
  induction q using Nat.strong_induction_on generalizing r with
  | h q ih =>
    by_cases hq : Nat.log 2 q < 2 ^ 30
    · have hr' : Nat.log 2 r < 2 ^ 30 := lt_of_le_of_lt (Nat.log_mono_right hr) hq
      rw [priorDepth_eq_zero hq, priorDepth_eq_zero hr']
    · push Not at hq
      by_cases hr' : Nat.log 2 r < 2 ^ 30
      · rw [priorDepth_eq_zero hr']; exact Nat.zero_le _
      · push Not at hr'
        rw [priorDepth_eq_succ hq, priorDepth_eq_succ hr']
        have hRr : priorR r ≤ priorR q :=
          Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) 12
        exact Nat.add_le_add_left (ih (priorR q) (priorR_lt_self hq) hRr) 1

lemma priorR_priorR_le_clog {q : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q) (hRq : 2 ^ 30 ≤ Nat.log 2 (priorR q)) :
    2 + priorR (priorR q) ≤ Nat.clog 2 (2 + q) := by
  set m := Nat.log 2 q
  have hm : 2 ^ 30 ≤ m := hq
  have hq1 : 1 ≤ q := by
    by_contra h0; push Not at h0; have : q = 0 := by omega
    subst this; simp [m] at hm
  have hlog_le_clog : m ≤ Nat.clog 2 (2 + q) := by
    have h1 : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (by omega)
    have h2 : Nat.log 2 (2 ^ m) ≤ Nat.log 2 (2 + q) := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by norm_num)] at h2
    exact h2.trans (Nat.log_le_clog 2 (2 + q))
  have hR1 : priorR q ≤ (m + 4) ^ 12 := Nat.pow_le_pow_left (nat_clog_four_mul_add_two_le q hq1) 12
  set k := Nat.log 2 (m + 4)
  have hm_lt : m + 4 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m + 4)
  -- Since `2^30 ≤ Nat.log 2 (priorR q)` and `priorR q < 2^(12 * (k + 1))`, `2^30 < 12 * (k + 1)`, so `k ≥ 100000`!
  have hk_big : 100000 ≤ k := by
    have h2 : priorR q < 2 ^ (12 * (k + 1)) := by
      calc priorR q ≤ (m + 4) ^ 12 := hR1
        _ < (2 ^ (k + 1)) ^ 12 := Nat.pow_lt_pow_left hm_lt (by norm_num)
        _ = 2 ^ (12 * (k + 1)) := by rw [← pow_mul, mul_comm]
    have h3 : Nat.log 2 (priorR q) < 12 * (k + 1) := Nat.log_lt_of_lt_pow (by
      have hc1 : 1 ≤ Nat.clog 2 (4 * q + 2) := by
        by_contra h0; have hc0 : Nat.clog 2 (4 * q + 2) = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * q + 2); rw [hc0] at this; omega
      unfold priorR; positivity) h2
    omega
  have h4R2 : 4 * priorR q + 2 ≤ 2 ^ (12 * (k + 1) + 3) := by
    have h1 : priorR q ≤ (2 ^ (k + 1)) ^ 12 := hR1.trans (Nat.pow_le_pow_left hm_lt.le 12)
    rw [← pow_mul] at h1
    have h2 : 2 ^ (12 * (k + 1) + 3) = 8 * 2 ^ ((k + 1) * 12) := by
      rw [show 12 * (k + 1) + 3 = (k + 1) * 12 + 3 by ring, pow_add]; ring
    have h3 : 1 ≤ 2 ^ ((k + 1) * 12) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hc2 : Nat.clog 2 (4 * priorR q + 2) ≤ 12 * (k + 1) + 3 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr h4R2
  have hpow_k : 2 ^ k ≤ m + 4 := Nat.pow_log_le_self 2 (by omega)
  -- For `k ≥ 100000`, `12 * (k + 1) + 3 ≤ 13 * k`, and `(13 * k)^12 + 6 ≤ 2^k` via `pow12_lt_two_pow`!
  have h13k : 12 * (k + 1) + 3 ≤ 13 * k := by omega
  have hdom : (13 * k) ^ 12 + 6 ≤ 2 ^ k := by
    -- `13^12 < 2^45` and `k^12 ≤ (k - 45 + 4)^12 * 2 < 2^(k - 45)`? Even simpler: `13 * k ≤ (k - 46 + 4)^...`!
    -- Actually `(13 * k)^12 = 13^12 * k^12 ≤ 2^45 * (k - 46 + 4)^12`? No, use `(k - 46) + 4 ≤ k`, instead bound `k ≤ 2 * (k - 46)` so `13 * k ≤ 26 * (k - 46)`,
    -- and `26^12 < 2^57`, so `(13 * k)^12 ≤ 2^57 * (k - 58 + 4)^12 < 2^57 * 2^(k - 58) = 2^(k - 1)`!
    have h1 : 13 * k ≤ 26 * (k - 58 + 4) := by omega
    have h2 : (13 * k) ^ 12 ≤ 26 ^ 12 * (k - 58 + 4) ^ 12 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1 12
    have h26 : 26 ^ 12 ≤ 2 ^ 57 := by norm_num
    have h3 : (k - 58 + 4) ^ 12 < 2 ^ (k - 58) := pow12_lt_two_pow (by omega)
    have h4 : (13 * k) ^ 12 < 2 ^ (k - 1) := by
      calc (13 * k) ^ 12 ≤ 26 ^ 12 * (k - 58 + 4) ^ 12 := h2
        _ ≤ 2 ^ 57 * (k - 58 + 4) ^ 12 := Nat.mul_le_mul_right _ h26
        _ < 2 ^ 57 * 2 ^ (k - 58) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = 2 ^ (57 + (k - 58)) := (pow_add 2 57 (k - 58)).symm
        _ = 2 ^ (k - 1) := by congr 1; omega
    have h5 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have h6 : 6 ≤ 2 ^ (k - 1) := by
      calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hR2 : priorR (priorR q) ≤ (13 * k) ^ 12 :=
    Nat.pow_le_pow_left (hc2.trans h13k) 12
  omega

/-- Elementary `Nat.clog 2 n < n` for all `n > 2`. -/
lemma nat_clog_two_lt_self {n : ℕ} (hn : 2 < n) : Nat.clog 2 n < n := by
  have hle : n ≤ 2 ^ (n - 1) := by
    have h3 : 3 ≤ n := by omega
    induction n, h3 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ']
      omega
  have hc : Nat.clog 2 n ≤ n - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
  omega

/-- Monotonicity of `logStar`. -/
lemma logStar_mono {a b : ℕ} (hab : a ≤ b) : logStar a ≤ logStar b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases ha : a ≤ 2
    · rw [logStar_le_two ha]; exact Nat.zero_le _
    · push Not at ha
      have hb : 2 < b := lt_of_lt_of_le ha hab
      rw [logStar_gt_two ha, logStar_gt_two hb]
      have hclog_lt : Nat.clog 2 b < b := nat_clog_two_lt_self hb
      exact Nat.add_le_add_left (ih (Nat.clog 2 b) hclog_lt (Nat.clog_mono_right 2 hab)) 1

/-- **Key Log-Star Depth Bound (Section 8.6)**: `priorDepth q ≤ 2 * logStar (2 + q) + 2` for ALL `q : ℕ`! -/
theorem priorDepth_le_logStar (q : ℕ) : priorDepth q ≤ 2 * logStar (2 + q) + 2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : Nat.log 2 q < 2 ^ 30
    · rw [priorDepth_eq_zero hq]; omega
    · push Not at hq
      by_cases hRq : Nat.log 2 (priorR q) < 2 ^ 30
      · rw [priorDepth_eq_succ hq, priorDepth_eq_zero hRq]; omega
      · push Not at hRq
        rw [priorDepth_eq_succ hq, priorDepth_eq_succ hRq]
        have hlt2 : priorR (priorR q) < q := (priorR_lt_self hRq).trans (priorR_lt_self hq)
        have hih := ih (priorR (priorR q)) hlt2
        have hclog := priorR_priorR_le_clog hq hRq
        have hls_le : logStar (2 + priorR (priorR q)) ≤ logStar (Nat.clog 2 (2 + q)) :=
          logStar_mono hclog
        have h2q : 2 < 2 + q := by
          have : 1 ≤ q := by
            by_contra h0; push Not at h0; have : q = 0 := by omega
            subst this; simp at hq
          omega
        have hstep := logStar_gt_two h2q
        omega

/-- **Rank bound `k ≤ 2 * q` from `eq:rank` (Section 8.2)**:
for `Nat.log 2 q ≥ 2 ^ 30`, `T = q ^ 100000`, `ε = q ^ (-10000)`,
`(1 + T^2)^k ≤ (1 + k q T^2 / ε^2)^q` implies `k ≤ 2 * q`! -/
theorem rank_le_two_q_of_det_bound {q k : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (hdet : (1 + ((q : ℝ) ^ (100000 : ℕ)) ^ 2) ^ k ≤
      (1 + (k : ℝ) * (q : ℝ) * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) ^ q) :
    k ≤ 2 * q := by
  by_contra hgt
  push Not at hgt
  have hq_ne0 : q ≠ 0 := by
    intro h0; subst h0; simp at hq
  have hq_big : (100 : ℝ) ≤ (q : ℝ) := by
    have h7 : 7 ≤ Nat.log 2 q := le_trans (by norm_num : 7 ≤ 2 ^ 30) hq
    have : 100 ≤ q := (by norm_num : 100 ≤ 2 ^ 7).trans
      ((Nat.pow_le_pow_right (by norm_num) h7).trans (Nat.pow_log_le_self 2 hq_ne0))
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Lower bound LHS: `((q^100000)^2)^k = q^(200000 * k) < (1 + (q^100000)^2)^k`!
  have hLHS : (q : ℝ) ^ (200000 * k) < (1 + ((q : ℝ) ^ (100000 : ℕ)) ^ 2) ^ k := by
    have hbase : (q : ℝ) ^ (200000 : ℕ) < 1 + ((q : ℝ) ^ (100000 : ℕ)) ^ 2 := by
      rw [← pow_mul, show 100000 * 2 = 200000 by norm_num]; linarith
    have hpow := pow_lt_pow_left₀ hbase (by positivity) (by omega : k ≠ 0)
    rwa [← pow_mul] at hpow
  -- Upper bound RHS: `1 + k * q * q^200000 / q^(-20000) = 1 + k * q^220001 ≤ (2 * k) * q^220001`,
  have hRHS_base : 1 + (k : ℝ) * (q : ℝ) * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 ≤
      2 * (k : ℝ) * (q : ℝ) ^ (220001 : ℕ) := by
    have hdiv : (k : ℝ) * (q : ℝ) * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 =
        (k : ℝ) * (q : ℝ) ^ (220001 : ℕ) := by
      rw [show (-10000 : ℤ) = -((10000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, div_inv_eq_mul,
        ← pow_mul, ← pow_mul, show 100000 * 2 = 200000 by norm_num, show 10000 * 2 = 20000 by norm_num]
      calc (k : ℝ) * (q : ℝ) * (q : ℝ) ^ (200000 : ℕ) * (q : ℝ) ^ (20000 : ℕ)
          = (k : ℝ) * ((q : ℝ) * ((q : ℝ) ^ (200000 : ℕ) * (q : ℝ) ^ (20000 : ℕ))) := by ring
        _ = (k : ℝ) * (q : ℝ) ^ (220001 : ℕ) := by
            rw [← pow_add, show 200000 + 20000 = 220000 by norm_num, ← pow_succ',
              show 220000 + 1 = 220001 by norm_num]
    rw [hdiv]
    have hge1 : 1 ≤ (k : ℝ) * (q : ℝ) ^ (220001 : ℕ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (220001 : ℕ) := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  have h2k_pow : (2 * (k : ℝ)) ^ q ≤ (q : ℝ) ^ (2 * k) := by
    have hlogq : 2 ≤ Real.log (q : ℝ) := by
      have hexp : Real.exp 2 ≤ 100 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith [Real.exp_pos 1]
      exact (Real.le_log_iff_exp_le hq_pos).mpr (hexp.trans hq_big)
    have hlog_2k : Real.log (2 * (k : ℝ)) ≤ Real.log (q : ℝ) + 2 * (k : ℝ) / (q : ℝ) := by
      have hrew : 2 * (k : ℝ) = (q : ℝ) * (2 * (k : ℝ) / (q : ℝ)) := by field_simp [hq_pos.ne']
      conv_lhs => rw [hrew]
      rw [Real.log_mul hq_pos.ne' (by positivity)]
      have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (k : ℝ) / (q : ℝ))
      linarith
    have hq_mul : (q : ℝ) * Real.log (2 * (k : ℝ)) ≤ (2 * k : ℝ) * Real.log (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_2k hq_pos.le
      have h2 : (q : ℝ) * (Real.log (q : ℝ) + 2 * (k : ℝ) / (q : ℝ)) =
          (q : ℝ) * Real.log (q : ℝ) + 2 * (k : ℝ) := by field_simp [hq_pos.ne']
      rw [h2] at h1
      have hkq : 2 * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * q ≤ k)
      nlinarith
    rw [← Real.exp_log (by positivity : 0 < (2 * (k : ℝ)) ^ q),
      ← Real.exp_log (by positivity : 0 < (q : ℝ) ^ (2 * k)),
      Real.log_pow, Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hRHS : (1 + (k : ℝ) * (q : ℝ) * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) ^ q ≤
      (q : ℝ) ^ (2 * k + 220001 * q) := by
    calc (1 + (k : ℝ) * (q : ℝ) * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) ^ q
        ≤ (2 * (k : ℝ) * (q : ℝ) ^ (220001 : ℕ)) ^ q :=
          pow_le_pow_left₀ (by positivity) hRHS_base q
      _ = (2 * (k : ℝ)) ^ q * (q : ℝ) ^ (220001 * q) := by rw [mul_pow, ← pow_mul]
      _ ≤ (q : ℝ) ^ (2 * k) * (q : ℝ) ^ (220001 * q) :=
          mul_le_mul_of_nonneg_right h2k_pow (by positivity)
      _ = (q : ℝ) ^ (2 * k + 220001 * q) := (pow_add _ _ _).symm
  have hexp_le : 2 * k + 220001 * q ≤ 200000 * k := by omega
  have hRHS_le : (q : ℝ) ^ (2 * k + 220001 * q) ≤ (q : ℝ) ^ (200000 * k) :=
    pow_le_pow_right₀ (by linarith) hexp_le
  linarith

/-! ### Part 5: Universal Finite Candidate Grids Avoiding Arbitrary `F : Finset ℝ` -/

/-- Given any resolution `K ≥ 1` and finite forbidden set `F : Finset ℝ`, produces a single shift
`η ∈ (0, 1 / (4 K))` such that ALL `K` grid points `(r + 1/2) / K + η` (`r : Fin K`) lie strictly
inside `(0, 1) \ F` and have mutual and endpoint separation at least `1 / (4 K)`. -/
theorem exists_finite_grid_avoiding (K : ℕ) (hK : 1 ≤ K) (F : Finset ℝ) :
    ∃ (G : Fin K → ℝ),
      (∀ r : Fin K, G r ∉ F) ∧
      (∀ r : Fin K, (1 / (4 * (K : ℝ))) ≤ G r ∧ G r ≤ 1 - 1 / (4 * (K : ℝ))) ∧
      (∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧
        G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ)) ∧
      (∀ r₁ r₂ : Fin K, r₁ ≠ r₂ → (1 / (K : ℝ)) ≤ |G r₁ - G r₂|) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- Forbidden shifts: `{x - (r + 1/2) / K | x ∈ F, r : Fin K}` is finite, while `(0, 1/(4K))` is infinite!
  let bad : Finset ℝ := F.biUnion fun x => Finset.univ.image fun r : Fin K => x - ((r.1 : ℝ) + 1 / 2) / (K : ℝ)
  have hinf : (Set.Ioo (0 : ℝ) (1 / (4 * (K : ℝ)))).Infinite :=
    Set.Ioo_infinite (by positivity)
  obtain ⟨η, hη_mem, hη_not⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
  refine ⟨fun r => ((r.1 : ℝ) + 1 / 2) / (K : ℝ) + η, ?_, ?_, ?_, ?_⟩
  · intro r hmem
    apply hη_not
    simp only [Finset.mem_coe, bad, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨((r.1 : ℝ) + 1 / 2) / (K : ℝ) + η, hmem, r, by ring⟩
  · intro r
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
    have hr1 : (r.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast r.2
    have h1 : 1 / (4 * (K : ℝ)) ≤ ((r.1 : ℝ) + 1 / 2) / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith
    have h2 : ((r.1 : ℝ) + 1 / 2) / (K : ℝ) + 1 / (4 * (K : ℝ)) ≤ 1 - 1 / (4 * (K : ℝ)) := by
      have : ((r.1 : ℝ) + 1 / 2) / (K : ℝ) + 1 / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ)) =
          ((r.1 : ℝ) + 1) / (K : ℝ) := by field_simp [hK_pos.ne']; ring
      have hdiv1 : ((r.1 : ℝ) + 1) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hr1
      linarith
    exact ⟨by linarith [hη_mem.1], by linarith [hη_mem.2]⟩
  · intro r
    have h34 : ((r.1 : ℝ) + 1 / 2) / (K : ℝ) + 1 / (4 * (K : ℝ)) = ((r.1 : ℝ) + 3 / 4) / (K : ℝ) := by
      field_simp [hK_pos.ne']; ring
    exact ⟨by linarith [hη_mem.1], by linarith [hη_mem.2]⟩
  · intro r₁ r₂ hne
    have hdiff : (((r₁.1 : ℝ) + 1 / 2) / (K : ℝ) + η) - (((r₂.1 : ℝ) + 1 / 2) / (K : ℝ) + η) =
        ((r₁.1 : ℝ) - (r₂.1 : ℝ)) / (K : ℝ) := by ring
    rw [hdiff, abs_div, abs_of_pos hK_pos]
    refine div_le_div_of_nonneg_right ?_ hK_pos.le
    have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (r₂.1 : ℝ) + 1 ≤ (r₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith

/-- **Greedy separated choice from a universal finite grid**:
given a grid `G : Fin K → ℝ` (`G r ∈ [(r+1/2)/K, (r+3/4)/K]`, `G r ∉ F`), an open interval `(a, b) ⊆ (0, 1)`,
a finite set `B : Finset ℝ` of already-placed points, a separation radius `δ > 0`, and `M` slots to fill,
if `1 / K ≤ δ` and `a + 2 * δ + ((B.card + M) : ℝ) * (4 * δ) ≤ b`, then there exist `M` indices
`idx : Fin M → Fin K` such that all chosen points `G (idx i)` lie in `(a + δ, b - δ)` (hence at distance
`≥ δ` from `{a, b}`), at distance `≥ δ` from every point of `B`, and mutually separated by `≥ δ`! -/
theorem greedy_choose_from_grid {K : ℕ} (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ) (hK_fine : 1 / (K : ℝ) ≤ δ)
    (B : Finset ℝ) (M : ℕ)
    (hroom : a + 2 * δ + (((B.card + M : ℕ) : ℝ)) * (4 * δ) ≤ b) :
    ∃ idx : Fin M → Fin K,
      (∀ i : Fin M, a + δ ≤ G (idx i) ∧ G (idx i) ≤ b - δ) ∧
      (∀ (i : Fin M) (x : ℝ), x ∈ B → δ ≤ |G (idx i) - x|) ∧
      (∀ i₁ i₂ : Fin M, i₁ ≠ i₂ → δ ≤ |G (idx i₁) - G (idx i₂)|) := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- Partition `[a + δ, b - δ]` into `B.card + M` disjoint sub-intervals of width `4 * δ`,
  -- each containing a grid point in its middle half! At least `M` sub-intervals avoid ALL `2 * δ`-balls around `B`!
  -- Wait: a single point `x ∈ B` can lie within `δ` of at most ONE grid-chosen point if the chosen sub-interval
  -- centers are separated by `≥ 4 * δ` (because `|c_u - c_v| ≥ 4 δ` and `|G r_u - c_u| ≤ δ` ⇒ `|G r_u - G r_v| ≥ 2 δ`,
  -- so each `x ∈ B` can be `< δ` from AT MOST ONE `G r_u`!!)!
  -- OH!! THAT IS SO CLEAN!! Let `N_slot = B.card + M` slots at centers `c u = a + 2 δ + u * (4 δ)` (`u : Fin (B.card + M)`)!
  let N_slot : ℕ := B.card + M
  have hslot_grid : ∀ u : Fin N_slot, ∃ r : Fin K,
      |G r - (a + 2 * δ + (u.1 : ℝ) * (4 * δ))| ≤ 1 / (K : ℝ) := fun u => by
    let c : ℝ := a + 2 * δ + (u.1 : ℝ) * (4 * δ)
    have hc_lo : δ ≤ c := by dsimp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) u.1]
    have hc_hi : c ≤ 1 - 2 * δ := by
      have hu1 : ((u.1 : ℝ) + 1) ≤ (N_slot : ℝ) := by exact_mod_cast u.2
      dsimp only [c, N_slot] at *; nlinarith
    -- Pick `rNat = Nat.floor (c * K)`: since `δ * K ≥ 1`, `0 ≤ rNat < K` and `|G r - c| ≤ 1 / K`!
    let rNat : ℕ := Nat.floor (c * (K : ℝ))
    have hcK_nn : 0 ≤ c * (K : ℝ) := by positivity
    have hrNat_lt : rNat < K := by
      have hc1 : c < 1 := by linarith
      have hlt : c * (K : ℝ) < (K : ℝ) := by nlinarith
      exact (Nat.floor_lt hcK_nn).mpr hlt
    let r : Fin K := ⟨rNat, hrNat_lt⟩
    refine ⟨r, ?_⟩
    have hfl_le : (rNat : ℝ) ≤ c * (K : ℝ) := Nat.floor_le hcK_nn
    have hlt_fl : c * (K : ℝ) < (rNat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv_le : (rNat : ℝ) / (K : ℝ) ≤ c := (div_le_iff₀ hK_pos).mpr hfl_le
    have hdiv_gt : c < ((rNat : ℝ) + 1) / (K : ℝ) := (lt_div_iff₀ hK_pos).mpr hlt_fl
    have hGr := hG_pos r
    have h1 : (rNat : ℝ) / (K : ℝ) ≤ G r := by
      have : (rNat : ℝ) / (K : ℝ) ≤ ((rNat : ℝ) + 1 / 2) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hK_pos.le
      exact this.trans hGr.1
    have h2 : G r ≤ ((rNat : ℝ) + 1) / (K : ℝ) :=
      hGr.2.trans (div_le_div_of_nonneg_right (by linarith) hK_pos.le)
    rw [abs_le]
    have hsub : ((rNat : ℝ) + 1) / (K : ℝ) - (rNat : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
      field_simp [hK_pos.ne']; ring
    constructor <;> linarith
  choose rOf hrOf using hslot_grid
  -- Every slot `u` has `G (rOf u) ∈ [a + δ, b - δ]` and pairwise `|G (rOf u₁) - G (rOf u₂)| ≥ 2 * δ`!
  have hslot_in : ∀ u : Fin N_slot, a + δ ≤ G (rOf u) ∧ G (rOf u) ≤ b - δ := fun u => by
    have h := abs_le.mp (hrOf u)
    have hu1 : ((u.1 : ℝ) + 1) ≤ (N_slot : ℝ) := by exact_mod_cast u.2
    have h0 : (0 : ℝ) ≤ (u.1 : ℝ) := Nat.cast_nonneg _
    constructor <;> nlinarith
  have hslot_sep : ∀ u₁ u₂ : Fin N_slot, u₁ ≠ u₂ → 2 * δ ≤ |G (rOf u₁) - G (rOf u₂)| := fun u₁ u₂ hne => by
    have h1 := abs_le.mp (hrOf u₁)
    have h2 := abs_le.mp (hrOf u₂)
    have hne' : u₁.1 ≠ u₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (u₁.1 : ℝ) + 1 ≤ (u₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · have : (u₂.1 : ℝ) + 1 ≤ (u₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by nlinarith)]; nlinarith
  -- Count bad slots `badS = {u | ∃ x ∈ B, |G (rOf u) - x| < δ}`: each `x ∈ B` hits at most ONE slot!
  let badS : Finset (Fin N_slot) := Finset.univ.filter fun u => ∃ x ∈ B, |G (rOf u) - x| < δ
  have hbad_le : badS.card ≤ B.card := by
    have hhit : ∀ u ∈ badS, ∃ x ∈ B, |G (rOf u) - x| < δ := fun u hu => (Finset.mem_filter.mp hu).2
    choose hitX hhitB hhitD using hhit
    have hinj : ∀ u₁ (h₁ : u₁ ∈ badS) u₂ (h₂ : u₂ ∈ badS), hitX u₁ h₁ = hitX u₂ h₂ → u₁ = u₂ := by
      intro u₁ h₁ u₂ h₂ hEq
      by_contra hne
      have hsep := hslot_sep u₁ u₂ hne
      have hd1 := hhitD u₁ h₁
      have hd2 := hhitD u₂ h₂
      rw [← hEq] at hd2
      have htri : |G (rOf u₁) - G (rOf u₂)| ≤ |G (rOf u₁) - hitX u₁ h₁| + |G (rOf u₂) - hitX u₁ h₁| := by
        have := abs_sub_le (G (rOf u₁)) (hitX u₁ h₁) (G (rOf u₂))
        rwa [abs_sub_comm (hitX u₁ h₁) (G (rOf u₂))] at this
      linarith
    exact Finset.card_le_card_of_injOn (fun u => if h : u ∈ badS then hitX u h else 0)
      (fun u hu => by simp only [Finset.mem_coe] at hu ⊢; rw [dite_eq_left hu]; exact hhitB u hu)
      (fun u₁ hu₁ u₂ hu₂ hEq => by
        simp only [Finset.mem_coe] at hu₁ hu₂
        dsimp only at hEq
        rw [dite_eq_left hu₁, dite_eq_left hu₂] at hEq
        exact hinj u₁ hu₁ u₂ hu₂ hEq)
  let goodS : Finset (Fin N_slot) := Finset.univ \ badS
  have hgood_ge : M ≤ goodS.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badS)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    dsimp only [goodS, N_slot] at *; omega
  let eG : Fin goodS.card ↪o Fin N_slot := goodS.orderEmbOfFin rfl
  let idx : Fin M → Fin K := fun i => rOf (eG ⟨i.1, lt_of_lt_of_le i.2 hgood_ge⟩)
  refine ⟨idx, fun i => hslot_in _, fun i x hxB => ?_, fun i₁ i₂ hne => ?_⟩
  · have hmem := Finset.orderEmbOfFin_mem goodS rfl ⟨i.1, lt_of_lt_of_le i.2 hgood_ge⟩
    have hnot : eG ⟨i.1, lt_of_lt_of_le i.2 hgood_ge⟩ ∉ badS := (Finset.mem_sdiff.mp hmem).2
    by_contra hlt; push Not at hlt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxB, hlt⟩)
  · have hne_u : eG ⟨i₁.1, lt_of_lt_of_le i₁.2 hgood_ge⟩ ≠ eG ⟨i₂.1, lt_of_lt_of_le i₂.2 hgood_ge⟩ :=
      fun h => hne (Fin.ext (congrArg (Fin.val : Fin goodS.card → ℕ) (eG.injective h)))
    linarith [hslot_sep _ _ hne_u]

end SharpSteinitz
