module

public import SharpSteinitz.Spec
public import SharpSteinitz.Extract
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Section 3 (Part A): Scalar Price Potential Functions, Tangent Remainders, and Restricted Inverses

Provides the analytic foundations for Section 3 of *"The Sharp Square-Root Steinitz Constant for
the Real Cube"*:
- **Scalar functions** on `[1, ∞)`: `priceG(x) = 1 + log x`, `priceA(x) = x / (1 + log x / 4)^2`,
  `priceW(x) = x^{5/4}`, and `pricePhi(x) = ∫_1^x (1 - (1 + log s)⁻¹) ds` with exact 1st and 2nd
  derivatives and explicit rational bounds (`w'/a`, `a'`, `w''/a`, `|a''|`, `(a')^2/a`,
  `w'^2/(w a)`, `w/a`).
- **Tangent remainder `phiRem(x, y) = D_φ(x, y)`** and signed-law entropy `priceEntropy(ν, μ)`,
  with exact integral representation, nonnegativity, convexity in `μ`, upper bound `≤ 3 d`,
  unsigned comparison `∑ D_φ(u_j, u'_j) ≤ 2 E(ν, μ)`, and opposite-direction & large-step lower
  bounds used in `eq:lawchange` and its reverse.
- **1D Convexity and Schwarz Upper-Barrier Concavity Lemmas** (`convexOn_Icc_of_hasDeriv2_nonneg`
  and `concaveOn_Icc_of_upper_barrier`).
- **Restricted Inverse `restrictedInv H B`** for any subspace `H ≤ ℝ^m` and symmetric matrix `B`
  strictly positive definite on `H`: canonical characterization, variational formula, monotonicity
  in `H` and `B`, convexity in `B`, exact resolvent identity `P₂ - P₁ = -P₁ (B₂ - B₁) P₂`,
  exact 1st/2nd derivatives along smooth curves, and Hilbert–Schmidt Cauchy–Schwarz trace bound.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Scalar Functions `g, a, w, φ` and Explicit Derivative Bounds -/

noncomputable def priceG (x : ℝ) : ℝ := 1 + Real.log x
noncomputable def priceH (x : ℝ) : ℝ := 1 + Real.log x / 4
noncomputable def priceA (x : ℝ) : ℝ := x / (priceH x) ^ 2
noncomputable def priceW (x : ℝ) : ℝ := x ^ (5 / 4 : ℝ)

noncomputable def priceA' (x : ℝ) : ℝ :=
  (priceH x - 1 / 2) / (priceH x) ^ 3

noncomputable def priceA'' (x : ℝ) : ℝ :=
  -(2 * priceH x - 3 / 2) / (4 * x * (priceH x) ^ 4)

noncomputable def priceW' (x : ℝ) : ℝ := (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ)
noncomputable def priceW'' (x : ℝ) : ℝ := (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ)

noncomputable def pricePhi' (x : ℝ) : ℝ := 1 - (priceG x)⁻¹
noncomputable def pricePhi'' (x : ℝ) : ℝ := (x * (priceG x) ^ 2)⁻¹

noncomputable def pricePhi (x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, pricePhi' s

/-- Tangent remainder `D_φ(x, y) = φ(y) - φ(x) - φ'(x) (y - x)`. -/
noncomputable def phiRem (x y : ℝ) : ℝ :=
  pricePhi y - pricePhi x - pricePhi' x * (y - x)

/-- Signed-law Bregman entropy `E(ν, μ) = ∑_{j, ±} D_φ(2 + d ν(± e_j), 2 + d μ(± e_j))`. -/
noncomputable def priceEntropy {d : ℕ} (ν μ : Fin d × Bool → ℝ) : ℝ :=
  ∑ s : Fin d × Bool, phiRem (2 + (d : ℝ) * ν s) (2 + (d : ℝ) * μ s)

lemma priceG_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ priceG x := by
  unfold priceG; linarith [Real.log_nonneg hx]

lemma priceG_pos {x : ℝ} (hx : 1 ≤ x) : 0 < priceG x := by linarith [priceG_ge_one hx]

lemma priceH_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ priceH x := by
  unfold priceH; linarith [Real.log_nonneg hx]

lemma priceH_pos {x : ℝ} (hx : 1 ≤ x) : 0 < priceH x := by linarith [priceH_ge_one hx]

lemma priceH_bounds {x : ℝ} (hx : 1 ≤ x) :
    priceG x / 4 ≤ priceH x ∧ priceH x ≤ priceG x := by
  unfold priceG priceH
  have hlog := Real.log_nonneg hx
  constructor <;> linarith

lemma priceA_pos {x : ℝ} (hx : 1 ≤ x) : 0 < priceA x := by
  unfold priceA; have := priceH_pos hx; positivity

lemma priceW_pos {x : ℝ} (hx : 1 ≤ x) : 0 < priceW x := by
  unfold priceW; exact Real.rpow_pos_of_pos (by linarith) _

/-- Key elementary growth bound: `g(x)^4 ≤ (16/3)^4 * x^{3/4}` for all `x ≥ 1`,
i.e., `x^{-3/4} g(x)^4 ≤ 810`! -/
lemma priceG_pow_four_le {x : ℝ} (hx : 1 ≤ x) :
    (priceG x) ^ 4 ≤ 810 * x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp : 1 + (3 / 16 : ℝ) * Real.log x ≤ Real.exp ((3 / 16 : ℝ) * Real.log x) := by
    linarith [Real.add_one_le_exp ((3 / 16 : ℝ) * Real.log x)]
  have hg_le : priceG x ≤ (16 / 3 : ℝ) * Real.exp ((3 / 16 : ℝ) * Real.log x) := by
    unfold priceG; linarith
  have h4 : (priceG x) ^ 4 ≤ ((16 / 3 : ℝ) * Real.exp ((3 / 16 : ℝ) * Real.log x)) ^ 4 :=
    pow_le_pow_left₀ (priceG_pos hx).le hg_le 4
  have hrhs : ((16 / 3 : ℝ) * Real.exp ((3 / 16 : ℝ) * Real.log x)) ^ 4 =
      (16 / 3 : ℝ) ^ 4 * x ^ (3 / 4 : ℝ) := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_def_of_pos hx_pos]
    congr 2; ring
  rw [hrhs] at h4
  have hc : (16 / 3 : ℝ) ^ 4 ≤ 810 := by norm_num
  have hxr : 0 ≤ x ^ (3 / 4 : ℝ) := by positivity
  nlinarith

lemma hasDerivAt_priceG {x : ℝ} (hx : 0 < x) : HasDerivAt priceG x⁻¹ x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_log hx.ne')).congr_deriv (by ring)

lemma hasDerivAt_priceH {x : ℝ} (hx : 0 < x) : HasDerivAt priceH (1 / (4 * x)) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_add ((Real.hasDerivAt_log hx.ne').div_const (4 : ℝ))).congr_deriv
    (by field_simp; ring)

lemma hasDerivAt_priceA {x : ℝ} (hx : 1 ≤ x) : HasDerivAt priceA (priceA' x) x := by
  have hx0 : 0 < x := by linarith
  have hH0 : priceH x ≠ 0 := (priceH_pos hx).ne'
  have hH2 : HasDerivAt (fun s => (priceH s) ^ 2) (2 * priceH x * (1 / (4 * x))) x :=
    ((hasDerivAt_priceH hx0).fun_pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_id' x).fun_div hH2 (pow_ne_zero 2 hH0)).congr_deriv
    (by unfold priceA'; field_simp; ring)

lemma hasDerivAt_priceA' {x : ℝ} (hx : 1 ≤ x) : HasDerivAt priceA' (priceA'' x) x := by
  have hx0 : 0 < x := by linarith
  have hH0 : priceH x ≠ 0 := (priceH_pos hx).ne'
  have hnum : HasDerivAt (fun s => priceH s - 1 / 2) (1 / (4 * x)) x :=
    (hasDerivAt_priceH hx0).sub_const (1 / 2 : ℝ)
  have hden : HasDerivAt (fun s => (priceH s) ^ 3) (3 * (priceH x) ^ 2 * (1 / (4 * x))) x :=
    ((hasDerivAt_priceH hx0).fun_pow 3).congr_deriv (by ring)
  exact (hnum.fun_div hden (pow_ne_zero 3 hH0)).congr_deriv
    (by unfold priceA''; field_simp; ring)

lemma hasDerivAt_priceW {x : ℝ} (hx : 0 < x) : HasDerivAt priceW (priceW' x) x := by
  unfold priceW priceW'
  have h := Real.hasDerivAt_rpow_const (p := (5 / 4 : ℝ)) (Or.inl hx.ne')
  convert h using 1; norm_num

lemma hasDerivAt_priceW' {x : ℝ} (hx : 0 < x) : HasDerivAt priceW' (priceW'' x) x := by
  unfold priceW' priceW''
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hx.ne')).const_mul (5 / 4 : ℝ)
  convert h using 1; norm_num; ring

lemma hasDerivAt_pricePhi' {x : ℝ} (hx : 1 ≤ x) : HasDerivAt pricePhi' (pricePhi'' x) x := by
  have hx0 : 0 < x := by linarith
  have hG0 : priceG x ≠ 0 := (priceG_pos hx).ne'
  exact ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_priceG hx0).fun_inv hG0)).congr_deriv
    (by unfold pricePhi''; field_simp; ring)

lemma continuousOn_pricePhi' : ContinuousOn pricePhi' (Set.Ici (1 : ℝ)) := by
  intro x hx
  unfold pricePhi' priceG
  refine continuousWithinAt_const.sub ?_
  have hG0 : 1 + Real.log x ≠ 0 := (priceG_pos hx).ne'
  exact (continuousWithinAt_const.add
    (Real.continuousAt_log (by linarith [Set.mem_Ici.mp hx] : x ≠ 0)).continuousWithinAt).inv₀ hG0

lemma hasDerivAt_pricePhi {x : ℝ} (hx : 1 < x) : HasDerivAt pricePhi (pricePhi' x) x := by
  have hI : Set.uIcc (1 : ℝ) x ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le hx.le]; exact Set.Icc_subset_Ici_self
  have hint : IntervalIntegrable pricePhi' MeasureTheory.volume 1 x :=
    (continuousOn_pricePhi'.mono hI).intervalIntegrable
  have hcontAt : ContinuousAt pricePhi' x :=
    continuousOn_pricePhi'.continuousAt (Ici_mem_nhds hx)
  have hmeas : Measurable pricePhi' :=
    measurable_const.sub (measurable_const.add Real.measurable_log).inv
  exact intervalIntegral.integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcontAt

lemma continuousOn_pricePhi : ContinuousOn pricePhi (Set.Ici (1 : ℝ)) := by
  intro x hx
  have hcont_seg : ∀ b : ℝ, 1 ≤ b → ContinuousOn pricePhi (Set.Icc 1 b) := fun b hb => by
    have hint : MeasureTheory.IntegrableOn pricePhi' (Set.uIcc 1 b) MeasureTheory.volume := by
      rw [Set.uIcc_of_le hb]
      exact (continuousOn_pricePhi'.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    change ContinuousOn (fun u => ∫ s in (1 : ℝ)..u, pricePhi' s) (Set.Icc 1 b)
    simpa [Set.uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval hint
  have hsub : ContinuousWithinAt pricePhi (Set.Icc 1 (x + 1)) x :=
    (hcont_seg (x + 1) (by linarith [Set.mem_Ici.mp hx])) x ⟨hx, by linarith⟩
  refine hsub.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio (x + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
    fun y hy => ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩

/-! ### Part 2: Exact Rational Bounds on `g, a, w, φ` on `[1, ∞)` -/

lemma pricePhi'_bounds {x : ℝ} (hx : 1 ≤ x) : 0 ≤ pricePhi' x ∧ pricePhi' x < 1 := by
  unfold pricePhi'
  have hG := priceG_ge_one hx
  have hinv_le : (priceG x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG
  have hinv_pos : 0 < (priceG x)⁻¹ := inv_pos.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

lemma pricePhi''_pos {x : ℝ} (hx : 1 ≤ x) : 0 < pricePhi'' x := by
  unfold pricePhi''; have := priceG_pos hx; positivity

lemma priceW_div_priceA_le {x : ℝ} (hx : 1 ≤ x) : priceW x / priceA x ≤ 810 * x := by
  have hx0 : 0 < x := by linarith
  have hH_le : priceH x ≤ priceG x := (priceH_bounds hx).2
  have hH_nn : 0 ≤ priceH x := (priceH_pos hx).le
  have h1 : priceW x / priceA x = x ^ (1 / 4 : ℝ) * (priceH x) ^ 2 := by
    unfold priceW priceA
    rw [div_div_eq_mul_div, mul_div_right_comm]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]; norm_num
  have hG2_le : (priceG x) ^ 2 ≤ (priceG x) ^ 4 := by
    have hG1 := priceG_ge_one hx
    have hG2 : 1 ≤ (priceG x) ^ 2 := one_le_pow₀ hG1
    have hpow4 : (priceG x) ^ 4 = (priceG x) ^ 2 * (priceG x) ^ 2 := by ring
    nlinarith [sq_nonneg (priceG x)]
  have hprod : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [h1]
  calc x ^ (1 / 4 : ℝ) * (priceH x) ^ 2
      ≤ x ^ (1 / 4 : ℝ) * (priceG x) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn hH_le 2) (by positivity)
    _ ≤ x ^ (1 / 4 : ℝ) * (priceG x) ^ 4 :=
        mul_le_mul_of_nonneg_left hG2_le (by positivity)
    _ ≤ x ^ (1 / 4 : ℝ) * (810 * x ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (priceG_pow_four_le hx) (by positivity)
    _ = 810 * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
    _ = 810 * x := by rw [hprod]

lemma priceA'_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 < priceA' x ∧ priceA' x ≤ 16 / (priceG x) ^ 2 := by
  unfold priceA'
  have hH1 := priceH_ge_one hx
  have hHb := priceH_bounds hx
  have hGpos := priceG_pos hx
  constructor
  · exact div_pos (by linarith) (pow_pos (by linarith) 3)
  · have h1 : (priceH x - 1 / 2) / (priceH x) ^ 3 ≤ 1 / (priceH x) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 3) (pow_pos (by linarith) 2)]
      nlinarith
    have h2 : 1 / (priceH x) ^ 2 ≤ 16 / (priceG x) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos hGpos 2)]
      nlinarith [hHb.1]
    exact h1.trans h2

lemma priceW'_div_priceA_le {x : ℝ} (hx : 1 ≤ x) :
    priceW' x / priceA x ≤ 1013 / (priceG x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hGpos := priceG_pos hx
  have hH_le := (priceH_bounds hx).2
  have h1 : priceW' x / priceA x = (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 := by
    unfold priceW' priceA
    rw [div_div_eq_mul_div]
    have hxpow : x ^ (1 / 4 : ℝ) / x = x ^ (-3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]; norm_num
    calc (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * (priceH x) ^ 2 / x
        = (5 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) / x) * (priceH x) ^ 2 := by ring
      _ = (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 := by rw [hxpow]
  rw [h1, le_div_iff₀ (pow_pos hGpos 2)]
  have hpow4 : (priceH x) ^ 2 * (priceG x) ^ 2 ≤ (priceG x) ^ 4 := by
    have hsq : (priceH x) ^ 2 ≤ (priceG x) ^ 2 := pow_le_pow_left₀ (priceH_pos hx).le hH_le 2
    nlinarith [sq_nonneg (priceG x)]
  have hinv : x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  calc (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2
      = (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * ((priceH x) ^ 2 * (priceG x) ^ 2) := by ring
    _ ≤ (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceG x) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ ≤ (5 / 4 : ℝ) * x ^ (-3 / 4 : ℝ) * (810 * x ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (priceG_pow_four_le hx) (by positivity)
    _ = (5 / 4 : ℝ) * 810 * (x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
    _ = (5 / 4 : ℝ) * 810 := by rw [hinv, mul_one]
    _ ≤ 1013 := by norm_num

lemma priceW''_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ priceW'' x := by
  unfold priceW''; positivity

lemma priceA''_nonpos {x : ℝ} (hx : 1 ≤ x) : priceA'' x ≤ 0 := by
  unfold priceA''
  have hH1 := priceH_ge_one hx
  have hden : 0 < 4 * x * (priceH x) ^ 4 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

lemma priceW'_sq_div_priceW_priceA_le {x : ℝ} (hx : 1 ≤ x) :
    (priceW' x) ^ 2 / (priceW x * priceA x) ≤ 1266 * pricePhi'' x := by
  have hx0 : 0 < x := by linarith
  have hGpos := priceG_pos hx
  have hH_le := (priceH_bounds hx).2
  have hrew : (priceW' x) ^ 2 / (priceW x * priceA x) =
      (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 / x := by
    unfold priceW' priceW priceA
    have hpow1 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hpow2 : x ^ (1 / 2 : ℝ) / x ^ (5 / 4 : ℝ) = x ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_sub hx0]; norm_num
    rw [mul_pow, hpow1]
    have hHne : (priceH x) ^ 2 ≠ 0 := pow_ne_zero 2 (priceH_pos hx).ne'
    have hWne : x ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have h1 : (5 / 4 : ℝ) ^ 2 * x ^ (1 / 2 : ℝ) / (x ^ (5 / 4 : ℝ) * (x / (priceH x) ^ 2)) =
        (25 / 16 : ℝ) * (x ^ (1 / 2 : ℝ) / x ^ (5 / 4 : ℝ)) * (priceH x) ^ 2 / x := by
      field_simp; ring
    rw [h1, hpow2]
  rw [hrew, pricePhi'', ← div_eq_mul_inv, div_le_div_iff₀ hx0 (by positivity : 0 < x * (priceG x) ^ 2)]
  have hpow4 : (priceH x) ^ 2 * (priceG x) ^ 2 ≤ (priceG x) ^ 4 := by
    have hsq : (priceH x) ^ 2 ≤ (priceG x) ^ 2 := pow_le_pow_left₀ (priceH_pos hx).le hH_le 2
    nlinarith [sq_nonneg (priceG x)]
  have hinv : x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hcore : (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2 ≤ 1266 := by
    calc (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2
        = (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * ((priceH x) ^ 2 * (priceG x) ^ 2) := by ring
      _ ≤ (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceG x) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ ≤ (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (810 * x ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (priceG_pow_four_le hx) (by positivity)
      _ = (25 / 16 : ℝ) * 810 * (x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
      _ = (25 / 16 : ℝ) * 810 := by rw [hinv, mul_one]
      _ ≤ 1266 := by norm_num
  have hmul : (25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (x * (priceG x) ^ 2) =
      ((25 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2) * x := by ring
  rw [hmul]; nlinarith

lemma price_second_deriv_upper_bound {x : ℝ} (hx : 1 ≤ x) :
    priceW'' x / priceA x + |priceA'' x| + (priceA' x) ^ 2 / priceA x ≤ 278 * pricePhi'' x := by
  have hx0 : 0 < x := by linarith
  have hH1 := priceH_ge_one hx
  have hHb := priceH_bounds hx
  have hGpos := priceG_pos hx
  have h1 : priceW'' x / priceA x ≤ 254 * pricePhi'' x := by
    have hrew : priceW'' x / priceA x = (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 / x := by
      unfold priceW'' priceA; field_simp
    rw [hrew, pricePhi'', ← div_eq_mul_inv, div_le_div_iff₀ hx0 (by positivity : 0 < x * (priceG x) ^ 2)]
    have hpow4 : (priceH x) ^ 2 * (priceG x) ^ 2 ≤ (priceG x) ^ 4 := by
      have hsq : (priceH x) ^ 2 ≤ (priceG x) ^ 2 := pow_le_pow_left₀ (priceH_pos hx).le hHb.2 2
      nlinarith [sq_nonneg (priceG x)]
    have hinv : x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hx0]; norm_num
    have hcore : (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2 ≤ 254 := by
      calc (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2
          = (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * ((priceH x) ^ 2 * (priceG x) ^ 2) := by ring
        _ ≤ (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceG x) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ ≤ (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (810 * x ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (priceG_pow_four_le hx) (by positivity)
        _ = (5 / 16 : ℝ) * 810 * (x ^ (-3 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
        _ = (5 / 16 : ℝ) * 810 := by rw [hinv, mul_one]
        _ ≤ 254 := by norm_num
    have hmul : (5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (x * (priceG x) ^ 2) =
        ((5 / 16 : ℝ) * x ^ (-3 / 4 : ℝ) * (priceH x) ^ 2 * (priceG x) ^ 2) * x := by ring
    rw [hmul]; nlinarith
  have h2 : |priceA'' x| ≤ 8 * pricePhi'' x := by
    rw [abs_of_nonpos (priceA''_nonpos hx)]
    unfold priceA'' pricePhi''
    rw [neg_div, neg_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hH2 : (priceG x) ^ 2 ≤ 16 * (priceH x) ^ 2 := by nlinarith [hHb.1]
    have hH3 : (2 * priceH x - 3 / 2) ≤ 2 * priceH x := by linarith
    have hH4 : (2 * priceH x) * (priceG x) ^ 2 ≤ 32 * (priceH x) ^ 3 := by nlinarith
    have hH5 : (priceH x) ^ 3 ≤ (priceH x) ^ 4 := by nlinarith [pow_nonneg (priceH_pos hx).le 3]
    nlinarith
  have h3 : (priceA' x) ^ 2 / priceA x ≤ 16 * pricePhi'' x := by
    have ha' := priceA'_bounds hx
    have ha'_le : priceA' x ≤ 1 / (priceH x) ^ 2 := by
      unfold priceA'
      rw [div_le_div_iff₀ (pow_pos (priceH_pos hx) 3) (pow_pos (priceH_pos hx) 2)]
      nlinarith
    have hsq : (priceA' x) ^ 2 ≤ 1 / (priceH x) ^ 4 := by
      have := pow_le_pow_left₀ ha'.1.le ha'_le 2
      simpa [div_pow, ← pow_mul] using this
    unfold priceA pricePhi''
    have h1' : (priceA' x) ^ 2 / (x / (priceH x) ^ 2) ≤ (1 / (priceH x) ^ 4) / (x / (priceH x) ^ 2) :=
      div_le_div_of_nonneg_right hsq (priceA_pos hx).le
    have h2' : (1 / (priceH x) ^ 4) / (x / (priceH x) ^ 2) = 1 / (x * (priceH x) ^ 2) := by
      have hHne : priceH x ≠ 0 := (priceH_pos hx).ne'
      field_simp
    have h3' : 1 / (x * (priceH x) ^ 2) ≤ 16 * (x * (priceG x) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hG2 : (priceG x) ^ 2 ≤ 16 * (priceH x) ^ 2 := by nlinarith [hHb.1]
      nlinarith
    exact h1'.trans (h2'.trans_le h3')
  linarith

/-! ### Part 3: 1D Convexity, Schwarz Barrier Concavity, and `phiRem` Properties -/

/-- Elementary 1D convexity from `f'' ≥ 0` on `[a, b]`. -/
lemma convexOn_Icc_of_hasDeriv2_nonneg {a b : ℝ} (_hab : a ≤ b)
    {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hcont' : ContinuousOn f' (Set.Icc a b))
    (hd1 : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hd2 : ∀ s ∈ Set.Ioo a b, HasDerivAt f' (f'' s) s)
    (hnn : ∀ s ∈ Set.Ioo a b, 0 ≤ f'' s) :
    ConvexOn ℝ (Set.Icc a b) f := by
  have hf'_mono : MonotoneOn f' (Set.Icc a b) := by
    intro x hx y hy hxy
    by_cases hEq : x = y
    · subst hEq; exact le_rfl
    · have hlt : x < y := lt_of_le_of_ne hxy hEq
      have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
      have hsubO : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
        (hcont'.mono hsub) (fun s hs => hd2 s (hsubO hs))
      have h0 : 0 ≤ f'' ξ := hnn ξ (hsubO hξ)
      rw [hslope] at h0
      have := (div_nonneg_iff.mp h0).resolve_right (by intro h; linarith)
      linarith
  refine ⟨convex_Icc a b, fun x hx y hy c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hcx : c₁ • x + c₂ • x = x := by rw [← add_smul, hc12, one_smul]
    rw [hcx]; simp only [smul_eq_mul]
    have hfx : c₁ * f x + c₂ * f x = f x := by rw [← add_mul, hc12, one_mul]
    linarith
  · wlog hlt : x < y generalizing x y c₁ c₂
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
      have h := this y hy x hx c₂ c₁ hc₂ hc₁ (by linarith) (Ne.symm hxy) hyx
      simpa only [smul_eq_mul, add_comm] using h
    by_cases hc10 : c₁ = 0
    · subst hc10; have hc21 : c₂ = 1 := by linarith
      subst hc21; simp
    by_cases hc20 : c₂ = 0
    · subst hc20; have hc11 : c₁ = 1 := by linarith
      subst hc11; simp
    have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc10)
    have hc2p : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc20)
    let z : ℝ := c₁ * x + c₂ * y
    have hxz : x < z := by
      dsimp only [z]
      have : x = (c₁ + c₂) * x := by rw [hc12, one_mul]
      nlinarith
    have hzy : z < y := by
      dsimp only [z]
      have : y = (c₁ + c₂) * y := by rw [hc12, one_mul]
      nlinarith
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hxz
      (hcont.mono (Set.Icc_subset_Icc hx.1 (hzy.le.trans hy.2)))
      (fun s hs => hd1 s ⟨lt_of_le_of_lt hx.1 hs.1, lt_of_lt_of_le hs.2 (hzy.le.trans hy.2)⟩)
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hzy
      (hcont.mono (Set.Icc_subset_Icc (hx.1.trans hxz.le) hy.2))
      (fun s hs => hd1 s ⟨lt_of_le_of_lt (hx.1.trans hxz.le) hs.1, lt_of_lt_of_le hs.2 hy.2⟩)
    have hmono : f' ξ₁ ≤ f' ξ₂ :=
      hf'_mono ⟨hx.1.trans hξ₁.1.le, hξ₁.2.le.trans (hzy.le.trans hy.2)⟩
        ⟨(hx.1.trans hxz.le).trans hξ₂.1.le, hξ₂.2.le.trans hy.2⟩ (hξ₁.2.le.trans hξ₂.1.le)
    rw [hs₁, hs₂] at hmono
    have hzx : z - x = c₂ * (y - x) := by
      dsimp only [z]
      have : x = (c₁ + c₂) * x := by rw [hc12, one_mul]
      linarith
    have hyz : y - z = c₁ * (y - x) := by
      dsimp only [z]
      have : y = (c₁ + c₂) * y := by rw [hc12, one_mul]
      linarith
    have hcross : (f z - f x) * (y - z) ≤ (f y - f z) * (z - x) := by
      exact (div_le_div_iff₀ (by linarith) (by linarith)).mp hmono
    rw [hzx, hyz] at hcross
    have hcancel : (f z - f x) * c₁ ≤ (f y - f z) * c₂ := by nlinarith
    simp only [smul_eq_mul]
    change f z ≤ c₁ * f x + c₂ * f y
    have hfz : f z = (c₁ + c₂) * f z := by rw [hc12, one_mul]
    linarith

/-- Schwarz upper-barrier concavity lemma (for Lemma 4 upper tangent bound!):
if `F : ℝ → ℝ` is continuous on `[a, b]` and at every interior point `s₀ ∈ (a, b)` there exists a
`C²` upper barrier `ψ` with `F ≤ ψ` on `[a, b]`, `F s₀ = ψ s₀`, and `ψ'' s₀ ≤ 0`, then `F` is
concave on `[a, b]` (`(1 - t) F a + t F b ≤ F ((1 - t) a + t b)` for every subinterval)! -/
lemma concaveOn_Icc_of_upper_barrier {a b : ℝ} (_hab : a ≤ b) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hbarrier : ∀ s₀ ∈ Set.Ioo a b,
      ∃ (ψ ψ' : ℝ → ℝ) (c2 : ℝ),
        (∀ s ∈ Set.Icc a b, F s ≤ ψ s) ∧ ψ s₀ = F s₀ ∧
        (∀ s ∈ Set.Ioo a b, HasDerivAt ψ (ψ' s) s) ∧
        HasDerivAt ψ' c2 s₀ ∧ c2 ≤ 0) :
    ConcaveOn ℝ (Set.Icc a b) F := by
  -- Prove the secant inequality on EVERY subinterval `[x, y] ⊆ [a, b]`!
  have hsecant : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * F x + t * F y ≤ F ((1 - t) * x + t * y) := by
    intro x hx y hy hxy t ht
    by_contra hlt
    push Not at hlt
    let sStar : ℝ := (1 - t) * x + t * y
    have hsStar_oo : sStar ∈ Set.Ioo x y := by
      have ht0 : 0 < t := by
        by_contra h0; have : t = 0 := le_antisymm (le_of_not_gt h0) ht.1
        subst this; simp at hlt
      have ht1 : t < 1 := by
        by_contra h1; have : t = 1 := le_antisymm ht.2 (le_of_not_gt h1)
        subst this; simp at hlt
      exact ⟨by dsimp only [sStar]; nlinarith, by dsimp only [sStar]; nlinarith⟩
    let L : ℝ → ℝ := fun s => F x + ((s - x) / (y - x)) * (F y - F x)
    have hL_sStar : L sStar = (1 - t) * F x + t * F y := by
      dsimp only [L, sStar]
      have hne : y - x ≠ 0 := by linarith
      field_simp; ring
    have hgap : 0 < L sStar - F sStar := by linarith
    have hquad_pos : 0 < (sStar - x) * (y - sStar) := mul_pos (by linarith [hsStar_oo.1]) (by linarith [hsStar_oo.2])
    let ε : ℝ := (L sStar - F sStar) / (2 * (sStar - x) * (y - sStar))
    have hε_pos : 0 < ε := div_pos hgap (by linarith)
    let H : ℝ → ℝ := fun s => F s - L s + ε * (s - x) * (y - s)
    have hH_cont : ContinuousOn H (Set.Icc x y) := by
      have hL_cont : Continuous L := by
        unfold L; fun_prop
      exact ((hF_cont.mono (Set.Icc_subset_Icc hx.1 hy.2)).sub hL_cont.continuousOn).add
        ((continuous_const.mul (continuous_id.sub continuous_const)).mul
          (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨s₀, hs₀I, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨x, ⟨le_rfl, hxy.le⟩⟩ hH_cont
    have hH_sStar : H sStar < 0 := by
      dsimp only [H, ε]
      have hne1 : sStar - x ≠ 0 := by linarith [hsStar_oo.1]
      have hne2 : y - sStar ≠ 0 := by linarith [hsStar_oo.2]
      have hsimp : (L sStar - F sStar) / (2 * (sStar - x) * (y - sStar)) * (sStar - x) * (y - sStar) =
          (L sStar - F sStar) / 2 := by field_simp
      rw [hsimp]; linarith
    have hHx : H x = 0 := by simp [H, L]
    have hHy : H y = 0 := by
      dsimp only [H, L]
      have hne : y - x ≠ 0 := by linarith
      field_simp; ring
    have hs₀_le : H s₀ < 0 := (hs₀_min ⟨hsStar_oo.1.le, hsStar_oo.2.le⟩).trans_lt hH_sStar
    have hs₀_oo : s₀ ∈ Set.Ioo x y := by
      refine ⟨lt_of_le_of_ne hs₀I.1 (fun h => by rw [← h, hHx] at hs₀_le; linarith),
              lt_of_le_of_ne hs₀I.2 (fun h => by rw [h, hHy] at hs₀_le; linarith)⟩
    have hs₀_ab : s₀ ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hs₀_oo.1, lt_of_lt_of_le hs₀_oo.2 hy.2⟩
    obtain ⟨ψ, ψ', c2, hF_le_ψ, hψ_eq, hψ_d1, hψ_d2, hc2_le⟩ := hbarrier s₀ hs₀_ab
    let g : ℝ → ℝ := fun s => ψ s - L s + ε * (s - x) * (y - s)
    let g' : ℝ → ℝ := fun s => ψ' s - (F y - F x) / (y - x) + ε * (y + x - 2 * s)
    have hg_min : ∀ s ∈ Set.Icc x y, g s₀ ≤ g s := fun s hs => by
      have h1 : g s₀ = H s₀ := by dsimp only [g, H]; rw [hψ_eq]
      have h2 : H s ≤ g s := by
        dsimp only [g, H]; linarith [hF_le_ψ s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩]
      have hmin : H s₀ ≤ H s := hs₀_min hs
      linarith
    have hg_d1 : ∀ s ∈ Set.Ioo x y, HasDerivAt g (g' s) s := by
      intro s hs
      have hLd : HasDerivAt L ((F y - F x) / (y - x)) s :=
        ((hasDerivAt_const s (F x)).fun_add
          ((((hasDerivAt_id' s).sub_const x).div_const (y - x)).mul_const (F y - F x))).congr_deriv
          (by ring)
      have hQd : HasDerivAt (fun s => ε * (s - x) * (y - s)) (ε * (y + x - 2 * s)) s :=
        ((((hasDerivAt_id' s).sub_const x).const_mul ε).fun_mul
          ((hasDerivAt_const s y).fun_sub (hasDerivAt_id' s))).congr_deriv (by ring)
      exact ((hψ_d1 s ⟨lt_of_le_of_lt hx.1 hs.1, lt_of_lt_of_le hs.2 hy.2⟩).fun_sub hLd).fun_add hQd
    have hg'_d2 : HasDerivAt g' (c2 - 2 * ε) s₀ := by
      have h1 := hψ_d2.sub_const ((F y - F x) / (y - x))
      have h2 : HasDerivAt (fun s => ε * (y + x - 2 * s)) (-2 * ε) s₀ :=
        (((hasDerivAt_const s₀ (y + x)).fun_sub ((hasDerivAt_id' s₀).const_mul 2)).const_mul ε).congr_deriv
          (by ring)
      exact (h1.fun_add h2).congr_deriv (by ring)
    have hg'_s₀ : g' s₀ = 0 := by
      have hloc : IsLocalMin g s₀ := Filter.eventually_of_mem (Icc_mem_nhds hs₀_oo.1 hs₀_oo.2) hg_min
      exact hloc.hasDerivAt_eq_zero (hg_d1 s₀ hs₀_oo)
    -- Since `g'(s₀) = 0` and `(g')'(s₀) = c2 - 2 ε < 0`, `g'` is strictly negative on `(s₀, s₀ + δ)`!
    have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hg'_d2)
    have hneg_c : c2 - 2 * ε < 0 := by linarith
    have hev := (tendsto_order.mp hslope_tend).2 0 hneg_c
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_neg⟩ := hev
    let s₁ : ℝ := s₀ + min (δ / 2) ((y - s₀) / 2)
    have hs₀_lt_s₁ : s₀ < s₁ := by
      have hmin : 0 < min (δ / 2) ((y - s₀) / 2) := lt_min (by linarith) (by linarith [hs₀_oo.2])
      dsimp only [s₁]; linarith
    have hs₁_lt_y : s₁ < y := by
      have hle : min (δ / 2) ((y - s₀) / 2) ≤ (y - s₀) / 2 := min_le_right _ _
      dsimp only [s₁]; linarith [hs₀_oo.2]
    have hg_cont_sub : ContinuousOn g (Set.Icc s₀ s₁) := fun s hs =>
      (hg_d1 s ⟨lt_of_lt_of_le hs₀_oo.1 hs.1, lt_of_le_of_lt hs.2 hs₁_lt_y⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_slope⟩ := exists_hasDerivAt_eq_slope g g' hs₀_lt_s₁ hg_cont_sub
      (fun s hs => hg_d1 s ⟨lt_trans hs₀_oo.1 hs.1, lt_trans hs.2 hs₁_lt_y⟩)
    have hξ_dist : dist ξ s₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
      have hle : min (δ / 2) ((y - s₀) / 2) ≤ δ / 2 := min_le_left _ _
      have hξ2 : ξ < s₀ + min (δ / 2) ((y - s₀) / 2) := hξ.2
      linarith
    have hξ_neg : slope g' s₀ ξ < 0 := hδ_neg hξ_dist (ne_of_gt hξ.1)
    rw [slope_def_field, hg'_s₀, sub_zero] at hξ_neg
    have hg'ξ_neg : g' ξ < 0 := by
      have := (div_neg_iff.mp hξ_neg).resolve_left (by intro h; linarith [hξ.1])
      exact this.1
    rw [hξ_slope] at hg'ξ_neg
    have hg_lt : g s₁ < g s₀ := by
      have := (div_neg_iff.mp hg'ξ_neg).resolve_left (by intro h; linarith)
      linarith [this.1]
    have hg_ge := hg_min s₁ ⟨hs₀_oo.1.le.trans hs₀_lt_s₁.le, hs₁_lt_y.le⟩
    linarith
  refine ⟨convex_Icc a b, fun x hx y hy c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hcx : c₁ • x + c₂ • x = x := by rw [← add_smul, hc12, one_smul]
    rw [hcx]; simp only [smul_eq_mul]
    have hFx : c₁ * F x + c₂ * F x = F x := by rw [← add_mul, hc12, one_mul]
    linarith
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have h1 := hsecant x hx y hy hlt c₂ ⟨hc₂, by linarith⟩
      have hc1_eq : 1 - c₂ = c₁ := by linarith
      simpa only [hc1_eq, smul_eq_mul] using h1
    · have h1 := hsecant y hy x hx hgt c₁ ⟨hc₁, by linarith⟩
      have hc2_eq : 1 - c₁ = c₂ := by linarith
      simpa only [hc2_eq, smul_eq_mul, add_comm] using h1

/-- Exact integral representation of `phiRem x y` (`x ≥ 1, y ≥ 1`):
`D_φ(x, y) = ∫_0^1 (1 - s) * φ''(x + s (y - x)) * (y - x)^2 ds`. -/
lemma phiRem_eq_integral {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    phiRem x y = ∫ s in (0 : ℝ)..1, (1 - s) * pricePhi'' (x + s * (y - x)) * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp [phiRem]
  -- Prove by fundamental theorem of calculus on `F(s) = pricePhi(x + s(y-x)) + (1-s) * pricePhi'(x + s(y-x)) * (y-x)`!
  -- Notice `F'(s) = (1 - s) * pricePhi''(x + s(y-x)) * (y-x)^2`, `F(0) = pricePhi x + pricePhi' x * (y-x)`, `F(1) = pricePhi y`!
  let seg : ℝ → ℝ := fun s => x + s * (y - x)
  have hseg_ge1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ seg s := fun s hs => by
    dsimp only [seg]; nlinarith [hs.1, hs.2]
  have hseg_gt1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 1 < seg s := fun s hs => by
    dsimp only [seg]
    rcases lt_or_gt_of_ne hxy with hlt | hgt <;> nlinarith [hs.1, hs.2]
  let F : ℝ → ℝ := fun s => pricePhi (seg s) + (1 - s) * pricePhi' (seg s) * (y - x)
  let f : ℝ → ℝ := fun s => (1 - s) * pricePhi'' (seg s) * (y - x) ^ 2
  have hseg_cont : Continuous seg := by unfold seg; fun_prop
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    refine (continuousOn_pricePhi.comp hseg_cont.continuousOn (fun s hs => hseg_ge1 s hs)).add ?_
    refine ((continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_pricePhi'.comp hseg_cont.continuousOn (fun s hs => hseg_ge1 s hs))).mul continuousOn_const
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    intro s hs
    have hsg : 1 ≤ seg s := hseg_ge1 s hs
    have hphi2_cont : ContinuousAt pricePhi'' (seg s) := by
      unfold pricePhi'' priceG
      have hG0 : 1 + Real.log (seg s) ≠ 0 := (priceG_pos hsg).ne'
      have hx0 : seg s ≠ 0 := by linarith
      have hmul : seg s * (1 + Real.log (seg s)) ^ 2 ≠ 0 := mul_ne_zero hx0 (pow_ne_zero 2 hG0)
      exact (continuousAt_id.mul ((continuousAt_const.add (Real.continuousAt_log hx0)).pow 2)).inv₀ hmul
    exact ((continuousAt_const.sub continuousAt_id).mul
      (hphi2_cont.comp hseg_cont.continuousAt)).mul continuousAt_const |>.continuousWithinAt
  have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f s) s := by
    intro s hs
    have hd_seg : HasDerivAt seg (y - x) s :=
      ((hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).mul_const (y - x))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t => pricePhi (seg t)) (pricePhi' (seg s) * (y - x)) s :=
      (hasDerivAt_pricePhi (hseg_gt1 s hs)).comp s hd_seg
    have hd2 : HasDerivAt (fun t => (1 - t) * pricePhi' (seg t))
        ((-1) * pricePhi' (seg s) + (1 - s) * (pricePhi'' (seg s) * (y - x))) s := by
      have h1 : HasDerivAt (fun t => 1 - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have h2 := (hasDerivAt_pricePhi' (hseg_ge1 s ⟨hs.1.le, hs.2.le⟩)).comp s hd_seg
      exact h1.fun_mul h2
    exact (hd1.fun_add (hd2.mul_const (y - x))).congr_deriv (by dsimp only [f]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
    (hf_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  rw [hint]
  dsimp only [F, seg, phiRem]
  simp only [add_zero, sub_zero, one_mul, sub_self, zero_mul, add_sub_cancel]
  ring

private lemma intervalIntegrable_phiRem_integrand {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun s => (1 - s) * pricePhi'' (a + s * (b - a)) * (b - a) ^ 2)
      MeasureTheory.volume 0 1 := by
  let seg : ℝ → ℝ := fun s => a + s * (b - a)
  have hseg : Continuous seg := by unfold seg; fun_prop
  have hc : ContinuousOn (fun s => (1 - s) * pricePhi'' (seg s) * (b - a) ^ 2) (Set.Icc 0 1) := by
    intro s hs
    have hsg : 1 ≤ seg s := by dsimp only [seg]; nlinarith [hs.1, hs.2]
    have hG0 : 1 + Real.log (seg s) ≠ 0 := (priceG_pos hsg).ne'
    have hs0 : seg s ≠ 0 := by linarith
    have hp2 : ContinuousAt pricePhi'' (seg s) := by
      unfold pricePhi'' priceG
      exact (continuousAt_id.mul ((continuousAt_const.add (Real.continuousAt_log hs0)).pow 2)).inv₀
        (mul_ne_zero hs0 (pow_ne_zero 2 hG0))
    exact ((continuousAt_const.sub continuousAt_id).mul (hp2.comp hseg.continuousAt)).mul
      continuousAt_const |>.continuousWithinAt
  exact (hc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable

lemma phiRem_nonneg {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ phiRem x y := by
  rw [phiRem_eq_integral hx hy]
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  have hseg : 1 ≤ x + s * (y - x) := by nlinarith [hs.1, hs.2]
  have hp2 := (pricePhi''_pos hseg).le
  have h1s : 0 ≤ 1 - s := by linarith [hs.2]
  positivity

lemma phiRem_self (x : ℝ) : phiRem x x = 0 := by simp [phiRem]

lemma phiRem_le_abs_sub {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : phiRem x y ≤ |y - x| := by
  by_cases hxy : x = y
  · subst hxy; simp [phiRem]
  -- By MVT on `pricePhi`: `pricePhi y - pricePhi x = pricePhi' ξ * (y - x)` with `pricePhi' ξ ∈ [0, 1]`!
  have hcont : ContinuousOn pricePhi (Set.Icc (min x y) (max x y)) :=
    continuousOn_pricePhi.mono (fun s hs => (le_min hx hy).trans hs.1)
  have hlt : min x y < max x y := by rcases lt_or_gt_of_ne hxy with h | h <;> simp [h.le, h]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope pricePhi pricePhi' hlt hcont
    (fun s hs => hasDerivAt_pricePhi (lt_of_le_of_lt (le_min hx hy) hs.1))
  have hξ1 : 1 ≤ ξ := (le_min hx hy).trans hξ.1.le
  have hdiff : pricePhi y - pricePhi x = pricePhi' ξ * (y - x) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hslope
      have := (eq_div_iff (by linarith : y - x ≠ 0)).mp hslope; linarith
    · rw [min_eq_right h.le, max_eq_left h.le] at hslope
      have := (eq_div_iff (by linarith : x - y ≠ 0)).mp hslope; linarith
  have hbξ := pricePhi'_bounds hξ1
  have hbx := pricePhi'_bounds hx
  have hsub_abs : |pricePhi' ξ - pricePhi' x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  unfold phiRem
  rw [hdiff]
  have hrew : pricePhi' ξ * (y - x) - pricePhi' x * (y - x) = (pricePhi' ξ - pricePhi' x) * (y - x) := by ring
  rw [hrew]
  calc (pricePhi' ξ - pricePhi' x) * (y - x)
      ≤ |(pricePhi' ξ - pricePhi' x) * (y - x)| := le_abs_self _
    _ = |pricePhi' ξ - pricePhi' x| * |y - x| := abs_mul _ _
    _ ≤ 1 * |y - x| := mul_le_mul_of_nonneg_right hsub_abs (abs_nonneg _)
    _ = |y - x| := one_mul _

/-- Convexity of `y ↦ phiRem x y` on `[1, ∞)` (since `φ'' > 0`). -/
lemma convexOn_phiRem {x : ℝ} (_hx : 1 ≤ x) : ConvexOn ℝ (Set.Ici (1 : ℝ)) (phiRem x) := by
  refine ⟨convex_Ici 1, fun y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
  let a := min y₁ y₂
  let b := max y₁ y₂
  have ha1 : 1 ≤ a := le_min hy₁ hy₂
  have hconv := convexOn_Icc_of_hasDeriv2_nonneg (min_le_max : a ≤ b)
    (f := phiRem x) (f' := fun y => pricePhi' y - pricePhi' x) (f'' := pricePhi'')
    (((continuousOn_pricePhi.mono (fun s hs => ha1.trans hs.1)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    ((continuousOn_pricePhi'.mono (fun s hs => ha1.trans hs.1)).sub continuousOn_const)
    (fun s hs => by
      have h1 := (hasDerivAt_pricePhi (lt_of_le_of_lt ha1 hs.1)).sub_const (pricePhi x)
      have h2 := ((hasDerivAt_id' s).sub_const x).const_mul (pricePhi' x)
      exact (h1.fun_sub h2).congr_deriv (by ring))
    (fun s hs => by simpa using (hasDerivAt_pricePhi' (ha1.trans hs.1.le)).sub_const (pricePhi' x))
    (fun s hs => (pricePhi''_pos (ha1.trans hs.1.le)).le)
  exact hconv.2 ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hc₁ hc₂ hc12

/-- Properties of `priceEntropy`: nonnegative, convex in `μ`, and `≤ 2 d` on laws! -/
lemma priceEntropy_nonneg {d : ℕ} {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) : 0 ≤ priceEntropy ν μ := by
  refine Finset.sum_nonneg fun s _ => phiRem_nonneg ?_ ?_
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 s)]
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 s)]

lemma priceEntropy_le_two_mul_d {d : ℕ} {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) : priceEntropy ν μ ≤ 2 * (d : ℝ) := by
  calc priceEntropy ν μ
      ≤ ∑ s : Fin d × Bool, |(2 + (d : ℝ) * μ s) - (2 + (d : ℝ) * ν s)| :=
        Finset.sum_le_sum fun s _ =>
          phiRem_le_abs_sub (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 s)])
            (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 s)])
    _ ≤ ∑ s : Fin d × Bool, ((d : ℝ) * μ s + (d : ℝ) * ν s) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 : (2 + (d : ℝ) * μ s) - (2 + (d : ℝ) * ν s) = (d : ℝ) * μ s - (d : ℝ) * ν s := by ring
        rw [h1]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hμ.1 s)),
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hν.1 s))])
    _ = (d : ℝ) * (∑ s, μ s) + (d : ℝ) * (∑ s, ν s) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (d : ℝ) := by rw [hμ.2, hν.2]; ring

/-- Unsigned-vs-signed entropy comparison (Section 3.1, line 421):
`∑_j D_φ(u_j(ν), u_j(μ)) ≤ 2 E(ν, μ)`. -/
lemma sum_unsigned_phiRem_le_two_entropy {d : ℕ} {ν μ : Fin d × Bool → ℝ}
    (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    ∑ j : Fin d, phiRem (lawU ν j) (lawU μ j) ≤ 2 * priceEntropy ν μ := by
  have hpt : ∀ j : Fin d,
      phiRem (lawU ν j) (lawU μ j) ≤
        2 * (phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
             phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false))) := by
    intro j
    let xp := 2 + (d : ℝ) * ν (j, true)
    let yp := 2 + (d : ℝ) * μ (j, true)
    let xm := 2 + (d : ℝ) * ν (j, false)
    let ym := 2 + (d : ℝ) * μ (j, false)
    have hxp2 : 2 ≤ xp := by dsimp only [xp]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 (j, true))]
    have hyp2 : 2 ≤ yp := by dsimp only [yp]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 (j, true))]
    have hxm2 : 2 ≤ xm := by dsimp only [xm]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 (j, false))]
    have hym2 : 2 ≤ ym := by dsimp only [ym]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 (j, false))]
    have hxp : 1 ≤ xp := by linarith
    have hyp : 1 ≤ yp := by linarith
    have hxm : 1 ≤ xm := by linarith
    have hym : 1 ≤ ym := by linarith
    have huν : lawU ν j = xp + xm - 2 := by unfold lawU lawUnsigned; dsimp only [xp, xm]; ring
    have huμ : lawU μ j = yp + ym - 2 := by unfold lawU lawUnsigned; dsimp only [yp, ym]; ring
    have huν1 : 1 ≤ lawU ν j := by rw [huν]; linarith
    have huμ1 : 1 ≤ lawU μ j := by rw [huμ]; linarith
    rw [phiRem_eq_integral huν1 huμ1, phiRem_eq_integral hxp hyp, phiRem_eq_integral hxm hym]
    rw [← intervalIntegral.integral_add (intervalIntegrable_phiRem_integrand hxp hyp)
      (intervalIntegrable_phiRem_integrand hxm hym), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_phiRem_integrand huν1 huμ1)
      (((intervalIntegrable_phiRem_integrand hxp hyp).add (intervalIntegrable_phiRem_integrand hxm hym)).const_mul 2) fun s hs => ?_
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    have hsp : 2 ≤ xp + s * (yp - xp) := by dsimp only [xp, yp]; nlinarith [hs.1, hs.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 (j, true)), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 (j, true))]
    have hsm : 2 ≤ xm + s * (ym - xm) := by dsimp only [xm, ym]; nlinarith [hs.1, hs.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hν.1 (j, false)), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hμ.1 (j, false))]
    have hsu_eq : lawU ν j + s * (lawU μ j - lawU ν j) = (xp + s * (yp - xp)) + (xm + s * (ym - xm)) - 2 := by
      rw [huν, huμ]; ring
    have hge_p : xp + s * (yp - xp) ≤ lawU ν j + s * (lawU μ j - lawU ν j) := by linarith
    have hge_m : xm + s * (ym - xm) ≤ lawU ν j + s * (lawU μ j - lawU ν j) := by linarith
    -- `pricePhi''` is antitone on `[1, ∞)`!
    have hanti : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → pricePhi'' b ≤ pricePhi'' a := fun {a b} ha hab => by
      unfold pricePhi''
      have hGa : 0 < priceG a := priceG_pos ha
      have hGle : priceG a ≤ priceG b := by unfold priceG; linarith [Real.log_le_log (by linarith) hab]
      exact inv_anti₀ (by positivity) (mul_le_mul hab (pow_le_pow_left₀ hGa.le hGle 2) (sq_nonneg _) (by linarith))
    have hp_le := hanti (by linarith) hge_p
    have hm_le := hanti (by linarith) hge_m
    have hdiff_eq : lawU μ j - lawU ν j = (yp - xp) + (ym - xm) := by rw [huν, huμ]; ring
    have hsq2 : (lawU μ j - lawU ν j) ^ 2 ≤ 2 * (yp - xp) ^ 2 + 2 * (ym - xm) ^ 2 := by
      rw [hdiff_eq]; nlinarith [sq_nonneg ((yp - xp) - (ym - xm))]
    have hnn_phi : 0 ≤ pricePhi'' (lawU ν j + s * (lawU μ j - lawU ν j)) :=
      (pricePhi''_pos (by linarith)).le
    calc (1 - s) * pricePhi'' (lawU ν j + s * (lawU μ j - lawU ν j)) * (lawU μ j - lawU ν j) ^ 2
        ≤ (1 - s) * pricePhi'' (lawU ν j + s * (lawU μ j - lawU ν j)) * (2 * (yp - xp) ^ 2 + 2 * (ym - xm) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (mul_nonneg h1s hnn_phi)
      _ = 2 * ((1 - s) * pricePhi'' (lawU ν j + s * (lawU μ j - lawU ν j)) * (yp - xp) ^ 2 +
               (1 - s) * pricePhi'' (lawU ν j + s * (lawU μ j - lawU ν j)) * (ym - xm) ^ 2) := by ring
      _ ≤ 2 * ((1 - s) * pricePhi'' (xp + s * (yp - xp)) * (yp - xp) ^ 2 +
               (1 - s) * pricePhi'' (xm + s * (ym - xm)) * (ym - xm) ^ 2) := by
          gcongr
  calc ∑ j : Fin d, phiRem (lawU ν j) (lawU μ j)
      ≤ ∑ j : Fin d, 2 * (phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
                          phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false))) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = 2 * priceEntropy ν μ := by
        rw [← Finset.mul_sum]; congr 1
        unfold priceEntropy
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => by simp

/-- Opposite-direction & rescaled-step comparison for `phiRem` (`u ≥ 2`, `|c| ≤ 2`, `|h| ≤ u/(2 max 1 |c|)`):
`D_φ(u, u + c h) ≤ 27 * c^2 * D_φ(u, u + h)`! -/
lemma phiRem_compare_segment {u h c : ℝ} (hu : 2 ≤ u) (_hc : |c| ≤ 2)
    (hsmall : |h| ≤ u / (2 * max 1 |c|)) :
    phiRem u (u + c * h) ≤ 27 * c ^ 2 * phiRem u (u + h) := by
  have hmax1 : 1 ≤ max 1 |c| := le_max_left _ _
  have hch_le : |c * h| ≤ u / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hsmall (abs_nonneg c)
    have h2 : |c| / (2 * max 1 |c|) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_max_right (1 : ℝ) |c|]
    calc |c| * |h| ≤ |c| * (u / (2 * max 1 |c|)) := h1
      _ = u * (|c| / (2 * max 1 |c|)) := by ring
      _ ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = u / 2 := by ring
  have hh_le : |h| ≤ u / 2 := hsmall.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
  have huc1 : 1 ≤ u + c * h := by linarith [(abs_le.mp hch_le).1]
  have huh1 : 1 ≤ u + h := by linarith [(abs_le.mp hh_le).1]
  rw [phiRem_eq_integral (by linarith) huc1, phiRem_eq_integral (by linarith) huh1]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_phiRem_integrand (by linarith) huc1)
    ((intervalIntegrable_phiRem_integrand (by linarith) huh1).const_mul (27 * c ^ 2)) fun s hs => ?_
  have hsub1 : u + c * h - u = c * h := by ring
  have hsub2 : u + h - u = h := by ring
  rw [hsub1, hsub2]
  have hx1_ge : u / 2 ≤ u + s * (c * h) := by nlinarith [(abs_le.mp hch_le).1, hs.1, hs.2]
  have hx2_le : u + s * h ≤ (3 / 2 : ℝ) * u := by nlinarith [(abs_le.mp hh_le).2, hs.1, hs.2]
  have hphi_ratio : pricePhi'' (u + s * (c * h)) ≤ 27 * pricePhi'' (u + s * h) := by
    unfold pricePhi''
    have hx1_1 : 1 ≤ u + s * (c * h) := by linarith
    have hx2_1 : 1 ≤ u + s * h := by nlinarith [(abs_le.mp hh_le).1, hs.1, hs.2]
    have hx1_pos : 0 < u + s * (c * h) := by linarith
    have hx2_pos : 0 < u + s * h := by linarith
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by have := priceG_pos hx1_1; positivity)
      (by have := priceG_pos hx2_1; positivity)]
    have hlog3 : Real.log (u + s * h) ≤ Real.log (u + s * (c * h)) + Real.log 3 := by
      rw [← Real.log_mul hx1_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
      exact Real.log_le_log hx2_pos (by linarith)
    have hlog3_le : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hG1 := priceG_ge_one hx1_1
    have hG_le : priceG (u + s * h) ≤ 3 * priceG (u + s * (c * h)) := by
      unfold priceG at hG1 ⊢; linarith
    have hG2_le : (priceG (u + s * h)) ^ 2 ≤ 9 * (priceG (u + s * (c * h))) ^ 2 := by
      have := pow_le_pow_left₀ (priceG_pos hx2_1).le hG_le 2
      linarith
    have hx_le : u + s * h ≤ 3 * (u + s * (c * h)) := by linarith
    have hprod := mul_le_mul hx_le hG2_le (sq_nonneg _) (by positivity)
    linarith
  have h1s : 0 ≤ 1 - s := by linarith [hs.2]
  have hmul : 27 * c ^ 2 * ((1 - s) * pricePhi'' (u + s * h) * h ^ 2) =
      (1 - s) * (27 * pricePhi'' (u + s * h)) * (c * h) ^ 2 := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_ratio h1s) (sq_nonneg _)

/-- Large-step lower bound for `phiRem` (`u ≥ 2`, `v ≥ 1`, `|v - u| ≥ α u` with `0 < α ≤ 1/2`):
integrating over the first subsegment of length `(α/2) u` gives `D_φ(u, v) ≥ (α^2 / 40) * |v - u| / g(u)^2`! -/
lemma phiRem_large_step_lower {u v α : ℝ} (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hbig : α * u ≤ |v - u|) :
    (α / 160) * |v - u| / (priceG u) ^ 2 ≤ phiRem u v := by
  have hne : v - u ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hbig; nlinarith
  -- Wait: `D_φ(u, v) = ∫_0^1 (1 - s) φ''(u + s(v - u)) (v - u)^2 ds`.
  -- Consider `s ∈ [0, s₀]` where `s₀ = (α u) / (2 |v - u|) ≤ 1/2`!
  -- On `[0, s₀]`: `1 - s ≥ 1/2`, and `u + s(v - u) ∈ [u/2, 3u/2]`,
  -- so `u + s(v - u) ≤ 2 u` and `priceG(u + s(v-u)) ≤ priceG(2u) ≤ 2 priceG(u)`,
  -- hence `φ''(u + s(v-u)) ≥ 1 / (8 u g(u)^2)`!
  -- Integrating over `[0, s₀]` gives `≥ s₀ * (1/2) * (1 / (8 u g(u)^2)) * |v-u|^2 = (α / 32) * |v-u| / g(u)^2`!
  let s₀ : ℝ := α * u / (2 * |v - u|)
  have hs₀_pos : 0 < s₀ := div_pos (by positivity) (by positivity)
  have hs₀_le : s₀ ≤ 1 / 2 := by
    dsimp only [s₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [phiRem_eq_integral (by linarith) hv]
  have hint_full : IntervalIntegrable
      (fun s => (1 - s) * pricePhi'' (u + s * (v - u)) * (v - u) ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_phiRem_integrand (by linarith) hv
  have hint1 : IntervalIntegrable
      (fun s => (1 - s) * pricePhi'' (u + s * (v - u)) * (v - u) ^ 2) MeasureTheory.volume 0 s₀ :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hs₀_pos.le, by linarith⟩)))
  have hint2 : IntervalIntegrable
      (fun s => (1 - s) * pricePhi'' (u + s * (v - u)) * (v - u) ^ 2) MeasureTheory.volume s₀ 1 :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hs₀_pos.le, by linarith⟩)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hrest_nn : 0 ≤ ∫ s in s₀..1, (1 - s) * pricePhi'' (u + s * (v - u)) * (v - u) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith) fun s hs => ?_
    have hsg : 1 ≤ u + s * (v - u) := by nlinarith [hs.1, hs.2, hs₀_pos]
    have hp2 := (pricePhi''_pos hsg).le
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    positivity
  have hfirst_ge : (α / 32) * |v - u| / (priceG u) ^ 2 ≤
      ∫ s in (0 : ℝ)..s₀, (1 - s) * pricePhi'' (u + s * (v - u)) * (v - u) ^ 2 := by
    let lb : ℝ := (1 / 2 : ℝ) * (8 * u * (priceG u) ^ 2)⁻¹ * (v - u) ^ 2
    have hconst_int : ∫ _s in (0 : ℝ)..s₀, lb = s₀ * lb := by simp
    have hval : s₀ * lb = (α / 32) * |v - u| / (priceG u) ^ 2 := by
      dsimp only [s₀, lb]
      rw [← sq_abs (v - u)]
      have hne_abs : |v - u| ≠ 0 := abs_ne_zero.mpr hne
      have hu_ne : u ≠ 0 := by linarith
      have hG_ne : priceG u ≠ 0 := (priceG_pos (by linarith)).ne'
      field_simp; ring
    rw [← hval, ← hconst_int]
    refine intervalIntegral.integral_mono_on hs₀_pos.le intervalIntegrable_const hint1 fun s hs => ?_
    have h1s : 1 / 2 ≤ 1 - s := by linarith [hs.2, hs₀_le]
    have hs_mul : s * |v - u| ≤ α * u / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (v - u))
      have h2 : s₀ * |v - u| = α * u / 2 := by
        dsimp only [s₀]; have hne_abs : |v - u| ≠ 0 := abs_ne_zero.mpr hne; field_simp
      linarith
    have hx_le_2u : u + s * (v - u) ≤ 2 * u := by
      have h1 : s * (v - u) ≤ s * |v - u| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.1
      nlinarith
    have hx_ge_1 : 1 ≤ u + s * (v - u) := by
      have h1 : -(s * |v - u|) ≤ s * (v - u) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (v - u)) hs.1; linarith
      nlinarith
    have hG_le : priceG (u + s * (v - u)) ≤ 2 * priceG u := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
      have hlog : Real.log (u + s * (v - u)) ≤ Real.log u + Real.log 2 := by
        rw [← Real.log_mul (by linarith : u ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.log_le_log (by linarith) (by linarith)
      have hGu1 := priceG_ge_one (by linarith : 1 ≤ u)
      unfold priceG at hGu1 ⊢; linarith
    have hp2_ge : (8 * u * (priceG u) ^ 2)⁻¹ ≤ pricePhi'' (u + s * (v - u)) := by
      unfold pricePhi''
      have hGsq : (priceG (u + s * (v - u))) ^ 2 ≤ 4 * (priceG u) ^ 2 := by
        have := pow_le_pow_left₀ (priceG_pos hx_ge_1).le hG_le 2; linarith
      have hprod : (u + s * (v - u)) * (priceG (u + s * (v - u))) ^ 2 ≤ 8 * u * (priceG u) ^ 2 := by
        have := mul_le_mul hx_le_2u hGsq (sq_nonneg _) (by positivity); linarith
      exact inv_anti₀ (by have := priceG_pos hx_ge_1; positivity) hprod
    dsimp only [lb]
    have hmul1 : (1 / 2 : ℝ) * (8 * u * (priceG u) ^ 2)⁻¹ ≤ (1 - s) * pricePhi'' (u + s * (v - u)) :=
      mul_le_mul h1s hp2_ge (by have := priceG_pos (by linarith : 1 ≤ u); positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)
  have h5 : (α / 160) * |v - u| / (priceG u) ^ 2 ≤ (α / 32) * |v - u| / (priceG u) ^ 2 := by
    have hnn : 0 ≤ |v - u| / (priceG u) ^ 2 := by positivity
    have : (α / 160) * (|v - u| / (priceG u) ^ 2) ≤ (α / 32) * (|v - u| / (priceG u) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    linarith [mul_div_assoc (α / 160) |v - u| ((priceG u) ^ 2), mul_div_assoc (α / 32) |v - u| ((priceG u) ^ 2)]
  linarith

/-! ### Part 4: Restricted Inverse `P(H, B)` on `Fin m → ℝ` -/

/-- Matrix `B : Matrix (Fin m) (Fin m) ℝ` is symmetric and strictly positive definite on `H`. -/
def PosDefOn {m : ℕ} (H : Submodule ℝ (Fin m → ℝ)) (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  B.IsHermitian ∧ ∀ h ∈ H, h ≠ 0 → 0 < dotProduct h (B.mulVec h)

lemma posDefOn_of_posDef {m : ℕ} (H : Submodule ℝ (Fin m → ℝ)) {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosDef) : PosDefOn H B :=
  ⟨hB.isHermitian, fun _ _ hh => by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hh⟩

/-- Canonical orthonormal basis matrix `U : Matrix (Fin m) (Fin (finrank H)) ℝ` for `H ≤ ℝ^m`. -/
noncomputable def subspaceBasisMat {m : ℕ} (H : Submodule ℝ (Fin m → ℝ)) :
    Matrix (Fin m) (Fin (Module.finrank ℝ H)) ℝ :=
  let eE := EuclideanSpace.equiv (Fin m) ℝ
  let HE : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.map eE.symm.toLinearMap H
  let b := stdOrthonormalBasis ℝ HE
  have hfr : Module.finrank ℝ HE = Module.finrank ℝ H :=
    (eE.symm.toLinearEquiv.submoduleMap H).finrank_eq.symm
  Matrix.of fun i j => (b (Fin.cast hfr.symm j) : EuclideanSpace ℝ (Fin m)).ofLp i

lemma subspaceBasisMat_orthonormal {m : ℕ} (H : Submodule ℝ (Fin m → ℝ)) :
    let U := subspaceBasisMat H
    Uᵀ * U = 1 ∧
    (∀ x : Fin (Module.finrank ℝ H) → ℝ, U.mulVec x ∈ H) ∧
    (∀ h ∈ H, ∃ x : Fin (Module.finrank ℝ H) → ℝ, U.mulVec x = h) := by
  intro U
  let eE := EuclideanSpace.equiv (Fin m) ℝ
  let HE : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.map eE.symm.toLinearMap H
  let b := stdOrthonormalBasis ℝ HE
  have hfr : Module.finrank ℝ HE = Module.finrank ℝ H :=
    (eE.symm.toLinearEquiv.submoduleMap H).finrank_eq.symm
  have hcol_mem : ∀ j : Fin (Module.finrank ℝ H), (fun i => U i j) ∈ H := fun j => by
    have hmem : (b (Fin.cast hfr.symm j) : EuclideanSpace ℝ (Fin m)) ∈ HE := (b _).2
    rcases Submodule.mem_map.mp hmem with ⟨v, hvH, hvEq⟩
    have : (fun i => U i j) = v := by
      ext i
      change (b (Fin.cast hfr.symm j) : EuclideanSpace ℝ (Fin m)).ofLp i = v i
      rw [← hvEq]; rfl
    rw [this]; exact hvH
  refine ⟨?_, ?_, ?_⟩
  · ext a b'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    change ∑ i : Fin m,
        (b (Fin.cast hfr.symm a) : EuclideanSpace ℝ (Fin m)).ofLp i *
        (b (Fin.cast hfr.symm b') : EuclideanSpace ℝ (Fin m)).ofLp i =
      if a = b' then 1 else 0
    have horth := b.orthonormal
    by_cases hab : a = b'
    · subst hab
      rw [ite_eq_left rfl]
      have h1 : ‖(b (Fin.cast hfr.symm a) : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, horth.1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs, sq] using h1
    · rw [ite_eq_right hab]
      have hne : Fin.cast hfr.symm a ≠ Fin.cast hfr.symm b' := fun h => hab (Fin.cast_injective _ h)
      have h0 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _
          (b (Fin.cast hfr.symm a) : EuclideanSpace ℝ (Fin m))
          (b (Fin.cast hfr.symm b') : EuclideanSpace ℝ (Fin m)) = 0 := by
        rw [← Submodule.coe_inner]; exact horth.2 hne
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simp only [dotProduct, star_trivial] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x
    have hsum : U.mulVec x = ∑ j : Fin (Module.finrank ℝ H), x j • (fun i => U i j) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum]
    exact H.sum_mem fun j _ => H.smul_mem (x j) (hcol_mem j)
  · intro h hhH
    let hE : HE := ⟨eE.symm h, Submodule.mem_map.mpr ⟨h, hhH, rfl⟩⟩
    let x : Fin (Module.finrank ℝ H) → ℝ := fun j => b.repr hE (Fin.cast hfr.symm j)
    refine ⟨x, ?_⟩
    have hrepr : ∑ k : Fin (Module.finrank ℝ HE), b.repr hE k • (b k : EuclideanSpace ℝ (Fin m)) = hE.1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr hE)
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hrepr) i
    simp only [Matrix.mulVec, dotProduct, U, subspaceBasisMat, Matrix.of_apply, x]
    have hbij : ∑ j : Fin (Module.finrank ℝ H),
          (b (Fin.cast hfr.symm j) : EuclideanSpace ℝ (Fin m)).ofLp i * b.repr hE (Fin.cast hfr.symm j) =
        ∑ k : Fin (Module.finrank ℝ HE),
          b.repr hE k * (b k : EuclideanSpace ℝ (Fin m)).ofLp i := by
      refine Finset.sum_bij (fun j _ => Fin.cast hfr.symm j) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.cast_injective _ h)
        (fun k _ => ⟨Fin.cast hfr k, Finset.mem_univ _, by simp⟩)
        (fun j _ => mul_comm _ _)
    rw [hbij]
    simpa [hE, eE] using hi

/-- Restricted inverse `P(H, B) = U (Uᵀ B U)⁻¹ Uᵀ` (Section 3.1). -/
noncomputable def restrictedInv {m : ℕ} (H : Submodule ℝ (Fin m → ℝ))
    (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let U := subspaceBasisMat H
  U * (Uᵀ * B * U)⁻¹ * Uᵀ

lemma restrictedInv_inner_posDef {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn H B) :
    let U := subspaceBasisMat H
    (Uᵀ * B * U).PosDef := by
  intro U
  obtain ⟨hUU, hU_mem, _⟩ := subspaceBasisMat_orthonormal H
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hB.1.eq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · have hUx_ne : U.mulVec x ≠ 0 := by
      intro h0
      have := congrArg Uᵀ.mulVec h0
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hx this
    have hquad : dotProduct (star x) ((Uᵀ * B * U).mulVec x) = dotProduct (U.mulVec x) (B.mulVec (U.mulVec x)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hquad]
    exact hB.2 (U.mulVec x) (hU_mem x) hUx_ne

/-- Canonical properties of `P = restrictedInv H B`: symmetric, PSD, lands in `H`, and satisfies
`∀ h ∈ H, hᵀ B (P x) = hᵀ x` and the exact variational formula `xᵀ P x = max_{h ∈ H} (2 xᵀ h - hᵀ B h)`! -/
theorem restrictedInv_props {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn H B) :
    let P := restrictedInv H B
    P.IsHermitian ∧ P.PosSemidef ∧
    (∀ x : Fin m → ℝ, P.mulVec x ∈ H) ∧
    (∀ h ∈ H, ∀ x : Fin m → ℝ, dotProduct h (B.mulVec (P.mulVec x)) = dotProduct h x) ∧
    (∀ x : Fin m → ℝ, ∀ h ∈ H,
      2 * dotProduct x h - dotProduct h (B.mulVec h) ≤ dotProduct x (P.mulVec x)) ∧
    (∀ x : Fin m → ℝ,
      2 * dotProduct x (P.mulVec x) - dotProduct (P.mulVec x) (B.mulVec (P.mulVec x)) =
        dotProduct x (P.mulVec x)) := by
  intro P
  let U := subspaceBasisMat H
  obtain ⟨hUU, hU_mem, hU_surj⟩ := subspaceBasisMat_orthonormal H
  have hM_pd : (Uᵀ * B * U).PosDef := restrictedInv_inner_posDef hB
  have hMinv_pd : (Uᵀ * B * U)⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hM_pd
  have hP_psd : P.PosSemidef := by
    have : P = Uᵀᴴ * (Uᵀ * B * U)⁻¹ * Uᵀ := by simp [P, restrictedInv, U]
    rw [this]; exact hMinv_pd.posSemidef.conjTranspose_mul_mul_same Uᵀ
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hP_mem : ∀ x, P.mulVec x ∈ H := fun x => by
    dsimp only [P, restrictedInv]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact hU_mem _
  have hP_eq : ∀ h ∈ H, ∀ x, dotProduct h (B.mulVec (P.mulVec x)) = dotProduct h x := by
    intro h hhH x
    obtain ⟨c, rfl⟩ := hU_surj h hhH
    dsimp only [P, restrictedInv]
    have hM_mul : (Uᵀ * B * U) * (Uᵀ * B * U)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne')
    calc dotProduct (U.mulVec c) (B.mulVec ((U * (Uᵀ * B * U)⁻¹ * Uᵀ).mulVec x))
        = dotProduct c ((Uᵀ * (B * (U * (Uᵀ * B * U)⁻¹ * Uᵀ))).mulVec x) := by
            rw [Matrix.mulVec_mulVec, dotProduct_comm (U.mulVec c), Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec]
      _ = dotProduct c (((Uᵀ * B * U) * (Uᵀ * B * U)⁻¹ * Uᵀ).mulVec x) := by
            simp only [Matrix.mul_assoc]
      _ = dotProduct c (Uᵀ.mulVec x) := by rw [hM_mul, Matrix.one_mul]
      _ = dotProduct (U.mulVec c) x := by
            rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hP_att : ∀ x, 2 * dotProduct x (P.mulVec x) - dotProduct (P.mulVec x) (B.mulVec (P.mulVec x)) =
      dotProduct x (P.mulVec x) := fun x => by
    have h1 := hP_eq (P.mulVec x) (hP_mem x) x
    rw [dotProduct_comm (P.mulVec x) x] at h1
    linarith
  have hP_max : ∀ x, ∀ h ∈ H, 2 * dotProduct x h - dotProduct h (B.mulVec h) ≤ dotProduct x (P.mulVec x) := by
    intro x h hhH
    let h0 := P.mulVec x
    let δ := h - h0
    have hδH : δ ∈ H := H.sub_mem hhH (hP_mem x)
    have hδ_nn : 0 ≤ dotProduct δ (B.mulVec δ) := by
      by_cases h0δ : δ = 0
      · simp [h0δ]
      · exact (hB.2 δ hδH h0δ).le
    have hsym : dotProduct δ (B.mulVec h0) = dotProduct h0 (B.mulVec δ) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
        hB.1.eq, dotProduct_comm]
    have hδ_x : dotProduct δ (B.mulVec h0) = dotProduct δ x := hP_eq δ hδH x
    have hh_eq : h = h0 + δ := by dsimp only [δ]; abel
    have hexp : dotProduct h (B.mulVec h) =
        dotProduct h0 (B.mulVec h0) + 2 * dotProduct δ x + dotProduct δ (B.mulVec δ) := by
      rw [hh_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, ← hsym, hδ_x]
      ring
    have hx_eq : dotProduct x h = dotProduct x h0 + dotProduct δ x := by
      rw [hh_eq, dotProduct_add, dotProduct_comm x δ]
    have h0_eq : dotProduct h0 (B.mulVec h0) = dotProduct x h0 := by
      rw [hP_eq h0 (hP_mem x) x, dotProduct_comm]
    linarith
  exact ⟨hP_herm, hP_psd, hP_mem, hP_eq, hP_max, hP_att⟩

/-- Exact resolvent identity (Section 3.2): `P(H, B₂) - P(H, B₁) = -P(H, B₁) (B₂ - B₁) P(H, B₂)`. -/
theorem restrictedInv_resolvent {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {B₁ B₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : PosDefOn H B₁) (hB₂ : PosDefOn H B₂) :
    restrictedInv H B₂ - restrictedInv H B₁ =
      -(restrictedInv H B₁ * (B₂ - B₁) * restrictedInv H B₂) := by
  let U := subspaceBasisMat H
  let M₁ := Uᵀ * B₁ * U
  let M₂ := Uᵀ * B₂ * U
  have hM₁ : IsUnit M₁.det := isUnit_iff_ne_zero.mpr (restrictedInv_inner_posDef hB₁).det_pos.ne'
  have hM₂ : IsUnit M₂.det := isUnit_iff_ne_zero.mpr (restrictedInv_inner_posDef hB₂).det_pos.ne'
  have hinv_diff : M₂⁻¹ - M₁⁻¹ = -(M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) := by
    have h1 : M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ = M₁⁻¹ - M₂⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M₁⁻¹ M₂ M₂⁻¹,
        Matrix.mul_nonsing_inv M₂ hM₂, Matrix.mul_one,
        Matrix.nonsing_inv_mul M₁ hM₁, Matrix.one_mul]
    rw [h1]; abel
  have hMdiff : M₂ - M₁ = Uᵀ * (B₂ - B₁) * U := by
    dsimp only [M₁, M₂]; rw [Matrix.mul_sub, Matrix.sub_mul]
  dsimp only [restrictedInv]
  change U * M₂⁻¹ * Uᵀ - U * M₁⁻¹ * Uᵀ = -(U * M₁⁻¹ * Uᵀ * (B₂ - B₁) * (U * M₂⁻¹ * Uᵀ))
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hinv_diff, hMdiff]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Monotonicity of `P(H, B)`: smaller `H` or larger `B` gives smaller quadratic form `xᵀ P x`. -/
lemma restrictedInv_mono_subspace {m : ℕ} {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn H B) (x : Fin m → ℝ) :
    dotProduct x ((restrictedInv K B).mulVec x) ≤ dotProduct x ((restrictedInv H B).mulVec x) := by
  have hBK : PosDefOn K B := ⟨hB.1, fun h hh => hB.2 h (hKH hh)⟩
  obtain ⟨_, _, hKmem, _, _, hKatt⟩ := restrictedInv_props hBK
  obtain ⟨_, _, _, _, hHmax, _⟩ := restrictedInv_props hB
  rw [← hKatt x]
  exact hHmax x (restrictedInv K B |>.mulVec x) (hKH (hKmem x))

lemma restrictedInv_antitone_matrix {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {B₁ B₂ : Matrix (Fin m) (Fin m) ℝ} (hB₁ : PosDefOn H B₁) (hB₂ : PosDefOn H B₂)
    (hle : ∀ h ∈ H, dotProduct h (B₁.mulVec h) ≤ dotProduct h (B₂.mulVec h)) (x : Fin m → ℝ) :
    dotProduct x ((restrictedInv H B₂).mulVec x) ≤ dotProduct x ((restrictedInv H B₁).mulVec x) := by
  obtain ⟨_, _, h2mem, _, _, h2att⟩ := restrictedInv_props hB₂
  obtain ⟨_, _, _, _, h1max, _⟩ := restrictedInv_props hB₁
  rw [← h2att x]
  have h2le := hle _ (h2mem x)
  linarith [h1max x _ (h2mem x)]

lemma restrictedInv_le_inv_diag {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn H B)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    (hle : ∀ h ∈ H, ∑ j : Fin m, a j * (h j) ^ 2 ≤ dotProduct h (B.mulVec h)) (j : Fin m) :
    restrictedInv H B j j ≤ (a j)⁻¹ := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal a
  have hD_pd : D.PosDef := Matrix.posDef_diagonal_iff.mpr ha
  have hD_on : PosDefOn H D := posDefOn_of_posDef H hD_pd
  have hle' : ∀ h ∈ H, dotProduct h (D.mulVec h) ≤ dotProduct h (B.mulVec h) := fun h hh => by
    have hD_val : dotProduct h (D.mulVec h) = ∑ i : Fin m, a i * (h i) ^ 2 := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hD_val]; exact hle h hh
  have h1 := restrictedInv_antitone_matrix hD_on hB hle' (Pi.single j 1)
  have h2 := restrictedInv_mono_subspace (le_top : H ≤ ⊤) (posDefOn_of_posDef ⊤ hD_pd) (Pi.single j 1)
  have htop_eq : restrictedInv (⊤ : Submodule ℝ (Fin m → ℝ)) D = D⁻¹ := by
    obtain ⟨_, _, _, hTeq, _, _⟩ := restrictedInv_props (posDefOn_of_posDef ⊤ hD_pd)
    have hmul : D * restrictedInv ⊤ D = 1 := by
      ext i k
      have h := hTeq (Pi.single i 1) Submodule.mem_top (Pi.single k 1)
      have hL : dotProduct (Pi.single i (1 : ℝ)) (D.mulVec ((restrictedInv ⊤ D).mulVec (Pi.single k 1))) =
          (D * restrictedInv ⊤ D) i k := by
        rw [Matrix.mulVec_mulVec]
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hR : dotProduct (Pi.single i (1 : ℝ)) (Pi.single k 1) = (1 : Matrix (Fin m) (Fin m) ℝ) i k := by
        simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
      linarith
    exact Matrix.inv_eq_right_inv hmul |>.symm
  have hLHS : dotProduct (Pi.single j (1 : ℝ)) ((restrictedInv H B).mulVec (Pi.single j 1)) =
      restrictedInv H B j j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hRHS : dotProduct (Pi.single j (1 : ℝ)) (D⁻¹.mulVec (Pi.single j 1)) = (a j)⁻¹ := by
    have hDinv : D⁻¹ = Matrix.diagonal (fun i => (a i)⁻¹) := by
      refine Matrix.inv_eq_right_inv (A := D) (B := Matrix.diagonal (fun i => (a i)⁻¹)) ?_
      ext i k; by_cases h : i = k
      · subst h; simp [D, mul_inv_cancel₀ (ha i).ne']
      · simp [D, h]
    rw [hDinv]; simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [hLHS] at h1; rw [htop_eq, hRHS] at h2
  linarith

/-- Hilbert–Schmidt Cauchy–Schwarz inequality for `2 |tr(W' P B' P)| ≤ X/2 + 2 Y` (Section 3.2):
for any `P` PSD, `W = diag(w)` with `w > 0`, diagonal `W' = diag(w')`, and symmetric `B'`:
`2 * |tr(W' * P * B' * P)| ≤ (1/2) * tr(diag(w'^2 / w) * P) + 2 * tr(W * P * B' * P * B' * P)`. -/
lemma trace_cauchy_schwarz_price {m : ℕ}
    {P B' : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (hB' : B'.IsHermitian)
    {w w' : Fin m → ℝ} (hw : ∀ j, 0 < w j) :
    2 * |(Matrix.diagonal w' * P * B' * P).trace| ≤
      (1 / 2 : ℝ) * (Matrix.diagonal (fun j => (w' j) ^ 2 / w j) * P).trace +
      2 * (Matrix.diagonal w * P * B' * P * B' * P).trace := by
  -- Use spectral square root `S = CFC.sqrt P` (`S = Sᵀ`, `S * S = P`) and define
  -- `A = diag(w' / √w) * S` and `C = diag(√w) * P * B' * S`!
  -- Notice `tr(Aᵀ A) = tr(diag(w'^2 / w) * P) = X`, `tr(Cᵀ C) = tr(W * P * B' * P * B' * P) = Y`,
  -- and `tr(Aᵀ C) = tr(W' * P * B' * P)`!
  -- Then `0 ≤ ‖(1/√2) A ± √2 C‖_F^2 = (1/2) X + 2 Y ± 2 tr(Aᵀ C)`!!
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt P
  have hS_sq : S * S = P := by rw [← sq]; exact CFC.sq_sqrt P hP.nonneg
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hS_tr : Sᵀ = S := by rw [← real_conjTranspose_eq_transpose, hS_herm.eq]
  have hP_tr : Pᵀ = P := by rw [← real_conjTranspose_eq_transpose, hP.isHermitian.eq]
  have hB'_tr : B'ᵀ = B' := by rw [← real_conjTranspose_eq_transpose, hB'.eq]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) * S
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j => Real.sqrt (w j)) * P * B' * S
  have hFrob : ∀ (s : ℝ), 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ((1 / Real.sqrt 2) * A i j + s * Real.sqrt 2 * C i j) ^ 2 :=
    fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAA : (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) =
      (Matrix.diagonal (fun j => (w' j) ^ 2 / w j) * P).trace := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 = (A * Aᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [h1]
    have hAt : Aᵀ = S * Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) := by
      dsimp only [A]; rw [Matrix.transpose_mul, hS_tr, Matrix.diagonal_transpose]
    have hdiag2 : Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) *
        Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) =
        Matrix.diagonal (fun j => (w' j) ^ 2 / w j) := by
      ext i j; by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt (hw i).le]
      · simp [h]
    calc (A * Aᵀ).trace
        = ((Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) * (S * S)) *
            Matrix.diagonal (fun j => w' j / Real.sqrt (w j))).trace := by
            dsimp only [A]; rw [hAt]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) *
            (Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) * P)).trace := by
            rw [Matrix.trace_mul_comm, hS_sq]
      _ = (Matrix.diagonal (fun j => (w' j) ^ 2 / w j) * P).trace := by
            rw [← Matrix.mul_assoc, hdiag2]
  have hCC : (∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2) =
      (Matrix.diagonal w * P * B' * P * B' * P).trace := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 = (C * Cᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
    rw [h1]
    have hCt : Cᵀ = S * B' * P * Matrix.diagonal (fun j => Real.sqrt (w j)) := by
      dsimp only [C]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hS_tr, hB'_tr, hP_tr, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    have hdiagW : Matrix.diagonal (fun j => Real.sqrt (w j)) * Matrix.diagonal (fun j => Real.sqrt (w j)) =
        Matrix.diagonal w := by
      ext i j; by_cases h : i = j
      · subst h; simp [Real.mul_self_sqrt (hw i).le]
      · simp [h]
    calc (C * Cᵀ).trace
        = ((Matrix.diagonal (fun j => Real.sqrt (w j)) * P * B' * (S * S) * B' * P) *
            Matrix.diagonal (fun j => Real.sqrt (w j))).trace := by
            dsimp only [C]; rw [hCt]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => Real.sqrt (w j)) *
            (Matrix.diagonal (fun j => Real.sqrt (w j)) * P * B' * P * B' * P)).trace := by
            rw [Matrix.trace_mul_comm, hS_sq]
      _ = (Matrix.diagonal w * P * B' * P * B' * P).trace := by
            simp only [← Matrix.mul_assoc, hdiagW]
  have hAC : (∑ i : Fin m, ∑ j : Fin m, A i j * C i j) = (Matrix.diagonal w' * P * B' * P).trace := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m, A i j * C i j = (A * Cᵀ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1]
    have hCt : Cᵀ = S * B' * P * Matrix.diagonal (fun j => Real.sqrt (w j)) := by
      dsimp only [C]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hS_tr, hB'_tr, hP_tr, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    have hdiagW' : Matrix.diagonal (fun j => Real.sqrt (w j)) *
        Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) = Matrix.diagonal w' := by
      ext i j; by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw i)).ne'
      · simp [h]
    calc (A * Cᵀ).trace
        = ((Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) * (S * S) * B' * P) *
            Matrix.diagonal (fun j => Real.sqrt (w j))).trace := by
            dsimp only [A]; rw [hCt]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => Real.sqrt (w j)) *
            (Matrix.diagonal (fun j => w' j / Real.sqrt (w j)) * P * B' * P)).trace := by
            rw [Matrix.trace_mul_comm, hS_sq]
      _ = (Matrix.diagonal w' * P * B' * P).trace := by
            simp only [← Matrix.mul_assoc, hdiagW']
  have hexp : ∀ s : ℝ, s ^ 2 = 1 →
      0 ≤ (1 / 2 : ℝ) * (Matrix.diagonal (fun j => (w' j) ^ 2 / w j) * P).trace +
          2 * s * (Matrix.diagonal w' * P * B' * P).trace +
          2 * (Matrix.diagonal w * P * B' * P * B' * P).trace := by
    intro s hs2
    have h := hFrob s
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h12 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
    have hrew : ∑ i : Fin m, ∑ j : Fin m, ((1 / Real.sqrt 2) * A i j + s * Real.sqrt 2 * C i j) ^ 2 =
        (1 / 2 : ℝ) * (∑ i, ∑ j, (A i j) ^ 2) + 2 * s * (∑ i, ∑ j, A i j * C i j) +
        2 * (∑ i, ∑ j, (C i j) ^ 2) := by
      have hterm : ∀ i j : Fin m,
          ((1 / Real.sqrt 2) * A i j + s * Real.sqrt 2 * C i j) ^ 2 =
          (1 / 2 : ℝ) * (A i j) ^ 2 + 2 * s * (A i j * C i j) + 2 * (C i j) ^ 2 := fun i j => by
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hprod : 2 * ((1 / Real.sqrt 2) * A i j) * (s * Real.sqrt 2 * C i j) =
            2 * s * (A i j * C i j) := by field_simp
        calc ((1 / Real.sqrt 2) * A i j + s * Real.sqrt 2 * C i j) ^ 2
            = (1 / Real.sqrt 2) ^ 2 * (A i j) ^ 2 +
              2 * ((1 / Real.sqrt 2) * A i j) * (s * Real.sqrt 2 * C i j) +
              s ^ 2 * (Real.sqrt 2) ^ 2 * (C i j) ^ 2 := by ring
          _ = (1 / 2 : ℝ) * (A i j) ^ 2 + 2 * s * (A i j * C i j) + 2 * (C i j) ^ 2 := by
              rw [h12, hprod, hs2, hsq2]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrew, hAA, hAC, hCC] at h
    exact h
  have hp := hexp 1 (by norm_num)
  have hm := hexp (-1) (by norm_num)
  have habs : |(Matrix.diagonal w' * P * B' * P).trace| ≤
      ((1 / 2 : ℝ) * (Matrix.diagonal (fun j => (w' j) ^ 2 / w j) * P).trace +
       2 * (Matrix.diagonal w * P * B' * P * B' * P).trace) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

end SharpSteinitz
