module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import SharpSteinitz.Spec
public import SharpSteinitz.PriceScalar
public import SharpSteinitz.Price
public import SharpSteinitz.Transport

@[expose] public section

/-!
# Section 4 (Part B): Cutoff Cost, Stationary & Single-Input Lifts, Weighted Bounds, and Mean Pairing

Formalizes Sections 4.3–4.4 and the single-input part (`eq:one`) of Proposition 5 (`prop:local`)
from *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **Part 1 (Section 4.3)**: The cutoff functions `cutoffChi L`, `cutoffPsi'' L`, `cutoffPsi' L`,
  `cutoffPsi L` (`ψ(0) = ψ'(0) = 0`, `ψ''(z) = χ(|z|)^2`), global Lipschitz bounds on `χ` and `ψ''`,
  divergence lower bound `cutoffPsi L 1 ≥ L^2 / 18`, and single-input sub-unit cap.
- **Part 2 (Section 4.3)**: Lift cost `liftF`, variational diagonal majorant `V P(H, D) Vᵀ ⪯ diag(1/α_j)`,
  fiber minimization via `fiberMin_derivative`, stationary second-moment & curvature bounds
  (`eq:second`, `eq:curv`), and single-input second-moment & curvature bounds.
- **Part 3 (Section 4.4)**: Exponential moment `E[exp(F/2)] ≤ 2^s` and `E[F] ≤ 2 s log 2`,
  weighted lift cost bounds (`eq:liftcost`), weak and tail weight inequalities (`eq:weak`, `eq:tailweight`),
  mean pairing estimate (`eq:mean`), and the unconditional single-input theorem `prop_local_single`
  (Equation `eq:one` of Proposition 5).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Part 1: Scalar Cutoff Functions `χ` and `ψ` (Section 4.3) -/

/-- Auxiliary ratio `q(t) = max 0 (2 t - 1) / (1 - t)` on `[0, 1)`. -/
noncomputable def cutoffQ (t : ℝ) : ℝ :=
  max 0 (2 * t - 1) / (1 - t)

/-- Cutoff amplitude `χ(t) = min(L^2, ((2t - 1)_+ / (1 - t))^2)` for `t < 1`, and `L^2` for `t ≥ 1`. -/
noncomputable def cutoffChi (L t : ℝ) : ℝ :=
  if t < 1 then min (L ^ 2) ((cutoffQ t) ^ 2) else L ^ 2

/-- Second derivative `ψ''(z) = χ(|z|)^2`. -/
noncomputable def cutoffPsi'' (L z : ℝ) : ℝ :=
  (cutoffChi L |z|) ^ 2

/-- First derivative `ψ'(z) = ∫_0^z ψ''(t) dt`. -/
noncomputable def cutoffPsi' (L z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, cutoffPsi'' L t

/-- Even `C^2` cutoff potential `ψ(z) = ∫_0^z ψ'(t) dt` with `ψ(0) = ψ'(0) = 0`. -/
noncomputable def cutoffPsi (L z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, cutoffPsi' L t

/-- Odd signed amplitude `χ̃(z) = sgn(z) χ(|z|)` used to prove `eq:curv`. -/
noncomputable def cutoffChiOdd (L z : ℝ) : ℝ :=
  if 0 ≤ z then cutoffChi L z else -cutoffChi L (-z)

/-- Threshold `t_L = 1 - 1 / (L + 2) ∈ (1/2, 1)` where `cutoffQ t = L` (for `L ≥ 1`). -/
noncomputable def cutoffThresh (L : ℝ) : ℝ :=
  1 - 1 / (L + 2)

lemma cutoffThresh_bounds {L : ℝ} (hL : 1 ≤ L) :
    (1 / 2 : ℝ) < cutoffThresh L ∧ cutoffThresh L < 1 := by
  unfold cutoffThresh
  have h1 : 0 < 1 / (L + 2) := by positivity
  have h2 : 1 / (L + 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

lemma cutoffQ_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ cutoffQ t :=
  div_nonneg (le_max_left _ _) (by linarith)

lemma cutoffQ_eq_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : cutoffQ t = 0 := by
  unfold cutoffQ
  have : max (0 : ℝ) (2 * t - 1) = 0 := max_eq_left (by linarith)
  rw [this, zero_div]

lemma cutoffQ_eq_of_ge_half {t : ℝ} (h1 : 1 / 2 ≤ t) : cutoffQ t = (2 * t - 1) / (1 - t) := by
  unfold cutoffQ
  rw [max_eq_right (by linarith)]

lemma cutoffQ_eq_sub_two {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t < 1) :
    cutoffQ t = 1 / (1 - t) - 2 := by
  rw [cutoffQ_eq_of_ge_half h1]
  have hne : 1 - t ≠ 0 := by linarith
  field_simp; ring

lemma cutoffQ_le_iff {L t : ℝ} (hL : 0 ≤ L) (ht1 : t < 1) :
    cutoffQ t ≤ L ↔ t ≤ cutoffThresh L := by
  unfold cutoffThresh
  by_cases hhalf : t ≤ 1 / 2
  · rw [cutoffQ_eq_zero_of_le_half hhalf]
    have hL2 : (0 : ℝ) < L + 2 := by linarith
    have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (L + 2) := by
      have : 1 / (L + 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ hL2 (by norm_num)]; linarith
      linarith
    exact ⟨fun _ => hhalf.trans h12, fun _ => hL⟩
  · push Not at hhalf
    rw [cutoffQ_eq_sub_two hhalf.le ht1]
    have h1t : 0 < 1 - t := by linarith
    have hL2 : 0 < L + 2 := by linarith
    constructor
    · intro h
      have h' : 1 / (1 - t) ≤ L + 2 := by linarith
      have hmul : 1 ≤ (L + 2) * (1 - t) := (div_le_iff₀ h1t).mp h'
      have hdiv : 1 / (L + 2) ≤ 1 - t := (div_le_iff₀ hL2).mpr (by linarith)
      linarith
    · intro h
      have hdiv : 1 / (L + 2) ≤ 1 - t := by linarith
      have hmul : 1 ≤ (L + 2) * (1 - t) := by
        have := (div_le_iff₀ hL2).mp hdiv; linarith
      have h' : 1 / (1 - t) ≤ L + 2 := (div_le_iff₀ h1t).mpr hmul
      linarith

lemma cutoffChi_bounds {L t : ℝ} (_hL : 0 ≤ L) :
    0 ≤ cutoffChi L t ∧ cutoffChi L t ≤ L ^ 2 := by
  unfold cutoffChi
  split_ifs with h
  · exact ⟨le_min (sq_nonneg L) (sq_nonneg _), min_le_left _ _⟩
  · exact ⟨sq_nonneg L, le_rfl⟩

lemma cutoffChi_eq_zero_of_le_half {L t : ℝ} (_hL : 0 ≤ L) (ht : t ≤ 1 / 2) :
    cutoffChi L t = 0 := by
  unfold cutoffChi
  rw [ite_eq_left (by linarith), cutoffQ_eq_zero_of_le_half ht, zero_pow (by norm_num)]
  exact min_eq_right (sq_nonneg L)

lemma cutoffChi_eq_sq_of_le_thresh {L t : ℝ} (hL : 1 ≤ L) (ht : t ≤ cutoffThresh L) :
    cutoffChi L t = (cutoffQ t) ^ 2 := by
  have ht1 : t < 1 := lt_of_le_of_lt ht (cutoffThresh_bounds hL).2
  unfold cutoffChi
  rw [ite_eq_left ht1]
  have hq : cutoffQ t ≤ L := (cutoffQ_le_iff (by linarith) ht1).mpr ht
  exact min_eq_right (pow_le_pow_left₀ (cutoffQ_nonneg ht1) hq 2)

lemma cutoffChi_eq_sqL_of_ge_thresh {L t : ℝ} (hL : 1 ≤ L) (ht : cutoffThresh L ≤ t) :
    cutoffChi L t = L ^ 2 := by
  unfold cutoffChi
  split_ifs with h1
  · by_cases heq : t = cutoffThresh L
    · subst heq
      have hq : cutoffQ (cutoffThresh L) = L := by
        rw [cutoffQ_eq_sub_two (cutoffThresh_bounds hL).1.le (cutoffThresh_bounds hL).2]
        unfold cutoffThresh
        have hne : L + 2 ≠ 0 := by linarith
        field_simp; ring
      rw [hq, min_self]
    · have hgt : cutoffThresh L < t := lt_of_le_of_ne ht (Ne.symm heq)
      have hq : L < cutoffQ t := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge ((cutoffQ_le_iff (by linarith) h1).mp hle) hgt
      exact min_eq_left (pow_le_pow_left₀ (by linarith) hq.le 2)
  · rfl

lemma cutoffChi_mono {L : ℝ} (hL : 1 ≤ L) {s t : ℝ} (hst : s ≤ t) :
    cutoffChi L s ≤ cutoffChi L t := by
  by_cases hs : cutoffThresh L ≤ s
  · rw [cutoffChi_eq_sqL_of_ge_thresh hL hs, cutoffChi_eq_sqL_of_ge_thresh hL (hs.trans hst)]
  · push Not at hs
    by_cases ht : cutoffThresh L ≤ t
    · rw [cutoffChi_eq_sqL_of_ge_thresh hL ht]; exact (cutoffChi_bounds (by linarith)).2
    · push Not at ht
      rw [cutoffChi_eq_sq_of_le_thresh hL hs.le, cutoffChi_eq_sq_of_le_thresh hL ht.le]
      have hs1 : s < 1 := hs.trans (cutoffThresh_bounds hL).2
      have ht1 : t < 1 := ht.trans (cutoffThresh_bounds hL).2
      refine pow_le_pow_left₀ (cutoffQ_nonneg hs1) ?_ 2
      by_cases hs0 : s ≤ 1 / 2
      · rw [cutoffQ_eq_zero_of_le_half hs0]; exact cutoffQ_nonneg ht1
      · push Not at hs0
        rw [cutoffQ_eq_sub_two hs0.le hs1, cutoffQ_eq_sub_two (hs0.le.trans hst) ht1]
        have : 1 / (1 - s) ≤ 1 / (1 - t) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith

lemma hasDerivAt_cutoffQ_sq {t : ℝ} (h1 : 1 / 2 < t) (h2 : t < 1) :
    HasDerivAt (fun r => (cutoffQ r) ^ 2) (2 * cutoffQ t * (cutoffQ t + 2) ^ 2) t := by
  have heq : (fun r => (cutoffQ r) ^ 2) =ᶠ[nhds t] (fun r => (1 / (1 - r) - 2) ^ 2) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with r hr
    rw [cutoffQ_eq_sub_two hr.1.le hr.2]
  have hd1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have h1t : 1 - t ≠ 0 := by linarith
  have hd2 : HasDerivAt (fun r : ℝ => (1 - r)⁻¹) ((1 - t) ^ 2)⁻¹ t := by
    have := hd1.inv h1t
    exact this.congr_deriv (by field_simp)
  have hd3 : HasDerivAt (fun r : ℝ => 1 / (1 - r) - 2) ((1 - t) ^ 2)⁻¹ t := by
    have hrew : (fun r : ℝ => 1 / (1 - r) - 2) = fun r => (1 - r)⁻¹ - 2 := by ext r; simp [one_div]
    rw [hrew]; exact hd2.sub_const 2
  have hd4 : HasDerivAt (fun r : ℝ => (1 / (1 - r) - 2) ^ 2) (2 * cutoffQ t * (cutoffQ t + 2) ^ 2) t :=
    (hd3.fun_pow 2).congr_deriv (by
      rw [cutoffQ_eq_sub_two h1.le h2]
      have h2' : 1 / (1 - t) - 2 + 2 = (1 - t)⁻¹ := by rw [one_div]; ring
      rw [h2', inv_pow]; ring)
  exact hd4.congr_of_eventuallyEq heq

/-- Exact pointwise Lipschitz / local-slope bound for `cutoffChi L`:
for `L ≥ 1` and ANY `s ≤ t`,
`0 ≤ cutoffChi L t - cutoffChi L s ≤ (2 * √(cutoffChi L t) * (2 + √(cutoffChi L t))^2) * (t - s)`!
And globally `|cutoffChi L t - cutoffChi L s| ≤ 2 * L * (L + 2)^2 * |t - s|`! -/
lemma cutoffChi_sub_le {L : ℝ} (hL : 1 ≤ L) {s t : ℝ} (hst : s ≤ t) :
    cutoffChi L t - cutoffChi L s ≤
      (2 * Real.sqrt (cutoffChi L t) * (2 + Real.sqrt (cutoffChi L t)) ^ 2) * (t - s) := by
  let tL := cutoffThresh L
  have htL := cutoffThresh_bounds hL
  -- Clamp `s, t` to `[1/2, tL]` without decreasing `cutoffChi L t - cutoffChi L s` or increasing `t - s`!
  let s' := min tL (max (1 / 2) s)
  let t' := min tL (max (1 / 2) t)
  have hs't' : s' ≤ t' := min_le_min le_rfl (max_le_max le_rfl hst)
  have hlen : t' - s' ≤ t - s := by
    dsimp only [s', t']
    by_cases h1 : max (1 / 2) t ≤ tL
    · rw [min_eq_right h1, min_eq_right ((max_le_max le_rfl hst).trans h1)]
      by_cases hs1 : s ≤ 1 / 2
      · rw [max_eq_left hs1]; by_cases ht1 : t ≤ 1 / 2
        · rw [max_eq_left ht1]; linarith
        · push Not at ht1; rw [max_eq_right ht1.le]; linarith
      · push Not at hs1; rw [max_eq_right hs1.le, max_eq_right (hs1.le.trans hst)]
    · push Not at h1
      rw [min_eq_left h1.le]
      by_cases h2 : max (1 / 2) s ≤ tL
      · rw [min_eq_right h2]
        have hlt : tL < t := by
          by_contra h; push Not at h
          exact not_le_of_gt h1 (max_le htL.1.le h)
        have hsle : s ≤ max (1 / 2) s := le_max_right _ _
        linarith
      · push Not at h2; rw [min_eq_left h2.le]; linarith
  have hval_s : cutoffChi L s' = cutoffChi L s := by
    dsimp only [s']
    by_cases hs1 : s ≤ 1 / 2
    · rw [max_eq_left hs1, min_eq_right htL.1.le,
        cutoffChi_eq_zero_of_le_half (by linarith) le_rfl,
        cutoffChi_eq_zero_of_le_half (by linarith) hs1]
    · push Not at hs1; rw [max_eq_right hs1.le]
      by_cases hs2 : s ≤ tL
      · rw [min_eq_right hs2]
      · push Not at hs2; rw [min_eq_left hs2.le, cutoffChi_eq_sqL_of_ge_thresh hL le_rfl,
          cutoffChi_eq_sqL_of_ge_thresh hL hs2.le]
  have hval_t : cutoffChi L t' = cutoffChi L t := by
    dsimp only [t']
    by_cases ht1 : t ≤ 1 / 2
    · rw [max_eq_left ht1, min_eq_right htL.1.le,
        cutoffChi_eq_zero_of_le_half (by linarith) le_rfl,
        cutoffChi_eq_zero_of_le_half (by linarith) ht1]
    · push Not at ht1; rw [max_eq_right ht1.le]
      by_cases ht2 : t ≤ tL
      · rw [min_eq_right ht2]
      · push Not at ht2; rw [min_eq_left ht2.le, cutoffChi_eq_sqL_of_ge_thresh hL le_rfl,
          cutoffChi_eq_sqL_of_ge_thresh hL ht2.le]
  rw [← hval_t, ← hval_s]
  by_cases heq : s' = t'
  · rw [heq, sub_self]
    exact mul_nonneg (by positivity) (by linarith)
  have hlt : s' < t' := lt_of_le_of_ne hs't' heq
  have hs'_ge : 1 / 2 ≤ s' := le_min htL.1.le (le_max_left _ _)
  have ht'_le : t' ≤ tL := min_le_left _ _
  -- Apply MVT to `r ↦ (cutoffQ r)^2` on `[s', t'] ⊆ [1/2, tL]`!
  have hcont : ContinuousOn (fun r => (cutoffQ r) ^ 2) (Set.Icc s' t') := by
    have hrew : Set.EqOn (fun r => (cutoffQ r) ^ 2) (fun r => ((2 * r - 1) / (1 - r)) ^ 2) (Set.Icc s' t') :=
      fun r hr => by dsimp only; rw [cutoffQ_eq_of_ge_half (hs'_ge.trans hr.1)]
    refine (ContinuousOn.pow ?_ 2).congr hrew
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
    have : r < 1 := (hr.2.trans ht'_le).trans_lt htL.2
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => (cutoffQ r) ^ 2)
    (fun r => 2 * cutoffQ r * (cutoffQ r + 2) ^ 2) hlt hcont fun r hr =>
      hasDerivAt_cutoffQ_sq (hs'_ge.trans_lt hr.1) ((lt_of_lt_of_le hr.2 ht'_le).trans htL.2)
  have hdiff : (cutoffQ t') ^ 2 - (cutoffQ s') ^ 2 =
      (2 * cutoffQ ξ * (cutoffQ ξ + 2) ^ 2) * (t' - s') := by
    have := (eq_div_iff (by linarith : t' - s' ≠ 0)).mp hslope; linarith
  have hξ_lt1 : ξ < 1 := (lt_of_lt_of_le hξ.2 ht'_le).trans htL.2
  have ht'_lt1 : t' < 1 := ht'_le.trans_lt htL.2
  have hqξ_le : cutoffQ ξ ≤ cutoffQ t' := by
    rw [cutoffQ_eq_sub_two (hs'_ge.trans hξ.1.le) hξ_lt1,
        cutoffQ_eq_sub_two (hs'_ge.trans hlt.le) ht'_lt1]
    have := one_div_le_one_div_of_le (by linarith : 0 < 1 - t') (by linarith [hξ.2] : 1 - t' ≤ 1 - ξ)
    linarith
  have hqξ_nn : 0 ≤ cutoffQ ξ := cutoffQ_nonneg hξ_lt1
  have hqt'_nn : 0 ≤ cutoffQ t' := cutoffQ_nonneg ht'_lt1
  have hsqrt_t' : Real.sqrt (cutoffChi L t') = cutoffQ t' := by
    rw [cutoffChi_eq_sq_of_le_thresh hL ht'_le, Real.sqrt_sq hqt'_nn]
  rw [hsqrt_t', cutoffChi_eq_sq_of_le_thresh hL (hs't'.trans ht'_le),
      cutoffChi_eq_sq_of_le_thresh hL ht'_le, hdiff]
  have hcoef : 2 * cutoffQ ξ * (cutoffQ ξ + 2) ^ 2 ≤ 2 * cutoffQ t' * (2 + cutoffQ t') ^ 2 := by
    have h1 : 2 * cutoffQ ξ ≤ 2 * cutoffQ t' := by linarith
    have h2 : (cutoffQ ξ + 2) ^ 2 ≤ (2 + cutoffQ t') ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  calc (2 * cutoffQ ξ * (cutoffQ ξ + 2) ^ 2) * (t' - s')
      ≤ (2 * cutoffQ t' * (2 + cutoffQ t') ^ 2) * (t' - s') :=
        mul_le_mul_of_nonneg_right hcoef (by linarith)
    _ ≤ (2 * cutoffQ t' * (2 + cutoffQ t') ^ 2) * (t - s) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)

lemma cutoffChi_lipschitz {L : ℝ} (hL : 1 ≤ L) (s t : ℝ) :
    |cutoffChi L t - cutoffChi L s| ≤ (2 * L * (2 + L) ^ 2) * |t - s| := by
  have haux : ∀ a b : ℝ, a ≤ b →
      cutoffChi L b - cutoffChi L a ≤ (2 * L * (2 + L) ^ 2) * (b - a) := fun a b hab => by
    have h1 := cutoffChi_sub_le hL hab
    have hsq : Real.sqrt (cutoffChi L b) ≤ L := by
      have := Real.sqrt_le_sqrt (cutoffChi_bounds (L := L) (t := b) (by linarith)).2
      rwa [Real.sqrt_sq (by linarith)] at this
    have hcoef : 2 * Real.sqrt (cutoffChi L b) * (2 + Real.sqrt (cutoffChi L b)) ^ 2 ≤
        2 * L * (2 + L) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hst)), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact haux s t hst
  · rw [abs_sub_comm, abs_sub_comm t s,
        abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hts)), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact haux t s hts

lemma continuous_cutoffChi {L : ℝ} (hL : 1 ≤ L) : Continuous (cutoffChi L) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  let K : ℝ := 2 * L * (2 + L) ^ 2
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |cutoffChi L y - cutoffChi L x| ≤ K * |y - x| := cutoffChi_lipschitz hL x y
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

lemma cutoffChiOdd_neg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    cutoffChiOdd L (-x) = -cutoffChiOdd L x := by
  unfold cutoffChiOdd
  by_cases hx : 0 < x
  · rw [ite_eq_right (by linarith), ite_eq_left hx.le, neg_neg]
  · push Not at hx
    by_cases hx0 : x = 0
    · subst hx0; simp [cutoffChi_eq_zero_of_le_half hL (t := 0) (by norm_num)]
    · have hlt : x < 0 := lt_of_le_of_ne hx hx0
      rw [ite_eq_left (by linarith), ite_eq_right (not_le_of_gt hlt), neg_neg]

lemma cutoffChiOdd_sq {L : ℝ} (_hL : 0 ≤ L) (x : ℝ) :
    (cutoffChiOdd L x) ^ 2 = cutoffPsi'' L x := by
  unfold cutoffChiOdd cutoffPsi''
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, abs_of_nonneg hx]
  · push Not at hx; rw [ite_eq_right (not_le_of_gt hx), abs_of_neg hx, neg_sq]

lemma cutoffChiOdd_lipschitz_local {L : ℝ} (hL : 1 ≤ L) (x y : ℝ) :
    |cutoffChiOdd L y - cutoffChiOdd L x| ≤
      (2 * Real.sqrt (cutoffChi L (max |x| |y|)) *
        (2 + Real.sqrt (cutoffChi L (max |x| |y|))) ^ 2) * |y - x| := by
  let M := 2 * Real.sqrt (cutoffChi L (max |x| |y|)) * (2 + Real.sqrt (cutoffChi L (max |x| |y|))) ^ 2
  have hM_mono : ∀ b : ℝ, b ≤ max |x| |y| →
      2 * Real.sqrt (cutoffChi L b) * (2 + Real.sqrt (cutoffChi L b)) ^ 2 ≤ M := fun b hb => by
    have hsq : Real.sqrt (cutoffChi L b) ≤ Real.sqrt (cutoffChi L (max |x| |y|)) :=
      Real.sqrt_le_sqrt (cutoffChi_mono hL hb)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (sq_nonneg _) (by positivity)
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ max |x| |y| → b ≤ max |x| |y| →
      |cutoffChi L b - cutoffChi L a| ≤ M * |b - a| := fun a b _ _ ha hb => by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (cutoffChi_sub_le hL hab).trans (mul_le_mul_of_nonneg_right (hM_mono b hb) (by linarith))
    · rw [abs_sub_comm, abs_sub_comm b a,
          abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
      exact (cutoffChi_sub_le hL hba).trans (mul_le_mul_of_nonneg_right (hM_mono a ha) (by linarith))
  have hzero : cutoffChi L 0 = 0 := cutoffChi_eq_zero_of_le_half (by linarith) (by norm_num)
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [cutoffChiOdd, hx, hy, ↓reduceIte]
    exact hnonneg x y hx hy
      ((abs_of_nonneg hx).symm.le.trans (le_max_left |x| |y|))
      ((abs_of_nonneg hy).symm.le.trans (le_max_right |x| |y|))
  · push Not at hy
    simp only [cutoffChiOdd, hx, not_le_of_gt hy, ↓reduceIte]
    have h1 : |-cutoffChi L (-y) - cutoffChi L x| = cutoffChi L (-y) + cutoffChi L x := by
      have ha := (cutoffChi_bounds (L := L) (t := -y) (by linarith)).1
      have hb := (cutoffChi_bounds (L := L) (t := x) (by linarith)).1
      rw [show -cutoffChi L (-y) - cutoffChi L x = -(cutoffChi L (-y) + cutoffChi L x) by ring,
          abs_neg, abs_of_nonneg (by linarith)]
    rw [h1]
    have hA : cutoffChi L (-y) ≤ M * (-y) := by
      have h := cutoffChi_sub_le hL (by linarith : (0 : ℝ) ≤ -y)
      rw [hzero, sub_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (hM_mono (-y) ((abs_of_neg hy).symm.le.trans (le_max_right |x| |y|))) (by linarith))
    have hB : cutoffChi L x ≤ M * x := by
      have h := cutoffChi_sub_le hL hx
      rw [hzero, sub_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (hM_mono x ((abs_of_nonneg hx).symm.le.trans (le_max_left |x| |y|))) hx)
    have habs : |y - x| = x - y := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]; linarith
  · push Not at hx
    simp only [cutoffChiOdd, not_le_of_gt hx, hy, ↓reduceIte]
    have h1 : |cutoffChi L y - -cutoffChi L (-x)| = cutoffChi L y + cutoffChi L (-x) := by
      have ha := (cutoffChi_bounds (L := L) (t := y) (by linarith)).1
      have hb := (cutoffChi_bounds (L := L) (t := -x) (by linarith)).1
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    rw [h1]
    have hA : cutoffChi L y ≤ M * y := by
      have h := cutoffChi_sub_le hL hy
      rw [hzero, sub_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (hM_mono y ((abs_of_nonneg hy).symm.le.trans (le_max_right |x| |y|))) hy)
    have hB : cutoffChi L (-x) ≤ M * (-x) := by
      have h := cutoffChi_sub_le hL (by linarith : (0 : ℝ) ≤ -x)
      rw [hzero, sub_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (hM_mono (-x) ((abs_of_neg hx).symm.le.trans (le_max_left |x| |y|))) (by linarith))
    have habs : |y - x| = y - x := abs_of_nonneg (by linarith)
    rw [habs]; linarith
  · push Not at hx hy
    simp only [cutoffChiOdd, not_le_of_gt hx, not_le_of_gt hy, ↓reduceIte]
    have hrew : |-cutoffChi L (-y) - -cutoffChi L (-x)| = |cutoffChi L (-y) - cutoffChi L (-x)| := by
      rw [show -cutoffChi L (-y) - -cutoffChi L (-x) = -(cutoffChi L (-y) - cutoffChi L (-x)) by ring, abs_neg]
    rw [hrew, show |y - x| = |(-y) - (-x)| by rw [show (-y) - (-x) = -(y - x) by ring, abs_neg]]
    exact hnonneg (-x) (-y) (by linarith) (by linarith)
      ((abs_of_neg hx).symm.le.trans (le_max_left |x| |y|))
      ((abs_of_neg hy).symm.le.trans (le_max_right |x| |y|))

lemma cutoffPsi''_bounds {L z : ℝ} (hL : 0 ≤ L) :
    0 ≤ cutoffPsi'' L z ∧ cutoffPsi'' L z ≤ L ^ 4 := by
  unfold cutoffPsi''
  have h := cutoffChi_bounds hL (t := |z|)
  refine ⟨sq_nonneg _, ?_⟩
  have hsq := pow_le_pow_left₀ h.1 h.2 2
  linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring]

lemma cutoffPsi''_even (L z : ℝ) : cutoffPsi'' L (-z) = cutoffPsi'' L z := by
  simp [cutoffPsi'']

lemma cutoffPsi''_eq_zero_of_abs_le_half {L z : ℝ} (hL : 0 ≤ L) (hz : |z| ≤ 1 / 2) :
    cutoffPsi'' L z = 0 := by
  unfold cutoffPsi''
  rw [cutoffChi_eq_zero_of_le_half hL hz, zero_pow (by norm_num)]

lemma cutoffPsi''_lipschitz {L : ℝ} (hL : 1 ≤ L) (x y : ℝ) :
    |cutoffPsi'' L y - cutoffPsi'' L x| ≤ (36 * L ^ 5) * |y - x| := by
  unfold cutoffPsi''
  have hsub : (cutoffChi L |y|) ^ 2 - (cutoffChi L |x|) ^ 2 =
      (cutoffChi L |y| + cutoffChi L |x|) * (cutoffChi L |y| - cutoffChi L |x|) := by ring
  rw [hsub, abs_mul]
  have hbx := cutoffChi_bounds (L := L) (t := |x|) (by linarith)
  have hby := cutoffChi_bounds (L := L) (t := |y|) (by linarith)
  have hsum : abs (cutoffChi L |y| + cutoffChi L |x|) ≤ 2 * L ^ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hlip := cutoffChi_lipschitz hL |x| |y|
  have habs : abs (|y| - |x|) ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
  have hcoef : 2 * L ^ 2 * (2 * L * (2 + L) ^ 2) ≤ 36 * L ^ 5 := by
    have h2L : 2 + L ≤ 3 * L := by linarith
    have hsq : (2 + L) ^ 2 ≤ 9 * L ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) h2L 2; linarith
    nlinarith [pow_nonneg (by linarith : 0 ≤ L) 3]
  calc abs (cutoffChi L |y| + cutoffChi L |x|) * abs (cutoffChi L |y| - cutoffChi L |x|)
      ≤ (2 * L ^ 2) * ((2 * L * (2 + L) ^ 2) * abs (|y| - |x|)) :=
        mul_le_mul hsum hlip (abs_nonneg _) (by positivity)
    _ ≤ (2 * L ^ 2 * (2 * L * (2 + L) ^ 2)) * |y - x| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ (36 * L ^ 5) * |y - x| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

lemma continuous_cutoffPsi'' {L : ℝ} (hL : 1 ≤ L) : Continuous (cutoffPsi'' L) :=
  ((continuous_cutoffChi hL).comp continuous_abs).pow 2

lemma hasDerivAt_cutoffPsi' {L : ℝ} (hL : 1 ≤ L) (z : ℝ) :
    HasDerivAt (cutoffPsi' L) (cutoffPsi'' L z) z :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_cutoffPsi'' hL).intervalIntegrable 0 z)
    ((continuous_cutoffPsi'' hL).stronglyMeasurableAtFilter _ _) (continuous_cutoffPsi'' hL).continuousAt

lemma continuous_cutoffPsi' {L : ℝ} (hL : 1 ≤ L) : Continuous (cutoffPsi' L) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_cutoffPsi' hL z).continuousAt

lemma hasDerivAt_cutoffPsi {L : ℝ} (hL : 1 ≤ L) (z : ℝ) :
    HasDerivAt (cutoffPsi L) (cutoffPsi' L z) z :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_cutoffPsi' hL).intervalIntegrable 0 z)
    ((continuous_cutoffPsi' hL).stronglyMeasurableAtFilter _ _) (continuous_cutoffPsi' hL).continuousAt

lemma continuous_cutoffPsi {L : ℝ} (hL : 1 ≤ L) : Continuous (cutoffPsi L) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_cutoffPsi hL z).continuousAt

lemma cutoffPsi'_zero (L : ℝ) : cutoffPsi' L 0 = 0 := by simp [cutoffPsi']
lemma cutoffPsi_zero (L : ℝ) : cutoffPsi L 0 = 0 := by simp [cutoffPsi]

lemma cutoffPsi'_odd (L z : ℝ) : cutoffPsi' L (-z) = -cutoffPsi' L z := by
  unfold cutoffPsi'
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -z) (f := cutoffPsi'' L)
  simp only [neg_zero, neg_neg, cutoffPsi''_even] at h
  rw [h, intervalIntegral.integral_symm]

lemma cutoffPsi_even (L z : ℝ) : cutoffPsi L (-z) = cutoffPsi L z := by
  unfold cutoffPsi
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -z) (f := cutoffPsi' L)
  simp only [neg_zero, neg_neg, cutoffPsi'_odd, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (0 : ℝ) z] at h
  linarith

lemma cutoffPsi'_nonneg {L z : ℝ} (hL : 0 ≤ L) (hz : 0 ≤ z) : 0 ≤ cutoffPsi' L z :=
  intervalIntegral.integral_nonneg hz fun _t _ => (cutoffPsi''_bounds hL).1

lemma cutoffPsi'_mono {L : ℝ} (hL : 1 ≤ L) {x y : ℝ} (hxy : x ≤ y) :
    cutoffPsi' L x ≤ cutoffPsi' L y := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cutoffPsi'' hL).intervalIntegrable (μ := volume) 0 x)
    ((continuous_cutoffPsi'' hL).intervalIntegrable (μ := volume) x y)
  have hnn : 0 ≤ ∫ t in x..y, cutoffPsi'' L t :=
    intervalIntegral.integral_nonneg hxy fun _t _ => (cutoffPsi''_bounds (by linarith)).1
  unfold cutoffPsi'; linarith

lemma cutoffPsi_nonneg {L : ℝ} (hL : 1 ≤ L) (z : ℝ) : 0 ≤ cutoffPsi L z := by
  suffices ∀ x : ℝ, 0 ≤ x → 0 ≤ cutoffPsi L x by
    by_cases hz : 0 ≤ z
    · exact this z hz
    · rw [← cutoffPsi_even L z]; exact this (-z) (by linarith)
  intro x hx
  exact intervalIntegral.integral_nonneg hx fun t ht => cutoffPsi'_nonneg (by linarith) ht.1

lemma cutoffPsi'_eq_zero_of_abs_le_half {L z : ℝ} (hL : 0 ≤ L) (hz : |z| ≤ 1 / 2) :
    cutoffPsi' L z = 0 := by
  suffices ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → cutoffPsi' L x = 0 by
    by_cases h0 : 0 ≤ z
    · exact this z h0 (by rwa [abs_of_nonneg h0] at hz)
    · rw [show z = -(-z) by ring, cutoffPsi'_odd, this (-z) (by linarith) (by rwa [abs_of_neg (by linarith)] at hz),
        neg_zero]
  intro x hx0 hx1
  unfold cutoffPsi'
  have h0 : ∫ t in (0 : ℝ)..x, cutoffPsi'' L t = ∫ _t in (0 : ℝ)..x, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx0] at ht
      exact cutoffPsi''_eq_zero_of_abs_le_half hL (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  rw [h0]; simp

lemma cutoffPsi_eq_zero_of_abs_le_half {L z : ℝ} (hL : 0 ≤ L) (hz : |z| ≤ 1 / 2) :
    cutoffPsi L z = 0 := by
  suffices ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → cutoffPsi L x = 0 by
    by_cases h0 : 0 ≤ z
    · exact this z h0 (by rwa [abs_of_nonneg h0] at hz)
    · rw [← cutoffPsi_even L z]; exact this (-z) (by linarith) (by rwa [abs_of_neg (by linarith)] at hz)
  intro x hx0 hx1
  unfold cutoffPsi
  have h0 : ∫ t in (0 : ℝ)..x, cutoffPsi' L t = ∫ _t in (0 : ℝ)..x, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx0] at ht
      exact cutoffPsi'_eq_zero_of_abs_le_half hL (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  rw [h0]; simp

lemma cutoffPsi_convex {L : ℝ} (hL : 1 ≤ L) : ConvexOn ℝ Set.univ (cutoffPsi L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let u := min x y
  let v := max x y
  have hconv := convexOn_Icc_of_hasDeriv2_nonneg (min_le_max : u ≤ v)
    (f := cutoffPsi L) (f' := cutoffPsi' L) (f'' := cutoffPsi'' L)
    (continuous_cutoffPsi hL).continuousOn (continuous_cutoffPsi' hL).continuousOn
    (fun s _ => hasDerivAt_cutoffPsi hL s) (fun s _ => hasDerivAt_cutoffPsi' hL s)
    (fun s _ => (cutoffPsi''_bounds (by linarith)).1)
  exact hconv.2 ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ ha hb hab

lemma cutoffPsi_half_le {L : ℝ} (hL : 1 ≤ L) (z : ℝ) :
    cutoffPsi L (z / 2) ≤ cutoffPsi L z / 2 := by
  have h := (cutoffPsi_convex hL).2 (Set.mem_univ z) (Set.mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero, cutoffPsi_zero] at h
  rwa [show (1 / 2 : ℝ) * z = z / 2 by ring, show (1 / 2 : ℝ) * cutoffPsi L z = cutoffPsi L z / 2 by ring] at h

lemma cutoffPsi_mono_nonneg {L : ℝ} (hL : 1 ≤ L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cutoffPsi L x ≤ cutoffPsi L y := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cutoffPsi' hL).intervalIntegrable (μ := volume) 0 x)
    ((continuous_cutoffPsi' hL).intervalIntegrable (μ := volume) x y)
  have hnn : 0 ≤ ∫ t in x..y, cutoffPsi' L t :=
    intervalIntegral.integral_nonneg hxy fun t ht => cutoffPsi'_nonneg (by linarith) (hx.trans ht.1)
  unfold cutoffPsi; linarith

/-- Quadratic upper bound `ψ(z) ≤ (L^4 / 2) z^2` and `|ψ'(z)| ≤ L^4 |z|` (for polynomial growth). -/
lemma cutoffPsi_le_quad {L : ℝ} (hL : 1 ≤ L) (z : ℝ) :
    |cutoffPsi' L z| ≤ L ^ 4 * |z| ∧ cutoffPsi L z ≤ (L ^ 4 / 2) * z ^ 2 := by
  have hpos : ∀ x : ℝ, 0 ≤ x → cutoffPsi' L x ≤ L ^ 4 * x ∧ cutoffPsi L x ≤ (L ^ 4 / 2) * x ^ 2 := by
    intro x hx
    have h1 : cutoffPsi' L x ≤ L ^ 4 * x := by
      unfold cutoffPsi'
      calc ∫ t in (0 : ℝ)..x, cutoffPsi'' L t
          ≤ ∫ _t in (0 : ℝ)..x, L ^ 4 :=
            intervalIntegral.integral_mono_on hx ((continuous_cutoffPsi'' hL).intervalIntegrable 0 x)
              intervalIntegrable_const fun t _ => (cutoffPsi''_bounds (by linarith)).2
        _ = L ^ 4 * x := by simp [mul_comm]
    have h2 : cutoffPsi L x ≤ (L ^ 4 / 2) * x ^ 2 := by
      unfold cutoffPsi
      calc ∫ t in (0 : ℝ)..x, cutoffPsi' L t
          ≤ ∫ t in (0 : ℝ)..x, L ^ 4 * t :=
            intervalIntegral.integral_mono_on hx ((continuous_cutoffPsi' hL).intervalIntegrable 0 x)
              ((by fun_prop : Continuous fun t : ℝ => L ^ 4 * t).intervalIntegrable 0 x) fun t ht => by
                have := intervalIntegral.integral_mono_on ht.1
                  ((continuous_cutoffPsi'' hL).intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const
                  fun r _ => (cutoffPsi''_bounds (by linarith)).2
                simpa [cutoffPsi', mul_comm] using this
        _ = L ^ 4 * ∫ t in (0 : ℝ)..x, t := intervalIntegral.integral_const_mul _ _
        _ = (L ^ 4 / 2) * x ^ 2 := by
            have ht : ∫ t in (0 : ℝ)..x, t = x ^ 2 / 2 := by
              rw [integral_id]; ring
            rw [ht]; ring
    exact ⟨h1, h2⟩
  by_cases hz : 0 ≤ z
  · obtain ⟨h1, h2⟩ := hpos z hz
    rw [abs_of_nonneg (cutoffPsi'_nonneg (by linarith) hz), abs_of_nonneg hz]
    exact ⟨h1, h2⟩
  · push Not at hz
    obtain ⟨h1, h2⟩ := hpos (-z) (by linarith)
    rw [abs_of_neg hz, ← cutoffPsi_even L z]
    have h1' : |cutoffPsi' L z| = cutoffPsi' L (-z) := by
      conv_lhs => rw [show z = -(-z) by ring]
      rw [cutoffPsi'_odd, abs_neg,
        abs_of_nonneg (cutoffPsi'_nonneg (by linarith) (by linarith))]
    rw [h1']
    exact ⟨h1, by simpa [neg_sq] using h2⟩

/-- Divergence lower bound at `z = 1` (Section 4.5, line 979): `cutoffPsi L 1 ≥ L^2 / 18` for `L ≥ 1`! -/
lemma cutoffPsi_one_ge {L : ℝ} (hL : 1 ≤ L) : L ^ 2 / 18 ≤ cutoffPsi L 1 := by
  let tL := cutoffThresh L
  have htL := cutoffThresh_bounds hL
  have h1mtL : 1 - tL = 1 / (L + 2) := by unfold tL cutoffThresh; ring
  have hpsi'_ge : ∀ s ∈ Set.Icc tL 1, L ^ 4 * (s - tL) ≤ cutoffPsi' L s := by
    intro s hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cutoffPsi'' hL).intervalIntegrable (μ := volume) 0 tL)
      ((continuous_cutoffPsi'' hL).intervalIntegrable (μ := volume) tL s)
    have h0_nn : 0 ≤ ∫ t in (0 : ℝ)..tL, cutoffPsi'' L t :=
      intervalIntegral.integral_nonneg (by linarith [htL.1]) fun t _ => (cutoffPsi''_bounds (by linarith)).1
    have htail : ∫ t in tL..s, cutoffPsi'' L t = L ^ 4 * (s - tL) := by
      have hcon : ∫ t in tL..s, cutoffPsi'' L t = ∫ _t in tL..s, L ^ 4 :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hs.1] at ht
          unfold cutoffPsi''
          rw [abs_of_nonneg (by linarith [htL.1, ht.1]), cutoffChi_eq_sqL_of_ge_thresh hL ht.1]
          ring
      rw [hcon]; simp [mul_comm]
    unfold cutoffPsi'; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cutoffPsi' hL).intervalIntegrable (μ := volume) 0 tL)
    ((continuous_cutoffPsi' hL).intervalIntegrable (μ := volume) tL 1)
  have h0_nn : 0 ≤ ∫ s in (0 : ℝ)..tL, cutoffPsi' L s :=
    intervalIntegral.integral_nonneg (by linarith [htL.1]) fun s hs => cutoffPsi'_nonneg (by linarith) hs.1
  have htail : (L ^ 4 / 2) * (1 - tL) ^ 2 ≤ ∫ s in tL..1, cutoffPsi' L s := by
    have hint_lin : IntervalIntegrable (fun s : ℝ => L ^ 4 * (s - tL)) volume tL 1 :=
      (by fun_prop : Continuous fun s : ℝ => L ^ 4 * (s - tL)).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on htL.2.le hint_lin
      ((continuous_cutoffPsi' hL).intervalIntegrable tL 1) hpsi'_ge
    have heval : ∫ s in tL..1, L ^ 4 * (s - tL) = (L ^ 4 / 2) * (1 - tL) ^ 2 := by
      have hd : ∀ s ∈ Set.uIcc tL 1, HasDerivAt (fun r => (L ^ 4 / 2) * (r - tL) ^ 2) (L ^ 4 * (s - tL)) s :=
        fun s _ => by
          have h1 : HasDerivAt (fun r => (r - tL) ^ 2) (2 * (s - tL)) s :=
            (((hasDerivAt_id' s).sub_const tL).fun_pow 2).congr_deriv (by ring)
          exact (h1.const_mul (L ^ 4 / 2)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lin]
      ring
    linarith
  have hbound : L ^ 2 / 18 ≤ (L ^ 4 / 2) * (1 - tL) ^ 2 := by
    rw [h1mtL, div_pow, one_pow]
    have hL2 : L + 2 ≤ 3 * L := by linarith
    have hsq : (L + 2) ^ 2 ≤ 9 * L ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hL2 2; linarith
    have hpos : 0 < (L + 2) ^ 2 := by positivity
    rw [show (L ^ 4 / 2) * (1 / (L + 2) ^ 2) = L ^ 4 / (2 * (L + 2) ^ 2) by field_simp,
        div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg L]
  unfold cutoffPsi; linarith

/-- Concrete single-input lower bound near `1`: for `L ≥ 100000`, `cutoffPsi L (1 - 10^{-5}) ≥ 4000000`!
Hence bounded lift cost `≤ 10000` forces EVERY coordinate `|z_j|/σ_j ≤ 1 - 10^{-5}`! -/
lemma cutoffPsi_near_one_ge {L : ℝ} (hL : 100000 ≤ L) :
    (4000000 : ℝ) ≤ cutoffPsi L (1 - (10 : ℝ) ^ (-5 : ℤ)) := by
  have hL1 : 1 ≤ L := by linarith
  let ε : ℝ := (10 : ℝ) ^ (-5 : ℤ)
  have hε : ε = 1 / 100000 := by dsimp only [ε]; norm_num
  have htL_ge : 1 - ε ≤ cutoffThresh L := by
    unfold cutoffThresh; rw [hε]
    have h1 : 1 / (L + 2) ≤ 1 / 100000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- On `[1 - 4ε, 1 - ε]`, `cutoffPsi'' L r = ((2r - 1)/(1 - r))^4 ≥ (1 / (8ε))^4`!
  have hpsi''_ge : ∀ r ∈ Set.Icc (1 - 4 * ε) (1 - ε), (1 / (8 * ε)) ^ 4 ≤ cutoffPsi'' L r := by
    intro r hr
    unfold cutoffPsi''
    have hr_nn : 0 ≤ r := by rw [hε] at hr; linarith [hr.1]
    rw [abs_of_nonneg hr_nn, cutoffChi_eq_sq_of_le_thresh hL1 (hr.2.trans htL_ge)]
    have hq_ge : 1 / (8 * ε) ≤ cutoffQ r := by
      rw [cutoffQ_eq_of_ge_half (by rw [hε] at hr; linarith [hr.1])]
      have h1r : 0 < 1 - r := by rw [hε] at hr; linarith [hr.2]
      have h1r_le : 1 - r ≤ 4 * ε := by linarith [hr.1]
      have hnum : 1 / 2 ≤ 2 * r - 1 := by rw [hε] at hr; linarith [hr.1]
      rw [div_le_div_iff₀ (by rw [hε]; norm_num) h1r]
      nlinarith
    have hsq := pow_le_pow_left₀ (by rw [hε]; norm_num) hq_ge 4
    linarith [show ((cutoffQ r) ^ 2) ^ 2 = (cutoffQ r) ^ 4 by ring]
  -- For `s ∈ [1 - 2ε, 1 - ε]`, `ψ'(s) ≥ ∫_{1-4ε}^{1-2ε} ψ''(r) dr ≥ (2ε) * (1/(8ε))^4`!
  have hpsi'_ge : ∀ s ∈ Set.Icc (1 - 2 * ε) (1 - ε), 2 * ε * (1 / (8 * ε)) ^ 4 ≤ cutoffPsi' L s := by
    intro s hs
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cutoffPsi'' hL1).intervalIntegrable (μ := volume) 0 (1 - 4 * ε))
      ((continuous_cutoffPsi'' hL1).intervalIntegrable (μ := volume) (1 - 4 * ε) (1 - 2 * ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cutoffPsi'' hL1).intervalIntegrable (μ := volume) 0 (1 - 2 * ε))
      ((continuous_cutoffPsi'' hL1).intervalIntegrable (μ := volume) (1 - 2 * ε) s)
    have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..(1 - 4 * ε), cutoffPsi'' L r :=
      intervalIntegral.integral_nonneg (by rw [hε]; norm_num) fun _ _ => (cutoffPsi''_bounds (by linarith)).1
    have hnn2 : 0 ≤ ∫ r in (1 - 2 * ε)..s, cutoffPsi'' L r :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ => (cutoffPsi''_bounds (by linarith)).1
    have hmid : 2 * ε * (1 / (8 * ε)) ^ 4 ≤ ∫ r in (1 - 4 * ε)..(1 - 2 * ε), cutoffPsi'' L r := by
      have hle := intervalIntegral.integral_mono_on (by rw [hε]; norm_num : 1 - 4 * ε ≤ 1 - 2 * ε)
        intervalIntegrable_const ((continuous_cutoffPsi'' hL1).intervalIntegrable (μ := volume) _ _)
        fun r hr => hpsi''_ge r ⟨hr.1, hr.2.trans (by rw [hε]; norm_num)⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, show (1 - 2 * ε) - (1 - 4 * ε) = 2 * ε by ring] at hle
      exact hle
    unfold cutoffPsi'
    have hsum : 0 + 2 * ε * (1 / (8 * ε)) ^ 4 + 0 ≤
        ((∫ r in (0 : ℝ)..(1 - 4 * ε), cutoffPsi'' L r) +
          ∫ r in (1 - 4 * ε)..(1 - 2 * ε), cutoffPsi'' L r) +
        ∫ r in (1 - 2 * ε)..s, cutoffPsi'' L r :=
      add_le_add (add_le_add hnn1 hmid) hnn2
    rw [h1, h2] at hsum; linarith
  -- Integrate `ψ'` over `[1 - 2ε, 1 - ε]` of length `ε`: `ψ(1 - ε) ≥ 2 ε^2 / (8ε)^4 = 1 / (2048 ε^2) > 4000000`!
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cutoffPsi' hL1).intervalIntegrable (μ := volume) 0 (1 - 2 * ε))
    ((continuous_cutoffPsi' hL1).intervalIntegrable (μ := volume) (1 - 2 * ε) (1 - ε))
  have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..(1 - 2 * ε), cutoffPsi' L s :=
    intervalIntegral.integral_nonneg (by rw [hε]; norm_num) fun s hs => cutoffPsi'_nonneg (by linarith) hs.1
  have htail : ε * (2 * ε * (1 / (8 * ε)) ^ 4) ≤ ∫ s in (1 - 2 * ε)..(1 - ε), cutoffPsi' L s := by
    have hle := intervalIntegral.integral_mono_on (by rw [hε]; norm_num : 1 - 2 * ε ≤ 1 - ε)
      intervalIntegrable_const ((continuous_cutoffPsi' hL1).intervalIntegrable (μ := volume) _ _) hpsi'_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, show (1 - ε) - (1 - 2 * ε) = ε by ring] at hle
    exact hle
  have hval : (4000000 : ℝ) ≤ ε * (2 * ε * (1 / (8 * ε)) ^ 4) := by rw [hε]; norm_num
  unfold cutoffPsi
  have hsum := add_le_add hnn0 htail
  rw [hsplit, zero_add] at hsum
  exact hval.trans hsum

/-- On `[0, 1 - 10^{-5}]`, `cutoffPsi' L t ≤ 10^{21} * t^3` (giving `eq:curv` for single inputs!). -/
lemma cutoffPsi'_le_cube_near_one {L t : ℝ} (hL : 100000 ≤ L) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 - (10 : ℝ) ^ (-5 : ℤ)) :
    cutoffPsi' L t ≤ (10 : ℝ) ^ (21 : ℕ) * t ^ 3 := by
  have hL1 : 1 ≤ L := by linarith
  by_cases hhalf : t ≤ 1 / 2
  · rw [cutoffPsi'_eq_zero_of_abs_le_half (by linarith) (by rwa [abs_of_nonneg ht0])]
    positivity
  · push Not at hhalf
    have hmax : cutoffPsi'' L (1 - (10 : ℝ) ^ (-5 : ℤ)) ≤ (10 : ℝ) ^ (20 : ℕ) := by
      unfold cutoffPsi''
      have h10 : (0 : ℝ) ≤ 1 - (10 : ℝ) ^ (-5 : ℤ) := by norm_num
      rw [abs_of_nonneg h10]
      have htL : 1 - (10 : ℝ) ^ (-5 : ℤ) ≤ cutoffThresh L := by
        unfold cutoffThresh
        have h1 : 1 / (L + 2) ≤ (10 : ℝ) ^ (-5 : ℤ) := by
          rw [show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rw [cutoffChi_eq_sq_of_le_thresh hL1 htL, cutoffQ_eq_of_ge_half (by norm_num)]
      norm_num
    have hpsi'_le : cutoffPsi' L t ≤ (10 : ℝ) ^ (20 : ℕ) * t := by
      unfold cutoffPsi'
      calc ∫ r in (0 : ℝ)..t, cutoffPsi'' L r
          ≤ ∫ _r in (0 : ℝ)..t, (10 : ℝ) ^ (20 : ℕ) :=
            intervalIntegral.integral_mono_on ht0 ((continuous_cutoffPsi'' hL1).intervalIntegrable 0 t)
              intervalIntegrable_const fun r hr => by
                have hr_le : cutoffPsi'' L r ≤ cutoffPsi'' L (1 - (10 : ℝ) ^ (-5 : ℤ)) := by
                  unfold cutoffPsi''
                  rw [abs_of_nonneg hr.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (10 : ℝ) ^ (-5 : ℤ))]
                  exact pow_le_pow_left₀ (cutoffChi_bounds (by linarith)).1 (cutoffChi_mono hL1 (hr.2.trans ht1)) 2
                exact hr_le.trans hmax
        _ = (10 : ℝ) ^ (20 : ℕ) * t := by simp [mul_comm]
    have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
    nlinarith [show (10 : ℝ) ^ (21 : ℕ) = 10 * (10 : ℝ) ^ (20 : ℕ) by norm_num]

/-! ### Part 2: Scalar Weight Inequalities (`eq:weak`, `eq:tailweight`, `eq:mean`) -/

/-- Fundamental log-power bound: for all `x ≥ 1` and `α > 0`, `1 + log x ≤ (1 / α) * x^α` when `α ≤ 1`! -/
lemma priceG_le_rpow {x α : ℝ} (hx : 1 ≤ x) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    priceG x ≤ α⁻¹ * x ^ α := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.add_one_le_exp (α * Real.log x)
  have hexp : Real.exp (α * Real.log x) = x ^ α := by
    rw [Real.rpow_def_of_pos hxpos, mul_comm]
  rw [hexp] at h1
  unfold priceG
  have hmul : α * (1 + Real.log x) ≤ x ^ α := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hα0.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at h2

/-- Elementary bound `priceG x ^ 6 ≤ 46656 * x` and `priceG x ^ 4 ≤ 46656 * priceA x` for `x ≥ 1`! -/
lemma priceG_pow_four_le_priceA {x : ℝ} (hx : 1 ≤ x) :
    (priceG x) ^ 4 ≤ 46656 * priceA x := by
  have h6 : priceG x ≤ 6 * x ^ (1 / 6 : ℝ) := by
    simpa [one_div] using priceG_le_rpow hx (α := 1 / 6) (by norm_num) (by norm_num)
  have hG6 : (priceG x) ^ 6 ≤ 46656 * x := by
    have h := pow_le_pow_left₀ (priceG_pos hx).le h6 6
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by linarith)] at h
    norm_num at h
    exact h
  have hH_le : priceH x ≤ priceG x := by
    unfold priceH priceG; linarith [Real.log_nonneg hx]
  have hH2 : (priceH x) ^ 2 ≤ (priceG x) ^ 2 :=
    pow_le_pow_left₀ (priceH_pos hx).le hH_le 2
  unfold priceA
  rw [mul_div_assoc', le_div_iff₀ (pow_pos (priceH_pos hx) 2)]
  calc (priceG x) ^ 4 * (priceH x) ^ 2
      ≤ (priceG x) ^ 4 * (priceG x) ^ 2 := mul_le_mul_of_nonneg_left hH2 (by positivity)
    _ = (priceG x) ^ 6 := by ring
    _ ≤ 46656 * x := hG6

/-- Elementary bound `priceG x ^ 8 ≤ 65536000000 * priceA x`? No, wait: `g(x)^8 ≤ C * a(x)` is FALSE as `x → ∞`?
WAIT: check line 908 of `main.tex`: "Use `eq:curv` and `g(x)^8 ≤ C a(x)` for the second"!
Wait: `a(x) = x / h(x)^2 ~ x / log^2 x`, so `g(x)^8 ~ log^8 x ≪ x / log^2 x = a(x)` IS TRUE!!
Let's check: `g(x)^10 ≤ C * x`, so `g(x)^8 * h(x)^2 ≤ g(x)^10 ≤ 10^{10} * x`, hence `g(x)^8 ≤ 10^{10} * a(x)`! -/
lemma priceG_pow_eight_le_priceA {x : ℝ} (hx : 1 ≤ x) :
    (priceG x) ^ 8 ≤ (10 : ℝ) ^ (10 : ℕ) * priceA x := by
  have h10 : priceG x ≤ 10 * x ^ (1 / 10 : ℝ) := by
    simpa [one_div] using priceG_le_rpow hx (α := 1 / 10) (by norm_num) (by norm_num)
  have hG10 : (priceG x) ^ 10 ≤ (10 : ℝ) ^ (10 : ℕ) * x := by
    have h := pow_le_pow_left₀ (priceG_pos hx).le h10 10
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 10 : ℝ)), ← Real.rpow_mul (by linarith)] at h
    have h10' : (1 / 10 : ℝ) * (10 : ℕ) = 1 := by norm_num
    rw [h10', Real.rpow_one] at h
    exact h
  have hH_le : priceH x ≤ priceG x := by
    unfold priceH priceG; linarith [Real.log_nonneg hx]
  have hH2 : (priceH x) ^ 2 ≤ (priceG x) ^ 2 :=
    pow_le_pow_left₀ (priceH_pos hx).le hH_le 2
  unfold priceA
  rw [mul_div_assoc', le_div_iff₀ (pow_pos (priceH_pos hx) 2)]
  calc (priceG x) ^ 8 * (priceH x) ^ 2
      ≤ (priceG x) ^ 8 * (priceG x) ^ 2 := mul_le_mul_of_nonneg_left hH2 (by positivity)
    _ = (priceG x) ^ 10 := by ring
    _ ≤ (10 : ℝ) ^ (10 : ℕ) * x := hG10

/-- Equation `eq:tailweight` (and hence `eq:weak`!): for all `x ≥ 1` and `b ∈ (0, 1]`,
`x * g(x)^4 ≤ 10^{18} * x^{-1/512} * (b^{-1} a(x) + b^8 w(x))`, and hence
`x * g(x)^4 ≤ 10^{18} * (b^{-1} a(x) + b^8 w(x))`! -/
lemma eq_tailweight_scalar {x b : ℝ} (hx : 1 ≤ x) (hb0 : 0 < b) (_hb1 : b ≤ 1) :
    x * (priceG x) ^ 4 ≤ (10 : ℝ) ^ (18 : ℕ) * x ^ (-1 / 512 : ℝ) * (b⁻¹ * priceA x + b ^ 8 * priceW x) ∧
    x * (priceG x) ^ 4 ≤ (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA x + b ^ 8 * priceW x) := by
  have hxpos : 0 < x := by linarith
  have hH_le : priceH x ≤ priceG x := by unfold priceH priceG; linarith [Real.log_nonneg hx]
  have h1 : x * (priceG x) ^ 4 ≤
      (10 : ℝ) ^ (18 : ℕ) * x ^ (-1 / 512 : ℝ) * (b⁻¹ * priceA x + b ^ 8 * priceW x) := by
    by_cases hbig : x ≤ b ^ (-128 : ℤ)
    · -- Case 1: `x ≤ b^{-128}`, so `x^{1/128} ≤ b^{-1}`, and `x^{1/512} g(x)^6 ≤ (2/3 * 1024)^6 * x^{1/128} ≤ 10^{18} b^{-1}`!
      have hg : priceG x ≤ (1024 * (2 / 3 : ℝ)) * x ^ (1 / 1024 : ℝ) := by
        have h1 := Real.add_one_le_exp ((1 / 1024 : ℝ) * Real.log x - 1023 / 1024)
        have hexp : Real.exp ((1 / 1024 : ℝ) * Real.log x - 1023 / 1024) =
            Real.exp (-1023 / 1024 : ℝ) * x ^ (1 / 1024 : ℝ) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm (Real.log x), mul_comm]
          ring_nf
        have hexp_le : Real.exp (-1023 / 1024 : ℝ) ≤ 2 / 3 := by
          have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
            have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
          have hneg : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
            rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
            have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hhalf
            linarith [show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
          exact (Real.exp_le_exp.mpr (by norm_num)).trans hneg
        rw [hexp] at h1
        have h2 : (1 / 1024 : ℝ) * priceG x ≤ (2 / 3 : ℝ) * x ^ (1 / 1024 : ℝ) := by
          unfold priceG
          have := mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hxpos.le (1 / 1024 : ℝ))
          linarith
        linarith
      have hg6 : (priceG x) ^ 6 ≤ (1024 * (2 / 3 : ℝ)) ^ 6 * x ^ (6 / 1024 : ℝ) := by
        have h := pow_le_pow_left₀ (priceG_pos hx).le hg 6
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 1024 : ℝ)), ← Real.rpow_mul hxpos.le] at h
        have h6 : (1 / 1024 : ℝ) * (6 : ℕ) = 6 / 1024 := by norm_num
        rw [h6] at h
        exact h
      have hpow_le : x ^ (1 / 512 : ℝ) * x ^ (6 / 1024 : ℝ) = x ^ (1 / 128 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hx128 : x ^ (1 / 128 : ℝ) ≤ b⁻¹ := by
        have h := Real.rpow_le_rpow hxpos.le hbig (by norm_num : (0 : ℝ) ≤ 1 / 128)
        rw [← Real.rpow_intCast b (-128), ← Real.rpow_mul hb0.le] at h
        simpa [show ((-128 : ℤ) : ℝ) * (1 / 128) = -1 by norm_num, Real.rpow_neg_one] using h
      have hA_eq : priceA x * (priceH x) ^ 2 = x := by
        unfold priceA; exact div_mul_cancel₀ x (pow_ne_zero 2 (priceH_pos hx).ne')
      have hG6_A : x * (priceG x) ^ 4 ≤ (priceG x) ^ 6 * priceA x := by
        calc x * (priceG x) ^ 4 = (priceA x * (priceH x) ^ 2) * (priceG x) ^ 4 := by rw [hA_eq]
          _ ≤ (priceA x * (priceG x) ^ 2) * (priceG x) ^ 4 := by
              have := pow_le_pow_left₀ (priceH_pos hx).le hH_le 2
              have hApos := (priceA_pos hx).le
              have hG4 : 0 ≤ (priceG x) ^ 4 := by positivity
              gcongr
          _ = (priceG x) ^ 6 * priceA x := by ring
      have hmain : x ^ (1 / 512 : ℝ) * (x * (priceG x) ^ 4) ≤ (1024 * (2 / 3 : ℝ)) ^ 6 * (b⁻¹ * priceA x) := by
        calc x ^ (1 / 512 : ℝ) * (x * (priceG x) ^ 4)
            ≤ x ^ (1 / 512 : ℝ) * ((priceG x) ^ 6 * priceA x) :=
              mul_le_mul_of_nonneg_left hG6_A (Real.rpow_nonneg hxpos.le _)
          _ ≤ x ^ (1 / 512 : ℝ) * (((1024 * (2 / 3 : ℝ)) ^ 6 * x ^ (6 / 1024 : ℝ)) * priceA x) := by
              have := (priceA_pos hx).le
              gcongr
          _ = (1024 * (2 / 3 : ℝ)) ^ 6 * ((x ^ (1 / 512 : ℝ) * x ^ (6 / 1024 : ℝ)) * priceA x) := by ring
          _ = (1024 * (2 / 3 : ℝ)) ^ 6 * (x ^ (1 / 128 : ℝ) * priceA x) := by rw [hpow_le]
          _ ≤ (1024 * (2 / 3 : ℝ)) ^ 6 * (b⁻¹ * priceA x) := by
              have := (priceA_pos hx).le
              gcongr
      have hinv : x ^ (-1 / 512 : ℝ) * x ^ (1 / 512 : ℝ) = 1 := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hxpos.le (-1 / 512 : ℝ))
      rw [← mul_assoc, hinv, one_mul] at hmul
      have h1024 : (1024 * (2 / 3 : ℝ)) ^ 6 ≤ (10 : ℝ) ^ (18 : ℕ) := by norm_num
      have hnnW : 0 ≤ b ^ 8 * priceW x := mul_nonneg (by positivity) (priceW_pos hx).le
      calc x * (priceG x) ^ 4
          ≤ x ^ (-1 / 512 : ℝ) * ((1024 * (2 / 3 : ℝ)) ^ 6 * (b⁻¹ * priceA x)) := hmul
        _ ≤ x ^ (-1 / 512 : ℝ) * ((10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA x + b ^ 8 * priceW x)) := by
            have hApos : 0 ≤ b⁻¹ * priceA x := mul_nonneg (inv_nonneg.mpr hb0.le) (priceA_pos hx).le
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hxpos.le _)
            nlinarith
        _ = (10 : ℝ) ^ (18 : ℕ) * x ^ (-1 / 512 : ℝ) * (b⁻¹ * priceA x + b ^ 8 * priceW x) := by ring
    · -- Case 2: `x > b^{-128}`, so `x^{-1/8} ≤ b^8`, and `x^{1/512} g(x)^4 ≤ C x^{1/8}`!
      push Not at hbig
      have hg : priceG x ≤ 64 * x ^ (1 / 64 : ℝ) := by
        simpa [one_div] using priceG_le_rpow hx (α := 1 / 64) (by norm_num) (by norm_num)
      have hg4 : (priceG x) ^ 4 ≤ 64 ^ 4 * x ^ (1 / 16 : ℝ) := by
        have h := pow_le_pow_left₀ (priceG_pos hx).le hg 4
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 64 : ℝ)), ← Real.rpow_mul hxpos.le] at h
        have h4 : (1 / 64 : ℝ) * (4 : ℕ) = 1 / 16 := by norm_num
        rw [h4] at h
        exact h
      have hxb8 : x ^ (-1 / 8 : ℝ) ≤ b ^ 8 := by
        have h1 : x ^ (-1 / 16 : ℝ) ≤ (b ^ (-128 : ℤ)) ^ (-1 / 16 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbig.le (by norm_num)
        rw [← Real.rpow_intCast b (-128), ← Real.rpow_mul hb0.le] at h1
        have h2 : ((-128 : ℤ) : ℝ) * (-1 / 16 : ℝ) = (8 : ℕ) := by norm_num
        rw [h2, Real.rpow_natCast] at h1
        have h3 : x ^ (-1 / 8 : ℝ) ≤ x ^ (-1 / 16 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        exact h3.trans h1
      have hpow_le : x ^ (1 / 512 : ℝ) * x ^ (1 / 16 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      have hW_eq : x * x ^ (1 / 8 : ℝ) = x ^ (-1 / 8 : ℝ) * priceW x := by
        unfold priceW
        have hx1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        conv_lhs => arg 1; rw [hx1]
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        congr 1; norm_num
      have hmain : x ^ (1 / 512 : ℝ) * (x * (priceG x) ^ 4) ≤ 64 ^ 4 * (b ^ 8 * priceW x) := by
        calc x ^ (1 / 512 : ℝ) * (x * (priceG x) ^ 4)
            ≤ x ^ (1 / 512 : ℝ) * (x * (64 ^ 4 * x ^ (1 / 16 : ℝ))) := by
              gcongr
          _ = 64 ^ 4 * (x * (x ^ (1 / 512 : ℝ) * x ^ (1 / 16 : ℝ))) := by ring
          _ ≤ 64 ^ 4 * (x * x ^ (1 / 8 : ℝ)) := by gcongr
          _ = 64 ^ 4 * (x ^ (-1 / 8 : ℝ) * priceW x) := by rw [hW_eq]
          _ ≤ 64 ^ 4 * (b ^ 8 * priceW x) := by
              have := (priceW_pos hx).le
              gcongr
      have hinv : x ^ (-1 / 512 : ℝ) * x ^ (1 / 512 : ℝ) = 1 := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hxpos.le (-1 / 512 : ℝ))
      rw [← mul_assoc, hinv, one_mul] at hmul
      have h64 : (64 : ℝ) ^ 4 ≤ (10 : ℝ) ^ (18 : ℕ) := by norm_num
      have hnnA : 0 ≤ b⁻¹ * priceA x := mul_nonneg (inv_nonneg.mpr hb0.le) (priceA_pos hx).le
      have hnnW : 0 ≤ b ^ 8 * priceW x := mul_nonneg (by positivity) (priceW_pos hx).le
      calc x * (priceG x) ^ 4
          ≤ x ^ (-1 / 512 : ℝ) * (64 ^ 4 * (b ^ 8 * priceW x)) := hmul
        _ ≤ x ^ (-1 / 512 : ℝ) * ((10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA x + b ^ 8 * priceW x)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hxpos.le _)
            nlinarith
        _ = (10 : ℝ) ^ (18 : ℕ) * x ^ (-1 / 512 : ℝ) * (b⁻¹ * priceA x + b ^ 8 * priceW x) := by ring
  have hle1 : x ^ (-1 / 512 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (-1 / 512 : ℝ) ≤ 0)
  have hnn : 0 ≤ b⁻¹ * priceA x + b ^ 8 * priceW x := by
    have := (priceA_pos hx).le; have := (priceW_pos hx).le; positivity
  refine ⟨h1, h1.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (18 : ℕ))) hnn
  linarith

private lemma eq_mean_pairing_small {d : ℕ} (hd : 1 ≤ d) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ)
    {z : Fin d → ℝ}
    (hwt : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) ≤ D₀) :
    let Ssmall : Finset (Fin d) := Finset.univ.filter (fun j => lawU μ j ≤ 2 * lawU ν j)
    |∑ j ∈ Ssmall, (lawMean μ j - lawMean ν j) * z j| ≤
      (6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ) := by
  classical
  intro Ssmall
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have huν : ∀ j : Fin d, 2 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hsmall_term : ∀ j ∈ Ssmall,
      (d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 / (36 * lawU ν j * (priceG (lawU ν j)) ^ 2) ≤
        phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
        phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false)) := by
    intro j hj
    have hle2 : lawU μ j ≤ 2 * lawU ν j := (Finset.mem_filter.mp hj).2
    have hu_pos : 0 < lawU ν j := by linarith [huν j]
    have hG_pos : 0 < priceG (lawU ν j) := priceG_pos (by linarith [huν j])
    let xp := 2 + (d : ℝ) * ν (j, true)
    let yp := 2 + (d : ℝ) * μ (j, true)
    let xm := 2 + (d : ℝ) * ν (j, false)
    let ym := 2 + (d : ℝ) * μ (j, false)
    have hxp1 : 1 ≤ xp := by dsimp only [xp]; linarith [mul_nonneg hd_pos.le (hν.1 (j, true))]
    have hyp1 : 1 ≤ yp := by dsimp only [yp]; linarith [mul_nonneg hd_pos.le (hμ.1 (j, true))]
    have hxm1 : 1 ≤ xm := by dsimp only [xm]; linarith [mul_nonneg hd_pos.le (hν.1 (j, false))]
    have hym1 : 1 ≤ ym := by dsimp only [ym]; linarith [mul_nonneg hd_pos.le (hμ.1 (j, false))]
    have hxp_le : xp ≤ lawU ν j := by
      unfold lawU lawUnsigned; dsimp only [xp]; linarith [mul_nonneg hd_pos.le (hν.1 (j, false))]
    have hxm_le : xm ≤ lawU ν j := by
      unfold lawU lawUnsigned; dsimp only [xm]; linarith [mul_nonneg hd_pos.le (hν.1 (j, true))]
    have hyp_le : yp ≤ 2 * lawU ν j := by
      have : yp ≤ lawU μ j := by
        unfold lawU lawUnsigned; dsimp only [yp]; linarith [mul_nonneg hd_pos.le (hμ.1 (j, false))]
      linarith
    have hym_le : ym ≤ 2 * lawU ν j := by
      have : ym ≤ lawU μ j := by
        unfold lawU lawUnsigned; dsimp only [ym]; linarith [mul_nonneg hd_pos.le (hμ.1 (j, true))]
      linarith
    have hrem_lb : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → a ≤ 2 * lawU ν j → b ≤ 2 * lawU ν j →
        (b - a) ^ 2 / (16 * lawU ν j * (priceG (lawU ν j)) ^ 2) ≤ phiRem a b := by
      intro a b ha hb ha2 hb2
      rw [phiRem_eq_integral ha hb]
      have hG2 : priceG (2 * lawU ν j) ≤ 2 * priceG (lawU ν j) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
        have h1 := priceG_ge_one (by linarith [huν j] : 1 ≤ lawU ν j)
        unfold priceG at h1 ⊢
        rw [Real.log_mul (by norm_num) hu_pos.ne']
        linarith
      have hconst : (b - a) ^ 2 / (16 * lawU ν j * (priceG (lawU ν j)) ^ 2) =
          ∫ s in (0 : ℝ)..1, (1 - s) * (8 * lawU ν j * (priceG (lawU ν j)) ^ 2)⁻¹ * (b - a) ^ 2 := by
        have hlin : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
          have hd1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r => r - r ^ 2 / 2) (1 - s) s :=
            fun s _ => by
              have h2 : HasDerivAt (fun r => r ^ 2 / 2) s s := by
                have := ((hasDerivAt_id' s).pow 2).div_const 2
                exact this.congr_deriv (by ring)
              exact ((hasDerivAt_id' s).fun_sub h2).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
            ((by fun_prop : Continuous fun s : ℝ => 1 - s).intervalIntegrable 0 1)]
          norm_num
        have hrew : (fun s : ℝ => (1 - s) * (8 * lawU ν j * (priceG (lawU ν j)) ^ 2)⁻¹ * (b - a) ^ 2) =
            fun s => ((8 * lawU ν j * (priceG (lawU ν j)) ^ 2)⁻¹ * (b - a) ^ 2) * (1 - s) := by
          ext s; ring
        rw [hrew, intervalIntegral.integral_const_mul, hlin]
        have hu_ne : lawU ν j ≠ 0 := hu_pos.ne'
        have hg_ne : priceG (lawU ν j) ≠ 0 := hG_pos.ne'
        field_simp; ring
      have hint_phi : IntervalIntegrable
          (fun s => (1 - s) * pricePhi'' (a + s * (b - a)) * (b - a) ^ 2) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have hseg_c : ContinuousOn (fun s : ℝ => a + s * (b - a)) (Set.Icc 0 1) := by fun_prop
        have hseg_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < a + s * (b - a) := fun s hs => by nlinarith [hs.1, hs.2]
        have hG_c : ContinuousOn (fun s : ℝ => priceG (a + s * (b - a))) (Set.Icc 0 1) :=
          continuousOn_const.add (ContinuousOn.log hseg_c fun s hs => (hseg_pos s hs).ne')
        have hp2_c : ContinuousOn (fun s : ℝ => pricePhi'' (a + s * (b - a))) (Set.Icc 0 1) := by
          refine ContinuousOn.inv₀ (hseg_c.mul (hG_c.pow 2)) fun s hs => ?_
          have h1 : 1 ≤ a + s * (b - a) := by nlinarith [hs.1, hs.2]
          exact mul_ne_zero (by linarith) (pow_ne_zero 2 (priceG_pos h1).ne')
        exact ((continuousOn_const.sub continuousOn_id).mul hp2_c).mul continuousOn_const
      rw [hconst]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) * (8 * lawU ν j * (priceG (lawU ν j)) ^ 2)⁻¹ * (b - a) ^ 2).intervalIntegrable 0 1)
        hint_phi fun s hs => ?_
      have hseg1 : 1 ≤ a + s * (b - a) := by nlinarith [hs.1, hs.2]
      have hseg2 : a + s * (b - a) ≤ 2 * lawU ν j := by nlinarith [hs.1, hs.2]
      have hG_seg : priceG (a + s * (b - a)) ≤ 2 * priceG (lawU ν j) := by
        have hmono : priceG (a + s * (b - a)) ≤ priceG (2 * lawU ν j) := by
          unfold priceG; linarith [Real.log_le_log (by linarith) hseg2]
        exact hmono.trans hG2
      have hp2_ge : (8 * lawU ν j * (priceG (lawU ν j)) ^ 2)⁻¹ ≤ pricePhi'' (a + s * (b - a)) := by
        unfold pricePhi''
        have hGsq : (priceG (a + s * (b - a))) ^ 2 ≤ 4 * (priceG (lawU ν j)) ^ 2 := by
          have := pow_le_pow_left₀ (priceG_pos hseg1).le hG_seg 2; linarith
        have hprod : (a + s * (b - a)) * (priceG (a + s * (b - a))) ^ 2 ≤ 8 * lawU ν j * (priceG (lawU ν j)) ^ 2 := by
          have := mul_le_mul hseg2 hGsq (sq_nonneg _) (by positivity); linarith
        exact inv_anti₀ (by have := priceG_pos hseg1; positivity) hprod
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2_ge h1s) (sq_nonneg _)
    have hp := hrem_lb hxp1 hyp1 (by linarith) hyp_le
    have hm := hrem_lb hxm1 hym1 (by linarith) hym_le
    have hdiff : (d : ℝ) * (lawMean μ j - lawMean ν j) = (yp - xp) - (ym - xm) := by
      unfold lawMean; dsimp only [xp, yp, xm, ym]; ring
    have hsq : (d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 ≤ 2 * ((yp - xp) ^ 2 + (ym - xm) ^ 2) := by
      have : (d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 = ((d : ℝ) * (lawMean μ j - lawMean ν j)) ^ 2 := by ring
      rw [this, hdiff]; nlinarith [sq_nonneg ((yp - xp) + (ym - xm))]
    have hden32 : 0 < 32 * lawU ν j * (priceG (lawU ν j)) ^ 2 := by positivity
    calc (d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 / (36 * lawU ν j * (priceG (lawU ν j)) ^ 2)
        ≤ (d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 / (32 * lawU ν j * (priceG (lawU ν j)) ^ 2) := by
          refine div_le_div_of_nonneg_left (by positivity) hden32 (by nlinarith)
      _ ≤ 2 * ((yp - xp) ^ 2 + (ym - xm) ^ 2) / (32 * lawU ν j * (priceG (lawU ν j)) ^ 2) :=
          div_le_div_of_nonneg_right hsq hden32.le
      _ = (yp - xp) ^ 2 / (16 * lawU ν j * (priceG (lawU ν j)) ^ 2) +
          (ym - xm) ^ 2 / (16 * lawU ν j * (priceG (lawU ν j)) ^ 2) := by ring
      _ ≤ phiRem xp yp + phiRem xm ym := add_le_add hp hm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ssmall
    (fun j => |lawMean μ j - lawMean ν j| * Real.sqrt (d : ℝ) / (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2))
    (fun j => Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2 * |z j| / Real.sqrt (d : ℝ))
  have hprod_eq : ∑ j ∈ Ssmall,
      (|lawMean μ j - lawMean ν j| * Real.sqrt (d : ℝ) / (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2)) *
      (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2 * |z j| / Real.sqrt (d : ℝ)) =
      ∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsu : Real.sqrt (lawU ν j) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [huν j])).ne'
    have hg : priceG (lawU ν j) ≠ 0 := (priceG_pos (by linarith [huν j])).ne'
    have hsd : Real.sqrt (d : ℝ) ≠ 0 := hsd_pos.ne'
    field_simp
  rw [hprod_eq] at hcs
  have hA_le : ∑ j ∈ Ssmall,
      (|lawMean μ j - lawMean ν j| * Real.sqrt (d : ℝ) / (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2)) ^ 2 ≤
      (36 / (d : ℝ)) * priceEntropy ν μ := by
    calc ∑ j ∈ Ssmall,
          (|lawMean μ j - lawMean ν j| * Real.sqrt (d : ℝ) / (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2)) ^ 2
        = ∑ j ∈ Ssmall, (d : ℝ) * (lawMean μ j - lawMean ν j) ^ 2 / (lawU ν j * (priceG (lawU ν j)) ^ 4) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hd_pos.le,
              Real.sq_sqrt (by linarith [huν j]), ← pow_mul]; ring
      _ ≤ ∑ j ∈ Ssmall, (36 / (d : ℝ)) *
            (phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
             phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := hsmall_term j hj
          have hG1 := priceG_ge_one (by linarith [huν j] : 1 ≤ lawU ν j)
          have hG2_ge1 : (1 : ℝ) ≤ (priceG (lawU ν j)) ^ 2 := one_le_pow₀ hG1
          have h2 : (d : ℝ) * (lawMean μ j - lawMean ν j) ^ 2 / (lawU ν j * (priceG (lawU ν j)) ^ 4) ≤
              (36 / (d : ℝ)) * ((d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 /
                (36 * lawU ν j * (priceG (lawU ν j)) ^ 2)) := by
            have hrew : (36 / (d : ℝ)) * ((d : ℝ) ^ 2 * (lawMean μ j - lawMean ν j) ^ 2 /
                  (36 * lawU ν j * (priceG (lawU ν j)) ^ 2)) =
                (d : ℝ) * (lawMean μ j - lawMean ν j) ^ 2 / (lawU ν j * (priceG (lawU ν j)) ^ 2) := by
              have hune : lawU ν j ≠ 0 := by linarith [huν j]
              have hgne : priceG (lawU ν j) ≠ 0 := (priceG_pos (by linarith [huν j])).ne'
              field_simp
            rw [hrew]
            refine div_le_div_of_nonneg_left (by positivity)
              (by have := huν j; have := priceG_pos (by linarith : 1 ≤ lawU ν j); positivity) ?_
            have hG24 : (priceG (lawU ν j)) ^ 2 ≤ (priceG (lawU ν j)) ^ 4 := by
              nlinarith [sq_nonneg (priceG (lawU ν j))]
            exact mul_le_mul_of_nonneg_left hG24 (by linarith [huν j])
          exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = (36 / (d : ℝ)) * ∑ j ∈ Ssmall,
            (phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
             phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false))) := by rw [← Finset.mul_sum]
      _ ≤ (36 / (d : ℝ)) * priceEntropy ν μ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hE : priceEntropy ν μ = ∑ j : Fin d,
              (phiRem (2 + (d : ℝ) * ν (j, true)) (2 + (d : ℝ) * μ (j, true)) +
               phiRem (2 + (d : ℝ) * ν (j, false)) (2 + (d : ℝ) * μ (j, false))) := by
            unfold priceEntropy; rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun j _ => by simp
          rw [hE]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => add_nonneg
            (phiRem_nonneg (by linarith [mul_nonneg hd_pos.le (hν.1 (j, true))])
              (by linarith [mul_nonneg hd_pos.le (hμ.1 (j, true))]))
            (phiRem_nonneg (by linarith [mul_nonneg hd_pos.le (hν.1 (j, false))])
              (by linarith [mul_nonneg hd_pos.le (hμ.1 (j, false))]))
  have hB_le : ∑ j ∈ Ssmall,
      (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2 * |z j| / Real.sqrt (d : ℝ)) ^ 2 ≤ D₀ := by
    have heq : ∑ j ∈ Ssmall, (Real.sqrt (lawU ν j) * (priceG (lawU ν j)) ^ 2 * |z j| / Real.sqrt (d : ℝ)) ^ 2 =
        ∑ j ∈ Ssmall, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith [huν j]), sq_abs,
        Real.sq_sqrt hd_pos.le, ← pow_mul]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
      have := huν j; positivity).trans hwt
  have hsum_sq : (∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j|) ^ 2 ≤
      ((6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ)) ^ 2 := by
    have hEnn := priceEntropy_nonneg hν hμ
    calc (∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j|) ^ 2
        ≤ ((36 / (d : ℝ)) * priceEntropy ν μ) * D₀ :=
          hcs.trans (mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (36 / (d : ℝ)) * (D₀ * priceEntropy ν μ) := by ring
      _ = ((6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ)) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (mul_nonneg hD₀ hEnn)]; ring
  have htr : |∑ j ∈ Ssmall, (lawMean μ j - lawMean ν j) * z j| ≤
      ∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => (lawMean μ j - lawMean ν j) * z j) Ssmall
  have hroot : ∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j| ≤
      (6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ) := by
    have hnn1 : 0 ≤ ∑ j ∈ Ssmall, |lawMean μ j - lawMean ν j| * |z j| :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ (6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ) := by positivity
    nlinarith
  exact htr.trans hroot

private lemma eq_mean_pairing_big {d : ℕ} (hd : 1 ≤ d) {b Ccap : ℝ}
    (hb : 0 < b) (hCcap : 0 ≤ Ccap)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ)
    {z : Fin d → ℝ}
    (hcap : ∀ j : Fin d, |z j| ≤ Ccap * (b * Real.sqrt (d : ℝ) / (priceG (lawU ν j)) ^ 2)) :
    let Sbig : Finset (Fin d) := Finset.univ.filter (fun j => ¬ lawU μ j ≤ 2 * lawU ν j)
    |∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j| ≤
      (2000 * Ccap * b / Real.sqrt (d : ℝ)) * priceEntropy ν μ := by
  classical
  intro Sbig
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have huν : ∀ j : Fin d, 2 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have huμ : ∀ j : Fin d, 2 ≤ lawU μ j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hμ.1 (j, true)) (hμ.1 (j, false)))]
  have htr : |∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j| ≤
      ∑ j ∈ Sbig, |lawMean μ j - lawMean ν j| * |z j| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => (lawMean μ j - lawMean ν j) * z j) Sbig
  have hsd_eq : Real.sqrt (d : ℝ) / (d : ℝ) = 1 / Real.sqrt (d : ℝ) := by
    rw [div_eq_div_iff hd_pos.ne' hsd_pos.ne', one_mul, Real.mul_self_sqrt hd_pos.le]
  have hterm : ∀ j ∈ Sbig,
      |lawMean μ j - lawMean ν j| * |z j| ≤
        (1000 * Ccap * b / Real.sqrt (d : ℝ)) * phiRem (lawU ν j) (lawU μ j) := by
    intro j hj
    have hgt2 : 2 * lawU ν j < lawU μ j := lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hdiff_ge : (1 / 2 : ℝ) * lawU ν j ≤ |lawU μ j - lawU ν j| := by
      rw [abs_of_pos (by linarith [huν j])]; linarith [huν j]
    have hlb := phiRem_large_step_lower (huν j) (by linarith [huμ j]) (α := 1 / 2)
      (by norm_num) le_rfl hdiff_ge
    have habs_diff : |lawU μ j - lawU ν j| = lawU μ j - lawU ν j := abs_of_pos (by linarith [huν j])
    have hu'_le : lawU μ j / 2 ≤ |lawU μ j - lawU ν j| := by rw [habs_diff]; linarith
    have hphi_ge : lawU μ j / (640 * (priceG (lawU ν j)) ^ 2) ≤ phiRem (lawU ν j) (lawU μ j) := by
      calc lawU μ j / (640 * (priceG (lawU ν j)) ^ 2)
          = ((1 / 2) / 160) * (lawU μ j / 2) / (priceG (lawU ν j)) ^ 2 := by ring
        _ ≤ ((1 / 2) / 160) * |lawU μ j - lawU ν j| / (priceG (lawU ν j)) ^ 2 := by gcongr
        _ ≤ phiRem (lawU ν j) (lawU μ j) := hlb
    have hmean_le : |lawMean μ j - lawMean ν j| ≤ (3 / 2 : ℝ) * lawU μ j / (d : ℝ) := by
      have hmμ : |lawMean μ j| ≤ lawU μ j / (d : ℝ) := by
        unfold lawMean lawU lawUnsigned
        have h1 : |μ (j, true) - μ (j, false)| ≤ μ (j, true) + μ (j, false) := by
          rw [abs_le]; constructor <;> linarith [hμ.1 (j, true), hμ.1 (j, false)]
        rw [le_div_iff₀ hd_pos]; nlinarith
      have hmν : |lawMean ν j| ≤ lawU ν j / (d : ℝ) := by
        unfold lawMean lawU lawUnsigned
        have h1 : |ν (j, true) - ν (j, false)| ≤ ν (j, true) + ν (j, false) := by
          rw [abs_le]; constructor <;> linarith [hν.1 (j, true), hν.1 (j, false)]
        rw [le_div_iff₀ hd_pos]; nlinarith
      have htri : |lawMean μ j - lawMean ν j| ≤ |lawMean μ j| + |lawMean ν j| := abs_sub _ _
      have hdiv : lawU ν j / (d : ℝ) ≤ (lawU μ j / 2) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hd_pos.le
      linarith [show lawU μ j / (d : ℝ) + (lawU μ j / 2) / (d : ℝ) = (3 / 2 : ℝ) * lawU μ j / (d : ℝ) by ring]
    calc |lawMean μ j - lawMean ν j| * |z j|
        ≤ ((3 / 2 : ℝ) * lawU μ j / (d : ℝ)) *
            (Ccap * (b * Real.sqrt (d : ℝ) / (priceG (lawU ν j)) ^ 2)) :=
          mul_le_mul hmean_le (hcap j) (abs_nonneg _) (by have := huμ j; positivity)
      _ = (3 / 2 : ℝ) * Ccap * b * (Real.sqrt (d : ℝ) / (d : ℝ)) *
            (lawU μ j / (priceG (lawU ν j)) ^ 2) := by ring
      _ = (960 * Ccap * b / Real.sqrt (d : ℝ)) * (lawU μ j / (640 * (priceG (lawU ν j)) ^ 2)) := by
            rw [hsd_eq]; ring
      _ ≤ (1000 * Ccap * b / Real.sqrt (d : ℝ)) * (lawU μ j / (640 * (priceG (lawU ν j)) ^ 2)) := by
            have hnn : 0 ≤ lawU μ j / (640 * (priceG (lawU ν j)) ^ 2) := by
              have := huμ j; have := priceG_pos (by linarith [huν j] : 1 ≤ lawU ν j); positivity
            refine mul_le_mul_of_nonneg_right ?_ hnn
            exact div_le_div_of_nonneg_right (by nlinarith) hsd_pos.le
      _ ≤ (1000 * Ccap * b / Real.sqrt (d : ℝ)) * phiRem (lawU ν j) (lawU μ j) :=
            mul_le_mul_of_nonneg_left hphi_ge (by positivity)
  calc |∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j|
      ≤ ∑ j ∈ Sbig, (1000 * Ccap * b / Real.sqrt (d : ℝ)) * phiRem (lawU ν j) (lawU μ j) :=
        htr.trans (Finset.sum_le_sum hterm)
    _ = (1000 * Ccap * b / Real.sqrt (d : ℝ)) * ∑ j ∈ Sbig, phiRem (lawU ν j) (lawU μ j) :=
        (Finset.mul_sum ..).symm
    _ ≤ (1000 * Ccap * b / Real.sqrt (d : ℝ)) * ∑ j : Fin d, phiRem (lawU ν j) (lawU μ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          phiRem_nonneg (by linarith [huν j]) (by linarith [huμ j])
    _ ≤ (1000 * Ccap * b / Real.sqrt (d : ℝ)) * (2 * priceEntropy ν μ) :=
        mul_le_mul_of_nonneg_left (sum_unsigned_phiRem_le_two_entropy hν hμ) (by positivity)
    _ = (2000 * Ccap * b / Real.sqrt (d : ℝ)) * priceEntropy ν μ := by ring

/-- Mean pairing bound (`eq:mean`, Section 4.4, lines 930–948):
if `|z_j| ≤ Ccap * σ_j` (`σ_j = b √d / g(u_j)^2`) and `∑_j u_j g(u_j)^4 z_j^2 / d ≤ D₀`, then
for EVERY probability law `μ`,
`|(m(μ) - m(ν)) · z| ≤ (1 / √d) * (6 * √(D₀ * E(ν, μ)) + 2000 * Ccap * b * E(ν, μ))`! -/
theorem eq_mean_pairing {d : ℕ} (hd : 1 ≤ d) {b Ccap D₀ : ℝ}
    (hb : 0 < b) (hCcap : 0 ≤ Ccap) (hD₀ : 0 ≤ D₀)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ)
    {z : Fin d → ℝ}
    (hcap : ∀ j : Fin d, |z j| ≤ Ccap * (b * Real.sqrt (d : ℝ) / (priceG (lawU ν j)) ^ 2))
    (hwt : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) ≤ D₀) :
    |dotProduct (lawMean μ - lawMean ν) z| ≤
      (1 / Real.sqrt (d : ℝ)) *
        (6 * Real.sqrt (D₀ * priceEntropy ν μ) + 2000 * Ccap * b * priceEntropy ν μ) := by
  classical
  let Ssmall : Finset (Fin d) := Finset.univ.filter (fun j => lawU μ j ≤ 2 * lawU ν j)
  let Sbig : Finset (Fin d) := Finset.univ.filter (fun j => ¬ lawU μ j ≤ 2 * lawU ν j)
  have hsplit : dotProduct (lawMean μ - lawMean ν) z =
      (∑ j ∈ Ssmall, (lawMean μ j - lawMean ν j) * z j) +
      (∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j) := by
    unfold dotProduct; simp only [Pi.sub_apply]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hsmall_bound := eq_mean_pairing_small hd hD₀ hν hμ hwt
  have hbig_bound := eq_mean_pairing_big hd hb hCcap hν hμ hcap
  rw [hsplit]
  calc |(∑ j ∈ Ssmall, (lawMean μ j - lawMean ν j) * z j) + (∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j)|
      ≤ |∑ j ∈ Ssmall, (lawMean μ j - lawMean ν j) * z j| +
        |∑ j ∈ Sbig, (lawMean μ j - lawMean ν j) * z j| := abs_add_le _ _
    _ ≤ (6 / Real.sqrt (d : ℝ)) * Real.sqrt (D₀ * priceEntropy ν μ) +
        (2000 * Ccap * b / Real.sqrt (d : ℝ)) * priceEntropy ν μ := add_le_add hsmall_bound hbig_bound
    _ = (1 / Real.sqrt (d : ℝ)) *
        (6 * Real.sqrt (D₀ * priceEntropy ν μ) + 2000 * Ccap * b * priceEntropy ν μ) := by ring

/-! ### Part 3: Lift Cost `liftF`, Variational Diagonal Majorant, and Fiber Minimization -/

/-- Variational diagonal majorant (Section 4.3, line 830):
if `D` is symmetric and `hᵀ D h ≥ ∑_j α_j (V h)_j^2` for all `h ∈ H` (with `α_j > 0`),
then `xᵀ (V P(H, D) Vᵀ) x ≤ ∑_j x_j^2 / α_j` for ALL `x : Fin d → ℝ`! -/
lemma ext_restrictedInv_le_diag_inv {d m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {V : Matrix (Fin d) (Fin m) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : PosDefOn H D) {α : Fin d → ℝ} (hα : ∀ j, 0 < α j)
    (hle : ∀ h ∈ H, ∑ j : Fin d, α j * (V.mulVec h j) ^ 2 ≤ dotProduct h (D.mulVec h))
    (x : Fin d → ℝ) :
    dotProduct x ((V * restrictedInv H D * Vᵀ).mulVec x) ≤ ∑ j : Fin d, (x j) ^ 2 / α j := by
  obtain ⟨_, _, hHmem, _, _, hHatt⟩ := restrictedInv_props hD
  let y : Fin m → ℝ := Vᵀ.mulVec x
  let h : Fin m → ℝ := (restrictedInv H D).mulVec y
  have hhH : h ∈ H := hHmem y
  have hLHS : dotProduct x ((V * restrictedInv H D * Vᵀ).mulVec x) =
      dotProduct y ((restrictedInv H D).mulVec y) := by
    dsimp only [y]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hyh : dotProduct y h = dotProduct x (V.mulVec h) := by
    dsimp only [y]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hLHS, ← hHatt y]
  change 2 * dotProduct y h - dotProduct h (D.mulVec h) ≤ ∑ j : Fin d, (x j) ^ 2 / α j
  rw [hyh]
  have hbound : 2 * dotProduct x (V.mulVec h) - ∑ j : Fin d, α j * (V.mulVec h j) ^ 2 ≤
      ∑ j : Fin d, (x j) ^ 2 / α j := by
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hαj := hα j
    have hsq : 0 ≤ (Real.sqrt (α j) * V.mulVec h j - x j / Real.sqrt (α j)) ^ 2 := sq_nonneg _
    have hsqα : (Real.sqrt (α j)) ^ 2 = α j := Real.sq_sqrt hαj.le
    have hne : Real.sqrt (α j) ≠ 0 := (Real.sqrt_pos.mpr hαj).ne'
    have hexp : (Real.sqrt (α j) * V.mulVec h j - x j / Real.sqrt (α j)) ^ 2 =
        α j * (V.mulVec h j) ^ 2 - 2 * (x j * V.mulVec h j) + (x j) ^ 2 / α j := by
      field_simp; rw [show (Real.sqrt (α j)) ^ 2 = α j from hsqα]; ring
    linarith
  linarith [hle h hhH]

/-- Canonical cutoff scale `L_d = ⌈(2 + log_2(2 d))^{272}⌉` (at least `2^{272} > 10^{81}` for all `d ≥ 1`!). -/
noncomputable def cutoffScale (d : ℕ) : ℝ :=
  (Nat.ceil ((2 + Real.logb 2 (2 * (d : ℝ))) ^ (272 : ℕ)) : ℝ)

lemma cutoffScale_ge {d : ℕ} (hd : 1 ≤ d) : (2 : ℝ) ^ (272 : ℕ) ≤ cutoffScale d := by
  unfold cutoffScale
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d : (2 : ℝ) ≤ 2 * (d : ℝ) := by linarith
  have hlog : (1 : ℝ) ≤ Real.logb 2 (2 * (d : ℝ)) := by
    have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2d
  have hpow : (2 : ℝ) ^ (272 : ℕ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (272 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 272
  exact hpow.trans (Nat.le_ceil _)

/-- Cutoff coordinate width `σ_j = b √d / g(u_j)^2` (Section 4.3, line 834). -/
noncomputable def localSigma {d : ℕ} (b : ℝ) (u : Fin d → ℝ) (j : Fin d) : ℝ :=
  b * Real.sqrt (d : ℝ) / (priceG (u j)) ^ 2

lemma localSigma_pos {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b) {u : Fin d → ℝ}
    (hu : ∀ j, 1 ≤ u j) (j : Fin d) : 0 < localSigma b u j := by
  unfold localSigma
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have := priceG_pos (hu j)
  positivity

/-- Lower bound `σ_j^2 * α_j ≥ b^2 / 46656` whenever `α_j ≥ priceA(u_j) / d` (Section 4.3, line 849)! -/
lemma localSigma_sq_mul_alpha_ge {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b) {u α : Fin d → ℝ}
    (hu : ∀ j, 1 ≤ u j) (hα : ∀ j, priceA (u j) / (d : ℝ) ≤ α j) (j : Fin d) :
    b ^ 2 / 46656 ≤ (localSigma b u j) ^ 2 * α j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hg4 := priceG_pow_four_le_priceA (hu j)
  have hsig_sq : (localSigma b u j) ^ 2 = b ^ 2 * (d : ℝ) / (priceG (u j)) ^ 4 := by
    unfold localSigma
    rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul]
  calc b ^ 2 / 46656
      = (b ^ 2 * (d : ℝ) / (46656 * priceA (u j))) * (priceA (u j) / (d : ℝ)) := by
        have hA : priceA (u j) ≠ 0 := (priceA_pos (hu j)).ne'
        field_simp
    _ ≤ (b ^ 2 * (d : ℝ) / (priceG (u j)) ^ 4) * (priceA (u j) / (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (priceA_pos (hu j)).le hd_pos.le)
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (priceG_pos (hu j)) 4) hg4
    _ = (localSigma b u j) ^ 2 * (priceA (u j) / (d : ℝ)) := by rw [← hsig_sq]
    _ ≤ (localSigma b u j) ^ 2 * α j :=
        mul_le_mul_of_nonneg_left (hα j) (sq_nonneg _)

/-- Optimal extended quadratic matrix `D = B(u, t_*)/d` and its diagonal weights `α_j = (a(u_j) + t_* j)/d`. -/
structure LocalSetup (d m : ℕ) (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ)) (b : ℝ) (ν : Fin d × Bool → ℝ) where
  tStar : Fin d → ℝ
  htStar_nn : ∀ j, 0 ≤ tStar j
  htStar_sum : ∑ j, tStar j ≤ 2430 * (d : ℝ)
  htStar_opt : extObj E H (lawU ν) tStar = extGamma E H (lawU ν)
  α : Fin d → ℝ
  hα_def : ∀ j, α j = (priceA (lawU ν j) + tStar j) / (d : ℝ)
  D : Matrix (Fin m) (Fin m) ℝ
  hD_def : D = (d : ℝ)⁻¹ • extB E (lawU ν) tStar

lemma exists_localSetup {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (H : Submodule ℝ (Fin m → ℝ)) (b : ℝ) {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    Nonempty (LocalSetup d m E H b ν) := by
  obtain ⟨Λ_eff, hΛ_eff, hmat, hgam⟩ := extSpace_effective_reduction hd E H
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  obtain ⟨tStar, ht0, htsum, htopt⟩ := (baseGamma_minimizer_props hΛ_eff (Submodule.map E.V.mulVecLin H) hu).1
  have hsum_u : ∑ j : Fin d, lawU ν j = 3 * (d : ℝ) := sum_lawU hν
  have hobj_eq : extObj E H (lawU ν) tStar = priceObj Λ_eff (Submodule.map E.V.mulVecLin H) (lawU ν) tStar := by
    unfold extObj priceObj extB priceB
    have hD_pd : (Matrix.diagonal (fun j => priceA (lawU ν j) + tStar j)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun j => by linarith [priceA_pos (hu j), ht0 j]
    rw [hmat _ hD_pd]
  exact ⟨{
    tStar := tStar
    htStar_nn := ht0
    htStar_sum := by rw [hsum_u] at htsum; linarith
    htStar_opt := by rw [hobj_eq, htopt, hgam _ hu]
    α := fun j => (priceA (lawU ν j) + tStar j) / (d : ℝ)
    hα_def := fun _ => rfl
    D := (d : ℝ)⁻¹ • extB E (lawU ν) tStar
    hD_def := rfl
  }⟩

lemma LocalSetup.D_eq {d m : ℕ} {E : ExtSpace d m} {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} (hd : 1 ≤ d) (S : LocalSetup d m E H b ν) :
    S.D = E.Vᵀ * Matrix.diagonal S.α * E.V + E.Λ := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [S.hD_def]
  unfold extB
  ext i k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S.hα_def]
  field_simp

lemma LocalSetup.D_posDef {d m : ℕ} {E : ExtSpace d m} {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} (hd : 1 ≤ d) (hν : IsProbVec ν) (S : LocalSetup d m E H b ν) :
    S.D.PosDef := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  rw [S.hD_def]
  exact (extB_posDef hd E hu S.htStar_nn).smul (inv_pos.mpr hd_pos)

lemma LocalSetup.alpha_pos {d m : ℕ} {E : ExtSpace d m} {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} (hd : 1 ≤ d) (hν : IsProbVec ν) (S : LocalSetup d m E H b ν) (j : Fin d) :
    0 < S.α j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : 1 ≤ lawU ν j := by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  rw [S.hα_def]; exact div_pos (by linarith [priceA_pos hu, S.htStar_nn j]) hd_pos

lemma LocalSetup.alpha_sum_le {d m : ℕ} {E : ExtSpace d m} {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} (hd : 1 ≤ d) (hν : IsProbVec ν) (S : LocalSetup d m E H b ν) :
    ∑ j : Fin d, S.α j ≤ 2433 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hA_le : ∀ j, priceA (lawU ν j) ≤ lawU ν j := fun j => by
    unfold priceA
    have hH1 := priceH_ge_one (hu j)
    exact div_le_self (by linarith [hu j]) (by nlinarith)
  have hsumA : ∑ j : Fin d, priceA (lawU ν j) ≤ 3 * (d : ℝ) := by
    rw [← sum_lawU hν]; exact Finset.sum_le_sum fun j _ => hA_le j
  have hsum : ∑ j : Fin d, S.α j = (∑ j, priceA (lawU ν j) + ∑ j, S.tStar j) / (d : ℝ) := by
    simp_rw [S.hα_def, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsum, div_le_iff₀ hd_pos]
  linarith [S.htStar_sum]

lemma LocalSetup.quad_D_le_of_starNorm {d m : ℕ} {E : ExtSpace d m} {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} (hd : 1 ≤ d) (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {v : Fin m → ℝ} (hv : extStarNorm E v ≤ 1) :
    dotProduct v (S.D.mulVec v) ≤ 2434 := by
  have hVinf : ∀ j : Fin d, |E.V.mulVec v j| ≤ 1 :=
    (extOutputInf_le_iff zero_le_one).mp ((le_max_left _ _).trans hv)
  have hΛ_le : dotProduct v (E.Λ.mulVec v) ≤ 1 := by
    have hsqrt : Real.sqrt (dotProduct v (E.Λ.mulVec v)) ≤ 1 := (le_max_right _ _).trans hv
    have hnn : 0 ≤ dotProduct v (E.Λ.mulVec v) := by
      simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg v
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt hnn, one_pow] at this
  rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
  have h1 : dotProduct v ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec v) =
      ∑ j : Fin d, S.α j * (E.V.mulVec v j) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hsum_le : ∑ j : Fin d, S.α j * (E.V.mulVec v j) ^ 2 ≤ ∑ j : Fin d, S.α j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : (E.V.mulVec v j) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hVinf j) 2).trans (by norm_num)
    nlinarith [S.alpha_pos hd hν j]
  linarith [S.alpha_sum_le hd hν]

/-- Lift cost functional `f(e) = (1/2) eᵀ D e + ∑_j ψ((V e)_j / σ_j)` (Eq. `eq:lift`),
its gradient `∇f(e)`, and its Hessian `f''(e)`! -/
noncomputable def liftCost {d m : ℕ} (V : Matrix (Fin d) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (L : ℝ) (σ : Fin d → ℝ) (e : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct e (D.mulVec e) + ∑ j : Fin d, cutoffPsi L (V.mulVec e j / σ j)

noncomputable def liftGrad {d m : ℕ} (V : Matrix (Fin d) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (L : ℝ) (σ : Fin d → ℝ) (e : Fin m → ℝ) : Fin m → ℝ :=
  D.mulVec e + Vᵀ.mulVec (fun j => cutoffPsi' L (V.mulVec e j / σ j) / σ j)

noncomputable def liftHess {d m : ℕ} (V : Matrix (Fin d) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (L : ℝ) (σ : Fin d → ℝ) (e : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  D + Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V

/-- `liftCost` is even, `C²` with exact gradient `liftGrad` and Hessian `liftHess`, and satisfies
uniform spectral bounds `m₀ I ⪯ liftHess e ⪯ M₀ I` for every `D > 0` and `σ > 0`! -/
lemma liftCost_deriv_and_bounds {d m : ℕ} (V : Matrix (Fin d) (Fin m) ℝ)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosDef)
    {L : ℝ} (hL : 1 ≤ L) {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) :
    (∀ e, liftCost V D L σ (-e) = liftCost V D L σ e) ∧
    (∀ e, liftCost V D L σ (e / 2) ≤ liftCost V D L σ e / 2) ∧
    (∀ e, HasFDerivAt (liftCost V D L σ) (dotCLM (liftGrad V D L σ e)) e) ∧
    (∀ e, HasFDerivAt (liftGrad V D L σ) (mulVecCLM (liftHess V D L σ e)) e) ∧
    Continuous (liftHess V D L σ) ∧
    (∀ e, (liftHess V D L σ e).IsHermitian) ∧
    (∃ m₀ M₀ : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧
      ∀ e v : Fin m → ℝ,
        m₀ * dotProduct v v ≤ dotProduct v ((liftHess V D L σ e).mulVec v) ∧
        dotProduct v ((liftHess V D L σ e).mulVec v) ≤ M₀ * dotProduct v v) := by
  have hD_tr : Dᵀ = D := by rw [← real_conjTranspose_eq_transpose, hD.isHermitian.eq]
  -- 1. Evenness:
  have heven : ∀ e, liftCost V D L σ (-e) = liftCost V D L σ e := fun e => by
    unfold liftCost
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, Pi.neg_apply, neg_div,
      cutoffPsi_even]
  -- 2. Half-scaling:
  have hhalf : ∀ e, liftCost V D L σ (e / 2) ≤ liftCost V D L σ e / 2 := fun e => by
    unfold liftCost
    have hq_nn : 0 ≤ dotProduct e (D.mulVec e) := by
      simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg e
    have hq_eq : dotProduct (e / 2) (D.mulVec (e / 2)) = dotProduct e (D.mulVec e) / 4 := by
      have he2 : e / 2 = (1 / 2 : ℝ) • e := by ext i; simp [div_eq_mul_inv, mul_comm]
      rw [he2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    have hsum_le : ∑ j : Fin d, cutoffPsi L (V.mulVec (e / 2) j / σ j) ≤
        (∑ j : Fin d, cutoffPsi L (V.mulVec e j / σ j)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hv2 : V.mulVec (e / 2) j / σ j = (V.mulVec e j / σ j) / 2 := by
        have he2 : e / 2 = (1 / 2 : ℝ) • e := by ext i; simp [div_eq_mul_inv, mul_comm]
        rw [he2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [hv2]; exact cutoffPsi_half_le hL _
    rw [hq_eq]; linarith
  -- 3. `HasFDerivAt` for `liftCost`:
  have hgrad : ∀ e, HasFDerivAt (liftCost V D L σ) (dotCLM (liftGrad V D L σ e)) e := by
    intro e
    -- Derivative of quadratic part `(1/2) eᵀ D e`:
    have hquad : HasFDerivAt (fun x : Fin m → ℝ => (1 / 2 : ℝ) * dotProduct x (D.mulVec x))
        (dotCLM (D.mulVec e)) e := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hexp : ∀ h : Fin m → ℝ,
          (1 / 2 : ℝ) * dotProduct (e + h) (D.mulVec (e + h)) -
          (1 / 2 : ℝ) * dotProduct e (D.mulVec e) - dotCLM (D.mulVec e) h =
          (1 / 2 : ℝ) * dotProduct h (D.mulVec h) := fun h => by
        have hsym : dotProduct h (D.mulVec e) = dotProduct e (D.mulVec h) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD_tr, dotProduct_comm]
        dsimp only [dotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (D.mulVec e) h, hsym]
        ring
      simp_rw [hexp]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      let MD : ℝ := ∑ i : Fin m, ∑ j : Fin m, |D i j|
      have hMD : 0 ≤ MD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      filter_upwards [Metric.ball_mem_nhds (0 : Fin m → ℝ) (div_pos hc (by linarith : (0 : ℝ) < MD + 1))] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hbd : |(1 / 2 : ℝ) * dotProduct h (D.mulVec h)| ≤ MD * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hdot : |dotProduct h (D.mulVec h)| ≤ MD * ‖h‖ ^ 2 := by
          unfold dotProduct Matrix.mulVec
          calc |∑ i : Fin m, h i * ∑ j : Fin m, D i j * h j|
              ≤ ∑ i : Fin m, |h i * ∑ j : Fin m, D i j * h j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin m, ∑ j : Fin m, |D i j| * ‖h‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                calc |h i| * |∑ j, D i j * h j|
                    ≤ ‖h‖ * ∑ j, |D i j * h j| := mul_le_mul
                      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i)
                      (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (norm_nonneg _)
                  _ = ∑ j, ‖h‖ * (|D i j| * |h j|) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [abs_mul]
                  _ ≤ ∑ j, |D i j| * ‖h‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                      have hj : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h j
                      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (abs_nonneg (D i j))) (norm_nonneg h)
                      linarith [show ‖h‖ * (|D i j| * ‖h‖) = |D i j| * ‖h‖ ^ 2 by ring]
            _ = MD * ‖h‖ ^ 2 := by
                dsimp only [MD]; simp_rw [← Finset.sum_mul]
        nlinarith [sq_nonneg ‖h‖]
      rw [Real.norm_eq_abs]
      have h1 : MD * ‖h‖ ≤ c := by
        have := (lt_div_iff₀ (by linarith : (0 : ℝ) < MD + 1)).mp hh
        nlinarith [norm_nonneg h]
      nlinarith [norm_nonneg h]
    -- Derivative of cutoff sum `∑_j ψ((Vx)_j / σ_j)`:
    have hsum : HasFDerivAt (fun x : Fin m → ℝ => ∑ j : Fin d, cutoffPsi L (V.mulVec x j / σ j))
        (∑ j : Fin d, (cutoffPsi' L (V.mulVec e j / σ j) / σ j) • dotCLM (fun i => V j i)) e := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hlin : HasFDerivAt (fun x : Fin m → ℝ => V.mulVec x j / σ j)
          ((σ j)⁻¹ • dotCLM (fun i => V j i)) e := by
        have heq : (fun x : Fin m → ℝ => V.mulVec x j / σ j) =
            fun x => ((σ j)⁻¹ • dotCLM (fun i => V j i)) x := by
          ext x; simp [dotCLM, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]
        rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
      have hcomp := (hasDerivAt_cutoffPsi hL (V.mulVec e j / σ j)).comp_hasFDerivAt e hlin
      exact hcomp.congr_fderiv (by
        ext v
        simp only [smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring)
    refine (hquad.fun_add hsum).congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, dotCLM_apply, liftGrad, add_dotProduct]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- 4. `HasFDerivAt` for `liftGrad`:
  have hhess : ∀ e, HasFDerivAt (liftGrad V D L σ) (mulVecCLM (liftHess V D L σ e)) e := by
    intro e
    have hD_lin : HasFDerivAt (fun x : Fin m → ℝ => D.mulVec x) (mulVecCLM D) e :=
      ContinuousLinearMap.hasFDerivAt (mulVecCLM D)
    have hpsi_der : HasFDerivAt
        (fun x : Fin m → ℝ => Vᵀ.mulVec (fun j => cutoffPsi' L (V.mulVec x j / σ j) / σ j))
        (mulVecCLM (Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V)) e := by
      have hcomp_coord : HasFDerivAt (fun x : Fin m → ℝ => fun j : Fin d => cutoffPsi' L (V.mulVec x j / σ j) / σ j)
          (mulVecCLM (Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V)) e := by
        have hpi : HasFDerivAt (fun x : Fin m → ℝ => fun j : Fin d => cutoffPsi' L (V.mulVec x j / σ j) / σ j)
            (ContinuousLinearMap.pi fun j =>
              ((cutoffPsi'' L (V.mulVec e j / σ j) / σ j) • ((σ j)⁻¹ • dotCLM (fun i => V j i)))) e := by
          refine hasFDerivAt_pi.mpr fun j => ?_
          have hlin : HasFDerivAt (fun x : Fin m → ℝ => V.mulVec x j / σ j)
              ((σ j)⁻¹ • dotCLM (fun i => V j i)) e := by
            have heq : (fun x : Fin m → ℝ => V.mulVec x j / σ j) =
                fun x => ((σ j)⁻¹ • dotCLM (fun i => V j i)) x := by
              ext x; simp [dotCLM, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]
            rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
          exact ((hasDerivAt_cutoffPsi' hL (V.mulVec e j / σ j)).div_const (σ j)).comp_hasFDerivAt e hlin
        refine hpi.congr_fderiv ?_
        ext v j
        simp only [ContinuousLinearMap.pi_apply, smul_apply, smul_eq_mul, mulVecCLM_apply, dotCLM_apply]
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        unfold Matrix.mulVec dotProduct
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : σ j ≠ 0 := (hσ j).ne'
        field_simp
      have hVt : HasFDerivAt (fun w : Fin d → ℝ => Vᵀ.mulVec w) (mulVecCLM Vᵀ)
          (fun j => cutoffPsi' L (V.mulVec e j / σ j) / σ j) :=
        ContinuousLinearMap.hasFDerivAt (mulVecCLM Vᵀ)
      exact (hVt.comp e hcomp_coord).congr_fderiv (show (mulVecCLM Vᵀ).comp
          (mulVecCLM ((Matrix.diagonal fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V)) =
          mulVecCLM (Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V) by
        ext v i
        simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, Matrix.mulVec_mulVec]
        rw [Matrix.mul_assoc])
    refine (hD_lin.fun_add hpsi_der).congr_fderiv ?_
    ext v i
    simp only [add_apply, mulVecCLM_apply, liftHess, Matrix.add_mulVec, Pi.add_apply]
  -- 5. Continuity of `liftHess`:
  have hhess_cont : Continuous (liftHess V D L σ) := by
    unfold liftHess
    refine continuous_const.add ((continuous_const.matrix_mul ?_).matrix_mul continuous_const)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hVi : Continuous (fun e : Fin m → ℝ => V.mulVec e i / σ i) := by
        unfold Matrix.mulVec dotProduct
        exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).div_const (σ i)
      exact ((continuous_cutoffPsi'' hL).comp hVi).div_const ((σ i) ^ 2)
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const
  -- 6. Symmetry of `liftHess`:
  have hhess_herm : ∀ e, (liftHess V D L σ e).IsHermitian := fun e => by
    unfold liftHess
    refine hD.isHermitian.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  -- 7. Spectral bounds `m₀ I ⪯ liftHess e ⪯ M₀ I`:
  have hspec : ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧
      ∀ e v : Fin m → ℝ,
        m₀ * dotProduct v v ≤ dotProduct v ((liftHess V D L σ e).mulVec v) ∧
        dotProduct v ((liftHess V D L σ e).mulVec v) ≤ M₀ * dotProduct v v := by
    -- Lower bound `m₀ > 0` from compactness of unit Euclidean sphere `{v | dotProduct v v = 1}`!
    have hm₀_ex : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ v : Fin m → ℝ, m₀ * dotProduct v v ≤ dotProduct v (D.mulVec v) := by
      by_cases hm0 : m = 0
      · subst hm0; refine ⟨1, zero_lt_one, fun v => ?_⟩
        have hv : v = 0 := funext fun i => i.elim0; subst hv; simp
      let Sph : Set (Fin m → ℝ) := {v | dotProduct v v = 1}
      have hSph_cl : IsClosed Sph := isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)) continuous_const
      have hSph_bd : Sph ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := fun v hv i _ => by
        have hle : (v i) ^ 2 ≤ dotProduct v v := by
          unfold dotProduct; simpa [sq] using
            Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
        rw [hv] at hle
        exact abs_le.mp (by nlinarith [sq_abs (v i), abs_nonneg (v i)])
      have hSph_comp : IsCompact Sph := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hSph_cl hSph_bd
      have hSph_ne : Sph.Nonempty := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hm0⟩ 1, by simp [Sph, dotProduct, Pi.single_apply]⟩
      have hq_cont : Continuous (fun v : Fin m → ℝ => dotProduct v (D.mulVec v)) := by
        unfold dotProduct Matrix.mulVec
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
      obtain ⟨v0, hv0_mem, hv0_min⟩ := hSph_comp.exists_isMinOn hSph_ne hq_cont.continuousOn
      have hv0_ne : v0 ≠ 0 := by intro h0; rw [h0] at hv0_mem; simp [Sph] at hv0_mem
      have hm₀_pos : 0 < dotProduct v0 (D.mulVec v0) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hv0_ne
      refine ⟨dotProduct v0 (D.mulVec v0), hm₀_pos, fun v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      have hvv_pos : 0 < dotProduct v v := by
        have hne_i : ∃ i, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
        rcases hne_i with ⟨i, hi⟩
        have h1 : 0 < v i * v i := mul_self_pos.mpr hi
        have h2 : v i * v i ≤ dotProduct v v :=
          Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
        linarith
      let w : Fin m → ℝ := (Real.sqrt (dotProduct v v))⁻¹ • v
      have hw_mem : w ∈ Sph := by
        dsimp only [Sph, w]; rw [Set.mem_ofPred_eq]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hvv_pos.le, inv_mul_cancel₀ hvv_pos.ne']
      have hmin : dotProduct v0 (D.mulVec v0) ≤ dotProduct w (D.mulVec w) := hv0_min hw_mem
      have hw_val : dotProduct w (D.mulVec w) = (dotProduct v v)⁻¹ * dotProduct v (D.mulVec v) := by
        dsimp only [w]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hvv_pos.le]
      rw [hw_val] at hmin
      have := mul_le_mul_of_nonneg_right hmin hvv_pos.le
      rwa [mul_comm ((dotProduct v v)⁻¹), mul_assoc, inv_mul_cancel₀ hvv_pos.ne', mul_one] at this
    obtain ⟨m₀, hm₀_pos, hm₀⟩ := hm₀_ex
    -- Upper bound `M₀` from Frobenius norm of `D` + `L^4 * ∑ σ_j^{-2} ∑ V_{ji}^2`!
    let MD : ℝ := ∑ i : Fin m, ∑ j : Fin m, |D i j|
    let MV : ℝ := L ^ 4 * ∑ j : Fin d, (σ j)⁻¹ ^ 2 * ∑ i : Fin m, (V j i) ^ 2
    let M₀ : ℝ := max m₀ (MD + MV)
    refine ⟨m₀, M₀, hm₀_pos, le_max_left _ _, fun e v => ⟨?_, ?_⟩⟩
    · unfold liftHess
      rw [Matrix.add_mulVec, dotProduct_add]
      have hpsi_nn : 0 ≤ dotProduct v ((Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V).mulVec v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_nonneg fun j _ => by
          have h1 := (cutoffPsi''_bounds (by linarith : 0 ≤ L) (z := V.mulVec e j / σ j)).1
          nlinarith [sq_nonneg (V.mulVec v j), div_nonneg h1 (sq_nonneg (σ j))]
      linarith [hm₀ v]
    · unfold liftHess
      rw [Matrix.add_mulVec, dotProduct_add]
      have hD_le : dotProduct v (D.mulVec v) ≤ MD * dotProduct v v := by
        unfold dotProduct Matrix.mulVec
        calc ∑ i : Fin m, v i * ∑ j : Fin m, D i j * v j
            ≤ ∑ i : Fin m, ∑ j : Fin m, |D i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 : v i * (D i j * v j) ≤ |D i j| * (|v i| * |v j|) := by
                calc v i * (D i j * v j) ≤ |v i * (D i j * v j)| := le_abs_self _
                  _ = |D i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
              have h2 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
                nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, |D i j| * ∑ k : Fin m, v k * v k := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hi : v i ^ 2 ≤ ∑ k : Fin m, v k * v k := by
                simpa [sq] using Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
              have hj : v j ^ 2 ≤ ∑ k : Fin m, v k * v k := by
                simpa [sq] using Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
              linarith
          _ = MD * ∑ k : Fin m, v k * v k := by dsimp only [MD]; simp_rw [← Finset.sum_mul]
      have hV_le : dotProduct v ((Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V).mulVec v) ≤
          MV * dotProduct v v := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        calc ∑ j : Fin d, V.mulVec v j * ((cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V.mulVec v j)
            ≤ ∑ j : Fin d, (L ^ 4 * (σ j)⁻¹ ^ 2) * ((∑ i : Fin m, (V j i) ^ 2) * ∑ i : Fin m, v i * v i) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hcs : (V.mulVec v j) ^ 2 ≤ (∑ i : Fin m, (V j i) ^ 2) * (∑ i : Fin m, v i * v i) := by
                have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m => V j i) v
                simpa [Matrix.mulVec, dotProduct, sq] using h
              have hpsi := (cutoffPsi''_bounds (by linarith : 0 ≤ L) (z := V.mulVec e j / σ j)).2
              have hcoef : cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2 ≤ L ^ 4 * (σ j)⁻¹ ^ 2 := by
                rw [div_eq_mul_inv, ← inv_pow]; exact mul_le_mul_of_nonneg_right hpsi (sq_nonneg _)
              have hrew : V.mulVec v j * ((cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * V.mulVec v j) =
                  (cutoffPsi'' L (V.mulVec e j / σ j) / (σ j) ^ 2) * (V.mulVec v j) ^ 2 := by ring
              rw [hrew]
              exact mul_le_mul hcoef hcs (sq_nonneg _) (by positivity)
          _ = MV * ∑ i : Fin m, v i * v i := by
              dsimp only [MV]
              rw [Finset.mul_sum (s := Finset.univ) (a := L ^ 4), Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
      have hvv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hM_ge : MD + MV ≤ M₀ := le_max_right _ _
      nlinarith
  exact ⟨heven, hhalf, hgrad, hhess, hhess_cont, hhess_herm, hspec⟩

/-! ### Part 3B: Stationary & Single-Input Lifts (`eq:second`, `eq:curv`, `eq:liftcost`, `eq:weak`, `eq:one`) -/

/-- Cauchy–Schwarz for any symmetric PSD matrix `A`: `(uᵀ A v)^2 ≤ (uᵀ A u)(vᵀ A v)`. -/
lemma psd_cauchy_schwarz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (u v : Fin n → ℝ) :
    (dotProduct u (A.mulVec v)) ^ 2 ≤ dotProduct u (A.mulVec u) * dotProduct v (A.mulVec v) := by
  have hAtr : Aᵀ = A := by rw [← real_conjTranspose_eq_transpose, hA.isHermitian.eq]
  have hsym : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAtr, dotProduct_comm]
  have hq : ∀ r : ℝ, 0 ≤ dotProduct u (A.mulVec u) + 2 * r * dotProduct u (A.mulVec v) +
      r ^ 2 * dotProduct v (A.mulVec v) := fun r => by
    have hnn : 0 ≤ dotProduct (u + r • v) (A.mulVec (u + r • v)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (u + r • v)
    have hexp : dotProduct (u + r • v) (A.mulVec (u + r • v)) =
        dotProduct u (A.mulVec u) + 2 * r * dotProduct u (A.mulVec v) +
          r ^ 2 * dotProduct v (A.mulVec v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsym]
      simp only [smul_eq_mul]; ring
    linarith
  set a := dotProduct v (A.mulVec v)
  set b := dotProduct u (A.mulVec v)
  set c := dotProduct u (A.mulVec u)
  have ha_nn : 0 ≤ a := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have h := hq (-c / (2 * b) - 1 / (2 * b))
      have h1 : 2 * (-c / (2 * b) - 1 / (2 * b)) * b = -(c + 1) := by field_simp; ring
      rw [ha0, mul_zero, add_zero] at h
      linarith
    rw [hb0, ha0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have h := hq (-b / a)
    have hmul := mul_nonneg h ha_pos.le
    have hrew : (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) * a = c * a - b ^ 2 := by field_simp; ring
    rw [hrew] at hmul; linarith

/-- Dual Cauchy–Schwarz for `A.PosDef`: `|g ⬝ᵥ d| ≤ √(gᵀ A⁻¹ g) * √(dᵀ A d)`. -/
lemma spd_inv_cauchy_schwarz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (g d : Fin n → ℝ) :
    |dotProduct g d| ≤
      Real.sqrt (dotProduct g (A⁻¹.mulVec g)) * Real.sqrt (dotProduct d (A.mulVec d)) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hcs := psd_cauchy_schwarz hA.posSemidef (A⁻¹.mulVec g) d
  have h1 : dotProduct (A⁻¹.mulVec g) (A.mulVec d) = dotProduct g d := by
    have hAtr : Aᵀ = A := by rw [← real_conjTranspose_eq_transpose, hA.isHermitian.eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAtr, Matrix.mulVec_mulVec,
      hAinv, Matrix.one_mulVec]
  have h2 : dotProduct (A⁻¹.mulVec g) (A.mulVec (A⁻¹.mulVec g)) = dotProduct g (A⁻¹.mulVec g) := by
    rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec, dotProduct_comm]
  rw [h1, h2] at hcs
  have hnn1 : 0 ≤ dotProduct g (A⁻¹.mulVec g) := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg g
  have hnn2 : 0 ≤ dotProduct d (A.mulVec d) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg d
  have hsq := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hnn1] at hsq

/-- `HasLocalMetricGrad` from `HasFDerivAt` and a dual metric bound on the gradient. -/
lemma hasLocalMetricGrad_of_fderiv {n : ℕ}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_lower : ∀ x v : Fin n → ℝ, m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v))
    {h G : (Fin n → ℝ) → ℝ} {gh : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh_deriv : ∀ y, HasFDerivAt h (dotCLM (gh y)) y)
    (hG_bound : ∀ y, Real.sqrt (dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y))) ≤ G y) :
    HasLocalMetricGrad HF h G := by
  intro y ε hε
  have hpd : (HF y).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHF_herm y, fun v hv => by
    have hvv : 0 < dotProduct v v := by
      have hex : ∃ i, v i ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
      rcases hex with ⟨i, hi⟩
      have h1 : 0 < v i * v i := mul_self_pos.mpr hi
      have h2 : v i * v i ≤ dotProduct v v :=
        Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
      linarith
    have h1 := hHF_lower y v
    have h2 : 0 < m₀ * dotProduct v v := mul_pos hm₀ hvv
    simp only [star_trivial]; linarith⟩
  have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hh_deriv y))
    (mul_pos hε (Real.sqrt_pos.mpr hm₀))
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ, hδ, hδ_b⟩ := hlo
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hrem := hδ_b (by rwa [dist_eq_norm])
  rw [Real.norm_eq_abs, dotCLM_apply] at hrem
  have hlin := (spd_inv_cauchy_schwarz hpd (gh y) (z - y)).trans
    (mul_le_mul_of_nonneg_right (hG_bound y) (Real.sqrt_nonneg _))
  have hnorm_le : Real.sqrt m₀ * ‖z - y‖ ≤ Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
    have hdot_ge : ‖z - y‖ ^ 2 ≤ dotProduct (z - y) (z - y) := by
      by_cases hn0 : n = 0
      · subst hn0; have : z - y = 0 := funext fun i => i.elim0; rw [this]; simp
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin n => |(z - y) i|)
        have hle1 : ‖z - y‖ ≤ |(z - y) i₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
          rw [Real.norm_eq_abs, ← hi₀]; exact Finset.le_sup' (fun j : Fin n => |(z - y) j|) (Finset.mem_univ i)
        have hsq : ‖z - y‖ ^ 2 ≤ ((z - y) i₀) ^ 2 := by
          rw [← sq_abs ((z - y) i₀)]; exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
        exact hsq.trans (by
          unfold dotProduct; rw [sq]
          exact Finset.single_le_sum (f := fun j => (z - y) j * (z - y) j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i₀))
    have h1 : (Real.sqrt m₀ * ‖z - y‖) ^ 2 ≤ dotProduct (z - y) ((HF y).mulVec (z - y)) := by
      rw [mul_pow, Real.sq_sqrt hm₀.le]
      exact (mul_le_mul_of_nonneg_left hdot_ge hm₀.le).trans (hHF_lower y (z - y))
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h2
  have htri : |h z - h y| ≤ |h z - h y - dotProduct (gh y) (z - y)| + |dotProduct (gh y) (z - y)| := by
    have := abs_add_le (h z - h y - dotProduct (gh y) (z - y)) (dotProduct (gh y) (z - y))
    rwa [sub_add_cancel] at this
  have hrem2 : ε * Real.sqrt m₀ * ‖z - y‖ ≤ ε * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm_le hε.le
  linarith

/-- Chain rule for `HasLocalMetricGrad` under a 1D locally Lipschitz outer function `φ`. -/
lemma hasLocalMetricGrad_comp_1d {n : ℕ}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hHF_upper : ∀ x v : Fin n → ℝ, dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {u Gu : (Fin n → ℝ) → ℝ} (hu : HasLocalMetricGrad HF u Gu) (hGu_nn : ∀ y, 0 ≤ Gu y)
    {φ S : ℝ → ℝ} (hS_nn : ∀ x, 0 ≤ S x)
    (hφ_lip : ∀ x₀ : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ → |φ x - φ x₀| ≤ (S x₀ + ε) * |x - x₀|) :
    HasLocalMetricGrad HF (fun y => φ (u y)) (fun y => S (u y) * Gu y) := by
  have hu_cont : Continuous u := continuous_of_hasLocalMetricGrad hM₀ hHF_upper hu
  intro y ε hε
  let ε₁ : ℝ := min 1 (ε / (3 * (S (u y) + Gu y + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hε (by linarith [hS_nn (u y), hGu_nn y]))
  obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := hφ_lip (u y) ε₁ hε₁_pos
  obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := hu y ε₁ hε₁_pos
  obtain ⟨δ₃, hδ₃, hδ₃_b⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := y)) δ₁ hδ₁
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun z hz => ?_⟩
  have hz2 : ‖z - y‖ < δ₂ := hz.trans_le (min_le_left _ _)
  have hz3 : dist z y < δ₃ := by rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _)
  have huz : |u z - u y| < δ₁ := by simpa [Real.dist_eq] using hδ₃_b hz3
  have h1 := hδ₁_b (u z) huz
  have h2 := hδ₂_b z hz2
  have hprod_le : (S (u y) + ε₁) * (Gu y + ε₁) ≤ S (u y) * Gu y + ε := by
    have hle1 : ε₁ ≤ 1 := min_le_left _ _
    have hle2 : ε₁ ≤ ε / (3 * (S (u y) + Gu y + 1)) := min_le_right _ _
    have hden : 0 < 3 * (S (u y) + Gu y + 1) := by linarith [hS_nn (u y), hGu_nn y]
    have hmul : ε₁ * (S (u y) + Gu y + 1) ≤ ε / 3 := by
      have := (le_div_iff₀ hden).mp hle2
      linarith
    have hsq : ε₁ ^ 2 ≤ ε₁ := by nlinarith
    nlinarith [hS_nn (u y), hGu_nn y]
  calc |φ (u z) - φ (u y)| ≤ (S (u y) + ε₁) * |u z - u y| := h1
    _ ≤ (S (u y) + ε₁) * ((Gu y + ε₁) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith [hS_nn (u y)])
    _ = ((S (u y) + ε₁) * (Gu y + ε₁)) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by ring
    _ ≤ (S (u y) * Gu y + ε) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)

/-- Integral of an odd function against an even density vanishes on `Fin s → ℝ`. -/
lemma odd_integral_mul_even_eq_zero {s : ℕ} {h ρ : (Fin s → ℝ) → ℝ}
    (hh_odd : ∀ y, h (-y) = -h y) (hρ_even : ∀ y, ρ (-y) = ρ y) :
    ∫ y : Fin s → ℝ, h y * ρ y = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self (fun y : Fin s → ℝ => h y * ρ y) volume
  have hflip : ∫ y : Fin s → ℝ, h (-y) * ρ (-y) = -(∫ y : Fin s → ℝ, h y * ρ y) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hh_odd y, hρ_even y]; ring)
  linarith

/-- Exact derivative of `cutoffChi L` on `(1/2, cutoffThresh L)` is `2 √(χ(t)) (2 + √(χ(t)))^2`,
giving the continuous local Lipschitz bound `S(x) = 2 √(χ(|x|)) (2 + √(χ(|x|)))^2` for `cutoffChiOdd L`! -/
lemma cutoffChiOdd_local_lip {L : ℝ} (hL : 1 ≤ L) :
    let S : ℝ → ℝ := fun x => 2 * Real.sqrt (cutoffChi L |x|) * (2 + Real.sqrt (cutoffChi L |x|)) ^ 2
    Continuous S ∧ (∀ x, 0 ≤ S x) ∧
    ∀ x₀ : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      |cutoffChiOdd L x - cutoffChiOdd L x₀| ≤ (S x₀ + ε) * |x - x₀| := by
  intro S
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hS_cont : Continuous S := by
    dsimp only [S]
    have hc : Continuous (fun x : ℝ => Real.sqrt (cutoffChi L |x|)) :=
      Real.continuous_sqrt.comp ((continuous_cutoffChi hL).comp continuous_abs)
    exact (continuous_const.mul hc).mul ((continuous_const.add hc).pow 2)
  have hS_nn : ∀ x, 0 ≤ S x := fun x => by dsimp only [S]; positivity
  -- On `[0, ∞)`, `cutoffChi L` satisfies `0 ≤ χ(b) - χ(a) ≤ S(b) * (b - a)` for all `0 ≤ a ≤ b`!
  have hchi_lip_pos : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      cutoffChi L b - cutoffChi L a ≤ S b * (b - a) := by
    intro a b ha hab
    set tL := cutoffThresh L
    have htL_gt : (1 / 2 : ℝ) < tL := by
      dsimp only [tL, cutoffThresh]
      have h1 : 1 / (L + 2) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      linarith
    have htL_lt1 : tL < 1 := by
      dsimp only [tL, cutoffThresh]
      have h1 : (0 : ℝ) < 1 / (L + 2) := by positivity
      linarith
    set a' := max a (1 / 2)
    set b' := min b tL
    by_cases hord : b' ≤ a'
    · -- Either `b = a`, `b ≤ 1/2` (both `0`), or `tL ≤ a` (both `L^2`)!
      have heq : cutoffChi L b = cutoffChi L a := by
        have hcase : b = a ∨ b ≤ 1 / 2 ∨ tL ≤ a := by
          dsimp only [a', b'] at hord
          rcases le_max_iff.mp hord with h1 | h1
          · rcases min_le_iff.mp h1 with h2 | h2
            · left; exact le_antisymm h2 hab
            · right; right; exact h2
          · rcases min_le_iff.mp h1 with h2 | h2
            · right; left; exact h2
            · linarith
        rcases hcase with rfl | hb12 | hatL
        · rfl
        · rw [cutoffChi_eq_zero_of_le_half hL0 hb12, cutoffChi_eq_zero_of_le_half hL0 (hab.trans hb12)]
        · rw [cutoffChi_eq_sqL_of_ge_thresh hL hatL, cutoffChi_eq_sqL_of_ge_thresh hL (hatL.trans hab)]
      rw [heq, sub_self]; exact mul_nonneg (hS_nn b) (by linarith)
    · push Not at hord
      -- `1/2 ≤ a' < b' ≤ tL < 1`, and `χ(a) = χ(a')`, `χ(b) = χ(b')`!
      have ha_eq : cutoffChi L a = cutoffChi L a' := by
        by_cases ha12 : a ≤ 1 / 2
        · have : a' = 1 / 2 := max_eq_right ha12
          rw [this, cutoffChi_eq_zero_of_le_half hL0 ha12, cutoffChi_eq_zero_of_le_half hL0 le_rfl]
        · dsimp only [a']; rw [max_eq_left (le_of_not_ge ha12)]
      have hb_eq : cutoffChi L b = cutoffChi L b' := by
        by_cases hbt : tL ≤ b
        · have : b' = tL := min_eq_right hbt
          rw [this, cutoffChi_eq_sqL_of_ge_thresh hL hbt, cutoffChi_eq_sqL_of_ge_thresh hL le_rfl]
        · dsimp only [b']; rw [min_eq_left (le_of_not_ge hbt)]
      rw [ha_eq, hb_eq]
      -- On `[a', b'] ⊆ [1/2, tL]`, `χ(t) = ((2t - 1) / (1 - t))^2` has exact derivative `S(t)`!
      have hderiv_on : ∀ t ∈ Set.Icc a' b',
          HasDerivAt (fun r : ℝ => ((2 * r - 1) / (1 - r)) ^ 2) (S t) t := by
        intro t ht
        have ht12 : (1 / 2 : ℝ) ≤ t := (le_max_right a (1 / 2)).trans ht.1
        have httL : t ≤ tL := ht.2.trans (min_le_right b tL)
        have h1t : 0 < 1 - t := by linarith
        have hq_nn : 0 ≤ (2 * t - 1) / (1 - t) := div_nonneg (by linarith) h1t.le
        have hq_der : HasDerivAt (fun r : ℝ => (2 * r - 1) / (1 - r)) (1 / (1 - t) ^ 2) t := by
          have hnum : HasDerivAt (fun r : ℝ => 2 * r - 1) 2 t := by
            simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
          have hden : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
          exact (hnum.div hden h1t.ne').congr_deriv (by field_simp; ring)
        have hsq_der := hq_der.pow 2
        have hchi_t : cutoffChi L |t| = ((2 * t - 1) / (1 - t)) ^ 2 := by
          rw [abs_of_nonneg (by linarith), cutoffChi_eq_sq_of_le_thresh hL httL,
            cutoffQ_eq_of_ge_half ht12]
        have hsqrt_t : Real.sqrt (cutoffChi L |t|) = (2 * t - 1) / (1 - t) := by
          rw [hchi_t, Real.sqrt_sq hq_nn]
        have hS_val : S t = 2 * ((2 * t - 1) / (1 - t)) * (1 / (1 - t) ^ 2) := by
          dsimp only [S]; rw [hsqrt_t]
          have h1 : 2 + (2 * t - 1) / (1 - t) = 1 / (1 - t) := by field_simp [h1t.ne']; ring
          rw [h1]; field_simp [h1t.ne']
        exact hsq_der.congr_deriv (by rw [hS_val]; ring)
      have heq_on : ∀ t ∈ Set.Icc a' b', cutoffChi L t = ((2 * t - 1) / (1 - t)) ^ 2 := fun t ht => by
        rw [cutoffChi_eq_sq_of_le_thresh hL (ht.2.trans (min_le_right b tL)),
          cutoffQ_eq_of_ge_half ((le_max_right a (1 / 2)).trans ht.1)]
      have hmvt := exists_hasDerivAt_eq_slope (fun r : ℝ => ((2 * r - 1) / (1 - r)) ^ 2) S hord
        (fun t ht => (hderiv_on t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv_on t ⟨ht.1.le, ht.2.le⟩)
      obtain ⟨c, hc, hslope⟩ := hmvt
      have hdiff : cutoffChi L b' - cutoffChi L a' = S c * (b' - a') := by
        rw [heq_on b' ⟨hord.le, le_rfl⟩, heq_on a' ⟨le_rfl, hord.le⟩]
        exact ((eq_div_iff (by linarith : b' - a' ≠ 0)).mp hslope).symm
      have hSc_le : S c ≤ S b := by
        dsimp only [S]
        have hc_le_b : |c| ≤ |b| := by
          have hc0 : 0 ≤ c := by linarith [le_max_right a (1 / 2), hc.1]
          have hcb : c ≤ b := hc.2.le.trans (min_le_left b tL)
          rw [abs_of_nonneg hc0, abs_of_nonneg (ha.trans hab)]; exact hcb
        have hch : Real.sqrt (cutoffChi L |c|) ≤ Real.sqrt (cutoffChi L |b|) :=
          Real.sqrt_le_sqrt (cutoffChi_mono hL hc_le_b)
        have hnn1 := Real.sqrt_nonneg (cutoffChi L |c|)
        have hnn2 := Real.sqrt_nonneg (cutoffChi L |b|)
        have hsq : (2 + Real.sqrt (cutoffChi L |c|)) ^ 2 ≤ (2 + Real.sqrt (cutoffChi L |b|)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hch (by norm_num)) hsq (by positivity) (by positivity)
      have hlen : b' - a' ≤ b - a := by
        have h1 : b' ≤ b := min_le_left _ _
        have h2 : a ≤ a' := le_max_left _ _
        linarith
      rw [hdiff]
      exact (mul_le_mul_of_nonneg_right hSc_le (by linarith)).trans
        (mul_le_mul_of_nonneg_left hlen (hS_nn b))
  -- Now prove the local Lipschitz condition at ANY `x₀ ∈ ℝ`!
  refine ⟨hS_cont, hS_nn, fun x₀ ε hε => ?_⟩
  by_cases hx0 : |x₀| < 1 / 2
  · refine ⟨1 / 2 - |x₀|, by linarith, fun x hx => ?_⟩
    have hx_lt : |x| < 1 / 2 := by
      have : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
      linarith
    have h0a : cutoffChiOdd L x = 0 := by
      unfold cutoffChiOdd; split_ifs with h
      · exact cutoffChi_eq_zero_of_le_half hL0 (by have h1 := hx_lt; rw [abs_of_nonneg h] at h1; linarith)
      · rw [cutoffChi_eq_zero_of_le_half hL0 (by have h1 := hx_lt; rw [abs_of_neg (not_le.mp h)] at h1; linarith), neg_zero]
    have h0b : cutoffChiOdd L x₀ = 0 := by
      unfold cutoffChiOdd; split_ifs with h
      · exact cutoffChi_eq_zero_of_le_half hL0 (by have h1 := hx0; rw [abs_of_nonneg h] at h1; linarith)
      · rw [cutoffChi_eq_zero_of_le_half hL0 (by have h1 := hx0; rw [abs_of_neg (not_le.mp h)] at h1; linarith), neg_zero]
    rw [h0a, h0b, sub_self, abs_zero]
    exact mul_nonneg (by linarith [hS_nn x₀]) (abs_nonneg _)
  · push Not at hx0
    -- `|x₀| ≥ 1/2`: take `δ ≤ 1/4` small enough that `S (|x₀| + δ) ≤ S x₀ + ε`!
    have hS_even : S |x₀| = S x₀ := by dsimp only [S]; rw [abs_abs]
    obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.continuousAt_iff.mp (hS_cont.continuousAt (x := |x₀|)) ε hε
    refine ⟨min (1 / 4) δ₁, lt_min (by norm_num) hδ₁, fun x hx => ?_⟩
    have hdx1 : |x - x₀| < 1 / 4 := hx.trans_le (min_le_left _ _)
    have hdx2 : |x - x₀| < δ₁ := hx.trans_le (min_le_right _ _)
    -- `x` and `x₀` have the SAME strict sign, so `|cutoffChiOdd x - cutoffChiOdd x₀| = abs (χ |x| - χ |x₀|)`!
    have hsame : |cutoffChiOdd L x - cutoffChiOdd L x₀| = abs (cutoffChi L |x| - cutoffChi L |x₀|) := by
      rcases le_or_gt 0 x₀ with hpos | hneg
      · have hx0_ge : 1 / 2 ≤ x₀ := by rwa [abs_of_nonneg hpos] at hx0
        have hx_pos : 0 ≤ x := by linarith [(abs_lt.mp hdx1).1]
        unfold cutoffChiOdd
        rw [ite_eq_left hx_pos, ite_eq_left hpos, abs_of_nonneg hx_pos, abs_of_nonneg hpos]
      · have hx0_le : x₀ ≤ -(1 / 2) := by rw [abs_of_neg hneg] at hx0; linarith
        have hx_neg : x < 0 := by linarith [(abs_lt.mp hdx1).2]
        unfold cutoffChiOdd
        rw [ite_eq_right (not_le_of_gt hx_neg), ite_eq_right (not_le_of_gt hneg),
          abs_of_neg hx_neg, abs_of_neg hneg]
        rw [show -cutoffChi L (-x) - -cutoffChi L (-x₀) = -(cutoffChi L (-x) - cutoffChi L (-x₀)) by ring, abs_neg]
    rw [hsame]
    have hbound_max : S (max |x| |x₀|) ≤ S x₀ + ε := by
      have hdist : dist (max |x| |x₀|) |x₀| < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [le_max_right |x| |x₀|])]
        have hsub : max |x| |x₀| - |x₀| ≤ |x - x₀| := by
          rcases le_total |x| |x₀| with hle | hle
          · rw [max_eq_right hle, sub_self]; exact abs_nonneg _
          · rw [max_eq_left hle]; exact abs_sub_abs_le_abs_sub x x₀
        linarith
      have hS_close := hδ₁_b hdist
      rw [Real.dist_eq, hS_even] at hS_close
      linarith [(abs_lt.mp hS_close).2]
    rcases le_total |x| |x₀| with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hle))]
      have h1 := hchi_lip_pos (abs_nonneg x) hle
      have hmax : S |x₀| ≤ S x₀ + ε := by rw [hS_even]; linarith
      have habs : |x₀| - |x| ≤ |x - x₀| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub x₀ x
      calc cutoffChi L |x₀| - cutoffChi L |x| ≤ S |x₀| * (|x₀| - |x|) := h1
        _ ≤ (S x₀ + ε) * |x - x₀| := mul_le_mul hmax habs (by linarith) (by linarith [hS_nn x₀])
    · rw [abs_of_nonneg (sub_nonneg.mpr (cutoffChi_mono hL hle))]
      have h1 := hchi_lip_pos (abs_nonneg x₀) hle
      have hmax : S |x| ≤ S x₀ + ε := by rwa [max_eq_left hle] at hbound_max
      have habs : |x| - |x₀| ≤ |x - x₀| := abs_sub_abs_le_abs_sub x x₀
      calc cutoffChi L |x| - cutoffChi L |x₀| ≤ S |x| * (|x| - |x₀|) := h1
        _ ≤ (S x₀ + ε) * |x - x₀| := mul_le_mul hmax habs (by linarith) (by linarith [hS_nn x₀])

/-- Change of variables `∫ y : Fin s → ℝ, g (y / 2) = 2 ^ s * ∫ w : Fin s → ℝ, g w`. -/
lemma integral_comp_div_two_pi {s : ℕ} (g : (Fin s → ℝ) → ℝ) :
    ∫ y : Fin s → ℝ, g (y / 2) = (2 : ℝ) ^ s * ∫ w : Fin s → ℝ, g w := by
  induction s with
  | zero =>
    have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => funext fun i => i.elim0
    have heq : (fun y : Fin 0 → ℝ => g (y / 2)) = fun w => g w := by
      funext y; rw [huniq (y / 2), huniq y]
    rw [heq, pow_zero, one_mul]
  | succ s ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) (0 : Fin (s + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) 0
    have hdiv_cons : ∀ (a : ℝ) (y' : Fin s → ℝ),
        (Fin.cons (α := fun _ => ℝ) a y') / 2 = Fin.cons (a / 2) (y' / 2) := fun a y' => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hL : ∫ y : Fin (s + 1) → ℝ, g (y / 2) =
        ∫ p : ℝ × (Fin s → ℝ), g (Fin.cons (p.1 / 2) (p.2 / 2)) := by
      have h1 := (hmp.symm.integral_comp' (g := fun y => g (y / 2))).symm
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨a, y'⟩ => ?_)
      have he : e.symm (a, y') = Fin.cons (α := fun _ => ℝ) a y' := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      dsimp only; rw [he, hdiv_cons]
    have hR : ∫ w : Fin (s + 1) → ℝ, g w =
        ∫ p : ℝ × (Fin s → ℝ), g (Fin.cons p.1 p.2) := by
      have h1 := (hmp.symm.integral_comp' (g := g)).symm
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨a, y'⟩ => ?_)
      have he : e.symm (a, y') = Fin.cons (α := fun _ => ℝ) a y' := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      dsimp only; rw [he]
    by_cases hg_int : Integrable (fun p : ℝ × (Fin s → ℝ) => g (Fin.cons p.1 p.2))
    · have hg_div_int : Integrable (fun p : ℝ × (Fin s → ℝ) => g (Fin.cons (p.1 / 2) (p.2 / 2))) := by
        -- Linear map `p ↦ (p.1 / 2, p.2 / 2)` is an invertible `MeasurableEquiv` scaling volume by `2^(s+1)`!
        have hcomp : ∀ n : ℕ, ∀ f : (Fin n → ℝ) → ℝ, Integrable f → Integrable (fun x : Fin n → ℝ => f (x / 2)) := by
          intro n f hf
          have hf_eq : (fun x : Fin n → ℝ => f (x / 2)) = fun x => f ((2⁻¹ : ℝ) • x) :=
            funext fun x => congrArg f (by ext i; simp [div_eq_inv_mul])
          rw [hf_eq]
          exact hf.comp_smul (by norm_num : (2⁻¹ : ℝ) ≠ 0)
        have hf1 : Integrable g := by
          have heq : (fun p : ℝ × (Fin s → ℝ) => g (Fin.cons p.1 p.2)) = fun p => g (e.symm p) := by
            funext ⟨a, y'⟩; congr 1; ext i; refine Fin.cases rfl (fun j => rfl) i
          rw [heq] at hg_int
          exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hg_int
        have hf2 : Integrable (fun y : Fin (s + 1) → ℝ => g (y / 2)) := hcomp (s + 1) g hf1
        have heq2 : (fun p : ℝ × (Fin s → ℝ) => g (Fin.cons (p.1 / 2) (p.2 / 2))) =
            fun p => g (e.symm p / 2) := by
          funext ⟨a, y'⟩
          have he : e.symm (a, y') = Fin.cons (α := fun _ => ℝ) a y' := by
            ext i; refine Fin.cases rfl (fun j => rfl) i
          rw [he, hdiv_cons]
        rw [heq2]
        exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf2
      rw [hL, hR]
      change ∫ p : ℝ × (Fin s → ℝ), g (Fin.cons (p.1 / 2) (p.2 / 2)) ∂(volume.prod volume) =
        (2 : ℝ) ^ (s + 1) * ∫ p : ℝ × (Fin s → ℝ), g (Fin.cons p.1 p.2) ∂(volume.prod volume)
      rw [MeasureTheory.integral_prod _ hg_div_int, MeasureTheory.integral_prod _ hg_int]
      have hinner : ∀ a : ℝ, ∫ y' : Fin s → ℝ, g (Fin.cons (a / 2) (y' / 2)) =
          (2 : ℝ) ^ s * ∫ y' : Fin s → ℝ, g (Fin.cons (a / 2) y') := fun a => ih (fun y' => g (Fin.cons (a / 2) y'))
      simp_rw [hinner, integral_const_mul]
      rw [MeasureTheory.Measure.integral_comp_div (fun a : ℝ => ∫ y' : Fin s → ℝ, g (Fin.cons a y')) 2]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, pow_succ]
      ring
    · -- Non-integrable case: both Bochner integrals are `0`!
      have hg_not : ¬ Integrable g := by
        intro hg
        apply hg_int
        have heq : (fun p : ℝ × (Fin s → ℝ) => g (Fin.cons p.1 p.2)) = fun p => g (e.symm p) := by
          funext ⟨a, y'⟩; congr 1; ext i; refine Fin.cases rfl (fun j => rfl) i
        rw [heq]
        exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
      have hg2_not : ¬ Integrable (fun y : Fin (s + 1) → ℝ => g (y / 2)) := by
        intro hg2
        apply hg_not
        have hg2_eq : (fun y : Fin (s + 1) → ℝ => g (y / 2)) = fun y => g ((2⁻¹ : ℝ) • y) :=
          funext fun y => congrArg g (by ext i; simp [div_eq_inv_mul])
        rw [hg2_eq] at hg2
        have h2 := hg2.comp_smul (by norm_num : (2 : ℝ) ≠ 0)
        refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only; rw [smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]
      rw [integral_undef hg2_not, integral_undef hg_not, mul_zero]

/-- Section 4.4 (line 905): for `F(y / 2) ≤ F(y) / 2` with Gaussian decay and polynomial growth:
`∫ exp(F/2) * exp(-F) ≤ 2^s * Z` and `∫ F * exp(-F) ≤ (2 s log 2) * Z`! -/
lemma exp_half_and_mean_lift_le {s : ℕ} {F : (Fin s → ℝ) → ℝ}
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (hF_half : ∀ y, F (y / 2) ≤ F y / 2)
    (hF_int : Integrable (fun y => F y * Real.exp (-F y))) :
    let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
    (∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y)) ≤ (2 : ℝ) ^ s * Z ∧
    (∫ y : Fin s → ℝ, F y * Real.exp (-F y)) ≤ (2 * (s : ℝ) * Real.log 2) * Z := by
  intro Z
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hhalf_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F (y / 2))) := by
    have hlin : (fun y : Fin s → ℝ => Real.exp (-F (y / 2))) =
        fun y => (fun w => Real.exp (-F w)) ((2⁻¹ : ℝ) • y) :=
      funext fun y => by rw [show y / 2 = (2⁻¹ : ℝ) • y by ext i; simp [div_eq_inv_mul]]
    rw [hlin]
    exact hZ_int.comp_smul (by norm_num : (2⁻¹ : ℝ) ≠ 0)
  have hpt_exp : ∀ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y) ≤ Real.exp (-F (y / 2)) := fun y => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hF_half y])
  have hexp_int : Integrable (fun y : Fin s → ℝ => Real.exp (F y / 2) * Real.exp (-F y)) :=
    Integrable.mono' hhalf_int
      (by
        have hF_meas : Measurable F := by
          have hlog : F = fun y => -Real.log (Real.exp (-F y)) := by funext y; rw [Real.log_exp]; ring
          rw [hlog]; exact (Real.measurable_log.comp hdecay.1.measurable).neg
        exact ((Real.continuous_exp.measurable.comp (hF_meas.div_const 2)).mul hdecay.1.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        exact hpt_exp y)
  have h1 : (∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y)) ≤ (2 : ℝ) ^ s * Z := by
    calc ∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y)
        ≤ ∫ y : Fin s → ℝ, Real.exp (-F (y / 2)) := integral_mono hexp_int hhalf_int hpt_exp
      _ = (2 : ℝ) ^ s * Z := integral_comp_div_two_pi (fun w => Real.exp (-F w))
  -- Second inequality via `1 + (F/2 - s log 2) ≤ exp(F/2 - s log 2) = 2^{-s} exp(F/2)`!
  have h2 : (∫ y : Fin s → ℝ, F y * Real.exp (-F y)) ≤ (2 * (s : ℝ) * Real.log 2) * Z := by
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hpt_lin : ∀ y : Fin s → ℝ,
        (1 + (F y / 2 - (s : ℝ) * Real.log 2)) * Real.exp (-F y) ≤
          ((2 : ℝ) ^ s)⁻¹ * (Real.exp (F y / 2) * Real.exp (-F y)) := fun y => by
      have hadd := Real.add_one_le_exp (F y / 2 - (s : ℝ) * Real.log 2)
      have hexp_s : Real.exp (F y / 2 - (s : ℝ) * Real.log 2) = ((2 : ℝ) ^ s)⁻¹ * Real.exp (F y / 2) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_inv_mul]
      rw [hexp_s] at hadd
      have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-F y)).le
      linarith
    have hLHS_eq : (fun y : Fin s → ℝ => (1 + (F y / 2 - (s : ℝ) * Real.log 2)) * Real.exp (-F y)) =
        fun y => (1 - (s : ℝ) * Real.log 2) * Real.exp (-F y) + (1 / 2 : ℝ) * (F y * Real.exp (-F y)) := by
      funext y; ring
    have hLHS_int : Integrable (fun y : Fin s → ℝ => (1 + (F y / 2 - (s : ℝ) * Real.log 2)) * Real.exp (-F y)) := by
      rw [hLHS_eq]
      exact (hZ_int.const_mul _).add (hF_int.const_mul _)
    have hmono := integral_mono hLHS_int (hexp_int.const_mul (((2 : ℝ) ^ s)⁻¹)) hpt_lin
    rw [hLHS_eq, integral_add (hZ_int.const_mul _) (hF_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hRHS_le : ((2 : ℝ) ^ s)⁻¹ * (∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y)) ≤ Z := by
      calc ((2 : ℝ) ^ s)⁻¹ * (∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y))
          ≤ ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ s * Z) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2s_pos.le)
        _ = Z := by rw [← mul_assoc, inv_mul_cancel₀ h2s_pos.ne', one_mul]
    have hcomb : (1 - (s : ℝ) * Real.log 2) * Z + (1 / 2 : ℝ) * (∫ y : Fin s → ℝ, F y * Real.exp (-F y)) ≤ Z :=
      hmono.trans hRHS_le
    linarith
  exact ⟨h1, h2⟩

/-- Explicit large-`d` threshold: for `2 ^ 32 ≤ d` and `d^{-1/32} ≤ b`, EVERY `σ_j ≥ 4`! -/
lemma localSigma_ge_four {d : ℕ} (hd : 2 ^ 32 ≤ d) {b : ℝ}
    (hb : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (j : Fin d) :
    4 ≤ localSigma b (lawU ν) j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge : (2 : ℝ) ^ (32 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hu_ge1 : 1 ≤ lawU ν j := by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hu_le3d : lawU ν j ≤ 3 * (d : ℝ) := by
    have hsum := sum_lawU hν
    have hle := Finset.single_le_sum (f := fun i => lawU ν i) (fun i _ => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (i, true)) (hν.1 (i, false)))]) (Finset.mem_univ j)
    linarith
  have hg1 : priceG (lawU ν j) ≤ 32 * (lawU ν j) ^ (1 / 32 : ℝ) := by
    simpa [one_div] using priceG_le_rpow hu_ge1 (α := 1 / 32) (by norm_num) (by norm_num)
  have hg2 : (priceG (lawU ν j)) ^ 2 ≤ 2048 * (d : ℝ) ^ (1 / 16 : ℝ) := by
    have hsq := pow_le_pow_left₀ (priceG_pos hu_ge1).le hg1 2
    rw [mul_pow, ← Real.rpow_natCast ((lawU ν j) ^ (1 / 32 : ℝ)), ← Real.rpow_mul (by linarith)] at hsq
    have h16 : (1 / 32 : ℝ) * (2 : ℕ) = 1 / 16 := by norm_num
    rw [h16] at hsq
    have h3 : (3 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
      have h1 : (3 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast (2 : ℝ) 16, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have h3d : (lawU ν j) ^ (1 / 16 : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 16 : ℝ) := by
      calc (lawU ν j) ^ (1 / 16 : ℝ) ≤ (3 * (d : ℝ)) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hu_le3d (by norm_num)
        _ = (3 : ℝ) ^ (1 / 16 : ℝ) * (d : ℝ) ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hd_pos.le
        _ ≤ 2 * (d : ℝ) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hd_pos.le _)
    nlinarith
  have hd13 : (8192 : ℝ) ≤ (d : ℝ) ^ (13 / 32 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hd_ge (by norm_num : (0 : ℝ) ≤ 13 / 32)
    rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)] at h1
    have h13 : ((32 : ℕ) : ℝ) * (13 / 32 : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [h13, Real.rpow_natCast] at h1
    norm_num at h1; exact h1
  unfold localSigma
  rw [le_div_iff₀ (pow_pos (priceG_pos hu_ge1) 2)]
  have hb_sqrt : (d : ℝ) ^ (15 / 32 : ℝ) ≤ b * Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (d : ℝ) ^ (15 / 32 : ℝ) = (d : ℝ) ^ (-1 / 32 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hd_pos]; norm_num
      _ ≤ b * (d : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd_pos.le _)
  have h15 : (d : ℝ) ^ (15 / 32 : ℝ) = (d : ℝ) ^ (13 / 32 : ℝ) * (d : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hd_pos]; norm_num
  have hd16_nn : 0 ≤ (d : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_nonneg hd_pos.le _
  nlinarith

/-- Helper: `restrictedInv K (c • B) = c⁻¹ • restrictedInv K B` for `c > 0` and `PosDefOn K B`. -/
lemma restrictedInv_smul_pos {m : ℕ} (K : Submodule ℝ (Fin m → ℝ))
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : PosDefOn K B) {c : ℝ} (hc : 0 < c) :
    restrictedInv K (c • B) = c⁻¹ • restrictedInv K B := by
  unfold restrictedInv
  let U := subspaceBasisMat K
  have hM : (Uᵀ * B * U).PosDef := restrictedInv_inner_posDef hB
  have hM_unit : IsUnit (Uᵀ * B * U).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hsmul : Uᵀ * (c • B) * U = c • (Uᵀ * B * U) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hinv_smul : (c • (Uᵀ * B * U))⁻¹ = c⁻¹ • (Uᵀ * B * U)⁻¹ := by
    have hmul : (c⁻¹ • (Uᵀ * B * U)⁻¹) * (c • (Uᵀ * B * U)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        Matrix.nonsing_inv_mul _ hM_unit]
    exact Matrix.inv_eq_left_inv hmul
  change U * (Uᵀ * (c • B) * U)⁻¹ * Uᵀ = c⁻¹ • (U * (Uᵀ * B * U)⁻¹ * Uᵀ)
  rw [hsmul, hinv_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Helper: `extGamma E K u ≤ extObj E K u t` for ANY nonnegative `t : Fin d → ℝ`! -/
lemma extGamma_le_extObj {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    (K : Submodule ℝ (Fin m → ℝ)) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j)
    {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) :
    extGamma E K u ≤ extObj E K u t := by
  have hbdd : BddBelow (extObj E K u '' {t' : Fin d → ℝ | ∀ j, 0 ≤ t' j}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t', ht', rfl⟩
    unfold extObj
    have h1 : 0 ≤ ∑ j : Fin d, t' j := Finset.sum_nonneg fun j _ => ht' j
    have hB : PosDefOn K (extB E u t') := posDefOn_of_posDef K (extB_posDef hd E hu ht')
    obtain ⟨_, hP_psd, _, _, _, _⟩ := restrictedInv_props hB
    have hVPV : (E.V * restrictedInv K (extB E u t') * E.Vᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP_psd.mul_mul_conjTranspose_same E.V
    have h2 : 0 ≤ (Matrix.diagonal (fun j => priceW (u j)) *
        (E.V * restrictedInv K (extB E u t') * E.Vᵀ)).trace :=
      trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le) hVPV
    linarith
  exact csInf_le hbdd ⟨t, ht, rfl⟩

/-- Helper: `extB E u (tStar + d • R) = d • (D + Vᵀ diag(R) V)`. -/
lemma extB_add_diag {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ} {ν : Fin d × Bool → ℝ}
    (S : LocalSetup d m E H b ν) (R : Fin d → ℝ) :
    extB E (lawU ν) (fun j => S.tStar j + (d : ℝ) * R j) =
      (d : ℝ) • (S.D + E.Vᵀ * Matrix.diagonal R * E.V) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [S.D_eq hd]
  unfold extB
  ext i k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [mul_add, mul_add]
  have h1 : (d : ℝ) * (∑ j, (∑ r, E.V r i * if r = j then S.α r else 0) * E.V j k) +
      (d : ℝ) * (∑ j, (∑ r, E.V r i * if r = j then R r else 0) * E.V j k) =
      ∑ j, (∑ r, E.V r i * if r = j then priceA (lawU ν r) + (S.tStar r + (d : ℝ) * R r) else 0) * E.V j k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S.hα_def]
    field_simp; ring
  linarith

/-- Helper for `stationary_lift_bounds`: Equation `eq:curv` (`R_j ≤ (2^38 / (b^2 σ_j^4)) * l_j`),
factored out as a standalone lemma to keep elaboration heartbeats low. -/
private lemma stationary_eq_curv {d m s : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {L : ℝ} (hL1 : 1 ≤ L) {σ : Fin d → ℝ} (hσ_def : σ = localSigma b (lawU ν))
    {e : (Fin s → ℝ) → (Fin m → ℝ)} {F : (Fin s → ℝ) → ℝ}
    {J : (Fin s → ℝ) → Matrix (Fin m) (Fin s) ℝ}
    {gradRed : (Fin s → ℝ) → (Fin s → ℝ)}
    {hessRed : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ}
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : m₀ ≤ M₀)
    (heF_sym : ∀ y, e (-y) = -e y ∧ F (-y) = F y)
    (he_cont : Continuous e)
    (hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y)
    (hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y)
    (hhessRed_cont : Continuous hessRed)
    (hhessRed_herm : ∀ y, (hessRed y).IsHermitian)
    (hhessRed_bounds : ∀ y a, m₀ * dotProduct a a ≤ dotProduct a ((hessRed y).mulVec a) ∧
      dotProduct a ((hessRed y).mulVec a) ≤ M₀ * dotProduct a a)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (hF_quad : ∀ y : Fin s → ℝ, F y ≤ (M₀ / 2) * (s : ℝ) * ‖y‖ ^ 2)
    (hz_quad : ∀ (j : Fin d) (y : Fin s → ℝ), (1 / 2 : ℝ) * S.α j * (E.V.mulVec (e y) j) ^ 2 ≤ F y)
    (hB_pd : ∀ y, (liftHess E.V S.D L σ (e y)).PosDef)
    (hgrad_z : ∀ (j : Fin d) (y : Fin s → ℝ),
      let gj : (Fin s → ℝ) → (Fin s → ℝ) := fun z => (J z)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1))
      HasFDerivAt (fun z => E.V.mulVec (e z) j) (dotCLM (gj y)) y ∧
      dotProduct (gj y) ((hessRed y)⁻¹.mulVec (gj y)) =
        (E.V * (restrictedInv H (liftHess E.V S.D L σ (e y)) -
          restrictedInv K (liftHess E.V S.D L σ (e y))) * E.Vᵀ) j j)
    (hpsi''_int : ∀ j : Fin d,
      Integrable (fun y : Fin s → ℝ => cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)))
    (j : Fin d) :
    let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
    let l : Fin d → ℝ := fun j => (∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / Z
    let R : Fin d → ℝ := fun j =>
      (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z
    R j ≤ ((2 : ℝ) ^ (38 : ℕ) / (b ^ 2 * (σ j) ^ 4)) * l j := by
  intro Z l R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ i, 1 ≤ lawU ν i := fun i => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (i, true)) (hν.1 (i, false)))]
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hM₀
  have hσ_pos : ∀ i, 0 < σ i := fun i => by rw [hσ_def]; exact localSigma_pos hd hb0 hu i
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  let BOf : (Fin s → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => liftHess E.V S.D L σ (e y)
  let u_fn : (Fin s → ℝ) → ℝ := fun y => E.V.mulVec (e y) j / σ j
  let hχ : (Fin s → ℝ) → ℝ := fun y => cutoffChiOdd L (u_fn y)
  let Sχ : ℝ → ℝ := fun x => 2 * Real.sqrt (cutoffChi L |x|) * (2 + Real.sqrt (cutoffChi L |x|)) ^ 2
  let Gu : (Fin s → ℝ) → ℝ := fun y =>
    (Real.sqrt ((σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2))⁻¹
  let Gχ : (Fin s → ℝ) → ℝ := fun y => Sχ (u_fn y) * Gu y
  obtain ⟨hSχ_cont, hSχ_nn, hSχ_lip⟩ := cutoffChiOdd_local_lip hL1
  have hloc_u : HasLocalMetricGrad hessRed u_fn Gu := by
    refine hasLocalMetricGrad_of_fderiv hm₀ hhessRed_herm (fun x v => (hhessRed_bounds x v).1)
      (gh := fun y => (σ j)⁻¹ • ((J y)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1)))) (fun y => ?_) (fun y => ?_)
    · have h1 := ((hgrad_z j y).1).const_mul (σ j)⁻¹
      have hfun : (fun z => (σ j)⁻¹ * E.V.mulVec (e z) j) = u_fn := by
        funext z; dsimp only [u_fn]; ring
      rw [hfun] at h1
      exact h1.congr_fderiv (by ext v; simp [dotCLM_apply, smul_dotProduct])
    · have hquad_u : dotProduct ((σ j)⁻¹ • ((J y)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1))))
          ((hessRed y)⁻¹.mulVec ((σ j)⁻¹ • ((J y)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1))))) =
          (σ j)⁻¹ ^ 2 * (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← sq, (hgrad_z j y).2]
      rw [hquad_u]
      have hP_le : (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j ≤
          (S.α j + (cutoffChi L |u_fn y|) ^ 2 / (σ j) ^ 2)⁻¹ := by
        have hsplit : (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j =
            (E.V * restrictedInv H (BOf y) * E.Vᵀ) j j - (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
        rw [hsplit]
        have hK_nn : 0 ≤ (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j := by
          obtain ⟨_, hP_psd, _, _, _, _⟩ := restrictedInv_props (posDefOn_of_posDef K (hB_pd y))
          have hVPV : (E.V * restrictedInv K (BOf y) * E.Vᵀ).PosSemidef := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
            exact hP_psd.mul_mul_conjTranspose_same E.V
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hVPV.dotProduct_mulVec_nonneg (Pi.single j 1)
        let αy : Fin d → ℝ := fun i => S.α i + cutoffPsi'' L (E.V.mulVec (e y) i / σ i) / (σ i) ^ 2
        have hαy_pos : ∀ i, 0 < αy i := fun i =>
          add_pos_of_pos_of_nonneg (S.alpha_pos hd hν i) (div_nonneg (cutoffPsi''_bounds hL0).1 (sq_nonneg _))
        have hB_ge_αy : ∀ v ∈ H, ∑ i : Fin d, αy i * (E.V.mulVec v i) ^ 2 ≤ dotProduct v ((BOf y).mulVec v) := fun v _ => by
          dsimp only [BOf, liftHess]
          rw [S.D_eq hd, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
          have h1 : dotProduct v ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec v) =
              ∑ i : Fin d, S.α i * (E.V.mulVec v i) ^ 2 := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : dotProduct v ((E.Vᵀ * Matrix.diagonal (fun i => cutoffPsi'' L (E.V.mulVec (e y) i / σ i) / (σ i) ^ 2) * E.V).mulVec v) =
              ∑ i : Fin d, (cutoffPsi'' L (E.V.mulVec (e y) i / σ i) / (σ i) ^ 2) * (E.V.mulVec v i) ^ 2 := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
          have hΛ : 0 ≤ dotProduct v (E.Λ.mulVec v) := by
            simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg v
          have hsum_eq : ∑ i : Fin d, αy i * (E.V.mulVec v i) ^ 2 =
              (∑ i : Fin d, S.α i * (E.V.mulVec v i) ^ 2) +
              (∑ i : Fin d, (cutoffPsi'' L (E.V.mulVec (e y) i / σ i) / (σ i) ^ 2) * (E.V.mulVec v i) ^ 2) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by dsimp only [αy]; ring
          linarith
        have hdiag := ext_restrictedInv_le_diag_inv (posDefOn_of_posDef H (hB_pd y)) hαy_pos hB_ge_αy (Pi.single j 1)
        have hdiag_eq : (E.V * restrictedInv H (BOf y) * E.Vᵀ) j j ≤ (αy j)⁻¹ := by
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply, div_eq_inv_mul] using hdiag
        have hαyj : αy j = S.α j + (cutoffChi L |u_fn y|) ^ 2 / (σ j) ^ 2 := rfl
        rw [hαyj] at hdiag_eq; linarith
      have hmul_le : (σ j)⁻¹ ^ 2 * (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j ≤
          ((σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2)⁻¹ := by
        calc (σ j)⁻¹ ^ 2 * (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j
            ≤ (σ j)⁻¹ ^ 2 * (S.α j + (cutoffChi L |u_fn y|) ^ 2 / (σ j) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hP_le (sq_nonneg _)
          _ = ((σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2)⁻¹ := by
              have hσj : σ j ≠ 0 := (hσ_pos j).ne'
              have hden : (σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2 ≠ 0 :=
                (add_pos_of_pos_of_nonneg (mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j)) (sq_nonneg _)).ne'
              field_simp
      have hrt := Real.sqrt_le_sqrt hmul_le
      rwa [Real.sqrt_inv] at hrt
  have hloc_hχ : HasLocalMetricGrad hessRed hχ Gχ :=
    hasLocalMetricGrad_comp_1d hM₀_pos.le (fun x v => (hhessRed_bounds x v).2)
      hloc_u (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) hSχ_nn hSχ_lip
  have hu_cont : Continuous u_fn :=
    ((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).div_const (σ j)
  have hGu_cont : Continuous Gu := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add
      (((continuous_cutoffChi hL1).comp hu_cont.abs).pow 2))) fun y => ?_
    exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
      (mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j)) (sq_nonneg _))).ne'
  have hGχ_cont : Continuous Gχ := (hSχ_cont.comp hu_cont).mul hGu_cont
  have hGχ_nn : ∀ y, 0 ≤ Gχ y := fun y => mul_nonneg (hSχ_nn _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let Mχ : ℝ := L ^ 2 + (2 * L * (2 + L) ^ 2) / Real.sqrt ((σ j) ^ 2 * S.α j) + 1
  have hpoly_hχ : ∀ y : Fin s → ℝ, |hχ y| ≤ Mχ * (1 + ‖y‖) ^ 0 ∧ Gχ y ≤ Mχ * (1 + ‖y‖) ^ 0 := fun y => by
    rw [pow_zero, mul_one]
    have hcb := cutoffChi_bounds hL0 (t := |u_fn y|)
    constructor
    · have h1 : |hχ y| = cutoffChi L |u_fn y| := by
        dsimp only [hχ, cutoffChiOdd]; split_ifs with h
        · rw [abs_of_nonneg h]; exact abs_of_nonneg (cutoffChi_bounds hL0 (t := u_fn y)).1
        · rw [abs_of_neg (not_le.mp h), abs_neg]; exact abs_of_nonneg (cutoffChi_bounds hL0 (t := -u_fn y)).1
      rw [h1]
      have h2 : 0 ≤ (2 * L * (2 + L) ^ 2) / Real.sqrt ((σ j) ^ 2 * S.α j) := by
        have := hσ_pos j; have := S.alpha_pos hd hν j; positivity
      dsimp only [Mχ]; linarith [hcb.2]
    · have hq_le : Real.sqrt (cutoffChi L |u_fn y|) ≤ L := by
        have := Real.sqrt_le_sqrt hcb.2; rwa [Real.sqrt_sq hL0] at this
      have hS_le : Sχ (u_fn y) ≤ 2 * L * (2 + L) ^ 2 := by
        dsimp only [Sχ]
        have hsq : (2 + Real.sqrt (cutoffChi L |u_fn y|)) ^ 2 ≤ (2 + L) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (cutoffChi L |u_fn y|)]) (by linarith) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hsq (by positivity) (by positivity)
      have hden_ge : Real.sqrt ((σ j) ^ 2 * S.α j) ≤ Real.sqrt ((σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (cutoffChi L |u_fn y|)])
      have hGu_le : Gu y ≤ (Real.sqrt ((σ j) ^ 2 * S.α j))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j))) hden_ge
      have hprod : Gχ y ≤ (2 * L * (2 + L) ^ 2) / Real.sqrt ((σ j) ^ 2 * S.α j) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hS_le hGu_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
      dsimp only [Mχ]; linarith [sq_nonneg L]
  have hbl := brascamp_lieb_local hm₀ hM₀_pos.le hF_deriv hgradRed_deriv hhessRed_cont
    hhessRed_herm hhessRed_bounds hloc_hχ hGχ_cont hGχ_nn
    (by dsimp only [Mχ]; have := hσ_pos j; have := S.alpha_pos hd hν j; positivity) hpoly_hχ
  have hmean0 : ∫ y : Fin s → ℝ, hχ y * Real.exp (-F y) = 0 :=
    odd_integral_mul_even_eq_zero
      (fun y => by
        dsimp only [hχ, u_fn]
        rw [(heF_sym y).1, Matrix.mulVec_neg, Pi.neg_apply, neg_div, cutoffChiOdd_neg hL0])
      (fun y => by rw [(heF_sym y).2])
  dsimp only at hbl
  rw [hmean0, zero_div] at hbl
  simp only [sub_zero] at hbl
  have hGχ_pt : ∀ y : Fin s → ℝ,
      (Gχ y) ^ 2 ≤ (1 / 2 : ℝ) * cutoffPsi'' L (u_fn y) + ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * (u_fn y) ^ 2 := by
    intro y
    set q := Real.sqrt (cutoffChi L |u_fn y|)
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hchi_eq : cutoffChi L |u_fn y| = q ^ 2 := (Real.sq_sqrt (cutoffChi_bounds hL0).1).symm
    have hpsi''_eq : cutoffPsi'' L (u_fn y) = q ^ 4 := by
      unfold cutoffPsi''; rw [hchi_eq]; ring
    have hGsq : (Gχ y) ^ 2 = 4 * q ^ 2 * (2 + q) ^ 4 / ((σ j) ^ 2 * S.α j + q ^ 4) := by
      dsimp only [Gχ, Sχ, Gu]
      have hden_pos : 0 < (σ j) ^ 2 * S.α j + (cutoffChi L |u_fn y|) ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j)) (sq_nonneg _)
      rw [show Real.sqrt (cutoffChi L |u_fn y|) = q from rfl,
        mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, ← div_eq_mul_inv, hchi_eq]
      ring
    rw [hGsq, hpsi''_eq]
    have hden_pos : 0 < (σ j) ^ 2 * S.α j + q ^ 4 :=
      add_pos_of_pos_of_nonneg (mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j)) (by positivity)
    by_cases hq6 : 6 ≤ q
    · have h1 : 2 + q ≤ (4 / 3 : ℝ) * q := by linarith
      have h2 : (2 + q) ^ 4 ≤ 4 * q ^ 4 := by
        calc (2 + q) ^ 4 ≤ ((4 / 3 : ℝ) * q) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
          _ = (256 / 81 : ℝ) * q ^ 4 := by ring
          _ ≤ 4 * q ^ 4 := by nlinarith [pow_nonneg hq_nn 4]
      have h3 : 4 * q ^ 2 * (2 + q) ^ 4 ≤ (1 / 2 : ℝ) * q ^ 4 * q ^ 4 := by
        have hq32 : (32 : ℝ) ≤ q ^ 2 := by nlinarith
        calc 4 * q ^ 2 * (2 + q) ^ 4 ≤ 4 * q ^ 2 * (4 * q ^ 4) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 16 * q ^ 6 := by ring
          _ ≤ (1 / 2 : ℝ) * q ^ 2 * q ^ 6 := by nlinarith [pow_nonneg hq_nn 6]
          _ = (1 / 2 : ℝ) * q ^ 4 * q ^ 4 := by ring
      have hfrac : 4 * q ^ 2 * (2 + q) ^ 4 / ((σ j) ^ 2 * S.α j + q ^ 4) ≤ (1 / 2 : ℝ) * q ^ 4 := by
        rw [div_le_iff₀ hden_pos]
        have h4 : (1 / 2 : ℝ) * q ^ 4 * q ^ 4 ≤ (1 / 2 : ℝ) * q ^ 4 * ((σ j) ^ 2 * S.α j + q ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_pos (pow_pos (hσ_pos j) 2) (S.alpha_pos hd hν j)]) (by positivity)
        exact h3.trans h4
      linarith [show 0 ≤ ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * (u_fn y) ^ 2 by positivity]
    · push Not at hq6
      by_cases ht12 : |u_fn y| ≤ 1 / 2
      · have hq0 : q = 0 := by dsimp only [q]; rw [cutoffChi_eq_zero_of_le_half hL0 ht12, Real.sqrt_zero]
        rw [hq0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, zero_div, add_zero]
        positivity
      · push Not at ht12
        have hnum_le : 4 * q ^ 2 * (2 + q) ^ 4 ≤ 589824 := by
          have h1 : q ^ 2 ≤ 36 := by nlinarith
          have h2 : (2 + q) ^ 4 ≤ 4096 := by
            calc (2 + q) ^ 4 ≤ (8 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
              _ = 4096 := by norm_num
          nlinarith
        have hσα_ge : b ^ 2 / 46656 ≤ (σ j) ^ 2 * S.α j := by
          rw [hσ_def]
          exact localSigma_sq_mul_alpha_ge hd hb0 hu (fun i => by
            rw [S.hα_def]; exact div_le_div_of_nonneg_right (by linarith [S.htStar_nn i]) hd_pos.le) j
        have hden_ge : b ^ 2 / 46656 ≤ (σ j) ^ 2 * S.α j + q ^ 4 := by linarith [pow_nonneg hq_nn 4]
        have hfrac : 4 * q ^ 2 * (2 + q) ^ 4 / ((σ j) ^ 2 * S.α j + q ^ 4) ≤ (589824 * 46656) / b ^ 2 := by
          calc 4 * q ^ 2 * (2 + q) ^ 4 / ((σ j) ^ 2 * S.α j + q ^ 4)
              ≤ 589824 / (b ^ 2 / 46656) :=
                div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
            _ = (589824 * 46656) / b ^ 2 := by field_simp
        have hu2 : (1 / 4 : ℝ) ≤ (u_fn y) ^ 2 := by
          rw [← sq_abs]; nlinarith
        have hconst : (589824 * 46656 : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) * (1 / 4) := by norm_num
        have hterm : (589824 * 46656) / b ^ 2 ≤ ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * (u_fn y) ^ 2 := by
          calc (589824 * 46656) / b ^ 2 ≤ ((2 : ℝ) ^ (37 : ℕ) * (1 / 4)) / b ^ 2 :=
                div_le_div_of_nonneg_right hconst (sq_nonneg b)
            _ = ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * (1 / 4) := by ring
            _ ≤ ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * (u_fn y) ^ 2 :=
                mul_le_mul_of_nonneg_left hu2 (by positivity)
        linarith [pow_nonneg hq_nn 4]
  have hhχ2_eq : ∀ y, (hχ y) ^ 2 = cutoffPsi'' L (u_fn y) := fun y => cutoffChiOdd_sq hL0 (u_fn y)
  have hu2_int : Integrable (fun y : Fin s → ℝ => (u_fn y) ^ 2 * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay (hu_cont.pow 2).aestronglyMeasurable
      (C_g := (M₀ * (s : ℝ) / S.α j) / (σ j) ^ 2) (k := 2)
      (by have := S.alpha_pos hd hν j; positivity) fun y => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : (E.V.mulVec (e y) j) ^ 2 ≤ (M₀ * (s : ℝ) / S.α j) * (1 + ‖y‖) ^ 2 := by
          have ha := hz_quad j y; have hb := hF_quad y; have hα := S.alpha_pos hd hν j
          have h3 : (E.V.mulVec (e y) j) ^ 2 ≤ (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 := by
            have h4 := (le_div_iff₀ hα).mpr (by linarith : (E.V.mulVec (e y) j) ^ 2 * S.α j ≤ (M₀ * (s : ℝ)) * ‖y‖ ^ 2)
            linarith [show (M₀ * (s : ℝ)) * ‖y‖ ^ 2 / S.α j = (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 by ring]
          have hnorm : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2
          exact h3.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
        dsimp only [u_fn]; rw [div_pow, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg (σ j))
  have hGχ2_int : Integrable (fun y : Fin s → ℝ => (Gχ y) ^ 2 * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay (hGχ_cont.pow 2).aestronglyMeasurable
      (C_g := Mχ ^ 2) (k := 0) (sq_nonneg Mχ) fun y => by
        rw [pow_zero, mul_one, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hGχ_nn y) (by simpa using (hpoly_hχ y).2) 2
  have hsum_rhs_int : Integrable (fun y : Fin s → ℝ =>
      (1 / 2 : ℝ) * (cutoffPsi'' L (u_fn y) * Real.exp (-F y)) +
      ((2 : ℝ) ^ (37 : ℕ) / b ^ 2) * ((u_fn y) ^ 2 * Real.exp (-F y))) :=
    ((hpsi''_int j).const_mul (1 / 2 : ℝ)).add (hu2_int.const_mul ((2 : ℝ) ^ (37 : ℕ) / b ^ 2))
  have hmono := integral_mono hGχ2_int hsum_rhs_int fun y => by
    have := mul_le_mul_of_nonneg_right (hGχ_pt y) (Real.exp_pos (-F y)).le
    linarith
  rw [integral_add ((hpsi''_int j).const_mul _) (hu2_int.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hpsi_le : (∫ y : Fin s → ℝ, cutoffPsi'' L (u_fn y) * Real.exp (-F y)) ≤
      ((2 : ℝ) ^ (38 : ℕ) / b ^ 2) * (∫ y : Fin s → ℝ, (u_fn y) ^ 2 * Real.exp (-F y)) := by
    have heq_l : ∫ y : Fin s → ℝ, (hχ y) ^ 2 * Real.exp (-F y) =
        ∫ y : Fin s → ℝ, cutoffPsi'' L (u_fn y) * Real.exp (-F y) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hhχ2_eq y])
    rw [heq_l] at hbl
    dsimp only [u_fn] at hbl hmono ⊢
    have hmul2 : ((2 : ℝ) ^ (38 : ℕ) / b ^ 2) *
        (∫ y : Fin s → ℝ, ((E.V.mulVec (e y) j) / σ j) ^ 2 * Real.exp (-F y)) =
        2 * (((2 : ℝ) ^ (37 : ℕ) / b ^ 2) *
        (∫ y : Fin s → ℝ, ((E.V.mulVec (e y) j) / σ j) ^ 2 * Real.exp (-F y))) := by
      have h238 : (2 : ℝ) ^ (38 : ℕ) = 2 * (2 : ℝ) ^ (37 : ℕ) := by norm_num
      rw [h238]; ring
    linarith [hbl, hmono, hmul2]
  have hu2_val : ∫ y : Fin s → ℝ, (u_fn y) ^ 2 * Real.exp (-F y) =
      (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [u_fn]; rw [div_pow, div_eq_inv_mul, inv_pow]; ring
  rw [hu2_val] at hpsi_le
  dsimp only [R, l]
  have hmul := mul_le_mul_of_nonneg_left hpsi_le (sq_nonneg (σ j)⁻¹)
  have hdiv := div_le_div_of_nonneg_right hmul hZ_pos.le
  refine hdiv.trans_eq ?_
  have hσne : σ j ≠ 0 := (hσ_pos j).ne'
  have hZne : Z ≠ 0 := hZ_pos.ne'
  have hbne : b ≠ 0 := hb0.ne'
  field_simp

/-- **Section 4.3–4.4 Stationary Lift Package (`stationary_lift_bounds`)**:
Packages fiber minimization of `liftCost E.V S.D L σ` over `H / K` (`s = finrank (H ⊓ Kᗮ)`)
and proves ALL FOUR Section 4.3–4.4 stationary estimates:
1. `eq:second`: `l_j ≤ (V (P(H, D) - P(K, D + Vᵀ diag(R) V)) Vᵀ)_{jj}`;
2. `eq:curv`: `R_j ≤ (2^38 / (b^2 σ_j^4)) * l_j`;
3. `eq:liftcost`: `∑ a(u_j) l_j / d ≤ 4 s`, `d ∑ R_j ≤ 2^38 * 10^10 * 4 * b^{-6} * s`,
   `∑ w(u_j) l_j / d ≤ γ + d ∑ R_j`;
4. `eq:weak`: `∑ u_j g(u_j)^4 l_j / d ≤ 10^42 * (b^{-1} s + b^8 γ)`! -/
theorem stationary_lift_bounds {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν) :
    let L := cutoffScale d
    let σ := localSigma b (lawU ν)
    let Horth := H ⊓ euclidOrthComp K
    let U := subspaceBasisMat Horth
    let W := subspaceBasisMat K
    let s := Module.finrank ℝ Horth
    let γ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
    ∃ (e : (Fin s → ℝ) → (Fin m → ℝ)) (F : (Fin s → ℝ) → ℝ)
      (J : (Fin s → ℝ) → Matrix (Fin m) (Fin s) ℝ)
      (gradRed : (Fin s → ℝ) → (Fin s → ℝ))
      (hessRed : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ)
      (m₀ M₀ : ℝ),
      0 < m₀ ∧ m₀ ≤ M₀ ∧
      (∀ y, e y ∈ H ∧ Uᵀ.mulVec (e y) = y) ∧
      (∀ y, F y = liftCost E.V S.D L σ (e y)) ∧
      (∀ y w, F y ≤ liftCost E.V S.D L σ (U.mulVec y + W.mulVec w)) ∧
      (∀ y, e (-y) = -e y ∧ F (-y) = F y) ∧
      (∀ y, F (y / 2) ≤ F y / 2) ∧
      (∀ y, Wᵀ.mulVec (liftGrad E.V S.D L σ (e y)) = 0) ∧
      (∀ y, HasFDerivAt e (mulVecCLM (J y)) y) ∧
      (∀ y, HasFDerivAt F (dotCLM (gradRed y)) y) ∧
      (∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y) ∧
      Continuous hessRed ∧
      (∀ y, (hessRed y).IsHermitian) ∧
      (∀ y a, m₀ * dotProduct a a ≤ dotProduct a ((hessRed y).mulVec a) ∧
              dotProduct a ((hessRed y).mulVec a) ≤ M₀ * dotProduct a a) ∧
      (∀ y, J y * (hessRed y)⁻¹ * (J y)ᵀ =
        restrictedInv H (liftHess E.V S.D L σ (e y)) -
        restrictedInv K (liftHess E.V S.D L σ (e y))) ∧
      HasGaussianDecay (fun y => Real.exp (-F y)) ∧
      let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
      let l : Fin d → ℝ := fun j => (∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / Z
      let R : Fin d → ℝ := fun j =>
        (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z
      0 < Z ∧
      (∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y)) ≤ (2 : ℝ) ^ s * Z ∧
      (∫ y : Fin s → ℝ, F y * Real.exp (-F y)) ≤ (2 * (s : ℝ) * Real.log 2) * Z ∧
      (∀ j, l j ≤ (E.V * (restrictedInv H S.D - restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V)) * E.Vᵀ) j j) ∧
      (∀ j, R j ≤ ((2 : ℝ) ^ (38 : ℕ) / (b ^ 2 * (σ j) ^ 4)) * l j) ∧
      (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) ≤ 4 * (s : ℝ) ∧
      (d : ℝ) * (∑ j : Fin d, R j) ≤ (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ) ∧
      (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ)) ≤ γ + (d : ℝ) * (∑ j : Fin d, R j) ∧
      (∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ)) ≤
        (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by
  intro L σ Horth U W s γ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hL_big : (2 : ℝ) ^ (272 : ℕ) ≤ L := cutoffScale_ge hd
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hL_big
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ_pos : ∀ j, 0 < σ j := fun j => localSigma_pos hd hb0 hu j
  have hD_pd : S.D.PosDef := S.D_posDef hd hν
  obtain ⟨hf_even, hf_half, hf_deriv, hgrad_deriv, hhess_cont, hhess_herm, m₀, M₀, hm₀, hM₀, hspec⟩ :=
    liftCost_deriv_and_bounds E.V hD_pd hL1 hσ_pos
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hM₀
  obtain ⟨e, F, gradRed, J, hessRed, heF_prop, hF_min, heF_sym, hw_stat, he_deriv, hF_deriv,
      hgradRed_deriv, hhessRed_cont, hhessRed_herm, _, _, _, hhessRed_bounds, heq_deriv⟩ :=
    fiberMin_derivative hKH hm₀ hM₀ hf_even hf_deriv hgrad_deriv hhess_cont hhess_herm
      (fun x _ v _ => hspec x v)
  have he_H : ∀ y, e y ∈ H ∧ Uᵀ.mulVec (e y) = y := fun y => ⟨(heF_prop y).1, (heF_prop y).2.1⟩
  have hF_eq : ∀ y, F y = liftCost E.V S.D L σ (e y) := fun y => (heF_prop y).2.2
  have hdecay : HasGaussianDecay (fun y => Real.exp (-F y)) :=
    strong_convex_gaussian_decay hm₀ hF_deriv hgradRed_deriv hhessRed_cont hhessRed_bounds
  have hZ_pos : 0 < ∫ y : Fin s → ℝ, Real.exp (-F y) := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  -- Half-scaling `F(y / 2) ≤ F(y) / 2` from `hf_half` + fiber minimization!
  have hF_half : ∀ y : Fin s → ℝ, F (y / 2) ≤ F y / 2 := fun y => by
    obtain ⟨hUU, hWW, hWU, hU_mem, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
    obtain ⟨y', w', hyw⟩ := hsurj (e y) (he_H y).1
    have hy' : y' = y := by
      have h1 := (he_H y).2
      rw [← hyw, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] at h1
      have hUW : Uᵀ * W = 0 := by
        have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
      rw [hUW, Matrix.zero_mulVec, add_zero] at h1
      exact h1
    rw [hy'] at hyw
    have hdiv : U.mulVec (y / 2) + W.mulVec (w' / 2) = e y / 2 := by
      rw [← hyw]
      have hsm : ∀ {k : ℕ} (v : Fin k → ℝ), v / 2 = (1 / 2 : ℝ) • v := fun v => by
        ext i; simp [div_eq_inv_mul]
      rw [hsm y, hsm w', hsm (U.mulVec y + W.mulVec w'), Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add]
    calc F (y / 2) ≤ liftCost E.V S.D L σ (U.mulVec (y / 2) + W.mulVec (w' / 2)) := hF_min (y / 2) (w' / 2)
      _ = liftCost E.V S.D L σ (e y / 2) := by rw [hdiv]
      _ ≤ liftCost E.V S.D L σ (e y) / 2 := hf_half (e y)
      _ = F y / 2 := by rw [← hF_eq y]
  -- Linear growth of `e y` (hence quadratic growth of `F y` and `z_j^2`)!
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  have hF_nn : ∀ y, 0 ≤ F y := fun y => by
    rw [hF_eq y]; unfold liftCost
    have h1 : 0 ≤ dotProduct (e y) (S.D.mulVec (e y)) := by
      simpa only [star_trivial] using hD_pd.posSemidef.dotProduct_mulVec_nonneg (e y)
    have h2 : 0 ≤ ∑ j : Fin d, cutoffPsi L (E.V.mulVec (e y) j / σ j) :=
      Finset.sum_nonneg fun j _ => cutoffPsi_nonneg hL1 _
    linarith
  have hF0 : F 0 = 0 := by
    have he0 : e 0 = 0 := by
      have hodd := (heF_sym 0).1; rw [neg_zero] at hodd
      ext i; change e 0 i = 0
      have hi := congrFun hodd i; simp only [Pi.neg_apply] at hi; linarith
    rw [hF_eq 0, he0]; unfold liftCost
    simp [Matrix.mulVec_zero, cutoffPsi_zero]
  have hF_quad : ∀ y : Fin s → ℝ, F y ≤ (M₀ / 2) * (s : ℝ) * ‖y‖ ^ 2 := fun y => by
    have hg0 : gradRed 0 = 0 := by
      -- Evenness of `F` ⇒ `gradRed 0 = 0`!
      have h1 : HasFDerivAt (fun z => F (-z))
          ((dotCLM (gradRed 0)).comp (-ContinuousLinearMap.id ℝ (Fin s → ℝ))) 0 := by
        have h0 : HasFDerivAt F (dotCLM (gradRed 0)) (-(0 : Fin s → ℝ)) := by
          rw [neg_zero]; exact hF_deriv 0
        exact h0.comp 0 (hasFDerivAt_id (0 : Fin s → ℝ)).neg
      have h2 : (fun z => F (-z)) = F := funext fun z => (heF_sym z).2
      rw [h2] at h1
      have hEq := (hF_deriv 0).unique h1
      ext i; change gradRed 0 i = 0
      have hi := congrArg (fun T : (Fin s → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) hEq
      simp only [dotCLM_apply, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, dotProduct, Pi.neg_apply, Pi.single_apply, mul_neg, mul_ite,
        mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      linarith
    have htb := (strong_convex_taylor_bounds (H := ⊤) hF_deriv hgradRed_deriv hhessRed_cont
      (fun x _ v _ => hhessRed_bounds x v) (x := 0) (v := y) trivial trivial).2
    rw [zero_add, hF0, hg0, zero_dotProduct, sub_zero, sub_zero] at htb
    have hdot_y : dotProduct y y ≤ (s : ℝ) * ‖y‖ ^ 2 := by
      unfold dotProduct
      calc ∑ i : Fin s, y i * y i ≤ ∑ _i : Fin s, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) 2
        _ = (s : ℝ) * ‖y‖ ^ 2 := by simp
    exact htb.trans (by
      have hM0_nn : 0 ≤ M₀ / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hdot_y hM0_nn])
  have hF_int : Integrable (fun y : Fin s → ℝ => F y * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay hF_cont.aestronglyMeasurable
      (C_g := (M₀ / 2) * (s : ℝ)) (k := 2) (by positivity) fun y => by
        rw [abs_of_nonneg (hF_nn y)]
        have h1 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2
        calc F y ≤ (M₀ / 2) * (s : ℝ) * ‖y‖ ^ 2 := hF_quad y
          _ ≤ (M₀ / 2) * (s : ℝ) * (1 + ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨hexp_half, hmean_F⟩ := exp_half_and_mean_lift_le hdecay hF_half hF_int
  -- Define `Z`, `l`, `R`, `BOf`:
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  let BOf : (Fin s → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => liftHess E.V S.D L σ (e y)
  let l : Fin d → ℝ := fun j => (∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / Z
  let R : Fin d → ℝ := fun j =>
    (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z
  -- Quadratic upper bound on `(V (e y))_j^2` via `(1/2) α_j z_j^2 ≤ F(y)`!
  have hz_quad : ∀ (j : Fin d) (y : Fin s → ℝ), (1 / 2 : ℝ) * S.α j * (E.V.mulVec (e y) j) ^ 2 ≤ F y := by
    intro j y
    rw [hF_eq y]; unfold liftCost
    have hpsi_nn : 0 ≤ ∑ i : Fin d, cutoffPsi L (E.V.mulVec (e y) i / σ i) :=
      Finset.sum_nonneg fun i _ => cutoffPsi_nonneg hL1 _
    have hD_ge : ∑ i : Fin d, S.α i * (E.V.mulVec (e y) i) ^ 2 ≤ dotProduct (e y) (S.D.mulVec (e y)) := by
      rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
      have hV : dotProduct (e y) ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec (e y)) =
          ∑ i : Fin d, S.α i * (E.V.mulVec (e y) i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hΛ : 0 ≤ dotProduct (e y) (E.Λ.mulVec (e y)) := by
        simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (e y)
      linarith
    have hterm : S.α j * (E.V.mulVec (e y) j) ^ 2 ≤ ∑ i : Fin d, S.α i * (E.V.mulVec (e y) i) ^ 2 :=
      Finset.single_le_sum (f := fun i => S.α i * (E.V.mulVec (e y) i) ^ 2)
        (fun i _ => mul_nonneg (S.alpha_pos hd hν i).le (sq_nonneg _)) (Finset.mem_univ j)
    linarith
  have hB_ge_D : ∀ y v, dotProduct v (S.D.mulVec v) ≤ dotProduct v ((BOf y).mulVec v) := fun y v => by
    dsimp only [BOf, liftHess]
    rw [Matrix.add_mulVec, dotProduct_add]
    have hpsi : 0 ≤ dotProduct v ((E.Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2) * E.V).mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun j _ => by
        have h1 := (cutoffPsi''_bounds hL0 (z := E.V.mulVec (e y) j / σ j)).1
        nlinarith [sq_nonneg (E.V.mulVec v j), div_nonneg h1 (sq_nonneg (σ j))]
    linarith
  have hB_pd : ∀ y, (BOf y).PosDef := fun y =>
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hhess_herm (e y), fun v hv => by
      have hpos : 0 < dotProduct v (S.D.mulVec v) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hv
      simp only [star_trivial]; linarith [hB_ge_D y v]⟩
  -- Key gradient norm identity: for `h_j(y) = (V (e y))_j`, `‖∇h_j(y)‖_{F''⁻¹}^2 = e_jᵀ V (P(H, B(y)) - P(K, B(y))) Vᵀ e_j`!
  have hgrad_z : ∀ (j : Fin d) (y : Fin s → ℝ),
      let gj : (Fin s → ℝ) → (Fin s → ℝ) := fun z => (J z)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1))
      HasFDerivAt (fun z => E.V.mulVec (e z) j) (dotCLM (gj y)) y ∧
      dotProduct (gj y) ((hessRed y)⁻¹.mulVec (gj y)) =
        (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j := by
    intro j y gj
    constructor
    · have hlin : HasFDerivAt (fun x : Fin m → ℝ => E.V.mulVec x j)
          (dotCLM (E.Vᵀ.mulVec (Pi.single j 1))) (e y) := by
        have heq : (fun x : Fin m → ℝ => E.V.mulVec x j) =
            fun x => (dotCLM (E.Vᵀ.mulVec (Pi.single j 1))) x := by
          ext x; simp only [dotCLM_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [heq]; exact ContinuousLinearMap.hasFDerivAt _
      exact (hlin.comp y (he_deriv y)).congr_fderiv (by
        ext v
        simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, mulVecCLM_apply, gj]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
    · dsimp only [gj]
      let ej : Fin d → ℝ := Pi.single j 1
      let vj : Fin m → ℝ := E.Vᵀ.mulVec ej
      have h1 : dotProduct ((J y)ᵀ.mulVec vj) ((hessRed y)⁻¹.mulVec ((J y)ᵀ.mulVec vj)) =
          dotProduct vj ((J y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec vj) := by
        symm
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1, heq_deriv y]
      have h2 : dotProduct vj ((restrictedInv H (BOf y) - restrictedInv K (BOf y)).mulVec vj) =
          dotProduct ej ((E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ).mulVec ej) := by
        symm; dsimp only [vj]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h2]
      simp [ej, dotProduct, Matrix.mulVec, Pi.single_apply]
  -- Bound `R j ≥ 0` and integrability of `ψ''(z_j/σ_j) * exp(-F)`!
  have hpsi''_int : ∀ j : Fin d,
      Integrable (fun y : Fin s → ℝ => cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) := fun j =>
    integrable_poly_mul_gaussian hdecay
      ((continuous_cutoffPsi'' hL1).comp (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).div_const (σ j))).aestronglyMeasurable
      (C_g := L ^ 4) (k := 0) (by positivity) fun y => by
        rw [pow_zero, mul_one, abs_of_nonneg (cutoffPsi''_bounds hL0).1]
        exact (cutoffPsi''_bounds hL0).2
  have hR_nn : ∀ j : Fin d, 0 ≤ R j := fun j => by
    dsimp only [R]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
      mul_nonneg (cutoffPsi''_bounds hL0).1 (Real.exp_pos _).le)) hZ_pos.le
  -- **(1) Equation `eq:second` for stationary law!**
  have heq_second : ∀ j : Fin d,
      l j ≤ (E.V * (restrictedInv H S.D - restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V)) * E.Vᵀ) j j := by
    intro j
    let hj : (Fin s → ℝ) → ℝ := fun y => E.V.mulVec (e y) j
    let gj : (Fin s → ℝ) → (Fin s → ℝ) := fun y => (J y)ᵀ.mulVec (E.Vᵀ.mulVec (Pi.single j 1))
    let G0 : (Fin s → ℝ) → ℝ := fun y => Real.sqrt (dotProduct (gj y) ((hessRed y)⁻¹.mulVec (gj y)))
    -- Apply `brascamp_lieb_local` to `hj` and `G0`!
    have hG0_sq : ∀ y, (G0 y) ^ 2 =
        (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j := fun y => by
      dsimp only [G0]
      have hnn : 0 ≤ dotProduct (gj y) ((hessRed y)⁻¹.mulVec (gj y)) := by
        have hpd : (hessRed y).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hhessRed_herm y, fun v hv => by
          have hvv : 0 < dotProduct v v := by
            have hex : ∃ i, v i ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
            rcases hex with ⟨i, hi⟩
            have h1 := Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
            have h2 : 0 < v i * v i := mul_self_pos.mpr hi
            exact lt_of_lt_of_le h2 h1
          have h1 := (hhessRed_bounds y v).1
          have h2 : 0 < m₀ * dotProduct v v := mul_pos hm₀ hvv
          simp only [star_trivial]; linarith⟩
        simpa only [star_trivial] using hpd.inv.posSemidef.dotProduct_mulVec_nonneg (gj y)
      rw [Real.sq_sqrt hnn]
      exact (hgrad_z j y).2
    -- Constant upper bound on `G0 y`: `G0 y ^ 2 ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j`!
    have hG0_le : ∀ y, (G0 y) ^ 2 ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j := fun y => by
      rw [hG0_sq y]
      have h1 : (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j =
          (E.V * restrictedInv H (BOf y) * E.Vᵀ) j j - (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      rw [h1]
      have hanti := restrictedInv_antitone_matrix (posDefOn_of_posDef H hD_pd) (posDefOn_of_posDef H (hB_pd y))
        (fun v _ => hB_ge_D y v) (E.Vᵀ.mulVec (Pi.single j 1))
      have hP1 : (E.V * restrictedInv H (BOf y) * E.Vᵀ) j j ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j := by
        have hrew : ∀ P : Matrix (Fin m) (Fin m) ℝ,
            (E.V * P * E.Vᵀ) j j = dotProduct (E.Vᵀ.mulVec (Pi.single j 1)) (P.mulVec (E.Vᵀ.mulVec (Pi.single j 1))) := fun P => by
          have h := (show dotProduct (Pi.single j (1 : ℝ)) ((E.V * P * E.Vᵀ).mulVec (Pi.single j 1)) =
              dotProduct (E.Vᵀ.mulVec (Pi.single j 1)) (P.mulVec (E.Vᵀ.mulVec (Pi.single j 1))) by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        rw [hrew, hrew]; exact hanti
      have hK_nn : 0 ≤ (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j := by
        obtain ⟨_, hP_psd, _, _, _, _⟩ := restrictedInv_props (posDefOn_of_posDef K (hB_pd y))
        have hVPV : (E.V * restrictedInv K (BOf y) * E.Vᵀ).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hP_psd.mul_mul_conjTranspose_same E.V
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hVPV.dotProduct_mulVec_nonneg (Pi.single j 1)
      linarith
    -- Continuity of `G0` via `restrictedInv` continuity!
    have hG0_cont : Continuous G0 := by
      have hsq_cont : Continuous (fun y => (E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j) := by
        have hB_cont : Continuous BOf := hhess_cont.comp he_cont
        have hPH : Continuous (fun y => restrictedInv H (BOf y)) :=
          continuous_iff_continuousAt.mpr fun y =>
            (continuousAt_restrictedInv H (posDefOn_of_posDef H (hB_pd y))).comp hB_cont.continuousAt
        have hPK : Continuous (fun y => restrictedInv K (BOf y)) :=
          continuous_iff_continuousAt.mpr fun y =>
            (continuousAt_restrictedInv K (posDefOn_of_posDef K (hB_pd y))).comp hB_cont.continuousAt
        have hM : Continuous (fun y => E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) :=
          (continuous_const.matrix_mul (hPH.sub hPK)).matrix_mul continuous_const
        exact (continuous_apply j).comp ((continuous_apply j).comp hM)
      have heq : G0 = fun y => Real.sqrt ((E.V * (restrictedInv H (BOf y) - restrictedInv K (BOf y)) * E.Vᵀ) j j) := by
        funext y; dsimp only [G0]; rw [(hgrad_z j y).2]
      rw [heq]; exact Real.continuous_sqrt.comp hsq_cont
    have hloc_hj : HasLocalMetricGrad hessRed hj G0 :=
      hasLocalMetricGrad_of_fderiv hm₀ hhessRed_herm (fun x v => (hhessRed_bounds x v).1)
        (fun y => (hgrad_z j y).1) (fun _ => le_rfl)
    -- Polynomial growth of `hj` and `G0`!
    let Mh : ℝ := Real.sqrt (M₀ * (s : ℝ) / S.α j) + Real.sqrt (max 0 ((E.V * restrictedInv H S.D * E.Vᵀ) j j)) + 1
    have hpoly_hj : ∀ y : Fin s → ℝ, |hj y| ≤ Mh * (1 + ‖y‖) ^ 1 ∧ G0 y ≤ Mh * (1 + ‖y‖) ^ 1 := fun y => by
      rw [pow_one]
      constructor
      · have hsq : (hj y) ^ 2 ≤ (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 := by
          have h1 := hz_quad j y
          have h2 := hF_quad y
          have hαj := S.alpha_pos hd hν j
          have h3 : S.α j * (hj y) ^ 2 ≤ (M₀ * (s : ℝ)) * ‖y‖ ^ 2 := by dsimp only [hj]; linarith
          have h4 := (le_div_iff₀ hαj).mpr (by linarith : (hj y) ^ 2 * S.α j ≤ (M₀ * (s : ℝ)) * ‖y‖ ^ 2)
          linarith [show (M₀ * (s : ℝ)) * ‖y‖ ^ 2 / S.α j = (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 by ring]
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by have := S.alpha_pos hd hν j; positivity),
          Real.sqrt_sq (norm_nonneg y)] at hrt
        have hMh1 : Real.sqrt (M₀ * (s : ℝ) / S.α j) ≤ Mh := by
          dsimp only [Mh]; linarith [Real.sqrt_nonneg (max 0 ((E.V * restrictedInv H S.D * E.Vᵀ) j j))]
        nlinarith [norm_nonneg y, Real.sqrt_nonneg (M₀ * (s : ℝ) / S.α j)]
      · have h1 : G0 y ≤ Real.sqrt (max 0 ((E.V * restrictedInv H S.D * E.Vᵀ) j j)) := by
          have hsq := (hG0_le y).trans (le_max_right 0 _)
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at hrt
        have hMh2 : Real.sqrt (max 0 ((E.V * restrictedInv H S.D * E.Vᵀ) j j)) ≤ Mh := by
          dsimp only [Mh]; linarith [Real.sqrt_nonneg (M₀ * (s : ℝ) / S.α j)]
        have hMh_nn : 0 ≤ Mh := by dsimp only [Mh]; positivity
        nlinarith [norm_nonneg y]
    have hbl := brascamp_lieb_local hm₀ hM₀_pos.le hF_deriv hgradRed_deriv hhessRed_cont
      hhessRed_herm hhessRed_bounds hloc_hj hG0_cont (fun _ => Real.sqrt_nonneg _)
      (by dsimp only [Mh]; positivity) hpoly_hj
    have hmean0 : ∫ y : Fin s → ℝ, hj y * Real.exp (-F y) = 0 :=
      odd_integral_mul_even_eq_zero
        (fun y => by dsimp only [hj]; rw [(heF_sym y).1, Matrix.mulVec_neg, Pi.neg_apply])
        (fun y => by rw [(heF_sym y).2])
    dsimp only at hbl
    rw [hmean0, zero_div] at hbl
    simp only [sub_zero] at hbl
    -- Variational lower bound on `∫ (V P(K, B(y)) Vᵀ)_{jj} e^{-F}` at fixed vector `h₀ ∈ K`!
    let DR : Matrix (Fin m) (Fin m) ℝ := S.D + E.Vᵀ * Matrix.diagonal R * E.V
    have hDR_pd : DR.PosDef := by
      have hVRV : (E.Vᵀ * Matrix.diagonal R * E.V).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_diagonal_iff.mpr hR_nn).conjTranspose_mul_mul_same E.V
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hD_pd.isHermitian.add hVRV.isHermitian, fun v hv => by
        simp only [star_trivial, DR, Matrix.add_mulVec, dotProduct_add]
        have h1 : 0 < dotProduct v (S.D.mulVec v) := by
          simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hv
        have h2 : 0 ≤ dotProduct v ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec v) := by
          simpa only [star_trivial] using hVRV.dotProduct_mulVec_nonneg v
        linarith⟩
    let vj : Fin m → ℝ := E.Vᵀ.mulVec (Pi.single j 1)
    let h₀ : Fin m → ℝ := (restrictedInv K DR).mulVec vj
    obtain ⟨_, _, hK_mem, _, _, hK_att⟩ := restrictedInv_props (posDefOn_of_posDef K hDR_pd)
    have hh₀K : h₀ ∈ K := hK_mem vj
    have hpt_G0 : ∀ y : Fin s → ℝ,
        (G0 y) ^ 2 ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j -
          (2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀)) := fun y => by
      rw [hG0_sq y, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      have hanti := restrictedInv_antitone_matrix (posDefOn_of_posDef H hD_pd) (posDefOn_of_posDef H (hB_pd y))
        (fun v _ => hB_ge_D y v) vj
      have hP1 : (E.V * restrictedInv H (BOf y) * E.Vᵀ) j j ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j := by
        have hrew : ∀ P : Matrix (Fin m) (Fin m) ℝ, (E.V * P * E.Vᵀ) j j = dotProduct vj (P.mulVec vj) := fun P => by
          have h := (show dotProduct (Pi.single j (1 : ℝ)) ((E.V * P * E.Vᵀ).mulVec (Pi.single j 1)) =
              dotProduct vj (P.mulVec vj) by
            dsimp only [vj]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        rw [hrew, hrew]; exact hanti
      have hP2 : 2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀) ≤
          (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j := by
        obtain ⟨_, _, _, _, hK_max, _⟩ := restrictedInv_props (posDefOn_of_posDef K (hB_pd y))
        have hrew : (E.V * restrictedInv K (BOf y) * E.Vᵀ) j j =
            dotProduct vj ((restrictedInv K (BOf y)).mulVec vj) := by
          have h := (show dotProduct (Pi.single j (1 : ℝ)) ((E.V * restrictedInv K (BOf y) * E.Vᵀ).mulVec (Pi.single j 1)) =
              dotProduct vj ((restrictedInv K (BOf y)).mulVec vj) by
            dsimp only [vj]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        rw [hrew]; exact hK_max vj h₀ hh₀K
      linarith
    -- Integrate `hpt_G0 * exp(-F)`!
    have hG0_int : Integrable (fun y : Fin s → ℝ => (G0 y) ^ 2 * Real.exp (-F y)) :=
      integrable_poly_mul_gaussian hdecay (hG0_cont.pow 2).aestronglyMeasurable
        (C_g := Mh ^ 2) (k := 2) (sq_nonneg Mh) fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          calc (G0 y) ^ 2 ≤ (Mh * (1 + ‖y‖) ^ 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpoly_hj y).2 2
            _ = Mh ^ 2 * (1 + ‖y‖) ^ 2 := by ring
    have hBh₀_eq : ∀ y : Fin s → ℝ,
        dotProduct h₀ ((BOf y).mulVec h₀) =
          dotProduct h₀ (S.D.mulVec h₀) +
          ∑ i : Fin d, ((E.V.mulVec h₀ i) ^ 2 * (σ i)⁻¹ ^ 2) * cutoffPsi'' L (E.V.mulVec (e y) i / σ i) := fun y => by
      dsimp only [BOf, liftHess]
      rw [Matrix.add_mulVec, dotProduct_add]; congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, inv_pow]; ring
    have hBh₀_int : Integrable (fun y : Fin s → ℝ => dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y)) := by
      have hrew : (fun y : Fin s → ℝ => dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y)) =
          fun y => dotProduct h₀ (S.D.mulVec h₀) * Real.exp (-F y) +
            ∑ i : Fin d, ((E.V.mulVec h₀ i) ^ 2 * (σ i)⁻¹ ^ 2) *
              (cutoffPsi'' L (E.V.mulVec (e y) i / σ i) * Real.exp (-F y)) := by
        funext y; rw [hBh₀_eq y, add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      exact (hZ_int.const_mul _).add (integrable_finsetSum _ fun i _ => (hpsi''_int i).const_mul _)
    have hBh₀_val : ∫ y : Fin s → ℝ, dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y) =
        dotProduct h₀ (DR.mulVec h₀) * Z := by
      have hrew : (fun y : Fin s → ℝ => dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y)) =
          fun y => dotProduct h₀ (S.D.mulVec h₀) * Real.exp (-F y) +
            ∑ i : Fin d, ((E.V.mulVec h₀ i) ^ 2 * (σ i)⁻¹ ^ 2) *
              (cutoffPsi'' L (E.V.mulVec (e y) i / σ i) * Real.exp (-F y)) := by
        funext y; rw [hBh₀_eq y, add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, integral_add (hZ_int.const_mul _) (integrable_finsetSum _ fun i _ => (hpsi''_int i).const_mul _),
        integral_const_mul, integral_finsetSum _ fun i _ => (hpsi''_int i).const_mul _]
      have hDR_exp : dotProduct h₀ (DR.mulVec h₀) =
          dotProduct h₀ (S.D.mulVec h₀) + ∑ i : Fin d, R i * (E.V.mulVec h₀ i) ^ 2 := by
        dsimp only [DR]; rw [Matrix.add_mulVec, dotProduct_add]; congr 1
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hDR_exp, add_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      dsimp only [R]
      have hZne : Z ≠ 0 := hZ_pos.ne'
      field_simp
    have hrhs_int : Integrable (fun y : Fin s → ℝ =>
        ((E.V * restrictedInv H S.D * E.Vᵀ) j j - (2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀))) *
          Real.exp (-F y)) := by
      have hrew : (fun y : Fin s → ℝ =>
          ((E.V * restrictedInv H S.D * E.Vᵀ) j j - (2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀))) *
            Real.exp (-F y)) =
          fun y => ((E.V * restrictedInv H S.D * E.Vᵀ) j j - 2 * dotProduct vj h₀) * Real.exp (-F y) +
            dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y) := by funext y; ring
      rw [hrew]; exact (hZ_int.const_mul _).add hBh₀_int
    have hint_le := integral_mono hG0_int hrhs_int fun y =>
      mul_le_mul_of_nonneg_right (hpt_G0 y) (Real.exp_pos _).le
    have hrhs_val : ∫ y : Fin s → ℝ,
        ((E.V * restrictedInv H S.D * E.Vᵀ) j j - (2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀))) *
          Real.exp (-F y) =
        (E.V * (restrictedInv H S.D - restrictedInv K DR) * E.Vᵀ) j j * Z := by
      have hrew : (fun y : Fin s → ℝ =>
          ((E.V * restrictedInv H S.D * E.Vᵀ) j j - (2 * dotProduct vj h₀ - dotProduct h₀ ((BOf y).mulVec h₀))) *
            Real.exp (-F y)) =
          fun y => ((E.V * restrictedInv H S.D * E.Vᵀ) j j - 2 * dotProduct vj h₀) * Real.exp (-F y) +
            dotProduct h₀ ((BOf y).mulVec h₀) * Real.exp (-F y) := by funext y; ring
      rw [hrew, integral_add (hZ_int.const_mul _) hBh₀_int, integral_const_mul, hBh₀_val]
      have hK_eq : (E.V * restrictedInv K DR * E.Vᵀ) j j = 2 * dotProduct vj h₀ - dotProduct h₀ (DR.mulVec h₀) := by
        have h1 : (E.V * restrictedInv K DR * E.Vᵀ) j j = dotProduct vj ((restrictedInv K DR).mulVec vj) := by
          have h := (show dotProduct (Pi.single j (1 : ℝ)) ((E.V * restrictedInv K DR * E.Vᵀ).mulVec (Pi.single j 1)) =
              dotProduct vj ((restrictedInv K DR).mulVec vj) by
            dsimp only [vj]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        rw [h1]; dsimp only [h₀]; exact (hK_att vj).symm
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hK_eq]
      dsimp only [Z]; ring
    have hcomb : ∫ y : Fin s → ℝ, (hj y) ^ 2 * Real.exp (-F y) ≤
        (E.V * (restrictedInv H S.D - restrictedInv K DR) * E.Vᵀ) j j * Z := by
      linarith
    exact (div_le_iff₀ hZ_pos).mpr hcomb
  -- **(2) Equation `eq:curv` for stationary law (delegated to `stationary_eq_curv`)!**
  have heq_curv : ∀ j : Fin d, R j ≤ ((2 : ℝ) ^ (38 : ℕ) / (b ^ 2 * (σ j) ^ 4)) * l j := fun j =>
    stationary_eq_curv hd E hb0 hν S hL1 rfl hm₀ hM₀ heF_sym he_cont hF_deriv hgradRed_deriv
      hhessRed_cont hhessRed_herm hhessRed_bounds hdecay hF_quad hz_quad hB_pd hgrad_z hpsi''_int j
  -- **(3) Equations `eq:liftcost` for stationary law!**
  have hl_nn : ∀ j : Fin d, 0 ≤ l j := fun j =>
    div_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
  have hcost1 : ∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ) ≤ 4 * (s : ℝ) := by
    have hz_int : ∀ j : Fin d, Integrable (fun y : Fin s → ℝ => (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) := fun j =>
      integrable_poly_mul_gaussian hdecay
        (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).pow 2).aestronglyMeasurable
        (C_g := M₀ * (s : ℝ) / S.α j) (k := 2) (by have := S.alpha_pos hd hν j; positivity) fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have ha := hz_quad j y; have hb := hF_quad y; have hα := S.alpha_pos hd hν j
          have h3 : (E.V.mulVec (e y) j) ^ 2 ≤ (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 := by
            have h4 := (le_div_iff₀ hα).mpr (by linarith : (E.V.mulVec (e y) j) ^ 2 * S.α j ≤ (M₀ * (s : ℝ)) * ‖y‖ ^ 2)
            linarith [show (M₀ * (s : ℝ)) * ‖y‖ ^ 2 / S.α j = (M₀ * (s : ℝ) / S.α j) * ‖y‖ ^ 2 by ring]
          exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2) (by positivity))
    have hsum_α_le : (1 / 2 : ℝ) * (∑ j : Fin d, S.α j * l j) ≤ 2 * (s : ℝ) * Real.log 2 := by
      have hpt : ∀ y : Fin s → ℝ,
          (∑ j : Fin d, ((1 / 2 : ℝ) * S.α j) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y))) ≤
            F y * Real.exp (-F y) := fun y => by
        have hsum_eq : ∑ j : Fin d, ((1 / 2 : ℝ) * S.α j) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) =
            ((1 / 2 : ℝ) * ∑ j : Fin d, S.α j * (E.V.mulVec (e y) j) ^ 2) * Real.exp (-F y) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum_eq, hF_eq y]; unfold liftCost
        have hpsi : 0 ≤ ∑ j : Fin d, cutoffPsi L (E.V.mulVec (e y) j / σ j) :=
          Finset.sum_nonneg fun j _ => cutoffPsi_nonneg hL1 _
        have hD_ge : ∑ j : Fin d, S.α j * (E.V.mulVec (e y) j) ^ 2 ≤ dotProduct (e y) (S.D.mulVec (e y)) := by
          rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
          have h1 : dotProduct (e y) ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec (e y)) =
              ∑ j : Fin d, S.α j * (E.V.mulVec (e y) j) ^ 2 := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
          have hΛ : 0 ≤ dotProduct (e y) (E.Λ.mulVec (e y)) := by
            simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (e y)
          linarith
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hint := integral_mono (integrable_finsetSum _ fun j _ => (hz_int j).const_mul _) hF_int hpt
      rw [integral_finsetSum _ fun j _ => (hz_int j).const_mul _] at hint
      have hLHS : ∑ j : Fin d, ∫ y : Fin s → ℝ, ((1 / 2 : ℝ) * S.α j) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) =
          ((1 / 2 : ℝ) * ∑ j : Fin d, S.α j * l j) * Z := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; dsimp only [l, Z]; field_simp [hZ_pos.ne']
      rw [hLHS] at hint
      have hmean_F' : ∫ y : Fin s → ℝ, F y * Real.exp (-F y) ≤ 2 * (s : ℝ) * Real.log 2 * Z := hmean_F
      exact le_of_mul_le_mul_right (hint.trans hmean_F') hZ_pos
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc ∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)
        ≤ ∑ j : Fin d, S.α j * l j := Finset.sum_le_sum fun j _ => by
          rw [S.hα_def, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [S.htStar_nn j]) hd_pos.le) (hl_nn j)
      _ ≤ 4 * (s : ℝ) * Real.log 2 := by linarith
      _ ≤ 4 * (s : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hcost2 : (d : ℝ) * (∑ j : Fin d, R j) ≤
      (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ) := by
    have hterm : ∀ j : Fin d, (d : ℝ) * R j ≤
        ((2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ) * b ^ (-6 : ℤ)) * (priceA (lawU ν j) * l j / (d : ℝ)) := by
      intro j
      have h1 := mul_le_mul_of_nonneg_left (heq_curv j) hd_pos.le
      have hsig4 : (σ j) ^ 4 = b ^ 4 * (d : ℝ) ^ 2 / (priceG (lawU ν j)) ^ 8 := by
        dsimp only [σ, localSigma]
        rw [div_pow, mul_pow, show (Real.sqrt (d : ℝ)) ^ 4 = ((Real.sqrt (d : ℝ)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hd_pos.le, ← pow_mul]
      have h2 : (d : ℝ) * (((2 : ℝ) ^ (38 : ℕ) / (b ^ 2 * (σ j) ^ 4)) * l j) =
          ((2 : ℝ) ^ (38 : ℕ) * b ^ (-6 : ℤ)) * ((priceG (lawU ν j)) ^ 8 * l j / (d : ℝ)) := by
        rw [hsig4, zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]
        have hbne : b ≠ 0 := hb0.ne'
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hgne : (priceG (lawU ν j)) ^ 8 ≠ 0 := (pow_pos (priceG_pos (hu j)) 8).ne'
        field_simp
      rw [h2] at h1
      have hg8 := priceG_pow_eight_le_priceA (hu j)
      have h3 : (priceG (lawU ν j)) ^ 8 * l j / (d : ℝ) ≤
          (10 : ℝ) ^ (10 : ℕ) * (priceA (lawU ν j) * l j / (d : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hg8 (hl_nn j)
        have hdiv := div_le_div_of_nonneg_right hmul hd_pos.le
        linarith [show (10 : ℝ) ^ (10 : ℕ) * priceA (lawU ν j) * l j / (d : ℝ) =
          (10 : ℝ) ^ (10 : ℕ) * (priceA (lawU ν j) * l j / (d : ℝ)) by ring]
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 : ℝ) ^ (38 : ℕ) * b ^ (-6 : ℤ))
        linarith)
    calc (d : ℝ) * ∑ j : Fin d, R j = ∑ j : Fin d, (d : ℝ) * R j := Finset.mul_sum ..
      _ ≤ ∑ j : Fin d, ((2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ) * b ^ (-6 : ℤ)) *
            (priceA (lawU ν j) * l j / (d : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ((2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ) * b ^ (-6 : ℤ)) *
            ∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ ((2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ) * b ^ (-6 : ℤ)) * (4 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hcost1 (by positivity)
      _ = (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ) := by ring
  have hcost3 : ∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ) ≤ γ + (d : ℝ) * (∑ j : Fin d, R j) := by
    let t' : Fin d → ℝ := fun j => S.tStar j + (d : ℝ) * R j
    have ht'_nn : ∀ j, 0 ≤ t' j := fun j => add_nonneg (S.htStar_nn j) (mul_nonneg hd_pos.le (hR_nn j))
    have hK_le : extGamma E K (lawU ν) ≤ extObj E K (lawU ν) t' := extGamma_le_extObj hd E K hu ht'_nn
    have hB_t' : extB E (lawU ν) t' = (d : ℝ) • (S.D + E.Vᵀ * Matrix.diagonal R * E.V) :=
      extB_add_diag hd E S R
    have hDR_pd : (S.D + E.Vᵀ * Matrix.diagonal R * E.V).PosDef := by
      have hVRV : (E.Vᵀ * Matrix.diagonal R * E.V).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_diagonal_iff.mpr hR_nn).conjTranspose_mul_mul_same E.V
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hD_pd.isHermitian.add hVRV.isHermitian, fun v hv => by
        simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
        have h1 : 0 < dotProduct v (S.D.mulVec v) := by
          simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hv
        have h2 : 0 ≤ dotProduct v ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec v) := by
          simpa only [star_trivial] using hVRV.dotProduct_mulVec_nonneg v
        linarith⟩
    have htr_diag : ∀ P : Matrix (Fin d) (Fin d) ℝ,
        (Matrix.diagonal (fun j => priceW (lawU ν j)) * P).trace = ∑ j : Fin d, priceW (lawU ν j) * P j j := fun P => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hPK_eq : E.V * restrictedInv K (extB E (lawU ν) t') * E.Vᵀ =
        (d : ℝ)⁻¹ • (E.V * restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V) * E.Vᵀ) := by
      rw [hB_t', restrictedInv_smul_pos K (posDefOn_of_posDef K hDR_pd) hd_pos, Matrix.mul_smul, Matrix.smul_mul]
    have hPH_eq : E.V * restrictedInv H (extB E (lawU ν) S.tStar) * E.Vᵀ =
        (d : ℝ)⁻¹ • (E.V * restrictedInv H S.D * E.Vᵀ) := by
      have hBD : extB E (lawU ν) S.tStar = (d : ℝ) • S.D := by
        rw [S.hD_def, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hBD, restrictedInv_smul_pos H (posDefOn_of_posDef H hD_pd) hd_pos, Matrix.mul_smul, Matrix.smul_mul]
    have hdiff_obj : extObj E H (lawU ν) S.tStar - extObj E K (lawU ν) t' =
        (∑ j : Fin d, priceW (lawU ν j) *
          (E.V * (restrictedInv H S.D - restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V)) * E.Vᵀ) j j / (d : ℝ)) -
        (d : ℝ) * (∑ j : Fin d, R j) := by
      unfold extObj
      rw [hPH_eq, hPK_eq, htr_diag, htr_diag]
      have htsum : ∑ j : Fin d, t' j = (∑ j : Fin d, S.tStar j) + (d : ℝ) * (∑ j : Fin d, R j) := by
        dsimp only [t']; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htsum]
      have hsub : (∑ j : Fin d, priceW (lawU ν j) * (((d : ℝ)⁻¹ • (E.V * restrictedInv H S.D * E.Vᵀ)) j j)) -
          (∑ j : Fin d, priceW (lawU ν j) * (((d : ℝ)⁻¹ • (E.V * restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V) * E.Vᵀ)) j j)) =
          ∑ j : Fin d, priceW (lawU ν j) *
            (E.V * (restrictedInv H S.D - restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V)) * E.Vᵀ) j j / (d : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, div_eq_mul_inv]
        ring
      linarith
    have hsum_le : ∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ) ≤
        ∑ j : Fin d, priceW (lawU ν j) *
          (E.V * (restrictedInv H S.D - restrictedInv K (S.D + E.Vᵀ * Matrix.diagonal R * E.V)) * E.Vᵀ) j j / (d : ℝ) :=
      Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (heq_second j) (priceW_pos (hu j)).le) hd_pos.le
    dsimp only [γ]; linarith [S.htStar_opt, hK_le, hdiff_obj, hsum_le]
  -- **(4) Equation `eq:weak` for stationary law!**
  have hweak : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ) ≤
      (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by
    have hsum1 : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ) ≤
        (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) +
          b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ))) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have htw := (eq_tailweight_scalar (hu j) hb0 hb1).2
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htw (hl_nn j)) hd_pos.le
      linarith [show (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j)) * l j / (d : ℝ) =
        (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * (priceA (lawU ν j) * l j / (d : ℝ))) +
        (10 : ℝ) ^ (18 : ℕ) * (b ^ 8 * (priceW (lawU ν j) * l j / (d : ℝ))) by ring]
    have hb2_le : b ^ 8 * b ^ (-6 : ℤ) ≤ b⁻¹ := by
      have h1 : b ^ 8 * b ^ (-6 : ℤ) = b ^ 2 := by
        rw [zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]; field_simp [hb0.ne']
      rw [h1]
      have h2 : b ^ 2 ≤ 1 := by nlinarith
      have h3 : 1 ≤ b⁻¹ := (one_le_inv₀ hb0).mpr hb1
      linarith
    have hA_term : b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) ≤ 4 * (b⁻¹ * (s : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hcost1 (inv_nonneg.mpr hb0.le); linarith
    have hW_term : b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ)) ≤
        b ^ 8 * γ + (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * (b⁻¹ * (s : ℝ)) := by
      have h1 : b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ)) ≤
          b ^ 8 * γ + b ^ 8 * ((4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (hcost3.trans (add_le_add le_rfl hcost2)) (by positivity : 0 ≤ b ^ 8)
        linarith
      have h2 : b ^ 8 * ((4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ)) =
          (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * ((b ^ 8 * b ^ (-6 : ℤ)) * (s : ℝ)) := by ring
      rw [h2] at h1
      have h3 : (b ^ 8 * b ^ (-6 : ℤ)) * (s : ℝ) ≤ b⁻¹ * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hb2_le (Nat.cast_nonneg s)
      have h4 : (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * ((b ^ 8 * b ^ (-6 : ℤ)) * (s : ℝ)) ≤
          (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * (b⁻¹ * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hγ_nn : 0 ≤ γ := by
      dsimp only [γ]; linarith [(extGamma_mono_subspace hd E hKH hu).1]
    have hconst : (10 : ℝ) ^ (18 : ℕ) * (4 + 4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) ≤ (10 : ℝ) ^ (42 : ℕ) := by
      norm_num
    have hconst2 : (10 : ℝ) ^ (18 : ℕ) ≤ (10 : ℝ) ^ (42 : ℕ) := by norm_num
    nlinarith [show 0 ≤ b⁻¹ * (s : ℝ) by positivity, show 0 ≤ b ^ 8 * γ by positivity]
  exact ⟨e, F, J, gradRed, hessRed, m₀, M₀, hm₀, hM₀, he_H, hF_eq, hF_min, heF_sym, hF_half,
    hw_stat, he_deriv, hF_deriv, hgradRed_deriv, hhessRed_cont, hhessRed_herm, hhessRed_bounds,
    heq_deriv, hdecay, hZ_pos, hexp_half, hmean_F, heq_second, heq_curv, hcost1, hcost2, hcost3, hweak⟩

private lemma single_mean_pairing_combine {b γ Eνμ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hγ : 0 ≤ γ) (hE : 0 ≤ Eνμ) :
    6 * Real.sqrt (((10 : ℝ) ^ (58 : ℕ) * (b⁻¹ + b ^ 8 * γ)) * Eνμ) + 2000 * 1 * b * Eνμ ≤
      (10 : ℝ) ^ (30 : ℕ) * (b ^ (-2 : ℤ) + b * (γ + Eνμ)) := by
  have h1 : Real.sqrt (((10 : ℝ) ^ (58 : ℕ) * (b⁻¹ + b ^ 8 * γ)) * Eνμ) =
      (10 : ℝ) ^ (29 : ℕ) * Real.sqrt ((b⁻¹ + b ^ 8 * γ) * Eνμ) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity),
      show (10 : ℝ) ^ (58 : ℕ) = ((10 : ℝ) ^ (29 : ℕ)) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hsub : Real.sqrt ((b⁻¹ + b ^ 8 * γ) * Eνμ) ≤ Real.sqrt (b⁻¹ * Eνμ) + Real.sqrt (b ^ 8 * γ * Eνμ) := by
    have hsq : (b⁻¹ + b ^ 8 * γ) * Eνμ ≤ (Real.sqrt (b⁻¹ * Eνμ) + Real.sqrt (b ^ 8 * γ * Eνμ)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (b⁻¹ * Eνμ), Real.sqrt_nonneg (b ^ 8 * γ * Eνμ)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this
  have ha1 : Real.sqrt (b⁻¹ * Eνμ) ≤ (b ^ (-2 : ℤ) + b * Eνμ) / 2 := by
    have hsq : b⁻¹ * Eνμ ≤ ((b ^ (-2 : ℤ) + b * Eνμ) / 2) ^ 2 := by
      have hb_id : b ^ (-2 : ℤ) * (b * Eνμ) = b⁻¹ * Eνμ := by
        rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]; field_simp [hb0.ne']
      nlinarith [sq_nonneg (b ^ (-2 : ℤ) - b * Eνμ)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have ha2 : Real.sqrt (b ^ 8 * γ * Eνμ) ≤ b * (γ + Eνμ) / 2 := by
    have hb4_le : b ^ 4 ≤ b := by
      have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
      nlinarith
    have hsq : b ^ 8 * γ * Eνμ ≤ (b * (γ + Eνμ) / 2) ^ 2 := by
      have h2 : (b ^ 4) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb4_le 2
      have h3 : γ * Eνμ ≤ ((γ + Eνμ) / 2) ^ 2 := by nlinarith [sq_nonneg (γ - Eνμ)]
      have h4 := mul_le_mul h2 h3 (mul_nonneg hγ hE) (sq_nonneg b)
      linarith [show b ^ 8 * γ * Eνμ = (b ^ 4) ^ 2 * (γ * Eνμ) by ring,
        show b ^ 2 * ((γ + Eνμ) / 2) ^ 2 = (b * (γ + Eνμ) / 2) ^ 2 by ring]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hrt : Real.sqrt (((10 : ℝ) ^ (58 : ℕ) * (b⁻¹ + b ^ 8 * γ)) * Eνμ) ≤
      (10 : ℝ) ^ (29 : ℕ) * ((b ^ (-2 : ℤ) + b * Eνμ) / 2 + b * (γ + Eνμ) / 2) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb_inv_nn : 0 ≤ b ^ (-2 : ℤ) := by positivity
  have hbγ_nn : 0 ≤ b * γ := mul_nonneg hb0.le hγ
  have hbE_nn : 0 ≤ b * Eνμ := mul_nonneg hb0.le hE
  linarith [mul_le_mul_of_nonneg_left hrt (by norm_num : (0 : ℝ) ≤ 6),
    show 6 * ((10 : ℝ) ^ (29 : ℕ) * ((b ^ (-2 : ℤ) + b * Eνμ) / 2 + b * (γ + Eνμ) / 2)) + 2000 * 1 * b * Eνμ =
      (3 * (10 : ℝ) ^ (29 : ℕ)) * b ^ (-2 : ℤ) + (3 * (10 : ℝ) ^ (29 : ℕ)) * (b * γ) +
      (6 * (10 : ℝ) ^ (29 : ℕ) + 2000) * (b * Eνμ) by ring,
    show (10 : ℝ) ^ (30 : ℕ) * (b ^ (-2 : ℤ) + b * (γ + Eνμ)) =
      (10 : ℝ) ^ (30 : ℕ) * b ^ (-2 : ℤ) + (10 : ℝ) ^ (30 : ℕ) * (b * γ) + (10 : ℝ) ^ (30 : ℕ) * (b * Eνμ) by ring]

/-- **Proposition 5 (Single-Input Part, Equation `eq:one`) — UNCONDITIONAL FOR ALL `d ≥ 1`!**
For EVERY `d ≥ 1`, nested subspaces `K ≤ H ≤ ℝ^m`, `d^{-1/32} ≤ b ≤ 1`, probability law `ν`,
and single input `v ∈ H` with `extStarNorm E v ≤ 1`:
there exists a representative `e ∈ H` modulo `K` (`e - v ∈ K`) such that:
1. `√(eᵀ E.Λ e) ≤ 50`;
2. for EVERY probability law `μ`,
   `|(lawMean μ - lawMean ν) ⬝ᵥ (E.V *ᵥ e)| ≤ 10^{30} * costIb E b H K ν μ / √d`!
(Zero rank restriction, zero `d₀` tail!) -/
theorem prop_local_single {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {v : Fin m → ℝ} (hvH : v ∈ H) (hv_norm : extStarNorm E v ≤ 1) :
    ∃ e : Fin m → ℝ,
      e ∈ H ∧ e - v ∈ K ∧
      Real.sqrt (dotProduct e (E.Λ.mulVec e)) ≤ 50 ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
          (10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν μ / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  -- Case 1: Bounded dimension `d < 2 ^ 32` — take `e = v` directly!
  by_cases hd_small : d < 2 ^ 32
  · refine ⟨v, hvH, by rw [sub_self]; exact K.zero_mem, ?_, ?_⟩
    · exact ((le_max_right _ _).trans hv_norm).trans (by norm_num)
    · intro μ hμ
      have hVinf : ∀ j : Fin d, |E.V.mulVec v j| ≤ 1 :=
        (extOutputInf_le_iff zero_le_one).mp ((le_max_left _ _).trans hv_norm)
      have hdot_le2 : |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec v)| ≤ 2 := by
        unfold dotProduct
        calc |∑ j : Fin d, (lawMean μ j - lawMean ν j) * E.V.mulVec v j|
            ≤ ∑ j : Fin d, |(lawMean μ j - lawMean ν j) * E.V.mulVec v j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin d, (|lawMean μ j| + |lawMean ν j|) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              calc |lawMean μ j - lawMean ν j| * |E.V.mulVec v j|
                  ≤ |lawMean μ j - lawMean ν j| * 1 := mul_le_mul_of_nonneg_left (hVinf j) (abs_nonneg _)
                _ ≤ |lawMean μ j| + |lawMean ν j| := by rw [mul_one]; exact abs_sub _ _
          _ = (∑ j : Fin d, |lawMean μ j|) + (∑ j : Fin d, |lawMean ν j|) := Finset.sum_add_distrib
          _ ≤ 1 + 1 := by
              have hsum1 : ∀ {p : Fin d × Bool → ℝ}, IsProbVec p → ∑ j : Fin d, |lawMean p j| ≤ 1 := fun {p} hp => by
                calc ∑ j : Fin d, |p (j, true) - p (j, false)|
                    ≤ ∑ j : Fin d, (p (j, true) + p (j, false)) := Finset.sum_le_sum fun j _ => by
                      rw [abs_le]; constructor <;> linarith [hp.1 (j, true), hp.1 (j, false)]
                  _ = ∑ x : Fin d × Bool, p x := by rw [Fintype.sum_prod_type]; simp
                  _ = 1 := hp.2
              exact add_le_add (hsum1 hμ) (hsum1 hν)
          _ = 2 := by norm_num
      have hcost_ge1 : 1 ≤ costIb E b H K ν μ := by
        unfold costIb
        have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
          rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
          exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith)
        have hgam_nn : 0 ≤ extGamma E H (lawU ν) - extGamma E K (lawU ν) := by
          linarith [(extGamma_mono_subspace hd E hKH hu).1]
        have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
        nlinarith
      have hsd_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by
        have hd_le : (d : ℝ) ≤ ((2 : ℝ) ^ (16 : ℕ)) ^ 2 := by
          have : (d : ℝ) ≤ (2 ^ 32 : ℕ) := by exact_mod_cast hd_small.le
          push_cast at this; linarith [show ((2 : ℝ) ^ (16 : ℕ)) ^ 2 = (2 : ℝ) ^ (32 : ℕ) by norm_num]
        have := Real.sqrt_le_sqrt hd_le
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [le_div_iff₀ hsd_pos]
      calc |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec v)| * Real.sqrt (d : ℝ)
          ≤ 2 * (2 : ℝ) ^ (16 : ℕ) := mul_le_mul hdot_le2 hsd_le hsd_pos.le (by norm_num)
        _ ≤ (10 : ℝ) ^ (30 : ℕ) * 1 := by norm_num
        _ ≤ (10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν μ :=
            mul_le_mul_of_nonneg_left hcost_ge1 (by positivity)
  -- Case 2: Large dimension `d ≥ 2 ^ 32` (`min_j σ_j ≥ 4`) — minimum-cost lift!
  · push Not at hd_small
    obtain ⟨S⟩ := exists_localSetup hd E H b hν
    let L := cutoffScale d
    let σ := localSigma b (lawU ν)
    have hL_big : (2 : ℝ) ^ (272 : ℕ) ≤ L := cutoffScale_ge hd
    have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hL_big
    have hL0 : 0 ≤ L := zero_le_one.trans hL1
    have hL100k : (100000 : ℝ) ≤ L :=
      ((by norm_num : (100000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega : 20 ≤ 272))).trans hL_big
    have hσ_ge4 : ∀ j, 4 ≤ σ j := fun j => localSigma_ge_four hd_small hb_lo hν j
    have hσ_pos : ∀ j, 0 < σ j := fun j => lt_of_lt_of_le (by norm_num) (hσ_ge4 j)
    have hD_pd : S.D.PosDef := S.D_posDef hd hν
    obtain ⟨hf_even, _, hf_deriv, hgrad_deriv, hhess_cont, hhess_herm, m₀, M₀, hm₀, hM₀, hspec⟩ :=
      liftCost_deriv_and_bounds E.V hD_pd hL1 hσ_pos
    obtain ⟨eFn, F, _, _, _, heF_prop, hF_min, _, hw_stat, _, _, _, _, _, _, _, _, _, _⟩ :=
      fiberMin_derivative hKH hm₀ hM₀ hf_even hf_deriv hgrad_deriv hhess_cont hhess_herm
        (fun x _ v _ => hspec x v)
    have he_H : ∀ y, eFn y ∈ H ∧ (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec (eFn y) = y :=
      fun y => ⟨(heF_prop y).1, (heF_prop y).2.1⟩
    have hF_eq : ∀ y, F y = liftCost E.V S.D L σ (eFn y) := fun y => (heF_prop y).2.2
    obtain ⟨hUU, hWW, hWU, hU_mem, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
    let Horth := H ⊓ euclidOrthComp K
    let U := subspaceBasisMat Horth
    let W := subspaceBasisMat K
    obtain ⟨y₀, w₀, hv_split⟩ := hsurj v hvH
    let e : Fin m → ℝ := eFn y₀
    have heH : e ∈ H := (he_H y₀).1
    have he_sub_v : e - v ∈ K := by
      -- Since `Uᵀ e = y₀ = Uᵀ v`, `e - v ∈ H` is orthogonal to `Horth`, hence in `K`!
      obtain ⟨y₁, w₁, he_split⟩ := hsurj e heH
      have hUW : Uᵀ * W = 0 := by
        have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
      have hy₁ : y₁ = y₀ := by
        have h1 := (he_H y₀).2
        dsimp only [e] at he_split
        rw [← he_split, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, hUW,
          Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at h1
        exact h1
      subst hy₁
      have hdiff : e - v = W.mulVec (w₁ - w₀) := by
        rw [← he_split, ← hv_split, Matrix.mulVec_sub]; abel
      rw [hdiff]; exact hW_mem _
    -- Step 1: Cost bound `liftCost e ≤ liftCost v ≤ 1217`!
    have hVinf : ∀ j : Fin d, |E.V.mulVec v j| ≤ 1 :=
      (extOutputInf_le_iff zero_le_one).mp ((le_max_left _ _).trans hv_norm)
    have hcost_e : liftCost E.V S.D L σ e ≤ 1217 := by
      have h1 : liftCost E.V S.D L σ e ≤ liftCost E.V S.D L σ v := by
        rw [← hF_eq y₀, ← hv_split]; exact hF_min y₀ w₀
      have hpsi_v : ∑ j : Fin d, cutoffPsi L (E.V.mulVec v j / σ j) = 0 :=
        Finset.sum_eq_zero fun j _ => cutoffPsi_eq_zero_of_abs_le_half hL0 (by
          rw [abs_div, abs_of_pos (hσ_pos j), div_le_iff₀ (hσ_pos j)]
          linarith [hVinf j, hσ_ge4 j])
      have h2 : liftCost E.V S.D L σ v ≤ 1217 := by
        unfold liftCost; rw [hpsi_v, add_zero]
        linarith [S.quad_D_le_of_starNorm hd hν hv_norm]
      exact h1.trans h2
    -- Step 2: `eᵀ D e ≤ 2434`, `√(eᵀ Λ e) ≤ 50`, and `|z_j| / σ_j ≤ 1 - 10^{-5}`!
    let z : Fin d → ℝ := E.V.mulVec e
    have heDe : dotProduct e (S.D.mulVec e) ≤ 2434 := by
      unfold liftCost at hcost_e
      have hpsi_nn : 0 ≤ ∑ j : Fin d, cutoffPsi L (z j / σ j) :=
        Finset.sum_nonneg fun j _ => cutoffPsi_nonneg hL1 _
      linarith
    have heΛ : Real.sqrt (dotProduct e (E.Λ.mulVec e)) ≤ 50 := by
      have h1 : dotProduct e (E.Λ.mulVec e) ≤ dotProduct e (S.D.mulVec e) := by
        rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
        have hV_nn : 0 ≤ dotProduct e ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec e) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_nonneg fun j _ => by nlinarith [S.alpha_pos hd hν j, sq_nonneg (E.V.mulVec e j)]
        linarith
      have h2 : dotProduct e (E.Λ.mulVec e) ≤ (50 : ℝ) ^ 2 := by linarith [show (2434 : ℝ) ≤ 50 ^ 2 by norm_num]
      have hrt := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by norm_num)] at hrt
    have hz_sub_one : ∀ j : Fin d, |z j| / σ j ≤ 1 - (10 : ℝ) ^ (-5 : ℤ) := by
      intro j
      by_contra hgt; push Not at hgt
      have hpsi_ge : (4000000 : ℝ) ≤ cutoffPsi L (|z j| / σ j) := by
        have hmono : cutoffPsi L (1 - (10 : ℝ) ^ (-5 : ℤ)) ≤ cutoffPsi L (|z j| / σ j) := by
          have hm : MonotoneOn (cutoffPsi L) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_cutoffPsi hL1).continuousOn
              (fun x _ => (hasDerivAt_cutoffPsi hL1 x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [(hasDerivAt_cutoffPsi hL1 x).deriv]
                exact cutoffPsi'_nonneg hL0 (Set.mem_Ioi.mp (by simpa [interior_Ici] using hx)).le)
          exact hm (by norm_num) (div_nonneg (abs_nonneg _) (hσ_pos j).le) hgt.le
        exact (cutoffPsi_near_one_ge hL100k).trans hmono
      have hpsi_le : cutoffPsi L (|z j| / σ j) ≤ liftCost E.V S.D L σ e := by
        have heq : cutoffPsi L (|z j| / σ j) = cutoffPsi L (z j / σ j) := by
          rcases le_or_gt 0 (z j) with hz0 | hz0
          · rw [abs_of_nonneg hz0]
          · rw [abs_of_neg hz0, neg_div, cutoffPsi_even]
        rw [heq]; unfold liftCost
        have hq_nn : 0 ≤ dotProduct e (S.D.mulVec e) := by
          simpa only [star_trivial] using hD_pd.posSemidef.dotProduct_mulVec_nonneg e
        have hterm := Finset.single_le_sum (f := fun i => cutoffPsi L (z i / σ i))
          (fun i _ => cutoffPsi_nonneg hL1 _) (Finset.mem_univ j)
        linarith
      linarith
    -- Step 3: Define `R_j`, prove `eq:curv`, `D' e = liftGrad e`, `eᵀ D' e ≤ 4868`, `eq:second`, `eq:liftcost`, `eq:weak`!
    let R : Fin d → ℝ := fun j =>
      if z j = 0 then 0 else (σ j)⁻¹ ^ 2 * (cutoffPsi' L (|z j| / σ j) / (|z j| / σ j))
    have hR_nn : ∀ j, 0 ≤ R j := fun j => by
      dsimp only [R]; split_ifs
      · exact le_rfl
      · have hσp := hσ_pos j
        exact mul_nonneg (sq_nonneg _) (div_nonneg (cutoffPsi'_nonneg hL0 (by positivity)) (by positivity))
    have hR_curv : ∀ j, R j ≤ (10 : ℝ) ^ (21 : ℕ) * (σ j)⁻¹ ^ 4 * (z j) ^ 2 := fun j => by
      dsimp only [R]; split_ifs with h0
      · positivity
      · have hcube := cutoffPsi'_le_cube_near_one hL100k (div_nonneg (abs_nonneg _) (hσ_pos j).le) (hz_sub_one j)
        have ht_pos : 0 < |z j| / σ j := div_pos (abs_pos.mpr h0) (hσ_pos j)
        have hdiv : cutoffPsi' L (|z j| / σ j) / (|z j| / σ j) ≤ (10 : ℝ) ^ (21 : ℕ) * (|z j| / σ j) ^ 2 := by
          rw [div_le_iff₀ ht_pos]
          exact hcube.trans_eq (by ring)
        have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (σ j)⁻¹)
        refine hmul.trans_eq ?_
        rw [div_pow, sq_abs, div_eq_mul_inv, inv_pow]; ring
    have hR_mul_z : ∀ j, R j * z j = cutoffPsi' L (z j / σ j) / σ j := fun j => by
      dsimp only [R]; split_ifs with h0
      · rw [h0, zero_mul, zero_div, cutoffPsi'_zero, zero_div]
      · have hσne : σ j ≠ 0 := (hσ_pos j).ne'
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have habs : |z j| = -z j := abs_of_neg hneg
          rw [habs, neg_div, cutoffPsi'_odd]
          field_simp [hσne, h0]
        · have habs : |z j| = z j := abs_of_pos hpos
          rw [habs]; field_simp [hσne, h0]
    have hR_zero_half : ∀ j, |z j| < σ j / 2 → R j = 0 := fun j hlt => by
      dsimp only [R]; split_ifs with h0
      · rfl
      · have habs : |(|z j| / σ j)| ≤ 1 / 2 := by
          rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (hσ_pos j).le), div_le_iff₀ (hσ_pos j)]; linarith
        rw [cutoffPsi'_eq_zero_of_abs_le_half hL0 habs, zero_div, mul_zero]
    let D' : Matrix (Fin m) (Fin m) ℝ := S.D + E.Vᵀ * Matrix.diagonal R * E.V
    have hD'_pd : D'.PosDef := by
      have hVRV : (E.Vᵀ * Matrix.diagonal R * E.V).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.posSemidef_diagonal_iff.mpr hR_nn).conjTranspose_mul_mul_same E.V
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hD_pd.isHermitian.add hVRV.isHermitian, fun x hx => by
        simp only [star_trivial, D', Matrix.add_mulVec, dotProduct_add]
        have h1 : 0 < dotProduct x (S.D.mulVec x) := by
          simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hx
        have h2 : 0 ≤ dotProduct x ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec x) := by
          simpa only [star_trivial] using hVRV.dotProduct_mulVec_nonneg x
        linarith⟩
    have hD'e_eq : D'.mulVec e = liftGrad E.V S.D L σ e := by
      dsimp only [D', liftGrad]
      rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; congr 1; ext j
      simp only [Matrix.mulVec_diagonal]; exact hR_mul_z j
    have hK_orth : ∀ k ∈ K, dotProduct k (D'.mulVec e) = 0 := by
      intro k hk
      obtain ⟨_, _, hW_surj⟩ := subspaceBasisMat_orthonormal K
      obtain ⟨wk, rfl⟩ := hW_surj k hk
      rw [hD'e_eq, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hw_stat y₀, zero_dotProduct]
    -- `eᵀ D' e = vᵀ D' e ≤ 2434 + (1/2) eᵀ (Vᵀ R V) e`, hence `eᵀ D' e ≤ 4868`!
    have heD'e : dotProduct e (D'.mulVec e) ≤ 4868 := by
      have heq_v : dotProduct e (D'.mulVec e) = dotProduct v (D'.mulVec e) := by
        have h0 := hK_orth (e - v) he_sub_v
        rw [sub_dotProduct] at h0; linarith
      have hvDe : dotProduct v (S.D.mulVec e) ≤ 2434 := by
        have hdiff_nn : 0 ≤ dotProduct (v - e) (S.D.mulVec (v - e)) := by
          simpa only [star_trivial] using hD_pd.posSemidef.dotProduct_mulVec_nonneg (v - e)
        have hsym : dotProduct e (S.D.mulVec v) = dotProduct v (S.D.mulVec e) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
            hD_pd.isHermitian.eq, dotProduct_comm]
        have hexp : dotProduct (v - e) (S.D.mulVec (v - e)) =
            dotProduct v (S.D.mulVec v) - 2 * dotProduct v (S.D.mulVec e) + dotProduct e (S.D.mulVec e) := by
          rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
        linarith [S.quad_D_le_of_starNorm hd hν hv_norm, heDe]
      have hvRe : dotProduct v ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) ≤
          (1 / 2 : ℝ) * dotProduct e ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) := by
        have hL : dotProduct v ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) =
            ∑ j : Fin d, R j * E.V.mulVec v j * z j := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal, z]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hR : dotProduct e ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) =
            ∑ j : Fin d, R j * (z j) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal, z]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hL, hR, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hlt : |z j| < σ j / 2
        · rw [hR_zero_half j hlt]; simp
        · push Not at hlt
          have h1 : |E.V.mulVec v j| ≤ (1 / 2 : ℝ) * |z j| := by linarith [hVinf j, hσ_ge4 j]
          have h2 : E.V.mulVec v j * z j ≤ (1 / 2 : ℝ) * (z j) ^ 2 := by
            calc E.V.mulVec v j * z j ≤ |E.V.mulVec v j * z j| := le_abs_self _
              _ = |E.V.mulVec v j| * |z j| := abs_mul _ _
              _ ≤ ((1 / 2 : ℝ) * |z j|) * |z j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ = (1 / 2 : ℝ) * (z j) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
          have := mul_le_mul_of_nonneg_left h2 (hR_nn j)
          linarith
      have hD'e_split : dotProduct v (D'.mulVec e) =
          dotProduct v (S.D.mulVec e) + dotProduct v ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) := by
        dsimp only [D']; rw [Matrix.add_mulVec, dotProduct_add]
      have heD'e_split : dotProduct e (D'.mulVec e) =
          dotProduct e (S.D.mulVec e) + dotProduct e ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec e) := by
        dsimp only [D']; rw [Matrix.add_mulVec, dotProduct_add]
      have heDe_nn : 0 ≤ dotProduct e (S.D.mulVec e) := by
        simpa only [star_trivial] using hD_pd.posSemidef.dotProduct_mulVec_nonneg e
      linarith
    -- Step 4: Single-input `eq:second` via 10-line `D'`-orthogonality + Cauchy–Schwarz!
    have heq_second_1 : ∀ j : Fin d,
        (z j) ^ 2 ≤ 4868 * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j := by
      intro j
      let vj : Fin m → ℝ := E.Vᵀ.mulVec (Pi.single j 1)
      let pH : Fin m → ℝ := (restrictedInv H D').mulVec vj
      let pK : Fin m → ℝ := (restrictedInv K D').mulVec vj
      let h₁ : Fin m → ℝ := pH - pK
      obtain ⟨_, _, hH_mem, hH_eq, _, _⟩ := restrictedInv_props (posDefOn_of_posDef H hD'_pd)
      obtain ⟨_, _, hK_mem, hK_eq, _, _⟩ := restrictedInv_props (posDefOn_of_posDef K hD'_pd)
      have hpair : dotProduct h₁ (D'.mulVec e) = z j := by
        dsimp only [h₁, pH, pK]
        rw [sub_dotProduct, hK_orth _ (hK_mem vj), sub_zero]
        have hsym : dotProduct ((restrictedInv H D').mulVec vj) (D'.mulVec e) =
            dotProduct e (D'.mulVec ((restrictedInv H D').mulVec vj)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
            hD'_pd.isHermitian.eq, dotProduct_comm]
        rw [hsym, hH_eq e heH vj]
        dsimp only [vj, z]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, Pi.single_apply]
      have hquad_h1 : dotProduct h₁ (D'.mulVec h₁) =
          (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j := by
        have hHH : dotProduct pH (D'.mulVec pH) = dotProduct pH vj := hH_eq pH (hH_mem vj) vj
        have hKH_eq : dotProduct pK (D'.mulVec pH) = dotProduct pK vj := hH_eq pK (hKH (hK_mem vj)) vj
        have hKK : dotProduct pK (D'.mulVec pK) = dotProduct pK vj := hK_eq pK (hK_mem vj) vj
        have hsym : dotProduct pH (D'.mulVec pK) = dotProduct pK (D'.mulVec pH) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
            hD'_pd.isHermitian.eq, dotProduct_comm]
        have h1 : dotProduct h₁ (D'.mulVec h₁) = dotProduct vj (pH - pK) := by
          dsimp only [h₁]
          rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hHH, hsym, hKH_eq, hKK,
            dotProduct_sub, dotProduct_comm vj pH, dotProduct_comm vj pK]
          ring
        rw [h1]
        have h2 : dotProduct vj (pH - pK) =
            dotProduct (Pi.single j (1 : ℝ)) ((E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ).mulVec (Pi.single j 1)) := by
          symm; dsimp only [pH, pK, vj]
          rw [← Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [h2]; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hcs := psd_cauchy_schwarz hD'_pd.posSemidef h₁ e
      rw [hpair, hquad_h1] at hcs
      have hH_anti : (E.V * restrictedInv H D' * E.Vᵀ) j j ≤ (E.V * restrictedInv H S.D * E.Vᵀ) j j := by
        have hBge : ∀ x ∈ H, dotProduct x (S.D.mulVec x) ≤ dotProduct x (D'.mulVec x) := fun x _ => by
          dsimp only [D']; rw [Matrix.add_mulVec, dotProduct_add]
          have hVRV : (E.Vᵀ * Matrix.diagonal R * E.V).PosSemidef := by
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
            exact (Matrix.posSemidef_diagonal_iff.mpr hR_nn).conjTranspose_mul_mul_same E.V
          have hnn : 0 ≤ dotProduct x ((E.Vᵀ * Matrix.diagonal R * E.V).mulVec x) := by
            simpa only [star_trivial] using hVRV.dotProduct_mulVec_nonneg x
          linarith
        have hanti := restrictedInv_antitone_matrix (posDefOn_of_posDef H hD_pd) (posDefOn_of_posDef H hD'_pd) hBge vj
        have hrew : ∀ P : Matrix (Fin m) (Fin m) ℝ, (E.V * P * E.Vᵀ) j j = dotProduct vj (P.mulVec vj) := fun P => by
          have h := (show dotProduct (Pi.single j (1 : ℝ)) ((E.V * P * E.Vᵀ).mulVec (Pi.single j 1)) =
              dotProduct vj (P.mulVec vj) by
            dsimp only [vj]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose])
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
        rw [hrew, hrew]; exact hanti
      have hdiff_le : (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j ≤
          (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; linarith
      have hquad_nn : 0 ≤ (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j := by
        rw [← hquad_h1]; simpa only [star_trivial] using hD'_pd.posSemidef.dotProduct_mulVec_nonneg h₁
      calc (z j) ^ 2 ≤ (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j * dotProduct e (D'.mulVec e) := hcs
        _ ≤ (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j * 4868 :=
            mul_le_mul_of_nonneg_left heD'e hquad_nn
        _ = 4868 * (E.V * (restrictedInv H D' - restrictedInv K D') * E.Vᵀ) j j := mul_comm _ _
        _ ≤ 4868 * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j :=
            mul_le_mul_of_nonneg_left hdiff_le (by norm_num)
    -- Step 5: Single-input `eq:liftcost`, `eq:weak`, and `eq:mean` → `eq:one`!
    have hA_sum : ∑ j : Fin d, priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ) ≤ 2434 := by
      have h1 : ∑ j : Fin d, S.α j * (z j) ^ 2 ≤ dotProduct e (S.D.mulVec e) := by
        rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
        have hV : dotProduct e ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec e) =
            ∑ j : Fin d, S.α j * (z j) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal, z]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hΛ : 0 ≤ dotProduct e (E.Λ.mulVec e) := by
          simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg e
        linarith
      calc ∑ j : Fin d, priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)
          ≤ ∑ j : Fin d, S.α j * (z j) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [S.hα_def, mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [S.htStar_nn j]) hd_pos.le) (sq_nonneg _)
        _ ≤ 2434 := h1.trans heDe
    have hdR_sum : (d : ℝ) * ∑ j : Fin d, R j ≤ (2434 * (10 : ℝ) ^ (31 : ℕ)) * b ^ (-6 : ℤ) := by
      have hb4_le6 : b ^ (-4 : ℤ) ≤ b ^ (-6 : ℤ) := by
        rw [zpow_neg, zpow_neg, show b ^ (4 : ℤ) = b ^ 4 by rfl, show b ^ (6 : ℤ) = b ^ 6 by rfl]
        exact inv_anti₀ (pow_pos hb0 6) (by
          have : b ^ 6 = b ^ 4 * b ^ 2 := by ring
          have hb2 : b ^ 2 ≤ 1 := by nlinarith
          rw [this]; nlinarith [pow_nonneg hb0.le 4])
      have hterm : ∀ j : Fin d, (d : ℝ) * R j ≤
          ((10 : ℝ) ^ (31 : ℕ) * b ^ (-6 : ℤ)) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) := fun j => by
        have h1 := mul_le_mul_of_nonneg_left (hR_curv j) hd_pos.le
        have hsig4 : (σ j) ^ 4 = b ^ 4 * (d : ℝ) ^ 2 / (priceG (lawU ν j)) ^ 8 := by
          dsimp only [σ, localSigma]
          rw [div_pow, mul_pow, show (Real.sqrt (d : ℝ)) ^ 4 = ((Real.sqrt (d : ℝ)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hd_pos.le, ← pow_mul]
        have h2 : (d : ℝ) * ((10 : ℝ) ^ (21 : ℕ) * (σ j)⁻¹ ^ 4 * (z j) ^ 2) =
            ((10 : ℝ) ^ (21 : ℕ) * b ^ (-4 : ℤ)) * ((priceG (lawU ν j)) ^ 8 * (z j) ^ 2 / (d : ℝ)) := by
          rw [inv_pow, hsig4, zpow_neg, show b ^ (4 : ℤ) = b ^ 4 by rfl]
          have hbne : b ≠ 0 := hb0.ne'
          have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hgne : (priceG (lawU ν j)) ^ 8 ≠ 0 := (pow_pos (priceG_pos (hu j)) 8).ne'
          field_simp
        rw [h2] at h1
        have hg8 := priceG_pow_eight_le_priceA (hu j)
        have h3 : (priceG (lawU ν j)) ^ 8 * (z j) ^ 2 / (d : ℝ) ≤
            (10 : ℝ) ^ (10 : ℕ) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) := by
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg8 (sq_nonneg _)) hd_pos.le
        calc (d : ℝ) * R j
            ≤ ((10 : ℝ) ^ (21 : ℕ) * b ^ (-4 : ℤ)) * ((10 : ℝ) ^ (10 : ℕ) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ))) :=
              h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = ((10 : ℝ) ^ (31 : ℕ) * b ^ (-4 : ℤ)) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) := by ring
          _ ≤ ((10 : ℝ) ^ (31 : ℕ) * b ^ (-6 : ℤ)) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4_le6 (by positivity))
                (div_nonneg (mul_nonneg (priceA_pos (hu j)).le (sq_nonneg _)) hd_pos.le)
      calc (d : ℝ) * ∑ j : Fin d, R j = ∑ j : Fin d, (d : ℝ) * R j := Finset.mul_sum ..
        _ ≤ ∑ j : Fin d, ((10 : ℝ) ^ (31 : ℕ) * b ^ (-6 : ℤ)) * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ((10 : ℝ) ^ (31 : ℕ) * b ^ (-6 : ℤ)) * ∑ j : Fin d, priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ) :=
            (Finset.mul_sum ..).symm
        _ ≤ ((10 : ℝ) ^ (31 : ℕ) * b ^ (-6 : ℤ)) * 2434 := mul_le_mul_of_nonneg_left hA_sum (by positivity)
        _ = (2434 * (10 : ℝ) ^ (31 : ℕ)) * b ^ (-6 : ℤ) := by ring
    let γ : ℝ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith [(extGamma_mono_subspace hd E hKH hu).1]
    have hW_sum : ∑ j : Fin d, priceW (lawU ν j) * (z j) ^ 2 / (d : ℝ) ≤
        4868 * (γ + (d : ℝ) * ∑ j : Fin d, R j) := by
      let t' : Fin d → ℝ := fun j => S.tStar j + (d : ℝ) * R j
      have ht'_nn : ∀ j, 0 ≤ t' j := fun j => add_nonneg (S.htStar_nn j) (mul_nonneg hd_pos.le (hR_nn j))
      have hK_le : extGamma E K (lawU ν) ≤ extObj E K (lawU ν) t' := extGamma_le_extObj hd E K hu ht'_nn
      have htr_diag : ∀ P : Matrix (Fin d) (Fin d) ℝ,
          (Matrix.diagonal (fun j => priceW (lawU ν j)) * P).trace = ∑ j : Fin d, priceW (lawU ν j) * P j j := fun P => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hPK_eq : E.V * restrictedInv K (extB E (lawU ν) t') * E.Vᵀ =
          (d : ℝ)⁻¹ • (E.V * restrictedInv K D' * E.Vᵀ) := by
        rw [extB_add_diag hd E S R, restrictedInv_smul_pos K (posDefOn_of_posDef K hD'_pd) hd_pos,
          Matrix.mul_smul, Matrix.smul_mul]
      have hPH_eq : E.V * restrictedInv H (extB E (lawU ν) S.tStar) * E.Vᵀ =
          (d : ℝ)⁻¹ • (E.V * restrictedInv H S.D * E.Vᵀ) := by
        have hBD : extB E (lawU ν) S.tStar = (d : ℝ) • S.D := by
          rw [S.hD_def, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
        rw [hBD, restrictedInv_smul_pos H (posDefOn_of_posDef H hD_pd) hd_pos, Matrix.mul_smul, Matrix.smul_mul]
      have hdiff_obj : extObj E H (lawU ν) S.tStar - extObj E K (lawU ν) t' =
          (∑ j : Fin d, priceW (lawU ν j) * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j / (d : ℝ)) -
          (d : ℝ) * (∑ j : Fin d, R j) := by
        unfold extObj
        rw [hPH_eq, hPK_eq, htr_diag, htr_diag]
        have htsum : ∑ j : Fin d, t' j = (∑ j : Fin d, S.tStar j) + (d : ℝ) * (∑ j : Fin d, R j) := by
          dsimp only [t']; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [htsum]
        have hsub : (∑ j : Fin d, priceW (lawU ν j) * (((d : ℝ)⁻¹ • (E.V * restrictedInv H S.D * E.Vᵀ)) j j)) -
            (∑ j : Fin d, priceW (lawU ν j) * (((d : ℝ)⁻¹ • (E.V * restrictedInv K D' * E.Vᵀ)) j j)) =
            ∑ j : Fin d, priceW (lawU ν j) * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j / (d : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, div_eq_mul_inv]
          ring
        linarith
      have hsum_le : ∑ j : Fin d, priceW (lawU ν j) * (z j) ^ 2 / (d : ℝ) ≤
          4868 * ∑ j : Fin d, priceW (lawU ν j) * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (heq_second_1 j) (priceW_pos (hu j)).le) hd_pos.le
        linarith [show 4868 * (priceW (lawU ν j) * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j / (d : ℝ)) =
          priceW (lawU ν j) * (4868 * (E.V * (restrictedInv H S.D - restrictedInv K D') * E.Vᵀ) j j) / (d : ℝ) by ring]
      dsimp only [γ]; linarith [S.htStar_opt, hK_le, hdiff_obj, hsum_le]
    let D₀ : ℝ := (10 : ℝ) ^ (58 : ℕ) * (b⁻¹ + b ^ 8 * γ)
    have hD₀_nn : 0 ≤ D₀ := by dsimp only [D₀]; positivity
    have hweak_1 : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) ≤ D₀ := by
      have hsum1 : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) ≤
          (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) +
            b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * (z j) ^ 2 / (d : ℝ))) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have htw := (eq_tailweight_scalar (hu j) hb0 hb1).2
        have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htw (sq_nonneg (z j))) hd_pos.le
        linarith [show (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j)) * (z j) ^ 2 / (d : ℝ) =
          (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * (priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ))) +
          (10 : ℝ) ^ (18 : ℕ) * (b ^ 8 * (priceW (lawU ν j) * (z j) ^ 2 / (d : ℝ))) by ring]
      have hb2_le : b ^ 8 * b ^ (-6 : ℤ) ≤ b⁻¹ := by
        have h1 : b ^ 8 * b ^ (-6 : ℤ) = b ^ 2 := by
          rw [zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]; field_simp [hb0.ne']
        rw [h1]; nlinarith [(one_le_inv₀ hb0).mpr hb1]
      have hA_t : b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * (z j) ^ 2 / (d : ℝ)) ≤ 2434 * b⁻¹ := by
        have := mul_le_mul_of_nonneg_left hA_sum (inv_nonneg.mpr hb0.le); linarith
      have hW_t : b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * (z j) ^ 2 / (d : ℝ)) ≤
          4868 * (b ^ 8 * γ) + (4868 * 2434 * (10 : ℝ) ^ (31 : ℕ)) * b⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_left (hW_sum.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdR_sum) (by norm_num)))
          (by positivity : 0 ≤ b ^ 8)
        have h2 : b ^ 8 * (4868 * (γ + (2434 * (10 : ℝ) ^ (31 : ℕ)) * b ^ (-6 : ℤ))) =
            4868 * (b ^ 8 * γ) + (4868 * 2434 * (10 : ℝ) ^ (31 : ℕ)) * (b ^ 8 * b ^ (-6 : ℤ)) := by ring
        rw [h2] at h1
        nlinarith [mul_le_mul_of_nonneg_left hb2_le (by positivity : 0 ≤ (4868 * 2434 * (10 : ℝ) ^ (31 : ℕ) : ℝ))]
      dsimp only [D₀]
      have hc1 : (10 : ℝ) ^ (18 : ℕ) * (2434 + 4868 * 2434 * (10 : ℝ) ^ (31 : ℕ)) ≤ (10 : ℝ) ^ (58 : ℕ) := by norm_num
      have hc2 : (10 : ℝ) ^ (18 : ℕ) * 4868 ≤ (10 : ℝ) ^ (58 : ℕ) := by norm_num
      nlinarith [inv_nonneg.mpr hb0.le, mul_nonneg (pow_nonneg hb0.le 8) hγ_nn]
    have hz_cap : ∀ j : Fin d, |z j| ≤ 1 * (b * Real.sqrt (d : ℝ) / (priceG (lawU ν j)) ^ 2) := fun j => by
      rw [one_mul]
      have h1 := (div_le_iff₀ (hσ_pos j)).mp (hz_sub_one j)
      have h5 : (0 : ℝ) ≤ (10 : ℝ) ^ (-5 : ℤ) := by norm_num
      have h2 : (1 - (10 : ℝ) ^ (-5 : ℤ)) * σ j ≤ σ j := by nlinarith [hσ_pos j]
      exact h1.trans h2
    -- Final assembly for ANY probability law `μ`!
    refine ⟨e, heH, he_sub_v, heΛ, fun {μ} hμ => ?_⟩
    have hpair := eq_mean_pairing hd hb0 zero_le_one hD₀_nn hν hμ hz_cap hweak_1
    have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
    have hnum : 6 * Real.sqrt (D₀ * priceEntropy ν μ) + 2000 * 1 * b * priceEntropy ν μ ≤
        (10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν μ := by
      unfold costIb
      exact single_mean_pairing_combine hb0 hb1 hγ_nn hE_nn
    calc |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)|
        ≤ 1 / Real.sqrt (d : ℝ) * (6 * Real.sqrt (D₀ * priceEntropy ν μ) + 2000 * 1 * b * priceEntropy ν μ) := hpair
      _ ≤ 1 / Real.sqrt (d : ℝ) * ((10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν μ) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (10 : ℝ) ^ (30 : ℕ) * costIb E b H K ν μ / Real.sqrt (d : ℝ) := by ring

end SharpSteinitz


