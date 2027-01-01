module

public import SharpSteinitz.Spec
public import SharpSteinitz.PriceScalar
public import SharpSteinitz.Price
public import SharpSteinitz.Transport
public import SharpSteinitz.LocalCost
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Section 4 (Part C): Uniform Tails Along the 3-Copy Walk, Dyadic Rounding, Sign-Split Ordering, and Proposition 5

Formalizes Sections 4.5–4.6 and the complete **Proposition 5 (`prop_local`)** from
*"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **Part 1 (Section 4.5)**: Box-sum exponential moment `E[exp(u_j(z_j)/2)] ≤ 5200 / b` via
  smooth convex excess penalty + `even_logconcave_max_at_zero`, and the coordinate cap tail
  `Pr(∃ j, |z_j| > σ_j) ≤ d * (5200 / b) * exp(-L^2 / 36)`.
- **Part 2 (Section 4.5)**: Curvature sum `A(y) = ∑ σ_j^{-2} ψ''(z_j / σ_j)` concentration via
  `lq_hypercontractivity_tail`, step perturbation & second-difference `≤ 1/2`, truncated weighted
  norm `W_lo(y)` concentration, standard Gaussian coordinate tails, and the pure-Gaussian rank-0
  rounding & ordering theorem.
- **Part 3 (Section 4.5)**: Full 3-copy coupled walk on `Fin (s + P) → ℝ` (`local_walk_endpoint_sign`,
  `local_walk_prefix_sign`) producing deterministic signed sums with endpoint or simultaneous-prefix
  representative & row bounds.
- **Part 4 (Section 4.6)**: Dyadic rounding + real-center compactness lift, centered-halved
  `sign_split_abstract` ordering, bounded-`d` and rank-0 regimes, and finite-to-`ℕ+` row
  compactness lift → **Proposition 5 (`prop_local`)**.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

/-! ### Part 1: Box-Sum Exponential Moment & Coordinate Cap Tail (Section 4.5) -/

/-- Elementary Gaussian series bound: for any `r > 0` and `K : ℕ`,
`∑ m ∈ Finset.Icc 1 K, exp(-r * (m : ℝ)^2) ≤ √(π / (4 * r)) ≤ 1 / √r`! -/
lemma sum_exp_neg_mul_sq_le {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, Real.exp (-r * (m : ℝ) ^ 2) ≤ 1 / Real.sqrt r := by
  have hterm : ∀ m ∈ Finset.Icc 1 K,
      Real.exp (-r * (m : ℝ) ^ 2) ≤ ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.exp (-r * t ^ 2) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hlen : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      have : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm1
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
      linarith
    calc Real.exp (-r * (m : ℝ) ^ 2)
        = ∫ _t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.exp (-r * (m : ℝ) ^ 2) := by simp [hlen]
      _ ≤ ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.exp (-r * t ^ 2) :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const
            ((by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t ^ 2)).intervalIntegrable _ _)
            fun t ht => Real.exp_le_exp.mpr (by
              have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht.1
              have hsq : t ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht.2 2
              nlinarith)
  have hsum_eq : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.exp (-r * t ^ 2) =
      ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-r * t ^ 2) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, Nat.add_sub_cancel, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-r * t ^ 2)).intervalIntegrable _ _)
  have hint_pos : ∫ t in (0 : ℝ)..(K : ℝ), Real.exp (-r * t ^ 2) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t ^ 2) := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg K)]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hr).integrableOn
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun t ht => ht.1)
  have hhalf_gauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t ^ 2) = Real.sqrt (Real.pi / r) / 2 := by
    have hfull := integral_gaussian r
    have hsplit : (∫ t in Set.Iic (0 : ℝ), Real.exp (-r * t ^ 2)) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t ^ 2)) = ∫ t : ℝ, Real.exp (-r * t ^ 2) := by
      have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
      rw [← hcompl]
      exact MeasureTheory.integral_add_compl measurableSet_Iic (integrable_exp_neg_mul_sq hr)
    have hneg_eq : ∫ t in Set.Iic (0 : ℝ), Real.exp (-r * t ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t ^ 2) := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi]
      have h1 := MeasureTheory.integral_neg_eq_self
        (fun t : ℝ => Set.indicator (Set.Ioi (0 : ℝ)) (fun u => Real.exp (-r * u ^ 2)) t) volume
      have hind : (fun t : ℝ => Set.indicator (Set.Ioi (0 : ℝ)) (fun u => Real.exp (-r * u ^ 2)) (-t)) =
          Set.indicator (Set.Iio (0 : ℝ)) (fun u => Real.exp (-r * u ^ 2)) := by
        funext t; unfold Set.indicator
        simp only [Set.mem_Ioi, Set.mem_Iio, neg_sq, Left.neg_pos_iff]
      rw [hind] at h1
      exact h1
    linarith
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hrt_le : Real.sqrt (Real.pi / r) / 2 ≤ 1 / Real.sqrt r := by
    have h1 : Real.pi / r ≤ 4 / r := div_le_div_of_nonneg_right hpi4 hr.le
    have h2 : Real.sqrt (Real.pi / r) ≤ 2 / Real.sqrt r := by
      calc Real.sqrt (Real.pi / r) ≤ Real.sqrt (4 / r) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 / Real.sqrt r := Real.sqrt_div (by norm_num) r
        _ = 2 / Real.sqrt r := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : (2 / Real.sqrt r) / 2 = 1 / Real.sqrt r := by ring
    linarith
  calc ∑ m ∈ Finset.Icc 1 K, Real.exp (-r * (m : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 K, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), Real.exp (-r * t ^ 2) :=
        Finset.sum_le_sum hterm
    _ = ∫ t in (0 : ℝ)..(K : ℝ), Real.exp (-r * t ^ 2) := hsum_eq K
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-r * t ^ 2) := hint_pos
    _ = Real.sqrt (Real.pi / r) / 2 := hhalf_gauss
    _ ≤ 1 / Real.sqrt r := hrt_le

/-- Elementary 1D convex excess penalty `pen(r) = α h (|r| - h)_+ + (M / 2) (|r| - h)_+^2`
dominating `u(z) = (α / 2) z^2 + ψ(z / σ) - 1` everywhere on `ℝ`! -/
private lemma smooth_box_penalty_props {α σ L : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hL : 1 ≤ L) :
    let u : ℝ → ℝ := fun z => (α / 2) * z ^ 2 + cutoffPsi L (z / σ)
    let h : ℝ := min (Real.sqrt α)⁻¹ (σ / 2)
    let M : ℝ := α + L ^ 4 / σ ^ 2
    let pen : ℝ → ℝ := fun r => α * h * max 0 (|r| - h) + (M / 2) * (max 0 (|r| - h)) ^ 2
    0 < h ∧
    (∀ r, pen (-r) = pen r) ∧
    (∀ r, 0 ≤ pen r) ∧
    (∀ r, |r| ≤ h → pen r = 0) ∧
    Continuous pen ∧
    ConvexOn ℝ Set.univ pen ∧
    (∀ z, u z ≤ 1 + pen z) ∧
    (∀ z a, (α / 4) * z ^ 2 - (α / 2) * (|a| + h) ^ 2 ≤ pen (z - a)) := by
  intro u h M pen
  have hh_pos : 0 < h := lt_min (inv_pos.mpr (Real.sqrt_pos.mpr hα)) (by linarith)
  have hM_ge : α ≤ M := by dsimp only [M]; linarith [div_nonneg (pow_nonneg (by linarith : 0 ≤ L) 4) (sq_nonneg σ)]
  have hpen_even : ∀ r, pen (-r) = pen r := fun r => by dsimp only [pen]; rw [abs_neg]
  have hpen_nn : ∀ r, 0 ≤ pen r := fun r => by
    dsimp only [pen]; positivity
  have hpen_zero : ∀ r, |r| ≤ h → pen r = 0 := fun r hr => by
    dsimp only [pen]; rw [max_eq_left (by linarith : |r| - h ≤ 0)]; ring
  have hpen_cont : Continuous pen := by
    dsimp only [pen]
    have hc : Continuous (fun r : ℝ => max 0 (|r| - h)) :=
      continuous_const.max (continuous_abs.sub continuous_const)
    exact (continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))
  have hpen_conv : ConvexOn ℝ Set.univ pen := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    set tx := max 0 (|x| - h)
    set ty := max 0 (|y| - h)
    set txy := max 0 (|a * x + b * y| - h)
    have htx_nn : 0 ≤ tx := le_max_left _ _
    have hty_nn : 0 ≤ ty := le_max_left _ _
    have htxy_nn : 0 ≤ txy := le_max_left _ _
    have hlin_t : txy ≤ a * tx + b * ty := by
      dsimp only [txy, tx, ty]
      refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
      have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
        calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
          _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have h1 : |x| - h ≤ max 0 (|x| - h) := le_max_right _ _
      have h2 : |y| - h ≤ max 0 (|y| - h) := le_max_right _ _
      nlinarith
    have hsq_t : txy ^ 2 ≤ a * tx ^ 2 + b * ty ^ 2 := by
      have h1 : txy ^ 2 ≤ (a * tx + b * ty) ^ 2 := pow_le_pow_left₀ htxy_nn hlin_t 2
      have h2 : (a * tx + b * ty) ^ 2 ≤ a * tx ^ 2 + b * ty ^ 2 := by
        have hdiff : a * tx ^ 2 + b * ty ^ 2 - (a * tx + b * ty) ^ 2 = a * b * (tx - ty) ^ 2 := by
          have : a = 1 - b := by linarith
          subst this; ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (tx - ty)]
      exact h1.trans h2
    dsimp only [pen, smul_eq_mul]
    have hM_nn : 0 ≤ M / 2 := by linarith
    have hαh_nn : 0 ≤ α * h := by positivity
    nlinarith
  have hu_le : ∀ z, u z ≤ 1 + pen z := by
    intro z
    have hu_even : u (-z) = u z := by
      dsimp only [u]; rw [neg_sq, neg_div, cutoffPsi_even]
    have hu_abs : u z = u |z| := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz, hu_even]
    rw [hu_abs]
    have hh_le_inv : h ≤ (Real.sqrt α)⁻¹ := min_le_left _ _
    have hh_le_sig : h ≤ σ / 2 := min_le_right _ _
    have hαh2 : α * h ^ 2 ≤ 1 := by
      have h1 : h ^ 2 ≤ ((Real.sqrt α)⁻¹) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le_inv 2
      rw [inv_pow, Real.sq_sqrt hα.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      rwa [mul_inv_cancel₀ hα.ne'] at h2
    by_cases hz_le : |z| ≤ h
    · have hpsi0 : cutoffPsi L (|z| / σ) = 0 := cutoffPsi_eq_zero_of_abs_le_half (by linarith) (by
        rw [abs_of_nonneg (div_nonneg (abs_nonneg z) hσ.le), div_le_iff₀ hσ]; linarith)
      dsimp only [u]; rw [hpsi0, add_zero]
      have hsq : |z| ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz_le 2
      have h1 : (α / 2) * |z| ^ 2 ≤ 1 / 2 := by nlinarith
      linarith [hpen_nn z]
    · push Not at hz_le
      -- On `[h, |z|]`, `u(h) ≤ 1/2`, `u'(h) = α h`, `u''(r) ≤ M` ⇒ `u(|z|) ≤ 1/2 + α h (|z| - h) + (M/2)(|z| - h)^2`!
      set t := |z| - h
      have ht_pos : 0 < t := by linarith
      have hu'_der : ∀ r : ℝ, HasDerivAt u (α * r + cutoffPsi' L (r / σ) / σ) r := fun r => by
        have h1 : HasDerivAt (fun x : ℝ => (α / 2) * x ^ 2) (α * r) r := by
          simpa using (((hasDerivAt_id' r).pow 2).const_mul (α / 2)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x : ℝ => cutoffPsi L (x / σ)) (cutoffPsi' L (r / σ) / σ) r := by
          have hd := (hasDerivAt_cutoffPsi hL (r / σ)).comp r ((hasDerivAt_id' r).div_const σ)
          exact hd.congr_deriv (by ring)
        exact h1.fun_add h2
      have hu''_der : ∀ r : ℝ, HasDerivAt (fun x => α * x + cutoffPsi' L (x / σ) / σ)
          (α + cutoffPsi'' L (r / σ) / σ ^ 2) r := fun r => by
        have h1 : HasDerivAt (fun x : ℝ => α * x) α r := by
          simpa using (hasDerivAt_id' r).const_mul α
        have h2 : HasDerivAt (fun x : ℝ => cutoffPsi' L (x / σ) / σ) (cutoffPsi'' L (r / σ) / σ ^ 2) r := by
          have hd := ((hasDerivAt_cutoffPsi' hL (r / σ)).comp r ((hasDerivAt_id' r).div_const σ)).div_const σ
          exact hd.congr_deriv (by ring)
        exact h1.fun_add h2
      have hu'_le : ∀ r ∈ Set.Icc h |z|, α * r + cutoffPsi' L (r / σ) / σ ≤ α * h + M * (r - h) := by
        intro r hr
        have hdiff : (α * r + cutoffPsi' L (r / σ) / σ) - (α * h + cutoffPsi' L (h / σ) / σ) =
            ∫ s in h..r, (α + cutoffPsi'' L (s / σ) / σ ^ 2) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu''_der s)
            ((continuous_const.add (((continuous_cutoffPsi'' hL).comp (continuous_id.div_const σ)).div_const _)).intervalIntegrable _ _)).symm
        have hpsi'_h : cutoffPsi' L (h / σ) = 0 := cutoffPsi'_eq_zero_of_abs_le_half (by linarith) (by
          rw [abs_of_nonneg (div_nonneg hh_pos.le hσ.le), div_le_iff₀ hσ]; linarith)
        rw [hpsi'_h, zero_div, add_zero] at hdiff
        have hint_le : ∫ s in h..r, (α + cutoffPsi'' L (s / σ) / σ ^ 2) ≤ M * (r - h) := by
          calc ∫ s in h..r, (α + cutoffPsi'' L (s / σ) / σ ^ 2)
              ≤ ∫ _s in h..r, M := intervalIntegral.integral_mono_on hr.1
                ((continuous_const.add (((continuous_cutoffPsi'' hL).comp (continuous_id.div_const σ)).div_const _)).intervalIntegrable _ _)
                intervalIntegrable_const fun s _ => by
                  dsimp only [M]
                  have := (cutoffPsi''_bounds (by linarith : 0 ≤ L) (z := s / σ)).2
                  linarith [div_le_div_of_nonneg_right this (sq_nonneg σ)]
            _ = M * (r - h) := by simp [mul_comm]
        linarith
      have hu_diff : u |z| - u h = ∫ r in h..|z|, (α * r + cutoffPsi' L (r / σ) / σ) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hu'_der r)
          (((continuous_const.mul continuous_id).add (((continuous_cutoffPsi' hL).comp (continuous_id.div_const σ)).div_const _)).intervalIntegrable _ _)).symm
      have hint_u : ∫ r in h..|z|, (α * r + cutoffPsi' L (r / σ) / σ) ≤ α * h * t + (M / 2) * t ^ 2 := by
        have hlin_int : ∫ r in h..|z|, (α * h + M * (r - h)) = α * h * t + (M / 2) * t ^ 2 := by
          have hd : ∀ r, HasDerivAt (fun x : ℝ => α * h * (x - h) + (M / 2) * (x - h) ^ 2) (α * h + M * (r - h)) r := fun r => by
            have h1 : HasDerivAt (fun x : ℝ => x - h) 1 r := by simpa using (hasDerivAt_id' r).sub_const h
            have h2 := (h1.const_mul (α * h)).fun_add ((h1.pow 2).const_mul (M / 2))
            exact h2.congr_deriv (by ring)
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := h) (b := |z|) (fun r _ => hd r)
            ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable h |z|)
          simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, sub_zero] at h
          exact h
        rw [← hlin_int]
        exact intervalIntegral.integral_mono_on hz_le.le
          (((continuous_const.mul continuous_id).add (((continuous_cutoffPsi' hL).comp (continuous_id.div_const σ)).div_const _)).intervalIntegrable _ _)
          ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
          hu'_le
      have huh_le : u h ≤ 1 / 2 := by
        have hpsi0 : cutoffPsi L (h / σ) = 0 := cutoffPsi_eq_zero_of_abs_le_half (by linarith) (by
          rw [abs_of_nonneg (div_nonneg hh_pos.le hσ.le), div_le_iff₀ hσ]; linarith)
        dsimp only [u]; rw [hpsi0, add_zero]; linarith
      have hpen_val : pen z = α * h * t + (M / 2) * t ^ 2 := by
        dsimp only [pen]; rw [max_eq_right ht_pos.le]
      linarith
  have hcoerc : ∀ z a, (α / 4) * z ^ 2 - (α / 2) * (|a| + h) ^ 2 ≤ pen (z - a) := fun z a => by
    have htri : |z| ≤ max 0 (|z - a| - h) + (|a| + h) := by
      have h1 : |z| ≤ |z - a| + |a| := by
        have := abs_add_le (z - a) a; rwa [sub_add_cancel] at this
      have h2 : |z - a| - h ≤ max 0 (|z - a| - h) := le_max_right _ _
      linarith
    have hsq : z ^ 2 ≤ 2 * (max 0 (|z - a| - h)) ^ 2 + 2 * (|a| + h) ^ 2 := by
      have h1 : |z| ^ 2 ≤ (max 0 (|z - a| - h) + (|a| + h)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg z) htri 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg (max 0 (|z - a| - h) - (|a| + h))]
    dsimp only [pen]
    have h1 : (α / 2) * (max 0 (|z - a| - h)) ^ 2 ≤ (M / 2) * (max 0 (|z - a| - h)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg hα.le hh_pos.le) (le_max_left (0 : ℝ) (|z - a| - h))]
  exact ⟨hh_pos, hpen_even, hpen_nn, hpen_zero, hpen_cont, hpen_conv, hu_le, hcoerc⟩

/-- Helper: Any real-valued convex function on `Fin s → ℝ` is continuous (`ConvexOn ℝ Set.univ g → Continuous g`). -/
private lemma convexOn_univ_continuous {s : ℕ} {g : (Fin s → ℝ) → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Continuous g := by
  have hco : ContinuousOn g (interior (Set.univ : Set (Fin s → ℝ))) :=
    ConvexOn.continuousOn_interior hg
  rwa [interior_univ, continuousOn_univ] at hco

/-- Helper: Integer-indexed Gaussian box sum bound (factored out of `box_sum_exp_moment` for heartbeat cleanliness). -/
private lemma sum_exp_neg_mul_sq_int_le {r : ℝ} (hr : 0 < r) (K_box : ℕ) :
    ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ),
      Real.exp (-r * (max 0 (2 * |(kZ : ℝ)| - 1)) ^ 2) ≤ 1 + 2 / Real.sqrt r := by
  let cK : ℤ → ℝ := fun kZ => Real.exp (-r * (max 0 (2 * |(kZ : ℝ)| - 1)) ^ 2)
  have hterm_nat : ∀ m : ℕ, 1 ≤ m → cK (m : ℤ) ≤ Real.exp (-r * (m : ℝ) ^ 2) ∧
      cK (-(m : ℤ)) ≤ Real.exp (-r * (m : ℝ) ^ 2) := fun m hm => by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : (m : ℝ) ≤ max 0 (2 * (m : ℝ) - 1) := le_trans (by linarith) (le_max_right _ _)
    have hsq : (m : ℝ) ^ 2 ≤ (max 0 (2 * (m : ℝ) - 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hpos 2
    have hmul : -r * (max 0 (2 * (m : ℝ) - 1)) ^ 2 ≤ -r * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (by linarith)
    constructor
    · dsimp only [cK]; rw [Int.cast_natCast, abs_of_nonneg (by linarith)]
      exact Real.exp_le_exp.mpr hmul
    · dsimp only [cK]; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by linarith)]
      exact Real.exp_le_exp.mpr hmul
  have hsplit : ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ), cK kZ =
      cK 0 + (∑ m ∈ Finset.Icc 1 K_box, cK (m : ℤ)) +
      ∑ m ∈ Finset.Icc 1 K_box, cK (-(m : ℤ)) := by
    induction K_box with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIccN : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        hIccN, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      ring
  change ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ), cK kZ ≤ 1 + 2 / Real.sqrt r
  rw [hsplit]
  have hc0 : cK 0 = 1 := by dsimp only [cK]; simp
  have hsp1 : ∑ m ∈ Finset.Icc 1 K_box, cK (m : ℤ) ≤ 1 / Real.sqrt r :=
    (Finset.sum_le_sum fun m hm => (hterm_nat m (Finset.mem_Icc.mp hm).1).1).trans
      (sum_exp_neg_mul_sq_le hr K_box)
  have hsp2 : ∑ m ∈ Finset.Icc 1 K_box, cK (-(m : ℤ)) ≤ 1 / Real.sqrt r :=
    (Finset.sum_le_sum fun m hm => (hterm_nat m (Finset.mem_Icc.mp hm).1).2).trans
      (sum_exp_neg_mul_sq_le hr K_box)
  have h12 : (1 : ℝ) / Real.sqrt r + 1 / Real.sqrt r = 2 / Real.sqrt r := by ring
  linarith

/-- Core log-concave shifted-fiber potential `G(y, a)` for `box_sum_exp_moment`. -/
private lemma box_sum_exp_moment_core {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    (hF_eq : ∀ y, F y = liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y))
    (hF_min : ∀ y w, F y ≤ liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν))
      ((subspaceBasisMat (H ⊓ euclidOrthComp K)).mulVec y + (subspaceBasisMat K).mulVec w))
    (he_H : ∀ y, e y ∈ H ∧ (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec (e y) = y)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (j : Fin d) :
    let L := cutoffScale d
    let σ := localSigma b (lawU ν)
    let uj : ℝ → ℝ := fun z => (S.α j / 2) * z ^ 2 + cutoffPsi L (z / σ j)
    let h : ℝ := min (Real.sqrt (S.α j))⁻¹ (σ j / 2)
    let Z : ℝ := ∫ y, Real.exp (-F y)
    ∃ G : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ → ℝ,
      (∀ a, HasGaussianDecay (fun y => Real.exp (-G y a))) ∧
      (∀ a, ∫ y, Real.exp (-G y a) ≤ 3 * Z) ∧
      (∀ (kZ : ℤ) (y : Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ),
        |E.V.mulVec (e y) j - 2 * (kZ : ℝ) * h| ≤ h →
        G y (2 * (kZ : ℝ) * h) ≤ F y - uj (E.V.mulVec (e y) j)) := by
  intro L σ uj h Z
  let Horth := H ⊓ euclidOrthComp K
  let U := subspaceBasisMat Horth
  let W := subspaceBasisMat K
  let s := Module.finrank ℝ Horth
  let k := Module.finrank ℝ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ i, 1 ≤ lawU ν i := fun i => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (i, true)) (hν.1 (i, false)))]
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hσ_pos : ∀ i, 0 < σ i := fun i => localSigma_pos hd hb0 hu i
  have hαj : 0 < S.α j := S.alpha_pos hd hν j
  have hD_pd : S.D.PosDef := S.D_posDef hd hν
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  obtain ⟨hUU, hWW, hWU, _, _, hsurj, _⟩ := subspace_orth_split hKH
  have hUW : Uᵀ * W = 0 := by
    have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
  obtain ⟨_, _, _, _, _, _, mD, _, hmD_pos, _, hspecD⟩ :=
    liftCost_deriv_and_bounds E.V hD_pd hL1 hσ_pos
  have hD_low : ∀ v : Fin m → ℝ, mD * dotProduct v v ≤ dotProduct v (S.D.mulVec v) := fun v => by
    have h0 := (hspecD 0 v).1
    have hhess0 : liftHess E.V S.D L σ 0 = S.D := by
      unfold liftHess
      have hdiag : Matrix.diagonal (fun i => cutoffPsi'' L (E.V.mulVec 0 i / σ i) / (σ i) ^ 2) = 0 := by
        ext a b
        by_cases hab : a = b
        · subst hab
          have hz0 : cutoffPsi'' L 0 = 0 :=
            cutoffPsi''_eq_zero_of_abs_le_half (zero_le_one.trans hL1) (by norm_num)
          simp [Matrix.mulVec_zero, hz0]
        · simp [Matrix.diagonal_apply_ne _ hab]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rwa [hhess0] at h0
  let M : ℝ := S.α j + L ^ 4 / (σ j) ^ 2
  let pen : ℝ → ℝ := fun r => S.α j * h * max 0 (|r| - h) + (M / 2) * (max 0 (|r| - h)) ^ 2
  obtain ⟨(hh_pos : 0 < h), (hpen_even : ∀ r, pen (-r) = pen r), _,
      (hpen_zero : ∀ r, |r| ≤ h → pen r = 0), (hpen_cont : Continuous pen),
      (hpen_conv : ConvexOn ℝ Set.univ pen), (huj_le : ∀ z, uj z ≤ 1 + pen z),
      (hpen_coerc : ∀ z a, (S.α j / 4) * z ^ 2 - (S.α j / 2) * (|a| + h) ^ 2 ≤ pen (z - a))⟩ :=
    smooth_box_penalty_props hαj (hσ_pos j) hL1
  let fRem : (Fin m → ℝ) → ℝ := fun x =>
    (1 / 2 : ℝ) * dotProduct x (E.Λ.mulVec x) +
    (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase j, S.α i * (E.V.mulVec x i) ^ 2) +
    ∑ i ∈ Finset.univ.erase j, cutoffPsi L (E.V.mulVec x i / σ i)
  have hf_split : ∀ x : Fin m → ℝ, liftCost E.V S.D L σ x = fRem x + uj (E.V.mulVec x j) := fun x => by
    unfold liftCost; dsimp only [fRem, uj]
    rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
    have hV : dotProduct x ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec x) =
        ∑ i : Fin d, S.α i * (E.V.mulVec x i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hV, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  have hfRem_even : ∀ x, fRem (-x) = fRem x := fun x => by
    dsimp only [fRem]
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, Pi.neg_apply, neg_sq,
      neg_div, cutoffPsi_even]
  have hfRem_cont : Continuous fRem := by
    dsimp only [fRem]
    have hV_c : ∀ i : Fin d, Continuous (fun x : Fin m → ℝ => E.V.mulVec x i) := fun i =>
      (continuous_apply i).comp (mulVecCLM E.V).continuous
    have hΛ_c : Continuous (fun x : Fin m → ℝ => dotProduct x (E.Λ.mulVec x)) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul ((continuous_apply i).comp (mulVecCLM E.Λ).continuous)
    exact ((continuous_const.mul hΛ_c).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul ((hV_c i).pow 2)))).add
      (continuous_finsetSum _ fun i _ => (continuous_cutoffPsi hL1).comp ((hV_c i).div_const (σ i)))
  have hfRem_conv : ConvexOn ℝ Set.univ fRem := by
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    dsimp only [fRem, smul_eq_mul]
    have hΛ_conv : dotProduct (t₁ • x + t₂ • y) (E.Λ.mulVec (t₁ • x + t₂ • y)) ≤
        t₁ * dotProduct x (E.Λ.mulVec x) + t₂ * dotProduct y (E.Λ.mulVec y) := by
      have hdiff_nn : 0 ≤ dotProduct (x - y) (E.Λ.mulVec (x - y)) := by
        simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (x - y)
      have hsym : dotProduct y (E.Λ.mulVec x) = dotProduct x (E.Λ.mulVec y) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
          E.hΛ.isHermitian.eq, dotProduct_comm]
      have hexp1 : dotProduct (t₁ • x + t₂ • y) (E.Λ.mulVec (t₁ • x + t₂ • y)) =
          t₁ ^ 2 * dotProduct x (E.Λ.mulVec x) + 2 * t₁ * t₂ * dotProduct x (E.Λ.mulVec y) +
          t₂ ^ 2 * dotProduct y (E.Λ.mulVec y) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hsym]
        simp only [smul_eq_mul]; ring
      have hexp2 : dotProduct (x - y) (E.Λ.mulVec (x - y)) =
          dotProduct x (E.Λ.mulVec x) - 2 * dotProduct x (E.Λ.mulVec y) + dotProduct y (E.Λ.mulVec y) := by
        rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
      have hident : (t₁ * dotProduct x (E.Λ.mulVec x) + t₂ * dotProduct y (E.Λ.mulVec y)) -
          (t₁ ^ 2 * dotProduct x (E.Λ.mulVec x) + 2 * t₁ * t₂ * dotProduct x (E.Λ.mulVec y) +
            t₂ ^ 2 * dotProduct y (E.Λ.mulVec y)) =
          t₁ * t₂ * (dotProduct x (E.Λ.mulVec x) - 2 * dotProduct x (E.Λ.mulVec y) + dotProduct y (E.Λ.mulVec y)) := by
        have : t₁ = 1 - t₂ := by linarith
        subst this; ring
      nlinarith [mul_nonneg ht₁ ht₂]
    have hsq_conv : ∀ i : Fin d, (E.V.mulVec (t₁ • x + t₂ • y) i) ^ 2 ≤
        t₁ * (E.V.mulVec x i) ^ 2 + t₂ * (E.V.mulVec y i) ^ 2 := fun i => by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hident : t₁ * (E.V.mulVec x i) ^ 2 + t₂ * (E.V.mulVec y i) ^ 2 -
          (t₁ * E.V.mulVec x i + t₂ * E.V.mulVec y i) ^ 2 =
          t₁ * t₂ * (E.V.mulVec x i - E.V.mulVec y i) ^ 2 := by
        have : t₁ = 1 - t₂ := by linarith
        subst this; ring
      nlinarith [mul_nonneg ht₁ ht₂, sq_nonneg (E.V.mulVec x i - E.V.mulVec y i)]
    have hpsi_conv : ∀ i : Fin d, cutoffPsi L (E.V.mulVec (t₁ • x + t₂ • y) i / σ i) ≤
        t₁ * cutoffPsi L (E.V.mulVec x i / σ i) + t₂ * cutoffPsi L (E.V.mulVec y i / σ i) := fun i => by
      have harg : E.V.mulVec (t₁ • x + t₂ • y) i / σ i =
          t₁ • (E.V.mulVec x i / σ i) + t₂ • (E.V.mulVec y i / σ i) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [harg]
      simpa only [smul_eq_mul] using (cutoffPsi_convex hL1).2 trivial trivial ht₁ ht₂ hsum
    have hsum1 : ∑ i ∈ Finset.univ.erase j, S.α i * (E.V.mulVec (t₁ • x + t₂ • y) i) ^ 2 ≤
        t₁ * (∑ i ∈ Finset.univ.erase j, S.α i * (E.V.mulVec x i) ^ 2) +
        t₂ * (∑ i ∈ Finset.univ.erase j, S.α i * (E.V.mulVec y i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hsq_conv i) (S.alpha_pos hd hν i).le; linarith
    have hsum2 : ∑ i ∈ Finset.univ.erase j, cutoffPsi L (E.V.mulVec (t₁ • x + t₂ • y) i / σ i) ≤
        t₁ * (∑ i ∈ Finset.univ.erase j, cutoffPsi L (E.V.mulVec x i / σ i)) +
        t₂ * (∑ i ∈ Finset.univ.erase j, cutoffPsi L (E.V.mulVec y i / σ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hpsi_conv i
    linarith
  have hcoerc_full : ∀ (x : Fin m → ℝ) (a : ℝ),
      (1 / 4 : ℝ) * mD * dotProduct x x - (S.α j / 2) * (|a| + h) ^ 2 ≤
        fRem x + pen (E.V.mulVec x j - a) := fun x a => by
    have hD_le : (1 / 4 : ℝ) * dotProduct x (S.D.mulVec x) - (S.α j / 2) * (|a| + h) ^ 2 ≤
        fRem x + pen (E.V.mulVec x j - a) := by
      rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
      have hV : dotProduct x ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec x) =
          ∑ i : Fin d, S.α i * (E.V.mulVec x i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hV, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hΛ_nn : 0 ≤ dotProduct x (E.Λ.mulVec x) := by
        simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg x
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, S.α i * (E.V.mulVec x i) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (S.alpha_pos hd hν i).le (sq_nonneg _)
      have hpsi_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, cutoffPsi L (E.V.mulVec x i / σ i) :=
        Finset.sum_nonneg fun i _ => cutoffPsi_nonneg hL1 _
      have hp := hpen_coerc (E.V.mulVec x j) a
      have hmul_eq : (1 / 4 : ℝ) * (S.α j * (E.V.mulVec x j) ^ 2) = (S.α j / 4) * (E.V.mulVec x j) ^ 2 := by ring
      dsimp only [fRem]; linarith
    linarith [hD_low x]
  have hdot_orth : ∀ (y : Fin s → ℝ) (w : Fin k → ℝ),
      dotProduct (U.mulVec y + W.mulVec w) (U.mulVec y + W.mulVec w) = dotProduct y y + dotProduct w w := fun y w => by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]
    have hU2 : dotProduct (U.mulVec y) (U.mulVec y) = dotProduct y y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hW2 : dotProduct (W.mulVec w) (W.mulVec w) = dotProduct w w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
    have hcross : dotProduct (U.mulVec y) (W.mulVec w) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hWU, Matrix.zero_mulVec, zero_dotProduct]
    rw [hU2, hW2, hcross, dotProduct_comm (W.mulVec w), hcross]; ring
  have hex_min : ∀ (y : Fin s → ℝ) (a : ℝ), ∃ w : Fin k → ℝ, ∀ w' : Fin k → ℝ,
      fRem (U.mulVec y + W.mulVec w) + pen (E.V.mulVec (U.mulVec y + W.mulVec w) j - a) ≤
        fRem (U.mulVec y + W.mulVec w') + pen (E.V.mulVec (U.mulVec y + W.mulVec w') j - a) := by
    intro y a
    let φ : (Fin k → ℝ) → ℝ := fun w =>
      fRem (U.mulVec y + W.mulVec w) + pen (E.V.mulVec (U.mulVec y + W.mulVec w) j - a)
    have hφ_cont : Continuous φ :=
      (hfRem_cont.comp (continuous_const.add (mulVecCLM W).continuous)).add
        (hpen_cont.comp (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp
          (continuous_const.add (mulVecCLM W).continuous))).sub continuous_const))
    let Bval : ℝ := φ 0 + (S.α j / 2) * (|a| + h) ^ 2 + 1
    let R : ℝ := Real.sqrt (max 0 (4 * Bval / mD)) + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    obtain ⟨w, _, hw_min⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hφ_cont.continuousOn
    refine ⟨w, fun w' => ?_⟩
    by_cases hmem : w' ∈ Metric.closedBall (0 : Fin k → ℝ) R
    · exact hw_min hmem
    · have hgt : R < ‖w'‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      have hdot_ge : ‖w'‖ ^ 2 ≤ dotProduct w' w' := by
        by_cases hk0 : k = 0
        · have hk0' : ∀ i : Fin k, False := fun i => by have := i.2; omega
          have hw0 : w' = 0 := funext fun i => (hk0' i).elim
          rw [hw0]; simp
        · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin k => |w' i|)
          have hle1 : ‖w'‖ ≤ |w' i₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
            rw [Real.norm_eq_abs, ← hi₀]; exact Finset.le_sup' (fun j => |w' j|) (Finset.mem_univ i)
          have hsq : ‖w'‖ ^ 2 ≤ (w' i₀) ^ 2 := by
            rw [← sq_abs (w' i₀)]; exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
          exact hsq.trans (by
            unfold dotProduct; rw [sq]
            exact Finset.single_le_sum (f := fun i => w' i * w' i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀))
      have hR2 : 4 * Bval / mD ≤ ‖w'‖ ^ 2 := by
        have h1 : Real.sqrt (max 0 (4 * Bval / mD)) ≤ ‖w'‖ := by dsimp only [R] at hgt; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (le_max_left _ _)] at h2
        exact (le_max_right _ _).trans h2
      have hco := hcoerc_full (U.mulVec y + W.mulVec w') a
      rw [hdot_orth] at hco
      have hdy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h4B : Bval ≤ (1 / 4 : ℝ) * mD * ‖w'‖ ^ 2 := by
        have := (div_le_iff₀ hmD_pos).mp hR2; linarith
      have hφ0_le : φ 0 ≤ φ w' := by
        dsimp only [φ, Bval] at h4B ⊢; nlinarith
      exact (hw_min (Metric.mem_closedBall_self hR_pos.le)).trans hφ0_le
  choose wG hwG_min using hex_min
  let G : (Fin s → ℝ) → ℝ → ℝ := fun y a =>
    fRem (U.mulVec y + W.mulVec (wG y a)) + pen (E.V.mulVec (U.mulVec y + W.mulVec (wG y a)) j - a)
  have hG_le : ∀ y a w, G y a ≤ fRem (U.mulVec y + W.mulVec w) + pen (E.V.mulVec (U.mulVec y + W.mulVec w) j - a) :=
    fun y a w => hwG_min y a w
  have hG_even : ∀ y a, G (-y) (-a) = G y a := fun y a => by
    have h1 : G (-y) (-a) ≤ G y a := by
      have h := hG_le (-y) (-a) (-wG y a)
      have harg : U.mulVec (-y) + W.mulVec (-wG y a) = -(U.mulVec y + W.mulVec (wG y a)) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg]; abel
      have hpen1 : pen (E.V.mulVec (-(U.mulVec y + W.mulVec (wG y a))) j - -a) =
          pen (E.V.mulVec (U.mulVec y + W.mulVec (wG y a)) j - a) := by
        rw [Matrix.mulVec_neg, Pi.neg_apply,
          show -E.V.mulVec (U.mulVec y + W.mulVec (wG y a)) j - -a =
            -(E.V.mulVec (U.mulVec y + W.mulVec (wG y a)) j - a) by ring]
        exact hpen_even _
      rw [harg, hfRem_even, hpen1] at h
      exact h
    have h2 : G y a ≤ G (-y) (-a) := by
      have h := hG_le y a (-wG (-y) (-a))
      have harg : U.mulVec y + W.mulVec (-wG (-y) (-a)) = -(U.mulVec (-y) + W.mulVec (wG (-y) (-a))) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg]; abel
      have hpen2 : pen (E.V.mulVec (-(U.mulVec (-y) + W.mulVec (wG (-y) (-a)))) j - a) =
          pen (E.V.mulVec (U.mulVec (-y) + W.mulVec (wG (-y) (-a))) j - -a) := by
        rw [Matrix.mulVec_neg, Pi.neg_apply,
          show -E.V.mulVec (U.mulVec (-y) + W.mulVec (wG (-y) (-a))) j - a =
            -(E.V.mulVec (U.mulVec (-y) + W.mulVec (wG (-y) (-a))) j - -a) by ring]
        exact hpen_even _
      rw [harg, hfRem_even, hpen2] at h
      exact h
    exact le_antisymm h1 h2
  have hG_conv_pair : ∀ y₁ y₂ a₁ a₂ t₁ t₂ : ℝ, ∀ (y₁' y₂' : Fin s → ℝ),
      0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ = 1 →
      G (t₁ • y₁' + t₂ • y₂') (t₁ * a₁ + t₂ * a₂) ≤ t₁ * G y₁' a₁ + t₂ * G y₂' a₂ := by
    intro _ _ a₁ a₂ t₁ t₂ y₁' y₂' ht₁ ht₂ hsum
    have h := hG_le (t₁ • y₁' + t₂ • y₂') (t₁ * a₁ + t₂ * a₂) (t₁ • wG y₁' a₁ + t₂ • wG y₂' a₂)
    have hlin : U.mulVec (t₁ • y₁' + t₂ • y₂') + W.mulVec (t₁ • wG y₁' a₁ + t₂ • wG y₂' a₂) =
        t₁ • (U.mulVec y₁' + W.mulVec (wG y₁' a₁)) + t₂ • (U.mulVec y₂' + W.mulVec (wG y₂' a₂)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]; abel
    rw [hlin] at h
    have hf1 := hfRem_conv.2 trivial trivial ht₁ ht₂ hsum (x := U.mulVec y₁' + W.mulVec (wG y₁' a₁))
      (y := U.mulVec y₂' + W.mulVec (wG y₂' a₂))
    have harg_p : E.V.mulVec (t₁ • (U.mulVec y₁' + W.mulVec (wG y₁' a₁)) + t₂ • (U.mulVec y₂' + W.mulVec (wG y₂' a₂))) j -
        (t₁ * a₁ + t₂ * a₂) =
        t₁ • (E.V.mulVec (U.mulVec y₁' + W.mulVec (wG y₁' a₁)) j - a₁) +
        t₂ • (E.V.mulVec (U.mulVec y₂' + W.mulVec (wG y₂' a₂)) j - a₂) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [harg_p] at h
    have hp1 := hpen_conv.2 trivial trivial ht₁ ht₂ hsum
      (x := E.V.mulVec (U.mulVec y₁' + W.mulVec (wG y₁' a₁)) j - a₁)
      (y := E.V.mulVec (U.mulVec y₂' + W.mulVec (wG y₂' a₂)) j - a₂)
    simp only [smul_eq_mul] at h hf1 hp1
    have hG_def : ∀ y' a', G y' a' = fRem (U.mulVec y' + W.mulVec (wG y' a')) +
        pen (E.V.mulVec (U.mulVec y' + W.mulVec (wG y' a')) j - a') := fun _ _ => rfl
    rw [hG_def y₁' a₁, hG_def y₂' a₂]; linarith
  have hG_mid : ∀ y₁ y₂ a₁ a₂, G ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) ((a₁ + a₂) / 2) ≤
      (G y₁ a₁ + G y₂ a₂) / 2 := fun y₁ y₂ a₁ a₂ => by
    have h := hG_conv_pair 0 0 a₁ a₂ (1 / 2) (1 / 2) y₁ y₂ (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * a₂ = (a₁ + a₂) / 2 by ring] at h
    linarith
  have hG_decay : ∀ a : ℝ, HasGaussianDecay (fun y : Fin s → ℝ => Real.exp (-G y a)) := fun a => by
    have hG_conv_y : ConvexOn ℝ Set.univ (fun y : Fin s → ℝ => G y a) :=
      ⟨convex_univ, fun y₁ _ y₂ _ t₁ t₂ ht₁ ht₂ hsum => by
        have h := hG_conv_pair 0 0 a a t₁ t₂ y₁ y₂ ht₁ ht₂ hsum
        have ha : t₁ * a + t₂ * a = a := by rw [← add_mul, hsum, one_mul]
        rw [ha] at h; simpa only [smul_eq_mul] using h⟩
    refine ⟨Real.continuous_exp.comp (convexOn_univ_continuous hG_conv_y).neg,
      fun y => Real.exp_pos _, Real.exp ((S.α j / 2) * (|a| + h) ^ 2), (1 / 4 : ℝ) * mD,
      Real.exp_pos _, by positivity, fun y => ?_⟩
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hco := hcoerc_full (U.mulVec y + W.mulVec (wG y a)) a
    rw [hdot_orth] at hco
    have hdw_nn : 0 ≤ dotProduct (wG y a) (wG y a) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hdy_eq : dotProduct y y = ∑ i : Fin s, (y i) ^ 2 := by
      unfold dotProduct; exact Finset.sum_congr rfl fun i _ => (sq (y i)).symm
    rw [hdy_eq] at hco
    dsimp only [G]; nlinarith
  have hG_max0 : ∀ a : ℝ, ∫ y : Fin s → ℝ, Real.exp (-G y a) ≤ ∫ y : Fin s → ℝ, Real.exp (-G y 0) :=
    even_logconcave_max_at_zero hG_even hG_mid hG_decay
  have hG0_le : ∫ y : Fin s → ℝ, Real.exp (-G y 0) ≤ 3 * Z := by
    have hpt : ∀ y : Fin s → ℝ, Real.exp (-G y 0) ≤ Real.exp 1 * Real.exp (-F y) := fun y => by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hFy : F y ≤ liftCost E.V S.D L σ (U.mulVec y + W.mulVec (wG y 0)) := hF_min y (wG y 0)
      rw [hf_split] at hFy
      have huj := huj_le (E.V.mulVec (U.mulVec y + W.mulVec (wG y 0)) j)
      have hG0 : G y 0 = fRem (U.mulVec y + W.mulVec (wG y 0)) + pen (E.V.mulVec (U.mulVec y + W.mulVec (wG y 0)) j) := by
        dsimp only [G]; rw [sub_zero]
      linarith
    have hint := integral_mono (hasGaussianDecay_integrable (hG_decay 0)) (hZ_int.const_mul (Real.exp 1)) hpt
    rw [integral_const_mul] at hint
    have he3 : Real.exp 1 ≤ 3 := by
      have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by have := Real.add_one_le_exp (-(1 / 6 : ℝ)); linarith
      rw [Real.exp_neg] at h1
      have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 5 / 6) (Real.exp_pos _)).mp h1; linarith
      have h3 : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 6).trans (by norm_num)
    exact hint.trans (mul_le_mul_of_nonneg_right he3 hZ_pos.le)
  refine ⟨G, hG_decay, fun a => (hG_max0 a).trans hG0_le, fun kZ y hbox => ?_⟩
  obtain ⟨y', wy, he_split⟩ := hsurj (e y) (he_H y).1
  have hy' : y' = y := by
    have h1 := (he_H y).2
    rw [← he_split, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, hUW,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at h1
    exact h1
  rw [hy'] at he_split
  have h1 := hG_le y (2 * (kZ : ℝ) * h) wy
  rw [he_split, hpen_zero _ hbox, add_zero] at h1
  have hFsp := hf_split (e y); rw [← hF_eq y] at hFsp
  linarith

/-- **Section 4.5 Box-Sum Exponential Moment & Coordinate Cap Tail (`box_sum_exp_moment`)**:
For ANY `j : Fin d`, `u_j(z) = (α_j / 2) z^2 + ψ(z / σ_j)` satisfies:
1. `∫ y, exp(u_j((V (e y))_j) / 2) * exp(-F y) ≤ (5200 / b) * Z`!
2. `∫ y in {y | σ_j ≤ |(V (e y))_j|}, exp(-F y) ≤ (5200 / b) * exp(-L^2 / 36) * Z`! -/
theorem box_sum_exp_moment {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    (hF_eq : ∀ y, F y = liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y))
    (hF_min : ∀ y w, F y ≤ liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν))
      ((subspaceBasisMat (H ⊓ euclidOrthComp K)).mulVec y + (subspaceBasisMat K).mulVec w))
    (he_H : ∀ y, e y ∈ H ∧ (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec (e y) = y)
    (he_cont : Continuous e)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (j : Fin d) :
    let L := cutoffScale d
    let σ := localSigma b (lawU ν)
    let uj : ℝ → ℝ := fun z => (S.α j / 2) * z ^ 2 + cutoffPsi L (z / σ j)
    let Z : ℝ := ∫ y, Real.exp (-F y)
    Integrable (fun y => Real.exp (uj (E.V.mulVec (e y) j) / 2) * Real.exp (-F y)) ∧
    (∫ y, Real.exp (uj (E.V.mulVec (e y) j) / 2) * Real.exp (-F y)) ≤ (5200 / b) * Z ∧
    (∫ y in {y | σ j ≤ |E.V.mulVec (e y) j|}, Real.exp (-F y)) ≤
      (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by
  intro L σ uj Z
  let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ i, 1 ≤ lawU ν i := fun i => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (i, true)) (hν.1 (i, false)))]
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hσ_pos : ∀ i, 0 < σ i := fun i => localSigma_pos hd hb0 hu i
  have hαj : 0 < S.α j := S.alpha_pos hd hν j
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  let h : ℝ := min (Real.sqrt (S.α j))⁻¹ (σ j / 2)
  have hh_pos : 0 < h := lt_min (inv_pos.mpr (Real.sqrt_pos.mpr hαj)) (half_pos (hσ_pos j))
  obtain ⟨G, hG_decay, hG_le_3Z, hG_le_F⟩ :=
    box_sum_exp_moment_core hd E hKH hb0 hν S hF_eq hF_min he_H hdecay j
  have hbox_pt : ∀ (kZ : ℤ) (y : Fin s → ℝ), |E.V.mulVec (e y) j - 2 * (kZ : ℝ) * h| ≤ h →
      Real.exp (uj (E.V.mulVec (e y) j) / 2) * Real.exp (-F y) ≤
        Real.exp (-(S.α j * h ^ 2 / 4) * (max 0 (2 * |(kZ : ℝ)| - 1)) ^ 2) *
          Real.exp (-G y (2 * (kZ : ℝ) * h)) := by
    intro kZ y hbox
    have hGF : G y (2 * (kZ : ℝ) * h) ≤ F y - uj (E.V.mulVec (e y) j) := hG_le_F kZ y hbox
    have huz_ge : (S.α j * h ^ 2 / 4) * (max 0 (2 * |(kZ : ℝ)| - 1)) ^ 2 ≤ uj (E.V.mulVec (e y) j) / 2 := by
      have habs_z : max 0 (2 * |(kZ : ℝ)| - 1) * h ≤ |E.V.mulVec (e y) j| := by
        rcases le_or_gt (2 * |(kZ : ℝ)| - 1) 0 with h0 | hpos
        · rw [max_eq_left h0, zero_mul]; exact abs_nonneg _
        · rw [max_eq_right hpos.le]
          have htri : |2 * (kZ : ℝ) * h| - |E.V.mulVec (e y) j| ≤ |E.V.mulVec (e y) j - 2 * (kZ : ℝ) * h| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh_pos] at htri
          linarith
      have hsq := pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) hh_pos.le) habs_z 2
      rw [mul_pow, sq_abs] at hsq
      have hpsi_nn : 0 ≤ cutoffPsi L (E.V.mulVec (e y) j / σ j) := cutoffPsi_nonneg hL1 _
      dsimp only [uj]
      nlinarith
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Lower bound `r := α_j * h^2 / 4 ≥ b^2 / (4 * 186624)`!
  let r : ℝ := S.α j * h ^ 2 / 4
  have hr_ge : b ^ 2 / 746496 ≤ r := by
    have hσα : b ^ 2 / 46656 ≤ (σ j) ^ 2 * S.α j :=
      localSigma_sq_mul_alpha_ge hd hb0 hu (fun i => by
        rw [S.hα_def]; exact div_le_div_of_nonneg_right (by linarith [S.htStar_nn i]) hd_pos.le) j
    have hαh2 : b ^ 2 / 186624 ≤ S.α j * h ^ 2 := by
      dsimp only [h]
      rcases le_total (Real.sqrt (S.α j))⁻¹ (σ j / 2) with hmin | hmin
      · rw [min_eq_left hmin, inv_pow, Real.sq_sqrt hαj.le, mul_inv_cancel₀ hαj.ne']
        have : b ^ 2 ≤ 1 := by nlinarith
        linarith
      · rw [min_eq_right hmin]; linarith
    dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  -- Uniform finite-box sum bound `≤ (5200 / b) * Z` for EVERY `K_box : ℕ`!
  let φ : (Fin s → ℝ) → ℝ := fun y => Real.exp (uj (E.V.mulVec (e y) j) / 2) * Real.exp (-F y)
  have hφ_cont : Continuous φ := by
    have hV : Continuous (fun y : Fin s → ℝ => E.V.mulVec (e y) j) :=
      (continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)
    have huj_c : Continuous uj :=
      (continuous_const.mul (continuous_id.pow 2)).add ((continuous_cutoffPsi hL1).comp (continuous_id.div_const (σ j)))
    exact (Real.continuous_exp.comp ((huj_c.comp hV).div_const 2)).mul hdecay.1
  have hφ_pos : ∀ y, 0 < φ y := fun y => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have htrunc_le : ∀ K_box : ℕ,
      let S_K : Set (Fin s → ℝ) := {y | |E.V.mulVec (e y) j| ≤ (2 * (K_box : ℝ) + 1) * h}
      IntegrableOn φ S_K volume ∧ ∫ y in S_K, φ y ≤ (5200 / b) * Z := by
    intro K_box S_K
    -- Pointwise domination on `S_K`: `φ y ≤ ∑ k ∈ Icc (-K_box) K_box, c_k * exp(-G y (2 k h))`!
    let cK : ℤ → ℝ := fun kZ => Real.exp (-r * (max 0 (2 * |(kZ : ℝ)| - 1)) ^ 2)
    let dom : (Fin s → ℝ) → ℝ := fun y => ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ),
      cK kZ * Real.exp (-G y (2 * (kZ : ℝ) * h))
    have hdom_int : Integrable dom :=
      integrable_finsetSum _ fun kZ _ => (hasGaussianDecay_integrable (hG_decay _)).const_mul (cK kZ)
    have hpt_dom : ∀ y ∈ S_K, φ y ≤ dom y := by
      intro y hy
      -- Clamp `round q` into `[-K_box, K_box]`: still within `1/2` of `q` since `|q| ≤ K_box + 1/2`!
      let q : ℝ := E.V.mulVec (e y) j / (2 * h)
      have hq_abs : |q| ≤ (K_box : ℝ) + 1 / 2 := by
        dsimp only [q]; rw [abs_div, abs_of_pos (by linarith : 0 < 2 * h), div_le_iff₀ (by linarith)]
        have hy' : |E.V.mulVec (e y) j| ≤ (2 * (K_box : ℝ) + 1) * h := hy
        exact hy'.trans_eq (by ring)
      let kZ : ℤ := max (-(K_box : ℤ)) (min (K_box : ℤ) (round q))
      have hkZ_mem : kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ) := by
        rw [Finset.mem_Icc]
        refine ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
      have hrnd_clamp : |q - (kZ : ℝ)| ≤ 1 / 2 := by
        have hrnd : |q - (round q : ℝ)| ≤ 1 / 2 := abs_sub_round q
        rcases le_or_gt (round q) (K_box : ℤ) with hhi | hhi
        · rcases le_or_gt (-(K_box : ℤ)) (round q) with hlo | hlo
          · have : kZ = round q := by dsimp only [kZ]; rw [min_eq_right hhi, max_eq_right hlo]
            rw [this]; exact hrnd
          · have : kZ = -(K_box : ℤ) := by
              dsimp only [kZ]; rw [min_eq_right hhi, max_eq_left hlo.le]
            rw [this]; push_cast
            have hr_le : (round q : ℝ) ≤ -((K_box : ℝ) + 1) := by
              have : round q ≤ -(K_box : ℤ) - 1 := by omega
              have hcast : (round q : ℝ) ≤ ((-(K_box : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast this
              push_cast at hcast; linarith
            rw [abs_le] at hrnd hq_abs ⊢
            exact ⟨by linarith, by linarith⟩
        · have : kZ = (K_box : ℤ) := by
            dsimp only [kZ]; rw [min_eq_left hhi.le, max_eq_right (by omega : -(K_box : ℤ) ≤ K_box)]
          rw [this]; push_cast
          have hr_ge : (K_box : ℝ) + 1 ≤ (round q : ℝ) := by
            have : (K_box : ℤ) + 1 ≤ round q := by omega
            have hcast : (((K_box : ℤ) + 1 : ℤ) : ℝ) ≤ (round q : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          rw [abs_le] at hrnd hq_abs ⊢
          exact ⟨by linarith, by linarith⟩
      have hkZ_box : |E.V.mulVec (e y) j - 2 * (kZ : ℝ) * h| ≤ h := by
        have hmul := mul_le_mul_of_nonneg_right hrnd_clamp (by linarith : 0 ≤ 2 * h)
        have hrew : |q - (kZ : ℝ)| * (2 * h) = |E.V.mulVec (e y) j - 2 * (kZ : ℝ) * h| := by
          rw [← abs_of_pos (by linarith : 0 < 2 * h), ← abs_mul]
          congr 1; dsimp only [q]
          have h2h : 2 * h ≠ 0 := by linarith
          field_simp [h2h]
        linarith
      exact (hbox_pt kZ y hkZ_box).trans (Finset.single_le_sum
        (f := fun k' => cK k' * Real.exp (-G y (2 * (k' : ℝ) * h)))
        (fun k' _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hkZ_mem)
    have hSK_meas : MeasurableSet S_K :=
      isClosed_le ((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs continuous_const
        |>.measurableSet
    have hφ_int_SK : IntegrableOn φ S_K volume :=
      Integrable.mono' hdom_int.integrableOn hφ_cont.aestronglyMeasurable
        (ae_restrict_of_forall_mem hSK_meas fun y hy => by
          rw [Real.norm_eq_abs, abs_of_pos (hφ_pos y)]; exact hpt_dom y hy)
    have hsum_cK : ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ), cK kZ ≤ 1 + 2 / Real.sqrt r :=
      sum_exp_neg_mul_sq_int_le hr_pos K_box
    have hdom_val : ∫ y : Fin s → ℝ, dom y ≤ (5200 / b) * Z := by
      dsimp only [dom]
      rw [integral_finsetSum _ fun kZ _ => (hasGaussianDecay_integrable (hG_decay _)).const_mul (cK kZ)]
      have hstep : ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ),
            ∫ y : Fin s → ℝ, cK kZ * Real.exp (-G y (2 * (kZ : ℝ) * h)) ≤
          (∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ), cK kZ) * (3 * Z) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun kZ _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hG_le_3Z _) (Real.exp_pos _).le
      have hrt_r : 1 / Real.sqrt r ≤ 864 / b := by
        have h1 : b / 864 ≤ Real.sqrt r := by
          have hsq : (b / 864) ^ 2 ≤ r := by
            have : (864 : ℝ) ^ 2 = 746496 := by norm_num
            rw [div_pow, this]; exact hr_ge
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at hrt
        calc 1 / Real.sqrt r ≤ 1 / (b / 864) := one_div_le_one_div_of_le (by positivity) h1
          _ = 864 / b := by field_simp
      have hcoef : (1 + 2 / Real.sqrt r) * 3 ≤ 5200 / b := by
        have h1b : 1 ≤ 1 / b := (one_le_div hb0).mpr hb1
        have h2r : 2 / Real.sqrt r ≤ 1728 / b := by
          linarith [hrt_r, show 2 / Real.sqrt r = 2 * (1 / Real.sqrt r) by ring,
            show (1728 : ℝ) / b = 2 * (864 / b) by ring]
        linarith [show (1 / b + 1728 / b) * 3 = 5187 / b by ring,
          show (5187 : ℝ) / b ≤ 5200 / b from div_le_div_of_nonneg_right (by norm_num) hb0.le]
      calc ∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ),
              ∫ y : Fin s → ℝ, cK kZ * Real.exp (-G y (2 * (kZ : ℝ) * h))
          ≤ (∑ kZ ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ), cK kZ) * (3 * Z) := hstep
        _ ≤ (1 + 2 / Real.sqrt r) * (3 * Z) := mul_le_mul_of_nonneg_right hsum_cK (by positivity)
        _ = ((1 + 2 / Real.sqrt r) * 3) * Z := by ring
        _ ≤ (5200 / b) * Z := mul_le_mul_of_nonneg_right hcoef hZ_pos.le
    refine ⟨hφ_int_SK, ?_⟩
    calc ∫ y in S_K, φ y ≤ ∫ y in S_K, dom y := setIntegral_mono_on hφ_int_SK hdom_int.integrableOn hSK_meas hpt_dom
      _ ≤ ∫ y : Fin s → ℝ, dom y := setIntegral_le_integral hdom_int (Eventually.of_forall fun y =>
          Finset.sum_nonneg fun kZ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ (5200 / b) * Z := hdom_val
  -- Monotone Convergence (`lintegral_iSup`) passes `K_box → ∞` to global `Integrable φ` and `∫ φ ≤ (5200 / b) Z`!
  let S_seq : ℕ → Set (Fin s → ℝ) := fun K => {y | |E.V.mulVec (e y) j| ≤ (2 * (K : ℝ) + 1) * h}
  have hS_meas : ∀ K, MeasurableSet (S_seq K) := fun K =>
    isClosed_le ((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs continuous_const
      |>.measurableSet
  let g_seq : ℕ → (Fin s → ℝ) → ENNReal := fun K y => ENNReal.ofReal ((S_seq K).indicator φ y)
  have hg_meas : ∀ K, Measurable (g_seq K) := fun K =>
    (hφ_cont.measurable.indicator (hS_meas K)).ennreal_ofReal
  have hg_mono : Monotone g_seq := fun K₁ K₂ hle y => by
    apply ENNReal.ofReal_le_ofReal
    by_cases h1 : y ∈ S_seq K₁
    · have h2 : y ∈ S_seq K₂ := by
        dsimp only [S_seq] at h1 ⊢
        have hK : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hle
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]
      exact Set.indicator_nonneg (fun _ _ => (hφ_pos _).le) y
  have hg_sup : ∀ y, (⨆ K, g_seq K y) = ENNReal.ofReal (φ y) := fun y => by
    refine le_antisymm (iSup_le fun K => ENNReal.ofReal_le_ofReal (by
      unfold Set.indicator; split_ifs
      · exact le_rfl
      · exact (hφ_pos y).le)) ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (|E.V.mulVec (e y) j| / h)
    have hmem : y ∈ S_seq K := by
      dsimp only [S_seq]
      have hlt := (div_lt_iff₀ hh_pos).mp hK
      have h1 : (K : ℝ) * h ≤ (2 * (K : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hh_pos.le
      exact hlt.le.trans h1
    calc ENNReal.ofReal (φ y) = g_seq K y := by dsimp only [g_seq]; rw [Set.indicator_of_mem hmem]
      _ ≤ ⨆ n, g_seq n y := le_iSup (fun n => g_seq n y) K
  have hlint_le : ∫⁻ y : Fin s → ℝ, ENNReal.ofReal (φ y) ≤ ENNReal.ofReal ((5200 / b) * Z) := by
    have hrew : (fun y => ENNReal.ofReal (φ y)) = fun y => ⨆ K, g_seq K y := funext fun y => (hg_sup y).symm
    rw [hrew, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun K => ?_
    obtain ⟨hintK, hleK⟩ := htrunc_le K
    have hind_int : Integrable ((S_seq K).indicator φ) := (integrable_indicator_iff (hS_meas K)).mpr hintK
    have h1 := ofReal_integral_eq_lintegral_ofReal hind_int (Eventually.of_forall fun y =>
      Set.indicator_nonneg (fun _ _ => (hφ_pos _).le) y)
    rw [integral_indicator (hS_meas K)] at h1
    rw [← h1]
    exact ENNReal.ofReal_le_ofReal hleK
  have hφ_int : Integrable φ := by
    refine ⟨hφ_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y => ‖φ y‖ₑ) = fun y => ENNReal.ofReal (φ y) := by
      funext y; rw [Real.enorm_eq_ofReal (hφ_pos y).le]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hφ_le : ∫ y : Fin s → ℝ, φ y ≤ (5200 / b) * Z := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall fun y => (hφ_pos y).le)
    rw [← h1] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  -- Coordinate cap tail by Markov on `exp(u_j(z_j) / 2)`!
  have hcap_tail : ∫ y in {y | σ j ≤ |E.V.mulVec (e y) j|}, Real.exp (-F y) ≤
      (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by
    let Bcap : Set (Fin s → ℝ) := {y | σ j ≤ |E.V.mulVec (e y) j|}
    have hB_meas : MeasurableSet Bcap :=
      isClosed_le continuous_const ((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs
        |>.measurableSet
    have hmarkov : Real.exp (L ^ 2 / 36) * (∫ y in Bcap, Real.exp (-F y)) ≤ ∫ y : Fin s → ℝ, φ y := by
      calc Real.exp (L ^ 2 / 36) * (∫ y in Bcap, Real.exp (-F y))
          = ∫ y in Bcap, Real.exp (L ^ 2 / 36) * Real.exp (-F y) := (integral_const_mul _ _).symm
        _ ≤ ∫ y in Bcap, φ y := setIntegral_mono_on (hZ_int.const_mul _).integrableOn hφ_int.integrableOn hB_meas
            fun y hy => by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              have ht1 : 1 ≤ |E.V.mulVec (e y) j| / σ j := (one_le_div (hσ_pos j)).mpr hy
              have hpsi_ge : L ^ 2 / 18 ≤ cutoffPsi L (E.V.mulVec (e y) j / σ j) := by
                have heq : cutoffPsi L (E.V.mulVec (e y) j / σ j) = cutoffPsi L (|E.V.mulVec (e y) j| / σ j) := by
                  rcases le_or_gt 0 (E.V.mulVec (e y) j) with hz0 | hz0
                  · rw [abs_of_nonneg hz0]
                  · rw [abs_of_neg hz0, neg_div, cutoffPsi_even]
                rw [heq]
                exact (cutoffPsi_one_ge hL1).trans (cutoffPsi_mono_nonneg hL1 zero_le_one ht1)
              dsimp only [uj]
              linarith [mul_nonneg (div_nonneg hαj.le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (E.V.mulVec (e y) j))]
        _ ≤ ∫ y : Fin s → ℝ, φ y := setIntegral_le_integral hφ_int (Eventually.of_forall fun y => (hφ_pos y).le)
    have hcomb := hmarkov.trans hφ_le
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(L ^ 2 / 36))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    linarith [show Real.exp (-(L ^ 2 / 36)) * ((5200 / b) * Z) = (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z by ring]
  exact ⟨hφ_int, hφ_le, hcap_tail⟩

/-! ### Part 2: Gaussian Row Tails, Curvature Concentration, Weighted Norm Tail & Rank-0 Walk -/

/-- Elementary telescoping bound: `∑ p : Fin P, 1 / ((p.1 + 1 : ℝ))^2 ≤ 2`! -/
lemma sum_inv_sq_fin_le_two (P : ℕ) :
    ∑ p : Fin P, (1 : ℝ) / ((p.1 + 1 : ℝ)) ^ 2 ≤ 2 := by
  have hnat : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ)) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
        have hrhs : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) =
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) := by field_simp; ring
        rw [hrhs]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      linarith
  cases P with
  | zero => simp
  | succ n =>
    have hrew : ∑ p : Fin (n + 1), (1 : ℝ) / ((p.1 + 1 : ℝ)) ^ 2 =
        ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ)) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((i + 1 : ℝ)) ^ 2) (n + 1)]
    rw [hrew]
    have h1 := hnat n
    have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Standard 1D Gaussian density tail: for any `x ≥ 0`,
`∫ t in {t | x ≤ |t|}, exp(-t^2 / 2) ≤ 2 * exp(-x^2 / 2) * ∫ t, exp(-t^2 / 2)`! -/
lemma std_gaussian_tail {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in {t : ℝ | x ≤ |t|}, Real.exp (-(t ^ 2) / 2)) ≤
      2 * Real.exp (-(x ^ 2) / 2) * ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) := by
  have hG_int : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hmgf : ∀ c : ℝ, ∫ t : ℝ, Real.exp (c * t) * Real.exp (-(t ^ 2) / 2) =
      Real.exp (c ^ 2 / 2) * ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) := fun c => by
    have hcomp : ∀ t : ℝ, Real.exp (c * t) * Real.exp (-(t ^ 2) / 2) =
        Real.exp (c ^ 2 / 2) * Real.exp (-((t - c) ^ 2) / 2) := fun t => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hcomp, integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) c]
  have hpos_tail : ∀ c : ℝ, 0 ≤ c →
      ∫ t in {t : ℝ | c ≤ t}, Real.exp (-(t ^ 2) / 2) ≤
        Real.exp (-(c ^ 2) / 2) * ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) := fun c hc => by
    have hint_c : Integrable (fun t : ℝ => Real.exp (c * t) * Real.exp (-(t ^ 2) / 2)) := by
      have heq : (fun t : ℝ => Real.exp (c * t) * Real.exp (-(t ^ 2) / 2)) =
          fun t => Real.exp (c ^ 2 / 2) * Real.exp (-((t - c) ^ 2) / 2) := by
        funext t; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (hG_int.comp_sub_right c).const_mul _
    have hmark : Real.exp (c ^ 2) * ∫ t in {t : ℝ | c ≤ t}, Real.exp (-(t ^ 2) / 2) ≤
        ∫ t : ℝ, Real.exp (c * t) * Real.exp (-(t ^ 2) / 2) := by
      calc Real.exp (c ^ 2) * ∫ t in {t : ℝ | c ≤ t}, Real.exp (-(t ^ 2) / 2)
          = ∫ t in {t : ℝ | c ≤ t}, Real.exp (c ^ 2) * Real.exp (-(t ^ 2) / 2) := (integral_const_mul _ _).symm
        _ ≤ ∫ t in {t : ℝ | c ≤ t}, Real.exp (c * t) * Real.exp (-(t ^ 2) / 2) :=
            setIntegral_mono_on (hG_int.const_mul _).integrableOn hint_c.integrableOn
              (measurableSet_le measurable_const measurable_id) fun t ht => by
                have ht' : c ≤ t := ht
                exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
        _ ≤ ∫ t : ℝ, Real.exp (c * t) * Real.exp (-(t ^ 2) / 2) :=
            setIntegral_le_integral hint_c (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rw [hmgf c] at hmark
    have hmul := mul_le_mul_of_nonneg_left hmark (Real.exp_pos (-(c ^ 2))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add] at hmul
    simpa [show -(c ^ 2) + c ^ 2 / 2 = -(c ^ 2) / 2 by ring] using hmul
  have hunion : {t : ℝ | x ≤ |t|} = {t : ℝ | x ≤ t} ∪ {t : ℝ | x ≤ -t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  have hmeas_pos : MeasurableSet {t : ℝ | x ≤ t} := measurableSet_le measurable_const measurable_id
  have hmeas_neg : MeasurableSet {t : ℝ | x ≤ -t} := measurableSet_le measurable_const measurable_neg
  have hneg_tail : ∫ t in {t : ℝ | x ≤ -t}, Real.exp (-(t ^ 2) / 2) =
      ∫ t in {t : ℝ | x ≤ t}, Real.exp (-(t ^ 2) / 2) := by
    rw [← integral_indicator hmeas_neg, ← integral_indicator hmeas_pos]
    have h1 := MeasureTheory.integral_neg_eq_self
      (fun t : ℝ => Set.indicator {u : ℝ | x ≤ u} (fun u => Real.exp (-(u ^ 2) / 2)) t) volume
    have hind1 : (fun t : ℝ => Set.indicator {u : ℝ | x ≤ u} (fun u => Real.exp (-(u ^ 2) / 2)) (-t)) =
        Set.indicator {u : ℝ | x ≤ -u} (fun u => Real.exp (-(u ^ 2) / 2)) := by
      funext t; unfold Set.indicator; simp only [Set.mem_ofPred_eq, neg_sq]
    rw [hind1] at h1
    exact h1
  rw [hunion, ← integral_indicator (hmeas_pos.union hmeas_neg)]
  have hsub : ∫ t : ℝ, Set.indicator ({t : ℝ | x ≤ t} ∪ {t : ℝ | x ≤ -t}) (fun u => Real.exp (-(u ^ 2) / 2)) t ≤
      (∫ t in {t : ℝ | x ≤ t}, Real.exp (-(t ^ 2) / 2)) + ∫ t in {t : ℝ | x ≤ -t}, Real.exp (-(t ^ 2) / 2) := by
    rw [← integral_indicator hmeas_pos, ← integral_indicator hmeas_neg,
      ← integral_add (hG_int.indicator hmeas_pos) (hG_int.indicator hmeas_neg)]
    refine integral_mono (hG_int.indicator (hmeas_pos.union hmeas_neg))
      ((hG_int.indicator hmeas_pos).add (hG_int.indicator hmeas_neg)) fun t => ?_
    unfold Set.indicator
    by_cases h1 : t ∈ {u : ℝ | x ≤ u} <;> by_cases h2 : t ∈ {u : ℝ | x ≤ -u} <;>
      simp [h1, h2, (Real.exp_pos _).le]
  rw [hneg_tail] at hsub
  linarith [hpos_tail x hx]

/-- Geometric tail helper: for `c ≥ 1` and any `P : ℕ`,
`∑ p : Fin P, exp(-c * (p.1 + 1 : ℝ)^2) ≤ 2 * exp(-c)`! -/
lemma sum_exp_neg_sq_le_two_exp {c : ℝ} (hc : 1 ≤ c) (P : ℕ) :
    ∑ p : Fin P, Real.exp (-c * ((p.1 + 1 : ℝ)) ^ 2) ≤ 2 * Real.exp (-c) := by
  have hterm : ∀ p : Fin P, Real.exp (-c * ((p.1 + 1 : ℝ)) ^ 2) ≤
      Real.exp (-c) * (1 / 2 : ℝ) ^ p.1 := fun p => by
    have hsq : (p.1 + 1 : ℝ) ≤ ((p.1 + 1 : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (p.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      nlinarith
    have hexp1 : Real.exp (-c * ((p.1 + 1 : ℝ)) ^ 2) ≤ Real.exp (-c * (p.1 + 1 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-c * (p.1 + 1 : ℝ)) = Real.exp (-c) * (Real.exp (-c)) ^ p.1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hec_le : Real.exp (-c) ≤ 1 / 2 := by
      have h1 : Real.exp (-c) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
      exact h1.trans h3
    calc Real.exp (-c * ((p.1 + 1 : ℝ)) ^ 2) ≤ Real.exp (-c) * (Real.exp (-c)) ^ p.1 := by
          rw [← hexp2]; exact hexp1
      _ ≤ Real.exp (-c) * (1 / 2 : ℝ) ^ p.1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hec_le p.1) (Real.exp_pos _).le
  have hgeom : ∑ p : Fin P, (1 / 2 : ℝ) ^ p.1 ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i) P]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ P := by positivity
    have hval : ((1 / 2 : ℝ) ^ P - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ P) := by ring
    linarith
  calc ∑ p : Fin P, Real.exp (-c * ((p.1 + 1 : ℝ)) ^ 2)
      ≤ ∑ p : Fin P, Real.exp (-c) * (1 / 2 : ℝ) ^ p.1 := Finset.sum_le_sum fun p _ => hterm p
    _ = Real.exp (-c) * ∑ p : Fin P, (1 / 2 : ℝ) ^ p.1 := (Finset.mul_sum ..).symm
    _ ≤ Real.exp (-c) * 2 := mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = 2 * Real.exp (-c) := mul_comm _ _

/-- Local length logarithm `ℓ = ⌈log_2(2 + N)⌉` (Proposition 5). -/
noncomputable def localEll (N : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (2 + (N : ℝ)))

lemma localEll_ge_two {N : ℕ} (hN : 1 ≤ N) : 2 ≤ localEll N := by
  unfold localEll
  have h1 : (2 : ℝ) < 2 + (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : (1 : ℝ) < Real.logb 2 (2 + (N : ℝ)) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) h1
  have hceil : (1 : ℝ) < (Nat.ceil (Real.logb 2 (2 + (N : ℝ))) : ℝ) :=
    hlog.trans_le (Nat.le_ceil _)
  have hnat : 1 < Nat.ceil (Real.logb 2 (2 + (N : ℝ))) := by exact_mod_cast hceil
  omega

lemma two_add_N_le_two_pow_localEll (N : ℕ) :
    2 + (N : ℝ) ≤ (2 : ℝ) ^ (localEll N) := by
  have hpos : (0 : ℝ) < 2 + (N : ℝ) := by positivity
  have h1 : Real.logb 2 (2 + (N : ℝ)) ≤ (localEll N : ℝ) := Nat.le_ceil _
  calc 2 + (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (2 + (N : ℝ))) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
    _ ≤ (2 : ℝ) ^ (localEll N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2 : ℝ) ^ (localEll N) := Real.rpow_natCast 2 (localEll N)

/-- Exact 1D second-difference bound for `cutoffPsi L`:
`ψ(x + h) + ψ(x - h) - 2 ψ(x) ≤ h^2 * (ψ''(x) + 36 L^5 |h|)`! -/
lemma cutoffPsi_second_diff_le {L : ℝ} (hL : 1 ≤ L) (x h : ℝ) :
    cutoffPsi L (x + h) + cutoffPsi L (x - h) - 2 * cutoffPsi L x ≤
      h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|) := by
  let g : ℝ → ℝ := fun t => cutoffPsi L (x + t * h) + cutoffPsi L (x - t * h) - 2 * cutoffPsi L x
  let g' : ℝ → ℝ := fun t => h * (cutoffPsi' L (x + t * h) - cutoffPsi' L (x - t * h))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => cutoffPsi L (x + s * h)) (cutoffPsi' L (x + t * h) * h) t := by
      have ha : HasDerivAt (fun s : ℝ => x + s * h) h t := by
        simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).mul_const h)
      exact (hasDerivAt_cutoffPsi hL (x + t * h)).comp t ha
    have h2 : HasDerivAt (fun s : ℝ => cutoffPsi L (x - s * h)) (cutoffPsi' L (x - t * h) * (-h)) t := by
      have ha : HasDerivAt (fun s : ℝ => x - s * h) (-h) t := by
        simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).mul_const h)
      exact (hasDerivAt_cutoffPsi hL (x - t * h)).comp t ha
    exact ((h1.fun_add h2).fun_sub (hasDerivAt_const t (2 * cutoffPsi L x))).congr_deriv (by
      dsimp only [g']; ring)
  have hg'_cont : Continuous g' :=
    continuous_const.mul
      (((continuous_cutoffPsi' hL).comp (continuous_const.add (continuous_id.mul continuous_const))).sub
       ((continuous_cutoffPsi' hL).comp (continuous_const.sub (continuous_id.mul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hg_deriv t) (hg'_cont.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by dsimp only [g]; simp; ring
  have hg1 : g 1 = cutoffPsi L (x + h) + cutoffPsi L (x - h) - 2 * cutoffPsi L x := by
    dsimp only [g]; simp
  rw [hg1, hg0, sub_zero] at hftc
  have hg'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g' t ≤ 2 * t * (h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|)) := by
    intro t ht
    have hd_inner : ∀ r : ℝ,
        HasDerivAt (fun s : ℝ => cutoffPsi' L (x + s * h)) (cutoffPsi'' L (x + r * h) * h) r := fun r => by
      have ha : HasDerivAt (fun s : ℝ => x + s * h) h r := by
        simpa using (hasDerivAt_const r x).fun_add ((hasDerivAt_id' r).mul_const h)
      exact (hasDerivAt_cutoffPsi' hL (x + r * h)).comp r ha
    have hcont_in : Continuous (fun r : ℝ => cutoffPsi'' L (x + r * h) * h) :=
      ((continuous_cutoffPsi'' hL).comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd_inner r) (hcont_in.intervalIntegrable (-t) t)
    have hsub_eq : cutoffPsi' L (x + t * h) - cutoffPsi' L (x - t * h) =
        ∫ r in (-t)..t, cutoffPsi'' L (x + r * h) * h := by
      have : x + -t * h = x - t * h := by ring
      rw [this] at hftc2; exact hftc2.symm
    have hg'_eq : g' t = ∫ r in (-t)..t, h ^ 2 * cutoffPsi'' L (x + r * h) := by
      dsimp only [g']
      rw [hsub_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hg'_eq]
    have hle_t : -t ≤ t := by linarith [ht.1]
    calc ∫ r in (-t)..t, h ^ 2 * cutoffPsi'' L (x + r * h)
        ≤ ∫ _r in (-t)..t, h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|) := by
          refine intervalIntegral.integral_mono_on hle_t
            ((continuous_const.mul ((continuous_cutoffPsi'' hL).comp
              (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable (-t) t)
            intervalIntegrable_const fun r hr => ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
          have hlip := cutoffPsi''_lipschitz hL x (x + r * h)
          rw [show x + r * h - x = r * h by ring, abs_mul] at hlip
          have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.2]⟩
          have hrh : |r| * |h| ≤ |h| := (mul_le_mul_of_nonneg_right hr_abs (abs_nonneg h)).trans_eq (one_mul _)
          linarith [(abs_le.mp hlip).2, mul_le_mul_of_nonneg_left hrh (by positivity : (0 : ℝ) ≤ 36 * L ^ 5)]
      _ = 2 * t * (h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint_rhs : ∫ t in (0 : ℝ)..1, 2 * t * (h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|)) =
      h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|) := by
    have hrew : (fun t : ℝ => 2 * t * (h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|))) =
        fun t => (2 * (h ^ 2 * (cutoffPsi'' L x + 36 * L ^ 5 * |h|))) * t := funext fun t => by ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_id]; ring
  rw [← hftc, ← hint_rhs]
  exact intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
    (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1) hg'_le

/-- Pointwise scalar bound: `(priceG x)^12 / priceA x ≤ 14^14` for all `x ≥ 1`. -/
lemma priceG_pow_twelve_div_priceA_le {x : ℝ} (hx : 1 ≤ x) :
    (priceG x) ^ 12 / priceA x ≤ (14 : ℝ) ^ 14 := by
  have hx0 : 0 < x := by linarith
  have hH_le_G : priceH x ≤ priceG x := by
    unfold priceH priceG; linarith [Real.log_nonneg hx]
  have hG_nn : 0 ≤ priceG x := (priceG_pos hx).le
  have hH_nn : 0 ≤ priceH x := (priceH_pos hx).le
  have h1 : (priceG x) ^ 12 / priceA x = (priceG x) ^ 12 * (priceH x) ^ 2 / x := by
    unfold priceA; field_simp [(priceH_pos hx).ne', hx0.ne']
  have h2 : (priceG x) ^ 12 * (priceH x) ^ 2 ≤ (priceG x) ^ 14 := by
    have hsq : (priceH x) ^ 2 ≤ (priceG x) ^ 2 := pow_le_pow_left₀ hH_nn hH_le_G 2
    calc (priceG x) ^ 12 * (priceH x) ^ 2
        ≤ (priceG x) ^ 12 * (priceG x) ^ 2 := mul_le_mul_of_nonneg_left hsq (pow_nonneg hG_nn 12)
      _ = (priceG x) ^ 14 := by ring
  have hlog : priceG x ≤ 14 * x ^ (1 / 14 : ℝ) := by
    unfold priceG
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 14 : ℝ))
    rw [Real.log_rpow hx0] at hle
    linarith
  have hpow : (priceG x) ^ 14 ≤ (14 : ℝ) ^ 14 * x := by
    calc (priceG x) ^ 14 ≤ (14 * x ^ (1 / 14 : ℝ)) ^ 14 := pow_le_pow_left₀ hG_nn hlog 14
      _ = (14 : ℝ) ^ 14 * (x ^ (1 / 14 : ℝ)) ^ (14 : ℕ) := mul_pow _ _ _
      _ = (14 : ℝ) ^ 14 * x := by
          rw [← Real.rpow_natCast (x ^ (1 / 14 : ℝ)), ← Real.rpow_mul hx0.le]; norm_num
  rw [h1]
  exact (div_le_iff₀ hx0).mpr (h2.trans hpow)

/-- Pointwise scalar bound: `(priceG x)^6 ≤ 6^6 * x` for all `x ≥ 1`. -/
lemma priceG_pow_six_le {x : ℝ} (hx : 1 ≤ x) :
    (priceG x) ^ 6 ≤ (6 : ℝ) ^ 6 * x := by
  have hx0 : 0 < x := by linarith
  have hlog : priceG x ≤ 6 * x ^ (1 / 6 : ℝ) := by
    unfold priceG
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 6 : ℝ))
    rw [Real.log_rpow hx0] at hle
    linarith
  calc (priceG x) ^ 6 ≤ (6 * x ^ (1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ (priceG_pos hx).le hlog 6
    _ = (6 : ℝ) ^ 6 * (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := mul_pow _ _ _
    _ = (6 : ℝ) ^ 6 * x := by
        rw [← Real.rpow_natCast (x ^ (1 / 6 : ℝ)), ← Real.rpow_mul hx0.le]; norm_num

lemma sum_priceG_pow_six_le {d : ℕ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    ∑ j : Fin d, (priceG (lawU ν j)) ^ 6 ≤ 139968 * (d : ℝ) := by
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  calc ∑ j : Fin d, (priceG (lawU ν j)) ^ 6
      ≤ ∑ j : Fin d, (6 : ℝ) ^ 6 * lawU ν j := Finset.sum_le_sum fun j _ => priceG_pow_six_le (hu j)
    _ = (6 : ℝ) ^ 6 * ∑ j : Fin d, lawU ν j := (Finset.mul_sum ..).symm
    _ = (6 : ℝ) ^ 6 * (3 * (d : ℝ)) := by rw [sum_lawU hν]
    _ = 139968 * (d : ℝ) := by ring

/-- Consolidated large-`d` numerical inequalities for `Real.logb 2 (d : ℝ) ≥ 2500000`
(`d ≥ 2^2500000`, `d^(-1/32) ≤ b ≤ 1`, `N ≥ 1`, `ℓ = localEll N ≤ (2 + log_2(2 d))^270`). -/
lemma large_d_scale_bounds {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ))
    {b : ℝ} (hb_low : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (_hb1 : b ≤ 1)
    (hℓ_bound : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ)) :
    let L : ℝ := cutoffScale d
    let ℓ : ℕ := localEll N
    2 ^ 32 ≤ d ∧
    L ≤ (d : ℝ) ^ (1 / 256 : ℝ) ∧
    L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) ≤ (10 : ℝ) ^ (-40 : ℤ) ∧
    3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) ≤ 1 / 100 ∧
    3 * ((N : ℝ) + 1) * Real.exp (-10 * L) ≤ 1 / 100 ∧
    3 * ((N : ℝ) + 1) * (4 * Real.exp (-8 * (ℓ : ℝ))) ≤ 1 / 100 ∧
    3 * ((N : ℝ) + 1) * Real.exp (-4 * (ℓ : ℝ)) ≤ 1 / 100 ∧
    3 * ((N : ℝ) + 1) * (2 + (N : ℝ)) ^ (-30 : ℤ) ≤ 1 / 100 := by
  intro L ℓ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_low
  let x : ℝ := Real.logb 2 (d : ℝ)
  have hx_ge : (2500000 : ℝ) ≤ x := hd_large
  have hd_eq : (d : ℝ) = (2 : ℝ) ^ x := (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (2 * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
    have h2 : Real.exp (1 : ℝ) ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h3 : (1 : ℝ) ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  -- (1) `2^32 ≤ d`
  have hd32 : 2 ^ 32 ≤ d := by
    have h1 : ((2 ^ 32 : ℕ) : ℝ) ≤ (d : ℝ) := by
      rw [hd_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
    exact_mod_cast h1
  -- (2) `L ≤ d^(1/256)`
  have hL_pos : 0 < L := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) _) (cutoffScale_ge hd)
  have h2d_log : 2 + Real.logb 2 (2 * (d : ℝ)) = 3 + x := by
    rw [Real.logb_mul (by norm_num) hd_pos.ne', Real.logb_self_eq_one (by norm_num)]
    dsimp only [x]; ring
  have hL_le : L ≤ (d : ℝ) ^ (1 / 256 : ℝ) := by
    have hlogx : Real.logb 2 x ≤ x / (524288 : ℝ) + 20 := by
      have hx_pos : 0 < x := by linarith only [hx_ge]
      have h2_20 : (0 : ℝ) < (2 : ℝ) ^ (20 : ℕ) := pow_pos (by norm_num) 20
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos h2_20)
      rw [Real.log_div hx_pos.ne' h2_20.ne', Real.log_pow] at h1
      have h20_val : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
      rw [h20_val] at h1
      have h2 : Real.log x ≤ x / 1048576 + 20 * Real.log 2 := by linarith only [h1]
      have h3 : Real.logb 2 x = Real.log x / Real.log 2 := rfl
      rw [h3, div_le_iff₀ (by linarith only [hlog2_ge])]
      have h4 : x / 1048576 ≤ (x / 524288) * Real.log 2 := by
        have hrew : x / (1048576 : ℝ) = (x / 524288) * (1 / 2) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
      linarith only [h2, h4]
    have hlogL : Real.logb 2 L ≤ x / 256 := by
      have hL_up : L ≤ (2 : ℝ) ^ (273 : ℕ) * x ^ (272 : ℕ) := by
        have h3x : 3 + x ≤ 2 * x := by linarith only [hx_ge]
        have hpow_le : (3 + x) ^ (272 : ℕ) ≤ (2 * x) ^ (272 : ℕ) :=
          pow_le_pow_left₀ (by linarith only [hx_ge]) h3x 272
        have hceil_le : L ≤ 2 * (3 + x) ^ (272 : ℕ) := by
          unfold L cutoffScale
          rw [h2d_log]
          have h1 : (1 : ℝ) ≤ (3 + x) ^ (272 : ℕ) := one_le_pow₀ (by linarith only [hx_ge])
          have hlt := Nat.ceil_lt_add_one (pow_nonneg (by linarith only [hx_ge] : (0 : ℝ) ≤ 3 + x) 272)
          have hadd : (3 + x) ^ (272 : ℕ) + 1 ≤ 2 * (3 + x) ^ (272 : ℕ) := by
            have hsum := add_le_add (le_refl ((3 + x) ^ (272 : ℕ))) h1
            simpa only [two_mul] using hsum
          exact hlt.le.trans hadd
        calc L ≤ 2 * (3 + x) ^ (272 : ℕ) := hceil_le
          _ ≤ 2 * (2 * x) ^ (272 : ℕ) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
          _ = (2 : ℝ) ^ (273 : ℕ) * x ^ (272 : ℕ) := by
              rw [mul_pow, ← mul_assoc, ← pow_succ']
      have h1 : Real.logb 2 L ≤ Real.logb 2 ((2 : ℝ) ^ (273 : ℕ) * x ^ (272 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) hL_pos hL_up
      rw [Real.logb_mul (pow_ne_zero 273 (by norm_num)) (pow_ne_zero 272 (by linarith only [hx_ge])),
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
      push_cast at h1
      have h2 : (273 : ℝ) * 1 + (272 : ℝ) * (x / 524288 + 20) ≤ x / 256 := by linarith only [hx_ge]
      have h3 := mul_le_mul_of_nonneg_left hlogx (by norm_num : (0 : ℝ) ≤ 272)
      linarith only [h1, h2, h3]
    calc L = (2 : ℝ) ^ (Real.logb 2 L) := (Real.rpow_logb (by norm_num) (by norm_num) hL_pos).symm
      _ ≤ (2 : ℝ) ^ (x / 256) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogL
      _ = ((2 : ℝ) ^ x) ^ (1 / 256 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (d : ℝ) ^ (1 / 256 : ℝ) := by rw [← hd_eq]
  -- (3) `L^6 * b^(-3) / √d ≤ 10^(-40)`
  have hL6_small : L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) ≤ (10 : ℝ) ^ (-40 : ℤ) := by
    have hL6 : L ^ 6 ≤ (d : ℝ) ^ (6 / 256 : ℝ) := by
      calc L ^ 6 ≤ ((d : ℝ) ^ (1 / 256 : ℝ)) ^ 6 := pow_le_pow_left₀ hL_pos.le hL_le 6
        _ = (d : ℝ) ^ (6 / 256 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num
    have hb3 : b ^ (-3 : ℤ) ≤ (d : ℝ) ^ (3 / 32 : ℝ) := by
      have h1 : b ^ (3 : ℕ) ≥ ((d : ℝ) ^ (-1 / 32 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _) hb_low 3
      rw [zpow_neg, show b ^ (3 : ℤ) = b ^ 3 by rfl]
      calc (b ^ 3)⁻¹ ≤ (((d : ℝ) ^ (-1 / 32 : ℝ)) ^ 3)⁻¹ := inv_anti₀ (by positivity) h1
        _ = (d : ℝ) ^ (3 / 32 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, ← Real.rpow_neg hd_pos.le]
            congr 1; norm_num
    have hprod : L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) ≤ (d : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
      calc L ^ 6 * b ^ (-3 : ℤ) * (d : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (d : ℝ) ^ (6 / 256 : ℝ) * (d : ℝ) ^ (3 / 32 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            gcongr
        _ = (d : ℝ) ^ (6 / 256 + 3 / 32 + -(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        _ ≤ (d : ℝ) ^ (-1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
    have hd_tiny : (d : ℝ) ^ (-1 / 4 : ℝ) ≤ (10 : ℝ) ^ (-40 : ℤ) := by
      rw [hd_eq, ← Real.rpow_mul (by norm_num), zpow_neg, show (10 : ℝ) ^ (40 : ℤ) = (10 : ℝ) ^ 40 by rfl]
      have h10_le : (10 : ℝ) ^ 40 ≤ (2 : ℝ) ^ (160 : ℕ) := by
        calc (10 : ℝ) ^ 40 ≤ (16 : ℝ) ^ 40 := pow_le_pow_left₀ (by norm_num) (by norm_num) 40
          _ = ((2 : ℝ) ^ 4) ^ 40 := by rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
          _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
      have h2_le : (2 : ℝ) ^ (160 : ℕ) ≤ (2 : ℝ) ^ (x / 4) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx_ge])
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 40) (h10_le.trans h2_le)
      rwa [← Real.rpow_neg (by norm_num), show -(x / 4) = x * (-1 / 4) by ring] at hinv
    exact hprod.trans hd_tiny
  -- (4)–(5) Exponential dominance of `L` over `x` and `ℓ`!
  have hL_ge_ell : (1000 : ℝ) * (x + (ℓ : ℝ) + 100) ≤ L := by
    have hL_lb : (3 + x) ^ (272 : ℕ) ≤ L := by
      unfold L cutoffScale; rw [h2d_log]; exact Nat.le_ceil _
    have hℓ_lb : (ℓ : ℝ) ≤ (3 + x) ^ (270 : ℕ) := by rwa [h2d_log] at hℓ_bound
    have hpow2 : (3 + x) ^ (272 : ℕ) = (3 + x) ^ (2 : ℕ) * (3 + x) ^ (270 : ℕ) := by
      rw [← pow_add]
    have hx_le_sq : x + 100 ≤ (3 + x) ^ (2 : ℕ) := by nlinarith only [hx_ge]
    have hx_le : x + 100 ≤ (3 + x) ^ (270 : ℕ) :=
      hx_le_sq.trans (pow_le_pow_right₀ (by linarith only [hx_ge]) (by norm_num))
    have htot : x + (ℓ : ℝ) + 100 ≤ 2 * (3 + x) ^ (270 : ℕ) := by
      calc x + (ℓ : ℝ) + 100 = (x + 100) + (ℓ : ℝ) := by ring
        _ ≤ (3 + x) ^ (270 : ℕ) + (3 + x) ^ (270 : ℕ) := add_le_add hx_le hℓ_lb
        _ = 2 * (3 + x) ^ (270 : ℕ) := (two_mul _).symm
    have h2000 : (2000 : ℝ) ≤ (3 + x) ^ (2 : ℕ) := by nlinarith only [hx_ge]
    calc (1000 : ℝ) * (x + (ℓ : ℝ) + 100)
        ≤ 1000 * (2 * (3 + x) ^ (270 : ℕ)) := mul_le_mul_of_nonneg_left htot (by norm_num)
      _ = 2000 * (3 + x) ^ (270 : ℕ) := by rw [← mul_assoc]; norm_num
      _ ≤ (3 + x) ^ (2 : ℕ) * (3 + x) ^ (270 : ℕ) :=
          mul_le_mul_of_nonneg_right h2000 (pow_nonneg (by linarith only [hx_ge]) _)
      _ = (3 + x) ^ (272 : ℕ) := hpow2.symm
      _ ≤ L := hL_lb
  have hN1_le : (N : ℝ) + 1 ≤ Real.exp (ℓ : ℝ) := by
    have h1 := two_add_N_le_two_pow_localEll N
    have h2 : (2 : ℝ) ^ ℓ ≤ Real.exp (ℓ : ℝ) := by
      calc (2 : ℝ) ^ ℓ = (Real.exp (Real.log 2)) ^ ℓ := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp ((ℓ : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((ℓ : ℝ) * 1) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _))
        _ = Real.exp (ℓ : ℝ) := by rw [mul_one]
    linarith
  have h100_le_exp10 : (100 : ℝ) ≤ Real.exp 10 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hcap_fail : 3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) ≤ 1 / 100 := by
    have hd_exp : (d : ℝ) ≤ Real.exp x := by
      rw [hd_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlog2_le, hx_ge])
    have hbinv : b⁻¹ ≤ Real.exp (x / 32) := by
      have h1 : b⁻¹ ≤ ((d : ℝ) ^ (-1 / 32 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) hb_low
      rw [← Real.rpow_neg hd_pos.le, show -(-1 / 32 : ℝ) = 1 / 32 by norm_num, hd_eq,
        ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hlog2_le, hx_ge]))
    have hcoef_exp : 3 * (5200 : ℝ) ≤ Real.exp 20 := by
      have h2 : (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 20 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 20 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hpre : 3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) ≤ Real.exp ((ℓ : ℝ) + 2 * x + 20) := by
      rw [div_eq_mul_inv]
      calc 3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 * b⁻¹)
          = (3 * 5200) * ((N : ℝ) + 1) * (d : ℝ) * b⁻¹ := by ring
        _ ≤ Real.exp 20 * Real.exp (ℓ : ℝ) * Real.exp x * Real.exp (x / 32) := by gcongr
        _ = Real.exp (20 + (ℓ : ℝ) + x + x / 32) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp ((ℓ : ℝ) + 2 * x + 20) := Real.exp_le_exp.mpr (by linarith)
    have hL_ge36 : 36 ≤ L :=
      ((by norm_num : (36 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num) (by omega : 6 ≤ 272))).trans (cutoffScale_ge hd)
    have hL2 : L ≤ L ^ 2 / 36 := by nlinarith only [hL_ge36]
    calc 3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))
        ≤ Real.exp ((ℓ : ℝ) + 2 * x + 20) * Real.exp (-(L ^ 2 / 36)) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = Real.exp ((ℓ : ℝ) + 2 * x + 20 - L ^ 2 / 36) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hL_ge_ell, hL2, hx_ge, Nat.cast_nonneg (α := ℝ) ℓ])
      _ ≤ 1 / 100 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h100_le_exp10
  have hcurv_fail : 3 * ((N : ℝ) + 1) * Real.exp (-10 * L) ≤ 1 / 100 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
    calc 3 * ((N : ℝ) + 1) * Real.exp (-10 * L)
        ≤ Real.exp 2 * Real.exp (ℓ : ℝ) * Real.exp (-10 * L) := by gcongr
      _ = Real.exp (2 + (ℓ : ℝ) - 10 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hL_ge_ell, hx_ge, Nat.cast_nonneg (α := ℝ) ℓ])
      _ ≤ 1 / 100 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h100_le_exp10
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast localEll_ge_two hN
  have hgauss_fail : 3 * ((N : ℝ) + 1) * (4 * Real.exp (-8 * (ℓ : ℝ))) ≤ 1 / 100 := by
    have h12 : (12 : ℝ) ≤ Real.exp 4 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 4
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
    calc 3 * ((N : ℝ) + 1) * (4 * Real.exp (-8 * (ℓ : ℝ)))
        = 12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ)) := by ring
      _ ≤ Real.exp 4 * Real.exp (ℓ : ℝ) * Real.exp (-8 * (ℓ : ℝ)) := by gcongr
      _ = Real.exp (4 - 7 * (ℓ : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith only [hℓ2])
      _ ≤ 1 / 100 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h100_le_exp10
  have hF_fail : 3 * ((N : ℝ) + 1) * Real.exp (-4 * (ℓ : ℝ)) ≤ 1 / 100 := by
    have h1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by linarith only [two_add_N_le_two_pow_localEll N]
    have h2 : (2 : ℝ) ^ ℓ * Real.exp (-4 * (ℓ : ℝ)) = (2 * Real.exp (-4)) ^ ℓ := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have h3 : 2 * Real.exp (-4) ≤ 1 / 20 := by
      have he4 : (40 : ℝ) ≤ Real.exp 4 := by
        have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg zero_le_one 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, div_one, Nat.cast_mul, one_pow] at hsum
          norm_num at hsum; linarith only [hsum]
        have h4 := pow_le_pow_left₀ (by norm_num) he1 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 40) he4
      linarith only [hinv]
    have hpow : (2 * Real.exp (-4)) ^ ℓ ≤ (1 / 20 : ℝ) ^ 2 := by
      calc (2 * Real.exp (-4)) ^ ℓ ≤ (1 / 20 : ℝ) ^ ℓ :=
            pow_le_pow_left₀ (by positivity) h3 ℓ
        _ ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (localEll_ge_two hN)
    calc 3 * ((N : ℝ) + 1) * Real.exp (-4 * (ℓ : ℝ))
        ≤ 3 * ((2 : ℝ) ^ ℓ * Real.exp (-4 * (ℓ : ℝ))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by norm_num)
      _ = 3 * (2 * Real.exp (-4)) ^ ℓ := by rw [h2]
      _ ≤ 3 * (1 / 20 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hWhi_fail : 3 * ((N : ℝ) + 1) * (2 + (N : ℝ)) ^ (-30 : ℤ) ≤ 1 / 100 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN3 : (3 : ℝ) ≤ 2 + (N : ℝ) := by linarith only [hN1]
    have h29 : (300 : ℝ) ≤ (2 + (N : ℝ)) ^ (29 : ℕ) := by
      calc (300 : ℝ) ≤ (3 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ (3 : ℝ) ^ (29 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (2 + (N : ℝ)) ^ (29 : ℕ) := pow_le_pow_left₀ (by norm_num) hN3 29
    rw [zpow_neg, show (2 + (N : ℝ)) ^ (30 : ℤ) = (2 + (N : ℝ)) ^ (30 : ℕ) by rfl, pow_succ']
    have hpos1 : (0 : ℝ) < 2 + (N : ℝ) := by linarith only [hN3]
    have hpos2 : (0 : ℝ) < (2 + (N : ℝ)) ^ (29 : ℕ) := pow_pos hpos1 29
    calc 3 * ((N : ℝ) + 1) * ((2 + (N : ℝ)) * (2 + (N : ℝ)) ^ (29 : ℕ))⁻¹
        ≤ 3 * (2 + (N : ℝ)) * ((2 + (N : ℝ)) * (2 + (N : ℝ)) ^ (29 : ℕ))⁻¹ := by
          exact mul_le_mul_of_nonneg_right (by linarith only [hN1]) (by positivity)
      _ = 3 * ((2 + (N : ℝ)) ^ (29 : ℕ))⁻¹ := by field_simp [hpos1.ne', hpos2.ne']
      _ ≤ 3 * (300 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h29) (by norm_num)
      _ = 1 / 100 := by norm_num
  exact ⟨hd32, hL_le, hL6_small, hcap_fail, hcurv_fail, hgauss_fail, hF_fail, hWhi_fail⟩

/-- Direct metric-gradient criterion for any observable `h(y)` that is globally Lipschitz in the
weighted output seminorm `√(∑ j, α_j (V (e z - e y))_j^2)` under the fiber-minimized Hessian
`hessRed y = (J y)ᵀ B_y (J y) ⪰ (J y)ᵀ (Vᵀ diag(α) V) (J y)`! -/
lemma hasLocalMetricGrad_of_weighted_V_lip {d m s : ℕ}
    {V : Matrix (Fin d) (Fin m) ℝ} {α : Fin d → ℝ} (hα : ∀ j, 0 < α j)
    {e : (Fin s → ℝ) → (Fin m → ℝ)} {J : (Fin s → ℝ) → Matrix (Fin m) (Fin s) ℝ}
    {hessRed : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (he_deriv : ∀ y, HasFDerivAt e (mulVecCLM (J y)) y)
    (hhess_lb : ∀ y w, m₀ * dotProduct w w ≤ dotProduct w ((hessRed y).mulVec w))
    (hhess_V : ∀ y w, ∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2 ≤
      dotProduct w ((hessRed y).mulVec w))
    {h : (Fin s → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ y z : Fin s → ℝ,
      |h z - h y| ≤ K * Real.sqrt (∑ j : Fin d, α j * (V.mulVec (e z - e y) j) ^ 2)) :
    HasLocalMetricGrad hessRed h (fun _ => K) := by
  intro y ε hε
  -- Constant `C_V` bounding `√(∑ j, α j * (V u j)^2) ≤ C_V * ‖u‖`!
  let M_V : ℝ := Real.sqrt (∑ j : Fin d, α j * (∑ r : Fin m, |V j r|) ^ 2) + 1
  have hMV_pos : 0 < M_V := by dsimp only [M_V]; positivity
  have hV_norm : ∀ u : Fin m → ℝ,
      Real.sqrt (∑ j : Fin d, α j * (V.mulVec u j) ^ 2) ≤ M_V * ‖u‖ := fun u => by
    have hsq : ∑ j : Fin d, α j * (V.mulVec u j) ^ 2 ≤
        (∑ j : Fin d, α j * (∑ r : Fin m, |V j r|) ^ 2) * ‖u‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcoord : |V.mulVec u j| ≤ (∑ r : Fin m, |V j r|) * ‖u‖ := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ r : Fin m, V j r * u r|
            ≤ ∑ r : Fin m, |V j r * u r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : Fin m, |V j r| * ‖u‖ := Finset.sum_le_sum fun r _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u r) (abs_nonneg _)
          _ = (∑ r : Fin m, |V j r|) * ‖u‖ := (Finset.sum_mul ..).symm
      have hsq_j : (V.mulVec u j) ^ 2 ≤ (∑ r : Fin m, |V j r|) ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      have := mul_le_mul_of_nonneg_left hsq_j (hα j).le
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (Finset.sum_nonneg fun j _ => mul_nonneg (hα j).le (sq_nonneg _)),
      Real.sqrt_sq (norm_nonneg u)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [M_V]; linarith) (norm_nonneg u))
  -- Apply `HasFDerivAt e (mulVecCLM (J y)) y` with accuracy `c = ε / ((K + 1) * M_V * √(m₀⁻¹))`!
  let c : ℝ := ε / ((K + 1) * M_V * Real.sqrt (m₀⁻¹))
  have hc_pos : 0 < c := by positivity
  have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (he_deriv y)) hc_pos
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ, hδ, hδ_b⟩ := hlo
  refine ⟨δ, hδ, fun z hz => ?_⟩
  let w : Fin s → ℝ := z - y
  let rem : Fin m → ℝ := e z - e y - (J y).mulVec w
  have hrem_norm : ‖rem‖ ≤ c * ‖w‖ := by
    simpa [rem, w, mulVecCLM_apply] using hδ_b (by rwa [dist_eq_norm])
  have hnorm_w_le : ‖w‖ ≤ Real.sqrt (m₀⁻¹) * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) := by
    have hdot_ge : ‖w‖ ^ 2 ≤ dotProduct w w := by
      by_cases hs0 : s = 0
      · subst hs0; have hw0 : w = 0 := funext fun i => i.elim0; rw [hw0]; simp
      · rw [Pi.norm_def]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
          ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_univ _⟩ (fun i : Fin s => ‖w i‖₊)
        have heq : ((Finset.univ.sup fun i : Fin s => ‖w i‖₊ : NNReal) : ℝ) = |w i₀| := by
          rw [hi₀]; simp [Real.norm_eq_abs]
        rw [heq, sq_abs, sq]; unfold dotProduct
        exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i₀)
    have h1 : ‖w‖ ^ 2 ≤ m₀⁻¹ * dotProduct w ((hessRed y).mulVec w) := by
      rw [inv_mul_eq_div, le_div_iff₀ hm₀]; nlinarith [hhess_lb y w]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_mul (inv_nonneg.mpr hm₀.le)] at h2
  -- Minkowski triangle inequality in weighted `ℓ₂` for `V (e z - e y) = V (J y w) + V rem`!
  have htri : Real.sqrt (∑ j : Fin d, α j * (V.mulVec (e z - e y) j) ^ 2) ≤
      Real.sqrt (∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2) +
      Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2) := by
    let A := Real.sqrt (∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2)
    let B := Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2)
    have hA_sq : A ^ 2 = ∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hα j).le (sq_nonneg _))
    have hB_sq : B ^ 2 = ∑ j : Fin d, α j * (V.mulVec rem j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hα j).le (sq_nonneg _))
    have hcs_ab : ∑ j : Fin d, α j * V.mulVec ((J y).mulVec w) j * V.mulVec rem j ≤ A * B := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => Real.sqrt (α j) * V.mulVec ((J y).mulVec w) j)
        (fun j => Real.sqrt (α j) * V.mulVec rem j)
      have hL : ∑ j : Fin d, (Real.sqrt (α j) * V.mulVec ((J y).mulVec w) j) *
            (Real.sqrt (α j) * V.mulVec rem j) =
          ∑ j : Fin d, α j * V.mulVec ((J y).mulVec w) j * V.mulVec rem j :=
        Finset.sum_congr rfl fun j _ => by
          have : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (hα j).le
          calc (Real.sqrt (α j) * V.mulVec ((J y).mulVec w) j) * (Real.sqrt (α j) * V.mulVec rem j)
              = (Real.sqrt (α j) * Real.sqrt (α j)) * V.mulVec ((J y).mulVec w) j * V.mulVec rem j := by ring
            _ = α j * V.mulVec ((J y).mulVec w) j * V.mulVec rem j := by rw [this]
      have hR1 : ∑ j : Fin d, (Real.sqrt (α j) * V.mulVec ((J y).mulVec w) j) ^ 2 = A ^ 2 := by
        rw [hA_sq]; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hα j).le]
      have hR2 : ∑ j : Fin d, (Real.sqrt (α j) * V.mulVec rem j) ^ 2 = B ^ 2 := by
        rw [hB_sq]; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hα j).le]
      rw [hL, hR1, hR2] at hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2))
        (Real.sqrt_nonneg (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2))]
    have hsum_sq : ∑ j : Fin d, α j * (V.mulVec (e z - e y) j) ^ 2 ≤ (A + B) ^ 2 := by
      have heq_vec : e z - e y = (J y).mulVec w + rem := by dsimp only [rem]; abel
      rw [heq_vec, Matrix.mulVec_add]
      have hexp : ∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j + V.mulVec rem j) ^ 2 =
          A ^ 2 + 2 * (∑ j : Fin d, α j * V.mulVec ((J y).mulVec w) j * V.mulVec rem j) + B ^ 2 := by
        rw [hA_sq, hB_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simpa only [Pi.add_apply] using (hexp ▸ show A ^ 2 + 2 * (∑ j : Fin d, α j * V.mulVec ((J y).mulVec w) j * V.mulVec rem j) + B ^ 2 ≤ (A + B) ^ 2 by nlinarith)
    have hrt := Real.sqrt_le_sqrt hsum_sq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  have hterm1 : Real.sqrt (∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2) ≤
      Real.sqrt (dotProduct w ((hessRed y).mulVec w)) :=
    Real.sqrt_le_sqrt (hhess_V y w)
  have hterm2 : K * Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2) ≤
      ε * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) := by
    have h1 : Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2) ≤
        M_V * (c * (Real.sqrt (m₀⁻¹) * Real.sqrt (dotProduct w ((hessRed y).mulVec w)))) :=
      (hV_norm rem).trans (mul_le_mul_of_nonneg_left
        (hrem_norm.trans (mul_le_mul_of_nonneg_left hnorm_w_le hc_pos.le)) hMV_pos.le)
    have h2 : K * (M_V * c * Real.sqrt (m₀⁻¹)) ≤ ε := by
      dsimp only [c]
      have hne1 : M_V ≠ 0 := hMV_pos.ne'
      have hne2 : Real.sqrt (m₀⁻¹) ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hm₀)).ne'
      have hne3 : K + 1 ≠ 0 := by linarith
      have hrew : K * (M_V * (ε / ((K + 1) * M_V * Real.sqrt (m₀⁻¹))) * Real.sqrt (m₀⁻¹)) =
          ε * (K / (K + 1)) := by field_simp
      rw [hrew]
      have hfrac : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    calc K * Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2)
        ≤ K * (M_V * (c * (Real.sqrt (m₀⁻¹) * Real.sqrt (dotProduct w ((hessRed y).mulVec w))))) :=
          mul_le_mul_of_nonneg_left h1 hK
      _ = (K * (M_V * c * Real.sqrt (m₀⁻¹))) * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) := by ring
      _ ≤ ε * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  calc |h z - h y|
      ≤ K * (Real.sqrt (∑ j : Fin d, α j * (V.mulVec ((J y).mulVec w) j) ^ 2) +
          Real.sqrt (∑ j : Fin d, α j * (V.mulVec rem j) ^ 2)) :=
        (hlip y z).trans (mul_le_mul_of_nonneg_left htri hK)
    _ ≤ K * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) +
        ε * Real.sqrt (dotProduct w ((hessRed y).mulVec w)) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hterm1 hK) hterm2
    _ = (K + ε) * Real.sqrt (dotProduct (z - y) ((hessRed y).mulVec (z - y))) := by dsimp only [w]; ring

/-- Product Fubini integral on `Fin (s + P) → ℝ`: splits a factor on the first `s` coordinates
and `P` independent 1D factors on the last `P` coordinates! -/
lemma integral_fin_add_prod {s P : ℕ} {f : (Fin s → ℝ) → ℝ} {g : Fin P → ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ p : Fin P, Integrable (g p)) :
    Integrable (fun x : Fin (s + P) → ℝ =>
      f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p))) ∧
    ∫ x : Fin (s + P) → ℝ,
      f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p)) =
      (∫ y : Fin s → ℝ, f y) * ∏ p : Fin P, ∫ t : ℝ, g p t := by
  induction P with
  | zero =>
    have hfun : (fun x : Fin (s + 0) → ℝ =>
        f (fun i => x (Fin.castAdd 0 i)) * ∏ p : Fin 0, g p (x (Fin.natAdd s p))) = f := by
      funext x; simp
    rw [hfun]; simp [hf]
  | succ P ih =>
    let gInit : Fin P → ℝ → ℝ := fun p => g p.castSucc
    let gLast : ℝ → ℝ := g (Fin.last P)
    obtain ⟨hih_int, hih_eq⟩ := ih (g := gInit) (fun p => hg p.castSucc)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + P + 1) => ℝ) (Fin.last (s + P))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (s + P + 1) => ℝ) (Fin.last (s + P))
    let F_prod : ℝ × (Fin (s + P) → ℝ) → ℝ := fun pair =>
      gLast pair.1 * (f (fun i => pair.2 (Fin.castAdd P i)) * ∏ p : Fin P, gInit p (pair.2 (Fin.natAdd s p)))
    have hcomp : (fun x : Fin (s + (P + 1)) → ℝ =>
        f (fun i => x (Fin.castAdd (P + 1) i)) * ∏ p : Fin (P + 1), g p (x (Fin.natAdd s p))) =
        fun x => F_prod (e x) := by
      funext x
      dsimp only [F_prod, e, gInit, gLast]
      rw [Fin.prod_univ_castSucc]
      have hlast : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + P + 1) => ℝ) (Fin.last (s + P)) x).1 =
          x (Fin.natAdd s (Fin.last P)) := by
        simp only [MeasurableEquiv.piFinSuccAbove_apply]; congr 1
      have hcast : ∀ i : Fin s,
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + P + 1) => ℝ) (Fin.last (s + P)) x).2 (Fin.castAdd P i) =
            x (Fin.castAdd (P + 1) i) := fun i => by
        change x ((Fin.last (s + P)).succAbove (Fin.castAdd P i)) = x (Fin.castAdd (P + 1) i)
        congr 1; ext; simp [Fin.succAbove_last]
      have hnat : ∀ p : Fin P,
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + P + 1) => ℝ) (Fin.last (s + P)) x).2 (Fin.natAdd s p) =
            x (Fin.natAdd s p.castSucc) := fun p => by
        change x ((Fin.last (s + P)).succAbove (Fin.natAdd s p)) = x (Fin.natAdd s p.castSucc)
        congr 1; ext; simp [Fin.succAbove_last]
      simp_rw [hlast, hcast, hnat]
      ring
    have hFp_int : Integrable F_prod volume := by
      change Integrable (fun pair : ℝ × (Fin (s + P) → ℝ) =>
        gLast pair.1 * (f (fun i => pair.2 (Fin.castAdd P i)) * ∏ p : Fin P, gInit p (pair.2 (Fin.natAdd s p))))
        (volume.prod volume)
      exact (hg (Fin.last P)).mul_prod hih_int
    have hint_tot : Integrable (fun x : Fin (s + (P + 1)) → ℝ =>
        f (fun i => x (Fin.castAdd (P + 1) i)) * ∏ p : Fin (P + 1), g p (x (Fin.natAdd s p))) := by
      rw [hcomp]; exact hmp.integrable_comp_of_integrable hFp_int
    refine ⟨hint_tot, ?_⟩
    rw [hcomp, hmp.integral_comp' (g := F_prod)]
    have hmul : ∫ pair : ℝ × (Fin (s + P) → ℝ), F_prod pair =
        (∫ t : ℝ, gLast t) *
          (∫ x' : Fin (s + P) → ℝ, f (fun i => x' (Fin.castAdd P i)) * ∏ p : Fin P, gInit p (x' (Fin.natAdd s p))) := by
      change ∫ pair : ℝ × (Fin (s + P) → ℝ),
        gLast pair.1 * (f (fun i => pair.2 (Fin.castAdd P i)) * ∏ p : Fin P, gInit p (pair.2 (Fin.natAdd s p)))
        ∂(volume.prod volume) = _
      exact MeasureTheory.integral_prod_mul (μ := volume) (ν := volume) gLast
        (fun x' : Fin (s + P) → ℝ => f (fun i => x' (Fin.castAdd P i)) * ∏ p : Fin P, gInit p (x' (Fin.natAdd s p)))
    rw [hmul, hih_eq, Fin.prod_univ_castSucc]
    dsimp only [gInit, gLast]; ring

/-- Marginal set-integral on the first `s` coordinates of a product density on `Fin (s + P) → ℝ`. -/
lemma setIntegral_fin_add_left {s P : ℕ} {f : (Fin s → ℝ) → ℝ} {g : Fin P → ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ p : Fin P, Integrable (g p))
    {S : Set (Fin s → ℝ)} (hS : MeasurableSet S) :
    ∫ x in {x : Fin (s + P) → ℝ | (fun i => x (Fin.castAdd P i)) ∈ S},
      f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p)) =
      (∫ y in S, f y) * ∏ p : Fin P, ∫ t : ℝ, g p t := by
  have hmeas_proj : Measurable (fun x : Fin (s + P) → ℝ => fun i : Fin s => x (Fin.castAdd P i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd P i)
  have hpre : MeasurableSet {x : Fin (s + P) → ℝ | (fun i => x (Fin.castAdd P i)) ∈ S} :=
    hS.preimage hmeas_proj
  rw [← integral_indicator hpre]
  have hind : Set.indicator {x : Fin (s + P) → ℝ | (fun i => x (Fin.castAdd P i)) ∈ S}
      (fun x => f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p))) =
      fun x => (S.indicator f) (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p)) := by
    funext x; unfold Set.indicator; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
  rw [hind, (integral_fin_add_prod (hf.indicator hS) hg).2, integral_indicator hS]

/-- Marginal set-integral on a single coordinate `p₀ : Fin P` of a product density on `Fin (s + P) → ℝ`. -/
lemma setIntegral_fin_add_right_coord {s P : ℕ} {f : (Fin s → ℝ) → ℝ} {g : Fin P → ℝ → ℝ}
    (hf : Integrable f) (hg : ∀ p : Fin P, Integrable (g p))
    (p₀ : Fin P) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ x in {x : Fin (s + P) → ℝ | x (Fin.natAdd s p₀) ∈ S},
      f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p)) =
      (∫ y : Fin s → ℝ, f y) * ((∫ t in S, g p₀ t) * ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, g p t) := by
  have hpre : MeasurableSet {x : Fin (s + P) → ℝ | x (Fin.natAdd s p₀) ∈ S} :=
    hS.preimage (measurable_pi_apply (Fin.natAdd s p₀))
  rw [← integral_indicator hpre]
  let g' : Fin P → ℝ → ℝ := fun p => if p = p₀ then S.indicator (g p₀) else g p
  have hg'_int : ∀ p : Fin P, Integrable (g' p) := fun p => by
    dsimp only [g']; split_ifs
    · exact (hg p₀).indicator hS
    · exact hg p
  have hind : Set.indicator {x : Fin (s + P) → ℝ | x (Fin.natAdd s p₀) ∈ S}
      (fun x => f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g p (x (Fin.natAdd s p))) =
      fun x => f (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, g' p (x (Fin.natAdd s p)) := by
    funext x
    by_cases hx : x (Fin.natAdd s p₀) ∈ S
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin (s + P) → ℝ | x (Fin.natAdd s p₀) ∈ S} from hx)]
      congr 1; refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [g']; split_ifs with hp
      · subst hp; exact (Set.indicator_of_mem hx (g p)).symm
      · rfl
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin (s + P) → ℝ | x (Fin.natAdd s p₀) ∈ S} from hx)]
      have h0 : g' p₀ (x (Fin.natAdd s p₀)) = 0 := by
        dsimp only [g']; rw [ite_eq_left rfl, Set.indicator_of_notMem hx]
      rw [Finset.prod_eq_zero (Finset.mem_univ p₀) h0, mul_zero]
  rw [hind, (integral_fin_add_prod hf hg'_int).2]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun p => ∫ t : ℝ, g' p t) (Finset.mem_univ p₀)]
  have h1 : ∫ t : ℝ, g' p₀ t = ∫ t in S, g p₀ t := by
    dsimp only [g']; rw [ite_eq_left rfl, integral_indicator hS]
  have h2 : ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, g' p t =
      ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, g p t :=
    Finset.prod_congr rfl fun p hp => by
      dsimp only [g']; rw [ite_eq_right (Finset.ne_of_mem_erase hp)]
  rw [h1, h2]

private lemma integral_fin_prod_aux : ∀ {P : ℕ} {f : Fin P → ℝ → ℝ}, (∀ p, Integrable (f p)) →
    Integrable (fun g : Fin P → ℝ => ∏ p : Fin P, f p (g p)) ∧
    ∫ g : Fin P → ℝ, ∏ p : Fin P, f p (g p) = ∏ p : Fin P, ∫ t : ℝ, f p t := by
  intro P
  induction P with
  | zero =>
    intro f _
    have hvol0 : ∫ _g : Fin 0 → ℝ, (1 : ℝ) = 1 := by
      rw [integral_const, Measure.real_def]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal • (1 : ℝ) = 1
      rw [Measure.pi_univ]; simp
    simp [hvol0]
  | succ P ih =>
    intro f hf
    obtain ⟨hih_int, hih_eq⟩ := ih (f := fun p => f p.castSucc) (fun p => hf p.castSucc)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (P + 1) => ℝ) (Fin.last P)
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (P + 1) => ℝ) (Fin.last P)
    let F_prod : ℝ × (Fin P → ℝ) → ℝ := fun pair => f (Fin.last P) pair.1 * ∏ p : Fin P, f p.castSucc (pair.2 p)
    have hcomp : (fun g : Fin (P + 1) → ℝ => ∏ p : Fin (P + 1), f p (g p)) = fun g => F_prod (e g) := by
      funext g; dsimp only [F_prod, e]; rw [Fin.prod_univ_castSucc, mul_comm]
      simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
    have hFp_int : Integrable F_prod volume := by
      change Integrable (fun pair : ℝ × (Fin P → ℝ) =>
        f (Fin.last P) pair.1 * ∏ p : Fin P, f p.castSucc (pair.2 p)) (volume.prod volume)
      exact (hf (Fin.last P)).mul_prod hih_int
    refine ⟨by rw [hcomp]; exact hmp.integrable_comp_of_integrable hFp_int, ?_⟩
    rw [hcomp, hmp.integral_comp' (g := F_prod)]
    have hmul : ∫ pair : ℝ × (Fin P → ℝ), F_prod pair =
        (∫ t : ℝ, f (Fin.last P) t) * ∫ x' : Fin P → ℝ, ∏ p : Fin P, f p.castSucc (x' p) :=
      MeasureTheory.integral_prod_mul (μ := volume) (ν := volume) (f (Fin.last P))
        (fun x' : Fin P → ℝ => ∏ p : Fin P, f p.castSucc (x' p))
    rw [hmul, hih_eq, Fin.prod_univ_castSucc, mul_comm]

private lemma integrable_fin_prod {P : ℕ} {f : Fin P → ℝ → ℝ} (hf : ∀ p, Integrable (f p)) :
    Integrable (fun g : Fin P → ℝ => ∏ p : Fin P, f p (g p)) :=
  (integral_fin_prod_aux hf).1

private lemma integral_fin_prod {P : ℕ} {f : Fin P → ℝ → ℝ} (hf : ∀ p, Integrable (f p)) :
    ∫ g : Fin P → ℝ, ∏ p : Fin P, f p (g p) = ∏ p : Fin P, ∫ t : ℝ, f p t :=
  (integral_fin_prod_aux hf).2

private lemma setIntegral_fin_prod_coord {P : ℕ} {f : Fin P → ℝ → ℝ} (hf : ∀ p, Integrable (f p))
    (p₀ : Fin P) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ g in {g : Fin P → ℝ | g p₀ ∈ S}, ∏ p : Fin P, f p (g p) =
      (∫ t in S, f p₀ t) * ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, f p t := by
  have hpre : MeasurableSet {g : Fin P → ℝ | g p₀ ∈ S} := hS.preimage (measurable_pi_apply p₀)
  rw [← integral_indicator hpre]
  let f' : Fin P → ℝ → ℝ := fun p => if p = p₀ then S.indicator (f p₀) else f p
  have hf'_int : ∀ p, Integrable (f' p) := fun p => by
    dsimp only [f']; split_ifs; exact (hf p₀).indicator hS; exact hf p
  have hind : Set.indicator {g : Fin P → ℝ | g p₀ ∈ S} (fun g => ∏ p : Fin P, f p (g p)) =
      fun g => ∏ p : Fin P, f' p (g p) := by
    funext g
    by_cases hg : g p₀ ∈ S
    · rw [Set.indicator_of_mem (show g ∈ {g : Fin P → ℝ | g p₀ ∈ S} from hg)]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [f']; split_ifs with hp
      · subst hp; exact (Set.indicator_of_mem hg (f p)).symm
      · rfl
    · rw [Set.indicator_of_notMem (show g ∉ {g : Fin P → ℝ | g p₀ ∈ S} from hg)]
      have h0 : f' p₀ (g p₀) = 0 := by dsimp only [f']; rw [ite_eq_left rfl, Set.indicator_of_notMem hg]
      rw [Finset.prod_eq_zero (Finset.mem_univ p₀) h0]
  rw [hind, integral_fin_prod hf'_int,
    ← Finset.mul_prod_erase Finset.univ (fun p => ∫ t : ℝ, f' p t) (Finset.mem_univ p₀)]
  have h1 : ∫ t : ℝ, f' p₀ t = ∫ t in S, f p₀ t := by
    dsimp only [f']; rw [ite_eq_left rfl, integral_indicator hS]
  have h2 : ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, f' p t =
      ∏ p ∈ Finset.univ.erase p₀, ∫ t : ℝ, f p t :=
    Finset.prod_congr rfl fun p hp => by dsimp only [f']; rw [ite_eq_right (Finset.ne_of_mem_erase hp)]
  rw [h1, h2]

private lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ) :
    ∫ x in s ∪ t, f x ∂μ ≤ (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  have hint_s : Integrable (Set.indicator s f) μ := (integrable_indicator_iff hs).mpr hfs
  have hint_t : Integrable (Set.indicator t f) μ := (integrable_indicator_iff ht).mpr hft
  have hint_u : Integrable (Set.indicator (s ∪ t) f) μ :=
    (integrable_indicator_iff (hs.union ht)).mpr (hfs.union hft)
  rw [← integral_indicator (hs.union ht), ← integral_indicator hs, ← integral_indicator ht,
    ← integral_add hint_s hint_t]
  refine integral_mono hint_u (hint_s.add hint_t) fun x => ?_
  unfold Set.indicator
  by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ t <;> simp [h1, h2, hf_nn x]

private lemma setIntegral_biUnion_le_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} {s : Finset ι} {A : ι → Set α} {f : α → ℝ}
    (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ i ∈ s, IntegrableOn f (A i) μ) :
    ∫ x in (⋃ i ∈ s, A i), f x ∂μ ≤ ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hA_a : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s)
    have hA_s : MeasurableSet (⋃ i ∈ s, A i) :=
      Finset.measurableSet_biUnion s fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable (Set.indicator (A a) f) μ :=
      (integrable_indicator_iff hA_a).mpr (hf_int a (Finset.mem_insert_self a s))
    have hint_s : Integrable (Set.indicator (⋃ i ∈ s, A i) f) μ := by
      rw [integrable_indicator_iff hA_s]
      exact (integrableOn_finset_iUnion.mpr fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
    have hint_u : Integrable (Set.indicator (A a ∪ ⋃ i ∈ s, A i) f) μ := by
      rw [integrable_indicator_iff (hA_a.union hA_s)]
      exact (hf_int a (Finset.mem_insert_self a s)).union
        (integrableOn_finset_iUnion.mpr fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← integral_indicator (hA_a.union hA_s)]
    have hstep : ∫ x, Set.indicator (A a ∪ ⋃ i ∈ s, A i) f x ∂μ ≤
        (∫ x in A a, f x ∂μ) + ∫ x in (⋃ i ∈ s, A i), f x ∂μ := by
      rw [← integral_indicator hA_a, ← integral_indicator hA_s, ← integral_add hint_a hint_s]
      refine integral_mono hint_u (hint_a.add hint_s) fun x => ?_
      unfold Set.indicator
      by_cases h1 : x ∈ A a <;> by_cases h2 : x ∈ ⋃ i ∈ s, A i <;> simp [h1, h2, hf_nn x]
    have hih := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
    linarith

private lemma metroA_add_metroB_ge_third_of_prod {E : Type*} [AddGroup E] {ρ : E → ℝ} {v x : E}
    (hx : 0 < ρ x) (hp : 0 < ρ (x + v)) (hm : 0 < ρ (x - v))
    (hprod : Real.exp (-(1 / 2 : ℝ)) ≤ (ρ (x + v) / ρ x) * (ρ (x - v) / ρ x)) :
    (1 / 3 : ℝ) ≤ metroA ρ v x + metroB ρ v x := by
  unfold metroA metroB
  set r₁ := ρ (x + v) / ρ x
  set r₂ := ρ (x - v) / ρ x
  have hr1 : 0 < r₁ := div_pos hp hx
  have hr2 : 0 < r₂ := div_pos hm hx
  by_cases h1 : 1 ≤ r₁
  · rw [min_eq_left h1]; linarith [le_min zero_le_one hr2.le]
  · by_cases h2 : 1 ≤ r₂
    · rw [min_eq_left h2]; linarith [le_min zero_le_one hr1.le]
    · push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le]
      have he : (1 / 4 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
        linarith
      have hge : (1 / 4 : ℝ) ≤ r₁ * r₂ := he.trans hprod
      have hsq : (1 : ℝ) ≤ (r₁ + r₂) ^ 2 := by nlinarith [sq_nonneg (r₁ - r₂)]
      nlinarith [sq_nonneg (r₁ + r₂ - 1)]

/-- Pure-Gaussian 3-copy walk on `Fin P → ℝ` (handles rank `s = 0` for ALL `N ≥ 1` and `P`,
producing BOTH endpoint signs `|∑ σ_i a_{p,i}| ≤ 96 (p+1)^2` and simultaneous-prefix signs
`|∑_{i < k} σ_i a_{p,i}| ≤ 96 (p+1)^2 √ℓ` with ZERO rank-to-length restriction!). -/
theorem rank_zero_sign_walk {N P : ℕ} (hN : 1 ≤ N)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    (∃ σ : Fin N → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ p : Fin P, |∑ i : Fin N, σ i * a p i| ≤ 96 * ((p.1 + 1 : ℝ)) ^ 2) ∧
    (∃ σ : Fin N → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ (k : Fin (N + 1)) (p : Fin P),
        |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), σ i * a p i| ≤
          96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) := by
  let ρ : (Fin P → ℝ) → ℝ := fun g => ∏ p : Fin P, Real.exp (-((g p) ^ 2) / 2)
  have hG1_int : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG1_pos : 0 < ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
    integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hG1_int (fun _ => (Real.exp_pos _).le)
      (x := 0) (Real.exp_pos _).ne'
  have hρ_pos : ∀ g, 0 < ρ g := fun g => Finset.prod_pos fun p _ => Real.exp_pos _
  have hρ_meas : Measurable ρ :=
    Finset.measurable_prod _ fun p _ =>
      Real.continuous_exp.measurable.comp ((((measurable_pi_apply p).pow_const 2).neg).div_const 2)
  have hρ_int : Integrable ρ := integrable_fin_prod (f := fun _ t => Real.exp (-(t ^ 2) / 2)) fun _ => hG1_int
  have hZ_eq : ∫ g : Fin P → ℝ, ρ g = ∏ _p : Fin P, ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
    integral_fin_prod (f := fun _ t => Real.exp (-(t ^ 2) / 2)) fun _ => hG1_int
  have hZ_pos : 0 < ∫ g : Fin P → ℝ, ρ g := by rw [hZ_eq]; exact Finset.prod_pos fun _ _ => hG1_pos
  -- Step vectors `w i p = a p i / (4 * (p + 1))` satisfy `∑ (w i p)^2 ≤ 2 / 16 = 1 / 8 ≤ 1 / 2`!
  let w : Fin N → (Fin P → ℝ) := fun i p => a p i / (4 * ((p.1 + 1 : ℝ)))
  have hgood : ∀ (i : Fin N) (g : Fin P → ℝ),
      (1 / 3 : ℝ) ≤ metroA ρ (w i) g + metroB ρ (w i) g := fun i g => by
    have hsum_sq : ∑ p : Fin P, (w i p) ^ 2 ≤ 1 / 2 := by
      have hterm : ∀ p : Fin P, (w i p) ^ 2 ≤ (1 / 16 : ℝ) * (1 / ((p.1 + 1 : ℝ)) ^ 2) := fun p => by
        dsimp only [w]
        rw [div_pow, mul_pow]
        have ha2 : (a p i) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (ha p i) 2).trans (by norm_num)
        have hpos : (0 : ℝ) < 4 ^ 2 * ((p.1 + 1 : ℝ)) ^ 2 := by positivity
        calc (a p i) ^ 2 / (4 ^ 2 * ((p.1 + 1 : ℝ)) ^ 2)
            ≤ 1 / (4 ^ 2 * ((p.1 + 1 : ℝ)) ^ 2) := div_le_div_of_nonneg_right ha2 hpos.le
          _ = (1 / 16 : ℝ) * (1 / ((p.1 + 1 : ℝ)) ^ 2) := by field_simp; ring
      calc ∑ p : Fin P, (w i p) ^ 2
          ≤ ∑ p : Fin P, (1 / 16 : ℝ) * (1 / ((p.1 + 1 : ℝ)) ^ 2) := Finset.sum_le_sum fun p _ => hterm p
        _ = (1 / 16 : ℝ) * ∑ p : Fin P, 1 / ((p.1 + 1 : ℝ)) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (1 / 16 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_fin_le_two P) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hprod_ge : Real.exp (-(1 / 2 : ℝ)) ≤ (ρ (g + w i) / ρ g) * (ρ (g - w i) / ρ g) := by
      have hrew : (ρ (g + w i) / ρ g) * (ρ (g - w i) / ρ g) = Real.exp (-∑ p : Fin P, (w i p) ^ 2) := by
        unfold ρ
        rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        have hterm_p : ∀ p : Fin P,
            Real.exp (-((g + w i) p) ^ 2 / 2) / Real.exp (-((g p) ^ 2) / 2) *
              (Real.exp (-((g - w i) p) ^ 2 / 2) / Real.exp (-((g p) ^ 2) / 2)) =
            Real.exp (-((w i p) ^ 2)) := fun p => by
          simp only [Pi.add_apply, Pi.sub_apply]
          rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
          congr 1; ring
        rw [Finset.prod_congr rfl fun p _ => hterm_p p, ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [hrew]; exact Real.exp_le_exp.mpr (by linarith)
    exact metroA_add_metroB_ge_third_of_prod (hρ_pos g) (hρ_pos (g + w i)) (hρ_pos (g - w i)) hprod_ge
  -- Helper: Gaussian tail union bound over all `p : Fin P` for threshold `c * (p + 1)` (`c ≥ 2`)!
  have hbad_tail : ∀ c : ℝ, 2 ≤ c →
      let S : Set (Fin P → ℝ) := {g | ∃ p : Fin P, c * ((p.1 + 1 : ℝ)) ≤ |g p|}
      MeasurableSet S ∧
      ∫ g in S, ρ g ≤ (4 * Real.exp (-(c ^ 2 / 2))) * ∫ g : Fin P → ℝ, ρ g := by
    intro c hc S
    have hSeq : S = ⋃ p : Fin P, {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|} := by
      ext g; simp [S]
    have hSp_meas : ∀ p : Fin P, MeasurableSet {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|} := fun p =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply p))
    have hS_meas : MeasurableSet S := by rw [hSeq]; exact MeasurableSet.iUnion hSp_meas
    refine ⟨hS_meas, ?_⟩
    have hunion_le : ∫ g in S, ρ g ≤ ∑ p : Fin P, ∫ g in {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|}, ρ g := by
      rw [hSeq]
      have hfin : (⋃ p : Fin P, {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|}) =
          ⋃ p ∈ (Finset.univ : Finset (Fin P)), {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|} := by simp
      rw [hfin]
      exact setIntegral_biUnion_le_sum (fun p _ => hSp_meas p) (fun g => (hρ_pos g).le)
        (fun p _ => hρ_int.integrableOn)
    have hterm : ∀ p : Fin P,
        ∫ g in {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|}, ρ g ≤
          (2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * ∫ g : Fin P → ℝ, ρ g := fun p => by
      have hcoord : ∫ g in {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|}, ρ g =
          (∫ t in {t : ℝ | c * ((p.1 + 1 : ℝ)) ≤ |t|}, Real.exp (-(t ^ 2) / 2)) *
            ∏ q ∈ Finset.univ.erase p, ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
        setIntegral_fin_prod_coord (f := fun _ t => Real.exp (-(t ^ 2) / 2)) (fun _ => hG1_int) p
          (S := {t : ℝ | c * ((p.1 + 1 : ℝ)) ≤ |t|})
          (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_id))
      rw [hcoord]
      have hgt := std_gaussian_tail (x := c * ((p.1 + 1 : ℝ))) (by positivity)
      have hZ_split : ∫ g : Fin P → ℝ, ρ g =
          (∫ t : ℝ, Real.exp (-(t ^ 2) / 2)) * ∏ q ∈ Finset.univ.erase p, ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) := by
        rw [hZ_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      rw [hZ_split]
      have hmul := mul_le_mul_of_nonneg_right hgt (Finset.prod_nonneg (s := Finset.univ.erase p) fun _ _ => hG1_pos.le)
      have hexp_eq : -((c * ((p.1 + 1 : ℝ))) ^ 2) / 2 = -(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2 := by ring
      rw [hexp_eq] at hmul
      linarith
    have hc2 : 1 ≤ c ^ 2 / 2 := by nlinarith
    have hsum_le : ∑ p : Fin P, 2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2) ≤
        4 * Real.exp (-(c ^ 2 / 2)) := by
      rw [← Finset.mul_sum]
      linarith [sum_exp_neg_sq_le_two_exp hc2 P]
    calc ∫ g in S, ρ g
        ≤ ∑ p : Fin P, ∫ g in {g : Fin P → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |g p|}, ρ g := hunion_le
      _ ≤ ∑ p : Fin P, (2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * ∫ g : Fin P → ℝ, ρ g :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = (∑ p : Fin P, 2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * ∫ g : Fin P → ℝ, ρ g :=
          (Finset.sum_mul ..).symm
      _ ≤ (4 * Real.exp (-(c ^ 2 / 2))) * ∫ g : Fin P → ℝ, ρ g :=
          mul_le_mul_of_nonneg_right hsum_le hZ_pos.le
  constructor
  · -- **(1) Endpoint signing**: `Bad k = S_end` (`c = 4`) for `k = 0, Fin.last N`, else `∅`!
    obtain ⟨hS_meas, hS_int⟩ := hbad_tail 4 (by norm_num)
    let S_end : Set (Fin P → ℝ) := {g | ∃ p : Fin P, 4 * ((p.1 + 1 : ℝ)) ≤ |g p|}
    let Bad : Fin (N + 1) → Set (Fin P → ℝ) := fun k => if k = 0 ∨ k = Fin.last N then S_end else ∅
    have hBad_meas : ∀ k : Fin (N + 1), MeasurableSet (Bad k) := fun k => by
      dsimp only [Bad]; split_ifs; exact hS_meas; exact MeasurableSet.empty
    have hsum_bad : ∑ k : Fin (N + 1), ∫ g in Bad k, ρ g ≤ 2 * ∫ g in S_end, ρ g := by
      have hnn : 0 ≤ ∫ g in S_end, ρ g := setIntegral_nonneg hS_meas fun g _ => (hρ_pos g).le
      have hsub : ∑ k : Fin (N + 1), ∫ g in Bad k, ρ g ≤
          ∑ k : Fin (N + 1), ((if k = 0 then ∫ g in S_end, ρ g else 0) +
            (if k = Fin.last N then ∫ g in S_end, ρ g else 0)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        dsimp only [Bad]
        by_cases h0 : k = 0 <;> by_cases hL : k = Fin.last N
        · rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_left hL]; linarith
        · rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right hL, add_zero]
        · rw [ite_eq_left (Or.inr hL), ite_eq_right h0, ite_eq_left hL, zero_add]
        · rw [ite_eq_right (not_or.mpr ⟨h0, hL⟩), ite_eq_right h0, ite_eq_right hL, add_zero]
          simp [Measure.restrict_empty]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsub
      simp only [Finset.mem_univ, ↓reduceIte] at hsub
      linarith
    have hexp8 : Real.exp (-(4 ^ 2 / 2 : ℝ)) ≤ 1 / 256 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he8 : (256 : ℝ) ≤ Real.exp 8 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 8
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      rw [show -(4 ^ 2 / 2 : ℝ) = -8 by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he8
    have hunion : 3 * (∑ k : Fin (N + 1), ∫ g in Bad k, ρ g) +
        3 * (∑ _t : Fin N, ∫ g in (∅ : Set (Fin P → ℝ)), ρ g) < ∫ g : Fin P → ℝ, ρ g := by
      simp only [Measure.restrict_empty, integral_zero_measure, Finset.sum_const_zero, mul_zero, add_zero]
      have h1 : 3 * (∑ k : Fin (N + 1), ∫ g in Bad k, ρ g) ≤
          (24 * Real.exp (-(4 ^ 2 / 2 : ℝ))) * ∫ g : Fin P → ℝ, ρ g := by
        calc 3 * (∑ k : Fin (N + 1), ∫ g in Bad k, ρ g)
            ≤ 6 * ∫ g in S_end, ρ g := by linarith
          _ ≤ 6 * ((4 * Real.exp (-(4 ^ 2 / 2 : ℝ))) * ∫ g : Fin P → ℝ, ρ g) :=
              mul_le_mul_of_nonneg_left hS_int (by norm_num)
          _ = (24 * Real.exp (-(4 ^ 2 / 2 : ℝ))) * ∫ g : Fin P → ℝ, ρ g := by ring
      have h2 : 24 * Real.exp (-(4 ^ 2 / 2 : ℝ)) < 1 := by linarith
      nlinarith
    obtain ⟨x, σ, hσ, hAvoid, hPref⟩ := stationary_three_copy_walk hρ_pos hρ_meas hρ_int w Bad hBad_meas
      (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun t y _ => hgood t y) hunion
    refine ⟨σ, hσ, fun p => ?_⟩
    have hflt : Finset.univ.filter (fun t : Fin N => t.1 < (Fin.last N).1) = Finset.univ :=
      Finset.filter_true_of_mem fun t _ => t.2
    have hsum_w := congrFun (hPref (Fin.last N)) p
    rw [hflt] at hsum_w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hsum_w
    have hbd_c : ∀ c : Fin 3, |x (Fin.last N) c p| ≤ 4 * ((p.1 + 1 : ℝ)) ∧ |x 0 c p| ≤ 4 * ((p.1 + 1 : ℝ)) := fun c => by
      have hN_av := hAvoid (Fin.last N) c
      have h0_av := hAvoid 0 c
      dsimp only [Bad] at hN_av h0_av
      rw [ite_eq_left (Or.inr rfl)] at hN_av
      rw [ite_eq_left (Or.inl rfl)] at h0_av
      exact ⟨le_of_not_ge fun h => hN_av ⟨p, h⟩, le_of_not_ge fun h => h0_av ⟨p, h⟩⟩
    have hw_abs : |∑ i : Fin N, σ i * w i p| ≤ 24 * ((p.1 + 1 : ℝ)) := by
      rw [hsum_w]
      calc |∑ c : Fin 3, (x (Fin.last N) c p - x 0 c p)|
          ≤ ∑ c : Fin 3, |x (Fin.last N) c p - x 0 c p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 3, (|x (Fin.last N) c p| + |x 0 c p|) := Finset.sum_le_sum fun c _ => abs_sub _ _
        _ ≤ ∑ _c : Fin 3, (8 * ((p.1 + 1 : ℝ))) := Finset.sum_le_sum fun c _ => by linarith [(hbd_c c).1, (hbd_c c).2]
        _ = 24 * ((p.1 + 1 : ℝ)) := by simp; ring
    have hscale : ∑ i : Fin N, σ i * a p i = (4 * ((p.1 + 1 : ℝ))) * ∑ i : Fin N, σ i * w i p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w]; have hne : (4 * ((p.1 + 1 : ℝ))) ≠ 0 := by positivity
      field_simp
    rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((p.1 + 1 : ℝ)))]
    calc (4 * ((p.1 + 1 : ℝ))) * |∑ i : Fin N, σ i * w i p|
        ≤ (4 * ((p.1 + 1 : ℝ))) * (24 * ((p.1 + 1 : ℝ))) := mul_le_mul_of_nonneg_left hw_abs (by positivity)
      _ = 96 * ((p.1 + 1 : ℝ)) ^ 2 := by ring
  · -- **(2) Simultaneous-prefix signing**: `Bad k = S_pref` (`c = 4 * √(localEll N)`) for ALL `k`!
    let ℓ : ℕ := localEll N
    have hℓ2 : 2 ≤ ℓ := localEll_ge_two hN
    have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    let c : ℝ := 4 * Real.sqrt (ℓ : ℝ)
    have hc2 : 2 ≤ c := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [c]; linarith
    obtain ⟨hS_meas, hS_int⟩ := hbad_tail c hc2
    let S_pref : Set (Fin P → ℝ) := {g | ∃ p : Fin P, c * ((p.1 + 1 : ℝ)) ≤ |g p|}
    have hc2_eq : c ^ 2 / 2 = 8 * (ℓ : ℝ) := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hunion : 3 * (∑ _k : Fin (N + 1), ∫ g in S_pref, ρ g) +
        3 * (∑ _t : Fin N, ∫ g in (∅ : Set (Fin P → ℝ)), ρ g) < ∫ g : Fin P → ℝ, ρ g := by
      simp only [Measure.restrict_empty, integral_zero_measure, Finset.sum_const_zero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hN1_le : (N : ℝ) + 1 ≤ Real.exp (ℓ : ℝ) := by
        have h1 := two_add_N_le_two_pow_localEll N
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ ℓ ≤ Real.exp (ℓ : ℝ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 ℓ
          rwa [← Real.exp_nat_mul, mul_one] at this
        linarith
      have h12 : (12 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      have hcoef : 12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ)) < 1 := by
        calc 12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ))
            ≤ Real.exp 4 * Real.exp (ℓ : ℝ) * Real.exp (-8 * (ℓ : ℝ)) := by gcongr
          _ = Real.exp (4 - 7 * (ℓ : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      rw [hc2_eq, show -(8 * (ℓ : ℝ)) = -8 * (ℓ : ℝ) by ring] at hS_int
      have h1 : 3 * (((N : ℝ) + 1) * ∫ g in S_pref, ρ g) ≤
          (12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ))) * ∫ g : Fin P → ℝ, ρ g := by
        calc 3 * (((N : ℝ) + 1) * ∫ g in S_pref, ρ g)
            ≤ 3 * (((N : ℝ) + 1) * ((4 * Real.exp (-8 * (ℓ : ℝ))) * ∫ g : Fin P → ℝ, ρ g)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_int (by positivity)) (by norm_num)
          _ = (12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ))) * ∫ g : Fin P → ℝ, ρ g := by ring
      nlinarith
    obtain ⟨x, σ, hσ, hAvoid, hPref⟩ := stationary_three_copy_walk hρ_pos hρ_meas hρ_int w
      (fun _ => S_pref) (fun _ => hS_meas) (fun _ => ∅) (fun _ => MeasurableSet.empty)
      (fun t y _ => hgood t y) hunion
    refine ⟨σ, hσ, fun k p => ?_⟩
    have hsum_w := congrFun (hPref k) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hsum_w
    have hbd_c : ∀ c' : Fin 3, |x k c' p| ≤ c * ((p.1 + 1 : ℝ)) ∧ |x 0 c' p| ≤ c * ((p.1 + 1 : ℝ)) := fun c' =>
      ⟨le_of_not_ge fun h => hAvoid k c' ⟨p, h⟩, le_of_not_ge fun h => hAvoid 0 c' ⟨p, h⟩⟩
    have hw_abs : |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), σ i * w i p| ≤
        6 * c * ((p.1 + 1 : ℝ)) := by
      rw [hsum_w]
      calc |∑ c' : Fin 3, (x k c' p - x 0 c' p)|
          ≤ ∑ c' : Fin 3, |x k c' p - x 0 c' p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c' : Fin 3, (|x k c' p| + |x 0 c' p|) := Finset.sum_le_sum fun c' _ => abs_sub _ _
        _ ≤ ∑ _c' : Fin 3, (2 * c * ((p.1 + 1 : ℝ))) := Finset.sum_le_sum fun c' _ => by
              linarith [(hbd_c c').1, (hbd_c c').2]
        _ = 6 * c * ((p.1 + 1 : ℝ)) := by simp; ring
    have hscale : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), σ i * a p i =
        (4 * ((p.1 + 1 : ℝ))) * ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), σ i * w i p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w]; have hne : (4 * ((p.1 + 1 : ℝ))) ≠ 0 := by positivity
      field_simp
    rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((p.1 + 1 : ℝ)))]
    calc (4 * ((p.1 + 1 : ℝ))) * |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), σ i * w i p|
        ≤ (4 * ((p.1 + 1 : ℝ))) * (6 * c * ((p.1 + 1 : ℝ))) := mul_le_mul_of_nonneg_left hw_abs (by positivity)
      _ = 96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by dsimp only [c, ℓ]; ring

/-! ### Part 3: Full Positive-Rank 3-Copy Walk (`local_walk_sign_pos_rank`) -/

/-- From Equation `(eq:derivative)` (`J (hessRed)⁻¹ Jᵀ = P(H, B) - P(K, B)` with `B ⪰ S.D ⪰ Vᵀ diag(α) V`),
derive the exact quadratic lower bound `∑ j, α j * (V (J y w)_j)^2 ≤ wᵀ (hessRed y) w`! -/
private lemma hessRed_ge_weighted_V_of_eq_deriv {d m s : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (S : LocalSetup d m E H b ν) {L : ℝ} (hL : 1 ≤ L) {σ : Fin d → ℝ} (_hσ : ∀ j, 0 < σ j)
    {e : Fin m → ℝ} {J : Matrix (Fin m) (Fin s) ℝ} {hessRed : Matrix (Fin s) (Fin s) ℝ}
    (hHR_pd : hessRed.PosDef)
    (heq : J * hessRed⁻¹ * Jᵀ = restrictedInv H (liftHess E.V S.D L σ e) -
      restrictedInv K (liftHess E.V S.D L σ e)) :
    ∀ w : Fin s → ℝ, ∑ j : Fin d, S.α j * (E.V.mulVec (J.mulVec w) j) ^ 2 ≤
      dotProduct w (hessRed.mulVec w) := by
  intro w
  have hD_pd : S.D.PosDef := S.D_posDef hd hν
  have hα_pos : ∀ j, 0 < S.α j := S.alpha_pos hd hν
  let B := liftHess E.V S.D L σ e
  have hB_ge_D : ∀ v : Fin m → ℝ, dotProduct v (S.D.mulVec v) ≤ dotProduct v (B.mulVec v) := fun v => by
    dsimp only [B, liftHess]; rw [Matrix.add_mulVec, dotProduct_add]
    have hpsi : 0 ≤ dotProduct v ((E.Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (E.V.mulVec e j / σ j) / (σ j) ^ 2) * E.V).mulVec v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun j _ => by
        have h1 := (cutoffPsi''_bounds (by linarith : 0 ≤ L) (z := E.V.mulVec e j / σ j)).1
        nlinarith [sq_nonneg (E.V.mulVec v j), div_nonneg h1 (sq_nonneg (σ j))]
    linarith
  have hB_herm : B.IsHermitian := by
    dsimp only [B, liftHess]
    have hpsi_h : (E.Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (E.V.mulVec e j / σ j) / (σ j) ^ 2) * E.V).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    exact hD_pd.isHermitian.add hpsi_h
  have hB_pd : B.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun v hv => by
    have h1 : 0 < dotProduct v (S.D.mulVec v) := by
      simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hD_pd).2 hv
    simp only [star_trivial]; linarith [hB_ge_D v]⟩
  -- Define `q := ∑ j, α_j (V (J w)_j)^2`, `c_j := α_j * (V (J w)_j)`, `u := Vᵀ c`, `g := Jᵀ u`!
  let z : Fin d → ℝ := E.V.mulVec (J.mulVec w)
  let q : ℝ := ∑ j : Fin d, S.α j * (z j) ^ 2
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun j _ => mul_nonneg (hα_pos j).le (sq_nonneg _)
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · change q ≤ dotProduct w (hessRed.mulVec w); rw [← hq0]
    simpa only [star_trivial] using hHR_pd.posSemidef.dotProduct_mulVec_nonneg w
  · let u : Fin m → ℝ := E.Vᵀ.mulVec (fun j => S.α j * z j)
    let g : Fin s → ℝ := Jᵀ.mulVec u
    have hgw : dotProduct g w = q := by
      dsimp only [g, u, z, q]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      unfold dotProduct
      exact Finset.sum_congr rfl fun j _ => by ring
    -- Show `gᵀ hessRed⁻¹ g ≤ q` via variational formula for `P(H, S.D)`!
    have hg_inv_le : dotProduct g (hessRed⁻¹.mulVec g) ≤ q := by
      have h1 : dotProduct g (hessRed⁻¹.mulVec g) = dotProduct u ((J * hessRed⁻¹ * Jᵀ).mulVec u) := by
        dsimp only [g]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rw [h1, heq, Matrix.sub_mulVec, dotProduct_sub]
      obtain ⟨_, hPK_psd, _, _, _, _⟩ := restrictedInv_props (posDefOn_of_posDef K hB_pd)
      have hPK_nn : 0 ≤ dotProduct u ((restrictedInv K B).mulVec u) := by
        simpa only [star_trivial] using hPK_psd.dotProduct_mulVec_nonneg u
      have hanti : dotProduct u ((restrictedInv H B).mulVec u) ≤ dotProduct u ((restrictedInv H S.D).mulVec u) :=
        restrictedInv_antitone_matrix (H := H) (posDefOn_of_posDef H hD_pd) (posDefOn_of_posDef H hB_pd)
          (fun v _ => hB_ge_D v) u
      -- Variational bound: `uᵀ P(H, S.D) u = 2 uᵀ h - hᵀ S.D h ≤ q` (`h = P(H, S.D) u`)!
      obtain ⟨_, _, _, _, _, hvar⟩ := restrictedInv_props (posDefOn_of_posDef H hD_pd)
      let h : Fin m → ℝ := (restrictedInv H S.D).mulVec u
      have hEq_var := hvar u
      have hD_ge_α : ∑ j : Fin d, S.α j * (E.V.mulVec h j) ^ 2 ≤ dotProduct h (S.D.mulVec h) := by
        rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
        have hΛ : 0 ≤ dotProduct h (E.Λ.mulVec h) := by
          simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg h
        have hV : dotProduct h ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec h) =
            ∑ j : Fin d, S.α j * (E.V.mulVec h j) ^ 2 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
      have huh : dotProduct u h = ∑ j : Fin d, S.α j * z j * E.V.mulVec h j := by
        dsimp only [u]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        unfold dotProduct; exact Finset.sum_congr rfl fun j _ => by ring
      have hsq : 2 * dotProduct u h - dotProduct h (S.D.mulVec h) ≤ q := by
        have hsum_le : 2 * (∑ j : Fin d, S.α j * z j * E.V.mulVec h j) -
            (∑ j : Fin d, S.α j * (E.V.mulVec h j) ^ 2) ≤ ∑ j : Fin d, S.α j * (z j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [hα_pos j, sq_nonneg (E.V.mulVec h j - z j)]
        dsimp only [q]; linarith
      linarith
    -- Completing the square in `hessRed` with `c = 1, t = 1` gives `q - wᵀ hessRed w / 2 ≤ q / 2`!
    have hcomp := quad_complete_square_inv hHR_pd (c := (1 : ℝ)) zero_lt_one g w (t := 1)
    rw [one_mul, one_pow, mul_one] at hcomp
    rw [hgw] at hcomp
    linarith

private lemma hessRed_ge_weighted_V_of_JT_B_J {d m s : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {H : Submodule ℝ (Fin m → ℝ)} {b : ℝ} {ν : Fin d × Bool → ℝ} (S : LocalSetup d m E H b ν)
    {L : ℝ} (hL : 1 ≤ L) {σ : Fin d → ℝ} {e : Fin m → ℝ}
    {J : Matrix (Fin m) (Fin s) ℝ} {hessRed : Matrix (Fin s) (Fin s) ℝ}
    (heq : Jᵀ * liftHess E.V S.D L σ e * J = hessRed) :
    ∀ w : Fin s → ℝ, ∑ j : Fin d, S.α j * (E.V.mulVec (J.mulVec w) j) ^ 2 ≤
      dotProduct w (hessRed.mulVec w) := fun w => by
  let h : Fin m → ℝ := J.mulVec w
  have hrew : dotProduct w (hessRed.mulVec w) = dotProduct h ((liftHess E.V S.D L σ e).mulVec h) := by
    rw [← heq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [hrew]
  have hB_ge_D : dotProduct h (S.D.mulVec h) ≤ dotProduct h ((liftHess E.V S.D L σ e).mulVec h) := by
    dsimp only [liftHess]; rw [Matrix.add_mulVec, dotProduct_add]
    have hpsi : 0 ≤ dotProduct h ((E.Vᵀ * Matrix.diagonal (fun j => cutoffPsi'' L (E.V.mulVec e j / σ j) / (σ j) ^ 2) * E.V).mulVec h) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun j _ => by
        have h1 := (cutoffPsi''_bounds (by linarith only [hL] : 0 ≤ L) (z := E.V.mulVec e j / σ j)).1
        nlinarith only [sq_nonneg (E.V.mulVec h j), div_nonneg h1 (sq_nonneg (σ j))]
    linarith only [hpsi]
  have hD_ge_α : ∑ j : Fin d, S.α j * (E.V.mulVec h j) ^ 2 ≤ dotProduct h (S.D.mulVec h) := by
    rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
    have hΛ : 0 ≤ dotProduct h (E.Λ.mulVec h) := by
      simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg h
    have hV : dotProduct h ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec h) =
        ∑ j : Fin d, S.α j * (E.V.mulVec h j) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hΛ, hV]
  exact hD_ge_α.trans hB_ge_D

/-- For `u ∈ H`, if `Uᵀ *ᵥ u = 0` where `U = subspaceBasisMat (H ⊓ Kᗮ)`, then `u ∈ K`! -/
private lemma mem_K_of_UT_mulVec_eq_zero {m : ℕ} {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {u : Fin m → ℝ} (huH : u ∈ H)
    (hUT : (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec u = 0) : u ∈ K := by
  obtain ⟨hUU, _, hWU, _, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
  obtain ⟨y, w, hyw⟩ := hsurj u huH
  have hUW : (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ * subspaceBasisMat K = 0 := by
    have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
  have hy0 : y = 0 := by
    rw [← hyw, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, hUW,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hUT
    exact hUT
  rw [← hyw, hy0, Matrix.mulVec_zero, zero_add]
  exact hW_mem w

/-- Elementary 6-term Cauchy–Schwarz: `(∑ c : Fin 3, (a c - b c))^2 ≤ 6 * ∑ c : Fin 3, ((a c)^2 + (b c)^2)`. -/
private lemma sq_sum_fin3_sub_le (a b : Fin 3 → ℝ) :
    (∑ c : Fin 3, (a c - b c)) ^ 2 ≤ 6 * ∑ c : Fin 3, ((a c) ^ 2 + (b c) ^ 2) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2),
    sq_nonneg ((a 0 - b 0) - (a 1 - b 1)), sq_nonneg ((a 0 - b 0) - (a 2 - b 2)),
    sq_nonneg ((a 1 - b 1) - (a 2 - b 2))]

/-- Vector 6-term PSD Cauchy–Schwarz: for PSD `M` and `u, w : Fin 3 → Fin m → ℝ`,
`(∑ c, (u c - w c))ᵀ M (∑ c, (u c - w c)) ≤ 6 * ∑ c, (u cᵀ M u c + w cᵀ M w c)`! -/
private lemma psd_sum_fin3_sub_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (u w : Fin 3 → (Fin m → ℝ)) :
    dotProduct (∑ c : Fin 3, (u c - w c)) (M.mulVec (∑ c : Fin 3, (u c - w c))) ≤
      6 * ∑ c : Fin 3, (dotProduct (u c) (M.mulVec (u c)) + dotProduct (w c) (M.mulVec (w c))) := by
  have hQ_nn : ∀ x : Fin m → ℝ, 0 ≤ dotProduct x (M.mulVec x) := fun x => by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x
  have hQ_sym : ∀ x y : Fin m → ℝ, dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
      hM.isHermitian.eq, dotProduct_comm]
  have hadd : ∀ x y : Fin m → ℝ,
      dotProduct (x + y) (M.mulVec (x + y)) ≤ 2 * dotProduct x (M.mulVec x) + 2 * dotProduct y (M.mulVec y) := fun x y => by
    have h1 := hQ_nn (x - y)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_sym y x] at h1
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ_sym y x]
    linarith
  have hsub : ∀ x y : Fin m → ℝ,
      dotProduct (x - y) (M.mulVec (x - y)) ≤ 2 * dotProduct x (M.mulVec x) + 2 * dotProduct y (M.mulVec y) := fun x y => by
    have h1 := hQ_nn (x + y)
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ_sym y x] at h1
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_sym y x]
    linarith
  have h3 : ∀ d₀ d₁ d₂ : Fin m → ℝ,
      dotProduct (d₀ + d₁ + d₂) (M.mulVec (d₀ + d₁ + d₂)) ≤
        3 * (dotProduct d₀ (M.mulVec d₀) + dotProduct d₁ (M.mulVec d₁) + dotProduct d₂ (M.mulVec d₂)) := fun d₀ d₁ d₂ => by
    have h01 := hQ_nn (d₀ - d₁)
    have h02 := hQ_nn (d₀ - d₂)
    have h12 := hQ_nn (d₁ - d₂)
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_sym d₁ d₀] at h01
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_sym d₂ d₀] at h02
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hQ_sym d₂ d₁] at h12
    rw [Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
      hQ_sym d₁ d₀, hQ_sym d₂ d₀, hQ_sym d₂ d₁]
    linarith
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 := hsub (u 0) (w 0)
  have h1 := hsub (u 1) (w 1)
  have h2 := hsub (u 2) (w 2)
  linarith [h3 (u 0 - w 0) (u 1 - w 1) (u 2 - w 2)]

/-- Converts `eq_mean_pairing` with `D₀ = C_D^2 * (b⁻¹ * s + b^8 * γ)` into a `costCb` bound! -/
private lemma mean_pairing_le_costCb {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ)
    {z : Fin d → ℝ} {Ccap C_D : ℝ} (hCcap : 0 ≤ Ccap) (hCD : 0 ≤ C_D)
    (hz_cap : ∀ j : Fin d, |z j| ≤ Ccap * (b * Real.sqrt (d : ℝ) / (priceG (lawU ν j)) ^ 2))
    (hz_weak : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (z j) ^ 2 / (d : ℝ) ≤
      C_D ^ 2 * (b⁻¹ * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) +
        b ^ 8 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)))) :
    |dotProduct (lawMean μ - lawMean ν) z| ≤
      (6 * C_D + 2000 * Ccap) * costCb E b H K ν μ / Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  let s : ℕ := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
  let γ : ℝ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith [(extGamma_mono_subspace hd E hKH hu).1]
  have hs_eq : (s : ℝ) = (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) := by
    have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
    have hcast : (s : ℝ) + (Module.finrank ℝ K : ℝ) = (Module.finrank ℝ H : ℝ) := by exact_mod_cast hfr
    linarith
  have hγ_le_Δ : γ ≤ extDelta E H K (lawU ν) := by
    unfold extDelta extG; dsimp only [γ]
    have hfr : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by
      exact_mod_cast Submodule.finrank_mono hKH
    linarith
  let D₀ : ℝ := C_D ^ 2 * (b⁻¹ * (s : ℝ) + b ^ 8 * γ)
  have hD₀_nn : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hpair := eq_mean_pairing hd hb0 hCcap hD₀_nn hν hμ hz_cap hz_weak
  set Eνμ := priceEntropy ν μ
  have hE_nn : 0 ≤ Eνμ := priceEntropy_nonneg hν hμ
  have hrt_bound : Real.sqrt (D₀ * Eνμ) ≤ C_D * ((b ^ (-2 : ℤ) * (s : ℝ) + b * Eνμ) / 2 + b * (γ + Eνμ) / 2) := by
    have h1 : Real.sqrt (D₀ * Eνμ) = C_D * Real.sqrt ((b⁻¹ * (s : ℝ) + b ^ 8 * γ) * Eνμ) := by
      dsimp only [D₀]; rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCD]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hCD
    have hsub : Real.sqrt ((b⁻¹ * (s : ℝ) + b ^ 8 * γ) * Eνμ) ≤
        Real.sqrt (b⁻¹ * (s : ℝ) * Eνμ) + Real.sqrt (b ^ 8 * γ * Eνμ) := by
      have hsq : (b⁻¹ * (s : ℝ) + b ^ 8 * γ) * Eνμ ≤
          (Real.sqrt (b⁻¹ * (s : ℝ) * Eνμ) + Real.sqrt (b ^ 8 * γ * Eνμ)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (b⁻¹ * (s : ℝ) * Eνμ), Real.sqrt_nonneg (b ^ 8 * γ * Eνμ)]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this
    have ha1 : Real.sqrt (b⁻¹ * (s : ℝ) * Eνμ) ≤ (b ^ (-2 : ℤ) * (s : ℝ) + b * Eνμ) / 2 := by
      have hsq : b⁻¹ * (s : ℝ) * Eνμ ≤ ((b ^ (-2 : ℤ) * (s : ℝ) + b * Eνμ) / 2) ^ 2 := by
        have hb_id : (b ^ (-2 : ℤ) * (s : ℝ)) * (b * Eνμ) = b⁻¹ * (s : ℝ) * Eνμ := by
          rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]; field_simp [hb0.ne']
        nlinarith [sq_nonneg (b ^ (-2 : ℤ) * (s : ℝ) - b * Eνμ)]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have ha2 : Real.sqrt (b ^ 8 * γ * Eνμ) ≤ b * (γ + Eνμ) / 2 := by
      have hb4_le : b ^ 4 ≤ b := by
        have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
        nlinarith [show b ^ 4 = b * b ^ 3 by ring]
      have hsq : b ^ 8 * γ * Eνμ ≤ (b * (γ + Eνμ) / 2) ^ 2 := by
        have h1 : b ^ 8 * γ * Eνμ = (b ^ 4) ^ 2 * (γ * Eνμ) := by ring
        have h2 : (b ^ 4) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb4_le 2
        have h3 : γ * Eνμ ≤ ((γ + Eνμ) / 2) ^ 2 := by nlinarith [sq_nonneg (γ - Eνμ)]
        have h4 := mul_le_mul h2 h3 (mul_nonneg hγ_nn hE_nn) (sq_nonneg b)
        linarith [show b ^ 2 * ((γ + Eνμ) / 2) ^ 2 = (b * (γ + Eνμ) / 2) ^ 2 by ring]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith
  have hcost_ge : (b ^ (-2 : ℤ) * (s : ℝ) + b * Eνμ) / 2 + b * (γ + Eνμ) / 2 ≤ costCb E b H K ν μ := by
    unfold costCb; rw [← hs_eq]
    have h1 : 0 ≤ b ^ (-2 : ℤ) * (s : ℝ) := by positivity
    have h2 : b * γ ≤ b * extDelta E H K (lawU ν) := mul_le_mul_of_nonneg_left hγ_le_Δ hb0.le
    have h3 : 0 ≤ b * extDelta E H K (lawU ν) := mul_nonneg hb0.le (extGamma_mono_subspace hd E hKH hu).2
    linarith
  have hbE_le : b * Eνμ ≤ costCb E b H K ν μ := by
    unfold costCb; rw [← hs_eq]
    have h1 : 0 ≤ b ^ (-2 : ℤ) * (s : ℝ) := by positivity
    have h2 : 0 ≤ b * extDelta E H K (lawU ν) := mul_nonneg hb0.le (extGamma_mono_subspace hd E hKH hu).2
    linarith
  have hnum : 6 * Real.sqrt (D₀ * Eνμ) + 2000 * Ccap * b * Eνμ ≤
      (6 * C_D + 2000 * Ccap) * costCb E b H K ν μ := by
    have h1 : 6 * Real.sqrt (D₀ * Eνμ) ≤ 6 * C_D * costCb E b H K ν μ := by
      have h := hrt_bound.trans (mul_le_mul_of_nonneg_left hcost_ge hCD)
      linarith
    have h2 : 2000 * Ccap * (b * Eνμ) ≤ 2000 * Ccap * costCb E b H K ν μ :=
      mul_le_mul_of_nonneg_left hbE_le (by positivity)
    linarith
  calc |dotProduct (lawMean μ - lawMean ν) z|
      ≤ 1 / Real.sqrt (d : ℝ) * (6 * Real.sqrt (D₀ * Eνμ) + 2000 * Ccap * b * Eνμ) := hpair
    _ ≤ 1 / Real.sqrt (d : ℝ) * ((6 * C_D + 2000 * Ccap) * costCb E b H K ν μ) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (6 * C_D + 2000 * Ccap) * costCb E b H K ν μ / Real.sqrt (d : ℝ) := by ring

/-- Gaussian product-tail union bound on the right `Fin P` coordinates of `Fin (s + P) → ℝ`. -/
private lemma setIntegral_fin_add_right_gauss_tail {s P : ℕ} {ρF : (Fin s → ℝ) → ℝ}
    (hρF_pos : ∀ y, 0 < ρF y) (hρF_int : Integrable ρF) (hZ_pos : 0 < ∫ y : Fin s → ℝ, ρF y)
    {c : ℝ} (hc : 2 ≤ c) :
    let ρG : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
    let ρ : (Fin (s + P) → ℝ) → ℝ := fun x => ρF (fun i => x (Fin.castAdd P i)) * ∏ p : Fin P, ρG (x (Fin.natAdd s p))
    let Sg : Set (Fin (s + P) → ℝ) := {x | ∃ p : Fin P, c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|}
    MeasurableSet Sg ∧ ∫ x in Sg, ρ x ≤ (4 * Real.exp (-(c ^ 2 / 2))) * ∫ x : Fin (s + P) → ℝ, ρ x := by
  intro ρG ρ Sg
  have hG1_int : Integrable ρG := by
    simpa [ρG, div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG1_pos : 0 < ∫ t : ℝ, ρG t :=
    integral_pos_of_integrable_nonneg_nonzero (by dsimp only [ρG]; fun_prop) hG1_int
      (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hρ_pos : ∀ x, 0 < ρ x := fun x => mul_pos (hρF_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)
  obtain ⟨hρ_int, hZ_tot_eq⟩ := integral_fin_add_prod (P := P) (f := ρF) (g := fun _ => ρG) hρF_int (fun _ => hG1_int)
  let ZG : ℝ := ∏ _p : Fin P, ∫ t : ℝ, ρG t
  let Z_tot : ℝ := ∫ x : Fin (s + P) → ℝ, ρ x
  have hZG_pos : 0 < ZG := Finset.prod_pos fun _ _ => hG1_pos
  have hZ_tot_pos : 0 < Z_tot := by dsimp only [Z_tot]; rw [hZ_tot_eq]; exact mul_pos hZ_pos hZG_pos
  have hSeq : Sg = ⋃ p : Fin P, {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|} := by
    ext x; simp [Sg]
  have hSp_meas : ∀ p : Fin P, MeasurableSet {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|} := fun p =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_pi_apply (Fin.natAdd s p)))
  have hSg_meas : MeasurableSet Sg := by rw [hSeq]; exact MeasurableSet.iUnion hSp_meas
  refine ⟨hSg_meas, ?_⟩
  have hunion_le : ∫ x in Sg, ρ x ≤
      ∑ p : Fin P, ∫ x in {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|}, ρ x := by
    rw [hSeq]
    have hfin : (⋃ p : Fin P, {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|}) =
        ⋃ p ∈ (Finset.univ : Finset (Fin P)), {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|} := by simp
    rw [hfin]
    exact setIntegral_biUnion_le_sum (fun p _ => hSp_meas p) (fun x => (hρ_pos x).le)
      (fun p _ => hρ_int.integrableOn)
  have hterm : ∀ p : Fin P,
      ∫ x in {x : Fin (s + P) → ℝ | c * ((p.1 + 1 : ℝ)) ≤ |x (Fin.natAdd s p)|}, ρ x ≤
        (2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * Z_tot := fun p => by
    have hcoord := setIntegral_fin_add_right_coord (f := ρF) (g := fun _ => ρG) hρF_int (fun _ => hG1_int) p
      (S := {t : ℝ | c * ((p.1 + 1 : ℝ)) ≤ |t|})
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_id))
    have hgt := std_gaussian_tail (x := c * ((p.1 + 1 : ℝ))) (by positivity)
    have hZG_split : ZG = (∫ t : ℝ, ρG t) * ∏ q ∈ Finset.univ.erase p, ∫ t : ℝ, ρG t := by
      dsimp only [ZG]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hexp_eq : -((c * ((p.1 + 1 : ℝ))) ^ 2) / 2 = -(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2 := by ring
    rw [hexp_eq] at hgt
    change ∫ x in {x : Fin (s + P) → ℝ | x (Fin.natAdd s p) ∈ {t : ℝ | c * ((p.1 + 1 : ℝ)) ≤ |t|}}, ρ x ≤ _
    rw [hcoord]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hgt (Finset.prod_nonneg (s := Finset.univ.erase p) fun _ _ => hG1_pos.le)) hZ_pos.le
    refine hmul.trans_eq ?_
    change (∫ y : Fin s → ℝ, ρF y) *
        ((2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2) * ∫ t : ℝ, ρG t) *
          ∏ q ∈ Finset.univ.erase p, ∫ t : ℝ, ρG t) =
      2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2) * Z_tot
    dsimp only [Z_tot]; rw [hZ_tot_eq]
    change _ = 2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2) * ((∫ y : Fin s → ℝ, ρF y) * ZG)
    rw [hZG_split]; ring
  have hc2 : 1 ≤ c ^ 2 / 2 := by nlinarith
  have hsum_le : ∑ p : Fin P, 2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2) ≤
      4 * Real.exp (-(c ^ 2 / 2)) := by
    rw [← Finset.mul_sum]; linarith [sum_exp_neg_sq_le_two_exp hc2 P]
  calc ∫ x in Sg, ρ x
      ≤ ∑ p : Fin P, (2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * Z_tot :=
        hunion_le.trans (Finset.sum_le_sum fun p _ => hterm p)
    _ = (∑ p : Fin P, 2 * Real.exp (-(c ^ 2 / 2) * ((p.1 + 1 : ℝ)) ^ 2)) * Z_tot := (Finset.sum_mul ..).symm
    _ ≤ (4 * Real.exp (-(c ^ 2 / 2))) * Z_tot := mul_le_mul_of_nonneg_right hsum_le hZ_tot_pos.le

/-- Helper 1 for `local_walk_sign_pos_rank`: curvature concentration & Metropolis step acceptance
outside `FailStep` (with `R₀ = 10^12`). -/
private lemma local_walk_curv_and_step {d m N P : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb0 : 0 < b) (_hb1 : b ≤ 1)
    (hs_le : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ))
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    (hL6_small : (cutoffScale d) ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) ≤ (10 : ℝ) ^ (-40 : ℤ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1)
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    {J : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → Matrix (Fin m) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {gradRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ)}
    {hessRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      Matrix (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : m₀ ≤ M₀)
    (he_H : ∀ y, e y ∈ H ∧ (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec (e y) = y)
    (hF_eq : ∀ y, F y = liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y))
    (hF_min : ∀ y w, F y ≤ liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν))
      ((subspaceBasisMat (H ⊓ euclidOrthComp K)).mulVec y + (subspaceBasisMat K).mulVec w))
    (he_deriv : ∀ y, HasFDerivAt e (mulVecCLM (J y)) y)
    (hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y)
    (hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y)
    (hhessRed_cont : Continuous hessRed)
    (hhessRed_herm : ∀ y, (hessRed y).IsHermitian)
    (hhessRed_bounds : ∀ y w, m₀ * dotProduct w w ≤ dotProduct w ((hessRed y).mulVec w) ∧
      dotProduct w ((hessRed y).mulVec w) ≤ M₀ * dotProduct w w)
    (heq_deriv : ∀ y, (J y)ᵀ * liftHess E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y) * J y = hessRed y)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (hcost2 : (d : ℝ) * ∑ j : Fin d, (localSigma b (lawU ν) j)⁻¹ ^ 2 *
      (∫ y, cutoffPsi'' (cutoffScale d) (E.V.mulVec (e y) j / localSigma b (lawU ν) j) * Real.exp (-F y)) /
        (∫ y, Real.exp (-F y)) ≤
      (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) *
        (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ)) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let U := subspaceBasisMat (H ⊓ euclidOrthComp K)
    let L := cutoffScale d
    let R₀ : ℝ := (10 : ℝ) ^ (12 : ℕ)
    let yOf : (Fin (s + P) → ℝ) → (Fin s → ℝ) := fun x i => x (Fin.castAdd P i)
    let gOf : (Fin (s + P) → ℝ) → (Fin P → ℝ) := fun x p => x (Fin.natAdd s p)
    let ρ : (Fin (s + P) → ℝ) → ℝ := fun x => Real.exp (-F (yOf x)) * ∏ p : Fin P, Real.exp (-((gOf x p) ^ 2) / 2)
    let δx : Fin N → (Fin (s + P) → ℝ) := fun t =>
      Fin.append ((R₀⁻¹ : ℝ) • Uᵀ.mulVec (v t)) (fun p => a p t / (R₀ * ((p.1 + 1 : ℝ))))
    ∃ FailStep : Set (Fin (s + P) → ℝ),
      MeasurableSet FailStep ∧
      ∫ x in FailStep, ρ x ≤ Real.exp (-10 * L) * (∫ x, ρ x) ∧
      ∀ (t : Fin N) (x : Fin (s + P) → ℝ), x ∉ FailStep →
        (1 / 3 : ℝ) ≤ metroA ρ (δx t) x + metroB ρ (δx t) x := by
  intro s U L R₀ yOf gOf ρ δx
  let W := subspaceBasisMat K
  let σ := localSigma b (lawU ν)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hσ_pos : ∀ j : Fin d, 0 < σ j := fun j => localSigma_pos hd hb0 hu j
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  have hG1_int : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG1_pos : 0 < ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
    integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hG1_int
      (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  obtain ⟨_, hZ_tot_eq⟩ := integral_fin_add_prod (P := P) (f := fun y => Real.exp (-F y))
    (g := fun _ t => Real.exp (-(t ^ 2) / 2)) hZ_int (fun _ => hG1_int)
  let ZG : ℝ := ∏ _p : Fin P, ∫ t : ℝ, Real.exp (-(t ^ 2) / 2)
  have hZG_pos : 0 < ZG := Finset.prod_pos fun _ _ => hG1_pos
  have hmeas_yOf : Measurable yOf := Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd P i)
  have hhess_V : ∀ (y w : Fin s → ℝ),
      ∑ j : Fin d, S.α j * (E.V.mulVec ((J y).mulVec w) j) ^ 2 ≤ dotProduct w ((hessRed y).mulVec w) := fun y w =>
    hessRed_ge_weighted_V_of_JT_B_J hd E S hL1 (heq_deriv y) w
  let A_fn : (Fin s → ℝ) → ℝ := fun y => ∑ j : Fin d, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2
  have hA_cont : Continuous A_fn := continuous_finsetSum _ fun j _ =>
    ((continuous_cutoffPsi'' hL1).comp (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).div_const (σ j))).div_const _
  have hA_mean_le : (∫ y : Fin s → ℝ, A_fn y * Real.exp (-F y)) / Z ≤ (10 : ℝ) ^ (23 : ℕ) := by
    have hterm_int : ∀ j : Fin d, Integrable (fun y : Fin s → ℝ =>
        (cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2) * Real.exp (-F y)) := fun j =>
      integrable_poly_mul_gaussian hdecay
        (((continuous_cutoffPsi'' hL1).comp (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).div_const (σ j))).div_const _).aestronglyMeasurable
        (C_g := L ^ 4 / (σ j) ^ 2) (k := 0) (by positivity) fun y => by
          rw [pow_zero, mul_one, abs_of_nonneg (div_nonneg (cutoffPsi''_bounds (by linarith)).1 (sq_nonneg _))]
          exact div_le_div_of_nonneg_right (cutoffPsi''_bounds (by linarith)).2 (sq_nonneg _)
    have hA_eq : (∫ y : Fin s → ℝ, A_fn y * Real.exp (-F y)) / Z =
        ∑ j : Fin d, (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z := by
      have hrew : (fun y : Fin s → ℝ => A_fn y * Real.exp (-F y)) =
          fun y => ∑ j : Fin d, (cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2) * Real.exp (-F y) :=
        funext fun y => Finset.sum_mul ..
      rw [hrew, integral_finsetSum _ fun j _ => hterm_int j, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hrew_j : (fun y : Fin s → ℝ => (cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2) * Real.exp (-F y)) =
          fun y => (σ j)⁻¹ ^ 2 * (cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) :=
        funext fun y => by rw [div_eq_mul_inv, inv_pow]; ring
      rw [hrew_j, integral_const_mul]
    rw [hA_eq]
    have hdiv := (le_div_iff₀ hd_pos).mpr (by
      calc (∑ j : Fin d, (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z) * (d : ℝ)
          = (d : ℝ) * ∑ j : Fin d, (σ j)⁻¹ ^ 2 * (∫ y : Fin s → ℝ, cutoffPsi'' L (E.V.mulVec (e y) j / σ j) * Real.exp (-F y)) / Z := mul_comm _ _
        _ ≤ (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ) := hcost2
        _ ≤ (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (2 * b ^ 6 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = (8 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * (d : ℝ) := by
            rw [zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]; field_simp [hb0.ne']; ring
        _ ≤ (10 : ℝ) ^ (23 : ℕ) * (d : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hd_pos.le)
    rwa [mul_div_cancel_right₀ _ hd_pos.ne'] at hdiv
  let K_A : ℝ := 36 * L ^ 5 * (14 : ℝ) ^ 7 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)
  have hKA_pos : 0 < K_A := by dsimp only [K_A]; positivity
  have hA_loc : HasLocalMetricGrad hessRed A_fn (fun _ => K_A) := by
    refine hasLocalMetricGrad_of_weighted_V_lip (S.alpha_pos hd hν) hm₀ he_deriv
      (fun x u => (hhessRed_bounds x u).1) hhess_V hKA_pos.le fun y z => ?_
    have hdiff : |A_fn z - A_fn y| ≤ (36 * L ^ 5) * ∑ j : Fin d, (σ j)⁻¹ ^ 3 * |E.V.mulVec (e z - e y) j| := by
      dsimp only [A_fn]
      rw [← Finset.sum_sub_distrib]
      calc |∑ j : Fin d, (cutoffPsi'' L (E.V.mulVec (e z) j / σ j) / (σ j) ^ 2 -
              cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2)|
          ≤ ∑ j : Fin d, |cutoffPsi'' L (E.V.mulVec (e z) j / σ j) / (σ j) ^ 2 -
              cutoffPsi'' L (E.V.mulVec (e y) j / σ j) / (σ j) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin d, (36 * L ^ 5) * ((σ j)⁻¹ ^ 3 * |E.V.mulVec (e z - e y) j|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos (hσ_pos j))]
            have hlip := cutoffPsi''_lipschitz hL1 (E.V.mulVec (e y) j / σ j) (E.V.mulVec (e z) j / σ j)
            rw [← sub_div, abs_div, abs_of_pos (hσ_pos j), ← Pi.sub_apply, ← Matrix.mulVec_sub] at hlip
            have h1 := div_le_div_of_nonneg_right hlip (sq_nonneg (σ j))
            refine h1.trans_eq ?_
            have hσne : σ j ≠ 0 := (hσ_pos j).ne'
            field_simp
        _ = (36 * L ^ 5) * ∑ j : Fin d, (σ j)⁻¹ ^ 3 * |E.V.mulVec (e z - e y) j| := (Finset.mul_sum ..).symm
    have hcs_sum : ∑ j : Fin d, (σ j)⁻¹ ^ 3 * |E.V.mulVec (e z - e y) j| ≤
        Real.sqrt (∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j) *
          Real.sqrt (∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin d => (σ j)⁻¹ ^ 3 / Real.sqrt (S.α j))
        (fun j : Fin d => Real.sqrt (S.α j) * |E.V.mulVec (e z - e y) j|)
      have hL : ∑ j : Fin d, ((σ j)⁻¹ ^ 3 / Real.sqrt (S.α j)) * (Real.sqrt (S.α j) * |E.V.mulVec (e z - e y) j|) =
          ∑ j : Fin d, (σ j)⁻¹ ^ 3 * |E.V.mulVec (e z - e y) j| :=
        Finset.sum_congr rfl fun j _ => by
          have hne : Real.sqrt (S.α j) ≠ 0 := (Real.sqrt_pos.mpr (S.alpha_pos hd hν j)).ne'
          field_simp
      have hR1 : ∑ j : Fin d, ((σ j)⁻¹ ^ 3 / Real.sqrt (S.α j)) ^ 2 = ∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j :=
        Finset.sum_congr rfl fun j _ => by rw [div_pow, ← pow_mul, Real.sq_sqrt (S.alpha_pos hd hν j).le]
      have hR2 : ∑ j : Fin d, (Real.sqrt (S.α j) * |E.V.mulVec (e z - e y) j|) ^ 2 =
          ∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (S.alpha_pos hd hν j).le, sq_abs]
      rw [hL, hR1, hR2] at hcs
      have hrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr (hσ_pos j).le) 3) (abs_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg (inv_nonneg.mpr (hσ_pos j).le) 6) (S.alpha_pos hd hν j).le)] at hrt
      exact hrt
    have hwt_bound : Real.sqrt (∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j) ≤ (14 : ℝ) ^ 7 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) := by
      have hterm : ∀ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j ≤ (14 : ℝ) ^ 14 * b ^ (-6 : ℤ) / (d : ℝ) ^ 2 := fun j => by
        have hα_ge : priceA (lawU ν j) / (d : ℝ) ≤ S.α j := by
          rw [S.hα_def]; exact div_le_div_of_nonneg_right (by linarith [S.htStar_nn j]) hd_pos.le
        have h1 : (σ j)⁻¹ ^ 6 / S.α j ≤ (σ j)⁻¹ ^ 6 / (priceA (lawU ν j) / (d : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg (inv_nonneg.mpr (hσ_pos j).le) 6) (div_pos (priceA_pos (hu j)) hd_pos) hα_ge
        have hsig6 : (σ j)⁻¹ ^ 6 = (priceG (lawU ν j)) ^ 12 / (b ^ 6 * (d : ℝ) ^ 3) := by
          dsimp only [σ, localSigma]
          rw [inv_div, div_pow, mul_pow, ← pow_mul,
            show (Real.sqrt (d : ℝ)) ^ 6 = ((Real.sqrt (d : ℝ)) ^ 2) ^ 3 by ring, Real.sq_sqrt hd_pos.le]
        have h2 : (σ j)⁻¹ ^ 6 / (priceA (lawU ν j) / (d : ℝ)) =
            ((priceG (lawU ν j)) ^ 12 / priceA (lawU ν j)) * b ^ (-6 : ℤ) / (d : ℝ) ^ 2 := by
          rw [hsig6, zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]
          have hbne : b ≠ 0 := hb0.ne'
          have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hAne : priceA (lawU ν j) ≠ 0 := (priceA_pos (hu j)).ne'
          field_simp
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (priceG_pow_twelve_div_priceA_le (hu j)) (by positivity)) (sq_nonneg _))
      have hsum : ∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j ≤ ((14 : ℝ) ^ 7 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) ^ 2 := by
        calc ∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j
            ≤ ∑ _j : Fin d, (14 : ℝ) ^ 14 * b ^ (-6 : ℤ) / (d : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
          _ = (d : ℝ) * ((14 : ℝ) ^ 14 * b ^ (-6 : ℤ) / (d : ℝ) ^ 2) := by simp
          _ = ((14 : ℝ) ^ 7 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le, zpow_neg, zpow_neg,
                show b ^ (6 : ℤ) = b ^ 6 by rfl, show b ^ (3 : ℤ) = b ^ 3 by rfl]
              have hbne : b ≠ 0 := hb0.ne'
              have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
              field_simp
      have hrt := Real.sqrt_le_sqrt hsum
      rwa [Real.sqrt_sq (by positivity)] at hrt
    calc |A_fn z - A_fn y|
        ≤ (36 * L ^ 5) * (Real.sqrt (∑ j : Fin d, (σ j)⁻¹ ^ 6 / S.α j) *
            Real.sqrt (∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2)) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hcs_sum (by positivity))
      _ ≤ (36 * L ^ 5) * (((14 : ℝ) ^ 7 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) *
            Real.sqrt (∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwt_bound (Real.sqrt_nonneg _)) (by positivity)
      _ = K_A * Real.sqrt (∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2) := by dsimp only [K_A]; ring
  let SFail_y : Set (Fin s → ℝ) := {y | (10 : ℝ) ^ (23 : ℕ) + 1 < A_fn y}
  have hSFail_y_meas : MeasurableSet SFail_y := isOpen_lt continuous_const hA_cont |>.measurableSet
  have hSFail_y_int : ∫ y in SFail_y, Real.exp (-F y) ≤ Real.exp (-10 * L) * Z := by
    have htail := (lq_hypercontractivity_tail hm₀ (hm₀.le.trans hM₀) hF_deriv hgradRed_deriv
      hhessRed_cont hhessRed_herm hhessRed_bounds hKA_pos hA_loc).2.2 (10 * L) (by linarith)
    have h60_le1 : 6 * (10 * L) * K_A ≤ 1 := by
      have hrew : 6 * (10 * L) * K_A = (60 * 36 * (14 : ℝ) ^ 7) * (L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) := by
        dsimp only [K_A]; ring
      rw [hrew]
      calc (60 * 36 * (14 : ℝ) ^ 7) * (L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ))
          ≤ (60 * 36 * (14 : ℝ) ^ 7) * (10 : ℝ) ^ (-40 : ℤ) := mul_le_mul_of_nonneg_left hL6_small (by positivity)
        _ ≤ 1 := by norm_num
    let μA : ℝ := (∫ y : Fin s → ℝ, A_fn y * Real.exp (-F y)) / Z
    have hsub : SFail_y ⊆ {y : Fin s → ℝ | 6 * (10 * L) * K_A ≤ |A_fn y - μA|} := fun y hy => by
      have hgt : (10 : ℝ) ^ (23 : ℕ) + 1 < A_fn y := hy
      have h1 : 1 < A_fn y - μA := by dsimp only [μA]; linarith
      exact h60_le1.trans (h1.le.trans (le_abs_self _))
    exact (setIntegral_mono_set hZ_int.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall hsub)).trans (by simpa only [neg_mul] using htail)
  let δy : Fin N → (Fin s → ℝ) := fun t => (R₀⁻¹ : ℝ) • Uᵀ.mulVec (v t)
  let δg : Fin N → (Fin P → ℝ) := fun t p => a p t / (R₀ * ((p.1 + 1 : ℝ)))
  have hδx_y : ∀ t, yOf (δx t) = δy t := fun t => by
    ext i; dsimp only [yOf, δx, δy]; exact Fin.append_left _ _ i
  have hδx_g : ∀ t, gOf (δx t) = δg t := fun t => by
    ext p; dsimp only [gOf, δx, δg]; exact Fin.append_right _ _ p
  let F_tot : (Fin (s + P) → ℝ) → ℝ := fun x => F (yOf x) + ∑ p : Fin P, (gOf x p) ^ 2 / 2
  have hρ_eq_exp : ∀ x, ρ x = (1 : ℝ) * Real.exp (-F_tot x) := fun x => by
    dsimp only [ρ, F_tot]
    rw [one_mul, neg_add, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
    congr 1; refine Finset.prod_congr rfl fun p _ => by congr 1; ring
  let FailStep : Set (Fin (s + P) → ℝ) := {x | yOf x ∈ SFail_y}
  refine ⟨FailStep, hSFail_y_meas.preimage hmeas_yOf, ?_, ?_⟩
  · have hFail_int_eq := setIntegral_fin_add_left (P := P) (f := fun y => Real.exp (-F y))
      (g := fun _ t => Real.exp (-(t ^ 2) / 2)) hZ_int (fun _ => hG1_int) hSFail_y_meas
    rw [show ∫ x in FailStep, ρ x = (∫ y in SFail_y, Real.exp (-F y)) * ZG from hFail_int_eq, hZ_tot_eq]
    exact (mul_le_mul_of_nonneg_right hSFail_y_int hZG_pos.le).trans_eq (by ring)
  · intro t x hx_not
    have hA_le : A_fn (yOf x) ≤ (10 : ℝ) ^ (23 : ℕ) + 1 := not_lt.mp hx_not
    have hρ_fun : ρ = fun z => (1 : ℝ) * Real.exp (-F_tot z) := funext hρ_eq_exp
    rw [hρ_fun]
    refine metropolis_sum_ge_one_third zero_lt_one ?_
    obtain ⟨hUU, _, hWU, _, _, hsurj, _⟩ := subspace_orth_split hKH
    have hUW : Uᵀ * W = 0 := by
      have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
    let e₀ := e (yOf x)
    let δe := (R₀⁻¹ : ℝ) • v t
    have hF_pm : F (yOf x + δy t) ≤ liftCost E.V S.D L σ (e₀ + δe) ∧
        F (yOf x - δy t) ≤ liftCost E.V S.D L σ (e₀ - δe) := by
      have hfib : ∀ (sgn : ℝ), F (yOf x + sgn • δy t) ≤ liftCost E.V S.D L σ (e₀ + sgn • δe) := fun sgn => by
        have hmem : e₀ + sgn • δe ∈ H := H.add_mem (he_H (yOf x)).1 (H.smul_mem _ (H.smul_mem _ (hvH t)))
        obtain ⟨y', w', hyw⟩ := hsurj (e₀ + sgn • δe) hmem
        have hy'_eq : y' = yOf x + sgn • δy t := by
          have h1 : Uᵀ.mulVec (e₀ + sgn • δe) = yOf x + sgn • δy t := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (he_H (yOf x)).2]
          rw [← hyw, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, hUW,
            Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at h1
          exact h1
        rw [← hy'_eq, ← hyw]; exact hF_min y' w'
      exact ⟨by simpa using hfib 1, by simpa [sub_eq_add_neg] using hfib (-1)⟩
    have hF_diff : F (yOf x + δy t) + F (yOf x - δy t) - 2 * F (yOf x) ≤
        dotProduct δe (S.D.mulVec δe) +
        ∑ j : Fin d, (cutoffPsi L ((E.V.mulVec e₀ j + E.V.mulVec δe j) / σ j) +
          cutoffPsi L ((E.V.mulVec e₀ j - E.V.mulVec δe j) / σ j) -
          2 * cutoffPsi L (E.V.mulVec e₀ j / σ j)) := by
      have hD_sym : dotProduct e₀ (S.D.mulVec δe) = dotProduct δe (S.D.mulVec e₀) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
          (S.D_posDef hd hν).isHermitian.eq, dotProduct_comm]
      have hquad_id : (1 / 2 : ℝ) * dotProduct (e₀ + δe) (S.D.mulVec (e₀ + δe)) +
          (1 / 2 : ℝ) * dotProduct (e₀ - δe) (S.D.mulVec (e₀ - δe)) -
          2 * ((1 / 2 : ℝ) * dotProduct e₀ (S.D.mulVec e₀)) = dotProduct δe (S.D.mulVec δe) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
          dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_sub, hD_sym]; ring
      have hpsi_id : (∑ j : Fin d, cutoffPsi L (E.V.mulVec (e₀ + δe) j / σ j)) +
          (∑ j : Fin d, cutoffPsi L (E.V.mulVec (e₀ - δe) j / σ j)) -
          2 * (∑ j : Fin d, cutoffPsi L (E.V.mulVec e₀ j / σ j)) =
          ∑ j : Fin d, (cutoffPsi L ((E.V.mulVec e₀ j + E.V.mulVec δe j) / σ j) +
            cutoffPsi L ((E.V.mulVec e₀ j - E.V.mulVec δe j) / σ j) -
            2 * cutoffPsi L (E.V.mulVec e₀ j / σ j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec_add, Matrix.mulVec_sub]
      have h1 := hF_pm.1
      have h2 := hF_pm.2
      have h3 := hF_eq (yOf x)
      unfold liftCost at h1 h2 h3
      linarith
    have hquad_le : dotProduct δe (S.D.mulVec δe) ≤ 2434 / R₀ ^ 2 := by
      dsimp only [δe]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hq := S.quad_D_le_of_starNorm hd hν (hv_norm t)
      have hrew : R₀⁻¹ * (R₀⁻¹ * dotProduct (v t) (S.D.mulVec (v t))) = dotProduct (v t) (S.D.mulVec (v t)) / R₀ ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hq (sq_nonneg R₀)
    have hpsi_le : ∑ j : Fin d, (cutoffPsi L ((E.V.mulVec e₀ j + E.V.mulVec δe j) / σ j) +
          cutoffPsi L ((E.V.mulVec e₀ j - E.V.mulVec δe j) / σ j) -
          2 * cutoffPsi L (E.V.mulVec e₀ j / σ j)) ≤
        A_fn (yOf x) / R₀ ^ 2 + 1 / 100 := by
      have hVδ : ∀ j : Fin d, |E.V.mulVec δe j| ≤ R₀⁻¹ := fun j => by
        dsimp only [δe]; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR₀_pos)]
        have hv1 : |E.V.mulVec (v t) j| ≤ 1 :=
          ((extOutputInf_le_iff zero_le_one).mp ((le_max_left _ _).trans (hv_norm t))) j
        exact (mul_le_mul_of_nonneg_left hv1 (inv_nonneg.mpr hR₀_pos.le)).trans_eq (mul_one _)
      have hterm : ∀ j : Fin d,
          cutoffPsi L ((E.V.mulVec e₀ j + E.V.mulVec δe j) / σ j) +
          cutoffPsi L ((E.V.mulVec e₀ j - E.V.mulVec δe j) / σ j) -
          2 * cutoffPsi L (E.V.mulVec e₀ j / σ j) ≤
          (cutoffPsi'' L (E.V.mulVec e₀ j / σ j) / (σ j) ^ 2) / R₀ ^ 2 +
            (36 * L ^ 5 / R₀ ^ 3) * (σ j)⁻¹ ^ 3 := fun j => by
        have hsd := cutoffPsi_second_diff_le hL1 (E.V.mulVec e₀ j / σ j) (E.V.mulVec δe j / σ j)
        rw [← add_div, ← sub_div] at hsd
        have hh_abs : |E.V.mulVec δe j / σ j| ≤ R₀⁻¹ * (σ j)⁻¹ := by
          rw [abs_div, abs_of_pos (hσ_pos j), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hVδ j) (inv_nonneg.mpr (hσ_pos j).le)
        have hh_sq : (E.V.mulVec δe j / σ j) ^ 2 ≤ (R₀⁻¹ * (σ j)⁻¹) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh_abs 2
        have hfac : cutoffPsi'' L (E.V.mulVec e₀ j / σ j) + 36 * L ^ 5 * |E.V.mulVec δe j / σ j| ≤
            cutoffPsi'' L (E.V.mulVec e₀ j / σ j) + 36 * L ^ 5 * (R₀⁻¹ * (σ j)⁻¹) := by
          linarith [mul_le_mul_of_nonneg_left hh_abs (by positivity : (0 : ℝ) ≤ 36 * L ^ 5)]
        have hmul := mul_le_mul hh_sq hfac
          (add_nonneg (cutoffPsi''_bounds (by linarith)).1 (by positivity)) (sq_nonneg _)
        refine (hsd.trans hmul).trans_eq ?_
        have hRne : R₀ ≠ 0 := hR₀_pos.ne'
        have hσne : σ j ≠ 0 := (hσ_pos j).ne'
        field_simp
      have hsum_sig3 : ∑ j : Fin d, (σ j)⁻¹ ^ 3 ≤ 139968 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) := by
        have heq : ∑ j : Fin d, (σ j)⁻¹ ^ 3 = (b ^ (-3 : ℤ) / ((d : ℝ) * Real.sqrt (d : ℝ))) *
            ∑ j : Fin d, (priceG (lawU ν j)) ^ 6 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [σ, localSigma]
          rw [inv_div, div_pow, mul_pow, ← pow_mul, zpow_neg, show b ^ (3 : ℤ) = b ^ 3 by rfl,
            show (Real.sqrt (d : ℝ)) ^ 3 = (Real.sqrt (d : ℝ)) ^ 2 * Real.sqrt (d : ℝ) by ring,
            Real.sq_sqrt hd_pos.le]
          have hbne : b ≠ 0 := hb0.ne'
          have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hsdne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          field_simp
        rw [heq]
        calc (b ^ (-3 : ℤ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * ∑ j : Fin d, (priceG (lawU ν j)) ^ 6
            ≤ (b ^ (-3 : ℤ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (139968 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_priceG_pow_six_le hν) (by positivity)
          _ = 139968 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ) := by
              have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
              have hsdne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
              field_simp
      have hL5_le_L6 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      have hrem_tiny : (36 * L ^ 5 / R₀ ^ 3) * ∑ j : Fin d, (σ j)⁻¹ ^ 3 ≤ 1 / 100 := by
        calc (36 * L ^ 5 / R₀ ^ 3) * ∑ j : Fin d, (σ j)⁻¹ ^ 3
            ≤ (36 * L ^ 5 / R₀ ^ 3) * (139968 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_sig3 (by positivity)
          _ = (36 * 139968 / R₀ ^ 3) * (L ^ 5 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) := by ring
          _ ≤ (36 * 139968 / R₀ ^ 3) * (L ^ 6 * b ^ (-3 : ℤ) / Real.sqrt (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hL5_le_L6 (by positivity)) (Real.sqrt_nonneg _)) (by positivity)
          _ ≤ (36 * 139968 / R₀ ^ 3) * (10 : ℝ) ^ (-40 : ℤ) :=
              mul_le_mul_of_nonneg_left hL6_small (by positivity)
          _ ≤ 1 / 100 := by dsimp only [R₀]; norm_num
      calc ∑ j : Fin d, (cutoffPsi L ((E.V.mulVec e₀ j + E.V.mulVec δe j) / σ j) +
              cutoffPsi L ((E.V.mulVec e₀ j - E.V.mulVec δe j) / σ j) -
              2 * cutoffPsi L (E.V.mulVec e₀ j / σ j))
          ≤ ∑ j : Fin d, ((cutoffPsi'' L (E.V.mulVec e₀ j / σ j) / (σ j) ^ 2) / R₀ ^ 2 +
              (36 * L ^ 5 / R₀ ^ 3) * (σ j)⁻¹ ^ 3) := Finset.sum_le_sum fun j _ => hterm j
        _ = A_fn (yOf x) / R₀ ^ 2 + (36 * L ^ 5 / R₀ ^ 3) * ∑ j : Fin d, (σ j)⁻¹ ^ 3 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ A_fn (yOf x) / R₀ ^ 2 + 1 / 100 := by linarith
    have hg_diff : (∑ p : Fin P, (gOf x p + δg t p) ^ 2 / 2) +
        (∑ p : Fin P, (gOf x p - δg t p) ^ 2 / 2) - 2 * (∑ p : Fin P, (gOf x p) ^ 2 / 2) ≤ 2 / R₀ ^ 2 := by
      have hid : (∑ p : Fin P, (gOf x p + δg t p) ^ 2 / 2) +
          (∑ p : Fin P, (gOf x p - δg t p) ^ 2 / 2) - 2 * (∑ p : Fin P, (gOf x p) ^ 2 / 2) =
          ∑ p : Fin P, (δg t p) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hid]
      calc ∑ p : Fin P, (δg t p) ^ 2
          ≤ ∑ p : Fin P, (1 / R₀ ^ 2) * (1 / ((p.1 + 1 : ℝ)) ^ 2) := Finset.sum_le_sum fun p _ => by
            dsimp only [δg]; rw [div_pow, mul_pow]
            have ha2 : (a p t) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (ha p t) 2).trans (by norm_num)
            have hpos : (0 : ℝ) < R₀ ^ 2 * ((p.1 + 1 : ℝ)) ^ 2 := by positivity
            calc (a p t) ^ 2 / (R₀ ^ 2 * ((p.1 + 1 : ℝ)) ^ 2)
                ≤ 1 / (R₀ ^ 2 * ((p.1 + 1 : ℝ)) ^ 2) := div_le_div_of_nonneg_right ha2 hpos.le
              _ = (1 / R₀ ^ 2) * (1 / ((p.1 + 1 : ℝ)) ^ 2) :=
                  (one_div_mul_one_div (R₀ ^ 2) (((p.1 + 1 : ℝ)) ^ 2)).symm
        _ = (1 / R₀ ^ 2) * ∑ p : Fin P, 1 / ((p.1 + 1 : ℝ)) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (1 / R₀ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_fin_le_two P) (by positivity)
        _ = 2 / R₀ ^ 2 := by ring
    have hsplit_tot : F_tot (x + δx t) + F_tot (x - δx t) - 2 * F_tot x =
        (F (yOf x + δy t) + F (yOf x - δy t) - 2 * F (yOf x)) +
        ((∑ p : Fin P, (gOf x p + δg t p) ^ 2 / 2) +
         (∑ p : Fin P, (gOf x p - δg t p) ^ 2 / 2) - 2 * (∑ p : Fin P, (gOf x p) ^ 2 / 2)) := by
      dsimp only [F_tot]
      have hy_add : yOf (x + δx t) = yOf x + δy t := by ext i; simp [yOf, ← hδx_y t]
      have hy_sub : yOf (x - δx t) = yOf x - δy t := by ext i; simp [yOf, ← hδx_y t]
      have hg_add : ∀ p, gOf (x + δx t) p = gOf x p + δg t p := fun p => by simp [gOf, ← hδx_g t]
      have hg_sub : ∀ p, gOf (x - δx t) p = gOf x p - δg t p := fun p => by simp [gOf, ← hδx_g t]
      simp_rw [hy_add, hy_sub, hg_add, hg_sub]; ring
    rw [hsplit_tot]
    have hA_div : A_fn (yOf x) / R₀ ^ 2 ≤ ((10 : ℝ) ^ (23 : ℕ) + 1) / R₀ ^ 2 :=
      div_le_div_of_nonneg_right hA_le (sq_nonneg R₀)
    have hnum : 2434 / R₀ ^ 2 + ((10 : ℝ) ^ (23 : ℕ) + 1) / R₀ ^ 2 + 1 / 100 + 2 / R₀ ^ 2 ≤ 1 / 2 := by
      dsimp only [R₀]; norm_num
    linarith

/-- Helper 2 for `local_walk_sign_pos_rank`: integrability and mean bounds for `F`, `(V e)_j^2`,
and `W_sq`. -/
private lemma local_walk_F_Wsq_int {d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)}
    {b : ℝ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    {gradRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ)}
    {hessRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      Matrix (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : m₀ ≤ M₀)
    (hF_eq : ∀ y, F y = liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y))
    (hF_min : ∀ y w, F y ≤ liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν))
      ((subspaceBasisMat (H ⊓ euclidOrthComp K)).mulVec y + (subspaceBasisMat K).mulVec w))
    (he_cont : Continuous e)
    (hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y)
    (hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y)
    (hhessRed_cont : Continuous hessRed)
    (hhessRed_bounds : ∀ y w, m₀ * dotProduct w w ≤ dotProduct w ((hessRed y).mulVec w) ∧
      dotProduct w ((hessRed y).mulVec w) ≤ M₀ * dotProduct w w)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (hweak : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 *
      ((∫ y, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / (∫ y, Real.exp (-F y))) / (d : ℝ) ≤
      (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) +
        b ^ 8 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)))) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let D₀ : ℝ := (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)))
    let W_sq : (Fin s → ℝ) → ℝ := fun y =>
      ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
    (∀ y, 0 ≤ F y) ∧
    (∀ y, dotProduct (e y) (E.Λ.mulVec (e y)) ≤ 2 * F y) ∧
    Integrable (fun y => F y * Real.exp (-F y)) ∧
    (∀ j : Fin d, Integrable (fun y => (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y))) ∧
    Integrable (fun y => W_sq y * Real.exp (-F y)) ∧
    ∫ y, W_sq y * Real.exp (-F y) ≤ D₀ * (∫ y, Real.exp (-F y)) := by
  intro s D₀ W_sq
  let L := cutoffScale d
  let σ := localSigma b (lawU ν)
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  have hF_nn : ∀ y : Fin s → ℝ, 0 ≤ F y := fun y => by
    rw [hF_eq y]; unfold liftCost
    have hD_nn : 0 ≤ dotProduct (e y) (S.D.mulVec (e y)) := by
      simpa only [star_trivial] using (S.D_posDef hd hν).posSemidef.dotProduct_mulVec_nonneg (e y)
    have hpsi_nn : 0 ≤ ∑ j : Fin d, cutoffPsi L (E.V.mulVec (e y) j / σ j) :=
      Finset.sum_nonneg fun j _ => cutoffPsi_nonneg hL1 _
    linarith
  have hΛ_le_2F : ∀ y : Fin s → ℝ, dotProduct (e y) (E.Λ.mulVec (e y)) ≤ 2 * F y := fun y => by
    rw [hF_eq y]; unfold liftCost
    have hD_ge : dotProduct (e y) (E.Λ.mulVec (e y)) ≤ dotProduct (e y) (S.D.mulVec (e y)) := by
      rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
      have hV_nn : 0 ≤ dotProduct (e y) ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec (e y)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_nonneg fun j _ => by nlinarith [S.alpha_pos hd hν j, sq_nonneg (E.V.mulVec (e y) j)]
      linarith
    have hpsi_nn : 0 ≤ ∑ j : Fin d, cutoffPsi L (E.V.mulVec (e y) j / σ j) :=
      Finset.sum_nonneg fun j _ => cutoffPsi_nonneg hL1 _
    linarith
  have hM0_nn : 0 ≤ M₀ / 2 := by linarith only [hm₀, hM₀]
  have hF_quad : ∀ y : Fin s → ℝ, F y ≤ ((M₀ / 2) * (s : ℝ)) * (1 + ‖y‖) ^ 2 := by
    have hF0 : F 0 = 0 := by
      have hle : F 0 ≤ liftCost E.V S.D L σ
          ((subspaceBasisMat (H ⊓ euclidOrthComp K)).mulVec 0 + (subspaceBasisMat K).mulVec 0) := hF_min 0 0
      simp only [Matrix.mulVec_zero, add_zero, liftCost, dotProduct_zero, mul_zero, Pi.zero_apply, zero_div,
        cutoffPsi_zero, Finset.sum_const_zero] at hle
      linarith only [hle, hF_nn 0]
    have hg0 : gradRed 0 = 0 := by
      have hmin0 : IsLocalMin F 0 := Filter.eventually_of_mem Filter.univ_mem fun y _ => by rw [hF0]; exact hF_nn y
      have hd0 : dotCLM (gradRed 0) = 0 := hmin0.hasFDerivAt_eq_zero (hF_deriv 0)
      ext i
      have := congrArg (fun T : (Fin s → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) hd0
      simpa [dotCLM_apply, dotProduct, Pi.single_apply] using this
    intro y
    have htb := (strong_convex_taylor_bounds (H := ⊤) hF_deriv hgradRed_deriv hhessRed_cont
      (fun z _ w _ => hhessRed_bounds z w) (x := 0) (v := y) trivial trivial).2
    rw [zero_add, hF0, hg0, zero_dotProduct, sub_zero, sub_zero] at htb
    have hdot_y : dotProduct y y ≤ (s : ℝ) * ‖y‖ ^ 2 := by
      unfold dotProduct
      calc ∑ i : Fin s, y i * y i ≤ ∑ _i : Fin s, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) 2
        _ = (s : ℝ) * ‖y‖ ^ 2 := by simp
    have h1y : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (by linarith only [norm_nonneg y]) 2
    nlinarith only [htb, mul_le_mul_of_nonneg_left hdot_y hM0_nn,
      mul_le_mul_of_nonneg_left h1y (mul_nonneg hM0_nn (Nat.cast_nonneg s))]
  have hF_int : Integrable (fun y : Fin s → ℝ => F y * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay hF_cont.aestronglyMeasurable
      (C_g := (M₀ / 2) * (s : ℝ)) (k := 2) (mul_nonneg hM0_nn (Nat.cast_nonneg s)) fun y => by
        rw [abs_of_nonneg (hF_nn y)]; exact hF_quad y
  have hz_sq_int : ∀ j : Fin d, Integrable (fun y : Fin s → ℝ => (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) := fun j => by
    let C_F : ℝ := (M₀ / 2) * (s : ℝ)
    have hCF_nn : 0 ≤ C_F := mul_nonneg hM0_nn (Nat.cast_nonneg s)
    refine integrable_poly_mul_gaussian hdecay
      (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).pow 2).aestronglyMeasurable
      (C_g := 2 * C_F / S.α j) (k := 2) (div_nonneg (mul_nonneg (by norm_num) hCF_nn) (S.alpha_pos hd hν j).le) fun y => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hz_le_2F : S.α j * (E.V.mulVec (e y) j) ^ 2 ≤ 2 * F y := by
      rw [hF_eq y]; unfold liftCost
      rw [S.D_eq hd, Matrix.add_mulVec, dotProduct_add]
      have hΛ_nn : 0 ≤ dotProduct (e y) (E.Λ.mulVec (e y)) := by
        simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg (e y)
      have hV_eq : dotProduct (e y) ((E.Vᵀ * Matrix.diagonal S.α * E.V).mulVec (e y)) =
          ∑ i : Fin d, S.α i * (E.V.mulVec (e y) i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hterm := Finset.single_le_sum (f := fun i => S.α i * (E.V.mulVec (e y) i) ^ 2)
        (fun i _ => mul_nonneg (S.alpha_pos hd hν i).le (sq_nonneg _)) (Finset.mem_univ j)
      have hpsi_nn : 0 ≤ ∑ i : Fin d, cutoffPsi L (E.V.mulVec (e y) i / σ i) :=
        Finset.sum_nonneg fun i _ => cutoffPsi_nonneg hL1 _
      linarith only [hΛ_nn, hV_eq, hterm, hpsi_nn]
    have hdiv := (le_div_iff₀ (S.alpha_pos hd hν j)).mpr
      (by linarith only [hz_le_2F, hF_quad y,
        show (E.V.mulVec (e y) j) ^ 2 * S.α j = S.α j * (E.V.mulVec (e y) j) ^ 2 by ring,
        show (2 * C_F) * (1 + ‖y‖) ^ 2 = 2 * (((M₀ / 2) * (s : ℝ)) * (1 + ‖y‖) ^ 2) by dsimp only [C_F]; ring] :
        (E.V.mulVec (e y) j) ^ 2 * S.α j ≤ (2 * C_F) * (1 + ‖y‖) ^ 2)
    linarith only [hdiv, show (2 * C_F) * (1 + ‖y‖) ^ 2 / S.α j = (2 * C_F / S.α j) * (1 + ‖y‖) ^ 2 by ring]
  have hW_sq_int : Integrable (fun y : Fin s → ℝ => W_sq y * Real.exp (-F y)) := by
    have hrew : (fun y : Fin s → ℝ => W_sq y * Real.exp (-F y)) =
        fun y => ∑ j : Fin d, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) :=
      funext fun y => by dsimp only [W_sq]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact integrable_finsetSum _ fun j _ => (hz_sq_int j).const_mul _
  have hW_sq_mean : ∫ y : Fin s → ℝ, W_sq y * Real.exp (-F y) ≤ D₀ * Z := by
    have hrew : (fun y : Fin s → ℝ => W_sq y * Real.exp (-F y)) =
        fun y => ∑ j : Fin d, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) :=
      funext fun y => by dsimp only [W_sq]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, integral_finsetSum _ fun j _ => (hz_sq_int j).const_mul _]
    have hsum_eq : ∑ j : Fin d, ∫ y : Fin s → ℝ,
          (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) =
        (∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 *
          ((∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / Z) / (d : ℝ)) * Z := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; field_simp [hZ_pos.ne']
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hweak hZ_pos.le
  exact ⟨hF_nn, hΛ_le_2F, hF_int, hz_sq_int, hW_sq_int, hW_sq_mean⟩

/-- Helper 3 for `local_walk_sign_pos_rank`: high-coordinate tail (`W_hi_sq > D₀`) and
low-coordinate hypercontractivity tail (`W_lo > 10^8 √D₀`) for simultaneous-prefix signing. -/
private lemma local_walk_W_hi_lo_tails {d m N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    (hℓ_s : (localEll N : ℝ) ≤ 2000 * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ^ (1 / 12 : ℝ))
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    {J : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → Matrix (Fin m) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {gradRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ)}
    {hessRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      Matrix (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {m₀ M₀ : ℝ} (hm₀ : 0 < m₀) (hM₀ : m₀ ≤ M₀)
    (he_deriv : ∀ y, HasFDerivAt e (mulVecCLM (J y)) y)
    (hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y)
    (hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y)
    (hhessRed_cont : Continuous hessRed)
    (hhessRed_herm : ∀ y, (hessRed y).IsHermitian)
    (hhessRed_bounds : ∀ y w, m₀ * dotProduct w w ≤ dotProduct w ((hessRed y).mulVec w) ∧
      dotProduct w ((hessRed y).mulVec w) ≤ M₀ * dotProduct w w)
    (heq_deriv : ∀ y, (J y)ᵀ * liftHess E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y) * J y = hessRed y)
    (hdecay : HasGaussianDecay (fun y => Real.exp (-F y)))
    (hcost1 : ∑ j : Fin d, priceA (lawU ν j) *
      ((∫ y, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / (∫ y, Real.exp (-F y))) / (d : ℝ) ≤
      4 * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ))
    (hcost2 : (d : ℝ) * ∑ j : Fin d, (localSigma b (lawU ν) j)⁻¹ ^ 2 *
      (∫ y, cutoffPsi'' (cutoffScale d) (E.V.mulVec (e y) j / localSigma b (lawU ν) j) * Real.exp (-F y)) /
        (∫ y, Real.exp (-F y)) ≤
      (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) *
        (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ))
    (hcost3 : ∑ j : Fin d, priceW (lawU ν j) *
      ((∫ y, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / (∫ y, Real.exp (-F y))) / (d : ℝ) ≤
      (extGamma E H (lawU ν) - extGamma E K (lawU ν)) +
      (d : ℝ) * ∑ j : Fin d, (localSigma b (lawU ν) j)⁻¹ ^ 2 *
        (∫ y, cutoffPsi'' (cutoffScale d) (E.V.mulVec (e y) j / localSigma b (lawU ν) j) * Real.exp (-F y)) /
          (∫ y, Real.exp (-F y)))
    (hz_sq_int : ∀ j : Fin d, Integrable (fun y => (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)))
    (hW_sq_int : Integrable (fun y =>
      (∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)) * Real.exp (-F y)))
    (hW_sq_mean : ∫ y, (∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)) * Real.exp (-F y) ≤
      ((10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) +
        b ^ 8 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)))) * (∫ y, Real.exp (-F y))) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let D₀ : ℝ := (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * (extGamma E H (lawU ν) - extGamma E K (lawU ν)))
    let S_hi : Finset (Fin d) := Finset.univ.filter fun j => (2 + (N : ℝ)) ^ (15360 : ℕ) < lawU ν j
    let S_lo : Finset (Fin d) := Finset.univ.filter fun j => ¬((2 + (N : ℝ)) ^ (15360 : ℕ) < lawU ν j)
    let W_hi_sq : (Fin s → ℝ) → ℝ := fun y =>
      ∑ j ∈ S_hi, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
    let W_lo : (Fin s → ℝ) → ℝ := fun y =>
      Real.sqrt (∑ j ∈ S_lo, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ))
    MeasurableSet {y | D₀ < W_hi_sq y} ∧
    ∫ y in {y | D₀ < W_hi_sq y}, Real.exp (-F y) ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) * (∫ y, Real.exp (-F y)) ∧
    MeasurableSet {y | (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ < W_lo y} ∧
    ∫ y in {y | (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ < W_lo y}, Real.exp (-F y) ≤
      Real.exp (-4 * (localEll N : ℝ)) * (∫ y, Real.exp (-F y)) := by
  intro s D₀ S_hi S_lo W_hi_sq W_lo
  let L := cutoffScale d
  let σ := localSigma b (lawU ν)
  let ℓ := localEll N
  let γ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_posR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hσ_pos : ∀ j : Fin d, 0 < σ j := fun j => localSigma_pos hd hb0 hu j
  have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast localEll_ge_two hN
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [(extGamma_mono_subspace hd E hKH hu).1]
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  have hD₀_pos : 0 < D₀ := by
    dsimp only [D₀]
    have h1 : 0 < b⁻¹ * (s : ℝ) := mul_pos (inv_pos.mpr hb0) (by linarith only [hs_posR])
    have h2 : 0 ≤ b ^ 8 * γ := mul_nonneg (by positivity) hγ_nn
    positivity
  have hhess_V : ∀ (y w : Fin s → ℝ),
      ∑ j : Fin d, S.α j * (E.V.mulVec ((J y).mulVec w) j) ^ 2 ≤ dotProduct w ((hessRed y).mulVec w) := fun y w =>
    hessRed_ge_weighted_V_of_JT_B_J hd E S hL1 (heq_deriv y) w
  let T_u : ℝ := (2 + (N : ℝ)) ^ (15360 : ℕ)
  let W_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  let W_lo_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j ∈ S_lo, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  have hW_split : ∀ y, W_sq y = W_hi_sq y + W_lo_sq y := fun y => by
    dsimp only [W_sq, W_hi_sq, W_lo_sq, S_hi, S_lo]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => T_u < lawU ν j) _).symm
  have hWhi_cont : Continuous W_hi_sq := continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).pow 2)).div_const _
  have hWlo_sq_cont : Continuous W_lo_sq := continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).pow 2)).div_const _
  have hWhi_nn : ∀ y, 0 ≤ W_hi_sq y := fun y => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) (sq_nonneg _)) hd_pos.le
  have hWlo_sq_nn : ∀ y, 0 ≤ W_lo_sq y := fun y => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) (sq_nonneg _)) hd_pos.le
  let SWhi_y : Set (Fin s → ℝ) := {y | D₀ < W_hi_sq y}
  have hSWhi_meas : MeasurableSet SWhi_y := isOpen_lt continuous_const hWhi_cont |>.measurableSet
  have hSWhi_int : ∫ y in SWhi_y, Real.exp (-F y) ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) * Z := by
    have hWhi_int : Integrable (fun y : Fin s → ℝ => W_hi_sq y * Real.exp (-F y)) := by
      have hrew : (fun y : Fin s → ℝ => W_hi_sq y * Real.exp (-F y)) =
          fun y => ∑ j ∈ S_hi, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) :=
        funext fun y => by dsimp only [W_hi_sq]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]; exact integrable_finsetSum _ fun j _ => (hz_sq_int j).const_mul _
    have hWhi_mean : ∫ y : Fin s → ℝ, W_hi_sq y * Real.exp (-F y) ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) * D₀ * Z := by
      let l : Fin d → ℝ := fun j => (∫ y : Fin s → ℝ, (E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) / Z
      have hl_nn : ∀ j, 0 ≤ l j := fun j =>
        div_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ_pos.le
      have hrew : (fun y : Fin s → ℝ => W_hi_sq y * Real.exp (-F y)) =
          fun y => ∑ j ∈ S_hi, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) :=
        funext fun y => by dsimp only [W_hi_sq]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, integral_finsetSum _ fun j _ => (hz_sq_int j).const_mul _]
      have hsum_eq : ∑ j ∈ S_hi, ∫ y : Fin s → ℝ,
            (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) =
          (∑ j ∈ S_hi, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ)) * Z := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; dsimp only [l]; field_simp [hZ_pos.ne']
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_right ?_ hZ_pos.le
      have hN_pos : (0 : ℝ) < 2 + (N : ℝ) := by positivity
      have hterm_hi : ∀ j ∈ S_hi, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ) ≤
          (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) *
            (b⁻¹ * (priceA (lawU ν j) * l j / (d : ℝ)) + b ^ 8 * (priceW (lawU ν j) * l j / (d : ℝ)))) := fun j hj => by
        have hgt : T_u < lawU ν j := (Finset.mem_filter.mp hj).2
        have hpow_le : (lawU ν j) ^ (-1 / 512 : ℝ) ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) := by
          have hT_pos : 0 < T_u := pow_pos hN_pos 15360
          have h1 : (lawU ν j) ^ (-1 / 512 : ℝ) ≤ T_u ^ (-1 / 512 : ℝ) := by
            rw [show (-1 / 512 : ℝ) = -(1 / 512 : ℝ) by norm_num, Real.rpow_neg (by linarith only [hu j]), Real.rpow_neg hT_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_le_rpow hT_pos.le hgt.le (by norm_num))
          have h2 : T_u ^ (-1 / 512 : ℝ) = (2 + (N : ℝ)) ^ (-30 : ℤ) := by
            dsimp only [T_u]
            rw [← Real.rpow_natCast (2 + (N : ℝ)) 15360, ← Real.rpow_mul hN_pos.le, ← Real.rpow_intCast]
            congr 1; norm_num
          exact h1.trans_eq h2
        have htw := (eq_tailweight_scalar (hu j) hb0 hb1).1
        have h1 : lawU ν j * (priceG (lawU ν j)) ^ 4 ≤
            (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j))) := by
          have hnn : 0 ≤ b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j) :=
            add_nonneg (mul_nonneg (inv_nonneg.mpr hb0.le) (priceA_pos (hu j)).le)
              (mul_nonneg (by positivity) (priceW_pos (hu j)).le)
          calc lawU ν j * (priceG (lawU ν j)) ^ 4
              ≤ (10 : ℝ) ^ (18 : ℕ) * (lawU ν j) ^ (-1 / 512 : ℝ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j)) := htw
            _ ≤ (10 : ℝ) ^ (18 : ℕ) * (2 + (N : ℝ)) ^ (-30 : ℤ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hnn
            _ = (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * priceA (lawU ν j) + b ^ 8 * priceW (lawU ν j))) := by ring
        have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hl_nn j)) hd_pos.le
        refine hmul.trans_eq ?_; ring
      have hsum_univ : (10 : ℝ) ^ (18 : ℕ) * (b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) +
          b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ))) ≤ D₀ := by
        have hb2_le : b ^ 8 * b ^ (-6 : ℤ) ≤ b⁻¹ := by
          have h1 : b ^ 8 * b ^ (-6 : ℤ) = b ^ 2 := by
            rw [zpow_neg, show b ^ (6 : ℤ) = b ^ 6 by rfl]; field_simp [hb0.ne']
          rw [h1]; nlinarith only [hb0, hb1, (one_le_inv₀ hb0).mpr hb1]
        have hA_t : b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) ≤ 4 * (b⁻¹ * (s : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hcost1 (inv_nonneg.mpr hb0.le)
          linarith only [h1]
        have hW_t : b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ)) ≤
            b ^ 8 * γ + (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * (b⁻¹ * (s : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left (hcost3.trans (add_le_add le_rfl hcost2)) (by positivity : 0 ≤ b ^ 8)
          have h2 : b ^ 8 * (γ + (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * b ^ (-6 : ℤ) * (s : ℝ)) =
              b ^ 8 * γ + (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) * ((b ^ 8 * b ^ (-6 : ℤ)) * (s : ℝ)) := by ring
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb2_le (Nat.cast_nonneg s))
            (by positivity : 0 ≤ (4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ) : ℝ))
          linarith only [h1, h3]
        dsimp only [D₀]
        have hc1 : (10 : ℝ) ^ (18 : ℕ) * (4 + 4 * (2 : ℝ) ^ (38 : ℕ) * (10 : ℝ) ^ (10 : ℕ)) ≤ (10 : ℝ) ^ (42 : ℕ) := by norm_num
        have hc2 : (10 : ℝ) ^ (18 : ℕ) ≤ (10 : ℝ) ^ (42 : ℕ) := by norm_num
        have hterm1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ b⁻¹ * (s : ℝ))
        have hterm2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ b ^ 8 * γ)
        have hsumAW := mul_le_mul_of_nonneg_left (add_le_add hA_t hW_t) (by positivity : 0 ≤ (10 : ℝ) ^ (18 : ℕ))
        linarith only [hsumAW, hterm1, hterm2]
      calc ∑ j ∈ S_hi, lawU ν j * (priceG (lawU ν j)) ^ 4 * l j / (d : ℝ)
          ≤ ∑ j ∈ S_hi, (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) *
              (b⁻¹ * (priceA (lawU ν j) * l j / (d : ℝ)) + b ^ 8 * (priceW (lawU ν j) * l j / (d : ℝ)))) :=
            Finset.sum_le_sum hterm_hi
        _ ≤ ∑ j : Fin d, (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) *
              (b⁻¹ * (priceA (lawU ν j) * l j / (d : ℝ)) + b ^ 8 * (priceW (lawU ν j) * l j / (d : ℝ)))) :=
            Finset.sum_le_univ_sum_of_nonneg fun j => by
              have hA_p := (priceA_pos (hu j)).le
              have hW_p := (priceW_pos (hu j)).le
              have hl_p := hl_nn j
              positivity
        _ = (2 + (N : ℝ)) ^ (-30 : ℤ) * ((10 : ℝ) ^ (18 : ℕ) *
              (b⁻¹ * (∑ j : Fin d, priceA (lawU ν j) * l j / (d : ℝ)) +
               b ^ 8 * (∑ j : Fin d, priceW (lawU ν j) * l j / (d : ℝ)))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) * D₀ := mul_le_mul_of_nonneg_left hsum_univ (by positivity)
    have hmarkov : D₀ * ∫ y in SWhi_y, Real.exp (-F y) ≤ ∫ y : Fin s → ℝ, W_hi_sq y * Real.exp (-F y) := by
      calc D₀ * ∫ y in SWhi_y, Real.exp (-F y) = ∫ y in SWhi_y, D₀ * Real.exp (-F y) := (integral_const_mul _ _).symm
        _ ≤ ∫ y in SWhi_y, W_hi_sq y * Real.exp (-F y) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn hWhi_int.integrableOn hSWhi_meas
              fun y hy => mul_le_mul_of_nonneg_right (le_of_lt hy) (Real.exp_pos _).le
        _ ≤ ∫ y : Fin s → ℝ, W_hi_sq y * Real.exp (-F y) :=
            setIntegral_le_integral hWhi_int (Eventually.of_forall fun y => mul_nonneg (hWhi_nn y) (Real.exp_pos _).le)
    have h1 := (le_div_iff₀' hD₀_pos).mpr (hmarkov.trans hWhi_mean)
    refine h1.trans_eq ?_; have hDne : D₀ ≠ 0 := hD₀_pos.ne'; field_simp
  let K_lo : ℝ := (15361 * (ℓ : ℝ)) ^ 3
  have hKlo_pos : 0 < K_lo := by dsimp only [K_lo]; positivity
  have hWlo_loc : HasLocalMetricGrad hessRed W_lo (fun _ => K_lo) := by
    refine hasLocalMetricGrad_of_weighted_V_lip (S.alpha_pos hd hν) hm₀ he_deriv
      (fun x u => (hhessRed_bounds x u).1) hhess_V hKlo_pos.le fun y z => ?_
    let wt : Fin d → ℝ := fun j => lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)
    have hwt_nn : ∀ j, 0 ≤ wt j := fun j =>
      div_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) hd_pos.le
    have htri_lo : ∀ a b : Fin s → ℝ, W_lo a - W_lo b ≤
        Real.sqrt (∑ j ∈ S_lo, wt j * (E.V.mulVec (e a - e b) j) ^ 2) := fun a b => by
      let B := Real.sqrt (∑ j ∈ S_lo, wt j * (E.V.mulVec (e b) j) ^ 2)
      let C := Real.sqrt (∑ j ∈ S_lo, wt j * (E.V.mulVec (e a - e b) j) ^ 2)
      have hB_sq : B ^ 2 = W_lo_sq b := by
        dsimp only [B, W_lo_sq, wt]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hwt_nn j) (sq_nonneg _))]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hC_sq : C ^ 2 = ∑ j ∈ S_lo, wt j * (E.V.mulVec (e a - e b) j) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hwt_nn j) (sq_nonneg _))
      have hcross : ∑ j ∈ S_lo, wt j * E.V.mulVec (e b) j * E.V.mulVec (e a - e b) j ≤ B * C := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_lo
          (fun j => Real.sqrt (wt j) * E.V.mulVec (e b) j)
          (fun j => Real.sqrt (wt j) * E.V.mulVec (e a - e b) j)
        have hL : ∑ j ∈ S_lo, (Real.sqrt (wt j) * E.V.mulVec (e b) j) * (Real.sqrt (wt j) * E.V.mulVec (e a - e b) j) =
            ∑ j ∈ S_lo, wt j * E.V.mulVec (e b) j * E.V.mulVec (e a - e b) j :=
          Finset.sum_congr rfl fun j _ => by
            calc (Real.sqrt (wt j) * E.V.mulVec (e b) j) * (Real.sqrt (wt j) * E.V.mulVec (e a - e b) j)
                = (Real.sqrt (wt j) * Real.sqrt (wt j)) * E.V.mulVec (e b) j * E.V.mulVec (e a - e b) j := by ring
              _ = wt j * E.V.mulVec (e b) j * E.V.mulVec (e a - e b) j := by rw [Real.mul_self_sqrt (hwt_nn j)]
        have hR1 : ∑ j ∈ S_lo, (Real.sqrt (wt j) * E.V.mulVec (e b) j) ^ 2 = B ^ 2 := by
          rw [hB_sq]; dsimp only [W_lo_sq, wt]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn j)]; ring
        have hR2 : ∑ j ∈ S_lo, (Real.sqrt (wt j) * E.V.mulVec (e a - e b) j) ^ 2 = C ^ 2 := by
          rw [hC_sq]; exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn j)]
        rw [hL, hR1, hR2] at hcs
        exact (le_abs_self _).trans (by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt hcs).trans_eq (by
            rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]))
      have hsq : W_lo_sq a ≤ (B + C) ^ 2 := by
        have heq_a : e a = e b + (e a - e b) := by abel
        have hexp : W_lo_sq a = B ^ 2 + 2 * (∑ j ∈ S_lo, wt j * E.V.mulVec (e b) j * E.V.mulVec (e a - e b) j) + C ^ 2 := by
          rw [hB_sq, hC_sq]; dsimp only [W_lo_sq, wt]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hv : E.V.mulVec (e a) j = E.V.mulVec (e b) j + E.V.mulVec (e a - e b) j := by
            conv_lhs => rw [heq_a]; rw [Matrix.mulVec_add, Pi.add_apply]
          rw [hv]; ring
        nlinarith only [hexp, hcross]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
      have hWlo_b : W_lo b = B := by
        dsimp only [W_lo, B, W_lo_sq, wt]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      dsimp only [W_lo] at hWlo_b ⊢; linarith only [hrt, hWlo_b]
    have habs_lo : |W_lo z - W_lo y| ≤ Real.sqrt (∑ j ∈ S_lo, wt j * (E.V.mulVec (e z - e y) j) ^ 2) := by
      rw [abs_le]; refine ⟨?_, htri_lo z y⟩
      have h1 := htri_lo y z
      have hneg : ∑ j ∈ S_lo, wt j * (E.V.mulVec (e y - e z) j) ^ 2 =
          ∑ j ∈ S_lo, wt j * (E.V.mulVec (e z - e y) j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          have : E.V.mulVec (e y - e z) j = -E.V.mulVec (e z - e y) j := by
            rw [show e y - e z = -(e z - e y) by abel, Matrix.mulVec_neg, Pi.neg_apply]
          rw [this, neg_sq]
      rw [hneg] at h1; linarith only [h1]
    have hwt_le_α : ∀ j ∈ S_lo, wt j ≤ K_lo ^ 2 * S.α j := fun j hj => by
      have hle_Tu : lawU ν j ≤ T_u := not_lt.mp (Finset.mem_filter.mp hj).2
      have hG_le : priceG (lawU ν j) ≤ 15361 * (ℓ : ℝ) := by
        have h2N := two_add_N_le_two_pow_localEll N
        have hTu_le : T_u ≤ (2 : ℝ) ^ (15360 * ℓ) := by
          dsimp only [T_u]
          calc (2 + (N : ℝ)) ^ (15360 : ℕ) ≤ ((2 : ℝ) ^ ℓ) ^ (15360 : ℕ) := pow_le_pow_left₀ (by positivity) h2N 15360
            _ = (2 : ℝ) ^ (15360 * ℓ) := by rw [← pow_mul, mul_comm]
        have hlog_le : Real.log (lawU ν j) ≤ (15360 * (ℓ : ℝ)) * Real.log 2 := by
          calc Real.log (lawU ν j) ≤ Real.log ((2 : ℝ) ^ (15360 * ℓ)) :=
                Real.log_le_log (by linarith only [hu j]) (hle_Tu.trans hTu_le)
            _ = (15360 * (ℓ : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        unfold priceG
        linarith only [hlog_le, mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 15360 * (ℓ : ℝ)), hℓ2R]
      have hG6_le : (priceG (lawU ν j)) ^ 6 ≤ K_lo ^ 2 := by
        dsimp only [K_lo]; rw [← pow_mul]
        exact pow_le_pow_left₀ (priceG_pos (hu j)).le hG_le 6
      have hH_le_G : priceH (lawU ν j) ≤ priceG (lawU ν j) := by
        unfold priceH priceG; linarith only [Real.log_nonneg (hu j)]
      have hA_eq : priceA (lawU ν j) * (priceH (lawU ν j)) ^ 2 = lawU ν j := by
        unfold priceA; exact div_mul_cancel₀ _ (pow_ne_zero 2 (priceH_pos (hu j)).ne')
      have hα_ge : priceA (lawU ν j) / (d : ℝ) ≤ S.α j := by
        rw [S.hα_def]; exact div_le_div_of_nonneg_right (by linarith only [S.htStar_nn j]) hd_pos.le
      have hwt_num : lawU ν j * (priceG (lawU ν j)) ^ 4 ≤ (priceG (lawU ν j)) ^ 6 * priceA (lawU ν j) := by
        calc lawU ν j * (priceG (lawU ν j)) ^ 4
            = (priceA (lawU ν j) * (priceH (lawU ν j)) ^ 2) * (priceG (lawU ν j)) ^ 4 := by rw [hA_eq]
          _ ≤ (priceA (lawU ν j) * (priceG (lawU ν j)) ^ 2) * (priceG (lawU ν j)) ^ 4 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (priceH_pos (hu j)).le hH_le_G 2) (priceA_pos (hu j)).le)
                (by positivity)
          _ = (priceG (lawU ν j)) ^ 6 * priceA (lawU ν j) := by ring
      calc wt j = lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ) := rfl
        _ ≤ ((priceG (lawU ν j)) ^ 6 * priceA (lawU ν j)) / (d : ℝ) := div_le_div_of_nonneg_right hwt_num hd_pos.le
        _ = (priceG (lawU ν j)) ^ 6 * (priceA (lawU ν j) / (d : ℝ)) := by ring
        _ ≤ K_lo ^ 2 * S.α j := mul_le_mul hG6_le hα_ge (div_nonneg (priceA_pos (hu j)).le hd_pos.le) (sq_nonneg _)
    have hsum_le : ∑ j ∈ S_lo, wt j * (E.V.mulVec (e z - e y) j) ^ 2 ≤
        K_lo ^ 2 * ∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2 := by
      calc ∑ j ∈ S_lo, wt j * (E.V.mulVec (e z - e y) j) ^ 2
          ≤ ∑ j ∈ S_lo, (K_lo ^ 2 * S.α j) * (E.V.mulVec (e z - e y) j) ^ 2 :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hwt_le_α j hj) (sq_nonneg _)
        _ ≤ ∑ j : Fin d, (K_lo ^ 2 * S.α j) * (E.V.mulVec (e z - e y) j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (mul_nonneg (sq_nonneg _) (S.alpha_pos hd hν j).le) (sq_nonneg _)
        _ = K_lo ^ 2 * ∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    calc |W_lo z - W_lo y| ≤ Real.sqrt (∑ j ∈ S_lo, wt j * (E.V.mulVec (e z - e y) j) ^ 2) := habs_lo
      _ ≤ Real.sqrt (K_lo ^ 2 * ∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = K_lo * Real.sqrt (∑ j : Fin d, S.α j * (E.V.mulVec (e z - e y) j) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKlo_pos.le]
  let μ_Wlo : ℝ := (∫ y : Fin s → ℝ, W_lo y * Real.exp (-F y)) / Z
  have hμ_Wlo_le : μ_Wlo ≤ Real.sqrt D₀ := by
    have hWlo_sq_int : Integrable (fun y : Fin s → ℝ => W_lo_sq y * Real.exp (-F y)) := by
      have hrew : (fun y : Fin s → ℝ => W_lo_sq y * Real.exp (-F y)) =
          fun y => ∑ j ∈ S_lo, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * ((E.V.mulVec (e y) j) ^ 2 * Real.exp (-F y)) :=
        funext fun y => by dsimp only [W_lo_sq]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]; exact integrable_finsetSum _ fun j _ => (hz_sq_int j).const_mul _
    have hWlo_int : Integrable (fun y : Fin s → ℝ => W_lo y * Real.exp (-F y)) := by
      refine Integrable.mono' (hZ_int.add hWlo_sq_int)
        ((Real.continuous_sqrt.comp hWlo_sq_cont).mul (Real.continuous_exp.comp hF_cont.neg)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
      dsimp only [Pi.add_apply]
      have h1 : W_lo y ≤ 1 + W_lo_sq y := by
        have := sq_nonneg (W_lo y - 1)
        have hsq : (W_lo y) ^ 2 = W_lo_sq y := Real.sq_sqrt (hWlo_sq_nn y)
        nlinarith only [this, hsq]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-F y)).le).trans_eq (by ring)
    have hWlo_mean_sq : ∫ y : Fin s → ℝ, W_lo_sq y * Real.exp (-F y) ≤ D₀ * Z :=
      (integral_mono hWlo_sq_int hW_sq_int fun y => mul_le_mul_of_nonneg_right
        (by linarith only [hW_split y, hWhi_nn y]) (Real.exp_pos _).le).trans hW_sq_mean
    have hpt : ∀ y : Fin s → ℝ, (2 * Real.sqrt D₀) * (W_lo y * Real.exp (-F y)) ≤
        D₀ * Real.exp (-F y) + W_lo_sq y * Real.exp (-F y) := fun y => by
      have h1 : 2 * Real.sqrt D₀ * W_lo y ≤ D₀ + W_lo_sq y := by
        have hsq1 : (Real.sqrt D₀) ^ 2 = D₀ := Real.sq_sqrt hD₀_pos.le
        have hsq2 : (W_lo y) ^ 2 = W_lo_sq y := Real.sq_sqrt (hWlo_sq_nn y)
        nlinarith only [hsq1, hsq2, sq_nonneg (Real.sqrt D₀ - W_lo y)]
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-F y)).le
      linarith only [hm]
    have hmono := integral_mono (hWlo_int.const_mul _) ((hZ_int.const_mul D₀).add hWlo_sq_int) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hZ_int.const_mul D₀) hWlo_sq_int, integral_const_mul] at hmono
    have h2 : (2 * Real.sqrt D₀) * (∫ y : Fin s → ℝ, W_lo y * Real.exp (-F y)) ≤ 2 * (D₀ * Z) := by
      linarith only [hmono, hWlo_mean_sq]
    have h3 : μ_Wlo * Real.sqrt D₀ ≤ D₀ := by
      dsimp only [μ_Wlo]; rw [div_mul_eq_mul_div, div_le_iff₀ hZ_pos]; linarith only [h2]
    have h4 : μ_Wlo * Real.sqrt D₀ ≤ Real.sqrt D₀ * Real.sqrt D₀ := by rwa [Real.mul_self_sqrt hD₀_pos.le]
    exact le_of_mul_le_mul_right h4 (Real.sqrt_pos.mpr hD₀_pos)
  have h6ℓ_le : 6 * (4 * (ℓ : ℝ)) * K_lo ≤ (10 : ℝ) ^ (7 : ℕ) * Real.sqrt D₀ := by
    have hℓ4 : (ℓ : ℝ) ^ 4 ≤ (2000 : ℝ) ^ 4 * Real.sqrt (s : ℝ) := by
      have h1 : (ℓ : ℝ) ^ 4 ≤ (2000 * (s : ℝ) ^ (1 / 12 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_s 4
      rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (1 / 12 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg s)] at h1
      have hs13 : (s : ℝ) ^ ((1 / 12 : ℝ) * (4 : ℕ)) ≤ Real.sqrt (s : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hs_posR (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left hs13 (by positivity))
    have hs_le_D₀ : Real.sqrt (s : ℝ) ≤ Real.sqrt D₀ / (10 : ℝ) ^ (21 : ℕ) := by
      have h1 : (10 : ℝ) ^ (42 : ℕ) * (s : ℝ) ≤ D₀ := by
        dsimp only [D₀]
        have hbinv : 1 ≤ b⁻¹ := (one_le_inv₀ hb0).mpr hb1
        have h1s : (s : ℝ) ≤ b⁻¹ * (s : ℝ) := by
          have := mul_le_mul_of_nonneg_right hbinv (Nat.cast_nonneg (α := ℝ) s); linarith only [this]
        have hadd : (s : ℝ) ≤ b⁻¹ * (s : ℝ) + b ^ 8 * γ := by linarith only [h1s, show 0 ≤ b ^ 8 * γ by positivity]
        exact mul_le_mul_of_nonneg_left hadd (by positivity)
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity),
        show (10 : ℝ) ^ (42 : ℕ) = ((10 : ℝ) ^ (21 : ℕ)) ^ 2 by norm_num, Real.sqrt_sq (by positivity)] at hrt
      exact (le_div_iff₀' (by positivity)).mpr hrt
    have hrew : 6 * (4 * (ℓ : ℝ)) * K_lo = (24 * (15361 : ℝ) ^ 3) * (ℓ : ℝ) ^ 4 := by dsimp only [K_lo]; ring
    rw [hrew]
    calc (24 * (15361 : ℝ) ^ 3) * (ℓ : ℝ) ^ 4
        ≤ (24 * (15361 : ℝ) ^ 3) * ((2000 : ℝ) ^ 4 * Real.sqrt (s : ℝ)) := mul_le_mul_of_nonneg_left hℓ4 (by positivity)
      _ ≤ (24 * (15361 : ℝ) ^ 3) * ((2000 : ℝ) ^ 4 * (Real.sqrt D₀ / (10 : ℝ) ^ (21 : ℕ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le_D₀ (by positivity)) (by positivity)
      _ = ((24 * (15361 : ℝ) ^ 3 * (2000 : ℝ) ^ 4) / (10 : ℝ) ^ (21 : ℕ)) * Real.sqrt D₀ := by ring
      _ ≤ (10 : ℝ) ^ (7 : ℕ) * Real.sqrt D₀ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  let SWlo_y : Set (Fin s → ℝ) := {y | (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ < W_lo y}
  have hSWlo_meas : MeasurableSet SWlo_y := isOpen_lt continuous_const (Real.continuous_sqrt.comp hWlo_sq_cont) |>.measurableSet
  have hSWlo_int : ∫ y in SWlo_y, Real.exp (-F y) ≤ Real.exp (-4 * (ℓ : ℝ)) * Z := by
    have htail := (lq_hypercontractivity_tail hm₀ (hm₀.le.trans hM₀) hF_deriv hgradRed_deriv
      hhessRed_cont hhessRed_herm hhessRed_bounds hKlo_pos hWlo_loc).2.2 (4 * (ℓ : ℝ)) (by linarith only [hℓ2R])
    have hsub : SWlo_y ⊆ {y : Fin s → ℝ | 6 * (4 * (ℓ : ℝ)) * K_lo ≤ |W_lo y - μ_Wlo|} := fun y hy => by
      have hgt : (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ < W_lo y := hy
      have h1 : (10 : ℝ) ^ (7 : ℕ) * Real.sqrt D₀ < W_lo y - μ_Wlo := by
        have : (1 + (10 : ℝ) ^ (7 : ℕ)) * Real.sqrt D₀ ≤ (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        linarith only [hgt, hμ_Wlo_le, this]
      exact h6ℓ_le.trans (h1.le.trans (le_abs_self _))
    exact (setIntegral_mono_set hZ_int.integrableOn (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall hsub)).trans (by simpa only [neg_mul] using htail)
  exact ⟨hSWhi_meas, hSWhi_int, hSWlo_meas, hSWlo_int⟩

/-- Helper 3B: derive `(J y)ᵀ * liftHess(e y) * J y = hessRed y` directly from the fiber-minimization
equations returned by `stationary_lift_bounds`. -/
private lemma JT_liftHess_J_eq_hessRed {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) (S : LocalSetup d m E H b ν)
    {e : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → (Fin m → ℝ)}
    {F : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) → ℝ}
    {J : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      Matrix (Fin m) (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    {gradRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ)}
    {hessRed : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →
      Matrix (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)))
        (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))) ℝ}
    (he_H : ∀ y, e y ∈ H ∧ (subspaceBasisMat (H ⊓ euclidOrthComp K))ᵀ.mulVec (e y) = y)
    (hF_eq : ∀ y, F y = liftCost E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y))
    (hw_stat : ∀ y, (subspaceBasisMat K)ᵀ.mulVec (liftGrad E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y)) = 0)
    (he_deriv : ∀ y, HasFDerivAt e (mulVecCLM (J y)) y)
    (hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y)
    (hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y) :
    ∀ y, (J y)ᵀ * liftHess E.V S.D (cutoffScale d) (localSigma b (lawU ν)) (e y) * J y = hessRed y := by
  let L := cutoffScale d
  let σ := localSigma b (lawU ν)
  let U := subspaceBasisMat (H ⊓ euclidOrthComp K)
  let W := subspaceBasisMat K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hL1 : 1 ≤ L := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (cutoffScale_ge hd)
  have hσ_pos : ∀ j, 0 < σ j := fun j => localSigma_pos hd hb0 hu j
  obtain ⟨_, _, hf_deriv, hgrad_deriv, _, _, _, _, _, _, _⟩ :=
    liftCost_deriv_and_bounds E.V (S.D_posDef hd hν) hL1 hσ_pos
  obtain ⟨hUU, hWW, hWU, _, _, hsurj, _⟩ := subspace_orth_split hKH
  have hUW : Uᵀ * W = 0 := by
    have := congrArg Matrix.transpose hWU; simpa [Matrix.transpose_mul] using this
  have hProj_e : ∀ y, (U * Uᵀ + W * Wᵀ).mulVec (e y) = e y := fun y => by
    obtain ⟨y', w', hyw⟩ := hsurj (e y) (he_H y).1
    rw [← hyw, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hUU, Matrix.mul_one, Matrix.mul_assoc, hUW, Matrix.mul_zero, Matrix.zero_mulVec, add_zero,
      Matrix.mul_assoc, hWU, Matrix.mul_zero, Matrix.zero_mulVec, zero_add, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hProj_J : ∀ y, (U * Uᵀ + W * Wᵀ) * J y = J y := fun y => by
    have h1 : HasFDerivAt (fun z => (U * Uᵀ + W * Wᵀ).mulVec (e z))
        ((mulVecCLM (U * Uᵀ + W * Wᵀ)).comp (mulVecCLM (J y))) y :=
      (ContinuousLinearMap.hasFDerivAt (mulVecCLM (U * Uᵀ + W * Wᵀ))).comp y (he_deriv y)
    have h2 : HasFDerivAt (fun z => (U * Uᵀ + W * Wᵀ).mulVec (e z)) (mulVecCLM (J y)) y := by
      simpa only [hProj_e] using he_deriv y
    have hclm := h1.unique h2
    ext i j
    have hv := congrFun (ContinuousLinearMap.ext_iff.mp hclm (Pi.single j 1)) i
    simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply] at hv
    rw [Matrix.mulVec_mulVec] at hv
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hv
  have hUT_J : ∀ y, Uᵀ * J y = 1 := fun y => by
    have h1 : HasFDerivAt (fun z => Uᵀ.mulVec (e z)) ((mulVecCLM Uᵀ).comp (mulVecCLM (J y))) y :=
      (ContinuousLinearMap.hasFDerivAt (mulVecCLM Uᵀ)).comp y (he_deriv y)
    have h2 : HasFDerivAt (fun z => Uᵀ.mulVec (e z)) (ContinuousLinearMap.id ℝ _) y := by
      have heq : (fun z => Uᵀ.mulVec (e z)) = id := funext fun z => (he_H z).2
      rw [heq]; exact hasFDerivAt_id y
    have hclm := h1.unique h2
    ext i j
    have hv := congrFun (ContinuousLinearMap.ext_iff.mp hclm (Pi.single j 1)) i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, mulVecCLM_apply] at hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at hv
    rw [Matrix.one_apply]; exact hv
  have hJ_split : ∀ y, J y = U + W * (Wᵀ * J y) := fun y => by
    have h := (hProj_J y).symm
    rw [Matrix.add_mul, Matrix.mul_assoc, hUT_J y, Matrix.mul_one, Matrix.mul_assoc] at h
    exact h
  have hWT_B_J : ∀ y, Wᵀ * liftHess E.V S.D L σ (e y) * J y = 0 := fun y => by
    have hcomp : HasFDerivAt (fun z => Wᵀ.mulVec (liftGrad E.V S.D L σ (e z)))
        ((mulVecCLM Wᵀ).comp ((mulVecCLM (liftHess E.V S.D L σ (e y))).comp (mulVecCLM (J y)))) y :=
      (ContinuousLinearMap.hasFDerivAt (mulVecCLM Wᵀ)).comp y ((hgrad_deriv (e y)).comp y (he_deriv y))
    have hzero : HasFDerivAt (fun z => Wᵀ.mulVec (liftGrad E.V S.D L σ (e z)))
        (0 : (Fin (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ ↥K) → ℝ)) y := by
      have heq : (fun z => Wᵀ.mulVec (liftGrad E.V S.D L σ (e z))) = fun _ => 0 := funext hw_stat
      rw [heq]; exact hasFDerivAt_const _ _
    have hclm := hcomp.unique hzero
    ext i j
    have hv := congrFun (ContinuousLinearMap.ext_iff.mp hclm (Pi.single j 1)) i
    simp only [ContinuousLinearMap.comp_apply, zero_apply, Pi.zero_apply,
      mulVecCLM_apply] at hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at hv
    simpa only [Matrix.mul_assoc, Matrix.zero_apply] using hv
  have hgrad_eq : ∀ y, gradRed y = Uᵀ.mulVec (liftGrad E.V S.D L σ (e y)) := fun y => by
    have hcomp : HasFDerivAt F ((dotCLM (liftGrad E.V S.D L σ (e y))).comp (mulVecCLM (J y))) y := by
      have heq : F = fun z => liftCost E.V S.D L σ (e z) := funext hF_eq
      rw [heq]; exact (hf_deriv (e y)).comp y (he_deriv y)
    have hclm := (hF_deriv y).unique hcomp
    ext i
    have hv := ContinuousLinearMap.ext_iff.mp hclm (Pi.single i 1)
    simp only [dotCLM_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply] at hv
    rw [hJ_split y, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at hv
    have hwt0 : liftGrad E.V S.D L σ (e y) ᵥ* W = 0 := by
      simpa [Matrix.mulVec_transpose] using hw_stat y
    rw [hwt0, zero_dotProduct, add_zero] at hv
    have hu_eq : liftGrad E.V S.D L σ (e y) ᵥ* U = Uᵀ.mulVec (liftGrad E.V S.D L σ (e y)) := by
      rw [Matrix.mulVec_transpose]
    rw [hu_eq] at hv
    simpa [dotProduct_single] using hv
  have hUT_B_J : ∀ y, Uᵀ * liftHess E.V S.D L σ (e y) * J y = hessRed y := fun y => by
    have hcomp : HasFDerivAt gradRed
        ((mulVecCLM Uᵀ).comp ((mulVecCLM (liftHess E.V S.D L σ (e y))).comp (mulVecCLM (J y)))) y := by
      have heq : gradRed = fun z => Uᵀ.mulVec (liftGrad E.V S.D L σ (e z)) := funext hgrad_eq
      rw [heq]
      exact (ContinuousLinearMap.hasFDerivAt (mulVecCLM Uᵀ)).comp y ((hgrad_deriv (e y)).comp y (he_deriv y))
    have hclm := hcomp.unique (hgradRed_deriv y)
    ext i j
    have hv := congrFun (ContinuousLinearMap.ext_iff.mp hclm (Pi.single j 1)) i
    simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply] at hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hv
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_assoc] using hv
  intro y
  have hJT : (J y)ᵀ = Uᵀ + (Wᵀ * J y)ᵀ * Wᵀ := by
    conv_lhs => rw [hJ_split y]
    rw [Matrix.transpose_add, Matrix.transpose_mul]
  rw [hJT, Matrix.add_mul, Matrix.add_mul, hUT_B_J y, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᵀ (liftHess E.V S.D L σ (e y)) (J y), hWT_B_J y, Matrix.mul_zero, add_zero]

/-- Helper 4 for `local_walk_sign_pos_rank`: Part (1) endpoint signing via the 3-copy walk. -/
private theorem local_walk_sign_pos_rank_end {d m N P : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ))
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hs_le : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ))
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (hℓ_le : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let σ := localSigma b (lawU ν)
    ∃ (ε : Fin N → ℝ) (e_rep : Fin m → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      e_rep ∈ H ∧
      e_rep - (∑ i : Fin N, ε i • v i) ∈ K ∧
      Real.sqrt (dotProduct e_rep (E.Λ.mulVec e_rep)) ≤ (10 : ℝ) ^ (15 : ℕ) * Real.sqrt (s : ℝ) ∧
      (∀ j : Fin d, |E.V.mulVec e_rep j| ≤ (6 * (10 : ℝ) ^ (12 : ℕ)) * σ j) ∧
      (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e_rep)| ≤
          (10 : ℝ) ^ (50 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
      (∀ p : Fin P, |∑ i : Fin N, ε i * a p i| ≤ (24 * (10 : ℝ) ^ (12 : ℕ)) * ((p.1 + 1 : ℝ)) ^ 2) := by
  intro s σ
  let U := subspaceBasisMat (H ⊓ euclidOrthComp K)
  let L : ℝ := cutoffScale d
  let R₀ : ℝ := (10 : ℝ) ^ (12 : ℕ)
  let γ : ℝ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hs_posR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [(extGamma_mono_subspace hd E hKH hu).1]
  obtain ⟨_, _, hL6_small, hcap_union, hcurv_union, _, _, _⟩ :=
    large_d_scale_bounds hd hN hd_large hb_lo hb1 hℓ_le
  obtain ⟨S⟩ := exists_localSetup hd E H b hν
  obtain ⟨e, F, J, gradRed, hessRed, m₀, M₀, hm₀, hM₀, he_H, hF_eq, hF_min, _, _, hw_stat,
      he_deriv, hF_deriv, hgradRed_deriv, hhessRed_cont, hhessRed_herm, hhessRed_bounds,
      _, hdecay, hZ_pos, _, hmean_F, _, _, _, hcost2, _, hweak⟩ :=
    stationary_lift_bounds hd E hKH hb0 hb1 hν S
  have hJT_B_J := JT_liftHess_J_eq_hessRed hd E hKH hb0 hν S he_H hF_eq hw_stat he_deriv hF_deriv hgradRed_deriv
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  obtain ⟨hF_nn, hΛ_le_2F, hF_int, _, hW_sq_int, hW_sq_mean⟩ :=
    local_walk_F_Wsq_int hd E hν S hm₀ hM₀ hF_eq hF_min he_cont hF_deriv
      hgradRed_deriv hhessRed_cont hhessRed_bounds hdecay hweak
  let yOf : (Fin (s + P) → ℝ) → (Fin s → ℝ) := fun x i => x (Fin.castAdd P i)
  let gOf : (Fin (s + P) → ℝ) → (Fin P → ℝ) := fun x p => x (Fin.natAdd s p)
  let ρF : (Fin s → ℝ) → ℝ := fun y => Real.exp (-F y)
  let ρG : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
  let ρ : (Fin (s + P) → ℝ) → ℝ := fun x => ρF (yOf x) * ∏ p : Fin P, ρG (gOf x p)
  let δy : Fin N → (Fin s → ℝ) := fun t => (R₀⁻¹ : ℝ) • Uᵀ.mulVec (v t)
  let δg : Fin N → (Fin P → ℝ) := fun t p => a p t / (R₀ * ((p.1 + 1 : ℝ)))
  let δx : Fin N → (Fin (s + P) → ℝ) := fun t => Fin.append (δy t) (δg t)
  have hδx_y : ∀ t, yOf (δx t) = δy t := fun t => by ext i; dsimp only [yOf, δx]; exact Fin.append_left _ _ i
  have hδx_g : ∀ t, gOf (δx t) = δg t := fun t => by ext p; dsimp only [gOf, δx]; exact Fin.append_right _ _ p
  have hG1_int : Integrable ρG := by
    simpa [ρG, div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG1_pos : 0 < ∫ t : ℝ, ρG t :=
    integral_pos_of_integrable_nonneg_nonzero (by dsimp only [ρG]; fun_prop) hG1_int
      (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hρ_pos : ∀ x, 0 < ρ x := fun x => mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)
  have hmeas_yOf : Measurable yOf := Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd P i)
  have hρ_meas : Measurable ρ :=
    (Real.continuous_exp.measurable.comp (hF_cont.measurable.comp hmeas_yOf).neg).mul
      (Finset.measurable_prod _ fun p _ =>
        Real.continuous_exp.measurable.comp ((((measurable_pi_apply (Fin.natAdd s p)).pow_const 2).neg).div_const 2))
  obtain ⟨hρ_int, hZ_tot_eq⟩ := integral_fin_add_prod (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int)
  let ZG : ℝ := ∏ _p : Fin P, ∫ t : ℝ, ρG t
  let Z_tot : ℝ := ∫ x : Fin (s + P) → ℝ, ρ x
  have hZG_pos : 0 < ZG := Finset.prod_pos fun _ _ => hG1_pos
  have hZ_tot_pos : 0 < Z_tot := by dsimp only [Z_tot]; rw [hZ_tot_eq]; exact mul_pos hZ_pos hZG_pos
  obtain ⟨FailStep, hFail_meas, hFail_int, hGood_of_not_fail⟩ :=
    local_walk_curv_and_step hd E hKH hb0 hb1 hs_le hν S hL6_small hvH hv_norm ha hm₀ hM₀
      he_H hF_eq hF_min he_deriv hF_deriv hgradRed_deriv hhessRed_cont hhessRed_herm hhessRed_bounds
      hJT_B_J hdecay hcost2
  let D₀ : ℝ := (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ)
  have hD₀_pos : 0 < D₀ := by
    dsimp only [D₀]; have h1 : 0 < b⁻¹ * (s : ℝ) := mul_pos (inv_pos.mpr hb0) (by linarith only [hs_posR])
    have h2 : 0 ≤ b ^ 8 * γ := mul_nonneg (by positivity) hγ_nn; positivity
  let W_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  have hW_sq_cont : Continuous W_sq := continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).pow 2)).div_const _
  have hW_sq_nn : ∀ y, 0 ≤ W_sq y := fun y => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) (sq_nonneg _)) hd_pos.le
  let SCap_y : Set (Fin s → ℝ) := {y | ∃ j : Fin d, σ j ≤ |E.V.mulVec (e y) j|}
  have hSCap_y_meas : MeasurableSet SCap_y := by
    have hSeq : SCap_y = ⋃ j : Fin d, {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|} := by ext y; simp [SCap_y]
    rw [hSeq]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs.measurable)
  have hSCap_y_int : ∫ y in SCap_y, ρF y ≤ (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by
    have hSeq : SCap_y = ⋃ j ∈ (Finset.univ : Finset (Fin d)), {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|} := by
      ext y; simp [SCap_y]
    rw [hSeq]
    have h1 := setIntegral_biUnion_le_sum (s := (Finset.univ : Finset (Fin d)))
      (A := fun j => {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|}) (f := ρF)
      (fun j _ => measurableSet_le measurable_const
        (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs.measurable))
      (fun y => (Real.exp_pos _).le) (fun _ _ => hZ_int.integrableOn)
    calc ∫ y in ⋃ j ∈ Finset.univ, {y | σ j ≤ |E.V.mulVec (e y) j|}, ρF y
        ≤ ∑ j : Fin d, ∫ y in {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|}, ρF y := h1
      _ ≤ ∑ _j : Fin d, (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := Finset.sum_le_sum fun j _ =>
          (box_sum_exp_moment hd E hKH hb0 hb1 hν S hF_eq hF_min he_H he_cont hdecay j).2.2
      _ = (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by simp [mul_assoc]
  let SF_end_y : Set (Fin s → ℝ) := {y | 400 * (s : ℝ) < F y}
  let SW_end_y : Set (Fin s → ℝ) := {y | 100 * D₀ < W_sq y}
  let Sg_end : Set (Fin (s + P) → ℝ) := {x | ∃ p : Fin P, 4 * ((p.1 + 1 : ℝ)) ≤ |gOf x p|}
  have hSF_end_meas : MeasurableSet SF_end_y := isOpen_lt continuous_const hF_cont |>.measurableSet
  have hSW_end_meas : MeasurableSet SW_end_y := isOpen_lt continuous_const hW_sq_cont |>.measurableSet
  have hSF_end_int : ∫ y in SF_end_y, ρF y ≤ (1 / 200 : ℝ) * Z := by
    have hmarkov : (400 * (s : ℝ)) * ∫ y in SF_end_y, ρF y ≤ ∫ y : Fin s → ℝ, F y * Real.exp (-F y) := by
      calc (400 * (s : ℝ)) * ∫ y in SF_end_y, ρF y
          = ∫ y in SF_end_y, (400 * (s : ℝ)) * ρF y := (integral_const_mul _ _).symm
        _ ≤ ∫ y in SF_end_y, F y * Real.exp (-F y) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn hF_int.integrableOn hSF_end_meas
              fun y hy => mul_le_mul_of_nonneg_right (le_of_lt hy) (Real.exp_pos _).le
        _ ≤ ∫ y : Fin s → ℝ, F y * Real.exp (-F y) :=
            setIntegral_le_integral hF_int (Eventually.of_forall fun y => mul_nonneg (hF_nn y) (Real.exp_pos _).le)
    have hlog2 : Real.log 2 ≤ 1 := by
      have hlg := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hlg]
    have h1 : (400 * (s : ℝ)) * ∫ y in SF_end_y, ρF y ≤ (2 * (s : ℝ)) * Z :=
      (hmarkov.trans hmean_F).trans (mul_le_mul_of_nonneg_right
        (by have hm := mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg (α := ℝ) s); linarith only [hm]) hZ_pos.le)
    have h2 : ∫ y in SF_end_y, ρF y ≤ ((2 * (s : ℝ)) * Z) / (400 * (s : ℝ)) :=
      (le_div_iff₀' (by positivity : 0 < 400 * (s : ℝ))).mpr h1
    refine h2.trans_eq ?_; have hsne : (s : ℝ) ≠ 0 := by linarith only [hs_posR]
    field_simp; ring
  have hSW_end_int : ∫ y in SW_end_y, ρF y ≤ (1 / 100 : ℝ) * Z := by
    have hmarkov : (100 * D₀) * ∫ y in SW_end_y, ρF y ≤ ∫ y : Fin s → ℝ, W_sq y * Real.exp (-F y) := by
      calc (100 * D₀) * ∫ y in SW_end_y, ρF y
          = ∫ y in SW_end_y, (100 * D₀) * ρF y := (integral_const_mul _ _).symm
        _ ≤ ∫ y in SW_end_y, W_sq y * Real.exp (-F y) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn hW_sq_int.integrableOn hSW_end_meas
              fun y hy => mul_le_mul_of_nonneg_right (le_of_lt hy) (Real.exp_pos _).le
        _ ≤ ∫ y : Fin s → ℝ, W_sq y * Real.exp (-F y) :=
            setIntegral_le_integral hW_sq_int (Eventually.of_forall fun y => mul_nonneg (hW_sq_nn y) (Real.exp_pos _).le)
    have h2 : ∫ y in SW_end_y, ρF y ≤ (D₀ * Z) / (100 * D₀) :=
      (le_div_iff₀' (by positivity : 0 < 100 * D₀)).mpr (hmarkov.trans hW_sq_mean)
    refine h2.trans_eq ?_; have hDne : D₀ ≠ 0 := hD₀_pos.ne'; field_simp
  obtain ⟨hSg_end_meas, hSg_end_int⟩ :=
    setIntegral_fin_add_right_gauss_tail (P := P) (fun _ => Real.exp_pos _) hZ_int hZ_pos (c := 4) (by norm_num)
  let S_end : Set (Fin (s + P) → ℝ) :=
    ({x | yOf x ∈ SCap_y} ∪ {x | yOf x ∈ SF_end_y}) ∪ ({x | yOf x ∈ SW_end_y} ∪ Sg_end)
  have hCap_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SCap_y} := hSCap_y_meas.preimage hmeas_yOf
  have hF_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SF_end_y} := hSF_end_meas.preimage hmeas_yOf
  have hW_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SW_end_y} := hSW_end_meas.preimage hmeas_yOf
  have hSend_meas : MeasurableSet S_end := ((hCap_x_m.union hF_x_m).union (hW_x_m.union hSg_end_meas))
  have hSend_int : ∫ x in S_end, ρ x ≤
      ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + 1 / 200 + 1 / 100 + 4 * Real.exp (-8)) * Z_tot := by
    have hu1 := setIntegral_union_le_of_nonneg (hCap_x_m.union hF_x_m) (hW_x_m.union hSg_end_meas)
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have hu2 := setIntegral_union_le_of_nonneg hCap_x_m hF_x_m
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have hu3 := setIntegral_union_le_of_nonneg hW_x_m hSg_end_meas
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have h1 : ∫ x in {x | yOf x ∈ SCap_y}, ρ x ≤ (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSCap_y_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSCap_y_int hZG_pos.le).trans_eq (by ring)
    have h2 : ∫ x in {x | yOf x ∈ SF_end_y}, ρ x ≤ (1 / 200 : ℝ) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSF_end_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSF_end_int hZG_pos.le).trans_eq (by ring)
    have h3 : ∫ x in {x | yOf x ∈ SW_end_y}, ρ x ≤ (1 / 100 : ℝ) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSW_end_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSW_end_int hZG_pos.le).trans_eq (by ring)
    have h4 : ∫ x in Sg_end, ρ x ≤ (4 * Real.exp (-8)) * Z_tot := by
      simpa only [show -(4 ^ 2 / 2 : ℝ) = -8 by norm_num] using hSg_end_int
    dsimp only [S_end]; linarith only [hu1, hu2, hu3, h1, h2, h3, h4]
  let Bad_end : Fin (N + 1) → Set (Fin (s + P) → ℝ) := fun k =>
    if k = 0 ∨ k = Fin.last N then S_end else ∅
  have hBad_end_meas : ∀ k, MeasurableSet (Bad_end k) := fun k => by
    dsimp only [Bad_end]; split_ifs; exact hSend_meas; exact MeasurableSet.empty
  have hunion_end : 3 * (∑ k : Fin (N + 1), ∫ x in Bad_end k, ρ x) +
      3 * (∑ _t : Fin N, ∫ x in FailStep, ρ x) < Z_tot := by
    have hsum_bad : ∑ k : Fin (N + 1), ∫ x in Bad_end k, ρ x ≤ 2 * ∫ x in S_end, ρ x := by
      have hnn : 0 ≤ ∫ x in S_end, ρ x := setIntegral_nonneg hSend_meas fun x _ => (hρ_pos x).le
      have hsub : ∑ k : Fin (N + 1), ∫ x in Bad_end k, ρ x ≤
          ∑ k : Fin (N + 1), ((if k = 0 then ∫ x in S_end, ρ x else 0) +
            (if k = Fin.last N then ∫ x in S_end, ρ x else 0)) :=
        Finset.sum_le_sum fun k _ => by
          dsimp only [Bad_end]
          by_cases h0 : k = 0 <;> by_cases hL : k = Fin.last N
          · rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_left hL]; linarith only [hnn]
          · rw [ite_eq_left (Or.inl h0), ite_eq_left h0, ite_eq_right hL, add_zero]
          · rw [ite_eq_left (Or.inr hL), ite_eq_right h0, ite_eq_left hL, zero_add]
          · rw [ite_eq_right (not_or.mpr ⟨h0, hL⟩), ite_eq_right h0, ite_eq_right hL, add_zero]
            simp [Measure.restrict_empty]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsub
      simp only [Finset.mem_univ, ↓reduceIte] at hsub; linarith only [hsub]
    have hcap_le : 6 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) ≤ 1 / 100 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith only [hN1]
      have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 3 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))))
      have hL : 2 * (3 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)))) =
          6 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) := by ring
      have hR : ((N : ℝ) + 1) * (3 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)))) =
          3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) := by ring
      linarith only [hmul, hL, hR, hcap_union]
    have hexp8 : Real.exp (-8) ≤ 1 / 256 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have he8 : (256 : ℝ) ≤ Real.exp 8 := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 8
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith only [hpow]
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he8
    have hfail_sum : 3 * (∑ _t : Fin N, ∫ x in FailStep, ρ x) ≤ (1 / 100 : ℝ) * Z_tot := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : 3 * ((N : ℝ) * ∫ x in FailStep, ρ x) ≤ (3 * ((N : ℝ) + 1) * Real.exp (-10 * L)) * Z_tot := by
        calc 3 * ((N : ℝ) * ∫ x in FailStep, ρ x)
            ≤ 3 * ((N : ℝ) * (Real.exp (-10 * L) * Z_tot)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFail_int (Nat.cast_nonneg _)) (by norm_num)
          _ = (3 * (N : ℝ) * Real.exp (-10 * L)) * Z_tot := by ring
          _ ≤ (3 * ((N : ℝ) + 1) * Real.exp (-10 * L)) * Z_tot :=
              mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-10 * L)]) hZ_tot_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hcurv_union hZ_tot_pos.le)
    have hbad_tot : 3 * (∑ k : Fin (N + 1), ∫ x in Bad_end k, ρ x) ≤ (1 / 2 : ℝ) * Z_tot := by
      have h1 : 6 * ∫ x in S_end, ρ x ≤
          (6 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) + 6 / 200 + 6 / 100 + 24 * Real.exp (-8)) * Z_tot := by
        have hm := mul_le_mul_of_nonneg_left hSend_int (by norm_num : (0 : ℝ) ≤ 6)
        have hrew : 6 * (((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + 1 / 200 + 1 / 100 + 4 * Real.exp (-8)) * Z_tot) =
            (6 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) + 6 / 200 + 6 / 100 + 24 * Real.exp (-8)) * Z_tot := by ring
        linarith only [hm, hrew]
      have hcoef : 6 * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) + 6 / 200 + 6 / 100 + 24 * Real.exp (-8) ≤ 1 / 2 := by
        linarith only [hcap_le, hexp8]
      linarith only [hsum_bad, h1, mul_le_mul_of_nonneg_right hcoef hZ_tot_pos.le]
    linarith only [hbad_tot, hfail_sum, hZ_tot_pos]
  obtain ⟨x, ε, hε, hAvoid, hPref⟩ := stationary_three_copy_walk hρ_pos hρ_meas hρ_int δx
    Bad_end hBad_end_meas (fun _ => FailStep) (fun _ => hFail_meas) hGood_of_not_fail hunion_end
  let e_rep : Fin m → ℝ := R₀ • ∑ c : Fin 3, (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c)))
  have hflt : Finset.univ.filter (fun i : Fin N => i.1 < (Fin.last N).1) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.2
  have he_rep_H : e_rep ∈ H := H.smul_mem _ (H.sum_mem fun c _ => H.sub_mem (he_H _).1 (he_H _).1)
  have he_rep_K : e_rep - (∑ i : Fin N, ε i • v i) ∈ K := by
    have hsum_v_H : (∑ i : Fin N, ε i • v i) ∈ H := H.sum_mem fun i _ => H.smul_mem _ (hvH i)
    refine mem_K_of_UT_mulVec_eq_zero hKH (H.sub_mem he_rep_H hsum_v_H) ?_
    rw [Matrix.mulVec_sub, sub_eq_zero]; dsimp only [e_rep]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hL : ∑ c : Fin 3, Uᵀ.mulVec (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))) =
        ∑ c : Fin 3, (yOf (x (Fin.last N) c) - yOf (x 0 c)) :=
      Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_sub, (he_H _).2, (he_H _).2]
    rw [hL]
    have hPref_y : ∑ t : Fin N, ε t • δy t = ∑ c : Fin 3, (yOf (x (Fin.last N) c) - yOf (x 0 c)) := by
      ext i
      have hi := congrFun (hPref (Fin.last N)) (Fin.castAdd P i)
      rw [hflt] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
      simpa only [yOf, ← hδx_y] using hi
    rw [← hPref_y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [δy]; rw [Matrix.mulVec_smul, smul_smul, smul_smul]; congr 1; field_simp [hR₀_pos.ne']
  have hrow_N : ∀ p : Fin P, ∑ i : Fin N, ε i * a p i =
      (R₀ * ((p.1 + 1 : ℝ))) * ∑ c : Fin 3, (gOf (x (Fin.last N) c) p - gOf (x 0 c) p) := fun p => by
    have hp := congrFun (hPref (Fin.last N)) (Fin.natAdd s p)
    rw [hflt] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hp
    have hPref_g : ∑ t : Fin N, ε t * δg t p = ∑ c : Fin 3, (gOf (x (Fin.last N) c) p - gOf (x 0 c) p) := by
      simpa only [gOf, ← hδx_g] using hp
    rw [← hPref_g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [δg]; have hne : R₀ * ((p.1 + 1 : ℝ)) ≠ 0 := by positivity
    field_simp
  have hgood_pt : ∀ (k : Fin (N + 1)), (k = 0 ∨ k = Fin.last N) → ∀ c : Fin 3,
      (∀ j : Fin d, |E.V.mulVec (e (yOf (x k c))) j| ≤ σ j) ∧
      F (yOf (x k c)) ≤ 400 * (s : ℝ) ∧
      W_sq (yOf (x k c)) ≤ 100 * D₀ ∧
      (∀ p : Fin P, |gOf (x k c) p| ≤ 4 * ((p.1 + 1 : ℝ))) := fun k hk c => by
    have hav := hAvoid k c
    dsimp only [Bad_end] at hav; rw [ite_eq_left hk] at hav
    refine ⟨fun j => le_of_not_ge fun h => hav (Or.inl (Or.inl ⟨j, h⟩)),
      le_of_not_gt fun h => hav (Or.inl (Or.inr h)),
      le_of_not_gt fun h => hav (Or.inr (Or.inl h)),
      fun p => le_of_not_ge fun h => hav (Or.inr (Or.inr ⟨p, h⟩))⟩
  have hΛ_bd : Real.sqrt (dotProduct e_rep (E.Λ.mulVec e_rep)) ≤ (10 : ℝ) ^ (15 : ℕ) * Real.sqrt (s : ℝ) := by
    have hsq : dotProduct e_rep (E.Λ.mulVec e_rep) ≤ ((10 : ℝ) ^ (15 : ℕ) * Real.sqrt (s : ℝ)) ^ 2 := by
      dsimp only [e_rep]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h6 := psd_sum_fin3_sub_le E.hΛ (fun c => e (yOf (x (Fin.last N) c))) (fun c => e (yOf (x 0 c)))
      have hsum_le : ∑ c : Fin 3, (dotProduct (e (yOf (x (Fin.last N) c))) (E.Λ.mulVec (e (yOf (x (Fin.last N) c)))) +
          dotProduct (e (yOf (x 0 c))) (E.Λ.mulVec (e (yOf (x 0 c))))) ≤ 3 * (1600 * (s : ℝ)) := by
        calc ∑ c : Fin 3, _ ≤ ∑ _c : Fin 3, (1600 * (s : ℝ)) := Finset.sum_le_sum fun c _ => by
              linarith only [hΛ_le_2F (yOf (x (Fin.last N) c)), hΛ_le_2F (yOf (x 0 c)),
                (hgood_pt (Fin.last N) (Or.inr rfl) c).2.1, (hgood_pt 0 (Or.inl rfl) c).2.1]
          _ = 3 * (1600 * (s : ℝ)) := by simp
      have h1 : R₀ * (R₀ * dotProduct (∑ c : Fin 3, (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))))
          (E.Λ.mulVec (∑ c : Fin 3, (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c)))))) ≤
          R₀ ^ 2 * (6 * (3 * (1600 * (s : ℝ)))) := by
        rw [← mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) (sq_nonneg R₀)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
      have hcoef : ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * 1600)) ≤ ((10 : ℝ) ^ (15 : ℕ)) ^ 2 := by norm_num
      refine h1.trans ?_
      dsimp only [R₀]
      calc ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * (1600 * (s : ℝ))))
          = (((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * 1600))) * (s : ℝ) := by ring
        _ ≤ ((10 : ℝ) ^ (15 : ℕ)) ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hcap_bd : ∀ j : Fin d, |E.V.mulVec e_rep j| ≤ (6 * R₀) * σ j := fun j => by
    dsimp only [e_rep]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR₀_pos, Matrix.mulVec_sum, Finset.sum_apply]
    have hsum : |∑ c : Fin 3, E.V.mulVec (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))) j| ≤ 6 * σ j := by
      calc |∑ c : Fin 3, E.V.mulVec (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))) j|
          ≤ ∑ c : Fin 3, |E.V.mulVec (e (yOf (x (Fin.last N) c))) j - E.V.mulVec (e (yOf (x 0 c))) j| := by
            simpa only [Matrix.mulVec_sub, Pi.sub_apply] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 3, (|E.V.mulVec (e (yOf (x (Fin.last N) c))) j| + |E.V.mulVec (e (yOf (x 0 c))) j|) :=
            Finset.sum_le_sum fun c _ => abs_sub _ _
        _ ≤ ∑ _c : Fin 3, (2 * σ j) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt (Fin.last N) (Or.inr rfl) c).1 j, (hgood_pt 0 (Or.inl rfl) c).1 j]
        _ = 6 * σ j := by simp; ring
    calc R₀ * |∑ c : Fin 3, E.V.mulVec (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))) j|
        ≤ R₀ * (6 * σ j) := mul_le_mul_of_nonneg_left hsum hR₀_pos.le
      _ = (6 * R₀) * σ j := by ring
  have hweak_bd : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec e_rep j) ^ 2 / (d : ℝ) ≤
      ((10 : ℝ) ^ (36 : ℕ)) ^ 2 * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by
    have hterm : ∀ j : Fin d, (E.V.mulVec e_rep j) ^ 2 ≤
        6 * R₀ ^ 2 * ∑ c : Fin 3, ((E.V.mulVec (e (yOf (x (Fin.last N) c))) j) ^ 2 +
          (E.V.mulVec (e (yOf (x 0 c))) j) ^ 2) := fun j => by
      dsimp only [e_rep]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.mulVec_sum, Finset.sum_apply]
      have heq : ∑ c : Fin 3, E.V.mulVec (e (yOf (x (Fin.last N) c)) - e (yOf (x 0 c))) j =
          ∑ c : Fin 3, (E.V.mulVec (e (yOf (x (Fin.last N) c))) j - E.V.mulVec (e (yOf (x 0 c))) j) :=
        Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_sub, Pi.sub_apply]
      rw [heq]
      have hsq := sq_sum_fin3_sub_le (fun c => E.V.mulVec (e (yOf (x (Fin.last N) c))) j)
        (fun c => E.V.mulVec (e (yOf (x 0 c))) j)
      linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg R₀)]
    have h1 : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec e_rep j) ^ 2 / (d : ℝ) ≤
        6 * R₀ ^ 2 * ∑ c : Fin 3, (W_sq (yOf (x (Fin.last N) c)) + W_sq (yOf (x 0 c))) := by
      calc ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec e_rep j) ^ 2 / (d : ℝ)
          ≤ ∑ j : Fin d, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) *
              (6 * R₀ ^ 2 * ∑ c : Fin 3, ((E.V.mulVec (e (yOf (x (Fin.last N) c))) j) ^ 2 +
                (E.V.mulVec (e (yOf (x 0 c))) j) ^ 2)) := Finset.sum_le_sum fun j _ => by
            have hwt_nn : 0 ≤ lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ) :=
              div_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) hd_pos.le
            have htm := mul_le_mul_of_nonneg_left (hterm j) hwt_nn
            linarith only [htm, show lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec e_rep j) ^ 2 / (d : ℝ) =
              (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * (E.V.mulVec e_rep j) ^ 2 by ring]
        _ = 6 * R₀ ^ 2 * ∑ c : Fin 3, (W_sq (yOf (x (Fin.last N) c)) + W_sq (yOf (x 0 c))) := by
            dsimp only [W_sq]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hsumW : ∑ c : Fin 3, (W_sq (yOf (x (Fin.last N) c)) + W_sq (yOf (x 0 c))) ≤ 600 * D₀ := by
      calc ∑ c : Fin 3, _ ≤ ∑ _c : Fin 3, (200 * D₀) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt (Fin.last N) (Or.inr rfl) c).2.2.1, (hgood_pt 0 (Or.inl rfl) c).2.2.1]
        _ = 600 * D₀ := by simp; ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsumW (by positivity))
    dsimp only [R₀, D₀] at h2 ⊢
    have hcoef : 6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (600 * (10 : ℝ) ^ (42 : ℕ)) ≤ ((10 : ℝ) ^ (36 : ℕ)) ^ 2 := by norm_num
    have hnn : 0 ≤ b⁻¹ * (s : ℝ) + b ^ 8 * γ := by positivity
    exact h2.trans (by
      calc 6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (600 * ((10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ)))
          = (6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (600 * (10 : ℝ) ^ (42 : ℕ))) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by ring
        _ ≤ ((10 : ℝ) ^ (36 : ℕ)) ^ 2 * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := mul_le_mul_of_nonneg_right hcoef hnn)
  refine ⟨ε, e_rep, hε, he_rep_H, he_rep_K, hΛ_bd, hcap_bd, fun {μ} hμ => ?_, fun p => ?_⟩
  · have hpair := mean_pairing_le_costCb hd E hKH hb0 hb1 hν hμ
      (Ccap := 6 * R₀) (C_D := (10 : ℝ) ^ (36 : ℕ)) (by positivity) (by positivity) hcap_bd hweak_bd
    have hcoef : 6 * (10 : ℝ) ^ (36 : ℕ) + 2000 * (6 * R₀) ≤ (10 : ℝ) ^ (50 : ℕ) := by dsimp only [R₀]; norm_num
    have hcb_nn : 0 ≤ costCb E b H K ν μ := costCb_nonneg hd E hb0 hKH hν hμ
    exact hpair.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hcb_nn) (Real.sqrt_nonneg _))
  · rw [hrow_N p, abs_mul, abs_of_pos (by positivity : 0 < R₀ * ((p.1 + 1 : ℝ)))]
    have hsum_g : |∑ c : Fin 3, (gOf (x (Fin.last N) c) p - gOf (x 0 c) p)| ≤ 24 * ((p.1 + 1 : ℝ)) := by
      calc |∑ c : Fin 3, (gOf (x (Fin.last N) c) p - gOf (x 0 c) p)|
          ≤ ∑ c : Fin 3, |gOf (x (Fin.last N) c) p - gOf (x 0 c) p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 3, (|gOf (x (Fin.last N) c) p| + |gOf (x 0 c) p|) := Finset.sum_le_sum fun c _ => abs_sub _ _
        _ ≤ ∑ _c : Fin 3, (8 * ((p.1 + 1 : ℝ))) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt (Fin.last N) (Or.inr rfl) c).2.2.2 p, (hgood_pt 0 (Or.inl rfl) c).2.2.2 p]
        _ = 24 * ((p.1 + 1 : ℝ)) := by simp; ring
    calc R₀ * ((p.1 + 1 : ℝ)) * |∑ c : Fin 3, (gOf (x (Fin.last N) c) p - gOf (x 0 c) p)|
        ≤ R₀ * ((p.1 + 1 : ℝ)) * (24 * ((p.1 + 1 : ℝ))) := mul_le_mul_of_nonneg_left hsum_g (by positivity)
      _ = (24 * R₀) * ((p.1 + 1 : ℝ)) ^ 2 := by ring

/-- Helper 5 for `local_walk_sign_pos_rank`: Part (2) simultaneous-prefix signing via the 3-copy walk. -/
private theorem local_walk_sign_pos_rank_pref {d m N P : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ))
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hs_le : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ))
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (hℓ_le : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1)
    (hℓ_s : (localEll N : ℝ) ≤ 2000 * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ^ (1 / 12 : ℝ)) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let σ := localSigma b (lawU ν)
    ∃ (ε : Fin N → ℝ) (e_rep : Fin (N + 1) → (Fin m → ℝ)),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k : Fin (N + 1),
        e_rep k ∈ H ∧
        e_rep k - (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i • v i) ∈ K ∧
        Real.sqrt (dotProduct (e_rep k) (E.Λ.mulVec (e_rep k))) ≤ (10 : ℝ) ^ (16 : ℕ) * Real.sqrt (s : ℝ) ∧
        (∀ j : Fin d, |E.V.mulVec (e_rep k) j| ≤ (6 * (10 : ℝ) ^ (12 : ℕ)) * σ j) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e_rep k))| ≤
            (10 : ℝ) ^ (50 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
        (∀ p : Fin P, |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i * a p i| ≤
          (24 * (10 : ℝ) ^ (12 : ℕ)) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) := by
  intro s σ
  let U := subspaceBasisMat (H ⊓ euclidOrthComp K)
  let L : ℝ := cutoffScale d
  let ℓ : ℕ := localEll N
  let R₀ : ℝ := (10 : ℝ) ^ (12 : ℕ)
  let γ : ℝ := extGamma E H (lawU ν) - extGamma E K (lawU ν)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hs_posR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hℓ2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast localEll_ge_two hN
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith only [(extGamma_mono_subspace hd E hKH hu).1]
  obtain ⟨_, _, hL6_small, hcap_union, hcurv_union, hgauss_union, hF_union, hWhi_union⟩ :=
    large_d_scale_bounds hd hN hd_large hb_lo hb1 hℓ_le
  obtain ⟨S⟩ := exists_localSetup hd E H b hν
  obtain ⟨e, F, J, gradRed, hessRed, m₀, M₀, hm₀, hM₀, he_H, hF_eq, hF_min, _, _, hw_stat,
      he_deriv, hF_deriv, hgradRed_deriv, hhessRed_cont, hhessRed_herm, hhessRed_bounds,
      _, hdecay, hZ_pos, hexp_half, _, _, _, hcost1, hcost2, hcost3, hweak⟩ :=
    stationary_lift_bounds hd E hKH hb0 hb1 hν S
  have hJT_B_J := JT_liftHess_J_eq_hessRed hd E hKH hb0 hν S he_H hF_eq hw_stat he_deriv hF_deriv hgradRed_deriv
  let Z : ℝ := ∫ y : Fin s → ℝ, Real.exp (-F y)
  have hZ_int : Integrable (fun y : Fin s → ℝ => Real.exp (-F y)) := hasGaussianDecay_integrable hdecay
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  obtain ⟨_, hΛ_le_2F, _, hz_sq_int, hW_sq_int, hW_sq_mean⟩ :=
    local_walk_F_Wsq_int hd E hν S hm₀ hM₀ hF_eq hF_min he_cont hF_deriv
      hgradRed_deriv hhessRed_cont hhessRed_bounds hdecay hweak
  let yOf : (Fin (s + P) → ℝ) → (Fin s → ℝ) := fun x i => x (Fin.castAdd P i)
  let gOf : (Fin (s + P) → ℝ) → (Fin P → ℝ) := fun x p => x (Fin.natAdd s p)
  let ρF : (Fin s → ℝ) → ℝ := fun y => Real.exp (-F y)
  let ρG : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
  let ρ : (Fin (s + P) → ℝ) → ℝ := fun x => ρF (yOf x) * ∏ p : Fin P, ρG (gOf x p)
  let δy : Fin N → (Fin s → ℝ) := fun t => (R₀⁻¹ : ℝ) • Uᵀ.mulVec (v t)
  let δg : Fin N → (Fin P → ℝ) := fun t p => a p t / (R₀ * ((p.1 + 1 : ℝ)))
  let δx : Fin N → (Fin (s + P) → ℝ) := fun t => Fin.append (δy t) (δg t)
  have hδx_y : ∀ t, yOf (δx t) = δy t := fun t => by ext i; dsimp only [yOf, δx]; exact Fin.append_left _ _ i
  have hδx_g : ∀ t, gOf (δx t) = δg t := fun t => by ext p; dsimp only [gOf, δx]; exact Fin.append_right _ _ p
  have hG1_int : Integrable ρG := by
    simpa [ρG, div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hG1_pos : 0 < ∫ t : ℝ, ρG t :=
    integral_pos_of_integrable_nonneg_nonzero (by dsimp only [ρG]; fun_prop) hG1_int
      (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  have hρ_pos : ∀ x, 0 < ρ x := fun x => mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)
  have hmeas_yOf : Measurable yOf := Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd P i)
  have hρ_meas : Measurable ρ :=
    (Real.continuous_exp.measurable.comp (hF_cont.measurable.comp hmeas_yOf).neg).mul
      (Finset.measurable_prod _ fun p _ =>
        Real.continuous_exp.measurable.comp ((((measurable_pi_apply (Fin.natAdd s p)).pow_const 2).neg).div_const 2))
  obtain ⟨hρ_int, hZ_tot_eq⟩ := integral_fin_add_prod (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int)
  let ZG : ℝ := ∏ _p : Fin P, ∫ t : ℝ, ρG t
  let Z_tot : ℝ := ∫ x : Fin (s + P) → ℝ, ρ x
  have hZG_pos : 0 < ZG := Finset.prod_pos fun _ _ => hG1_pos
  have hZ_tot_pos : 0 < Z_tot := by dsimp only [Z_tot]; rw [hZ_tot_eq]; exact mul_pos hZ_pos hZG_pos
  obtain ⟨FailStep, hFail_meas, hFail_int, hGood_of_not_fail⟩ :=
    local_walk_curv_and_step hd E hKH hb0 hb1 hs_le hν S hL6_small hvH hv_norm ha hm₀ hM₀
      he_H hF_eq hF_min he_deriv hF_deriv hgradRed_deriv hhessRed_cont hhessRed_herm hhessRed_bounds
      hJT_B_J hdecay hcost2
  let D₀ : ℝ := (10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ)
  have hD₀_pos : 0 < D₀ := by
    dsimp only [D₀]; have h1 : 0 < b⁻¹ * (s : ℝ) := mul_pos (inv_pos.mpr hb0) (by linarith only [hs_posR])
    have h2 : 0 ≤ b ^ 8 * γ := mul_nonneg (by positivity) hγ_nn; positivity
  let W_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  let S_hi : Finset (Fin d) := Finset.univ.filter fun j => (2 + (N : ℝ)) ^ (15360 : ℕ) < lawU ν j
  let S_lo : Finset (Fin d) := Finset.univ.filter fun j => ¬((2 + (N : ℝ)) ^ (15360 : ℕ) < lawU ν j)
  let W_hi_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j ∈ S_hi, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  let W_lo_sq : (Fin s → ℝ) → ℝ := fun y =>
    ∑ j ∈ S_lo, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e y) j) ^ 2 / (d : ℝ)
  let W_lo : (Fin s → ℝ) → ℝ := fun y => Real.sqrt (W_lo_sq y)
  have hW_split : ∀ y, W_sq y = W_hi_sq y + W_lo_sq y := fun y => by
    dsimp only [W_sq, W_hi_sq, W_lo_sq, S_hi, S_lo]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => (2 + (N : ℝ)) ^ (15360 : ℕ) < lawU ν j) _).symm
  have hWlo_sq_nn : ∀ y, 0 ≤ W_lo_sq y := fun y => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) (sq_nonneg _)) hd_pos.le
  obtain ⟨hSWhi_meas, hSWhi_int, hSWlo_meas, hSWlo_int⟩ :=
    local_walk_W_hi_lo_tails hd hN E hKH hs_pos hb0 hb1 hν S hℓ_s hm₀ hM₀ he_deriv
      hF_deriv hgradRed_deriv hhessRed_cont hhessRed_herm hhessRed_bounds hJT_B_J hdecay
      hcost1 hcost2 hcost3 hz_sq_int hW_sq_int hW_sq_mean
  let SCap_y : Set (Fin s → ℝ) := {y | ∃ j : Fin d, σ j ≤ |E.V.mulVec (e y) j|}
  have hSCap_y_meas : MeasurableSet SCap_y := by
    have hSeq : SCap_y = ⋃ j : Fin d, {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|} := by ext y; simp [SCap_y]
    rw [hSeq]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs.measurable)
  have hSCap_y_int : ∫ y in SCap_y, ρF y ≤ (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by
    have hSeq : SCap_y = ⋃ j ∈ (Finset.univ : Finset (Fin d)), {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|} := by
      ext y; simp [SCap_y]
    rw [hSeq]
    have h1 := setIntegral_biUnion_le_sum (s := (Finset.univ : Finset (Fin d)))
      (A := fun j => {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|}) (f := ρF)
      (fun j _ => measurableSet_le measurable_const
        (((continuous_apply j).comp ((mulVecCLM E.V).continuous.comp he_cont)).abs.measurable))
      (fun y => (Real.exp_pos _).le) (fun _ _ => hZ_int.integrableOn)
    calc ∫ y in ⋃ j ∈ Finset.univ, {y | σ j ≤ |E.V.mulVec (e y) j|}, ρF y
        ≤ ∑ j : Fin d, ∫ y in {y : Fin s → ℝ | σ j ≤ |E.V.mulVec (e y) j|}, ρF y := h1
      _ ≤ ∑ _j : Fin d, (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := Finset.sum_le_sum fun j _ =>
          (box_sum_exp_moment hd E hKH hb0 hb1 hν S hF_eq hF_min he_H he_cont hdecay j).2.2
      _ = (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z := by simp [mul_assoc]
  let SF_pref_y : Set (Fin s → ℝ) := {y | 4 * (s : ℝ) + 8 * (ℓ : ℝ) < F y}
  have hSF_pref_meas : MeasurableSet SF_pref_y := isOpen_lt continuous_const hF_cont |>.measurableSet
  have hSF_pref_int : ∫ y in SF_pref_y, ρF y ≤ Real.exp (-4 * (ℓ : ℝ)) * Z := by
    have hexp_int : Integrable (fun y : Fin s → ℝ => Real.exp (F y / 2) * Real.exp (-F y)) := by
      have hrew : (fun y : Fin s → ℝ => Real.exp (F y / 2) * Real.exp (-F y)) = fun y => Real.exp (-(F y / 2)) :=
        funext fun y => by rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      obtain ⟨_, _, C_g, c_g, hCg, hcg, hbd⟩ := hdecay
      refine Integrable.mono'
        ((integrable_fin_prod (f := fun _ t => Real.exp (-(c_g / 2) * t ^ 2)) fun _ =>
          integrable_exp_neg_mul_sq (by linarith only [hcg])).const_mul (Real.sqrt C_g))
        (Real.continuous_exp.comp (hF_cont.div_const 2).neg).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hrt := Real.sqrt_le_sqrt (hbd y)
      have hL : Real.sqrt (Real.exp (-F y)) = Real.exp (-(F y / 2)) := by rw [← Real.exp_half]; congr 1; ring
      have hR : Real.sqrt (C_g * Real.exp (-c_g * ∑ i : Fin s, (y i) ^ 2)) =
          Real.sqrt C_g * ∏ i : Fin s, Real.exp (-(c_g / 2) * (y i) ^ 2) := by
        rw [Real.sqrt_mul hCg.le, ← Real.exp_half, ← Real.exp_sum]; congr 2; rw [← Finset.mul_sum]; ring
      rwa [hL, hR] at hrt
    have hmarkov : Real.exp (2 * (s : ℝ) + 4 * (ℓ : ℝ)) * ∫ y in SF_pref_y, ρF y ≤
        ∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y) := by
      calc Real.exp (2 * (s : ℝ) + 4 * (ℓ : ℝ)) * ∫ y in SF_pref_y, ρF y
          = ∫ y in SF_pref_y, Real.exp (2 * (s : ℝ) + 4 * (ℓ : ℝ)) * ρF y := (integral_const_mul _ _).symm
        _ ≤ ∫ y in SF_pref_y, Real.exp (F y / 2) * Real.exp (-F y) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn hexp_int.integrableOn hSF_pref_meas
              fun y hy => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
                (by linarith only [show 4 * (s : ℝ) + 8 * (ℓ : ℝ) < F y from hy])) (Real.exp_pos _).le
        _ ≤ ∫ y : Fin s → ℝ, Real.exp (F y / 2) * Real.exp (-F y) :=
            setIntegral_le_integral hexp_int (Eventually.of_forall fun _ => by positivity)
    have h2s : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 s
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h1 : Real.exp (2 * (s : ℝ) + 4 * (ℓ : ℝ)) * ∫ y in SF_pref_y, ρF y ≤ Real.exp (s : ℝ) * Z :=
      (hmarkov.trans hexp_half).trans (mul_le_mul_of_nonneg_right h2s hZ_pos.le)
    calc ∫ y in SF_pref_y, ρF y
        ≤ (Real.exp (s : ℝ) * Z) / Real.exp (2 * (s : ℝ) + 4 * (ℓ : ℝ)) :=
          (le_div_iff₀' (Real.exp_pos _)).mpr h1
      _ = Real.exp ((s : ℝ) - (2 * (s : ℝ) + 4 * (ℓ : ℝ))) * Z := by rw [mul_div_right_comm, ← Real.exp_sub]
      _ ≤ Real.exp (-4 * (ℓ : ℝ)) * Z := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hs_posR])) hZ_pos.le
  let c_pref : ℝ := 4 * Real.sqrt (ℓ : ℝ)
  have hc_pref_ge2 : 2 ≤ c_pref := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hℓ2R])
    dsimp only [c_pref]; linarith only [h1]
  obtain ⟨hSg_pref_meas, hSg_pref_int⟩ :=
    setIntegral_fin_add_right_gauss_tail (P := P) (fun _ => Real.exp_pos _) hZ_int hZ_pos hc_pref_ge2
  let Sg_pref : Set (Fin (s + P) → ℝ) := {x | ∃ p : Fin P, c_pref * ((p.1 + 1 : ℝ)) ≤ |gOf x p|}
  have hSg_pref_int' : ∫ x in Sg_pref, ρ x ≤ (4 * Real.exp (-8 * (ℓ : ℝ))) * Z_tot := by
    have hc2 : -(c_pref ^ 2 / 2) = -8 * (ℓ : ℝ) := by
      dsimp only [c_pref]; rw [mul_pow, Real.sq_sqrt (by linarith only [hℓ2R])]; ring
    rwa [hc2] at hSg_pref_int
  let SWhi_y : Set (Fin s → ℝ) := {y | D₀ < W_hi_sq y}
  let SWlo_y : Set (Fin s → ℝ) := {y | (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ < W_lo y}
  let S_pref : Set (Fin (s + P) → ℝ) :=
    (({x | yOf x ∈ SCap_y} ∪ {x | yOf x ∈ SF_pref_y}) ∪ ({x | yOf x ∈ SWhi_y} ∪ {x | yOf x ∈ SWlo_y})) ∪ Sg_pref
  have hCap_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SCap_y} := hSCap_y_meas.preimage hmeas_yOf
  have hFp_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SF_pref_y} := hSF_pref_meas.preimage hmeas_yOf
  have hWhi_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SWhi_y} := hSWhi_meas.preimage hmeas_yOf
  have hWlo_x_m : MeasurableSet {x : Fin (s + P) → ℝ | yOf x ∈ SWlo_y} := hSWlo_meas.preimage hmeas_yOf
  have hSpref_meas : MeasurableSet S_pref := (((hCap_x_m.union hFp_x_m).union (hWhi_x_m.union hWlo_x_m)).union hSg_pref_meas)
  have hSpref_int : ∫ x in S_pref, ρ x ≤
      ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + Real.exp (-4 * (ℓ : ℝ)) +
        (2 + (N : ℝ)) ^ (-30 : ℤ) + Real.exp (-4 * (ℓ : ℝ)) + 4 * Real.exp (-8 * (ℓ : ℝ))) * Z_tot := by
    have hu1 := setIntegral_union_le_of_nonneg ((hCap_x_m.union hFp_x_m).union (hWhi_x_m.union hWlo_x_m))
      hSg_pref_meas (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have hu2 := setIntegral_union_le_of_nonneg (hCap_x_m.union hFp_x_m) (hWhi_x_m.union hWlo_x_m)
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have hu3 := setIntegral_union_le_of_nonneg hCap_x_m hFp_x_m
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have hu4 := setIntegral_union_le_of_nonneg hWhi_x_m hWlo_x_m
      (fun x => (hρ_pos x).le) hρ_int.integrableOn hρ_int.integrableOn
    have h1 : ∫ x in {x | yOf x ∈ SCap_y}, ρ x ≤ (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSCap_y_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSCap_y_int hZG_pos.le).trans_eq (by ring)
    have h2 : ∫ x in {x | yOf x ∈ SF_pref_y}, ρ x ≤ Real.exp (-4 * (ℓ : ℝ)) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSF_pref_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSF_pref_int hZG_pos.le).trans_eq (by ring)
    have h3 : ∫ x in {x | yOf x ∈ SWhi_y}, ρ x ≤ (2 + (N : ℝ)) ^ (-30 : ℤ) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSWhi_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSWhi_int hZG_pos.le).trans_eq (by ring)
    have h4 : ∫ x in {x | yOf x ∈ SWlo_y}, ρ x ≤ Real.exp (-4 * (ℓ : ℝ)) * Z_tot := by
      rw [setIntegral_fin_add_left (P := P) (f := ρF) (g := fun _ => ρG) hZ_int (fun _ => hG1_int) hSWlo_meas]
      dsimp only [Z_tot]; rw [hZ_tot_eq]
      exact (mul_le_mul_of_nonneg_right hSWlo_int hZG_pos.le).trans_eq (by ring)
    dsimp only [S_pref]; linarith only [hu1, hu2, hu3, hu4, h1, h2, h3, h4, hSg_pref_int']
  have hunion_pref : 3 * (∑ _k : Fin (N + 1), ∫ x in S_pref, ρ x) +
      3 * (∑ _t : Fin N, ∫ x in FailStep, ρ x) < Z_tot := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have h1 : 3 * (((N : ℝ) + 1) * ∫ x in S_pref, ρ x) ≤ (5 / 100 : ℝ) * Z_tot := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSpref_int (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)) (by norm_num : (0 : ℝ) ≤ 3)
      have hsum5 : 3 * ((N : ℝ) + 1) * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + Real.exp (-4 * (ℓ : ℝ)) +
          (2 + (N : ℝ)) ^ (-30 : ℤ) + Real.exp (-4 * (ℓ : ℝ)) + 4 * Real.exp (-8 * (ℓ : ℝ))) ≤ 5 / 100 := by
        rw [mul_add, mul_add, mul_add, mul_add]
        have hcap_rew : 3 * ((N : ℝ) + 1) * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36))) =
            3 * ((N : ℝ) + 1) * (d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) := by ring
        have hgauss_rew : 3 * ((N : ℝ) + 1) * (4 * Real.exp (-8 * (ℓ : ℝ))) =
            12 * ((N : ℝ) + 1) * Real.exp (-8 * (ℓ : ℝ)) := by ring
        linarith only [hcap_rew, hgauss_rew, hcap_union, hF_union, hWhi_union, hgauss_union]
      have hrew : 3 * (((N : ℝ) + 1) * (((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + Real.exp (-4 * (ℓ : ℝ)) +
          (2 + (N : ℝ)) ^ (-30 : ℤ) + Real.exp (-4 * (ℓ : ℝ)) + 4 * Real.exp (-8 * (ℓ : ℝ))) * Z_tot)) =
          (3 * ((N : ℝ) + 1) * ((d : ℝ) * (5200 / b) * Real.exp (-(L ^ 2 / 36)) + Real.exp (-4 * (ℓ : ℝ)) +
          (2 + (N : ℝ)) ^ (-30 : ℤ) + Real.exp (-4 * (ℓ : ℝ)) + 4 * Real.exp (-8 * (ℓ : ℝ)))) * Z_tot := by ring
      rw [hrew] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hsum5 hZ_tot_pos.le)
    have h2 : 3 * ((N : ℝ) * ∫ x in FailStep, ρ x) ≤ (1 / 100 : ℝ) * Z_tot := by
      calc 3 * ((N : ℝ) * ∫ x in FailStep, ρ x)
          ≤ 3 * ((N : ℝ) * (Real.exp (-10 * L) * Z_tot)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFail_int (Nat.cast_nonneg _)) (by norm_num)
        _ = (3 * (N : ℝ) * Real.exp (-10 * L)) * Z_tot := by ring
        _ ≤ (3 * ((N : ℝ) + 1) * Real.exp (-10 * L)) * Z_tot :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-10 * L)]) hZ_tot_pos.le
        _ ≤ (1 / 100 : ℝ) * Z_tot := mul_le_mul_of_nonneg_right hcurv_union hZ_tot_pos.le
    linarith only [h1, h2, hZ_tot_pos]
  obtain ⟨x, ε, hε, hAvoid, hPref⟩ := stationary_three_copy_walk hρ_pos hρ_meas hρ_int δx
    (fun _ => S_pref) (fun _ => hSpref_meas) (fun _ => FailStep) (fun _ => hFail_meas) hGood_of_not_fail hunion_pref
  let e_rep : Fin (N + 1) → (Fin m → ℝ) := fun k => R₀ • ∑ c : Fin 3, (e (yOf (x k c)) - e (yOf (x 0 c)))
  refine ⟨ε, e_rep, hε, fun k => ?_⟩
  have he_rep_H : e_rep k ∈ H := H.smul_mem _ (H.sum_mem fun c _ => H.sub_mem (he_H _).1 (he_H _).1)
  have he_rep_K : e_rep k - (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i • v i) ∈ K := by
    have hsum_v_H : (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i • v i) ∈ H :=
      H.sum_mem fun i _ => H.smul_mem _ (hvH i)
    refine mem_K_of_UT_mulVec_eq_zero hKH (H.sub_mem he_rep_H hsum_v_H) ?_
    rw [Matrix.mulVec_sub, sub_eq_zero]; dsimp only [e_rep]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hL : ∑ c : Fin 3, Uᵀ.mulVec (e (yOf (x k c)) - e (yOf (x 0 c))) =
        ∑ c : Fin 3, (yOf (x k c) - yOf (x 0 c)) :=
      Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_sub, (he_H _).2, (he_H _).2]
    rw [hL]
    have hPref_y : ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k.1), ε t • δy t =
        ∑ c : Fin 3, (yOf (x k c) - yOf (x 0 c)) := by
      ext i
      have hi := congrFun (hPref k) (Fin.castAdd P i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
      simpa only [yOf, ← hδx_y] using hi
    rw [← hPref_y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [δy]; rw [Matrix.mulVec_smul, smul_smul, smul_smul]; congr 1; field_simp [hR₀_pos.ne']
  have hrow_k : ∀ p : Fin P, ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i * a p i =
      (R₀ * ((p.1 + 1 : ℝ))) * ∑ c : Fin 3, (gOf (x k c) p - gOf (x 0 c) p) := fun p => by
    have hp := congrFun (hPref k) (Fin.natAdd s p)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hp
    have hPref_g : ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k.1), ε t * δg t p =
        ∑ c : Fin 3, (gOf (x k c) p - gOf (x 0 c) p) := by
      simpa only [gOf, ← hδx_g] using hp
    rw [← hPref_g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [δg]; have hne : R₀ * ((p.1 + 1 : ℝ)) ≠ 0 := by positivity
    field_simp
  have hgood_pt : ∀ (r : Fin (N + 1)) (c : Fin 3),
      (∀ j : Fin d, |E.V.mulVec (e (yOf (x r c))) j| ≤ σ j) ∧
      F (yOf (x r c)) ≤ 4 * (s : ℝ) + 8 * (ℓ : ℝ) ∧
      W_sq (yOf (x r c)) ≤ (1 + (10 : ℝ) ^ (16 : ℕ)) * D₀ ∧
      (∀ p : Fin P, |gOf (x r c) p| ≤ c_pref * ((p.1 + 1 : ℝ))) := fun r c => by
    have hav := hAvoid r c
    have hWhi_le : W_hi_sq (yOf (x r c)) ≤ D₀ := le_of_not_gt fun h => hav (Or.inl (Or.inr (Or.inl h)))
    have hWlo_le : W_lo (yOf (x r c)) ≤ (10 : ℝ) ^ (8 : ℕ) * Real.sqrt D₀ :=
      le_of_not_gt fun h => hav (Or.inl (Or.inr (Or.inr h)))
    have hWlo_sq_le : W_lo_sq (yOf (x r c)) ≤ (10 : ℝ) ^ (16 : ℕ) * D₀ := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hWlo_le 2
      rw [Real.sq_sqrt (hWlo_sq_nn _), mul_pow, Real.sq_sqrt hD₀_pos.le] at hsq
      exact hsq.trans_eq (by ring)
    refine ⟨fun j => le_of_not_ge fun h => hav (Or.inl (Or.inl (Or.inl ⟨j, h⟩))),
      le_of_not_gt fun h => hav (Or.inl (Or.inl (Or.inr h))),
      by linarith only [hW_split (yOf (x r c)), hWhi_le, hWlo_sq_le],
      fun p => le_of_not_ge fun h => hav (Or.inr ⟨p, h⟩)⟩
  have hℓ_le_2000s : (ℓ : ℝ) ≤ 2000 * (s : ℝ) := by
    have hs112 : (s : ℝ) ^ (1 / 12 : ℝ) ≤ (s : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hs_posR (by norm_num : (1 / 12 : ℝ) ≤ 1)
    exact hℓ_s.trans (mul_le_mul_of_nonneg_left hs112 (by norm_num))
  have hΛ_bd : Real.sqrt (dotProduct (e_rep k) (E.Λ.mulVec (e_rep k))) ≤ (10 : ℝ) ^ (16 : ℕ) * Real.sqrt (s : ℝ) := by
    have hsq : dotProduct (e_rep k) (E.Λ.mulVec (e_rep k)) ≤ ((10 : ℝ) ^ (16 : ℕ) * Real.sqrt (s : ℝ)) ^ 2 := by
      dsimp only [e_rep]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h6 := psd_sum_fin3_sub_le E.hΛ (fun c => e (yOf (x k c))) (fun c => e (yOf (x 0 c)))
      have hsum_le : ∑ c : Fin 3, (dotProduct (e (yOf (x k c))) (E.Λ.mulVec (e (yOf (x k c)))) +
          dotProduct (e (yOf (x 0 c))) (E.Λ.mulVec (e (yOf (x 0 c))))) ≤ 3 * (64016 * (s : ℝ)) := by
        calc ∑ c : Fin 3, _ ≤ ∑ _c : Fin 3, (64016 * (s : ℝ)) := Finset.sum_le_sum fun c _ => by
              linarith only [hΛ_le_2F (yOf (x k c)), hΛ_le_2F (yOf (x 0 c)),
                (hgood_pt k c).2.1, (hgood_pt 0 c).2.1, hℓ_le_2000s]
          _ = 3 * (64016 * (s : ℝ)) := by simp
      have h1 : R₀ * (R₀ * dotProduct (∑ c : Fin 3, (e (yOf (x k c)) - e (yOf (x 0 c))))
          (E.Λ.mulVec (∑ c : Fin 3, (e (yOf (x k c)) - e (yOf (x 0 c)))))) ≤
          R₀ ^ 2 * (6 * (3 * (64016 * (s : ℝ)))) := by
        rw [← mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))) (sq_nonneg R₀)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
      have hcoef : ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * 64016)) ≤ ((10 : ℝ) ^ (16 : ℕ)) ^ 2 := by norm_num
      refine h1.trans ?_
      dsimp only [R₀]
      calc ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * (64016 * (s : ℝ))))
          = (((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (3 * 64016))) * (s : ℝ) := by ring
        _ ≤ ((10 : ℝ) ^ (16 : ℕ)) ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hcap_bd : ∀ j : Fin d, |E.V.mulVec (e_rep k) j| ≤ (6 * R₀) * σ j := fun j => by
    dsimp only [e_rep]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR₀_pos, Matrix.mulVec_sum, Finset.sum_apply]
    have hsum : |∑ c : Fin 3, E.V.mulVec (e (yOf (x k c)) - e (yOf (x 0 c))) j| ≤ 6 * σ j := by
      calc |∑ c : Fin 3, E.V.mulVec (e (yOf (x k c)) - e (yOf (x 0 c))) j|
          ≤ ∑ c : Fin 3, |E.V.mulVec (e (yOf (x k c))) j - E.V.mulVec (e (yOf (x 0 c))) j| := by
            simpa only [Matrix.mulVec_sub, Pi.sub_apply] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 3, (|E.V.mulVec (e (yOf (x k c))) j| + |E.V.mulVec (e (yOf (x 0 c))) j|) :=
            Finset.sum_le_sum fun c _ => abs_sub _ _
        _ ≤ ∑ _c : Fin 3, (2 * σ j) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt k c).1 j, (hgood_pt 0 c).1 j]
        _ = 6 * σ j := by simp; ring
    calc R₀ * |∑ c : Fin 3, E.V.mulVec (e (yOf (x k c)) - e (yOf (x 0 c))) j|
        ≤ R₀ * (6 * σ j) := mul_le_mul_of_nonneg_left hsum hR₀_pos.le
      _ = (6 * R₀) * σ j := by ring
  have hweak_bd : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e_rep k) j) ^ 2 / (d : ℝ) ≤
      ((10 : ℝ) ^ (43 : ℕ)) ^ 2 * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by
    have hterm : ∀ j : Fin d, (E.V.mulVec (e_rep k) j) ^ 2 ≤
        6 * R₀ ^ 2 * ∑ c : Fin 3, ((E.V.mulVec (e (yOf (x k c))) j) ^ 2 +
          (E.V.mulVec (e (yOf (x 0 c))) j) ^ 2) := fun j => by
      dsimp only [e_rep]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Matrix.mulVec_sum, Finset.sum_apply]
      have heq : ∑ c : Fin 3, E.V.mulVec (e (yOf (x k c)) - e (yOf (x 0 c))) j =
          ∑ c : Fin 3, (E.V.mulVec (e (yOf (x k c))) j - E.V.mulVec (e (yOf (x 0 c))) j) :=
        Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_sub, Pi.sub_apply]
      rw [heq]
      have hsq := sq_sum_fin3_sub_le (fun c => E.V.mulVec (e (yOf (x k c))) j)
        (fun c => E.V.mulVec (e (yOf (x 0 c))) j)
      linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg R₀)]
    have h1 : ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e_rep k) j) ^ 2 / (d : ℝ) ≤
        6 * R₀ ^ 2 * ∑ c : Fin 3, (W_sq (yOf (x k c)) + W_sq (yOf (x 0 c))) := by
      calc ∑ j : Fin d, lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e_rep k) j) ^ 2 / (d : ℝ)
          ≤ ∑ j : Fin d, (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) *
              (6 * R₀ ^ 2 * ∑ c : Fin 3, ((E.V.mulVec (e (yOf (x k c))) j) ^ 2 +
                (E.V.mulVec (e (yOf (x 0 c))) j) ^ 2)) := Finset.sum_le_sum fun j _ => by
            have hwt_nn : 0 ≤ lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ) :=
              div_nonneg (mul_nonneg (by linarith only [hu j]) (pow_nonneg (priceG_pos (hu j)).le 4)) hd_pos.le
            have htm := mul_le_mul_of_nonneg_left (hterm j) hwt_nn
            linarith only [htm, show lawU ν j * (priceG (lawU ν j)) ^ 4 * (E.V.mulVec (e_rep k) j) ^ 2 / (d : ℝ) =
              (lawU ν j * (priceG (lawU ν j)) ^ 4 / (d : ℝ)) * (E.V.mulVec (e_rep k) j) ^ 2 by ring]
        _ = 6 * R₀ ^ 2 * ∑ c : Fin 3, (W_sq (yOf (x k c)) + W_sq (yOf (x 0 c))) := by
            dsimp only [W_sq]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hsumW : ∑ c : Fin 3, (W_sq (yOf (x k c)) + W_sq (yOf (x 0 c))) ≤
        6 * (1 + (10 : ℝ) ^ (16 : ℕ)) * D₀ := by
      calc ∑ c : Fin 3, _ ≤ ∑ _c : Fin 3, (2 * (1 + (10 : ℝ) ^ (16 : ℕ)) * D₀) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt k c).2.2.1, (hgood_pt 0 c).2.2.1]
        _ = 6 * (1 + (10 : ℝ) ^ (16 : ℕ)) * D₀ := by simp; ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsumW (by positivity))
    dsimp only [R₀, D₀] at h2 ⊢
    have hcoef : 6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (1 + (10 : ℝ) ^ (16 : ℕ)) * (10 : ℝ) ^ (42 : ℕ)) ≤
        ((10 : ℝ) ^ (43 : ℕ)) ^ 2 := by norm_num
    have hnn : 0 ≤ b⁻¹ * (s : ℝ) + b ^ 8 * γ := by positivity
    exact h2.trans (by
      calc 6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (1 + (10 : ℝ) ^ (16 : ℕ)) * ((10 : ℝ) ^ (42 : ℕ) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ)))
          = (6 * ((10 : ℝ) ^ (12 : ℕ)) ^ 2 * (6 * (1 + (10 : ℝ) ^ (16 : ℕ)) * (10 : ℝ) ^ (42 : ℕ))) * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := by ring
        _ ≤ ((10 : ℝ) ^ (43 : ℕ)) ^ 2 * (b⁻¹ * (s : ℝ) + b ^ 8 * γ) := mul_le_mul_of_nonneg_right hcoef hnn)
  refine ⟨he_rep_H, he_rep_K, hΛ_bd, hcap_bd, fun {μ} hμ => ?_, fun p => ?_⟩
  · have hpair := mean_pairing_le_costCb hd E hKH hb0 hb1 hν hμ
      (Ccap := 6 * R₀) (C_D := (10 : ℝ) ^ (43 : ℕ)) (by positivity) (by positivity) hcap_bd hweak_bd
    have hcoef : 6 * (10 : ℝ) ^ (43 : ℕ) + 2000 * (6 * R₀) ≤ (10 : ℝ) ^ (50 : ℕ) := by dsimp only [R₀]; norm_num
    have hcb_nn : 0 ≤ costCb E b H K ν μ := costCb_nonneg hd E hb0 hKH hν hμ
    exact hpair.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hcb_nn) (Real.sqrt_nonneg _))
  · rw [hrow_k p, abs_mul, abs_of_pos (by positivity : 0 < R₀ * ((p.1 + 1 : ℝ)))]
    have hsum_g : |∑ c : Fin 3, (gOf (x k c) p - gOf (x 0 c) p)| ≤ 6 * c_pref * ((p.1 + 1 : ℝ)) := by
      calc |∑ c : Fin 3, (gOf (x k c) p - gOf (x 0 c) p)|
          ≤ ∑ c : Fin 3, |gOf (x k c) p - gOf (x 0 c) p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 3, (|gOf (x k c) p| + |gOf (x 0 c) p|) := Finset.sum_le_sum fun c _ => abs_sub _ _
        _ ≤ ∑ _c : Fin 3, (2 * c_pref * ((p.1 + 1 : ℝ))) := Finset.sum_le_sum fun c _ => by
            linarith only [(hgood_pt k c).2.2.2 p, (hgood_pt 0 c).2.2.2 p]
        _ = 6 * c_pref * ((p.1 + 1 : ℝ)) := by simp; ring
    calc R₀ * ((p.1 + 1 : ℝ)) * |∑ c : Fin 3, (gOf (x k c) p - gOf (x 0 c) p)|
        ≤ R₀ * ((p.1 + 1 : ℝ)) * (6 * c_pref * ((p.1 + 1 : ℝ))) := mul_le_mul_of_nonneg_left hsum_g (by positivity)
      _ = (24 * R₀) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by dsimp only [c_pref, ℓ]; ring

/-- **Section 4.5 Main Walk Theorem (`local_walk_sign_pos_rank`)**:
In the large-dimension positive-rank regime (`log_2 d ≥ 2500000`, `s ≥ 1`, `s ≤ 2 b^6 d`,
`d^(-1/32) ≤ b ≤ 1`, `ℓ = ⌈log_2(2 + N)⌉ ≤ (2 + log_2(2 d))^270`), running the 3-copy
coupled Metropolis walk on `ℝ^s × ℝ^P` with step scale `R₀ = 10^12` produces:
1. Endpoint signs `ε : Fin N → {-1, 1}` and a representative `e_rep ∈ H` (`e_rep - ∑ ε_i v_i ∈ K`)
   satisfying `‖e_rep‖_Λ ≤ 10^15 √s`, `|V e_rep j| ≤ 6 * 10^12 * σ_j`,
   `|(m(μ) - m(ν)) · V e_rep| ≤ 10^50 * 𝒞_b / √d`, and `|∑ ε_i a_{p,i}| ≤ 24 * 10^12 * (p+1)^2`.
2. Assuming additionally `ℓ ≤ 2000 s^(1/12)`, simultaneous-prefix signs `ε : Fin N → {-1, 1}` and
   representatives `e_rep k ∈ H` (`e_rep k - ∑_{i < k} ε_i v_i ∈ K`) satisfying the same bounds for
   EVERY `k : Fin (N + 1)` (with `‖e_rep k‖_Λ ≤ 10^16 √s` and row bound `24 * 10^12 * (p+1)^2 * √ℓ`). -/
theorem local_walk_sign_pos_rank {d m N P : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ))
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hs_le : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ))
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (hℓ_le : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let σ := localSigma b (lawU ν)
    (∃ (ε : Fin N → ℝ) (e_rep : Fin m → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      e_rep ∈ H ∧
      e_rep - (∑ i : Fin N, ε i • v i) ∈ K ∧
      Real.sqrt (dotProduct e_rep (E.Λ.mulVec e_rep)) ≤ (10 : ℝ) ^ (15 : ℕ) * Real.sqrt (s : ℝ) ∧
      (∀ j : Fin d, |E.V.mulVec e_rep j| ≤ (6 * (10 : ℝ) ^ (12 : ℕ)) * σ j) ∧
      (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e_rep)| ≤
          (10 : ℝ) ^ (50 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
      (∀ p : Fin P, |∑ i : Fin N, ε i * a p i| ≤ (24 * (10 : ℝ) ^ (12 : ℕ)) * ((p.1 + 1 : ℝ)) ^ 2)) ∧
    ((localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ) →
      ∃ (ε : Fin N → ℝ) (e_rep : Fin (N + 1) → (Fin m → ℝ)),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ k : Fin (N + 1),
          e_rep k ∈ H ∧
          e_rep k - (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i • v i) ∈ K ∧
          Real.sqrt (dotProduct (e_rep k) (E.Λ.mulVec (e_rep k))) ≤ (10 : ℝ) ^ (16 : ℕ) * Real.sqrt (s : ℝ) ∧
          (∀ j : Fin d, |E.V.mulVec (e_rep k) j| ≤ (6 * (10 : ℝ) ^ (12 : ℕ)) * σ j) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e_rep k))| ≤
              (10 : ℝ) ^ (50 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
          (∀ p : Fin P, |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i * a p i| ≤
            (24 * (10 : ℝ) ^ (12 : ℕ)) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ))) :=
  ⟨local_walk_sign_pos_rank_end hd hN hd_large E hKH hs_pos hb_lo hb1 hs_le hν hℓ_le hvH hv_norm ha,
   local_walk_sign_pos_rank_pref hd hN hd_large E hKH hs_pos hb_lo hb1 hs_le hν hℓ_le hvH hv_norm ha⟩

/-! ### Part 4: Compactness, Dyadic Rounding, Sign-Split Ordering, and Proposition 5 (`prop_local`) -/

/-- Universal constant for Proposition 5 (`prop_local`), defined symbolically via `Real.rpow` so
all large-`d` and bounded-`d` constants fold cleanly without expanding large powers. -/
noncomputable def C_local : ℝ := (2 : ℝ) ^ ((2500003 : ℝ) ^ (270 : ℕ) + 2000000)

lemma C_local_pos : 0 < C_local := by
  unfold C_local; positivity

lemma two_pow_200_le_C_local : (2 : ℝ) ^ (200 : ℕ) ≤ C_local := by
  unfold C_local
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hnn : (0 : ℝ) ≤ (2500003 : ℝ) ^ (270 : ℕ) := pow_nonneg (by norm_num) 270
  have h200 : ((200 : ℕ) : ℝ) ≤ 2000000 := by norm_num
  exact h200.trans (le_add_of_nonneg_left hnn)

/-- Triangle inequality, nonnegativity, homogeneity, and continuity for `extSeminorm E`. -/
lemma extSeminorm_props {d m : ℕ} (E : ExtSpace d m) :
    (∀ x, 0 ≤ extSeminorm E x) ∧
    (extSeminorm E 0 = 0) ∧
    (∀ x, extSeminorm E (-x) = extSeminorm E x) ∧
    (∀ (t : ℝ) (x : Fin m → ℝ), extSeminorm E (t • x) = |t| * extSeminorm E x) ∧
    (∀ x y, extSeminorm E (x + y) ≤ extSeminorm E x + extSeminorm E y) ∧
    Continuous (extSeminorm E) := by
  have hQ_nn : ∀ x : Fin m → ℝ, 0 ≤ dotProduct x (E.Λ.mulVec x) := fun x => by
    simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg x
  have hQ_sym : ∀ x y : Fin m → ℝ, dotProduct x (E.Λ.mulVec y) = dotProduct y (E.Λ.mulVec x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
      E.hΛ.isHermitian.eq, dotProduct_comm]
  have hsmul : ∀ (t : ℝ) (x : Fin m → ℝ), extSeminorm E (t • x) = |t| * extSeminorm E x := fun t x => by
    unfold extSeminorm
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      show t * (t * dotProduct x (E.Λ.mulVec x)) = t ^ 2 * dotProduct x (E.Λ.mulVec x) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  have htri : ∀ x y : Fin m → ℝ, extSeminorm E (x + y) ≤ extSeminorm E x + extSeminorm E y := fun x y => by
    unfold extSeminorm
    have hcs : dotProduct x (E.Λ.mulVec y) ≤
        Real.sqrt (dotProduct x (E.Λ.mulVec x)) * Real.sqrt (dotProduct y (E.Λ.mulVec y)) := by
      set a := dotProduct x (E.Λ.mulVec x)
      set b := dotProduct x (E.Λ.mulVec y)
      set c := dotProduct y (E.Λ.mulVec y)
      have ha : 0 ≤ a := hQ_nn x
      have hc : 0 ≤ c := hQ_nn y
      have hdisc : b ^ 2 ≤ a * c := by
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero]
          by_contra hpos; push Not at hpos
          have hb_ne : b ≠ 0 := by intro hb0; rw [hb0] at hpos; norm_num at hpos
          have hq := hQ_nn (x + (-(a + 1) / (2 * b)) • y)
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hQ_sym y x] at hq
          simp only [smul_eq_mul] at hq
          have hq' : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * c ≥ 0 := by
            dsimp only [a, b, c]; linarith
          rw [hc0, mul_zero, add_zero] at hq'
          have hcan : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hb_ne]
          linarith
        · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          have hq := hQ_nn (x + (-b / c) • y)
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hQ_sym y x] at hq
          simp only [smul_eq_mul] at hq
          have hq' : 0 ≤ a + 2 * (-b / c) * b + (-b / c) ^ 2 * c := by dsimp only [a, b, c]; linarith
          have hmul := mul_nonneg hq' hc_pos.le
          have hrew : (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
            field_simp [hc_pos.ne']; ring
          linarith
      rcases le_or_gt b 0 with hb0 | hb0
      · exact hb0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · have hrt := Real.sqrt_le_sqrt hdisc
        rw [Real.sqrt_sq hb0.le, Real.sqrt_mul ha] at hrt
        exact hrt
    have hsq : dotProduct (x + y) (E.Λ.mulVec (x + y)) ≤
        (Real.sqrt (dotProduct x (E.Λ.mulVec x)) + Real.sqrt (dotProduct y (E.Λ.mulVec y))) ^ 2 := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ_sym y x,
        add_sq, Real.sq_sqrt (hQ_nn x), Real.sq_sqrt (hQ_nn y)]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  refine ⟨fun x => Real.sqrt_nonneg _, ?_, fun x => by simpa using hsmul (-1) x, hsmul, htri, ?_⟩
  · unfold extSeminorm; rw [Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]
  · unfold extSeminorm
    refine Real.continuous_sqrt.comp ?_
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))

lemma extSeminorm_sum_le {d m : ℕ} (E : ExtSpace d m) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → ℝ)) :
    extSeminorm E (∑ i ∈ s, f i) ≤ ∑ i ∈ s, extSeminorm E (f i) := by
  classical
  obtain ⟨_, h0, _, _, htri, _⟩ := extSeminorm_props E
  induction s using Finset.induction with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (htri _ _).trans (add_le_add le_rfl ih)

lemma extStarNorm_props {d m : ℕ} (E : ExtSpace d m) :
    (∀ x, 0 ≤ extStarNorm E x) ∧
    (∀ (t : ℝ) (x : Fin m → ℝ), extStarNorm E (t • x) = |t| * extStarNorm E x) ∧
    (∀ x y, extStarNorm E (x + y) ≤ extStarNorm E x + extStarNorm E y) ∧
    (∀ x, extStarNorm E (-x) = extStarNorm E x) := by
  obtain ⟨hS_nn, _, _, hS_smul, hS_tri, _⟩ := extSeminorm_props E
  have hV_nn : ∀ y : Fin d → ℝ, 0 ≤ extOutputInf y := fun y => by
    unfold extOutputInf; exact (Finset.univ.sup (fun j => (⟨|y j|, abs_nonneg _⟩ : NNReal))).2
  have hV_smul : ∀ (t : ℝ) (y : Fin d → ℝ), extOutputInf (t • y) = |t| * extOutputInf y := fun t y => by
    apply le_antisymm
    · rw [extOutputInf_le_iff (mul_nonneg (abs_nonneg t) (hV_nn y))]
      intro j
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((extOutputInf_le_iff (hV_nn y)).mp le_rfl j) (abs_nonneg t)
    · by_cases ht : t = 0
      · subst ht; simp [hV_nn]
      · have htp : 0 < |t| := abs_pos.mpr ht
        rw [← le_div_iff₀' htp, extOutputInf_le_iff (div_nonneg (hV_nn _) htp.le)]
        intro j
        rw [le_div_iff₀' htp, ← abs_mul]
        have := (extOutputInf_le_iff (hV_nn (t • y))).mp le_rfl j
        simpa [Pi.smul_apply, smul_eq_mul] using this
  have hV_tri : ∀ y₁ y₂ : Fin d → ℝ, extOutputInf (y₁ + y₂) ≤ extOutputInf y₁ + extOutputInf y₂ := fun y₁ y₂ => by
    rw [extOutputInf_le_iff (add_nonneg (hV_nn y₁) (hV_nn y₂))]
    intro j
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add ((extOutputInf_le_iff (hV_nn y₁)).mp le_rfl j) ((extOutputInf_le_iff (hV_nn y₂)).mp le_rfl j))
  have hsmul : ∀ (t : ℝ) (x : Fin m → ℝ), extStarNorm E (t • x) = |t| * extStarNorm E x := fun t x => by
    unfold extStarNorm
    rw [Matrix.mulVec_smul, hV_smul, hS_smul, mul_max_of_nonneg _ _ (abs_nonneg t)]
  refine ⟨fun x => (hS_nn x).trans (le_max_right _ _), hsmul, fun x y => ?_, fun x => by simpa using hsmul (-1) x⟩
  unfold extStarNorm
  rw [Matrix.mulVec_add]
  exact max_le ((hV_tri _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((hS_tri _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Every subspace of `Fin m → ℝ` is closed (direct orthogonal-projection proof). -/
lemma isClosed_subspace_fin {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) :
    IsClosed (S : Set (Fin m → ℝ)) := by
  obtain ⟨hUU, hU_mem, hU_surj⟩ := subspaceBasisMat_orthonormal S
  let U := subspaceBasisMat S
  let P : Matrix (Fin m) (Fin m) ℝ := U * Uᵀ
  have hset : (S : Set (Fin m → ℝ)) = {x : Fin m → ℝ | P.mulVec x = x} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := hU_surj x hx
      dsimp only [P, U]
      rw [← Matrix.mulVec_mulVec]; congr 1
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    · intro hPx
      rw [← hPx]; dsimp only [P]; rw [← Matrix.mulVec_mulVec]; exact hU_mem _
  rw [hset]
  have hP_cont : Continuous (fun x : Fin m → ℝ => P.mulVec x) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  exact isClosed_eq hP_cont continuous_id

/-- Compactness of any bounded ball in `(‖V e‖_∞, ‖e‖_Λ)` from `E.hNorm`! -/
lemma isCompact_extBound {d m : ℕ} (E : ExtSpace d m) (B₁ B₂ : ℝ) :
    IsCompact {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ B₂} := by
  have hV_cont : ∀ j : Fin d, Continuous (fun e : Fin m → ℝ => |E.V.mulVec e j|) := fun j => by
    refine continuous_abs.comp ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨hS_nn, _, _, hS_smul, _, hS_cont⟩ := extSeminorm_props E
  have hclosed : IsClosed {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ B₂} := by
    have h1 : IsClosed {e : Fin m → ℝ | ∀ j : Fin d, |E.V.mulVec e j| ≤ B₁} := by
      have : {e : Fin m → ℝ | ∀ j : Fin d, |E.V.mulVec e j| ≤ B₁} =
          ⋂ j : Fin d, {e : Fin m → ℝ | |E.V.mulVec e j| ≤ B₁} := by ext; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_le (hV_cont j) continuous_const
    exact h1.inter (isClosed_le hS_cont continuous_const)
  by_cases hm0 : m = 0
  · subst hm0
    have hsub : {e : Fin 0 → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ B₂} ⊆
        Metric.closedBall (0 : Fin 0 → ℝ) 1 := fun e _ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have he0 : e = 0 := funext fun i => i.elim0
      rw [he0, norm_zero]; norm_num
    exact (isCompact_closedBall (0 : Fin 0 → ℝ) 1).of_isClosed_subset hclosed hsub
  · -- `m ≥ 1`: continuous positive homogeneous norm `f x = max ‖V x‖ (extSeminorm E x)` has min `c₀ > 0` on `sphere 0 1`!
    let f : (Fin m → ℝ) → ℝ := fun e => max ‖E.V.mulVec e‖ (extSeminorm E e)
    have hf_cont : Continuous f := by
      have hVnorm : Continuous (fun e : Fin m → ℝ => ‖E.V.mulVec e‖) := by
        refine continuous_norm.comp (continuous_pi fun j => ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact hVnorm.max hS_cont
    have hne : (Metric.sphere (0 : Fin m → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hm0⟩ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single]; simp
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hne hf_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx₀_mem
      norm_num at hx₀_mem
    have hc₀_pos : 0 < f x₀ := by
      dsimp only [f]
      rcases E.hNorm x₀ hx₀_ne with hVne | hΛpos
      · exact lt_of_lt_of_le (norm_pos_iff.mpr hVne) (le_max_left _ _)
      · exact lt_of_lt_of_le (Real.sqrt_pos.mpr hΛpos) (le_max_right _ _)
    let c₀ : ℝ := f x₀
    let R : ℝ := (max 0 (max B₁ B₂)) / c₀
    have hsub : {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ B₂} ⊆
        Metric.closedBall (0 : Fin m → ℝ) R := by
      intro e ⟨heV, heΛ⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases he0 : e = 0
      · rw [he0, norm_zero]; dsimp only [R]; positivity
      · have hne_n : 0 < ‖e‖ := norm_pos_iff.mpr he0
        have hu_mem : (‖e‖⁻¹ • e) ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hne_n), inv_mul_cancel₀ hne_n.ne']
        have hf_hom : f (‖e‖⁻¹ • e) = ‖e‖⁻¹ * f e := by
          dsimp only [f]
          rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hne_n),
            hS_smul, abs_of_pos (inv_pos.mpr hne_n), mul_max_of_nonneg _ _ (inv_nonneg.mpr hne_n.le)]
        have hmin : c₀ ≤ ‖e‖⁻¹ * f e := by rw [← hf_hom]; exact hx₀_min hu_mem
        have hfe_ge : c₀ * ‖e‖ ≤ f e := by
          have := mul_le_mul_of_nonneg_right hmin hne_n.le
          rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hne_n.ne'] at this
        have hV_le : ‖E.V.mulVec e‖ ≤ max 0 B₁ := by
          rw [pi_norm_le_iff_of_nonneg (le_max_left 0 B₁)]
          intro j; rw [Real.norm_eq_abs]; exact (heV j).trans (le_max_right 0 B₁)
        have hfe_le : f e ≤ max 0 (max B₁ B₂) := by
          dsimp only [f]
          exact max_le (hV_le.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
            (heΛ.trans ((le_max_right _ _).trans (le_max_right _ _)))
        rw [show R = max 0 (max B₁ B₂) / c₀ from rfl, le_div_iff₀' hc₀_pos]
        exact hfe_ge.trans hfe_le
    exact (isCompact_closedBall (0 : Fin m → ℝ) R).of_isClosed_subset hclosed hsub

/-- Pigeonhole subsequence on `ℕ → α` for any finite type `α`. -/
lemma exists_const_subseq_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, hinf⟩ := Finite.exists_infinite_fiber f
  have hgt : ∀ N : ℕ, ∃ n, N < n ∧ f n = a := fun N => by
    by_contra hall; push Not at hall
    have hsub : f ⁻¹' {a} ⊆ Set.Iic N := fun n hn => by
      by_contra hlt; exact hall n (not_le.mp hlt) hn
    exact (Set.infinite_coe_iff.mp hinf) ((Set.finite_Iic N).subset hsub)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hgt 0)) fun _ prev => Classical.choose (hgt prev)
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hgt (φ k))).1
  have hφ_eq : ∀ k, f (φ k) = a := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hgt 0)).2
    | succ k => exact (Classical.choose_spec (hgt (φ k))).2
  exact ⟨a, φ, hφ_strict, hφ_eq⟩

/-- Structured local representative condition for target `w ∈ H` with explicit seminorm,
coordinate-cap, and `costCb` pairing multipliers `(C_Λ, C_cap, C_cost)`. -/
private def GoodRep {d m : ℕ} (E : ExtSpace d m) (K H : Submodule ℝ (Fin m → ℝ)) (b : ℝ)
    (ν : Fin d × Bool → ℝ) (C_Λ C_cap C_cost : ℝ) (w : Fin m → ℝ) (e : Fin m → ℝ) : Prop :=
  e ∈ H ∧
  e - w ∈ K ∧
  extSeminorm E e ≤ C_Λ ∧
  (∀ j : Fin d, |E.V.mulVec e j| ≤ C_cap * localSigma b (lawU ν) j) ∧
  (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
    |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
      C_cost * costCb E b H K ν μ / Real.sqrt (d : ℝ))

private lemma goodRep_zero {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {C_Λ C_cap C_cost : ℝ} (hΛ : 0 ≤ C_Λ) (hcap : 0 ≤ C_cap) (hcost : 0 ≤ C_cost) :
    GoodRep E K H b ν C_Λ C_cap C_cost 0 0 := by
  have hσ_nn : ∀ j, 0 ≤ localSigma b (lawU ν) j := fun j => by
    unfold localSigma
    have hu : 1 ≤ lawU ν j := by
      unfold lawU lawUnsigned
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
    exact div_nonneg (mul_nonneg hb0.le (Real.sqrt_nonneg _)) (sq_nonneg _)
  refine ⟨H.zero_mem, by rw [sub_self]; exact K.zero_mem,
    by rw [(extSeminorm_props E).2.1]; exact hΛ,
    fun j => by rw [Matrix.mulVec_zero, Pi.zero_apply, abs_zero]; exact mul_nonneg hcap (hσ_nn j),
    fun {μ} hμ => by
      rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
      exact div_nonneg (mul_nonneg hcost (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _)⟩

private lemma goodRep_neg {d m : ℕ} {E : ExtSpace d m} {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} {C_Λ C_cap C_cost : ℝ} {w e : Fin m → ℝ}
    (h : GoodRep E K H b ν C_Λ C_cap C_cost w e) :
    GoodRep E K H b ν C_Λ C_cap C_cost (-w) (-e) := by
  refine ⟨H.neg_mem h.1, ?_, ?_, fun j => ?_, fun {μ} hμ => ?_⟩
  · have : -e - (-w) = -(e - w) := by abel
    rw [this]; exact K.neg_mem h.2.1
  · rw [(extSeminorm_props E).2.2.1]; exact h.2.2.1
  · rw [Matrix.mulVec_neg, Pi.neg_apply, abs_neg]; exact h.2.2.2.1 j
  · rw [Matrix.mulVec_neg, dotProduct_neg, abs_neg]; exact h.2.2.2.2 hμ

private lemma goodRep_smul {d m : ℕ} {E : ExtSpace d m} {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} {C_Λ C_cap C_cost : ℝ} {w e : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : GoodRep E K H b ν C_Λ C_cap C_cost w e) :
    GoodRep E K H b ν (t * C_Λ) (t * C_cap) (t * C_cost) (t • w) (t • e) := by
  refine ⟨H.smul_mem t h.1, ?_, ?_, fun j => ?_, fun {μ} hμ => ?_⟩
  · rw [← smul_sub]; exact K.smul_mem t h.2.1
  · rw [(extSeminorm_props E).2.2.2.1, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h.2.2.1 ht
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2.2.1 j) ht
  · rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2.2.2 hμ) ht

private lemma goodRep_add {d m : ℕ} {E : ExtSpace d m} {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ}
    {ν : Fin d × Bool → ℝ} {C_Λ₁ C_cap₁ C_cost₁ C_Λ₂ C_cap₂ C_cost₂ : ℝ} {w₁ e₁ w₂ e₂ : Fin m → ℝ}
    (h₁ : GoodRep E K H b ν C_Λ₁ C_cap₁ C_cost₁ w₁ e₁)
    (h₂ : GoodRep E K H b ν C_Λ₂ C_cap₂ C_cost₂ w₂ e₂) :
    GoodRep E K H b ν (C_Λ₁ + C_Λ₂) (C_cap₁ + C_cap₂) (C_cost₁ + C_cost₂) (w₁ + w₂) (e₁ + e₂) := by
  refine ⟨H.add_mem h₁.1 h₂.1, ?_, ?_, fun j => ?_, fun {μ} hμ => ?_⟩
  · have : (e₁ + e₂) - (w₁ + w₂) = (e₁ - w₁) + (e₂ - w₂) := by abel
    rw [this]; exact K.add_mem h₁.2.1 h₂.2.1
  · exact ((extSeminorm_props E).2.2.2.2.1 e₁ e₂).trans (add_le_add h₁.2.2.1 h₂.2.2.1)
  · rw [Matrix.mulVec_add, Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁.2.2.2.1 j) (h₂.2.2.2.1 j))
  · rw [Matrix.mulVec_add, dotProduct_add, add_mul, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h₁.2.2.2.2 hμ) (h₂.2.2.2.2 hμ))

private lemma goodRep_mono {d m : ℕ} (hd : 1 ≤ d) {E : ExtSpace d m}
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {C_Λ₁ C_cap₁ C_cost₁ C_Λ₂ C_cap₂ C_cost₂ : ℝ}
    (hΛ : C_Λ₁ ≤ C_Λ₂) (hcap : C_cap₁ ≤ C_cap₂) (hcost : C_cost₁ ≤ C_cost₂)
    {w e : Fin m → ℝ} (h : GoodRep E K H b ν C_Λ₁ C_cap₁ C_cost₁ w e) :
    GoodRep E K H b ν C_Λ₂ C_cap₂ C_cost₂ w e := by
  have hσ_nn : ∀ j, 0 ≤ localSigma b (lawU ν) j := fun j => by
    unfold localSigma
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (mul_nonneg hb0.le (Real.sqrt_nonneg _)) (sq_nonneg _)
  exact ⟨h.1, h.2.1, h.2.2.1.trans hΛ,
    fun j => (h.2.2.2.1 j).trans (mul_le_mul_of_nonneg_right hcap (hσ_nn j)),
    fun {μ} hμ => (h.2.2.2.2 hμ).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (costCb_nonneg hd E hb0 hKH hν hμ))
        (Real.sqrt_nonneg _))⟩

/-- Limit closure of `GoodRep` along convergent sequences of `(C_Λ, C_cap, C_cost, w, e)`. -/
private lemma goodRep_of_tendsto {d m : ℕ} {E : ExtSpace d m}
    {K H : Submodule ℝ (Fin m → ℝ)} {b : ℝ} {ν : Fin d × Bool → ℝ}
    {C_Λn C_capn C_costn : ℕ → ℝ} {C_Λ C_cap C_cost : ℝ}
    {wn en : ℕ → (Fin m → ℝ)} {w e : Fin m → ℝ}
    (hΛ : Tendsto C_Λn atTop (𝓝 C_Λ))
    (hcap : Tendsto C_capn atTop (𝓝 C_cap))
    (hcost : Tendsto C_costn atTop (𝓝 C_cost))
    (hw : Tendsto wn atTop (𝓝 w))
    (he : Tendsto en atTop (𝓝 e))
    (hgood : ∀ n, GoodRep E K H b ν (C_Λn n) (C_capn n) (C_costn n) (wn n) (en n)) :
    GoodRep E K H b ν C_Λ C_cap C_cost w e := by
  have hV_cont : ∀ j : Fin d, Continuous (fun x : Fin m → ℝ => E.V.mulVec x j) := fun j => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  refine ⟨(isClosed_subspace_fin H).mem_of_tendsto he (Eventually.of_forall fun n => (hgood n).1),
    (isClosed_subspace_fin K).mem_of_tendsto (he.sub hw) (Eventually.of_forall fun n => (hgood n).2.1),
    le_of_tendsto_of_tendsto ((extSeminorm_props E).2.2.2.2.2.tendsto e |>.comp he) hΛ
      (Eventually.of_forall fun n => (hgood n).2.2.1),
    fun j => le_of_tendsto_of_tendsto ((continuous_abs.comp (hV_cont j)).tendsto e |>.comp he)
      (hcap.mul_const _) (Eventually.of_forall fun n => (hgood n).2.2.2.1 j),
    fun {μ} hμ => ?_⟩
  have hdot_cont : Continuous (fun x : Fin m → ℝ => |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec x)|) := by
    refine continuous_abs.comp ?_
    unfold dotProduct
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hV_cont j)
  exact le_of_tendsto_of_tendsto (hdot_cont.tendsto e |>.comp he)
    ((hcost.mul_const _).div_const _) (Eventually.of_forall fun n => (hgood n).2.2.2.2 hμ)

/-- **Dyadic + Real-Center Endpoint Rounding** (Section 4.6): from any endpoint-signing oracle
valid on every nonempty sublist of `(v, a)`, rounds arbitrary `ξ : Fin N → [0, 1]` to `x : Fin N → {0, 1}`
with identical constants `(C_Λ, C_cap, C_cost, C_row)`! -/
private lemma endpoint_round_of_oracle {d m N P : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b : ℝ} (hb0 : 0 < b)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {v : Fin N → (Fin m → ℝ)} {a : Fin P → Fin N → ℝ}
    {C_Λ C_cap C_cost C_row : ℝ}
    (hC_Λ : 0 ≤ C_Λ) (hC_cap : 0 ≤ C_cap) (hC_cost : 0 ≤ C_cost) (hC_row : 0 ≤ C_row)
    (horacle : ∀ (M : ℕ), 1 ≤ M → M ≤ N → ∀ (ι : Fin M → Fin N),
      ∃ (ε : Fin M → ℝ) (e : Fin m → ℝ),
        (∀ j, ε j = 1 ∨ ε j = -1) ∧
        GoodRep E K H b ν C_Λ C_cap C_cost (∑ j : Fin M, ε j • v (ι j)) e ∧
        ∀ p : Fin P, |∑ j : Fin M, ε j * a p (ι j)| ≤ C_row * ((p.1 + 1 : ℝ)) ^ 2)
    (ξ : Fin N → ℝ) (hξ : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) :
    ∃ (x : Fin N → ℝ) (e : Fin m → ℝ),
      (∀ i, x i = 0 ∨ x i = 1) ∧
      GoodRep E K H b ν C_Λ C_cap C_cost (∑ i : Fin N, (x i - ξ i) • v i) e ∧
      ∀ p : Fin P, |∑ i : Fin N, (x i - ξ i) * a p i| ≤ C_row * ((p.1 + 1 : ℝ)) ^ 2 := by
  -- Step 1: Dyadic rounding by induction on the denominator exponent `L : ℕ`!
  have hdyadic : ∀ (L : ℕ) (num : Fin N → ℕ), (∀ i, num i ≤ 2 ^ L) →
      ∃ (x : Fin N → Bool) (e : Fin m → ℝ),
        let xR : Fin N → ℝ := fun i => if x i then 1 else 0
        GoodRep E K H b ν ((1 - (2 : ℝ)⁻¹ ^ L) * C_Λ) ((1 - (2 : ℝ)⁻¹ ^ L) * C_cap)
          ((1 - (2 : ℝ)⁻¹ ^ L) * C_cost)
          (∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ L) • v i) e ∧
        ∀ p : Fin P, |∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ L) * a p i| ≤
          (1 - (2 : ℝ)⁻¹ ^ L) * C_row * ((p.1 + 1 : ℝ)) ^ 2 := by
    intro L
    induction L with
    | zero =>
      intro num hnum
      refine ⟨fun i => decide (num i = 1), 0, ?_, fun p => ?_⟩
      · have hzero : ∑ i : Fin N, ((if decide (num i = 1) then (1 : ℝ) else 0) - (num i : ℝ) / (2 : ℝ) ^ 0) • v i = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hi : num i = 0 ∨ num i = 1 := by have := hnum i; omega
            rcases hi with h0 | h1
            · simp [h0]
            · simp [h1]
        rw [hzero]; simp only [pow_zero, sub_self, zero_mul]
        exact goodRep_zero hd E hKH hb0 hν le_rfl le_rfl le_rfl
      · have hzero : ∑ i : Fin N, ((if decide (num i = 1) then (1 : ℝ) else 0) - (num i : ℝ) / (2 : ℝ) ^ 0) * a p i = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hi : num i = 0 ∨ num i = 1 := by have := hnum i; omega
            rcases hi with h0 | h1
            · simp [h0]
            · simp [h1]
        rw [hzero, abs_zero]; simp
    | succ L ih =>
      intro num hnum
      let S : Finset (Fin N) := Finset.univ.filter fun i => num i % 2 = 1
      have hfactor_le : 1 - (2 : ℝ)⁻¹ ^ L ≤ 1 - (2 : ℝ)⁻¹ ^ (L + 1) := by
        have : (2 : ℝ)⁻¹ ^ (L + 1) ≤ (2 : ℝ)⁻¹ ^ L := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) L]
        linarith
      by_cases hS0 : S.card = 0
      · -- Every `num i` is even! Halve numerators and apply IH directly!
        have heven : ∀ i, num i % 2 = 0 := fun i => by
          by_contra hne
          have hmem : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        let num' : Fin N → ℕ := fun i => num i / 2
        have hnum' : ∀ i, num' i ≤ 2 ^ L := fun i => by
          have := hnum i; rw [pow_succ] at this; dsimp only [num']; omega
        obtain ⟨x, e, he, hrow⟩ := ih num' hnum'
        have hval : ∀ i, (num i : ℝ) / (2 : ℝ) ^ (L + 1) = (num' i : ℝ) / (2 : ℝ) ^ L := fun i => by
          have h2 : num i = 2 * num' i := by have := heven i; dsimp only [num']; omega
          rw [h2, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
          have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
          field_simp
        simp_rw [hval]
        refine ⟨x, e, goodRep_mono hd hKH hb0 hν
          (mul_le_mul_of_nonneg_right hfactor_le hC_Λ)
          (mul_le_mul_of_nonneg_right hfactor_le hC_cap)
          (mul_le_mul_of_nonneg_right hfactor_le hC_cost) he, fun p =>
          (hrow p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor_le hC_row) (sq_nonneg _))⟩
      · -- Sign the odd sublist `S` of size `M = S.card ≥ 1`!
        let M : ℕ := S.card
        have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hS0
        have hMN : M ≤ N := by
          calc S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
            _ = N := Fintype.card_fin N
        let ι : Fin M ↪o Fin N := S.orderEmbOfFin rfl
        obtain ⟨ε', e_step, hε', he_step, hrow_step⟩ := horacle M hM1 hMN ι
        -- Extend `ε'` to `ε : Fin N → ℝ` (0 outside `S`)!
        let ε : Fin N → ℝ := fun i =>
          if hi : i ∈ S then
            ε' ((Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩)
          else 0
        have hε_eq : ∀ j : Fin M, ε (ι j) = ε' j := fun j => by
          have hmem : ι j ∈ S := Finset.orderEmbOfFin_mem S rfl j
          dsimp only [ε]
          rw [dite_eq_left hmem]
          congr 1
          apply (Finset.orderIsoOfFin S rfl).injective
          rw [OrderIso.apply_symm_apply]
          rfl
        have hε_sum_v : ∑ i : Fin N, ε i • v i = ∑ j : Fin M, ε' j • v (ι j) := by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by dsimp only [ε]; rw [dite_eq_right hi, zero_smul])]
          refine (Finset.sum_bij (fun (j : Fin M) _ => ι j)
            (fun j _ => Finset.orderEmbOfFin_mem S rfl j)
            (fun j₁ _ j₂ _ h => ι.injective h)
            (fun i hi => ⟨(Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
              change ((Finset.orderIsoOfFin S rfl) ((Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩) : Fin N) = i
              rw [OrderIso.apply_symm_apply]⟩)
            (fun j _ => by rw [hε_eq j])).symm
        have hε_sum_a : ∀ p : Fin P, ∑ i : Fin N, ε i * a p i = ∑ j : Fin M, ε' j * a p (ι j) := fun p => by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by dsimp only [ε]; rw [dite_eq_right hi, zero_mul])]
          refine (Finset.sum_bij (fun (j : Fin M) _ => ι j)
            (fun j _ => Finset.orderEmbOfFin_mem S rfl j)
            (fun j₁ _ j₂ _ h => ι.injective h)
            (fun i hi => ⟨(Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
              change ((Finset.orderIsoOfFin S rfl) ((Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩) : Fin N) = i
              rw [OrderIso.apply_symm_apply]⟩)
            (fun j _ => by rw [hε_eq j])).symm
        -- Define next-level numerators `num' i = (num i + ε i) / 2 ∈ [0, 2^L]`!
        let num' : Fin N → ℕ := fun i =>
          if hi : i ∈ S then
            if ε i = 1 then (num i + 1) / 2 else (num i - 1) / 2
          else num i / 2
        have hnum'_le : ∀ i, num' i ≤ 2 ^ L := fun i => by
          have hhi := hnum i; rw [pow_succ] at hhi
          dsimp only [num']; split_ifs with hi h1
          · have hodd : num i % 2 = 1 := (Finset.mem_filter.mp hi).2
            omega
          · omega
          · omega
        have hnum'_eq : ∀ i, (num' i : ℝ) / (2 : ℝ) ^ L - (num i : ℝ) / (2 : ℝ) ^ (L + 1) =
            (2 : ℝ)⁻¹ ^ (L + 1) * ε i := fun i => by
          have h2L : (2 : ℝ) ^ L ≠ 0 := by positivity
          dsimp only [num']; split_ifs with hi h1
          · have hodd : num i % 2 = 1 := (Finset.mem_filter.mp hi).2
            have h2 : 2 * ((num i + 1) / 2) = num i + 1 := by omega
            have hcast : (2 : ℝ) * (((num i + 1) / 2 : ℕ) : ℝ) = (num i : ℝ) + 1 := by exact_mod_cast h2
            rw [h1, mul_one, pow_succ, inv_pow]; field_simp [h2L]; rw [pow_succ]
            have hsub : (((num i + 1) / 2 : ℕ) : ℝ) * 2 - (num i : ℝ) = 1 := by linarith
            rw [hsub, one_mul]
          · have hodd : num i % 2 = 1 := (Finset.mem_filter.mp hi).2
            have hεi : ε i = -1 := by
              dsimp only [ε] at h1 ⊢; rw [dite_eq_left hi] at h1 ⊢
              exact (hε' _).resolve_left h1
            have h2 : 2 * ((num i - 1) / 2) + 1 = num i := by omega
            have hcast : (2 : ℝ) * (((num i - 1) / 2 : ℕ) : ℝ) + 1 = (num i : ℝ) := by exact_mod_cast h2
            rw [hεi, pow_succ, inv_pow]; field_simp [h2L]; rw [pow_succ]
            have hsub : (((num i - 1) / 2 : ℕ) : ℝ) * 2 - (num i : ℝ) = -1 := by linarith
            rw [hsub]; ring
          · have hev : num i % 2 = 0 := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
            have hεi : ε i = 0 := by dsimp only [ε]; rw [dite_eq_right hi]
            have h2 : 2 * (num i / 2) = num i := by omega
            have hcast : (2 : ℝ) * ((num i / 2 : ℕ) : ℝ) = (num i : ℝ) := by exact_mod_cast h2
            rw [hεi, mul_zero, pow_succ]; field_simp; linarith
        obtain ⟨x, e_ih, he_ih, hrow_ih⟩ := ih num' hnum'_le
        let xR : Fin N → ℝ := fun i => if x i then 1 else 0
        have hsplit_v : ∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ (L + 1)) • v i =
            (∑ i : Fin N, (xR i - (num' i : ℝ) / (2 : ℝ) ^ L) • v i) +
            ((2 : ℝ)⁻¹ ^ (L + 1)) • (∑ j : Fin M, ε' j • v (ι j)) := by
          rw [← hε_sum_v, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← add_smul]
          congr 1; linarith [hnum'_eq i]
        have hsplit_a : ∀ p : Fin P, ∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ (L + 1)) * a p i =
            (∑ i : Fin N, (xR i - (num' i : ℝ) / (2 : ℝ) ^ L) * a p i) +
            ((2 : ℝ)⁻¹ ^ (L + 1)) * (∑ j : Fin M, ε' j * a p (ι j)) := fun p => by
          rw [← hε_sum_a p, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := hnum'_eq i
          have : xR i - (num i : ℝ) / (2 : ℝ) ^ (L + 1) =
              (xR i - (num' i : ℝ) / (2 : ℝ) ^ L) + (2 : ℝ)⁻¹ ^ (L + 1) * ε i := by linarith
          rw [this]; ring
        have hfac : ∀ C : ℝ, (1 - (2 : ℝ)⁻¹ ^ L) * C + (2 : ℝ)⁻¹ ^ (L + 1) * C =
            (1 - (2 : ℝ)⁻¹ ^ (L + 1)) * C := fun C => by rw [pow_succ]; ring
        refine ⟨x, e_ih + ((2 : ℝ)⁻¹ ^ (L + 1)) • e_step, ?_, fun p => ?_⟩
        · change GoodRep E K H b ν ((1 - (2 : ℝ)⁻¹ ^ (L + 1)) * C_Λ) ((1 - (2 : ℝ)⁻¹ ^ (L + 1)) * C_cap)
              ((1 - (2 : ℝ)⁻¹ ^ (L + 1)) * C_cost)
              (∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ (L + 1)) • v i)
              (e_ih + ((2 : ℝ)⁻¹ ^ (L + 1)) • e_step)
          rw [hsplit_v]
          have hadd := goodRep_add he_ih (goodRep_smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (L + 1)) he_step)
          rwa [hfac C_Λ, hfac C_cap, hfac C_cost] at hadd
        · change |∑ i : Fin N, (xR i - (num i : ℝ) / (2 : ℝ) ^ (L + 1)) * a p i| ≤ _
          rw [hsplit_a p]
          calc |(∑ i : Fin N, (xR i - (num' i : ℝ) / (2 : ℝ) ^ L) * a p i) +
                (2 : ℝ)⁻¹ ^ (L + 1) * ∑ j : Fin M, ε' j * a p (ι j)|
              ≤ |∑ i : Fin N, (xR i - (num' i : ℝ) / (2 : ℝ) ^ L) * a p i| +
                |(2 : ℝ)⁻¹ ^ (L + 1) * ∑ j : Fin M, ε' j * a p (ι j)| := abs_add_le _ _
            _ ≤ (1 - (2 : ℝ)⁻¹ ^ L) * C_row * ((p.1 + 1 : ℝ)) ^ 2 +
                (2 : ℝ)⁻¹ ^ (L + 1) * (C_row * ((p.1 + 1 : ℝ)) ^ 2) := by
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (L + 1))]
                exact add_le_add (hrow_ih p) (mul_le_mul_of_nonneg_left (hrow_step p) (by positivity))
            _ = (1 - (2 : ℝ)⁻¹ ^ (L + 1)) * C_row * ((p.1 + 1 : ℝ)) ^ 2 := by rw [pow_succ]; ring
  -- Step 2: Real-center compactness lift! Approximate `ξ i` by `⌊ξ i * 2^n⌋ / 2^n`!
  let numSeq : ℕ → Fin N → ℕ := fun n i => Nat.floor (ξ i * (2 : ℝ) ^ n)
  have hnumSeq_le : ∀ n i, numSeq n i ≤ 2 ^ n := fun n i => by
    dsimp only [numSeq]
    exact Nat.floor_le_of_le (by
      have h1 : ξ i * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hξ i).2 (by positivity)
      simpa using h1)
  have hnumSeq_tendsto : ∀ i, Tendsto (fun n => (numSeq n i : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (ξ i)) := fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => ξ i - (2 : ℝ)⁻¹ ^ n) (h := fun _ => ξ i) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have hlt := Nat.lt_floor_add_one (ξ i * (2 : ℝ) ^ n)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : ξ i * (2 : ℝ) ^ n - 1 ≤ (numSeq n i : ℝ) := by dsimp only [numSeq]; linarith
      have h2 := div_le_div_of_nonneg_right h1 h2pos.le
      rw [sub_div, mul_div_cancel_right₀ _ h2pos.ne', one_div, ← inv_pow] at h2
      exact h2
    · intro n
      have hle := Nat.floor_le (mul_nonneg (hξ i).1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact (div_le_iff₀ h2pos).mpr hle
  have hdy_ex : ∀ n : ℕ, ∃ (x : Fin N → Bool) (e : Fin m → ℝ),
      let xR : Fin N → ℝ := fun i => if x i then 1 else 0
      GoodRep E K H b ν C_Λ C_cap C_cost (∑ i : Fin N, (xR i - (numSeq n i : ℝ) / (2 : ℝ) ^ n) • v i) e ∧
      ∀ p : Fin P, |∑ i : Fin N, (xR i - (numSeq n i : ℝ) / (2 : ℝ) ^ n) * a p i| ≤
        C_row * ((p.1 + 1 : ℝ)) ^ 2 := fun n => by
    obtain ⟨x, e, he, hrow⟩ := hdyadic n (numSeq n) (hnumSeq_le n)
    have hfac1 : 1 - (2 : ℝ)⁻¹ ^ n ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n]
    refine ⟨x, e, goodRep_mono hd hKH hb0 hν
        (by have := mul_le_mul_of_nonneg_right hfac1 hC_Λ; linarith)
        (by have := mul_le_mul_of_nonneg_right hfac1 hC_cap; linarith)
        (by have := mul_le_mul_of_nonneg_right hfac1 hC_cost; linarith) he,
      fun p => (hrow p).trans (by
        have h1 : (1 - (2 : ℝ)⁻¹ ^ n) * C_row ≤ C_row := by
          have := mul_le_mul_of_nonneg_right hfac1 hC_row; linarith
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))⟩
  choose xSeq eSeq heSeq hrowSeq using hdy_ex
  -- Extract constant subsequence `xSeq (φ k) = x₀` by finite pigeonhole on `Fin N → Bool`!
  obtain ⟨x₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite xSeq
  -- Every `eSeq (φ k)` lies in the compact set `{e | ∀ j, |V e j| ≤ B₁ ∧ ‖e‖_Λ ≤ C_Λ}`!
  let B₁ : ℝ := C_cap * (Finset.univ.sup fun j : Fin d => (⟨localSigma b (lawU ν) j, by
    unfold localSigma; positivity⟩ : NNReal)).1
  have hcomp : IsCompact {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ C_Λ} :=
    isCompact_extBound E B₁ C_Λ
  have hmem : ∀ k, eSeq (φ k) ∈ {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B₁) ∧ extSeminorm E e ≤ C_Λ} := fun k => by
    refine ⟨fun j => (heSeq (φ k)).2.2.2.1 j |>.trans (mul_le_mul_of_nonneg_left ?_ hC_cap), (heSeq (φ k)).2.2.1⟩
    exact Finset.le_sup (f := fun j : Fin d => (⟨localSigma b (lawU ν) j, by unfold localSigma; positivity⟩ : NNReal))
      (Finset.mem_univ j)
  obtain ⟨e₀, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hmem
  let xR : Fin N → ℝ := fun i => if x₀ i then 1 else 0
  have hφψ_tendsto : Tendsto (φ ∘ ψ) atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hw_lim : Tendsto (fun k => ∑ i : Fin N, (xR i - (numSeq (φ (ψ k)) i : ℝ) / (2 : ℝ) ^ (φ (ψ k))) • v i)
      atTop (𝓝 (∑ i : Fin N, (xR i - ξ i) • v i)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_const_nhds.sub ((hnumSeq_tendsto i).comp hφψ_tendsto)).smul_const (v i)
  refine ⟨xR, e₀, fun i => by dsimp only [xR]; split_ifs <;> simp, ?_, fun p => ?_⟩
  · exact goodRep_of_tendsto tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hw_lim hψ_lim
      fun k => by
        have h := heSeq (φ (ψ k))
        have hx : xSeq (φ (ψ k)) = x₀ := hφ_eq (ψ k)
        dsimp only [xR]; rw [← hx]; exact h
  · have ha_lim : Tendsto (fun k => |∑ i : Fin N, (xR i - (numSeq (φ (ψ k)) i : ℝ) / (2 : ℝ) ^ (φ (ψ k))) * a p i|)
        atTop (𝓝 |∑ i : Fin N, (xR i - ξ i) * a p i|) :=
      continuous_abs.continuousAt.tendsto.comp
        (tendsto_finsetSum Finset.univ fun i _ =>
          (tendsto_const_nhds.sub ((hnumSeq_tendsto i).comp hφψ_tendsto)).mul_const (a p i))
    exact le_of_tendsto ha_lim (Eventually.of_forall fun k => by
      have h := hrowSeq (φ (ψ k)) p
      have hx : xSeq (φ (ψ k)) = x₀ := hφ_eq (ψ k)
      dsimp only [xR]; rw [← hx]; exact h)

/-- **Centered-Halved Chobanyan Sign-Split Ordering** (Section 4.6, positive rank):
from any simultaneous-prefix signing oracle valid for all permutations of centered-halved `(v', a')`,
minimizes the common error multiplier over `Equiv.Perm (Fin N)` and applies `sign_split_abstract`
in `(Fin m → ℝ) × (Fin P → ℝ)` to achieve multiplier `≤ 1` (hence `≤ 2` after restoring scale)! -/
private lemma prefix_order_of_oracle_pos_rank {d m N P : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1)
    {C_Λ C_cap C_cost C_row : ℝ}
    (hC_Λ : 0 < C_Λ) (hC_cap : 0 < C_cap) (hC_cost : 0 < C_cost) (hC_row : 0 < C_row)
    (horacle : ∀ (w : Fin N → (Fin m → ℝ)) (r : Fin P → Fin N → ℝ),
      (∀ i, w i ∈ H) → (∀ i, extStarNorm E (w i) ≤ 1) → (∀ p i, |r p i| ≤ 1) →
      ∃ (ε : Fin N → ℝ) (e : Fin (N + 1) → (Fin m → ℝ)),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ k : Fin (N + 1),
          GoodRep E K H b ν C_Λ C_cap C_cost
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i • w i) (e k) ∧
          ∀ p : Fin P, |∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k.1), ε i * r p i| ≤
            C_row * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) :
    ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
      ∀ k : Fin (N + 1),
        GoodRep E K H b ν (2 * C_Λ) (2 * C_cap) (2 * C_cost)
          ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) (e k) ∧
        ∀ p : Fin P,
          |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
            (2 * C_row) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (localEll N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (localEll N : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) (localEll_ge_two hN)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (localEll N : ℝ) := Real.sqrt_le_sqrt h2
  -- Center and halve `v` and `a`:
  let vbar : Fin m → ℝ := (N : ℝ)⁻¹ • ∑ i : Fin N, v i
  let v' : Fin N → (Fin m → ℝ) := fun i => (1 / 2 : ℝ) • (v i - vbar)
  let abar : Fin P → ℝ := fun p => (N : ℝ)⁻¹ * ∑ i : Fin N, a p i
  let a' : Fin P → Fin N → ℝ := fun p i => (1 / 2 : ℝ) * (a p i - abar p)
  have hv'_H : ∀ i, v' i ∈ H := fun i =>
    H.smul_mem _ (H.sub_mem (hvH i) (H.smul_mem _ (H.sum_mem fun j _ => hvH j)))
  have hv'_sum : ∑ i : Fin N, v' i = 0 := by
    dsimp only [v', vbar]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, sub_self, smul_zero]
  have ha'_sum : ∀ p, ∑ i : Fin N, a' p i = 0 := fun p => by
    dsimp only [a', abar]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, sub_self, mul_zero]
  have hv'_norm : ∀ i, extStarNorm E (v' i) ≤ 1 := fun i => by
    obtain ⟨hN_nn, hN_smul, hN_tri, hN_neg⟩ := extStarNorm_props E
    have hbar_le : extStarNorm E vbar ≤ 1 := by
      have hsum_le : ∀ (s : Finset (Fin N)), extStarNorm E (∑ j ∈ s, v j) ≤ (s.card : ℝ) := fun s => by
        classical
        induction s using Finset.induction with
        | empty =>
          have h0 : extStarNorm E 0 = 0 := by
            have := hN_smul 0 0; simpa using this
          simp [h0]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
          exact (hN_tri _ _).trans (add_le_add (hv_norm x) ih) |>.trans (by linarith)
      dsimp only [vbar]
      rw [hN_smul, abs_of_pos (inv_pos.mpr hN_pos)]
      have h1 := hsum_le Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at h1
      calc (N : ℝ)⁻¹ * extStarNorm E (∑ j : Fin N, v j)
          ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
        _ = 1 := inv_mul_cancel₀ hN_pos.ne'
    dsimp only [v']
    rw [hN_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_eq_add_neg]
    have h1 := hN_tri (v i) (-vbar)
    rw [hN_neg] at h1
    linarith [hv_norm i, hbar_le]
  have ha'_le : ∀ p i, |a' p i| ≤ 1 := fun p i => by
    have hbar : |abar p| ≤ 1 := by
      dsimp only [abar]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc (N : ℝ)⁻¹ * |∑ j : Fin N, a p j|
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |a p j| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ha p j) (inv_nonneg.mpr hN_pos.le)
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
    dsimp only [a']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := abs_sub (a p i) (abar p)
    linarith [ha p i, hbar]
  -- Define `PermOk M π`: every prefix `k ≤ N` has a `GoodRep` at multiplier `M` and row bound at `M`!
  let PermOk : ℝ → Equiv.Perm (Fin N) → Prop := fun M π =>
    0 ≤ M ∧ ∀ (k : ℕ) (hk : k ≤ N),
      (∃ e, GoodRep E K H b ν (M * C_Λ) (M * C_cap) (M * C_cost)
        (∑ j : Fin k, v' (π (Fin.castLE hk j))) e) ∧
      ∀ p : Fin P, |∑ j : Fin k, a' p (π (Fin.castLE hk j))| ≤
        (M * C_row) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)
  -- Step 1: Finite upper bound `M₀` such that `PermOk M₀ π` holds for EVERY `π`!
  have hσ_pos : ∀ j : Fin d, 0 < localSigma b (lawU ν) j := fun j => by
    unfold localSigma
    have hu : 1 ≤ lawU ν j := by
      unfold lawU lawUnsigned
      linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
    exact div_pos (mul_pos hb0 (Real.sqrt_pos.mpr hd_pos)) (sq_pos_of_pos (priceG_pos hu))
  have hσ_min : ∃ σ_min : ℝ, 0 < σ_min ∧ ∀ j : Fin d, σ_min ≤ localSigma b (lawU ν) j := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let σ_min := Finset.univ.inf' hne (localSigma b (lawU ν))
    refine ⟨σ_min, (Finset.lt_inf'_iff hne).mpr fun j _ => hσ_pos j,
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  obtain ⟨σ_min, hσ_min_pos, hσ_min_le⟩ := hσ_min
  have hcost_ge1 : ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ → 1 ≤ costCb E b H K ν μ := fun {μ} hμ => by
    unfold costCb
    have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
    have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
    have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) =
        (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) := by
      have : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) + (Module.finrank ℝ K : ℝ) = (Module.finrank ℝ H : ℝ) := by
        exact_mod_cast hfr
      linarith
    rw [hsub]
    have hs1 : (1 : ℝ) ≤ (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) := by exact_mod_cast hs_pos
    have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
      rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
      exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
    have h1 : 1 ≤ b ^ (-2 : ℤ) * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) := by
      nlinarith only [hb_inv, hs1]
    have hΔ_nn : 0 ≤ extDelta E H K (lawU ν) := (extGamma_mono_subspace hd E hKH hu).2
    have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
    linarith only [h1, mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)]
  let M₀ : ℝ := max ((N : ℝ) / C_Λ)
    (max ((N : ℝ) / (C_cap * σ_min)) (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row))) + 1
  have hM₀_ok : ∀ π : Equiv.Perm (Fin N), PermOk M₀ π := by
    intro π
    have hM₀_nn : 0 ≤ M₀ := by
      dsimp only [M₀]; have : 0 ≤ (N : ℝ) / C_Λ := by positivity
      linarith [le_max_left ((N : ℝ) / C_Λ) (max ((N : ℝ) / (C_cap * σ_min))
        (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row)))]
    refine ⟨hM₀_nn, fun k hk => ?_⟩
    let w := ∑ j : Fin k, v' (π (Fin.castLE hk j))
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hw_Λ : extSeminorm E w ≤ (N : ℝ) := by
      calc extSeminorm E w ≤ ∑ j : Fin k, extSeminorm E (v' (π (Fin.castLE hk j))) := extSeminorm_sum_le E _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => (le_max_right _ _).trans (hv'_norm _)
        _ = (k : ℝ) := by simp
        _ ≤ (N : ℝ) := hk_le
    have hw_V : ∀ j : Fin d, |E.V.mulVec w j| ≤ (N : ℝ) := fun j => by
      dsimp only [w]
      rw [Matrix.mulVec_sum, Finset.sum_apply]
      calc |∑ i : Fin k, E.V.mulVec (v' (π (Fin.castLE hk i))) j|
          ≤ ∑ i : Fin k, |E.V.mulVec (v' (π (Fin.castLE hk i))) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            (extOutputInf_le_iff zero_le_one).mp ((le_max_left _ _).trans (hv'_norm _)) j
        _ = (k : ℝ) := by simp
        _ ≤ (N : ℝ) := hk_le
    constructor
    · refine ⟨w, H.sum_mem fun j _ => hv'_H _, by rw [sub_self]; exact K.zero_mem, ?_, fun j => ?_, fun {μ} hμ => ?_⟩
      · have h1 : (N : ℝ) / C_Λ ≤ M₀ := by
          dsimp only [M₀]
          linarith only [le_max_left ((N : ℝ) / C_Λ) (max ((N : ℝ) / (C_cap * σ_min))
            (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row)))]
        exact hw_Λ.trans ((div_le_iff₀ hC_Λ).mp h1)
      · have h1 : (N : ℝ) / (C_cap * σ_min) ≤ M₀ := by
          dsimp only [M₀]
          linarith only [(le_max_left ((N : ℝ) / (C_cap * σ_min))
            (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row))).trans
              (le_max_right ((N : ℝ) / C_Λ) _)]
        have h2 : (N : ℝ) ≤ M₀ * (C_cap * σ_min) := (div_le_iff₀ (mul_pos hC_cap hσ_min_pos)).mp h1
        calc |E.V.mulVec w j| ≤ (N : ℝ) := hw_V j
          _ ≤ (M₀ * C_cap) * σ_min := by linarith
          _ ≤ (M₀ * C_cap) * localSigma b (lawU ν) j :=
              mul_le_mul_of_nonneg_left (hσ_min_le j) (mul_nonneg hM₀_nn hC_cap.le)
      · have hsum_m : ∑ j : Fin d, |lawMean μ j - lawMean ν j| ≤ 2 := by
          have hsum1 : ∀ {p : Fin d × Bool → ℝ}, IsProbVec p → ∑ j : Fin d, |lawMean p j| ≤ 1 := fun {p} hp => by
            calc ∑ j : Fin d, |p (j, true) - p (j, false)|
                ≤ ∑ j : Fin d, (p (j, true) + p (j, false)) := Finset.sum_le_sum fun j _ => by
                  rw [abs_le]; constructor <;> linarith [hp.1 (j, true), hp.1 (j, false)]
              _ = ∑ x : Fin d × Bool, p x := by rw [Fintype.sum_prod_type]; simp
              _ = 1 := hp.2
          calc ∑ j : Fin d, |lawMean μ j - lawMean ν j|
              ≤ ∑ j : Fin d, (|lawMean μ j| + |lawMean ν j|) := Finset.sum_le_sum fun j _ => abs_sub _ _
            _ = (∑ j : Fin d, |lawMean μ j|) + (∑ j : Fin d, |lawMean ν j|) := Finset.sum_add_distrib
            _ ≤ 1 + 1 := add_le_add (hsum1 hμ) (hsum1 hν)
            _ = 2 := by norm_num
        have hdot : |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec w)| ≤ 2 * (N : ℝ) := by
          unfold dotProduct
          calc |∑ j : Fin d, (lawMean μ j - lawMean ν j) * E.V.mulVec w j|
              ≤ ∑ j : Fin d, |lawMean μ j - lawMean ν j| * |E.V.mulVec w j| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_); rw [abs_mul]
            _ ≤ ∑ j : Fin d, |lawMean μ j - lawMean ν j| * (N : ℝ) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw_V j) (abs_nonneg _)
            _ = (∑ j : Fin d, |lawMean μ j - lawMean ν j|) * (N : ℝ) := (Finset.sum_mul ..).symm
            _ ≤ 2 * (N : ℝ) := mul_le_mul_of_nonneg_right hsum_m hN_pos.le
        have h1 : 2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost ≤ M₀ := by
          dsimp only [M₀]
          have hle : 2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost ≤
              max ((N : ℝ) / C_Λ) (max ((N : ℝ) / (C_cap * σ_min))
                (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row))) :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          linarith only [hle]
        have h2 : 2 * (N : ℝ) * Real.sqrt (d : ℝ) ≤ M₀ * C_cost := (div_le_iff₀ hC_cost).mp h1
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos)]
        calc |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec w)| * Real.sqrt (d : ℝ)
            ≤ (2 * (N : ℝ)) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_right hdot (Real.sqrt_nonneg _)
          _ ≤ M₀ * C_cost := h2
          _ = (M₀ * C_cost) * 1 := (mul_one _).symm
          _ ≤ (M₀ * C_cost) * costCb E b H K ν μ :=
              mul_le_mul_of_nonneg_left (hcost_ge1 hμ) (mul_nonneg hM₀_nn hC_cost.le)
    · intro p
      have h1 : (N : ℝ) / C_row ≤ M₀ := by
        dsimp only [M₀]
        have hle : (N : ℝ) / C_row ≤
            max ((N : ℝ) / C_Λ) (max ((N : ℝ) / (C_cap * σ_min))
              (max (2 * (N : ℝ) * Real.sqrt (d : ℝ) / C_cost) ((N : ℝ) / C_row))) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith only [hle]
      have h2 : (N : ℝ) ≤ M₀ * C_row := (div_le_iff₀ hC_row).mp h1
      have hp1 : (1 : ℝ) ≤ ((p.1 + 1 : ℝ)) ^ 2 := by
        have : (1 : ℝ) ≤ (p.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
        nlinarith only [this]
      calc |∑ j : Fin k, a' p (π (Fin.castLE hk j))|
          ≤ ∑ j : Fin k, |a' p (π (Fin.castLE hk j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha'_le p _
        _ = (k : ℝ) := by simp
        _ ≤ (N : ℝ) := hk_le
        _ ≤ M₀ * C_row := h2
        _ = (M₀ * C_row) * 1 * 1 := by ring
        _ ≤ (M₀ * C_row) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hM₀_nn hC_row.le)) hℓ_ge1 zero_le_one
              (mul_nonneg (mul_nonneg hM₀_nn hC_row.le) (sq_nonneg _))
  -- Step 2: Define `M_of π := sInf {M | PermOk M π}` and prove `PermOk (M_of π) π` by compactness!
  let M_of : Equiv.Perm (Fin N) → ℝ := fun π => sInf {M : ℝ | PermOk M π}
  have hM_bdd : ∀ π, BddBelow {M : ℝ | PermOk M π} := fun _ => ⟨0, fun _ h => h.1⟩
  have hM_ne : ∀ π, ({M : ℝ | PermOk M π}).Nonempty := fun π => ⟨M₀, hM₀_ok π⟩
  have hM_ok : ∀ π, PermOk (M_of π) π := fun π => by
    have hM_nn : 0 ≤ M_of π := le_csInf (hM_ne π) fun _ h => h.1
    have hseq : ∀ n : ℕ, ∃ M : ℝ, PermOk M π ∧ M < M_of π + ((n : ℝ) + 1)⁻¹ := fun n =>
      exists_lt_of_csInf_lt (hM_ne π) (by
        change M_of π < M_of π + ((n : ℝ) + 1)⁻¹
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith)
    choose Mseq hMseq_ok hMseq_lt using hseq
    have hMseq_lim : Tendsto Mseq atTop (𝓝 (M_of π)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => csInf_le (hM_bdd π) (hMseq_ok n)) (fun n => (hMseq_lt n).le)
      have h0 : Tendsto (fun n : ℕ => M_of π + 1 / ((n : ℝ) + 1)) atTop (𝓝 (M_of π + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero, one_div] using h0
    refine ⟨hM_nn, fun k hk => ?_⟩
    constructor
    · choose eSeq heSeq using fun n => (hMseq_ok n).2 k hk |>.1
      let B_Λ : ℝ := (M_of π + 1) * C_Λ
      let B_V : ℝ := (M_of π + 1) * C_cap * (Finset.univ.sup fun j : Fin d =>
        (⟨localSigma b (lawU ν) j, (hσ_pos j).le⟩ : NNReal)).1
      have hcomp := isCompact_extBound E B_V B_Λ
      have hmem : ∀ n, eSeq n ∈ {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ B_V) ∧ extSeminorm E e ≤ B_Λ} := fun n => by
        have hMn1 : Mseq n ≤ M_of π + 1 := by
          have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith [hMseq_lt n]
        refine ⟨fun j => ((heSeq n).2.2.2.1 j).trans ?_,
          (heSeq n).2.2.1.trans (mul_le_mul_of_nonneg_right hMn1 hC_Λ.le)⟩
        calc (Mseq n * C_cap) * localSigma b (lawU ν) j
            ≤ ((M_of π + 1) * C_cap) * localSigma b (lawU ν) j :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn1 hC_cap.le) (hσ_pos j).le
          _ ≤ B_V := mul_le_mul_of_nonneg_left
              (Finset.le_sup (f := fun j : Fin d => (⟨localSigma b (lawU ν) j, (hσ_pos j).le⟩ : NNReal)) (Finset.mem_univ j))
              (by positivity)
      obtain ⟨e_lim, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hmem
      have hMψ : Tendsto (Mseq ∘ ψ) atTop (𝓝 (M_of π)) := hMseq_lim.comp hψ_mono.tendsto_atTop
      exact ⟨e_lim, goodRep_of_tendsto (hMψ.mul_const C_Λ) (hMψ.mul_const C_cap) (hMψ.mul_const C_cost)
        tendsto_const_nhds hψ_lim fun n => heSeq (ψ n)⟩
    · intro p
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (((hMseq_lim.mul_const C_row).mul_const _).mul_const _)
        (Eventually.of_forall fun n => (hMseq_ok n).2 k hk |>.2 p)
  -- Step 3: Pick `π*` minimizing `M_of` over finite `Equiv.Perm (Fin N)` and apply `sign_split_abstract`!
  obtain ⟨πStar, _, hπStar_min⟩ :=
    Finset.univ.exists_min_image M_of (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty)
  let MStar : ℝ := M_of πStar
  have hMStar_ok := hM_ok πStar
  have hMStar_nn : 0 ≤ MStar := hMStar_ok.1
  -- Apply simultaneous-prefix signing oracle to `(i ↦ v' (πStar i), p, i ↦ a' p (πStar i))`!
  obtain ⟨ε, e_sig, hε, hsig⟩ := horacle (fun i => v' (πStar i)) (fun p i => a' p (πStar i))
    (fun i => hv'_H (πStar i)) (fun i => hv'_norm (πStar i)) (fun p i => ha'_le p (πStar i))
  -- Apply `sign_split_abstract` in `(Fin m → ℝ) × (Fin P → ℝ)`!
  let wProd : Fin N → (Fin m → ℝ) × (Fin P → ℝ) := fun i => (v' (πStar i), fun p => a' p (πStar i))
  have hwProd_sum : ∑ i : Fin N, wProd i = 0 := by
    ext
    · simp only [wProd, Prod.fst_sum, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      have h := (Equiv.sum_comp πStar v').trans hv'_sum
      rw [← Finset.sum_apply]; exact congrFun h _
    · simp only [wProd, Prod.snd_sum, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply]
      exact (Equiv.sum_comp πStar (a' _)).trans (ha'_sum _)
  obtain ⟨τ, hτ⟩ := sign_split_abstract wProd hwProd_sum ε hε
  -- Show `PermOk ((MStar + 1) / 2) (τ.trans πStar)`!
  have hnext_ok : PermOk ((MStar + 1) / 2) (τ.trans πStar) := by
    have hhalf_nn : 0 ≤ (MStar + 1) / 2 := by linarith
    refine ⟨hhalf_nn, fun k hk => ?_⟩
    -- Helper converting `∑_{i : Fin m} f (castLE hm i)` to `∑_{i ∈ filter (< m)} f i`:
    have hsum_filt_v : ∀ (r : ℕ) (hr : r ≤ N),
        ∑ i : Fin r, ε (Fin.castLE hr i) • v' (πStar (Fin.castLE hr i)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i • v' (πStar i) := fun r hr =>
      Finset.sum_bij (fun (i : Fin r) _ => Fin.castLE hr i)
        (fun i _ => by simp [Fin.castLE])
        (fun i₁ _ i₂ _ h => Fin.castLE_injective hr h)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hsum_filt_a : ∀ (r : ℕ) (hr : r ≤ N) (p : Fin P),
        ∑ i : Fin r, ε (Fin.castLE hr i) * a' p (πStar (Fin.castLE hr i)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i) := fun r hr p =>
      Finset.sum_bij (fun (i : Fin r) _ => Fin.castLE hr i)
        (fun i _ => by simp [Fin.castLE])
        (fun i₁ _ i₂ _ h => Fin.castLE_injective hr h)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rcases hτ k hk with hzero | ⟨r, hr, hpos⟩ | ⟨r, hr, hneg⟩
    · have hv0 : ∑ j : Fin k, v' ((τ.trans πStar) (Fin.castLE hk j)) = 0 := by
        simpa only [wProd, Prod.fst_sum, Prod.fst_zero, Equiv.trans_apply] using congrArg Prod.fst hzero
      have ha0 : ∀ p, ∑ j : Fin k, a' p ((τ.trans πStar) (Fin.castLE hk j)) = 0 := fun p => by
        have h := congrFun (congrArg Prod.snd hzero) p
        simpa only [wProd, Prod.snd_sum, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply, Equiv.trans_apply] using h
      refine ⟨⟨0, by rw [hv0]; exact goodRep_zero hd E hKH hb0 hν (by positivity) (by positivity) (by positivity)⟩,
        fun p => by rw [ha0 p, abs_zero]; positivity⟩
    · have hv_eq : ∑ j : Fin k, v' ((τ.trans πStar) (Fin.castLE hk j)) =
          (1 / 2 : ℝ) • ((∑ i : Fin r, v' (πStar (Fin.castLE hr i))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i • v' (πStar i)) := by
        have h := congrArg Prod.fst hpos
        simpa only [wProd, Prod.fst_sum, Prod.smul_fst, Prod.fst_add, Equiv.trans_apply, ← hsum_filt_v r hr] using h
      have ha_eq : ∀ p, ∑ j : Fin k, a' p ((τ.trans πStar) (Fin.castLE hk j)) =
          (1 / 2 : ℝ) * ((∑ i : Fin r, a' p (πStar (Fin.castLE hr i))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i)) := fun p => by
        have h := congrFun (congrArg Prod.snd hpos) p
        simpa only [wProd, Prod.snd_sum, Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply,
          Finset.sum_apply, smul_eq_mul, Equiv.trans_apply, ← hsum_filt_a r hr p] using h
      obtain ⟨e_u, he_u⟩ := (hMStar_ok.2 r hr).1
      let rFin : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      have he_s := (hsig rFin).1
      have hcomb := goodRep_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (goodRep_add he_u he_s)
      have hring : ∀ C : ℝ, (1 / 2 : ℝ) * (MStar * C + C) = (MStar + 1) / 2 * C := fun C => by ring
      rw [hring C_Λ, hring C_cap, hring C_cost] at hcomb
      refine ⟨⟨(1 / 2 : ℝ) • (e_u + e_sig rFin), by rw [hv_eq]; exact hcomb⟩, fun p => ?_⟩
      rw [ha_eq p, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := (hMStar_ok.2 r hr).2 p
      have h2 := (hsig rFin).2 p
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      linarith
    · have hv_eq : ∑ j : Fin k, v' ((τ.trans πStar) (Fin.castLE hk j)) =
          -((1 / 2 : ℝ) • ((∑ i : Fin r, v' (πStar (Fin.castLE hr i))) +
            -(∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i • v' (πStar i)))) := by
        have h := congrArg Prod.fst hneg
        simp only [wProd, Prod.fst_sum, Prod.fst_neg, Prod.smul_fst, Prod.fst_sub] at h
        rw [hsum_filt_v r hr, sub_eq_add_neg] at h
        exact h
      have ha_eq : ∀ p, ∑ j : Fin k, a' p ((τ.trans πStar) (Fin.castLE hk j)) =
          -((1 / 2 : ℝ) * ((∑ i : Fin r, a' p (πStar (Fin.castLE hr i))) -
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i))) := fun p => by
        have h := congrFun (congrArg Prod.snd hneg) p
        simpa only [wProd, Prod.snd_sum, Prod.snd_neg, Prod.smul_snd, Prod.snd_sub, Pi.neg_apply,
          Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Equiv.trans_apply,
          ← hsum_filt_a r hr p] using h
      obtain ⟨e_u, he_u⟩ := (hMStar_ok.2 r hr).1
      let rFin : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
      have he_s := goodRep_neg (hsig rFin).1
      have hcomb := goodRep_neg (goodRep_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (goodRep_add he_u he_s))
      have hring : ∀ C : ℝ, (1 / 2 : ℝ) * (MStar * C + C) = (MStar + 1) / 2 * C := fun C => by ring
      rw [hring C_Λ, hring C_cap, hring C_cost] at hcomb
      refine ⟨⟨-((1 / 2 : ℝ) • (e_u + -(e_sig rFin))), by rw [hv_eq]; exact hcomb⟩, fun p => ?_⟩
      rw [ha_eq p, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := (hMStar_ok.2 r hr).2 p
      have h2 := (hsig rFin).2 p
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      linarith
  have hMStar_le1 : MStar ≤ 1 := by
    have hle : MStar ≤ (MStar + 1) / 2 :=
      (hπStar_min (τ.trans πStar) (Finset.mem_univ _)).trans (csInf_le (hM_bdd _) hnext_ok)
    linarith
  -- Step 4: Restore factor `2` from `(v', a')` back to `(v, a)`!
  choose e_u he_u using fun k : Fin (N + 1) => (hMStar_ok.2 k.1 (Nat.le_of_lt_succ k.2)).1
  refine ⟨πStar, fun k => (2 : ℝ) • e_u k, fun k => ?_⟩
  have hscale_v : (∑ j : Fin k.1, v (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
      ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i =
      (2 : ℝ) • ∑ j : Fin k.1, v' (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) := by
    dsimp only [v', vbar]
    conv_rhs => rw [Finset.smul_sum]
    have hsum_eq : ∑ j : Fin k.1,
        (2 : ℝ) • ((1 / 2 : ℝ) • (v (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i)) =
          ∑ j : Fin k.1, (v (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i) :=
      Finset.sum_congr rfl fun j _ => by rw [smul_smul]; norm_num
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  have hscale_a : ∀ p : Fin P,
      (∑ j : Fin k.1, a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
        ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i =
      (2 : ℝ) * ∑ j : Fin k.1, a' p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) := fun p => by
    dsimp only [a', abar]
    conv_rhs => rw [Finset.mul_sum]
    have hsum_eq : ∑ j : Fin k.1,
        (2 : ℝ) * ((1 / 2 : ℝ) * (a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ * ∑ i : Fin N, a p i)) =
          ∑ j : Fin k.1, (a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ * ∑ i : Fin N, a p i) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  constructor
  · rw [hscale_v]
    have h1 := goodRep_smul (by norm_num : (0 : ℝ) ≤ 2) (he_u k)
    refine goodRep_mono hd hKH hb0 hν ?_ ?_ ?_ h1
    · have := mul_le_mul_of_nonneg_right hMStar_le1 hC_Λ.le; linarith
    · have := mul_le_mul_of_nonneg_right hMStar_le1 hC_cap.le; linarith
    · have := mul_le_mul_of_nonneg_right hMStar_le1 hC_cost.le; linarith
  · intro p
    rw [hscale_a p, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (hMStar_ok.2 k.1 (Nat.le_of_lt_succ k.2)).2 p
    have h2 : 2 * (MStar * C_row) ≤ 2 * C_row := by
      have := mul_le_mul_of_nonneg_right hMStar_le1 hC_row.le; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg ((p.1 + 1 : ℝ)))) (Real.sqrt_nonneg (localEll N : ℝ))
    linarith

/-- **Pure-Row Chobanyan Sign-Split Ordering** (rank `s = 0`, ALL `N ≥ 1` and `P` without any
rank-to-length condition, using `rank_zero_sign_walk`)! -/
private lemma prefix_order_rank_zero {N P : ℕ} (hN : 1 ≤ N)
    {a : Fin P → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    ∃ π : Equiv.Perm (Fin N), ∀ (k : Fin (N + 1)) (p : Fin P),
      |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
        ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
        192 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (localEll N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (localEll N : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) (localEll_ge_two hN)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (localEll N : ℝ) := Real.sqrt_le_sqrt h2
  let abar : Fin P → ℝ := fun p => (N : ℝ)⁻¹ * ∑ i : Fin N, a p i
  let a' : Fin P → Fin N → ℝ := fun p i => (1 / 2 : ℝ) * (a p i - abar p)
  have ha'_sum : ∀ p, ∑ i : Fin N, a' p i = 0 := fun p => by
    dsimp only [a', abar]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, sub_self, mul_zero]
  have ha'_le : ∀ p i, |a' p i| ≤ 1 := fun p i => by
    have hbar : |abar p| ≤ 1 := by
      dsimp only [abar]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc (N : ℝ)⁻¹ * |∑ j : Fin N, a p j|
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |a p j| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ha p j) (inv_nonneg.mpr hN_pos.le)
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
    dsimp only [a']; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub (a p i) (abar p); linarith [ha p i, hbar]
  -- Minimize the explicit finite max ratio over `Equiv.Perm (Fin N)` directly (no `sInf` needed)!
  let ratio : Equiv.Perm (Fin N) → ℝ := fun π =>
    Finset.univ.sup' (⟨⟨0, Nat.zero_lt_succ N⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (N + 1))).Nonempty)
      fun k => if hP : P = 0 then 0 else
        Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hP⟩, Finset.mem_univ _⟩ fun p =>
          |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| /
            (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ))
  have hratio_bound : ∀ (π : Equiv.Perm (Fin N)) (k : Fin (N + 1)) (p : Fin P),
      |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| ≤
        ratio π * (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) := fun π k p => by
    have hP : P ≠ 0 := by have := p.2; omega
    have hden : 0 < 96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by positivity
    rw [← div_le_iff₀ hden]
    have h1 := Finset.le_sup' (f := fun k : Fin (N + 1) => if hP : P = 0 then (0 : ℝ) else
      Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hP⟩, Finset.mem_univ _⟩ fun p =>
        |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| /
          (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ))) (Finset.mem_univ k)
    dsimp only [ratio]
    rw [dite_eq_right hP] at h1
    exact (Finset.le_sup' (f := fun p : Fin P =>
      |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| /
        (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ))) (Finset.mem_univ p)).trans h1
  have hratio_le_iff : ∀ (π : Equiv.Perm (Fin N)) (M : ℝ), 0 ≤ M →
      (∀ (k : Fin (N + 1)) (p : Fin P),
        |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| ≤
          M * (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ))) →
      ratio π ≤ M := fun π M hM hbd => by
    refine Finset.sup'_le _ _ fun k _ => ?_
    split_ifs with hP
    · exact hM
    · refine Finset.sup'_le _ _ fun p _ => ?_
      have hden : 0 < 96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by positivity
      exact (div_le_iff₀ hden).mpr (hbd k p)
  have hratio_nn : ∀ π, 0 ≤ ratio π := fun π => by
    by_cases hP : P = 0
    · dsimp only [ratio]
      have := Finset.le_sup' (f := fun k : Fin (N + 1) => if hP : P = 0 then (0 : ℝ) else
        Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hP⟩, Finset.mem_univ _⟩ fun p =>
          |∑ j : Fin k.1, a' p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))| /
            (96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)))
        (Finset.mem_univ (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)))
      rw [dite_eq_left hP] at this; exact this
    · have p0 : Fin P := ⟨0, Nat.pos_of_ne_zero hP⟩
      have h := hratio_bound π ⟨0, Nat.zero_lt_succ N⟩ p0
      have hden : 0 < 96 * ((p0.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := by positivity
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hden
  obtain ⟨πStar, _, hπStar_min⟩ :=
    Finset.univ.exists_min_image ratio (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty)
  obtain ⟨ε, hε, hsig⟩ := (rank_zero_sign_walk hN (a := fun p i => a' p (πStar i)) (fun p i => ha'_le p (πStar i))).2
  let wVec : Fin N → (Fin P → ℝ) := fun i p => a' p (πStar i)
  have hwVec_sum : ∑ i : Fin N, wVec i = 0 := by
    ext p; simp only [wVec, Finset.sum_apply, Pi.zero_apply]
    exact (Equiv.sum_comp πStar (a' p)).trans (ha'_sum p)
  obtain ⟨τ, hτ⟩ := sign_split_abstract wVec hwVec_sum ε hε
  have hnext_le : ratio (τ.trans πStar) ≤ (ratio πStar + 1) / 2 := by
    refine hratio_le_iff (τ.trans πStar) ((ratio πStar + 1) / 2) (by linarith [hratio_nn πStar]) fun k p => ?_
    have hsum_filt : ∀ (r : ℕ) (hr : r ≤ N),
        ∑ i : Fin r, ε (Fin.castLE hr i) * a' p (πStar (Fin.castLE hr i)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i) := fun r hr =>
      Finset.sum_bij (fun (i : Fin r) _ => Fin.castLE hr i)
        (fun i _ => by simp [Fin.castLE])
        (fun i₁ _ i₂ _ h => Fin.castLE_injective hr h)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rcases hτ k.1 (Nat.le_of_lt_succ k.2) with hzero | ⟨r, hr, hpos⟩ | ⟨r, hr, hneg⟩
    · have ha0 : ∑ j : Fin k.1, a' p ((τ.trans πStar) (Fin.castLE (Nat.le_of_lt_succ k.2) j)) = 0 := by
        simpa only [wVec, Finset.sum_apply, Pi.zero_apply, Equiv.trans_apply] using congrFun hzero p
      rw [ha0, abs_zero]; have := hratio_nn πStar; positivity
    · have ha_eq : ∑ j : Fin k.1, a' p ((τ.trans πStar) (Fin.castLE (Nat.le_of_lt_succ k.2) j)) =
          (1 / 2 : ℝ) * ((∑ i : Fin r, a' p (πStar (Fin.castLE hr i))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i)) := by
        have h := congrFun hpos p
        simpa only [wVec, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
          Equiv.trans_apply, ← hsum_filt r hr] using h
      rw [ha_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hratio_bound πStar ⟨r, Nat.lt_succ_of_le hr⟩ p
      have h2 := hsig ⟨r, Nat.lt_succ_of_le hr⟩ p
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
    · have ha_eq : ∑ j : Fin k.1, a' p ((τ.trans πStar) (Fin.castLE (Nat.le_of_lt_succ k.2) j)) =
          -((1 / 2 : ℝ) * ((∑ i : Fin r, a' p (πStar (Fin.castLE hr i))) -
            ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < r), ε i * a' p (πStar i))) := by
        have h := congrFun hneg p
        simpa only [wVec, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul,
          Equiv.trans_apply, ← hsum_filt r hr] using h
      rw [ha_eq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hratio_bound πStar ⟨r, Nat.lt_succ_of_le hr⟩ p
      have h2 := hsig ⟨r, Nat.lt_succ_of_le hr⟩ p
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
  have hle1 : ratio πStar ≤ 1 := by
    have := (hπStar_min (τ.trans πStar) (Finset.mem_univ _)).trans hnext_le; linarith
  refine ⟨πStar, fun k p => ?_⟩
  have hscale : (∑ j : Fin k.1, a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
      ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i =
      2 * ∑ j : Fin k.1, a' p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) := by
    dsimp only [a', abar]
    conv_rhs => rw [Finset.mul_sum]
    have hsum_eq : ∑ j : Fin k.1,
        (2 : ℝ) * ((1 / 2 : ℝ) * (a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ * ∑ i : Fin N, a p i)) =
          ∑ j : Fin k.1, (a p (πStar (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - (N : ℝ)⁻¹ * ∑ i : Fin N, a p i) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := (hratio_bound πStar k p).trans
    (mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ 96 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)))
  linarith

/-- **Large-dimension quantitative sharpening of Proposition 5 (`prop_local_large_d`)**:
when `2500000 ≤ Real.logb 2 (d : ℝ)` (and `s ≥ 0`, `s ≤ 2 b^6 d`), the local representative
bounds hold with explicit polynomial constants `(10 : ℝ) ^ (17 : ℕ)` for `extSeminorm`,
`(10 : ℝ) ^ (51 : ℕ)` for mean pairing, and `(10 : ℝ) ^ (14 : ℕ)` for row sums (instead of
`C_local`, which absorbs the bounded-dimension regime `log_2 d < 2500000`)! Used directly in
Section 8 (`Prior.lean`) and Sections 10–14 whenever `d` is super-constant. -/
theorem prop_local_large_d {d m : ℕ} (hd : 1 ≤ d) (hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ))
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    {N : ℕ} (hN : 1 ≤ N)
    (hs_le : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ))
    (hℓ_le : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : ℕ → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    (∀ (ξ : Fin N → ℝ), (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) →
      ∃ (x : Fin N → ℝ) (e : Fin m → ℝ),
        (∀ i, x i = 0 ∨ x i = 1) ∧
        e ∈ H ∧
        e - (∑ i : Fin N, (x i - ξ i) • v i) ∈ K ∧
        extSeminorm E e ≤ (10 : ℝ) ^ (17 : ℕ) * Real.sqrt (s : ℝ) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
            (10 : ℝ) ^ (51 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
        (∀ p : ℕ, |∑ i : Fin N, (x i - ξ i) * a p i| ≤ (10 : ℝ) ^ (14 : ℕ) * ((p + 1 : ℝ)) ^ 2) ∧
        (s = 0 → e = 0)) ∧
    ((s = 0 ∨ (localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ)) →
      ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
        ∀ k : Fin (N + 1),
          e k ∈ H ∧
          e k - ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) ∈ K ∧
          extSeminorm E (e k) ≤ (10 : ℝ) ^ (17 : ℕ) * Real.sqrt (s : ℝ) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e k))| ≤
              (10 : ℝ) ^ (51 : ℕ) * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
          (∀ p : ℕ,
            |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
              (10 : ℝ) ^ (14 : ℕ) * ((p + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) ∧
          (s = 0 → e k = 0)) := by
  intro s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  by_cases hs0 : s = 0
  · have hH_eq_K : ∀ w ∈ H, w ∈ K := fun w hw => by
      obtain ⟨_, _, _, _, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
      obtain ⟨y, z, hyz⟩ := hsurj w hw
      have hy0 : y = 0 := funext fun i => Fin.elim0 (hs0 ▸ i)
      rw [← hyz, hy0, Matrix.mulVec_zero, zero_add]; exact hW_mem z
    constructor
    · intro ξ hξ
      have hfin : ∀ P : ℕ, ∃ x : Fin N → Bool,
          ∀ p : Fin P, |∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - ξ i) * a p.1 i| ≤
            96 * ((p.1 + 1 : ℝ)) ^ 2 := fun P => by
        obtain ⟨xR, _, hxR, _, hrow⟩ := endpoint_round_of_oracle hd E hKH hb0 hν
          (v := v) (a := fun (p : Fin P) i => a p.1 i)
          (C_Λ := 0) (C_cap := 0) (C_cost := 0) (C_row := 96)
          le_rfl le_rfl le_rfl (by norm_num)
          (fun M hM _ ι => by
            obtain ⟨ε, hε, hrow'⟩ := (rank_zero_sign_walk hM (a := fun (p : Fin P) j => a p.1 (ι j))
              (fun p j => ha p.1 (ι j))).1
            refine ⟨ε, 0, hε, ?_, hrow'⟩
            have h0 := goodRep_zero hd E hKH hb0 hν le_rfl le_rfl le_rfl
            exact ⟨h0.1, by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sum_mem fun j _ => H.smul_mem _ (hvH _))),
              h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩)
          ξ hξ
        refine ⟨fun i => decide (xR i = 1), fun p => ?_⟩
        have hxe : ∀ i, (if decide (xR i = 1) then (1 : ℝ) else 0) = xR i := fun i => by
          rcases hxR i with h0 | h1
          · simp [h0]
          · simp [h1]
        simpa only [hxe] using hrow p
      choose xSeq hxSeq using hfin
      obtain ⟨x₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite xSeq
      let xR : Fin N → ℝ := fun i => if x₀ i then 1 else 0
      refine ⟨xR, 0, fun i => by dsimp only [xR]; split_ifs <;> simp, H.zero_mem,
        by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sum_mem fun i _ => H.smul_mem _ (hvH i))),
        by rw [(extSeminorm_props E).2.1]; positivity,
        fun {μ} hμ => by
          rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
          exact div_nonneg (mul_nonneg (by positivity) (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _),
        fun p => ?_, fun _ => rfl⟩
      have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
      have h := hxSeq (φ (p + 1)) ⟨p, hlt⟩
      rw [hφ_eq (p + 1)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    · intro _
      have hfin : ∀ P : ℕ, ∃ π : Equiv.Perm (Fin N),
          ∀ (k : Fin (N + 1)) (p : Fin P),
            |(∑ j : Fin k.1, a p.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p.1 i| ≤
              192 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := fun P =>
        prefix_order_rank_zero hN (a := fun (p : Fin P) i => a p.1 i) (fun p i => ha p.1 i)
      choose πSeq hπSeq using hfin
      obtain ⟨π₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite πSeq
      refine ⟨π₀, fun _ => 0, fun k => ⟨H.zero_mem,
        by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sub_mem (H.sum_mem fun j _ => hvH _) (H.smul_mem _ (H.sum_mem fun i _ => hvH _)))),
        by rw [(extSeminorm_props E).2.1]; positivity,
        fun {μ} hμ => by
          rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
          exact div_nonneg (mul_nonneg (by positivity) (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _),
        fun p => ?_, fun _ => rfl⟩⟩
      have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
      have h := hπSeq (φ (p + 1)) k ⟨p, hlt⟩
      rw [hφ_eq (p + 1)] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (Real.sqrt_nonneg _))
  · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
    let C_Λ_end : ℝ := (10 : ℝ) ^ (15 : ℕ) * Real.sqrt (s : ℝ)
    let C_Λ_ord : ℝ := (10 : ℝ) ^ (16 : ℕ) * Real.sqrt (s : ℝ)
    let C_cap0 : ℝ := 6 * (10 : ℝ) ^ (12 : ℕ)
    let C_cost0 : ℝ := (10 : ℝ) ^ (50 : ℕ)
    let C_row0 : ℝ := 24 * (10 : ℝ) ^ (12 : ℕ)
    have hσ_pos : ∀ j : Fin d, 0 < localSigma b (lawU ν) j := fun j => by
      unfold localSigma; exact div_pos (mul_pos hb0 (Real.sqrt_pos.mpr hd_pos)) (sq_pos_of_pos (priceG_pos (hu j)))
    let σ_max : ℝ := (Finset.univ.sup fun j : Fin d => (⟨localSigma b (lawU ν) j, (hσ_pos j).le⟩ : NNReal)).1
    constructor
    · intro ξ hξ
      have hfin : ∀ P : ℕ, ∃ (x : Fin N → Bool) (e : Fin m → ℝ),
          let xR : Fin N → ℝ := fun i => if x i then 1 else 0
          GoodRep E K H b ν C_Λ_end C_cap0 C_cost0 (∑ i : Fin N, (xR i - ξ i) • v i) e ∧
          ∀ p : Fin P, |∑ i : Fin N, (xR i - ξ i) * a p.1 i| ≤ C_row0 * ((p.1 + 1 : ℝ)) ^ 2 := fun P => by
        obtain ⟨xR, e, hxR, he, hrow⟩ := endpoint_round_of_oracle hd E hKH hb0 hν
          (v := v) (a := fun (p : Fin P) i => a p.1 i)
          (C_Λ := C_Λ_end) (C_cap := C_cap0) (C_cost := C_cost0) (C_row := C_row0)
          (by positivity) (by positivity) (by positivity) (by positivity)
          (fun M hM hMN ι => by
            have hℓM : (localEll M : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) := by
              have hle : localEll M ≤ localEll N :=
                Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (by positivity)
                  (by exact_mod_cast (by omega : 2 + M ≤ 2 + N)))
              exact (by exact_mod_cast hle : (localEll M : ℝ) ≤ (localEll N : ℝ)).trans hℓ_le
            obtain ⟨ε, e', hε, heH, heK, heΛ, heCap, hePair, hrow'⟩ :=
              (local_walk_sign_pos_rank hd hM hd_large E hKH hs_pos hb_lo hb1 hs_le hν hℓM
                (fun j => hvH (ι j)) (fun j => hv_norm (ι j)) (a := fun (p : Fin P) j => a p.1 (ι j))
                (fun p j => ha p.1 (ι j))).1
            exact ⟨ε, e', hε, ⟨heH, heK, heΛ, heCap, hePair⟩, hrow'⟩)
          ξ hξ
        refine ⟨fun i => decide (xR i = 1), e, ?_, ?_⟩
        · have hxe : ∀ i, (if decide (xR i = 1) then (1 : ℝ) else 0) = xR i := fun i => by
            rcases hxR i with h0 | h1
            · simp [h0]
            · simp [h1]
          simpa only [hxe] using he
        · intro p
          have hxe : ∀ i, (if decide (xR i = 1) then (1 : ℝ) else 0) = xR i := fun i => by
            rcases hxR i with h0 | h1
            · simp [h0]
            · simp [h1]
          simpa only [hxe] using hrow p
      choose xSeq eSeq heSeq hrowSeq using hfin
      obtain ⟨x₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite xSeq
      have hcomp := isCompact_extBound E (C_cap0 * σ_max) C_Λ_end
      have hmem : ∀ k, eSeq (φ k) ∈ {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ C_cap0 * σ_max) ∧ extSeminorm E e ≤ C_Λ_end} := fun k =>
        ⟨fun j => ((heSeq (φ k)).2.2.2.1 j).trans (mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun j : Fin d => (⟨localSigma b (lawU ν) j, (hσ_pos j).le⟩ : NNReal)) (Finset.mem_univ j))
          (by positivity)), (heSeq (φ k)).2.2.1⟩
      obtain ⟨e₀, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hmem
      let xR : Fin N → ℝ := fun i => if x₀ i then 1 else 0
      have he₀ : GoodRep E K H b ν C_Λ_end C_cap0 C_cost0 (∑ i : Fin N, (xR i - ξ i) • v i) e₀ :=
        goodRep_of_tendsto tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hψ_lim
          fun k => by have h := heSeq (φ (ψ k)); rw [hφ_eq (ψ k)] at h; exact h
      refine ⟨xR, e₀, fun i => by dsimp only [xR]; split_ifs <;> simp, he₀.1, he₀.2.1,
        he₀.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)),
        fun {μ} hμ => (he₀.2.2.2.2 hμ).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C_cost0]; norm_num) (costCb_nonneg hd E hb0 hKH hν hμ))
          (Real.sqrt_nonneg _)),
        fun p => ?_, fun h0 => (hs0 h0).elim⟩
      have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
      have h := hrowSeq (φ (p + 1)) ⟨p, hlt⟩
      rw [hφ_eq (p + 1)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_row0]; norm_num) (sq_nonneg _))
    · intro hrank_or
      have hrank : (localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ) := hrank_or.resolve_left hs0
      have hfin : ∀ P : ℕ, ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
          ∀ k : Fin (N + 1),
            GoodRep E K H b ν (2 * C_Λ_ord) (2 * C_cap0) (2 * C_cost0)
              ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
                ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) (e k) ∧
            ∀ p : Fin P,
              |(∑ j : Fin k.1, a p.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
                ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p.1 i| ≤
                (2 * C_row0) * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := fun P =>
        prefix_order_of_oracle_pos_rank hd hN E hKH hs_pos hb0 hb1 hν hvH hv_norm
          (a := fun (p : Fin P) i => a p.1 i) (fun p i => ha p.1 i)
          (C_Λ := C_Λ_ord) (C_cap := C_cap0) (C_cost := C_cost0) (C_row := C_row0)
          (by positivity) (by positivity) (by positivity) (by positivity)
          fun w r hwH hw_norm hr => by
            obtain ⟨ε, e', hε, hpref⟩ :=
              (local_walk_sign_pos_rank hd hN hd_large E hKH hs_pos hb_lo hb1 hs_le hν hℓ_le
                hwH hw_norm hr).2 hrank
            exact ⟨ε, e', hε, fun k => let hk := hpref k; ⟨⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1⟩, hk.2.2.2.2.2⟩⟩
      choose πSeq eSeq hSeq using hfin
      obtain ⟨π₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite πSeq
      have he_lim_ex : ∀ k : Fin (N + 1), ∃ e₀ : Fin m → ℝ,
          GoodRep E K H b ν (2 * C_Λ_ord) (2 * C_cap0) (2 * C_cost0)
            ((∑ j : Fin k.1, v (π₀ (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) e₀ := fun k => by
        have hcomp := isCompact_extBound E ((2 * C_cap0) * σ_max) (2 * C_Λ_ord)
        have hmem : ∀ n, eSeq (φ n) k ∈
            {e : Fin m → ℝ | (∀ j : Fin d, |E.V.mulVec e j| ≤ (2 * C_cap0) * σ_max) ∧ extSeminorm E e ≤ 2 * C_Λ_ord} := fun n =>
          ⟨fun j => ((hSeq (φ n) k).1.2.2.2.1 j).trans (mul_le_mul_of_nonneg_left
            (Finset.le_sup (f := fun j : Fin d => (⟨localSigma b (lawU ν) j, (hσ_pos j).le⟩ : NNReal)) (Finset.mem_univ j))
            (by positivity)), (hSeq (φ n) k).1.2.2.1⟩
        obtain ⟨e₀, _, ψ, _, hψ_lim⟩ := hcomp.tendsto_subseq hmem
        exact ⟨e₀, goodRep_of_tendsto tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
          tendsto_const_nhds hψ_lim fun n => by
            have h := (hSeq (φ (ψ n)) k).1; rw [hφ_eq (ψ n)] at h; exact h⟩
      choose e₀ he₀ using he_lim_ex
      refine ⟨π₀, e₀, fun k => ⟨(he₀ k).1, (he₀ k).2.1,
        (he₀ k).2.2.1.trans (by
          have h1 : 2 * C_Λ_ord = (2 * (10 : ℝ) ^ (16 : ℕ)) * Real.sqrt (s : ℝ) := by dsimp only [C_Λ_ord]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)),
        fun {μ} hμ => ((he₀ k).2.2.2.2 hμ).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C_cost0]; norm_num)
            (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _)),
        fun p => ?_, fun h0 => (hs0 h0).elim⟩⟩
      have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
      have h := (hSeq (φ (p + 1)) k).2 ⟨p, hlt⟩
      rw [hφ_eq (p + 1)] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_row0]; norm_num) (sq_nonneg _))
        (Real.sqrt_nonneg _))

private lemma extStarNorm_sum_le {d m : ℕ} {ι : Type*} [DecidableEq ι]
    (E : ExtSpace d m) (S : Finset ι) (f : ι → (Fin m → ℝ)) :
    extStarNorm E (∑ i ∈ S, f i) ≤ ∑ i ∈ S, extStarNorm E (f i) := by
  obtain ⟨_, hsmul, htri, _⟩ := extStarNorm_props E
  induction S using Finset.induction with
  | empty =>
    have h0 : extStarNorm E 0 = 0 := by have := hsmul 0 0; simpa using this
    simp [h0]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (htri _ _).trans (add_le_add le_rfl ih)

/-- Helper for `prop_local`: Regime C (bounded dimension `log_2 d < 2500000`, `s ≥ 1`). -/
private theorem prop_local_bounded_d {d m N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd_small : Real.logb 2 (d : ℝ) < 2500000)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (hs_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    (hℓ_le : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ))
    {v : Fin N → (Fin m → ℝ)} (hvH : ∀ i, v i ∈ H) (hv_norm : ∀ i, extStarNorm E (v i) ≤ 1)
    {a : ℕ → Fin N → ℝ} (ha : ∀ p i, |a p i| ≤ 1) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    (∀ (ξ : Fin N → ℝ), (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) →
      ∃ (x : Fin N → ℝ) (e : Fin m → ℝ),
        (∀ i, x i = 0 ∨ x i = 1) ∧
        e ∈ H ∧
        e - (∑ i : Fin N, (x i - ξ i) • v i) ∈ K ∧
        extSeminorm E e ≤ C_local * Real.sqrt (s : ℝ) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
            C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
        (∀ p : ℕ, |∑ i : Fin N, (x i - ξ i) * a p i| ≤ C_local * ((p + 1 : ℝ)) ^ 2) ∧
        (s = 0 → e = 0)) ∧
    ((s = 0 ∨ (localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ)) →
      ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
        ∀ k : Fin (N + 1),
          e k ∈ H ∧
          e k - ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) ∈ K ∧
          extSeminorm E (e k) ≤ C_local * Real.sqrt (s : ℝ) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e k))| ≤
              C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
          (∀ p : ℕ, |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
            C_local * ((p + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) ∧
          (s = 0 → e k = 0)) := by
  intro s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs0 : s ≠ 0 := by omega
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt h1
  have hℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (localEll N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (localEll N : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) (localEll_ge_two hN)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (localEll N : ℝ) := Real.sqrt_le_sqrt h2
  have hu : ∀ j : Fin d, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith only [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hcost_ge1 : ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ → 1 ≤ costCb E b H K ν μ := fun {μ} hμ => by
    unfold costCb
    have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
    have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) = (s : ℝ) := by
      have hcast : (s : ℝ) + (Module.finrank ℝ K : ℝ) = (Module.finrank ℝ H : ℝ) := by exact_mod_cast hfr
      linarith only [hcast]
    rw [hsub]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
      rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
      exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
    have h1 : 1 ≤ b ^ (-2 : ℤ) * (s : ℝ) := by nlinarith only [hb_inv, hs1]
    have hΔ_nn : 0 ≤ extDelta E H K (lawU ν) := (extGamma_mono_subspace hd E hKH hu).2
    have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
    linarith only [h1, mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)]
  have hsd_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (1250000 : ℝ) := by
    have hd_lt : (d : ℝ) < (2 : ℝ) ^ (2500000 : ℝ) := by
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hd_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd_small
    have hsq : ((2 : ℝ) ^ (1250000 : ℝ)) ^ 2 = (2 : ℝ) ^ (2500000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hrt := Real.sqrt_le_sqrt (hd_lt.le.trans_eq hsq.symm)
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ ((2500003 : ℝ) ^ (270 : ℕ)) := by
    have hlog2d : 2 + Real.logb 2 (2 * (d : ℝ)) ≤ 2500003 := by
      rw [Real.logb_mul (by norm_num) hd_pos.ne', Real.logb_self_eq_one (by norm_num)]
      linarith only [hd_small]
    have hℓ_bd : (localEll N : ℝ) ≤ (2500003 : ℝ) ^ (270 : ℕ) :=
      hℓ_le.trans (pow_le_pow_left₀ (by
        have hlg : 0 ≤ Real.logb 2 (2 * (d : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith only [hd1])
        linarith only [hlg]) hlog2d 270)
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ (localEll N : ℝ) := by
      rw [Real.rpow_natCast]
      have h := two_add_N_le_two_pow_localEll N
      have hcast : (2 + N : ℝ) ≤ (2 : ℝ) ^ localEll N := by exact_mod_cast h
      linarith only [hcast]
    exact h2N.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ_bd)
  have h4N_sd : 4 * (N : ℝ) * Real.sqrt (d : ℝ) ≤ C_local := by
    have hstep : ∀ x : ℝ, (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ x * (2 : ℝ) ^ (1250000 : ℝ) ≤ (2 : ℝ) ^ (x + 2000000) := fun x => by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [])
    unfold C_local
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    calc 4 * (N : ℝ) * Real.sqrt (d : ℝ)
        ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((2500003 : ℝ) ^ (270 : ℕ)) * (2 : ℝ) ^ (1250000 : ℝ) := by
          rw [h4]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hN_le (by positivity)) hsd_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ ((2500003 : ℝ) ^ (270 : ℕ) + 2000000) := hstep _
  have h2N_le_C : 2 * (N : ℝ) ≤ C_local := by
    have hsd1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd1
    nlinarith only [h4N_sd, hsd1, hN_pos]
  have hraw_ok : ∀ (e : Fin m → ℝ), extStarNorm E e ≤ 2 * (N : ℝ) →
      extSeminorm E e ≤ C_local * Real.sqrt (s : ℝ) ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
          C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ) := fun e he => by
    refine ⟨((le_max_right _ _).trans he).trans (by nlinarith only [h2N_le_C, hs_ge1, C_local_pos]), fun {μ} hμ => ?_⟩
    have hVe : ∀ j : Fin d, |E.V.mulVec e j| ≤ 2 * (N : ℝ) :=
      (extOutputInf_le_iff (by positivity)).mp ((le_max_left _ _).trans he)
    have hsum_m : ∑ j : Fin d, |lawMean μ j - lawMean ν j| ≤ 2 := by
      have hsum1 : ∀ {p : Fin d × Bool → ℝ}, IsProbVec p → ∑ j : Fin d, |lawMean p j| ≤ 1 := fun {p} hp => by
        calc ∑ j : Fin d, |p (j, true) - p (j, false)|
            ≤ ∑ j : Fin d, (p (j, true) + p (j, false)) := Finset.sum_le_sum fun j _ => by
              rw [abs_le]; constructor <;> linarith only [hp.1 (j, true), hp.1 (j, false)]
          _ = ∑ x : Fin d × Bool, p x := by rw [Fintype.sum_prod_type]; simp
          _ = 1 := hp.2
      calc ∑ j : Fin d, |lawMean μ j - lawMean ν j|
          ≤ ∑ j : Fin d, (|lawMean μ j| + |lawMean ν j|) := Finset.sum_le_sum fun j _ => abs_sub _ _
        _ = (∑ j : Fin d, |lawMean μ j|) + (∑ j : Fin d, |lawMean ν j|) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := add_le_add (hsum1 hμ) (hsum1 hν)
        _ = 2 := by norm_num
    have hdot : |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤ 4 * (N : ℝ) := by
      unfold dotProduct
      calc |∑ j : Fin d, (lawMean μ j - lawMean ν j) * E.V.mulVec e j|
          ≤ ∑ j : Fin d, |lawMean μ j - lawMean ν j| * |E.V.mulVec e j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_); rw [abs_mul]
        _ ≤ ∑ j : Fin d, |lawMean μ j - lawMean ν j| * (2 * (N : ℝ)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVe j) (abs_nonneg _)
        _ = (∑ j : Fin d, |lawMean μ j - lawMean ν j|) * (2 * (N : ℝ)) := (Finset.sum_mul ..).symm
        _ ≤ 2 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_right hsum_m (by positivity)
        _ = 4 * (N : ℝ) := by ring
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hd_pos)]
    calc |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| * Real.sqrt (d : ℝ)
        ≤ (4 * (N : ℝ)) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_right hdot (Real.sqrt_nonneg _)
      _ ≤ C_local * 1 := by linarith only [h4N_sd]
      _ ≤ C_local * costCb E b H K ν μ := mul_le_mul_of_nonneg_left (hcost_ge1 hμ) C_local_pos.le
  obtain ⟨hN_nn, hN_smul, hN_tri, hN_neg⟩ := extStarNorm_props E
  constructor
  · intro ξ hξ
    let e : Fin m → ℝ := ∑ i : Fin N, ((0 : ℝ) - ξ i) • v i
    have he_norm : extStarNorm E e ≤ 2 * (N : ℝ) := by
      dsimp only [e]
      calc extStarNorm E (∑ i : Fin N, ((0 : ℝ) - ξ i) • v i)
          ≤ ∑ i : Fin N, extStarNorm E (((0 : ℝ) - ξ i) • v i) :=
            extStarNorm_sum_le E Finset.univ (fun i => ((0 : ℝ) - ξ i) • v i)
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [hN_smul, zero_sub, abs_neg, abs_of_nonneg (hξ i).1]
            exact (mul_le_mul (hξ i).2 (hv_norm i) (hN_nn _) zero_le_one).trans_eq (mul_one 1)
        _ = (N : ℝ) := by simp
        _ ≤ 2 * (N : ℝ) := by linarith only [hN_pos]
    obtain ⟨heΛ, hePair⟩ := hraw_ok e he_norm
    refine ⟨fun _ => 0, e, fun _ => Or.inl rfl, H.sum_mem fun i _ => H.smul_mem _ (hvH i),
      by rw [sub_self]; exact K.zero_mem, heΛ, hePair, fun p => ?_, fun h0 => (hs0 h0).elim⟩
    have hp1 : (1 : ℝ) ≤ ((p + 1 : ℝ)) ^ 2 := by
      have hp0 : (1 : ℝ) ≤ (p + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) p]
      nlinarith only [hp0]
    calc |∑ i : Fin N, ((0 : ℝ) - ξ i) * a p i|
        ≤ ∑ i : Fin N, |((0 : ℝ) - ξ i) * a p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, zero_sub, abs_neg, abs_of_nonneg (hξ i).1]
          exact (mul_le_mul (hξ i).2 (ha p i) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = (N : ℝ) := by simp
      _ ≤ C_local * 1 := by linarith only [h2N_le_C, hN_pos]
      _ ≤ C_local * ((p + 1 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hp1 C_local_pos.le
  · intro _
    let e : Fin (N + 1) → (Fin m → ℝ) := fun k =>
      (∑ j : Fin k.1, v (Fin.castLE (Nat.le_of_lt_succ k.2) j)) - ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i
    refine ⟨Equiv.refl (Fin N), e, fun k => ?_⟩
    have hk_le : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hk_div1 : (k.1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk_le
    have he_norm : extStarNorm E (e k) ≤ 2 * (N : ℝ) := by
      dsimp only [e]; rw [sub_eq_add_neg]
      have h1 : extStarNorm E (∑ j : Fin k.1, v (Fin.castLE (Nat.le_of_lt_succ k.2) j)) ≤ (N : ℝ) := by
        calc extStarNorm E _ ≤ ∑ j : Fin k.1, extStarNorm E (v (Fin.castLE (Nat.le_of_lt_succ k.2) j)) :=
              extStarNorm_sum_le E Finset.univ (fun j : Fin k.1 => v (Fin.castLE (Nat.le_of_lt_succ k.2) j))
          _ ≤ ∑ _j : Fin k.1, (1 : ℝ) := Finset.sum_le_sum fun j _ => hv_norm _
          _ = (k.1 : ℝ) := by simp
          _ ≤ (N : ℝ) := hk_le
      have h2 : extStarNorm E (-(((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i)) ≤ (N : ℝ) := by
        rw [hN_neg, hN_smul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
        have hsN : extStarNorm E (∑ i : Fin N, v i) ≤ (N : ℝ) := by
          calc extStarNorm E _ ≤ ∑ i : Fin N, extStarNorm E (v i) := extStarNorm_sum_le E Finset.univ v
            _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hv_norm i
            _ = (N : ℝ) := by simp
        exact (mul_le_mul hk_div1 hsN (hN_nn _) zero_le_one).trans_eq (one_mul _)
      exact (hN_tri _ _).trans (by linarith only [h1, h2])
    obtain ⟨heΛ, hePair⟩ := hraw_ok (e k) he_norm
    refine ⟨H.sub_mem (H.sum_mem fun j _ => hvH _) (H.smul_mem _ (H.sum_mem fun i _ => hvH _)),
      by dsimp only [e]; simp only [Equiv.refl_apply, sub_self]; exact K.zero_mem, heΛ, hePair, fun p => ?_,
      fun h0 => (hs0 h0).elim⟩
    have hp1 : (1 : ℝ) ≤ ((p + 1 : ℝ)) ^ 2 := by
      have hp0 : (1 : ℝ) ≤ (p + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) p]
      nlinarith only [hp0]
    have h1 : |∑ j : Fin k.1, a p (Fin.castLE (Nat.le_of_lt_succ k.2) j)| ≤ (N : ℝ) := by
      calc |∑ j : Fin k.1, a p (Fin.castLE (Nat.le_of_lt_succ k.2) j)|
          ≤ ∑ j : Fin k.1, |a p (Fin.castLE (Nat.le_of_lt_succ k.2) j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k.1, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha p _
        _ = (k.1 : ℝ) := by simp
        _ ≤ (N : ℝ) := hk_le
    have h2 : |((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤ (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
      have haN : |∑ i : Fin N, a p i| ≤ (N : ℝ) := by
        calc |∑ i : Fin N, a p i| ≤ ∑ i : Fin N, |a p i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => ha p i
          _ = (N : ℝ) := by simp
      exact (mul_le_mul hk_div1 haN (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp only [Equiv.refl_apply]
    calc |(∑ j : Fin k.1, a p (Fin.castLE (Nat.le_of_lt_succ k.2) j)) -
          ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i|
        ≤ |∑ j : Fin k.1, a p (Fin.castLE (Nat.le_of_lt_succ k.2) j)| +
          |((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| := abs_sub _ _
      _ ≤ 2 * (N : ℝ) := by linarith only [h1, h2]
      _ ≤ C_local * 1 * 1 := by linarith only [h2N_le_C]
      _ ≤ C_local * ((p + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp1 C_local_pos.le) hℓ_ge1 zero_le_one
            (mul_nonneg C_local_pos.le (sq_nonneg _))

/-- **Proposition 5 (`prop_local`, Local Representatives) — 100% UNCONDITIONAL FOR ALL `d ≥ 1`,
ALL `K ≤ H`, ALL `s ≥ 0` WITH `s ≤ 2 b^6 d`, ALL `N ≥ 1` WITH `ℓ ≤ (2 + log_2(2 d))^270`,
AND ARBITRARILY MANY (COUNTABLY INFINITE) ROWS `a : ℕ → Fin N → ℝ`!**
1. **Single input (`eq:one`)**: For any single `v ∈ H` (`‖v‖_* ≤ 1`), `∃ e ∈ H`, `e - v ∈ K`,
   `‖e‖_Λ ≤ C_local`, and `∀ μ, |(m(μ) - m(ν)) · V e| ≤ C_local * I_b / √d` (zero rank restriction).
2. **Endpoint rounding (`eq:local`)**: For any `ξ : Fin N → [0, 1]`, `∃ x : Fin N → {0, 1}` and
   `e ∈ H` with `e - ∑ (x_i - ξ_i) v_i ∈ K`, `‖e‖_Λ ≤ C_local √s`,
   `∀ μ, |(m(μ) - m(ν)) · V e| ≤ C_local * C_b / √d`, and `∀ p : ℕ, |∑ (x_i - ξ_i) a_{p,i}| ≤ C_local (p+1)^2`
   (with `e = 0` when `s = 0`).
3. **Simultaneous-prefix ordering (`eq:local`)**: If `s = 0 ∨ ℓ ≤ 2000 s^{1/12}`, then
   `∃ π : Equiv.Perm (Fin N)` and `e : Fin (N + 1) → Fin m → ℝ` such that EVERY centered prefix
   `∑_{j < k} v_{π j} - (k/N) ∑ v_i` has representative `e k` satisfying `eq:local` (`e k = 0` at `s = 0`),
   and EVERY centered row prefix satisfies `|∑_{j < k} a_{p, π j} - (k/N) ∑ a_{p, i}| ≤ C_local (p+1)^2 √ℓ`. -/
theorem prop_local {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    -- (0) Single input (`eq:one`):
    (∀ {v : Fin m → ℝ}, v ∈ H → extStarNorm E v ≤ 1 →
      ∃ e : Fin m → ℝ,
        e ∈ H ∧ e - v ∈ K ∧
        extSeminorm E e ≤ C_local ∧
        ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
            C_local * costIb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
    -- (1) & (2) Short-list rounding and ordering (`eq:local`):
    (∀ {N : ℕ} (_hN : 1 ≤ N),
      (s : ℝ) ≤ 2 * b ^ 6 * (d : ℝ) →
      (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) →
      ∀ {v : Fin N → (Fin m → ℝ)}, (∀ i, v i ∈ H) → (∀ i, extStarNorm E (v i) ≤ 1) →
      ∀ {a : ℕ → Fin N → ℝ}, (∀ p i, |a p i| ≤ 1) →
      (∀ (ξ : Fin N → ℝ), (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) →
        ∃ (x : Fin N → ℝ) (e : Fin m → ℝ),
          (∀ i, x i = 0 ∨ x i = 1) ∧
          e ∈ H ∧
          e - (∑ i : Fin N, (x i - ξ i) • v i) ∈ K ∧
          extSeminorm E e ≤ C_local * Real.sqrt (s : ℝ) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
              C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
          (∀ p : ℕ, |∑ i : Fin N, (x i - ξ i) * a p i| ≤ C_local * ((p + 1 : ℝ)) ^ 2) ∧
          (s = 0 → e = 0)) ∧
      ((s = 0 ∨ (localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ)) →
        ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
          ∀ k : Fin (N + 1),
            e k ∈ H ∧
            e k - ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) ∈ K ∧
            extSeminorm E (e k) ≤ C_local * Real.sqrt (s : ℝ) ∧
            (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
              |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e k))| ≤
                C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
            (∀ p : ℕ,
              |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
                ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
                C_local * ((p + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) ∧
            (s = 0 → e k = 0))) := by
  intro s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg hd_pos.le (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have hC_ge_50 : (50 : ℝ) ≤ C_local :=
    (by norm_num : (50 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ)).trans two_pow_200_le_C_local
  have hC_ge_10_50 : (2 * (10 : ℝ) ^ (50 : ℕ)) ≤ C_local :=
    (by norm_num : 2 * (10 : ℝ) ^ (50 : ℕ) ≤ (2 : ℝ) ^ (200 : ℕ)).trans two_pow_200_le_C_local
  constructor
  · -- (0) Single input: directly from `prop_local_single`!
    intro v hvH hv_norm
    obtain ⟨e, heH, heK, heΛ, hePair⟩ := prop_local_single hd E hKH hb_lo hb1 hν hvH hv_norm
    refine ⟨e, heH, heK, heΛ.trans hC_ge_50, fun {μ} hμ => (hePair hμ).trans ?_⟩
    have hcost_nn : 0 ≤ costIb E b H K ν μ := by
      unfold costIb
      have h1 : 0 ≤ b ^ (-2 : ℤ) := by positivity
      have h2 : 0 ≤ extGamma E H (lawU ν) - extGamma E K (lawU ν) := by
        linarith [(extGamma_mono_subspace hd E hKH hu).1]
      have h3 : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
      exact add_nonneg h1 (mul_nonneg hb0.le (add_nonneg h2 h3))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [show (10 : ℝ) ^ (30 : ℕ) ≤ 2 * (10 : ℝ) ^ (50 : ℕ) by norm_num]) hcost_nn)
      (Real.sqrt_nonneg _)
  · -- (1) & (2): Split into `s = 0`, bounded `d` (`s ≥ 1, log_2 d < 2500000`), and large `d` (`s ≥ 1, log_2 d ≥ 2500000`)!
    intro N hN hs_le hℓ_le v hvH hv_norm a ha
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hℓ_ge1 : (1 : ℝ) ≤ Real.sqrt (localEll N : ℝ) := by
      have h2 : (1 : ℝ) ≤ (localEll N : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) (localEll_ge_two hN)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (localEll N : ℝ) := Real.sqrt_le_sqrt h2
    by_cases hs0 : s = 0
    · -- **Regime A: Rank zero (`s = 0`, so `K = H`, representative `e = 0`)!**
      have hH_eq_K : ∀ w ∈ H, w ∈ K := fun w hw => by
        obtain ⟨_, _, _, _, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
        obtain ⟨y, z, hyz⟩ := hsurj w hw
        have hy0 : y = 0 := funext fun i => Fin.elim0 (hs0 ▸ i)
        rw [← hyz, hy0, Matrix.mulVec_zero, zero_add]; exact hW_mem z
      constructor
      · intro ξ hξ
        -- Finite-`P` endpoint rounding via `rank_zero_sign_walk`, then pigeonhole lift to `ℕ`!
        have hfin : ∀ P : ℕ, ∃ x : Fin N → Bool,
            ∀ p : Fin P, |∑ i : Fin N, ((if x i then (1 : ℝ) else 0) - ξ i) * a p.1 i| ≤
              96 * ((p.1 + 1 : ℝ)) ^ 2 := fun P => by
          obtain ⟨xR, _, hxR, _, hrow⟩ := endpoint_round_of_oracle hd E hKH hb0 hν
            (v := v) (a := fun (p : Fin P) i => a p.1 i)
            (C_Λ := 0) (C_cap := 0) (C_cost := 0) (C_row := 96)
            le_rfl le_rfl le_rfl (by norm_num)
            (fun M hM _ ι => by
              obtain ⟨ε, hε, hrow'⟩ := (rank_zero_sign_walk hM (a := fun (p : Fin P) j => a p.1 (ι j))
                (fun p j => ha p.1 (ι j))).1
              refine ⟨ε, 0, hε, ?_, hrow'⟩
              have h0 := goodRep_zero hd E hKH hb0 hν le_rfl le_rfl le_rfl
              exact ⟨h0.1, by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sum_mem fun j _ => H.smul_mem _ (hvH _))),
                h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩)
            ξ hξ
          refine ⟨fun i => decide (xR i = 1), fun p => ?_⟩
          have hxe : ∀ i, (if decide (xR i = 1) then (1 : ℝ) else 0) = xR i := fun i => by
            rcases hxR i with h0 | h1
            · simp [h0]
            · simp [h1]
          simpa only [hxe] using hrow p
        choose xSeq hxSeq using hfin
        obtain ⟨x₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite xSeq
        let xR : Fin N → ℝ := fun i => if x₀ i then 1 else 0
        refine ⟨xR, 0, fun i => by dsimp only [xR]; split_ifs <;> simp, H.zero_mem,
          by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sum_mem fun i _ => H.smul_mem _ (hvH i))),
          by rw [(extSeminorm_props E).2.1]; positivity,
          fun {μ} hμ => by
            rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
            exact div_nonneg (mul_nonneg C_local_pos.le (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _),
          fun p => ?_, fun _ => rfl⟩
        have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
        have h := hxSeq (φ (p + 1)) ⟨p, hlt⟩
        rw [hφ_eq (p + 1)] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hC_ge_10_50]) (sq_nonneg _))
      · intro _
        -- Finite-`P` ordering via `prefix_order_rank_zero`, then pigeonhole lift to `ℕ`!
        have hfin : ∀ P : ℕ, ∃ π : Equiv.Perm (Fin N),
            ∀ (k : Fin (N + 1)) (p : Fin P),
              |(∑ j : Fin k.1, a p.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
                ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p.1 i| ≤
                192 * ((p.1 + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ) := fun P =>
          prefix_order_rank_zero hN (a := fun (p : Fin P) i => a p.1 i) (fun p i => ha p.1 i)
        choose πSeq hπSeq using hfin
        obtain ⟨π₀, φ, hφ_mono, hφ_eq⟩ := exists_const_subseq_of_finite πSeq
        refine ⟨π₀, fun _ => 0, fun k => ⟨H.zero_mem,
          by rw [zero_sub]; exact K.neg_mem (hH_eq_K _ (H.sub_mem (H.sum_mem fun j _ => hvH _) (H.smul_mem _ (H.sum_mem fun i _ => hvH _)))),
          by rw [(extSeminorm_props E).2.1]; positivity,
          fun {μ} hμ => by
            rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
            exact div_nonneg (mul_nonneg C_local_pos.le (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _),
          fun p => ?_, fun _ => rfl⟩⟩
        have hlt : p < φ (p + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hφ_mono.id_le (p + 1))
        have h := hπSeq (φ (p + 1)) k ⟨p, hlt⟩
        rw [hφ_eq (p + 1)] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hC_ge_10_50]) (sq_nonneg _)) (Real.sqrt_nonneg _))
    · -- **Positive rank (`s ≥ 1`)!**
      have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
        have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt h1
      have hcost_ge1 : ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ → 1 ≤ costCb E b H K ν μ := fun {μ} hμ => by
        unfold costCb
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) = (s : ℝ) := by
          have : (s : ℝ) + (Module.finrank ℝ K : ℝ) = (Module.finrank ℝ H : ℝ) := by exact_mod_cast hfr
          linarith
        rw [hsub]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
          rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
          exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
        have h1 : 1 ≤ b ^ (-2 : ℤ) * (s : ℝ) := by nlinarith only [hb_inv, hs1]
        have hΔ_nn : 0 ≤ extDelta E H K (lawU ν) := (extGamma_mono_subspace hd E hKH hu).2
        have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
        linarith only [h1, mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)]
      by_cases hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ)
      · -- **Regime B: Large dimension (`log_2 d ≥ 2500000`, `s ≥ 1`) — directly from `prop_local_large_d`!**
        have hC_ge_10_51 : (10 : ℝ) ^ (51 : ℕ) ≤ C_local :=
          (by norm_num : (10 : ℝ) ^ (51 : ℕ) ≤ (2 : ℝ) ^ (200 : ℕ)).trans two_pow_200_le_C_local
        have hC_ge_10_17 : (10 : ℝ) ^ (17 : ℕ) ≤ C_local :=
          (by norm_num : (10 : ℝ) ^ (17 : ℕ) ≤ (10 : ℝ) ^ (51 : ℕ)).trans hC_ge_10_51
        have hC_ge_10_14 : (10 : ℝ) ^ (14 : ℕ) ≤ C_local :=
          (by norm_num : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (51 : ℕ)).trans hC_ge_10_51
        obtain ⟨hround, hord⟩ := prop_local_large_d hd hd_large E hKH hb_lo hb1 hν hN hs_le hℓ_le hvH hv_norm ha
        constructor
        · intro ξ hξ
          obtain ⟨x, e, hx, heH, heK, heΛ, hePair, hrow, hz0⟩ := hround ξ hξ
          refine ⟨x, e, hx, heH, heK,
            heΛ.trans (mul_le_mul_of_nonneg_right hC_ge_10_17 (Real.sqrt_nonneg _)),
            fun {μ} hμ => (hePair hμ).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge_10_51 (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _)),
            fun p => (hrow p).trans (mul_le_mul_of_nonneg_right hC_ge_10_14 (sq_nonneg _)), hz0⟩
        · intro hrank_or
          obtain ⟨π, e, he⟩ := hord hrank_or
          refine ⟨π, e, fun k => ?_⟩
          obtain ⟨heH, heK, heΛ, hePair, hrow, hz0⟩ := he k
          exact ⟨heH, heK,
            heΛ.trans (mul_le_mul_of_nonneg_right hC_ge_10_17 (Real.sqrt_nonneg _)),
            fun {μ} hμ => (hePair hμ).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge_10_51 (costCb_nonneg hd E hb0 hKH hν hμ)) (Real.sqrt_nonneg _)),
            fun p => (hrow p).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge_10_14 (sq_nonneg _)) (Real.sqrt_nonneg _)), hz0⟩
      · -- **Regime C: Bounded dimension (`log_2 d < 2500000`, `s ≥ 1`) — directly from `prop_local_bounded_d`!**
        push Not at hd_large
        exact prop_local_bounded_d hd hN hd_large E hKH hb_lo hb1 hν hs_pos hℓ_le hvH hv_norm ha

end SharpSteinitz

