module

public import SharpSteinitz.SpencerDiscrepancy
public import SharpSteinitz.TreeEstimates
public import SharpSteinitz.IntervalBoxSpec

@[expose] public section

/-!
# SharpSteinitz.CyclicIntervalsUpper

Unconditional Lean 4 formalization of Theorem 10, Part 1 (`eq:intervals`, §15.1 of `main.tex`):
for every `d, n ≥ 1` and `v₁, ..., vₙ ∈ [-1, 1]^d` with mean `v̄`, there exists a permutation
`π` of `Fin n` such that every cyclic interval `I` of `k` positions (`0 ≤ k ≤ n`) satisfies
`‖∑_{i ∈ I} (v (π i) - v̄)‖_∞ ≤ C · F_d(min{k, n - k, d})`.
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Basic Properties of `intervalProfile` (`F_d`) and `spencerH` (`H_d`) -/

lemma intervalProfile_zero (d : ℕ) : SpecDefs.intervalProfile d 0 = 0 := by
  simp [SpecDefs.intervalProfile]

lemma intervalProfile_nonneg (d s : ℕ) : 0 ≤ SpecDefs.intervalProfile d s := by
  unfold SpecDefs.intervalProfile
  split_ifs
  · exact le_rfl
  · exact le_min (Nat.cast_nonneg s) (Real.sqrt_nonneg _)

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have hsq : (Real.sqrt x) ^ 2 ≤ x ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith [Real.sqrt_nonneg x]

lemma intervalProfile_self {d : ℕ} (hd : 1 ≤ d) :
    SpecDefs.intervalProfile d d = Real.sqrt (d : ℝ) := by
  unfold SpecDefs.intervalProfile
  rw [ite_eq_right (by omega)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv : Real.exp 1 * (d : ℝ) / (d : ℝ) = Real.exp 1 := by field_simp
  rw [hdiv, Real.log_exp, mul_one]
  exact min_eq_right (sqrt_le_self_of_one_le (by exact_mod_cast hd))

lemma log_exp_ratio_ge_one {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsd_r : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
  have he : Real.exp 1 ≤ Real.exp 1 * (d : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    nlinarith [Real.exp_pos (1 : ℝ)]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) he

lemma spencerH_le_sqrt_two_mul_sqrt_log {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    spencerH d s ≤
      Real.sqrt 2 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hs.trans hsd)
  have hlog1 := log_exp_ratio_ge_one hs hsd
  have hlog2 : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  have hlog_split : Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) =
      Real.log 2 + Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    have heq : 2 * Real.exp 1 * (d : ℝ) / (s : ℝ) = 2 * (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
  have hsq : (spencerH d s) ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)))) ^ 2 := by
    rw [spencerH_sq hs (by omega), mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (mul_nonneg hs_pos.le (by linarith)), hlog_split]
    nlinarith
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [spencerH_nonneg d s]

/-- `F_d` is monotone on `[0, d]`. -/
lemma intervalProfile_mono {d u v : ℕ} (huv : u ≤ v) (hvd : v ≤ d) :
    SpecDefs.intervalProfile d u ≤ SpecDefs.intervalProfile d v := by
  by_cases hu0 : u = 0
  · subst hu0; rw [intervalProfile_zero]; exact intervalProfile_nonneg d v
  have hu : 1 ≤ u := by omega
  have hv : 1 ≤ v := hu.trans huv
  have hud : u ≤ d := huv.trans hvd
  unfold SpecDefs.intervalProfile
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine min_le_min (by exact_mod_cast huv) ?_
  refine Real.sqrt_le_sqrt ?_
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hv.trans hvd)
  have hlogv := log_exp_ratio_ge_one hv hvd
  have hsplit : Real.exp 1 * (d : ℝ) / (u : ℝ) =
      (Real.exp 1 * (d : ℝ) / (v : ℝ)) * ((v : ℝ) / (u : ℝ)) := by field_simp
  have hlog_eq : Real.log (Real.exp 1 * (d : ℝ) / (u : ℝ)) =
      Real.log (Real.exp 1 * (d : ℝ) / (v : ℝ)) + Real.log ((v : ℝ) / (u : ℝ)) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hlog_vu : Real.log ((v : ℝ) / (u : ℝ)) ≤ (v : ℝ) / (u : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1 : (u : ℝ) * Real.log ((v : ℝ) / (u : ℝ)) ≤ (v : ℝ) - (u : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_vu hu_pos.le
    have hmul : (u : ℝ) * ((v : ℝ) / (u : ℝ) - 1) = (v : ℝ) - (u : ℝ) := by field_simp
    linarith
  have huv_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  rw [hlog_eq]
  nlinarith

/-- Strict half-size contraction on `[0, 2 d]`: if `2 r ≤ k ≤ 2 d`, then
`H_d(r) ≤ (15 / 16) · H_d(k)`. -/
lemma spencerH_half_le {d r k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d) (hrk : 2 * r ≤ k) :
    spencerH d r ≤ (15 : ℝ) / 16 * spencerH d k := by
  by_cases hr0 : r = 0
  · subst hr0; rw [spencerH_zero]; exact mul_nonneg (by norm_num) (spencerH_nonneg d k)
  have hr : 1 ≤ r := by omega
  have hrd : r ≤ 2 * d := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let t : ℝ := (r : ℝ) / (k : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_iff₀ hk_pos]
    have : 2 * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    linarith
  have hlogk : 1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) :=
    log_two_exp_ratio_ge_one hk hkd
  have hsplit : 2 * Real.exp 1 * (d : ℝ) / (r : ℝ) =
      (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) * (1 / t) := by
    dsimp only [t]; field_simp
  have hlog_eq : Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) =
      Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / t) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hlog2 : Real.log 2 ≤ 3 / 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 3 := by
      have he : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [sq_nonneg (Real.exp 1)]
    have h4 : 4 * Real.log 2 ≤ 3 := by
      calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((Real.exp 1) ^ 3) := Real.log_le_log (by norm_num) hpow
        _ = 3 := by rw [Real.log_pow, Real.log_exp]; norm_num
    linarith
  have hlog_inv_t : Real.log (1 / t) ≤ 1 / (2 * t) - 1 / 4 := by
    have hprod : 1 / t = 2 * (1 / (2 * t)) := by field_simp
    rw [hprod, Real.log_mul (by norm_num) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (2 * t) by positivity)
    linarith
  have hlog_inv_nn : 0 ≤ Real.log (1 / t) := by
    refine Real.log_nonneg ?_
    rw [one_le_div ht_pos]
    linarith
  have hsq : (spencerH d r) ^ 2 ≤ ((15 : ℝ) / 16 * spencerH d k) ^ 2 := by
    rw [spencerH_sq hr hrd, mul_pow, spencerH_sq hk hkd, hlog_eq]
    have hcomb : Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / t) ≤
        (1 + Real.log (1 / t)) * Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) := by
      nlinarith
    have hprod_le : t * (1 + Real.log (1 / t)) ≤ 7 / 8 := by
      have h1 : t * (1 + Real.log (1 / t)) ≤ t * (1 + (1 / (2 * t) - 1 / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : t * (1 + (1 / (2 * t) - 1 / 4)) = (3 : ℝ) / 4 * t + 1 / 2 := by
        field_simp; ring
      linarith
    have h78 : (7 : ℝ) / 8 ≤ ((15 : ℝ) / 16) ^ 2 := by norm_num
    have hr_eq : (r : ℝ) = t * (k : ℝ) := by dsimp only [t]; field_simp
    rw [hr_eq]
    calc t * (k : ℝ) * (Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) + Real.log (1 / t))
        ≤ t * (k : ℝ) * ((1 + Real.log (1 / t)) *
            Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (t * (1 + Real.log (1 / t))) *
            ((k : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ))) := by ring
      _ ≤ ((15 : ℝ) / 16) ^ 2 *
            ((k : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (hprod_le.trans h78) (by positivity)
  have hnn : 0 ≤ (15 : ℝ) / 16 * spencerH d k :=
    mul_nonneg (by norm_num) (spencerH_nonneg d k)
  nlinarith [spencerH_nonneg d r]

/-- Child scale inequalities for balanced splits `m / 3 ≤ u ≤ 2 m / 3` (`u ≤ m ≤ 2 d`):
`(u / m) H_d(m) ≤ (9 / 10) H_d(u)` and `H_d(m) ≤ 2 H_d(u)`. -/
lemma spencerH_child_bounds {d u m : ℕ} (hu : 1 ≤ u) (hmd : m ≤ 2 * d)
    (hlo : m ≤ 3 * u) (hhi : 3 * u ≤ 2 * m) :
    ((u : ℝ) / (m : ℝ)) * spencerH d m ≤ (9 : ℝ) / 10 * spencerH d u ∧
    spencerH d m ≤ 2 * spencerH d u := by
  have hm : 1 ≤ m := by omega
  have hum : u ≤ m := by omega
  have hud : u ≤ 2 * d := hum.trans hmd
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog_le : Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ)) ≤
      Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_left (by positivity) hu_pos (by exact_mod_cast hum)
  have hlog_u_pos : 0 < Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) := by
    linarith [log_two_exp_ratio_ge_one hu hud]
  have hlog_m_pos : 0 < Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ)) := by
    linarith [log_two_exp_ratio_ge_one hm hmd]
  constructor
  · have hsq : (((u : ℝ) / (m : ℝ)) * spencerH d m) ^ 2 ≤ ((9 : ℝ) / 10 * spencerH d u) ^ 2 := by
      rw [mul_pow, div_pow, spencerH_sq hm hmd, mul_pow, spencerH_sq hu hud]
      have h1 : (u : ℝ) ^ 2 / (m : ℝ) ^ 2 * ((m : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ))) =
          ((u : ℝ) / (m : ℝ)) * ((u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ))) := by
        field_simp
      rw [h1]
      have hum_r : (u : ℝ) / (m : ℝ) ≤ 2 / 3 := by
        rw [div_le_iff₀ hm_pos]
        have : 3 * (u : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hhi
        linarith
      have h23 : (2 : ℝ) / 3 ≤ ((9 : ℝ) / 10) ^ 2 := by norm_num
      calc ((u : ℝ) / (m : ℝ)) * ((u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ)))
          ≤ ((u : ℝ) / (m : ℝ)) * ((u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hu_pos.le) (by positivity)
        _ ≤ ((9 : ℝ) / 10) ^ 2 * ((u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ))) :=
            mul_le_mul_of_nonneg_right (hum_r.trans h23) (by positivity)
    have hnn1 : 0 ≤ ((u : ℝ) / (m : ℝ)) * spencerH d m :=
      mul_nonneg (by positivity) (spencerH_nonneg d m)
    have hnn2 : 0 ≤ (9 : ℝ) / 10 * spencerH d u :=
      mul_nonneg (by norm_num) (spencerH_nonneg d u)
    nlinarith
  · have hsq : (spencerH d m) ^ 2 ≤ (2 * spencerH d u) ^ 2 := by
      rw [spencerH_sq hm hmd, mul_pow, spencerH_sq hu hud]
      have hmu_r : (m : ℝ) ≤ 4 * (u : ℝ) := by
        have : (m : ℝ) ≤ 3 * (u : ℝ) := by exact_mod_cast hlo
        linarith
      calc (m : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (m : ℝ))
          ≤ (m : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le hm_pos.le
        _ ≤ (4 * (u : ℝ)) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) :=
            mul_le_mul_of_nonneg_right hmu_r hlog_u_pos.le
        _ = 2 ^ 2 * ((u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ))) := by ring
    have hnn2 : 0 ≤ 2 * spencerH d u := mul_nonneg (by norm_num) (spencerH_nonneg d u)
    nlinarith [spencerH_nonneg d m]

/-! ### Recursive Block Refinement via Spencer Partial Coloring -/

/-- Helper: contiguous sub-interval sum `∑_{j ∈ Ico a b} f j` on `Fin m`. -/
def finIntervalSum {d m : ℕ} (f : Fin m → Fin d → ℝ) (a b : ℕ) : Fin d → ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.1 ∧ j.1 < b), f j

lemma finIntervalSum_empty {d m : ℕ} (f : Fin m → Fin d → ℝ) {a b : ℕ} (hab : b ≤ a) :
    finIntervalSum f a b = 0 := by
  unfold finIntervalSum
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

lemma finIntervalSum_full {d m : ℕ} (f : Fin m → Fin d → ℝ) :
    finIntervalSum f 0 m = ∑ j : Fin m, f j := by
  unfold finIntervalSum
  congr 1
  ext j
  simp

lemma finIntervalSum_split {d m : ℕ} (f : Fin m → Fin d → ℝ) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    finIntervalSum f a b = finIntervalSum f a c + finIntervalSum f c b := by
  unfold finIntervalSum
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega

/-- One balanced binary split of `m` vectors (`2 ≤ m ≤ 2 d`) with `‖w j‖ ≤ 2` and pairwise
differences `‖w i - w j‖ ≤ 2` into `m₁ = m / 2` and `m₂ = m - m / 2` vectors using Spencer's
discrepancy theorem. -/
lemma balanced_block_split {d m : ℕ} (hd : 1 ≤ d) (hm2 : 2 ≤ m) (hmd : m ≤ 2 * d)
    (w : Fin m → Fin d → ℝ) (hw : ∀ j, ‖w j‖ ≤ 2) (hdiff : ∀ i j, ‖w i - w j‖ ≤ 2) :
    let m₁ := m / 2
    let m₂ := m - m / 2
    ∃ e : Equiv.Perm (Fin m),
      ‖(∑ j : Fin m₁, w (e ⟨j.1, by omega⟩)) - ((m₁ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j)‖ ≤
        202 * spencerH d m ∧
      ‖(∑ j : Fin m₂, w (e ⟨m₁ + j.1, by omega⟩)) - ((m₂ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j)‖ ≤
        202 * spencerH d m := by
  intro m₁ m₂
  have hm₁_le_d : m₁ ≤ d := by dsimp only [m₁]; omega
  have hm₁_pos : 1 ≤ m₁ := by dsimp only [m₁]; omega
  have h2m₁_le : 2 * m₁ ≤ m := by dsimp only [m₁]; omega
  let u : Fin m₁ → Fin d → ℝ := fun i =>
    ((1 : ℝ) / 2) • (w ⟨2 * i.1, by omega⟩ - w ⟨2 * i.1 + 1, by omega⟩)
  have hu : ∀ i c, |u i c| ≤ 1 := fun i c => by
    have hnorm : ‖u i‖ ≤ 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hdiff ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩]
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (u i) c).trans hnorm
  obtain ⟨ε, hε_sign, hε_norm⟩ := spencer_full_coloring hd m₁ hm₁_le_d u hu
  -- Define permutation e: first m₁ slots pick 2i if ε i = 1 else 2i+1;
  -- next m₁ slots pick the complement of each pair; final slot (if m odd) picks 2*m₁.
  let toFun : Fin m → Fin m := fun j =>
    if h1 : j.1 < m₁ then
      if ε ⟨j.1, h1⟩ = 1 then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
    else if h2 : j.1 < 2 * m₁ then
      if ε ⟨j.1 - m₁, by omega⟩ = 1 then ⟨2 * (j.1 - m₁) + 1, by omega⟩ else ⟨2 * (j.1 - m₁), by omega⟩
    else
      ⟨2 * m₁, by omega⟩
  let invFun : Fin m → Fin m := fun k =>
    if h : k.1 < 2 * m₁ then
      let i : Fin m₁ := ⟨k.1 / 2, by omega⟩
      if k.1 % 2 = 0 then
        if ε i = 1 then ⟨i.1, by omega⟩ else ⟨m₁ + i.1, by omega⟩
      else
        if ε i = 1 then ⟨m₁ + i.1, by omega⟩ else ⟨i.1, by omega⟩
    else
      ⟨2 * m₁, by omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro j
    ext
    dsimp only [toFun, invFun]
    by_cases h1 : j.1 < m₁
    · rw [dite_eq_left h1]
      by_cases he : ε ⟨j.1, h1⟩ = 1
      · rw [ite_eq_left he, dite_eq_left (show 2 * j.1 < 2 * m₁ by omega)]
        simp [he]
      · rw [ite_eq_right he, dite_eq_left (show 2 * j.1 + 1 < 2 * m₁ by omega)]
        have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
        have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
        simp [hdiv, hmod, he]
    · rw [dite_eq_right h1]
      by_cases h2 : j.1 < 2 * m₁
      · rw [dite_eq_left h2]
        by_cases he : ε ⟨j.1 - m₁, by omega⟩ = 1
        · rw [ite_eq_left he, dite_eq_left (show 2 * (j.1 - m₁) + 1 < 2 * m₁ by omega)]
          have hdiv : (2 * (j.1 - m₁) + 1) / 2 = j.1 - m₁ := by omega
          have hmod : (2 * (j.1 - m₁) + 1) % 2 = 1 := by omega
          simp [hdiv, hmod, he]; omega
        · rw [ite_eq_right he, dite_eq_left (show 2 * (j.1 - m₁) < 2 * m₁ by omega)]
          have hdiv : (2 * (j.1 - m₁)) / 2 = j.1 - m₁ := by omega
          have hmod : (2 * (j.1 - m₁)) % 2 = 0 := by omega
          simp [hdiv, hmod, he]; omega
      · rw [dite_eq_right h2, dite_eq_right (show ¬ 2 * m₁ < 2 * m₁ by omega)]
        dsimp only [m₁] at h2 ⊢; omega
  have hright : Function.RightInverse invFun toFun := by
    intro k
    ext
    dsimp only [toFun, invFun]
    by_cases h : k.1 < 2 * m₁
    · rw [dite_eq_left h]
      by_cases hmod : k.1 % 2 = 0
      · rw [ite_eq_left hmod]
        by_cases he : ε ⟨k.1 / 2, by omega⟩ = 1
        · rw [ite_eq_left he, dite_eq_left (show k.1 / 2 < m₁ by omega), ite_eq_left he]
          dsimp only; omega
        · rw [ite_eq_right he, dite_eq_right (show ¬ m₁ + k.1 / 2 < m₁ by omega),
            dite_eq_left (show m₁ + k.1 / 2 < 2 * m₁ by omega)]
          have hsub : m₁ + k.1 / 2 - m₁ = k.1 / 2 := by omega
          simp [hsub, he]; omega
      · rw [ite_eq_right hmod]
        by_cases he : ε ⟨k.1 / 2, by omega⟩ = 1
        · rw [ite_eq_left he, dite_eq_right (show ¬ m₁ + k.1 / 2 < m₁ by omega),
            dite_eq_left (show m₁ + k.1 / 2 < 2 * m₁ by omega)]
          have hsub : m₁ + k.1 / 2 - m₁ = k.1 / 2 := by omega
          simp [hsub, he]; omega
        · rw [ite_eq_right he, dite_eq_left (show k.1 / 2 < m₁ by omega), ite_eq_right he]
          dsimp only; omega
    · rw [dite_eq_right h, dite_eq_right (show ¬ 2 * m₁ < m₁ by omega),
        dite_eq_right (show ¬ 2 * m₁ < 2 * m₁ by omega)]
      dsimp only [m₁] at h ⊢; omega
  let e : Equiv.Perm (Fin m) := ⟨toFun, invFun, hleft, hright⟩
  -- Compute exact sums on Left and Right
  let Sleft : Fin d → ℝ := ∑ j : Fin m₁, w (e ⟨j.1, by omega⟩)
  let Sright : Fin d → ℝ := ∑ j : Fin m₂, w (e ⟨m₁ + j.1, by omega⟩)
  let Sfull : Fin d → ℝ := ∑ j : Fin m, w j
  have hsum_lr : Sleft + Sright = Sfull := by
    have hsplit : ∑ j : Fin m, w (e j) = Sleft + Sright := by
      let eqv : Fin (m₁ + m₂) ≃ Fin m := finCongr (by dsimp only [m₁, m₂]; omega)
      rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
      rfl
    rw [← hsplit, Equiv.sum_comp e]
  -- Pair identity: 2 • Sleft - ∑_{j < 2 m₁} w j = 2 • ∑ i, ε i • u i
  have hpair_id : (2 : ℝ) • Sleft - (∑ i : Fin m₁, (w ⟨2 * i.1, by omega⟩ + w ⟨2 * i.1 + 1, by omega⟩)) =
      (2 : ℝ) • (∑ i : Fin m₁, ε i • u i) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he_val : e ⟨i.1, by omega⟩ =
        if ε i = 1 then ⟨2 * i.1, by omega⟩ else ⟨2 * i.1 + 1, by omega⟩ := by
      change toFun ⟨i.1, by omega⟩ = _
      simp [toFun, i.2]
    rw [he_val]
    dsimp only [u]
    rcases hε_sign i with h1 | hm1
    · rw [ite_eq_left h1, h1, one_smul, smul_smul]; norm_num; ext c; simp; ring
    · have hne : ε i ≠ 1 := by linarith
      rw [ite_eq_right hne, hm1, smul_smul, smul_smul]; norm_num; ext c; simp; ring
  have h2m1_sum : ∑ i : Fin m₁, (w ⟨2 * i.1, by omega⟩ + w ⟨2 * i.1 + 1, by omega⟩) =
      if h : m = 2 * m₁ then Sfull else Sfull - w ⟨2 * m₁, by omega⟩ := by
    have hpair_sum : ∑ i : Fin m₁, (w ⟨2 * i.1, by omega⟩ + w ⟨2 * i.1 + 1, by omega⟩) =
        ∑ j : Fin (2 * m₁), w ⟨j.1, by omega⟩ := by
      let eqv : (Fin m₁ × Fin 2) ≃ Fin (2 * m₁) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
          invFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
          left_inv := fun ⟨a, b⟩ => by
            ext <;> simp <;> omega
          right_inv := fun j => by ext; dsimp; omega }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      rfl
    rw [hpair_sum]
    split_ifs with hev
    · let eqv : Fin (2 * m₁) ≃ Fin m := finCongr hev.symm
      exact Equiv.sum_comp eqv w
    · have hodd : 2 * m₁ + 1 = m := by dsimp only [m₁] at hev ⊢; omega
      let eqv : Fin (2 * m₁ + 1) ≃ Fin m := finCongr hodd
      have hfull : Sfull = (∑ j : Fin (2 * m₁), w ⟨j.1, by omega⟩) + w ⟨2 * m₁, by omega⟩ := by
        dsimp only [Sfull]
        rw [← Equiv.sum_comp eqv, Fin.sum_univ_castSucc]
        rfl
      rw [hfull, add_sub_cancel_right]
  -- Bound ‖Sleft - (m₁ / m) • Sfull‖ ≤ 202 * H_d(m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hH_ge1 : 1 ≤ spencerH d m := by
    have h1 : (1 : ℝ) ≤ (spencerH d m) ^ 2 := by
      rw [spencerH_sq (by omega) hmd]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hlog := log_two_exp_ratio_ge_one (show 1 ≤ m by omega) hmd
      nlinarith
    nlinarith [spencerH_nonneg d m]
  have hleft_err : ‖Sleft - ((m₁ : ℝ) / (m : ℝ)) • Sfull‖ ≤ 202 * spencerH d m := by
    have hsp_mono : spencerH d m₁ ≤ spencerH d m := spencerH_mono (by dsimp only [m₁]; omega) hmd
    split_ifs at h2m1_sum with hev
    · have hm_eq : (m : ℝ) = 2 * (m₁ : ℝ) := by exact_mod_cast hev
      have hratio : (m₁ : ℝ) / (m : ℝ) = 1 / 2 := by rw [hm_eq]; field_simp
      have hid : Sleft - ((m₁ : ℝ) / (m : ℝ)) • Sfull = ∑ i : Fin m₁, ε i • u i := by
        rw [hratio]
        ext c
        have h1 := congrFun hpair_id c
        rw [h2m1_sum] at h1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        linarith
      rw [hid]
      linarith
    · have hodd : m = 2 * m₁ + 1 := by dsimp only [m₁] at hev ⊢; omega
      have hm_eq : (m : ℝ) = 2 * (m₁ : ℝ) + 1 := by exact_mod_cast hodd
      have hid : Sleft - ((m₁ : ℝ) / (m : ℝ)) • Sfull =
          (∑ i : Fin m₁, ε i • u i) +
            ((1 / (2 * (m : ℝ))) • Sfull - ((1 : ℝ) / 2) • w ⟨2 * m₁, by omega⟩) := by
        ext c
        have h1 := congrFun hpair_id c
        rw [h2m1_sum] at h1
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        have hcoef : (1 : ℝ) / 2 - (m₁ : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
          rw [hm_eq]; field_simp; ring
        linarith [show ((1 : ℝ) / 2 - (m₁ : ℝ) / (m : ℝ)) * Sfull c =
          1 / (2 * (m : ℝ)) * Sfull c by rw [hcoef]]
      rw [hid]
      have hSfull_norm : ‖Sfull‖ ≤ 2 * (m : ℝ) := by
        calc ‖Sfull‖ ≤ ∑ j : Fin m, ‖w j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin m, (2 : ℝ) := Finset.sum_le_sum fun j _ => hw j
          _ = 2 * (m : ℝ) := by simp [mul_comm]
      have hrem_norm : ‖(1 / (2 * (m : ℝ))) • Sfull - ((1 : ℝ) / 2) • w ⟨2 * m₁, by omega⟩‖ ≤ 2 := by
        calc ‖(1 / (2 * (m : ℝ))) • Sfull - ((1 : ℝ) / 2) • w ⟨2 * m₁, by omega⟩‖
            ≤ ‖(1 / (2 * (m : ℝ))) • Sfull‖ + ‖((1 : ℝ) / 2) • w ⟨2 * m₁, by omega⟩‖ :=
              norm_sub_le _ _
          _ = (1 / (2 * (m : ℝ))) * ‖Sfull‖ + (1 / 2) * ‖w ⟨2 * m₁, by omega⟩‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (by positivity), abs_of_pos (by norm_num)]
          _ ≤ (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) + (1 / 2) * 2 := by
              gcongr
              exact hw _
          _ = 2 := by
              have h1 : (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = 1 :=
                one_div_mul_cancel (by positivity)
              linarith
      have htri := norm_add_le (∑ i : Fin m₁, ε i • u i)
        ((1 / (2 * (m : ℝ))) • Sfull - ((1 : ℝ) / 2) • w ⟨2 * m₁, by omega⟩)
      linarith
  have hright_eq : Sright - ((m₂ : ℝ) / (m : ℝ)) • Sfull =
      -(Sleft - ((m₁ : ℝ) / (m : ℝ)) • Sfull) := by
    have hm12 : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by
      have : m₁ + m₂ = m := by dsimp only [m₁, m₂]; omega
      exact_mod_cast this
    have hfrac : (m₁ : ℝ) / (m : ℝ) + (m₂ : ℝ) / (m : ℝ) = 1 := by
      rw [← add_div, hm12, div_self hm_pos.ne']
    ext c
    have hs := congrFun hsum_lr c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    have hmul : ((m₁ : ℝ) / (m : ℝ)) * Sfull c + ((m₂ : ℝ) / (m : ℝ)) * Sfull c = Sfull c := by
      rw [← add_mul, hfrac, one_mul]
    linarith
  refine ⟨e, hleft_err, ?_⟩
  rw [hright_eq, norm_neg]
  exact hleft_err

/-- Recursive block refinement (§15.1): any block of size `1 ≤ m ≤ 2d` with `‖w j‖ ≤ 2`,
`‖w i - w j‖ ≤ 2`, and total `‖∑ w‖ ≤ K · H_d(m)` (`K ≥ 4040`) admits a permutation `σ`
controlling all prefixes and suffixes by `16 K · H_d(k)` and all sub-intervals `[a, b)`
by `32 K · H_d(b - a)`. -/
theorem refine_block {d : ℕ} (hd : 1 ≤ d) {K : ℝ} (hK : 4040 ≤ K) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ 2 * d →
      ∀ (w : Fin m → Fin d → ℝ),
        (∀ j, ‖w j‖ ≤ 2) → (∀ i j, ‖w i - w j‖ ≤ 2) →
        ‖∑ j : Fin m, w j‖ ≤ K * spencerH d m →
        ∃ σ : Equiv.Perm (Fin m),
          (∀ k : ℕ, k ≤ m → ‖finIntervalSum (w ∘ σ) 0 k‖ ≤ 16 * K * spencerH d k) ∧
          (∀ k : ℕ, k ≤ m → ‖finIntervalSum (w ∘ σ) (m - k) m‖ ≤ 16 * K * spencerH d k) ∧
          (∀ a b : ℕ, a ≤ b → b ≤ m →
            ‖finIntervalSum (w ∘ σ) a b‖ ≤ 32 * K * spencerH d (b - a)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmd w hw hdiff htot
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      refine ⟨Equiv.refl _, ?_, ?_, ?_⟩
      · intro k hk
        have hcase : k = 0 ∨ k = 1 := by omega
        rcases hcase with rfl | rfl
        · rw [finIntervalSum_empty _ le_rfl, norm_zero, spencerH_zero, mul_zero]
        · rw [finIntervalSum_full]
          have hH := spencerH_nonneg d 1
          calc ‖∑ j : Fin 1, (w ∘ Equiv.refl _) j‖ = ‖∑ j : Fin 1, w j‖ := rfl
            _ ≤ K * spencerH d 1 := htot
            _ ≤ 16 * K * spencerH d 1 := by nlinarith
      · intro k hk
        have hcase : k = 0 ∨ k = 1 := by omega
        rcases hcase with rfl | rfl
        · rw [finIntervalSum_empty _ (by omega), norm_zero, spencerH_zero, mul_zero]
        · rw [show 1 - 1 = 0 by omega, finIntervalSum_full]
          have hH := spencerH_nonneg d 1
          calc ‖∑ j : Fin 1, (w ∘ Equiv.refl _) j‖ = ‖∑ j : Fin 1, w j‖ := rfl
            _ ≤ K * spencerH d 1 := htot
            _ ≤ 16 * K * spencerH d 1 := by nlinarith
      · intro a b hab hb1
        by_cases hba : b = a
        · subst hba
          rw [finIntervalSum_empty _ le_rfl, norm_zero, Nat.sub_self, spencerH_zero, mul_zero]
        · have ha0 : a = 0 := by omega
          have hb : b = 1 := by omega
          subst ha0 hb
          rw [finIntervalSum_full]
          have hH := spencerH_nonneg d 1
          calc ‖∑ j : Fin 1, (w ∘ Equiv.refl _) j‖ = ‖∑ j : Fin 1, w j‖ := rfl
            _ ≤ K * spencerH d 1 := htot
            _ ≤ 32 * K * spencerH d (1 - 0) := by nlinarith
    have hm2 : 2 ≤ m := by omega
    let m₁ := m / 2
    let m₂ := m - m / 2
    have hm₁_ge1 : 1 ≤ m₁ := by dsimp only [m₁]; omega
    have hm₂_ge1 : 1 ≤ m₂ := by dsimp only [m₂]; omega
    have hm₁_lt : m₁ < m := by dsimp only [m₁]; omega
    have hm₂_lt : m₂ < m := by dsimp only [m₂]; omega
    obtain ⟨e, he_left, he_right⟩ := balanced_block_split hd hm2 hmd w hw hdiff
    let w₁ : Fin m₁ → Fin d → ℝ := fun j => w (e ⟨j.1, by omega⟩)
    let w₂ : Fin m₂ → Fin d → ℝ := fun j => w (e ⟨m₁ + j.1, by omega⟩)
    have hch₁ := spencerH_child_bounds hm₁_ge1 hmd (by dsimp only [m₁]; omega) (by dsimp only [m₁]; omega)
    have hch₂ := spencerH_child_bounds hm₂_ge1 hmd (by dsimp only [m₂]; omega) (by dsimp only [m₂]; omega)
    have htot₁ : ‖∑ j : Fin m₁, w₁ j‖ ≤ K * spencerH d m₁ := by
      have htri := norm_add_le
        ((∑ j : Fin m₁, w₁ j) - ((m₁ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j))
        (((m₁ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j))
      rw [sub_add_cancel] at htri
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at htri
      have h1 : ((m₁ : ℝ) / (m : ℝ)) * ‖∑ j : Fin m, w j‖ ≤
          K * (((m₁ : ℝ) / (m : ℝ)) * spencerH d m) := by
        have := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ (m₁ : ℝ) / (m : ℝ))
        linarith
      nlinarith [spencerH_nonneg d m₁]
    have htot₂ : ‖∑ j : Fin m₂, w₂ j‖ ≤ K * spencerH d m₂ := by
      have htri := norm_add_le
        ((∑ j : Fin m₂, w₂ j) - ((m₂ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j))
        (((m₂ : ℝ) / (m : ℝ)) • (∑ j : Fin m, w j))
      rw [sub_add_cancel] at htri
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at htri
      have h1 : ((m₂ : ℝ) / (m : ℝ)) * ‖∑ j : Fin m, w j‖ ≤
          K * (((m₂ : ℝ) / (m : ℝ)) * spencerH d m) := by
        have := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ (m₂ : ℝ) / (m : ℝ))
        linarith
      nlinarith [spencerH_nonneg d m₂]
    obtain ⟨σ₁, hpre₁, hsuf₁, hint₁⟩ :=
      ih m₁ hm₁_lt hm₁_ge1 (by omega) w₁ (fun j => hw _) (fun i j => hdiff _ _) htot₁
    obtain ⟨σ₂, hpre₂, hsuf₂, hint₂⟩ :=
      ih m₂ hm₂_lt hm₂_ge1 (by omega) w₂ (fun j => hw _) (fun i j => hdiff _ _) htot₂
    -- Glue σ₁ on Left and σ₂ on Right into a permutation σ_sub of Fin m, then compose e ∘ σ_sub
    let eqv : Fin m ≃ Fin m₁ ⊕ Fin m₂ :=
      (finCongr (show m = m₁ + m₂ by dsimp only [m₁, m₂]; omega)).trans finSumFinEquiv.symm
    let σ_sub : Equiv.Perm (Fin m) :=
      eqv.trans ((Equiv.sumCongr σ₁ σ₂).trans eqv.symm)
    let σ : Equiv.Perm (Fin m) := σ_sub.trans e
    -- Key correspondence of interval sums on Left and Right halves
    have hleft_int : ∀ a b : ℕ, a ≤ b → b ≤ m₁ →
        finIntervalSum (w ∘ σ) a b = finIntervalSum (w₁ ∘ σ₁) a b := by
      intro a b hab hbm₁
      unfold finIntervalSum
      refine Finset.sum_bij (fun j hj => ⟨j.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨k.1, by omega⟩, by simp [hk], by ext; rfl⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj_lt : j.1 < m₁ := lt_of_lt_of_le hj.2 hbm₁
          have hσ : σ_sub j = ⟨(σ₁ ⟨j.1, hj_lt⟩).1, by omega⟩ := by
            ext
            dsimp only [σ_sub, eqv]
            simp [finSumFinEquiv, Fin.addCases, hj_lt]
            congr 2
          change w (e (σ_sub j)) = w (e ⟨(σ₁ ⟨j.1, hj_lt⟩).1, by omega⟩)
          rw [hσ])
    have hright_int : ∀ a b : ℕ, m₁ ≤ a → a ≤ b → b ≤ m →
        finIntervalSum (w ∘ σ) a b = finIntervalSum (w₂ ∘ σ₂) (a - m₁) (b - m₁) := by
      intro a b hma hab hbm
      unfold finIntervalSum
      refine Finset.sum_bij (fun j hj => ⟨j.1 - m₁, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hv : j₁.1 - m₁ = j₂.1 - m₁ := by simpa [Fin.ext_iff] using h
          exact Fin.ext (by omega))
        (fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨m₁ + k.1, by omega⟩, by simp; omega, by ext; simp⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj_ge : ¬ j.1 < m₁ := by omega
          have hσ : σ_sub j = ⟨m₁ + (σ₂ ⟨j.1 - m₁, by omega⟩).1, by omega⟩ := by
            ext
            dsimp only [σ_sub, eqv]
            simp [finSumFinEquiv, Fin.addCases, hj_ge]
            congr 2
          change w (e (σ_sub j)) = w (e ⟨m₁ + (σ₂ ⟨j.1 - m₁, by omega⟩).1, by omega⟩)
          rw [hσ])
    have hsum_comp_w : ∑ j : Fin m, (w ∘ σ) j = ∑ j : Fin m, w j := Equiv.sum_comp σ w
    have hsum_comp_w1 : ∑ j : Fin m₁, (w₁ ∘ σ₁) j = ∑ j : Fin m₁, w₁ j := Equiv.sum_comp σ₁ w₁
    have hsum_comp_w2 : ∑ j : Fin m₂, (w₂ ∘ σ₂) j = ∑ j : Fin m₂, w₂ j := Equiv.sum_comp σ₂ w₂
    have hpre_bound : ∀ k : ℕ, k ≤ m → ‖finIntervalSum (w ∘ σ) 0 k‖ ≤ 16 * K * spencerH d k := by
      intro k hk
      by_cases hk_le : k ≤ m₁
      · rw [hleft_int 0 k (Nat.zero_le _) hk_le]
        exact hpre₁ k hk_le
      · by_cases hk_eq : k = m
        · rw [hk_eq, finIntervalSum_full, hsum_comp_w]
          have hH := spencerH_nonneg d m
          nlinarith
        · rw [finIntervalSum_split (w ∘ σ) (c := m₁) (Nat.zero_le m₁) (by omega),
            hleft_int 0 m₁ (Nat.zero_le _) le_rfl,
            hright_int m₁ k le_rfl (by omega) hk, Nat.sub_self,
            finIntervalSum_full, hsum_comp_w1]
          have htri := norm_add_le (∑ j : Fin m₁, w₁ j) (finIntervalSum (w₂ ∘ σ₂) 0 (k - m₁))
          have hsub_le : 2 * (k - m₁) ≤ k := by dsimp only [m₁] at hk_le ⊢; omega
          have hhalf := spencerH_half_le (show 1 ≤ k by omega) (hk.trans hmd) hsub_le
          have hmono := spencerH_mono (d := d) (show m₁ ≤ k by omega) (hk.trans hmd)
          have h2 := hpre₂ (k - m₁) (by dsimp only [m₁, m₂] at hk ⊢; omega)
          nlinarith
    have hsuf_bound : ∀ k : ℕ, k ≤ m → ‖finIntervalSum (w ∘ σ) (m - k) m‖ ≤ 16 * K * spencerH d k := by
      intro k hk
      by_cases hk_le : k ≤ m₂
      · rw [hright_int (m - k) m (by dsimp only [m₁, m₂] at hk_le ⊢; omega) (by omega) le_rfl,
          show m - k - m₁ = m₂ - k by dsimp only [m₁, m₂] at hk_le ⊢; omega]
        exact hsuf₂ k hk_le
      · by_cases hk_eq : k = m
        · rw [hk_eq, Nat.sub_self, finIntervalSum_full, hsum_comp_w]
          have hH := spencerH_nonneg d m
          nlinarith
        · rw [finIntervalSum_split (w ∘ σ) (c := m₁) (by dsimp only [m₁, m₂] at hk_le ⊢; omega)
              (by dsimp only [m₁]; omega),
            hleft_int (m - k) m₁ (by dsimp only [m₁, m₂] at hk_le ⊢; omega) le_rfl,
            hright_int m₁ m le_rfl (by dsimp only [m₁]; omega) le_rfl,
            Nat.sub_self, finIntervalSum_full, hsum_comp_w2]
          have hmk : m - k = m₁ - (k - m₂) := by dsimp only [m₁, m₂] at hk_le ⊢; omega
          rw [hmk]
          have htri := norm_add_le (finIntervalSum (w₁ ∘ σ₁) (m₁ - (k - m₂)) m₁)
            (∑ j : Fin m₂, w₂ j)
          have hsub_le : 2 * (k - m₂) ≤ k := by dsimp only [m₁, m₂] at hk_le hk_eq ⊢; omega
          have hhalf := spencerH_half_le (show 1 ≤ k by omega) (hk.trans hmd) hsub_le
          have hmono := spencerH_mono (d := d) (show m₂ ≤ k by omega) (hk.trans hmd)
          have h1 := hsuf₁ (k - m₂) (by dsimp only [m₁, m₂] at hk_le hk ⊢; omega)
          nlinarith
    refine ⟨σ, hpre_bound, hsuf_bound, fun a b hab hbm => ?_⟩
    by_cases hbm₁ : b ≤ m₁
    · rw [hleft_int a b hab hbm₁]
      exact hint₁ a b hab hbm₁
    · by_cases hma : m₁ ≤ a
      · rw [hright_int a b hma hab hbm]
        have heq : b - m₁ - (a - m₁) = b - a := by omega
        rw [← heq]
        exact hint₂ (a - m₁) (b - m₁) (by omega) (by dsimp only [m₁, m₂]; omega)
      · rw [finIntervalSum_split (w ∘ σ) (c := m₁) (by omega) (by omega),
          hleft_int a m₁ (by omega) le_rfl,
          hright_int m₁ b le_rfl (by omega) hbm, Nat.sub_self]
        have htri := norm_add_le (finIntervalSum (w₁ ∘ σ₁) a m₁)
          (finIntervalSum (w₂ ∘ σ₂) 0 (b - m₁))
        have h1 : ‖finIntervalSum (w₁ ∘ σ₁) a m₁‖ ≤ 16 * K * spencerH d (m₁ - a) := by
          have ha_eq : a = m₁ - (m₁ - a) := by omega
          conv_lhs => rw [ha_eq]
          exact hsuf₁ (m₁ - a) (by omega)
        have h2 : ‖finIntervalSum (w₂ ∘ σ₂) 0 (b - m₁)‖ ≤ 16 * K * spencerH d (b - m₁) :=
          hpre₂ (b - m₁) (by dsimp only [m₁, m₂]; omega)
        have hm1 := spencerH_mono (d := d) (show m₁ - a ≤ b - a by omega) (by omega)
        have hm2' := spencerH_mono (d := d) (show b - m₁ ≤ b - a by omega) (by omega)
        nlinarith

/-! ### Proof of Theorem 10, Part 1 (`SpecGate.cyclicIntervalsUpper`) -/

/-- Helper: cyclic interval sum of length `k` equals linear interval sum (when `start + k ≤ n`)
or sum of suffix `[start, n)` plus prefix `[0, start + k - n)` (when `start + k > n`). -/
lemma cyclic_sum_eq_linear_or_wrap {d n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin d → ℝ)
    {start k : ℕ} (hstart : start < n) (hk : k ≤ n) :
    (∑ j : Fin k, f ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩) =
      if start + k ≤ n then finIntervalSum f start (start + k)
      else finIntervalSum f start n + finIntervalSum f 0 (start + k - n) := by
  split_ifs with hle
  · unfold finIntervalSum
    refine Finset.sum_bij (fun j _ => ⟨start + j.1, by omega⟩)
      (fun j _ => by simp)
      (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1 - start, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun j _ => by
        congr 1; ext; exact Nat.mod_eq_of_lt (by omega))
  · let k₁ := n - start
    let k₂ := start + k - n
    have hk_eq : k = k₁ + k₂ := by dsimp only [k₁, k₂]; omega
    let eqv : Fin (k₁ + k₂) ≃ Fin k := finCongr hk_eq.symm
    rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
    congr 1
    · unfold finIntervalSum
      refine Finset.sum_bij (fun j _ => ⟨start + j.1, by omega⟩)
        (fun j _ => by simp)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1 - start, by dsimp only [k₁]; omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          congr 1; ext
          change (start + j.1) % n = start + j.1
          exact Nat.mod_eq_of_lt (by dsimp only [k₁] at j; omega))
    · unfold finIntervalSum
      refine Finset.sum_bij (fun j _ => ⟨j.1, by dsimp only [k₂] at j; omega⟩)
        (fun j _ => by simp [k₂])
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by
          congr 1; ext
          change (start + (k₁ + j.1)) % n = j.1
          have hadd : start + (k₁ + j.1) = n + j.1 := by dsimp only [k₁]; omega
          rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [k₂] at j; omega)])

/-- Helper: cyclic complementation identity when `∑ f = 0`. -/
lemma cyclic_sum_complement {d n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin d → ℝ)
    (hsum : ∑ i : Fin n, f i = 0) (start k : ℕ) (hk : k ≤ n) :
    (∑ j : Fin k, f ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩) =
      -(∑ j : Fin (n - k), f ⟨((start + k) % n + j.1) % n, Nat.mod_lt _ hn⟩) := by
  have htot : (∑ j : Fin k, f ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩) +
      (∑ j : Fin (n - k), f ⟨((start + k) % n + j.1) % n, Nat.mod_lt _ hn⟩) = 0 := by
    let eqv : Fin (k + (n - k)) ≃ Fin n := finCongr (by omega)
    have hbij : ∑ j : Fin (k + (n - k)), f ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩ =
        ∑ i : Fin n, f i := by
      let rot : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(start + i.1) % n, Nat.mod_lt _ hn⟩
          invFun := fun i => ⟨(i.1 + (n - start % n)) % n, Nat.mod_lt _ hn⟩
          left_inv := fun i => by
            ext; dsimp
            have h1 : ((start + i.1) % n + (n - start % n)) % n =
                (start + i.1 + (n - start % n)) % n := by rw [Nat.mod_add_mod]
            rw [h1]
            have h2 : start + i.1 + (n - start % n) = (start / n + 1) * n + i.1 := by
              have hdiv : n * (start / n) + start % n = start := Nat.div_add_mod start n
              have hlt := Nat.mod_lt start hn
              rw [add_mul, one_mul, mul_comm (start / n) n]
              omega
            rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i => by
            ext; dsimp
            have h1 : (start + (i.1 + (n - start % n)) % n) % n =
                (start + (i.1 + (n - start % n))) % n := by rw [Nat.add_mod_mod]
            rw [h1]
            have h2 : start + (i.1 + (n - start % n)) = (start / n + 1) * n + i.1 := by
              have hdiv : n * (start / n) + start % n = start := Nat.div_add_mod start n
              have hlt := Nat.mod_lt start hn
              rw [add_mul, one_mul, mul_comm (start / n) n]
              omega
            rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2] }
      exact (Equiv.sum_comp eqv (fun i => f (rot i))).trans (Equiv.sum_comp rot f)
    rw [← hsum, ← hbij, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext
    simp only [Fin.val_natAdd]
    rw [← add_assoc, Nat.mod_add_mod]
  exact eq_neg_of_add_eq_zero_left htot

/-- Large-`n` (`d ≤ n`) block-refinement construction for Theorem 10, Part 1. -/
private lemma cyclicIntervalsUpper_large {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {C0 K : ℝ} (hK_ge : 4040 ≤ K) (hK_geC : 4 * C0 ≤ K)
    (w : Fin n → Fin d → ℝ) (hw_norm : ∀ j, ‖w j‖ ≤ 2) (hw_diff : ∀ i j, ‖w i - w j‖ ≤ 2)
    (π₀ : Equiv.Perm (Fin n))
    (hw₀_pre : ∀ k : ℕ, k ≤ n → ‖finIntervalSum (w ∘ π₀) 0 k‖ ≤ 2 * C0 * Real.sqrt (d : ℝ)) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ (start k : ℕ), start < n → 1 ≤ k → k ≤ n / 2 →
        ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ (hd.trans hdn)⟩)‖ ≤
          128 * K * spencerH d (min k d) := by
  have hn : 1 ≤ n := hd.trans hdn
  have hK_pos : 0 < K := by linarith
  let w₀ : Fin n → Fin d → ℝ := w ∘ π₀
  have hw₀_int : ∀ a b : ℕ, a ≤ b → b ≤ n →
      ‖finIntervalSum w₀ a b‖ ≤ 4 * C0 * Real.sqrt (d : ℝ) := by
    intro a b hab hbn
    have hsp := finIntervalSum_split w₀ (Nat.zero_le a) hab
    have hsub : finIntervalSum w₀ a b = finIntervalSum w₀ 0 b - finIntervalSum w₀ 0 a :=
      eq_sub_of_add_eq' hsp.symm
    rw [hsub]
    calc ‖finIntervalSum w₀ 0 b - finIntervalSum w₀ 0 a‖
        ≤ ‖finIntervalSum w₀ 0 b‖ + ‖finIntervalSum w₀ 0 a‖ := norm_sub_le _ _
      _ ≤ 2 * C0 * Real.sqrt (d : ℝ) + 2 * C0 * Real.sqrt (d : ℝ) :=
          add_le_add (hw₀_pre b hbn) (hw₀_pre a (hab.trans hbn))
      _ = 4 * C0 * Real.sqrt (d : ℝ) := by ring
  let B : ℕ := n / d
  have hB_ge1 : 1 ≤ B := Nat.div_pos hdn hd
  let bStart : ℕ → ℕ := fun b => b * d
  let bEnd : ℕ → ℕ := fun b => if b + 1 < B then (b + 1) * d else n
  let bLen : ℕ → ℕ := fun b => bEnd b - bStart b
  have hbLen_def : ∀ b, bLen b = bEnd b - bStart b := fun _ => rfl
  have hbStart_le_end : ∀ b < B, bStart b ≤ bEnd b := fun b hb => by
    dsimp only [bStart, bEnd]
    split_ifs with hlt
    · nlinarith
    · have hmul : B * d ≤ n := Nat.div_mul_le_self n d
      nlinarith
  have hbEnd_le_n : ∀ b < B, bEnd b ≤ n := fun b hb => by
    dsimp only [bEnd]
    split_ifs with hlt
    · have hmul : B * d ≤ n := Nat.div_mul_le_self n d
      nlinarith
    · exact le_rfl
  have hbLen_ge_d : ∀ b < B, d ≤ bLen b := fun b hb => by
    dsimp only [bLen, bStart, bEnd]
    split_ifs with hlt
    · have : (b + 1) * d - b * d = d := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      omega
    · have hb_eq : b + 1 = B := by omega
      have hmul : B * d ≤ n := Nat.div_mul_le_self n d
      have : b * d + d = B * d := by rw [← hb_eq, add_mul, one_mul]
      omega
  have hbLen_lt_2d : ∀ b < B, bLen b < 2 * d := fun b hb => by
    dsimp only [bLen, bStart, bEnd]
    split_ifs with hlt
    · have : (b + 1) * d - b * d = d := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      omega
    · have hb_eq : b + 1 = B := by omega
      have hlt_n : n < (B + 1) * d := by
        have := Nat.lt_div_mul_add (a := n) (b := d) hd
        rw [add_mul, one_mul]; exact this
      have : b * d + 2 * d = (B + 1) * d := by rw [← hb_eq]; ring
      omega
  have hblk_ref : ∀ b : Fin B,
      ∃ σb : Equiv.Perm (Fin (bLen b.1)),
        let wb : Fin (bLen b.1) → Fin d → ℝ :=
          fun j => w₀ ⟨bStart b.1 + j.1, by
            have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩
        (∀ k : ℕ, k ≤ bLen b.1 → ‖finIntervalSum (wb ∘ σb) 0 k‖ ≤ 16 * K * spencerH d k) ∧
        (∀ k : ℕ, k ≤ bLen b.1 → ‖finIntervalSum (wb ∘ σb) (bLen b.1 - k) (bLen b.1)‖ ≤ 16 * K * spencerH d k) ∧
        (∀ a c : ℕ, a ≤ c → c ≤ bLen b.1 →
          ‖finIntervalSum (wb ∘ σb) a c‖ ≤ 32 * K * spencerH d (c - a)) := by
    intro b
    let wb : Fin (bLen b.1) → Fin d → ℝ :=
      fun j => w₀ ⟨bStart b.1 + j.1, by
        have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩
    have hlen_ge1 : 1 ≤ bLen b.1 := hd.trans (hbLen_ge_d b.1 b.2)
    have hlen_le2d : bLen b.1 ≤ 2 * d := (hbLen_lt_2d b.1 b.2).le
    have htot_b : ‖∑ j : Fin (bLen b.1), wb j‖ ≤ K * spencerH d (bLen b.1) := by
      have hsum_eq : ∑ j : Fin (bLen b.1), wb j = finIntervalSum w₀ (bStart b.1) (bEnd b.1) := by
        unfold finIntervalSum
        refine Finset.sum_bij (fun j _ => ⟨bStart b.1 + j.1, by
            have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩)
          (fun j _ => by
            have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; simp; omega)
          (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - bStart b.1, by have := hbLen_def b.1; omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      have hsqrt_le : Real.sqrt (d : ℝ) ≤ spencerH d (bLen b.1) := by
        have hsq : (Real.sqrt (d : ℝ)) ^ 2 ≤ (spencerH d (bLen b.1)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), spencerH_sq hlen_ge1 hlen_le2d]
          have h1 : (d : ℝ) ≤ (bLen b.1 : ℝ) := by exact_mod_cast hbLen_ge_d b.1 b.2
          have hlog := log_two_exp_ratio_ge_one hlen_ge1 hlen_le2d
          nlinarith
        nlinarith [Real.sqrt_nonneg (d : ℝ), spencerH_nonneg d (bLen b.1)]
      have h4 := hw₀_int (bStart b.1) (bEnd b.1) (hbStart_le_end b.1 b.2) (hbEnd_le_n b.1 b.2)
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    exact refine_block hd hK_ge (bLen b.1) hlen_ge1 hlen_le2d wb
      (fun j => hw_norm _) (fun i j => hw_diff _ _) htot_b
  choose σb hσb_pre hσb_suf hσb_int using hblk_ref
  let blkOf : ℕ → ℕ := fun i => min (i / d) (B - 1)
  have hblkOf_lt : ∀ i, blkOf i < B := fun i => by dsimp only [blkOf]; omega
  have hblkOf_mem : ∀ i < n, bStart (blkOf i) ≤ i ∧ i < bEnd (blkOf i) := fun i hi => by
    dsimp only [blkOf, bStart, bEnd]
    by_cases hlt : i / d < B - 1
    · rw [min_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨Nat.div_mul_le_self i d, by
        have := Nat.lt_div_mul_add (a := i) (b := d) hd
        rw [add_mul, one_mul]; exact this⟩
    · rw [min_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨?_, hi⟩
      have h1 : B - 1 ≤ i / d := by omega
      calc (B - 1) * d ≤ (i / d) * d := Nat.mul_le_mul_right d h1
        _ ≤ i := Nat.div_mul_le_self i d
  have hblkOf_eq : ∀ b < B, ∀ i, bStart b ≤ i → i < bEnd b → blkOf i = b := fun b hb i hlo hhi => by
    dsimp only [blkOf, bStart, bEnd] at hlo hhi ⊢
    split_ifs at hhi with hlt
    · have hdiv : i / d = b := by
        have h1 : b ≤ i / d := (Nat.le_div_iff_mul_le hd).mpr hlo
        have h2 : i / d < b + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
        omega
      rw [hdiv]; exact min_eq_left (by omega)
    · have h1 : b ≤ i / d := (Nat.le_div_iff_mul_le hd).mpr hlo
      have hb_eq : b = B - 1 := by omega
      rw [hb_eq]; exact min_eq_right (by omega)
  let τFun : Fin n → Fin n := fun i =>
    let b : Fin B := ⟨blkOf i.1, hblkOf_lt i.1⟩
    let off : Fin (bLen b.1) := ⟨i.1 - bStart b.1, by
      have h1 := hblkOf_mem i.1 i.2; have h2 := hbLen_def b.1; dsimp only [b] at h2 ⊢; omega⟩
    ⟨bStart b.1 + (σb b off).1, by
      have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2
      have hlt := (σb b off).2; have := hbLen_def b.1; omega⟩
  let τInv : Fin n → Fin n := fun i =>
    let b : Fin B := ⟨blkOf i.1, hblkOf_lt i.1⟩
    let off : Fin (bLen b.1) := ⟨i.1 - bStart b.1, by
      have h1 := hblkOf_mem i.1 i.2; have h2 := hbLen_def b.1; dsimp only [b] at h2 ⊢; omega⟩
    ⟨bStart b.1 + ((σb b).symm off).1, by
      have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2
      have hlt := ((σb b).symm off).2; have := hbLen_def b.1; omega⟩
  have hτ_left : Function.LeftInverse τInv τFun := by
    intro i
    ext
    dsimp only [τFun, τInv]
    let b : Fin B := ⟨blkOf i.1, hblkOf_lt i.1⟩
    have hoff_lt : i.1 - bStart b.1 < bLen b.1 := by
      have h1 := hblkOf_mem i.1 i.2; have h2 := hbLen_def b.1; dsimp only [b] at h2 ⊢; omega
    let off : Fin (bLen b.1) := ⟨i.1 - bStart b.1, hoff_lt⟩
    have hb_same : blkOf (bStart b.1 + (σb b off).1) = b.1 := by
      apply hblkOf_eq b.1 b.2 _ (Nat.le_add_right _ _)
      have := hbStart_le_end b.1 b.2; have hlt := (σb b off).2; have := hbLen_def b.1; omega
    have hsub : bStart b.1 + (σb b off).1 - bStart b.1 = (σb b off).1 := Nat.add_sub_cancel_left _ _
    have hdep : ∀ (b' : Fin B) (j : ℕ) (hj : j < bLen b'.1),
        b' = b → j = (σb b off).1 →
        bStart b'.1 + ((σb b').symm ⟨j, hj⟩).1 = bStart b.1 + off.1 := by
      rintro _ _ _ rfl rfl
      simp
    trans (bStart b.1 + off.1)
    · exact hdep ⟨blkOf _, hblkOf_lt _⟩ _ _ (Fin.ext hb_same) (by rw [hb_same]; exact hsub)
    · have h1 := (hblkOf_mem i.1 i.2).1
      change bStart b.1 ≤ i.1 at h1
      dsimp only [off]; omega
  have hτ_right : Function.RightInverse τInv τFun := by
    intro i
    ext
    dsimp only [τFun, τInv]
    let b : Fin B := ⟨blkOf i.1, hblkOf_lt i.1⟩
    have hoff_lt : i.1 - bStart b.1 < bLen b.1 := by
      have h1 := hblkOf_mem i.1 i.2; have h2 := hbLen_def b.1; dsimp only [b] at h2 ⊢; omega
    let off : Fin (bLen b.1) := ⟨i.1 - bStart b.1, hoff_lt⟩
    have hb_same : blkOf (bStart b.1 + ((σb b).symm off).1) = b.1 := by
      apply hblkOf_eq b.1 b.2 _ (Nat.le_add_right _ _)
      have := hbStart_le_end b.1 b.2; have hlt := ((σb b).symm off).2; have := hbLen_def b.1; omega
    have hsub : bStart b.1 + ((σb b).symm off).1 - bStart b.1 = ((σb b).symm off).1 :=
      Nat.add_sub_cancel_left _ _
    have hdep : ∀ (b' : Fin B) (j : ℕ) (hj : j < bLen b'.1),
        b' = b → j = ((σb b).symm off).1 →
        bStart b'.1 + (σb b' ⟨j, hj⟩).1 = bStart b.1 + off.1 := by
      rintro _ _ _ rfl rfl
      simp
    trans (bStart b.1 + off.1)
    · exact hdep ⟨blkOf _, hblkOf_lt _⟩ _ _ (Fin.ext hb_same) (by rw [hb_same]; exact hsub)
    · have h1 := (hblkOf_mem i.1 i.2).1
      change bStart b.1 ≤ i.1 at h1
      dsimp only [off]; omega
  let τ : Equiv.Perm (Fin n) := ⟨τFun, τInv, hτ_left, hτ_right⟩
  let π : Equiv.Perm (Fin n) := τ.trans π₀
  let f : Fin n → Fin d → ℝ := w ∘ π
  have hblk_sub_eq : ∀ (b : Fin B) (a c : ℕ), bStart b.1 ≤ a → a ≤ c → c ≤ bEnd b.1 →
      finIntervalSum f a c =
        finIntervalSum ((fun j : Fin (bLen b.1) =>
          w₀ ⟨bStart b.1 + j.1, by
            have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩) ∘ σb b)
          (a - bStart b.1) (c - bStart b.1) := by
    intro b a c ha hac hc
    unfold finIntervalSum
    refine Finset.sum_bij (fun i hi => ⟨i.1 - bStart b.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have := hbLen_def b.1; omega⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv : i₁.1 - bStart b.1 = i₂.1 - bStart b.1 := by simpa [Fin.ext_iff] using h
        exact Fin.ext (by omega))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨bStart b.1 + j.1, by have := hbEnd_le_n b.1 b.2; omega⟩,
          by simp; omega, by ext; simp⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hbi : blkOf i.1 = b.1 := hblkOf_eq b.1 b.2 i.1 (by omega) (by omega)
        have hdep : ∀ (b' : Fin B) (hj : i.1 - bStart b'.1 < bLen b'.1)
            (hj' : i.1 - bStart b.1 < bLen b.1), b' = b →
            bStart b'.1 + (σb b' ⟨i.1 - bStart b'.1, hj⟩).1 =
            bStart b.1 + (σb b ⟨i.1 - bStart b.1, hj'⟩).1 := by
          rintro _ _ _ rfl; rfl
        exact congrArg w₀ (Fin.ext (hdep _ _ _ (Fin.ext hbi))))
  have hblk_whole_eq : ∀ b : Fin B,
      finIntervalSum f (bStart b.1) (bEnd b.1) = finIntervalSum w₀ (bStart b.1) (bEnd b.1) := by
    intro b
    let wb : Fin (bLen b.1) → Fin d → ℝ := fun j =>
      w₀ ⟨bStart b.1 + j.1, by
        have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩
    rw [hblk_sub_eq b (bStart b.1) (bEnd b.1) le_rfl (hbStart_le_end b.1 b.2) le_rfl,
      Nat.sub_self, finIntervalSum_full]
    change ∑ j : Fin (bLen b.1), wb (σb b j) = _
    rw [Equiv.sum_comp (σb b) wb]
    unfold finIntervalSum
    refine Finset.sum_bij (fun j _ => ⟨bStart b.1 + j.1, by
        have := hbEnd_le_n b.1 b.2; have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; omega⟩)
      (fun j _ => by have := hbStart_le_end b.1 b.2; have := hbLen_def b.1; simp; omega)
      (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1 - bStart b.1, by have := hbLen_def b.1; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)
  let bBound : ℕ → ℕ := fun b => if b < B then b * d else n
  have hbBound_mono : ∀ b₁ b₂ : ℕ, b₁ ≤ b₂ → bBound b₁ ≤ bBound b₂ := by
    intro b₁ b₂ h12
    dsimp only [bBound]
    split_ifs with h1 h2
    · exact Nat.mul_le_mul_right d h12
    · have hmul : B * d ≤ n := Nat.div_mul_le_self n d
      exact (Nat.mul_le_mul_right d (show b₁ ≤ B by omega)).trans hmul
    · omega
    · exact le_rfl
  have hbBound_le_n : ∀ b : ℕ, bBound b ≤ n := fun b => by
    dsimp only [bBound]
    split_ifs with h
    · have hmul : B * d ≤ n := Nat.div_mul_le_self n d
      exact (Nat.mul_le_mul_right d (by omega)).trans hmul
    · exact le_rfl
  have hbBound_start : ∀ b < B, bBound b = bStart b := fun b hb => by
    dsimp only [bBound, bStart]; rw [ite_eq_left hb]
  have hbBound_end : ∀ b < B, bBound (b + 1) = bEnd b := fun _ _ => rfl
  have hblk_run_eq : ∀ b₁ b₂ : ℕ, b₁ ≤ b₂ → b₂ ≤ B →
      finIntervalSum f (bBound b₁) (bBound b₂) = finIntervalSum w₀ (bBound b₁) (bBound b₂) := by
    intro b₁ b₂ hb12 hb2B
    induction b₂ with
    | zero =>
      have hb10 : b₁ = 0 := by omega
      subst hb10
      rw [finIntervalSum_empty _ le_rfl, finIntervalSum_empty _ le_rfl]
    | succ m ih =>
      by_cases h1 : b₁ = m + 1
      · subst h1
        rw [finIntervalSum_empty _ le_rfl, finIntervalSum_empty _ le_rfl]
      · have hb1m : b₁ ≤ m := by omega
        have hmB : m < B := by omega
        rw [finIntervalSum_split f (hbBound_mono b₁ m hb1m) (hbBound_mono m (m + 1) (Nat.le_succ m)),
          finIntervalSum_split w₀ (hbBound_mono b₁ m hb1m) (hbBound_mono m (m + 1) (Nat.le_succ m)),
          ih hb1m (by omega), hbBound_start m hmB, hbBound_end m hmB, hblk_whole_eq ⟨m, hmB⟩]
  have hlin_bound : ∀ a c : ℕ, a ≤ c → c ≤ n →
      ‖finIntervalSum f a c‖ ≤ 64 * K * spencerH d (min (c - a) d) := by
    intro a c hac hcn
    by_cases heq : a = c
    · subst heq
      rw [finIntervalSum_empty _ le_rfl, norm_zero, Nat.sub_self, min_eq_left (Nat.zero_le _),
        spencerH_zero, mul_zero]
    have halt : a < c := by omega
    let b₁ : Fin B := ⟨blkOf a, hblkOf_lt a⟩
    let b₂ : Fin B := ⟨blkOf (c - 1), hblkOf_lt (c - 1)⟩
    have ha_mem : bStart b₁.1 ≤ a ∧ a < bEnd b₁.1 := hblkOf_mem a (by omega)
    have hc_mem : bStart b₂.1 ≤ c - 1 ∧ c - 1 < bEnd b₂.1 := hblkOf_mem (c - 1) (by omega)
    have hb12 : b₁.1 ≤ b₂.1 := by
      dsimp only [b₁, b₂, blkOf]
      exact min_le_min (Nat.div_le_div_right (by omega)) le_rfl
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hsame : b₁.1 = b₂.1
    · have hc_le_end : c ≤ bEnd b₁.1 := by
        have : c - 1 < bEnd b₁.1 := by rw [hsame]; exact hc_mem.2
        omega
      rw [hblk_sub_eq b₁ a c ha_mem.1 hac hc_le_end]
      have hsub_len : c - bStart b₁.1 - (a - bStart b₁.1) = c - a := by omega
      have h1 := hσb_int b₁ (a - bStart b₁.1) (c - bStart b₁.1) (by omega)
        (by have := hbLen_def b₁.1; omega)
      rw [hsub_len] at h1
      by_cases hlen_d : c - a ≤ d
      · rw [min_eq_left hlen_d]
        have hH := spencerH_nonneg d (c - a)
        calc ‖finIntervalSum ((fun j : Fin (bLen b₁.1) => _) ∘ σb b₁) (a - bStart b₁.1) (c - bStart b₁.1)‖
            ≤ 32 * K * spencerH d (c - a) := h1
          _ ≤ 64 * K * spencerH d (c - a) := by nlinarith
      · rw [min_eq_right (by omega)]
        have hca_le_2d : c - a ≤ 2 * d := by
          have hlt := hbLen_lt_2d b₁.1 b₁.2; have := hbLen_def b₁.1; omega
        have hH_le : spencerH d (c - a) ≤ (3 : ℝ) / 2 * spencerH d d := by
          have hmono := spencerH_mono (d := d) hca_le_2d le_rfl
          have h2d := spencerH_two_mul_le (d := d) (s := d) le_rfl
          exact hmono.trans (h2d.trans (mul_le_mul_of_nonneg_right hsqrt2 (spencerH_nonneg d d)))
        calc ‖finIntervalSum ((fun j : Fin (bLen b₁.1) => _) ∘ σb b₁) (a - bStart b₁.1) (c - bStart b₁.1)‖
            ≤ 32 * K * spencerH d (c - a) := h1
          _ ≤ 32 * K * ((3 : ℝ) / 2 * spencerH d d) :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
          _ ≤ 64 * K * spencerH d d := by
              have hH := spencerH_nonneg d d
              nlinarith
    · have hb1_lt : b₁.1 < b₂.1 := by omega
      have hsp1 : a ≤ bEnd b₁.1 := ha_mem.2.le
      have hsp2 : bEnd b₁.1 ≤ bStart b₂.1 := by
        rw [← hbBound_end b₁.1 b₁.2, ← hbBound_start b₂.1 b₂.2]
        exact hbBound_mono (b₁.1 + 1) b₂.1 (by omega)
      have hsp3 : bStart b₂.1 ≤ c := by omega
      rw [finIntervalSum_split f hsp1 (hsp2.trans hsp3),
        finIntervalSum_split f hsp2 hsp3]
      have hp1 : ‖finIntervalSum f a (bEnd b₁.1)‖ ≤ 16 * K * spencerH d (bEnd b₁.1 - a) := by
        rw [hblk_sub_eq b₁ a (bEnd b₁.1) ha_mem.1 hsp1 le_rfl]
        have heq2 : a - bStart b₁.1 = bLen b₁.1 - (bEnd b₁.1 - a) := by
          have := hbLen_def b₁.1; omega
        rw [heq2]
        exact hσb_suf b₁ (bEnd b₁.1 - a) (by have := hbLen_def b₁.1; omega)
      have hp3 : ‖finIntervalSum f (bStart b₂.1) c‖ ≤ 16 * K * spencerH d (c - bStart b₂.1) := by
        rw [hblk_sub_eq b₂ (bStart b₂.1) c le_rfl hsp3 (by omega), Nat.sub_self]
        exact hσb_pre b₂ (c - bStart b₂.1) (by have := hbLen_def b₂.1; omega)
      have hp1_len : bEnd b₁.1 - a ≤ c - a := by omega
      have hp3_len : c - bStart b₂.1 ≤ c - a := by omega
      have hlen1 : bEnd b₁.1 - a ≤ 2 * d := by
        have := hbLen_lt_2d b₁.1 b₁.2; have := hbLen_def b₁.1; omega
      have hlen3 : c - bStart b₂.1 ≤ 2 * d := by
        have := hbLen_lt_2d b₂.1 b₂.2; have := hbLen_def b₂.1; omega
      have hH_le_2d : ∀ u : ℕ, u ≤ 2 * d → spencerH d u ≤ (3 : ℝ) / 2 * spencerH d d := fun u hu =>
        (spencerH_mono (d := d) hu le_rfl).trans
          ((spencerH_two_mul_le (d := d) (s := d) le_rfl).trans
            (mul_le_mul_of_nonneg_right hsqrt2 (spencerH_nonneg d d)))
      by_cases hmid_empty : b₁.1 + 1 = b₂.1
      · have hbe_eq : bEnd b₁.1 = bStart b₂.1 := by
          rw [← hbBound_end b₁.1 b₁.2, ← hbBound_start b₂.1 b₂.2, hmid_empty]
        rw [hbe_eq, finIntervalSum_empty _ le_rfl, zero_add]
        have htri := norm_add_le (finIntervalSum f a (bStart b₂.1)) (finIntervalSum f (bStart b₂.1) c)
        rw [hbe_eq] at hp1 hp1_len hlen1
        by_cases hlen_d : c - a ≤ d
        · rw [min_eq_left hlen_d]
          have hm1 : 16 * K * spencerH d (bStart b₂.1 - a) ≤ 16 * K * spencerH d (c - a) :=
            mul_le_mul_of_nonneg_left (spencerH_mono (d := d) hp1_len (by omega)) (by positivity)
          have hm3 : 16 * K * spencerH d (c - bStart b₂.1) ≤ 16 * K * spencerH d (c - a) :=
            mul_le_mul_of_nonneg_left (spencerH_mono (d := d) hp3_len (by omega)) (by positivity)
          have hH := spencerH_nonneg d (c - a)
          nlinarith
        · rw [min_eq_right (by omega)]
          have hm1 : 16 * K * spencerH d (bStart b₂.1 - a) ≤ 24 * K * spencerH d d := by
            have := mul_le_mul_of_nonneg_left (hH_le_2d _ hlen1) (by positivity : (0 : ℝ) ≤ 16 * K)
            linarith
          have hm3 : 16 * K * spencerH d (c - bStart b₂.1) ≤ 24 * K * spencerH d d := by
            have := mul_le_mul_of_nonneg_left (hH_le_2d _ hlen3) (by positivity : (0 : ℝ) ≤ 16 * K)
            linarith
          have hH := spencerH_nonneg d d
          nlinarith
      · have hb_mid_lt : b₁.1 + 1 < b₂.1 := by omega
        have hca_ge_d : d ≤ c - a := by
          have hblk_d := hbLen_ge_d (b₁.1 + 1) (by omega)
          have hdef := hbLen_def (b₁.1 + 1)
          have h1 : bEnd b₁.1 = bStart (b₁.1 + 1) := by
            rw [← hbBound_end b₁.1 b₁.2, ← hbBound_start (b₁.1 + 1) (by omega)]
          have h2 : bEnd (b₁.1 + 1) ≤ bStart b₂.1 := by
            rw [← hbBound_end (b₁.1 + 1) (by omega), ← hbBound_start b₂.1 b₂.2]
            exact hbBound_mono (b₁.1 + 2) b₂.1 (by omega)
          omega
        rw [min_eq_right hca_ge_d]
        have hmid_norm : ‖finIntervalSum f (bEnd b₁.1) (bStart b₂.1)‖ ≤ K * spencerH d d := by
          have hb2_le : b₂.1 ≤ B := b₂.2.le
          rw [← hbBound_end b₁.1 b₁.2, ← hbBound_start b₂.1 b₂.2,
            hblk_run_eq (b₁.1 + 1) b₂.1 (by omega) hb2_le]
          have h4 := hw₀_int (bBound (b₁.1 + 1)) (bBound b₂.1)
            (hbBound_mono _ _ (by omega)) (hbBound_le_n _)
          have hsqrt_le : Real.sqrt (d : ℝ) ≤ spencerH d d := by
            have hsq : (Real.sqrt (d : ℝ)) ^ 2 ≤ (spencerH d d) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg d), spencerH_sq hd (by omega)]
              have hlog := log_two_exp_ratio_ge_one (d := d) hd (by omega)
              nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
            nlinarith [Real.sqrt_nonneg (d : ℝ), spencerH_nonneg d d]
          have h4' : 4 * C0 * Real.sqrt (d : ℝ) ≤ K * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right hK_geC (Real.sqrt_nonneg (d : ℝ))
          have h5' : K * Real.sqrt (d : ℝ) ≤ K * spencerH d d :=
            mul_le_mul_of_nonneg_left hsqrt_le hK_pos.le
          exact h4.trans (h4'.trans h5')
        have hm1 : 16 * K * spencerH d (bEnd b₁.1 - a) ≤ 24 * K * spencerH d d := by
          have := mul_le_mul_of_nonneg_left (hH_le_2d _ hlen1) (by positivity : (0 : ℝ) ≤ 16 * K)
          linarith
        have hm3 : 16 * K * spencerH d (c - bStart b₂.1) ≤ 24 * K * spencerH d d := by
          have := mul_le_mul_of_nonneg_left (hH_le_2d _ hlen3) (by positivity : (0 : ℝ) ≤ 16 * K)
          linarith
        have hH := spencerH_nonneg d d
        have htri1 := norm_add_le (finIntervalSum f a (bEnd b₁.1))
          (finIntervalSum f (bEnd b₁.1) (bStart b₂.1) + finIntervalSum f (bStart b₂.1) c)
        have htri2 := norm_add_le (finIntervalSum f (bEnd b₁.1) (bStart b₂.1))
          (finIntervalSum f (bStart b₂.1) c)
        nlinarith
  refine ⟨π, fun start k hstart hk1 hkhalf => ?_⟩
  have hlin := cyclic_sum_eq_linear_or_wrap hn f hstart (k := k) (by omega)
  change ‖∑ j : Fin k, f ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩‖ ≤ _
  rw [hlin]
  split_ifs with hle
  · have h1 := hlin_bound start (start + k) (by omega) hle
    rw [Nat.add_sub_cancel_left] at h1
    have hH := spencerH_nonneg d (min k d)
    have h2 : 64 * K * spencerH d (min k d) ≤ 128 * K * spencerH d (min k d) :=
      mul_le_mul_of_nonneg_right (by linarith) hH
    exact h1.trans h2
  · have htri := norm_add_le (finIntervalSum f start n) (finIntervalSum f 0 (start + k - n))
    have h1 := hlin_bound start n (by omega) le_rfl
    have h2 := hlin_bound 0 (start + k - n) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero] at h2
    have hm1 : 64 * K * spencerH d (min (n - start) d) ≤ 64 * K * spencerH d (min k d) :=
      mul_le_mul_of_nonneg_left
        (spencerH_mono (d := d) (show min (n - start) d ≤ min k d by omega) (by omega)) (by positivity)
    have hm2 : 64 * K * spencerH d (min (start + k - n) d) ≤ 64 * K * spencerH d (min k d) :=
      mul_le_mul_of_nonneg_left
        (spencerH_mono (d := d) (show min (start + k - n) d ≤ min k d by omega) (by omega)) (by positivity)
    linarith

/-- **Theorem 10, Part 1 (`SpecGate.cyclicIntervalsUpper`)**: unconditional proof! -/
theorem thm_cyclicIntervalsUpper : SpecGate.cyclicIntervalsUpper := by
  obtain ⟨_, C0, hC0_pos, horders⟩ := cor_sharp_orders
  let K : ℝ := max 4040 (4 * C0)
  have hK_ge : 4040 ≤ K := le_max_left _ _
  have hK_geC : 4 * C0 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  refine ⟨200 * K, by positivity, fun d n hd hn v hv => ?_⟩
  have hvn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let vbar : Fin d → ℝ := ((1 : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i)
  let w : Fin n → Fin d → ℝ := fun j => v j - vbar
  have hw_sum : ∑ j : Fin n, w j = 0 := by
    dsimp only [w, vbar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [hcancel, one_smul, sub_self]
  have hv_norm : ∀ j, ‖v j‖ ≤ 1 := fun j => mem_cube_iff_norm_le_one.mp (hv j)
  have hvbar_norm : ‖vbar‖ ≤ 1 := by
    dsimp only [vbar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / (n : ℝ)) * ‖∑ i : Fin n, v i‖
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv_norm i) (by positivity)
      _ = 1 := by simp [hvn_pos.ne']
  have hw_norm : ∀ j, ‖w j‖ ≤ 2 := fun j => by
    calc ‖v j - vbar‖ ≤ ‖v j‖ + ‖vbar‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hv_norm j, hvbar_norm]
  have hw_diff : ∀ i j, ‖w i - w j‖ ≤ 2 := fun i j => by
    have heq : w i - w j = v i - v j := by dsimp only [w]; abel
    rw [heq]
    calc ‖v i - v j‖ ≤ ‖v i‖ + ‖v j‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hv_norm i, hv_norm j]
  suffices hmain : ∃ π : Equiv.Perm (Fin n),
      ∀ (start k : ℕ), start < n → 1 ≤ k → k ≤ n / 2 →
        ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤
          128 * K * spencerH d (min k d) by
    obtain ⟨π, hπ⟩ := hmain
    have hcomp_sum : ∑ i : Fin n, (w ∘ π) i = 0 := (Equiv.sum_comp π w).trans hw_sum
    refine ⟨π, fun start k hk => ?_⟩
    have hmod_start :
        (∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)) =
        (∑ j : Fin k, w (π ⟨(start % n + j.1) % n, Nat.mod_lt _ hn⟩)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ext; exact (Nat.mod_add_mod start n j.1).symm
    change ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤
      200 * K * SpecDefs.intervalProfile d (min k (min (n - k) d))
    by_cases hk0 : k = 0
    · subst hk0; simp [intervalProfile_zero]
    by_cases hkn : k = n
    · subst hkn
      have hcomp := cyclic_sum_complement hn (w ∘ π) hcomp_sum start k le_rfl
      have hzero_rhs : (∑ j : Fin (k - k), (w ∘ π) ⟨((start + k) % k + j.1) % k, Nat.mod_lt _ hn⟩) = 0 :=
        Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
      rw [hzero_rhs, neg_zero] at hcomp
      change ‖∑ j : Fin k, (w ∘ π) ⟨(start + j.1) % k, Nat.mod_lt _ hn⟩‖ ≤ _
      rw [hcomp, norm_zero, Nat.sub_self, min_eq_left (Nat.zero_le _), min_eq_right (Nat.zero_le _),
        intervalProfile_zero, mul_zero]
    let k' := min k (n - k)
    have hk'_ge1 : 1 ≤ k' := by dsimp only [k']; omega
    have hk'_le : k' ≤ n / 2 := by dsimp only [k']; omega
    have hmin_eq : min k (min (n - k) d) = min k' d := by dsimp only [k']; omega
    rw [hmin_eq]
    have hbound_H : ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤
        128 * K * spencerH d (min k' d) ∧
        ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤ 2 * (k' : ℝ) := by
      by_cases hle : k ≤ n - k
      · have hk'_eq : k' = k := min_eq_left hle
        rw [hk'_eq, hmod_start]
        refine ⟨hπ (start % n) k (Nat.mod_lt _ hn) (by omega) (by omega), ?_⟩
        calc ‖∑ j : Fin k, w (π ⟨(start % n + j.1) % n, Nat.mod_lt _ hn⟩)‖
            ≤ ∑ j : Fin k, ‖w (π ⟨(start % n + j.1) % n, Nat.mod_lt _ hn⟩)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun _ _ => hw_norm _
          _ = 2 * (k : ℝ) := by simp [mul_comm]
      · have hk'_eq : k' = n - k := min_eq_right (by omega)
        have hcomp := cyclic_sum_complement hn (w ∘ π) hcomp_sum start k hk
        change ‖∑ j : Fin k, (w ∘ π) ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩‖ ≤ _ ∧
          ‖∑ j : Fin k, (w ∘ π) ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩‖ ≤ _
        rw [hcomp, norm_neg, hk'_eq]
        refine ⟨hπ ((start + k) % n) (n - k) (Nat.mod_lt _ hn) (by omega) (by omega), ?_⟩
        calc ‖∑ j : Fin (n - k), (w ∘ π) ⟨((start + k) % n + j.1) % n, Nat.mod_lt _ hn⟩‖
            ≤ ∑ j : Fin (n - k), ‖(w ∘ π) ⟨((start + k) % n + j.1) % n, Nat.mod_lt _ hn⟩‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin (n - k), (2 : ℝ) := Finset.sum_le_sum fun _ _ => hw_norm _
          _ = 2 * ((n - k : ℕ) : ℝ) := by simp [mul_comm]
    let s := min k' d
    have hs1 : 1 ≤ s := by dsimp only [s]; omega
    have hsd : s ≤ d := Nat.min_le_right _ _
    have hsqrt2 : Real.sqrt 2 ≤ 15 / 10 := by
      have : (2 : ℝ) ≤ (15 / 10) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hH_le := spencerH_le_sqrt_two_mul_sqrt_log hs1 hsd
    have hbound1 : ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤
        200 * K * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
      have hnn := Real.sqrt_nonneg ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)))
      have hH2 : spencerH d s ≤ (15 : ℝ) / 10 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
        hH_le.trans (mul_le_mul_of_nonneg_right hsqrt2 hnn)
      have h1 : 128 * K * spencerH d s ≤
          192 * K * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hH2 (by positivity : (0 : ℝ) ≤ 128 * K)
        linarith
      have h2 : 192 * K * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) ≤
          200 * K * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      exact hbound_H.1.trans (h1.trans h2)
    have hbound2 : ‖∑ j : Fin k, w (π ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩)‖ ≤
        200 * K * (s : ℝ) := by
      by_cases hkd : k' ≤ d
      · have hs_eq : s = k' := min_eq_left hkd
        rw [hs_eq]
        have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
        nlinarith [hbound_H.2, hK_ge]
      · have hs_eq : s = d := min_eq_right (by omega)
        rw [hs_eq] at hbound1 ⊢
        have hdiv : Real.exp 1 * (d : ℝ) / (d : ℝ) = Real.exp 1 := by
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
          field_simp
        rw [hdiv, Real.log_exp, mul_one] at hbound1
        have hrt : Real.sqrt (d : ℝ) ≤ (d : ℝ) := sqrt_le_self_of_one_le (by exact_mod_cast hd)
        nlinarith
    unfold SpecDefs.intervalProfile
    rw [ite_eq_right (by omega), mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hbound2 hbound1
  by_cases hnd : n < d
  · have htot : ‖∑ j : Fin n, w j‖ ≤ K * spencerH d n := by
      rw [hw_sum, norm_zero]
      exact mul_nonneg hK_pos.le (spencerH_nonneg d n)
    obtain ⟨π, hpre, hsuf, hint⟩ := refine_block hd hK_ge n hn (by omega) w hw_norm hw_diff htot
    refine ⟨π, fun start k hstart hk1 hkhalf => ?_⟩
    have hmin : min k d = k := min_eq_left (by omega)
    rw [hmin]
    have hlin := cyclic_sum_eq_linear_or_wrap hn (w ∘ π) hstart (k := k) (by omega)
    change ‖∑ j : Fin k, (w ∘ π) ⟨(start + j.1) % n, Nat.mod_lt _ hn⟩‖ ≤ _
    rw [hlin]
    split_ifs with hle
    · have h1 := hint start (start + k) (by omega) hle
      rw [Nat.add_sub_cancel_left] at h1
      nlinarith [spencerH_nonneg d k]
    · have htri := norm_add_le (finIntervalSum (w ∘ π) start n)
        (finIntervalSum (w ∘ π) 0 (start + k - n))
      have h1 : ‖finIntervalSum (w ∘ π) start n‖ ≤ 16 * K * spencerH d (n - start) := by
        have hs_eq : start = n - (n - start) := by omega
        conv_lhs => rw [hs_eq]
        exact hsuf (n - start) (by omega)
      have h2 := hpre (start + k - n) (by omega)
      have hm1 : 16 * K * spencerH d (n - start) ≤ 16 * K * spencerH d k :=
        mul_le_mul_of_nonneg_left (spencerH_mono (d := d) (show n - start ≤ k by omega) (by omega)) (by positivity)
      have hm2 : 16 * K * spencerH d (start + k - n) ≤ 16 * K * spencerH d k :=
        mul_le_mul_of_nonneg_left (spencerH_mono (d := d) (show start + k - n ≤ k by omega) (by omega)) (by positivity)
      have h32 : 32 * K * spencerH d k ≤ 128 * K * spencerH d k :=
        mul_le_mul_of_nonneg_right (by linarith) (spencerH_nonneg d k)
      linarith
  · have hdn : d ≤ n := by omega
    obtain ⟨π₀, hπ₀⟩ := (horders d n hd hn v hv).2
    have hw₀_pre : ∀ k : ℕ, k ≤ n → ‖finIntervalSum (w ∘ π₀) 0 k‖ ≤ 2 * C0 * Real.sqrt (d : ℝ) := by
      intro k hk
      have heq : finIntervalSum (w ∘ π₀) 0 k =
          (∑ j : Fin k, v (π₀ (Fin.castLE hk j))) - ((k : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i) := by
        unfold finIntervalSum
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 ≤ j.1 ∧ j.1 < k), (w ∘ π₀) j =
            ∑ j : Fin k, w (π₀ (Fin.castLE hk j)) := by
          refine (Finset.sum_bij (fun (j : Fin k) _ => Fin.castLE hk j)
            (fun j _ => by simp [Fin.castLE])
            (fun _ _ _ _ h => Fin.castLE_injective hk h)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hbij]
        dsimp only [w, vbar]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        congr 2; ring
      rw [heq]
      exact hπ₀ k hk
    exact cyclicIntervalsUpper_large hd hdn hK_ge hK_geC w hw_norm hw_diff π₀ hw₀_pre

end SharpSteinitz
