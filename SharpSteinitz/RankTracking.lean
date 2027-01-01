module

public import SharpSteinitz.CubePrior

@[expose] public section

namespace SharpSteinitz

/-- The part of the fixed-prior constant that grows with rank. -/
noncomputable def rankLoss (q : ℕ) : ℝ := C_prior_step ^ priorDepth q

lemma rankLoss_one (q : ℕ) : 1 ≤ rankLoss q := one_le_pow₀ C_prior_step_ge_one

lemma rankLoss_pos (q : ℕ) : 0 < rankLoss q := zero_lt_one.trans_le (rankLoss_one q)

/-- A rank for which the inverse depth loss is an admissible value of b.
This restriction involves no list length. -/
def RankFits (q d : ℕ) : Prop := 2 * (q : ℝ) * (rankLoss q) ^ 6 ≤ (d : ℝ)

theorem rankLoss_le_log_sq {d q : ℕ} (hd : IsLargeBandDim d) (hq : q ≤ d) :
    rankLoss q ≤ ((1 + Nat.log 2 d : ℕ) : ℝ) ^ 2 := by
  have h2 := q_pos_of_largeBandDim hd
  have hp := zero_lt_one.trans_le C_prior_step_ge_one
  have hc : C_prior_step ≤ (10 : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 80 ≤ 100)
  have hcl := (eq_classes_budget hd le_rfl (Nat.pow_log_le_self 2 (by omega))
    (Nat.lt_pow_succ_log_self Nat.one_lt_two d)).2.2.1 C_prior_step hp hc
  have hlog := logStar_mono (by omega : 2 + q ≤ 2 * d)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hcl 2)
  rw [← pow_mul]
  exact pow_le_pow_right₀ C_prior_step_ge_one
    ((priorDepth_le_logStar q).trans (by omega))

lemma rankLoss_inv_admissible {d q : ℕ} (hd : IsLargeBandDim d) (hq : q ≤ d) :
    (d : ℝ) ^ (-1 / 32 : ℝ) ≤ (rankLoss q)⁻¹ := by
  have h2 := q_pos_of_largeBandDim hd
  have hc := (eq_classes_budget hd le_rfl (Nat.pow_log_le_self 2 (by omega))
    (Nat.lt_pow_succ_log_self Nat.one_lt_two d)).2.1.1
  refine hc.trans ?_
  unfold classB
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (rankLoss_pos q) ((rankLoss_le_log_sq hd hq).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 1 + Nat.log 2 d)) (by decide : 2 ≤ 4)))

lemma rank_price {d : ℕ} (hd : 1 ≤ d) (H : Submodule ℝ (Fin d → ℝ))
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 2 * (Module.finrank ℝ H : ℝ) ≤ b ^ 6 * (d : ℝ)) :
    costCb (rootExtSpace d) b H ⊥ ν μ ≤ 2500 * b * d := by
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have ha := (extGamma_nonneg_le hd (rootExtSpace d) H hu).2
  rw [sum_lawU hν] at ha
  have hz := (extGamma_nonneg_le hd (rootExtSpace d) ⊥ hu).1
  have hrd : (Module.finrank ℝ H : ℝ) ≤ d := by
    have hh := Submodule.finrank_mono (show H ≤ ⊤ from le_top)
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hh
    exact_mod_cast hh
  have hcost : b ^ (-2 : ℤ) * (Module.finrank ℝ H : ℝ) ≤ b * d := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (by positivity)]
    have hp : b ^ 6 ≤ b ^ 3 := pow_le_pow_of_le_one hb.le hb1 (by decide)
    linarith only [hr, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) d),
      Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ H)]
  unfold costCb extDelta extG
  rw [finrank_bot, Nat.cast_zero, sub_zero, zero_add]
  have he := priceEntropy_le_two_mul_d hν hμ
  linarith only [hcost, mul_le_mul_of_nonneg_left ha hb.le,
    mul_nonneg hb.le hz, mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hrd hb.le, mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) d)]

/-- In a low-rank subspace the b-weighted price absorbs the entire depth
factor, uniformly for all comparison times and every finite length. -/
theorem rank_tracking {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (H : Submodule ℝ (Fin d → ℝ)) (hfit : RankFits (Module.finrank ℝ H) d)
    {v : Fin n → Fin d → ℝ} (hv : ∀ j, v j ∈ Cube d) (hvH : ∀ j, v j ∈ H) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖trackingVec v t s‖ ≤ 2500 * C_prior_base * Real.sqrt (d : ℝ) := by
  let q := Module.finrank ℝ H
  have hd' : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hqd : q ≤ d := by
    have h := Submodule.finrank_mono (show H ≤ ⊤ from le_top)
    rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  have hf : Module.finrank ℝ ↥(H ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ))) = q := by
    have hh := (subspace_orth_split (show (⊥ : Submodule ℝ (Fin d → ℝ)) ≤ H from bot_le)).2.2.2.2.2.2
    rwa [finrank_bot, add_zero] at hh
  let b := (rankLoss q)⁻¹
  have hb : 0 < b := inv_pos.mpr (rankLoss_pos q)
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (rankLoss_one q)
  have h2 : 2 * (q : ℝ) ≤ b ^ 6 * d := by
    unfold b
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos (rankLoss_pos q) _), mul_comm]
    exact hfit
  have hν := isProbVec_symAvgLaw (atom_is_probability (⟨0, hd'⟩ : Fin d))
  obtain ⟨_, _, hmarks⟩ := prop_prior_ind q hd' (rootExtSpace d) bot_le
    (posDefOnΛ_bot _) hf (rankLoss_inv_admissible hd hqd) hb1 h2 v hvH
    (fun j => rootExtSpace_starNorm_le_one (hv j))
    (fun _ _ => 1) (by simp) (by simp) (fun _ _ => 0) (by simp)
    (fun _ _ => 0) (fun _ => 1) (fun _ => 0) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp only [mul_zero, tsum_zero]; positivity) ∅
  obtain ⟨t, _, hi, hend, _, htest⟩ := hmarks hν
  refine ⟨t, hi, fun j => ?_, fun s hs => ?_⟩
  · have hgap : 0 < ((2 + q : ℕ) : ℝ) ^ (-(C_prior_exp : ℤ)) / (n : ℝ) := by positivity
    exact ⟨hgap.trans_le (hend j).1, (hend j).2.trans_lt (sub_lt_self _ hgap)⟩
  have hc := C_prior_base_pos
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2500 * C_prior_base * Real.sqrt (d : ℝ))]
  intro i
  obtain ⟨e, _, he, _, hpair⟩ := (htest s hs.1 hs.2).2 (atom_is_probability i)
  have heq : e = trackingVec v t s := by
    simpa only [Submodule.mem_bot, sub_eq_zero, zero_mul, tsum_zero, add_zero, trackingVec] using he
  rw [lawMean_symAvgLaw, sub_zero, atom_mean_pair, heq, show (rootExtSpace d).V = 1 from rfl,
    Matrix.one_mulVec] at hpair
  rw [Real.norm_eq_abs]
  have hcost := rank_price hd' H hν (atom_is_probability i) hb hb1 h2
  refine hpair.trans ((mul_le_mul_of_nonneg_left hcost
    (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity : Real.sqrt (d : ℝ) ≠ 0),
    mul_assoc (2500 * C_prior_base), Real.mul_self_sqrt hp.le]
  change C_prior_base * rankLoss q * (2500 * (rankLoss q)⁻¹ * (d : ℝ)) = _
  have := rankLoss_pos q
  field_simp

/-- A sufficient condition for RankFits without the recursive depth. -/
theorem rankFits_of_log {d q : ℕ} (hd : IsLargeBandDim d) (hqd : q ≤ d)
    (hr : 2 * q * (1 + Nat.log 2 d) ^ 12 ≤ d) : RankFits q d := by
  have he := pow_le_pow_left₀ (rankLoss_pos q).le (rankLoss_le_log_sq hd hqd) 6
  rw [← pow_mul] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))).trans
    (by norm_num; exact_mod_cast hr)

noncomputable def columnRank {d n : ℕ} (v : Fin n → Fin d → ℝ) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range v))

/-- Uniform tracking, with no length restriction, throughout the rank
range. The constant also covers all dimensions below the band threshold. -/
theorem tracking_rank_range :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ j, v j ∈ Cube d) →
      (RankFits (columnRank v) d ∨ 2 * columnRank v * (1 + Nat.log 2 d) ^ 12 ≤ d) →
      ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ C * Real.sqrt (d : ℝ) := by
  obtain ⟨C, hc, hb⟩ := tracking_below_band
  have ha := C_prior_base_pos
  refine ⟨max C (2500 * C_prior_base), lt_max_of_lt_left hc, fun d hd n v hv hr => ?_⟩
  by_cases hlarge : IsLargeBandDim d
  · by_cases hn : n = 0
    · subst n
      refine ⟨fun _ => 0, Function.injective_of_subsingleton _, fun j => Fin.elim0 j, fun s _ => ?_⟩
      simp only [trackingVec, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      exact mul_nonneg (hc.le.trans (le_max_left ..)) (Real.sqrt_nonneg _)
    let H := Submodule.span ℝ (Set.range v)
    have hqd : columnRank v ≤ d := by
      have h := Submodule.finrank_mono (show H ≤ ⊤ from le_top)
      rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    have hf := hr.elim id (rankFits_of_log hlarge hqd)
    obtain ⟨t, hi, ht, hm⟩ := rank_tracking hlarge (by omega : 1 ≤ n) H hf hv
      (fun j => Submodule.subset_span (Set.mem_range_self j))
    exact ⟨t, hi, ht, fun s hs => (hm s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))⟩
  · exact ((hb d hd hlarge).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))) n v hv

end SharpSteinitz
