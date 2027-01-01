module

public import SharpSteinitz.TreeSpec
public import SharpSteinitz.SpecGate

@[expose] public section

namespace SharpSteinitz

/-- Tracking at a fixed dimension and a fixed absolute error. -/
def TracksAt (d : ℕ) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), (∀ j, v j ∈ Cube d) →
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ B

theorem cube_lower_witness : SpecGate.lower := by
  intro d hd
  obtain ⟨n, hn, v, hv, hzero, hlow⟩ := thm_lower_bound hd
  refine ⟨n, hn, v, hv, hzero, fun π => ?_⟩
  obtain ⟨k, _, heq⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin (n + 1)))) ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    (fun k => ‖permPrefixSum v π k.1 (Nat.le_of_lt_succ k.2)‖)
  exact ⟨k.1, Nat.le_of_lt_succ k.2, (hlow π).trans_eq heq⟩

theorem sharpOrders_of_tracking : SpecGate.tracking → SpecGate.sharpOrders := by
  rintro ⟨C, hC, h⟩
  refine ⟨cube_lower_witness, C, hC, fun d n hd hn v hv => ⟨?_, ?_⟩⟩
  · intro hzero
    obtain ⟨t, hi, ht, he⟩ := h d hd n v hv
    obtain ⟨π, hπ⟩ := tracking_implies_perm_zero_sum v hzero hi ht
      (B := C * Real.sqrt (d : ℝ)) (by positivity) he
    exact ⟨π, (maxPermPrefixNorm_le_iff v π).mp hπ⟩
  · exact (corollary_sharp_of_tracking hC h).2 d n hd hn v hv

lemma prior_cost_upper {D d : ℕ} (hD : 1 ≤ D) (hdD : d ≤ D)
    (E : ExtSpace D d) {ν μ : Fin D × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    costCb E 1 ⊤ ⊥ ν μ ≤ 2500 * (D : ℝ) := by
  have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
  have ha := (extGamma_nonneg_le hD E ⊤ hu).2
  rw [sum_lawU hν] at ha
  have hb := (extGamma_nonneg_le hD E ⊥ hu).1
  unfold costCb extDelta extG
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_bot, Nat.cast_zero, one_zpow]
  linarith only [ha, hb, priceEntropy_le_two_mul_d hν hμ,
    show (d : ℝ) ≤ (D : ℝ) by exact_mod_cast hdD, Nat.cast_nonneg (α := ℝ) D]

lemma atom_is_probability {D : ℕ} (i : Fin D) :
    IsProbVec (Pi.single (i, true) (1 : ℝ)) := by
  constructor
  · intro s
    rw [Pi.single_apply]
    split <;> norm_num
  · simp [Finset.sum_pi_single']

lemma atom_mean_pair {D : ℕ} (i : Fin D) (x : Fin D → ℝ) :
    dotProduct (lawMean (Pi.single (i, true) 1)) x = x i := by
  simp [lawMean, Pi.single_apply, dotProduct]

/-- Duplicate output coordinates so that Proposition 9 applies with b = 1 and
quotient rank d. A symmetric reference law and positive coordinate atoms recover
the full cube norm. The depth dependence is retained explicitly. -/
theorem cube_prior_tracking {d : ℕ} (hd : 1 ≤ d) :
    TracksAt d (5000 * priorA d * Real.sqrt (d : ℝ)) := by
  intro n v hv
  have ha := priorA_pos d
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0, Function.injective_of_subsingleton _, fun j => Fin.elim0 j, ?_⟩
    intro s _
    simp only [trackingVec, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    positivity
  let D := 2 * d
  have hdD : d ≤ D := by unfold D; omega
  have hD := hd.trans hdD
  let idx : Fin D → Fin d := fun i => if h : i.val < d then ⟨i.val, h⟩ else ⟨0, hd⟩
  have hidx (i : Fin d) : idx (Fin.castLE hdD i) = i := by simp [idx]
  let V : Matrix (Fin D) (Fin d) ℝ := Matrix.of (fun i => Pi.single (idx i) 1)
  have hV (x : Fin d → ℝ) (i : Fin D) : V.mulVec x i = x (idx i) := by
    simp [V, Matrix.mulVec, dotProduct, Pi.single_apply]
  let E : ExtSpace D d := {
    V := V
    Λ := 0
    hΛ := Matrix.PosSemidef.zero
    hNorm := fun x hx => Or.inl (by
      intro h
      apply hx
      ext i
      simpa only [hV, hidx, Pi.zero_apply] using congrFun h (Fin.castLE hdD i)) }
  have hnorm (j : Fin n) : extStarNorm E (v j) ≤ 1 := by
    simp only [extStarNorm, E, extSeminorm, Matrix.zero_mulVec, dotProduct_zero, Real.sqrt_zero]
    refine max_le ((extOutputInf_le_iff zero_le_one).mpr fun i => ?_) zero_le_one
    rw [hV]
    exact abs_le.mpr (hv j _)
  have hb : (D : ℝ) ^ (-1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hD) (by norm_num)
  have h2 : 2 * (d : ℝ) ≤ (1 : ℝ) ^ 6 * (D : ℝ) := by simp [D]
  obtain ⟨_, _, hmarks⟩ := prop_prior_ind d hD E (bot_le : (⊥ : Submodule ℝ (Fin d → ℝ)) ≤ ⊤)
    (posDefOnΛ_bot E) (root_finrank_eq d) hb le_rfl h2 v (fun _ => Submodule.mem_top) hnorm
    (fun _ _ => 1) (by simp) (by simp) (fun _ _ => 0) (by simp)
    (fun _ _ => 0) (fun _ => 1) (fun _ => 0) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp only [mul_zero, tsum_zero]; positivity) ∅
  obtain ⟨t, _, hi, hend, _, htest⟩ :=
    hmarks (isProbVec_symAvgLaw (atom_is_probability (⟨0, hD⟩ : Fin D)))
  refine ⟨t, hi, ?_, ?_⟩
  · intro j
    have hgap : 0 < ((2 + d : ℕ) : ℝ) ^ (-(C_prior_exp : ℤ)) / (n : ℝ) := by positivity
    exact ⟨hgap.trans_le (hend j).1, (hend j).2.trans_lt (sub_lt_self _ hgap)⟩
  intro s hs
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 5000 * priorA d * Real.sqrt (d : ℝ))]
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨e, _, he, _, hp⟩ := (htest s hs.1 hs.2).2 (atom_is_probability (Fin.castLE hdD i))
  have heq : e = trackingVec v t s := by
    simpa only [Submodule.mem_bot, sub_eq_zero, zero_mul, tsum_zero, add_zero, trackingVec] using he
  rw [lawMean_symAvgLaw, sub_zero, atom_mean_pair, heq] at hp
  simp only [E, hV, hidx] at hp
  have hscale : Real.sqrt (d : ℝ) ≤ Real.sqrt (D : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hdD)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcost := prior_cost_upper hD hdD E
    (isProbVec_symAvgLaw (atom_is_probability (⟨0, hD⟩ : Fin D)))
    (atom_is_probability (Fin.castLE hdD i))
  refine hp.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans ?_)
  calc
    _ ≤ priorA d / Real.sqrt (d : ℝ) * (2500 * (D : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le (by positivity) hscale) (by positivity)
    _ = 5000 * priorA d * Real.sqrt (d : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity : Real.sqrt (d : ℝ) ≠ 0),
        mul_assoc (5000 * priorA d), Real.mul_self_sqrt hd0.le]
      simp only [D, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- At a fixed dimension, one uniform bound for zero-sum families ensures both
suprema used for the Steinitz constant are bounded. -/
theorem constant_of_tracksAt {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hb : 0 ≤ B) (ht : TracksAt d B) :
    Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ steinitzConst d ∧
    steinitzConst d ≤ B := by
  have hzero : ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), (∀ j, v j ∈ Cube d) →
      (∑ j, v j = 0) → ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π ≤ B := by
    intro n v hv hsum
    obtain ⟨t, hi, hmem, he⟩ := ht n v hv
    exact tracking_implies_perm_zero_sum v hsum hi hmem hb he
  have hBddInner : ∀ m : {m : ℕ // 1 ≤ m},
      BddAbove (Set.range (fun w : {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} =>
        steinitzMin w.1)) := by
    intro m
    refine ⟨B, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [steinitzMin_le_iff]
    exact hzero m.1 w.1 w.2.1 w.2.2
  have hBddOuter :
      BddAbove (Set.range (fun m : {m : ℕ // 1 ≤ m} =>
        ⨆ w : {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0},
          steinitzMin w.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    have : Nonempty {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} :=
      ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
    refine ciSup_le fun w => ?_
    rw [steinitzMin_le_iff]
    exact hzero m.1 w.1 w.2.1 w.2.2
  constructor
  · obtain ⟨n, hn, v, hv_cube, hsum, hlow⟩ := thm_lower_bound hd
    have hmin_ge : Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ steinitzMin v :=
      Finset.le_inf' _ _ fun π _ => hlow π
    have hle_const : steinitzMin v ≤ steinitzConst d := by
      unfold steinitzConst
      exact (le_ciSup (hBddInner ⟨n, hn⟩) ⟨v, hv_cube, hsum⟩).trans (le_ciSup hBddOuter ⟨n, hn⟩)
    exact hmin_ge.trans hle_const
  · unfold steinitzConst
    have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
    refine ciSup_le fun m => ?_
    have : Nonempty {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} :=
      ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
    refine ciSup_le fun w => ?_
    rw [steinitzMin_le_iff]
    exact hzero m.1 w.1 w.2.1 w.2.2

/-- Unconditional estimates from the fixed-prior construction.
The upper constant here still depends on the recursion depth. -/
theorem cube_prior_bounds (d : ℕ) (hd : 1 ≤ d) :
    Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ steinitzConst d ∧
    steinitzConst d ≤ 5000 * priorA d * Real.sqrt (d : ℝ) :=
  constant_of_tracksAt hd (by have := priorA_pos d; positivity) (cube_prior_tracking hd)

theorem cube_prior_arbitrary_total {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d) :
    ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
      ‖permPrefixSum v π k hk - ((k : ℝ) / (n : ℝ)) • (∑ j : Fin n, v j)‖ ≤
        2 * (5000 * priorA d * Real.sqrt (d : ℝ)) := by
  refine perm_zero_sum_implies_arbitrary_total hn v hv ?_
  intro w hw hz
  obtain ⟨t, hi, hmem, he⟩ := cube_prior_tracking hd n w hw
  exact tracking_implies_perm_zero_sum w hz hi hmem (by have := priorA_pos d; positivity) he

theorem TracksAt.mono {d : ℕ} {B B' : ℝ} (h : TracksAt d B) (hle : B ≤ B') :
    TracksAt d B' := by
  intro n v hv
  obtain ⟨t, hi, hm, he⟩ := h n v hv
  exact ⟨t, hi, hm, fun s hs => (he s hs).trans hle⟩

/-- The complement of the subdivision range is a bounded set of dimensions. -/
theorem tracking_below_threshold (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ¬ N ≤ Nat.log 2 (bandL d) →
      TracksAt d (C * Real.sqrt (d : ℝ)) := by
  let cap : ℕ := 2 ^ (2 ^ N : ℕ)
  refine ⟨5000 * priorA cap, mul_pos (by norm_num) (priorA_pos cap), fun d hd hs => ?_⟩
  have hlog : Nat.log 2 (bandL d) + 1 ≤ N := Nat.succ_le_of_lt (lt_of_not_ge hs)
  have hL : bandL d ≤ 2 ^ N :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le.trans (Nat.pow_le_pow_right (by decide) hlog)
  have hcap : d ≤ cap :=
    (show d ≤ 2 * d by omega).trans ((Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right (by decide) hL))
  exact (cube_prior_tracking hd).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (priorA_mono hcap) (by norm_num)) (Real.sqrt_nonneg _))

theorem tracking_below_band :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ¬ IsLargeBandDim d →
      TracksAt d (C * Real.sqrt (d : ℝ)) :=
  tracking_below_threshold 10000

end SharpSteinitz
