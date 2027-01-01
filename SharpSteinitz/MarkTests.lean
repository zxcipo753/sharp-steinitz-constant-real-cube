module

public import SharpSteinitz.CubePrior

@[expose] public section

namespace SharpSteinitz

private lemma tracking_endpoint {d n : ℕ} (v : Fin n → Fin d → ℝ) (t : Fin n → ℝ)
    (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) :
    trackingVec v t 0 = 0 ∧ trackingVec v t 1 = 0 := by
  constructor
  · exact Finset.sum_eq_zero fun j _ => by simp [not_le.mpr (ht j).1]
  · exact Finset.sum_eq_zero fun j _ => by simp [(ht j).2.le]

/-- Between adjacent marks the discrepancy moves along a line segment. The
left limit at the next mark differs from the tested value by at most one
cube vector. This also covers the first and last gaps. -/
theorem tracking_from_marks {d n : ℕ} {v : Fin n → Fin d → ℝ} (hv : ∀ j, v j ∈ Cube d)
    {t : Fin n → ℝ} (hi : Function.Injective t) (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1)
    {B : ℝ} (hb : 0 ≤ B) (hmarks : ∀ j, ‖trackingVec v t (t j)‖ ≤ B) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ B + 1 := by
  classical
  intro s hs
  let T := insert (0 : ℝ) (insert 1 (Finset.univ.image t))
  have hmem (j : Fin n) : t j ∈ T := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hends := tracking_endpoint v t ht
  have htest (x : ℝ) (hx : x ∈ T) : ‖trackingVec v t x‖ ≤ B := by
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨j, rfl⟩
    · simpa only [hends.1, norm_zero] using hb
    · simpa only [hends.2, norm_zero] using hb
    · exact hmarks j
  by_cases hs1 : s = 1
  · rw [hs1, hends.2, norm_zero]; positivity
  let L := T.filter (· ≤ s)
  let R := T.filter (s < ·)
  have hl : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., hs.1⟩⟩
  have hr : R.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), lt_of_le_of_ne hs.2 hs1⟩⟩
  let a := L.max' hl
  let b := R.min' hr
  have ha : a ∈ T ∧ a ≤ s := Finset.mem_filter.mp (Finset.max'_mem L hl)
  have hbr : b ∈ T ∧ s < b := Finset.mem_filter.mp (Finset.min'_mem R hr)
  have hleft (j : Fin n) : t j ≤ a ↔ t j ≤ s :=
    ⟨fun h => h.trans ha.2, fun h => Finset.le_max' L _ (Finset.mem_filter.mpr ⟨hmem j, h⟩)⟩
  have hright (j : Fin n) : s < t j → b ≤ t j :=
    fun h => Finset.min'_le R _ (Finset.mem_filter.mpr ⟨hmem j, h⟩)
  let F : ℝ → Fin d → ℝ := fun x =>
    ∑ j, ((if t j ≤ s then (1 : ℝ) else 0) - x) • v j
  have hFa : ‖F a‖ ≤ B := by
    have eq : F a = trackingVec v t a := by simp only [F, trackingVec, hleft]
    rw [eq]; exact htest a ha.1
  let jump := ∑ j, if t j = b then v j else 0
  have hjump : ‖jump‖ ≤ 1 := by
    by_cases hex : ∃ j, t j = b
    · obtain ⟨i, hei⟩ := hex
      have he : jump = v i := by simp [jump, ← hei, hi.eq_iff]
      rw [he]; exact mem_cube_iff_norm_le_one.mp (hv i)
    · push Not at hex
      simp [jump, hex]
  have hFb : ‖F b‖ ≤ B + 1 := by
    have eq : F b = trackingVec v t b - jump := by
      unfold F trackingVec jump
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : t j ≤ s
      · have htj := h.trans_lt hbr.2
        simp [h, htj.le, htj.ne]
      · rcases (hright j (lt_of_not_ge h)).eq_or_lt with heq | hlt
        · rw [ite_eq_right h, ite_eq_left heq.ge, ite_eq_left heq.symm]
          module
        · simp [h, not_le.mpr hlt, hlt.ne']
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (htest b hbr.1) hjump)
  have hF (x : ℝ) : F x = trackingVec v t s + (s - x) • ∑ j, v j := by
    unfold F trackingVec
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← add_smul]; congr 1; ring
  rw [hF a] at hFa
  rw [hF b] at hFb
  have hB1 : 0 ≤ B + 1 := by positivity
  rw [pi_norm_le_iff_of_nonneg hB1]
  intro i
  have hl' := (pi_norm_le_iff_of_nonneg hb).mp hFa i
  have hr' := (pi_norm_le_iff_of_nonneg hB1).mp hFb i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le] at hl' hr' ⊢
  rcases le_total 0 ((∑ j, v j) i) with h | h
  · constructor
    · linarith only [hr'.1, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbr.2.le) h]
    · linarith only [hl'.2, mul_nonneg (sub_nonneg.mpr ha.2) h]
  · constructor
    · linarith only [hl'.1, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) h]
    · linarith only [hr'.2, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbr.2.le) h]

/-- The remaining large-dimension problem only needs tests at the marks.
In particular all finite lengths, including the empty list, are accounted for. -/
def LargeMarkBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ}, IsLargeBandDim d → 1 ≤ n →
    ∀ v : Fin n → Fin d → ℝ, (∀ j, v j ∈ Cube d) →
      ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ j, ‖trackingVec v t (t j)‖ ≤ C * Real.sqrt (d : ℝ)

theorem tracking_iff_large_mark_bound : SpecGate.tracking ↔ LargeMarkBound := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun {d n} hd _ v hv => ?_⟩
    obtain ⟨t, hi, ht, he⟩ := h d (by have := q_pos_of_largeBandDim hd; omega) n v hv
    exact ⟨t, hi, ht, fun j => he (t j) ⟨(ht j).1.le, (ht j).2.le⟩⟩
  rintro ⟨C, hC, h⟩
  obtain ⟨A, hA, hsmall⟩ := tracking_below_band
  refine ⟨max A (C + 1), lt_max_of_lt_left hA, fun d hd n v hv => ?_⟩
  by_cases hlarge : IsLargeBandDim d
  · by_cases hn : n = 0
    · subst n
      refine ⟨fun _ => 0, Function.injective_of_subsingleton _, fun j => Fin.elim0 j, fun s _ => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      positivity
    obtain ⟨t, hi, ht, hm⟩ := h hlarge (by omega : 1 ≤ n) v hv
    refine ⟨t, hi, ht, fun s hs => (tracking_from_marks hv hi ht (by positivity) hm s hs).trans ?_⟩
    have hroot : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    calc
      _ ≤ (C + 1) * Real.sqrt (d : ℝ) := by linarith only [hroot]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)
  · exact ((hsmall d hd hlarge).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ (C + 1)) (Real.sqrt_nonneg _))) n v hv

end SharpSteinitz
