module

public import SharpSteinitz.LocalCube
public import SharpSteinitz.RankTracking
public import SharpSteinitz.MarkTests
public import SharpSteinitz.PaperGates
public import SharpSteinitz.HatPosterior

@[expose] public section

namespace SharpSteinitz

/-- Transfer the same absolute upper constant to both conclusions of
Corollary 2. Boundedness of both real suprema is proved by constant_of_tracksAt. -/
theorem sharpConstant_of_tracking (ht : SpecGate.tracking) : SpecGate.sharpConstant := by
  obtain ⟨C, hC, h⟩ := ht
  refine ⟨1 / (2 * Real.sqrt 2), C, by positivity, hC, fun d hd => ?_⟩
  have hb := constant_of_tracksAt hd (B := C * Real.sqrt (d : ℝ)) (by positivity) (h d hd)
  refine ⟨le_trans ?_ hb.1, hb.2, fun n hn v hv => ?_⟩
  · rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ d))
      (by positivity)
  · exact (corollary_sharp_of_tracking hC h).2 d n hd hn v hv

/-- The long-list problem can be restricted to closed paths. -/
def LongZeroBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ}, IsLargeBandDim d → 1 ≤ n → ¬ LocalLength d n →
    ∀ v : Fin n → Fin d → ℝ, (∀ j, v j ∈ Cube d) → (∑ j, v j = 0) →
    ¬ RankFits (columnRank v) d →
      ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π ≤ C * Real.sqrt (d : ℝ)

theorem tracking_iff_long_zero : SpecGate.tracking ↔ LongZeroBound := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun {d n} hd _ _ v hv hz _ => ?_⟩
    obtain ⟨t, hi, ht, hm⟩ := h d (by have := q_pos_of_largeBandDim hd; omega) n v hv
    exact tracking_implies_perm_zero_sum v hz hi ht (by positivity) hm
  rintro ⟨C, hC, h⟩
  apply tracking_iff_large_mark_bound.mpr
  obtain ⟨A, ha, hrank⟩ := tracking_rank_range
  let B := max A C
  have hB : 0 < B := lt_max_of_lt_left ha
  have hc := C_local_pos
  refine ⟨max (2500 * C_local + 1) (2 * B + 1), lt_max_of_lt_right (by positivity),
    fun {d n} hd hn v hv => ?_⟩
  have hd' : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  by_cases hl : LocalLength d n
  · obtain ⟨t, hi, ht, he⟩ := cube_local_marks hd' hn hl hv
    exact ⟨t, hi, ht, fun j => (he j).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))⟩
  have hzero (w : Fin n → Fin d → ℝ) (hw : ∀ j, w j ∈ Cube d) (hz : ∑ j, w j = 0) :
      ∃ π, maxPermPrefixNorm w π ≤ B * Real.sqrt (d : ℝ) := by
    by_cases hf : RankFits (columnRank w) d
    · obtain ⟨t, hi, ht, he⟩ := hrank d hd' n w hw (Or.inl hf)
      exact tracking_implies_perm_zero_sum w hz hi ht (by positivity) fun s hs =>
        (he s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
    · obtain ⟨π, hπ⟩ := h hd hn hl w hw hz hf
      exact ⟨π, hπ.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))⟩
  obtain ⟨π, hπ⟩ := perm_zero_sum_implies_arbitrary_total hn v hv hzero
  obtain ⟨t, hi, ht, he⟩ := marks_of_centered_order hn hv π hπ
  refine ⟨t, hi, ht, fun j => (he j).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))⟩
  have hroot : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd')
  linarith only [hroot]

/-- A uniform dual estimate on feedback rules is enough. Slots and reply
alphabets can be chosen after the scalar codebook. No positivity condition
is imposed on the mass of any particular test. -/
def LongFeedback : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ}, IsLargeBandDim d → 1 ≤ n → ¬ LocalLength d n →
    ∀ v : Fin n → Fin d → ℝ, (∀ j, v j ∈ Cube d) → (∑ j, v j = 0) →
    ¬ RankFits (columnRank v) d →
      ∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R)
          (g : Feedback.Rule d n I R A),
          (∀ r u i, (∑ k, |g.w r u i k|) * δ ≤ 1) ∧
          g.DualBound v (C * Real.sqrt (d : ℝ))

theorem tracking_of_long_feedback : LongFeedback → SpecGate.tracking := by
  rintro ⟨C, hC, h⟩
  apply tracking_iff_long_zero.mpr
  refine ⟨2 * C + 5, by positivity, fun {d n} hd hn hl v hv hz hf => ?_⟩
  have hd' : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  obtain ⟨δ, hδ, hplay⟩ := h hd hn hl v hv hz hf
  obtain ⟨A, hA, hac, hnet⟩ := Feedback.scalar_net hδ
  obtain ⟨I, R, fi, di, fr, g, hb, hdul⟩ := hplay A hA hac
  obtain ⟨t, hi, ht, he⟩ := g.bound_marks v hd' hA (by positivity) hnet hb hdul
  have hroot : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd')
  refine tracking_implies_perm_zero_sum v hz hi ht (by positivity) fun s hs => ?_
  exact (tracking_from_marks hv hi ht (by positivity) he s hs).trans (by linarith only [hroot])

end SharpSteinitz
