module

public import SharpSteinitz.Prior

@[expose] public section

namespace SharpSteinitz.Delayed

variable {Ω : Type} [Fintype Ω] {m T : ℕ} {F : FiniteFiltration Ω T}

/-- A concatenation of delayed-jump lists. The first test of band i is
at P_i. Its comparison starts two stages earlier, truncated at node entry.
The event live says that exact disclosure has not occurred and the
current closed neighborhood still meets the marks of this band. -/
structure Schedule (F : FiniteFiltration Ω T) (m : ℕ) where
  start : Fin m → Fin (T + 1)
  test : Fin m → Fin (T + 1)
  mono : Monotone start
  le_test : ∀ i, start i ≤ test i
  lag : ∀ i j : Fin m, i.val + 2 ≤ j.val → test i ≤ start j
  live : Fin m → Fin (T + 1) → Ω → Prop
  adapted : ∀ i t, test i ≤ t → IsAdapted F t (live i t)
  clear : ∀ i ω, ¬ live i (Fin.last T) ω
  unique : ∀ i j t ω, test i ≤ t → test j ≤ t → live i t ω → live j t ω → i = j

namespace Schedule

variable (s : Schedule F m)

noncomputable def candidates (i : Fin m) (ω : Ω) : Finset (Fin (T + 1)) := by
  classical
  exact Finset.univ.filter fun t => s.test i ≤ t ∧ ¬ s.live i t ω

lemma mem_candidates (i : Fin m) (ω : Ω) (t : Fin (T + 1)) :
    t ∈ s.candidates i ω ↔ s.test i ≤ t ∧ ¬ s.live i t ω := by
  classical
  simp [candidates]

lemma candidates_nonempty (i : Fin m) (ω : Ω) : (s.candidates i ω).Nonempty :=
  ⟨Fin.last T, (s.mem_candidates _ _ _).mpr ⟨Fin.le_last _, s.clear i ω⟩⟩

noncomputable def stop (i : Fin m) (ω : Ω) : Fin (T + 1) :=
  (s.candidates i ω).min' (s.candidates_nonempty i ω)

lemma at_stop (i : Fin m) (ω : Ω) :
    s.test i ≤ s.stop i ω ∧ ¬ s.live i (s.stop i ω) ω :=
  (s.mem_candidates ..).mp (Finset.min'_mem _ _)

lemma before_stop {i : Fin m} {ω : Ω} {t : Fin (T + 1)}
    (ht : s.test i ≤ t) (hlt : t < s.stop i ω) : s.live i t ω := by
  by_contra h
  exact hlt.not_ge (Finset.min'_le _ _ ((s.mem_candidates ..).mpr ⟨ht, h⟩))

lemma stop_le_iff (i : Fin m) (ω : Ω) (t : Fin (T + 1)) :
    s.stop i ω ≤ t ↔ ∃ u ≤ t, s.test i ≤ u ∧ ¬ s.live i u ω :=
  ⟨fun h => ⟨_, h, s.at_stop i ω⟩, fun ⟨u, hu, h⟩ =>
    (Finset.min'_le _ _ ((s.mem_candidates i ω u).mpr h)).trans hu⟩

lemma stopping (i : Fin m) : IsStoppingTime F (s.stop i) := by
  intro t ω ω' hm
  have transfer (a b : Ω) (hab : b ∈ F.atom t a) (h : s.stop i a = t) : s.stop i b = t := by
    have ha := s.at_stop i a
    rw [h] at ha
    have hb : s.stop i b ≤ t := (s.stop_le_iff ..).mpr ⟨t, le_rfl, ha.1, by
      rw [s.adapted i t ha.1 a b hab]; exact ha.2⟩
    refine hb.eq_or_lt.resolve_right fun hlt => ?_
    have hs := s.at_stop i b
    have he := s.adapted i _ hs.1 a b (finiteFiltration_atom_mono F hb a hab)
    exact hs.2 (he.symm ▸ s.before_stop hs.1 (hlt.trans_eq h.symm))
  exact ⟨transfer ω ω' hm, transfer ω' ω (by rw [F.atom_eq t ω ω' hm]; exact F.atom_mem t ω)⟩

/-- At a new comparison at most one earlier tested band is unresolved.
Only the immediate predecessor can have started without a test. -/
theorem overlap (ω : Ω) (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => i.val < j.val ∧
      (s.start j).val < (s.stop i ω).val).card < 3 := by
  let a := Finset.univ.filter fun i : Fin m =>
    i.val < j.val ∧ (s.start j).val < (s.stop i ω).val
  have h₁ : (a.filter fun i => s.test i ≤ s.start j).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi k hk => ?_
    obtain ⟨ha, ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hb, hu⟩ := Finset.mem_filter.mp hk
    exact s.unique i k _ ω ht hu
      (s.before_stop ht (Finset.mem_filter.mp ha).2.2)
      (s.before_stop hu (Finset.mem_filter.mp hb).2.2)
  have h₂ : (a.filter fun i => ¬ s.test i ≤ s.start j).card ≤ 1 := by
    have hprev (i : Fin m) (hi : i ∈ a.filter fun i => ¬ s.test i ≤ s.start j) :
        i.val + 1 = j.val := by
      obtain ⟨ha, ht⟩ := Finset.mem_filter.mp hi
      have hlt := (Finset.mem_filter.mp ha).2.1
      have hnot : ¬ i.val + 2 ≤ j.val := fun h => ht (s.lag i j h)
      omega
    exact Finset.card_le_one.mpr fun i hi k hk =>
      Fin.ext (by have := hprev i hi; have := hprev k hk; omega)
  change a.card < 3
  rw [← Finset.card_filter_add_card_filter_not (fun i => s.test i ≤ s.start j)]
  omega

end Schedule

/-- Geometric uniqueness for the live event. The strict separation is
only needed across different bands through the current disclosure. -/
theorem unique_live {ι : Type} (marks : ι → Finset ℝ) (x δ : ℝ)
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ marks i, ∀ b ∈ marks j, 2 * δ < circDist a b)
    {i j : ι} (hi : ∃ a ∈ marks i, circDist a x ≤ δ)
    (hj : ∃ b ∈ marks j, circDist b x ≤ δ) : i = j := by
  obtain ⟨a, ha, hax⟩ := hi
  obtain ⟨b, hb, hbx⟩ := hj
  by_contra h
  have ht := circDist_triangle a x b
  rw [circDist_symm x b] at ht
  linarith only [ht, hax, hbx, hsep i j h a ha b hb]

end SharpSteinitz.Delayed
