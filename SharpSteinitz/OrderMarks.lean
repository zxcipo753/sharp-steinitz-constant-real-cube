module

public import SharpSteinitz.Spec

@[expose] public section

namespace SharpSteinitz

/-- Give the j-th position of a permutation the midpoint of its slot. -/
noncomputable def slotTime {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  ((π.symm j).val + (1 / 2 : ℝ)) / n

theorem slotTime_props {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (slotTime π) ∧ ∀ j, slotTime π j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro i j h
    unfold slotTime at h
    apply π.symm.injective
    apply Fin.ext
    exact_mod_cast add_right_cancel ((div_left_inj' hn'.ne').mp h)
  · intro j
    have h : ((π.symm j).val : ℝ) + 1 ≤ n := by exact_mod_cast (π.symm j).isLt
    unfold slotTime
    exact ⟨by positivity, (div_lt_one hn').mpr (by linarith)⟩

theorem slotTime_error {d n : ℕ} (hn : 1 ≤ n) (v : Fin n → Fin d → ℝ)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    let k := (π.symm j).val + 1
    trackingVec v (slotTime π) (slotTime π j) =
      permPrefixSum v π k (π.symm j).isLt - slotTime π j • ∑ i, v i := by
  intro k
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle (i : Fin n) : slotTime π (π i) ≤ slotTime π j ↔ i.val < k := by
    unfold slotTime k
    rw [π.symm_apply_apply, div_le_div_iff_of_pos_right hn', add_le_add_iff_right,
      Nat.cast_le, Nat.lt_succ_iff]
  unfold trackingVec
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  congr 1
  rw [← Equiv.sum_comp π (fun i => (if slotTime π i ≤ slotTime π j then (1 : ℝ) else 0) • v i)]
  simp only [hle, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  exact (Finset.sum_bij (fun (i : Fin k) _ => Fin.castLE (π.symm j).isLt i)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h => Fin.castLE_injective (π.symm j).isLt h)
    (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)).symm

/-- A centered order suffices. At the mark of the k-th vector only half a
step separates the scalar targets, including for nonzero total. -/
theorem marks_of_centered_order {d n : ℕ} (hn : 1 ≤ n) {v : Fin n → Fin d → ℝ}
    (hv : ∀ j, v j ∈ Cube d) {B : ℝ} (π : Equiv.Perm (Fin n))
    (hp : ∀ k (hk : k ≤ n),
      ‖permPrefixSum v π k hk - ((k : ℝ) / n) • ∑ j, v j‖ ≤ B) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, ‖trackingVec v t (t j)‖ ≤ B + 1 / 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hi, ht⟩ := slotTime_props hn π
  refine ⟨slotTime π, hi, ht, fun j => ?_⟩
  let k := (π.symm j).val + 1
  have hk : k ≤ n := (π.symm j).isLt
  have hsum : ‖∑ i, v i‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      mem_cube_iff_norm_le_one.mp (hv i)).trans_eq ?_)
    simp
  have hhalf : ‖((1 / 2 : ℝ) / n) • ∑ i, v i‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 / n)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / 2 / n)).trans_eq
      (div_mul_cancel₀ _ hn'.ne')
  have he : (k : ℝ) / n - (1 / 2 : ℝ) / n = slotTime π j := by
    simp only [k, slotTime, Nat.cast_add, Nat.cast_one]; ring
  rw [slotTime_error hn]
  change ‖permPrefixSum v π k hk - slotTime π j • ∑ i, v i‖ ≤ _
  rw [← he, sub_smul, sub_sub_eq_add_sub, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (hp k hk) hhalf)

end SharpSteinitz
