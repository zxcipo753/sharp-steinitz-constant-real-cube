module

public import SharpSteinitz.CubePrior
public import SharpSteinitz.OrderMarks

@[expose] public section

namespace SharpSteinitz

/-- The full range of the two length restrictions in the ordering part of
the local representative proposition. No dimension-dependent loss occurs in this range. -/
def LocalLength (d n : ℕ) : Prop :=
  (localEll n : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) ∧
  (localEll n : ℝ) ≤ 2000 * (d : ℝ) ^ (1 / 12 : ℝ)

theorem cube_local_centered {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hlen : LocalLength d n) {v : Fin n → Fin d → ℝ} (hv : ∀ j, v j ∈ Cube d) :
    ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
      ‖permPrefixSum v π k hk - ((k : ℝ) / n) • ∑ j, v j‖ ≤
        (2500 * C_local) * Real.sqrt (d : ℝ) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
  have hν := isProbVec_symAvgLaw (atom_is_probability (⟨0, hd⟩ : Fin d))
  have hl := (prop_local hd (rootExtSpace d)
    (bot_le : (⊥ : Submodule ℝ (Fin d → ℝ)) ≤ ⊤) hb le_rfl hν).2 hn
  rw [root_finrank_eq] at hl
  obtain ⟨π, e, h⟩ := (hl (by norm_num; linarith) hlen.1
    (v := v) (fun _ => Submodule.mem_top) (fun i => rootExtSpace_starNorm_le_one (hv i))
    (a := fun _ _ => 0) (by simp)).2 (Or.inr hlen.2)
  have hc := C_local_pos
  refine ⟨π, fun k hk => ?_⟩
  obtain ⟨_, he, _, hm, _, _⟩ := h ⟨k, Nat.lt_succ_of_le hk⟩
  have heq : e ⟨k, Nat.lt_succ_of_le hk⟩ =
      permPrefixSum v π k hk - ((k : ℝ) / n) • ∑ j, v j :=
    sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp he)
  rw [← heq, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2500 * C_local * Real.sqrt (d : ℝ))]
  intro i
  have hpair := hm (atom_is_probability i)
  rw [lawMean_symAvgLaw, sub_zero, atom_mean_pair, show (rootExtSpace d).V = 1 from rfl,
    Matrix.one_mulVec] at hpair
  rw [Real.norm_eq_abs]
  refine hpair.trans (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prior_cost_upper hd le_rfl (rootExtSpace d) hν (atom_is_probability i)) hc.le)
    (Real.sqrt_nonneg _)) ?_)
  rw [div_le_iff₀ (by positivity), mul_assoc (2500 * C_local), Real.mul_self_sqrt hp.le]
  exact le_of_eq (by ring)

theorem cube_local_marks {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hlen : LocalLength d n) {v : Fin n → Fin d → ℝ} (hv : ∀ j, v j ∈ Cube d) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, ‖trackingVec v t (t j)‖ ≤ (2500 * C_local + 1) * Real.sqrt (d : ℝ) := by
  obtain ⟨π, hp⟩ := cube_local_centered hd hn hlen hv
  obtain ⟨t, hi, ht, he⟩ := marks_of_centered_order hn hv π hp
  refine ⟨t, hi, ht, fun j => (he j).trans ?_⟩
  have hs : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  linarith only [hs]

end SharpSteinitz
