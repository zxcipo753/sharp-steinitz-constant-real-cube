module

public import SharpSteinitz.MarkTests

@[expose] public section

namespace SharpSteinitz

/-- The class allowance before division by the square root of the dimension. -/
noncomputable def classAllowance (d l : ℕ) : ℝ :=
  C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
    ((classB l) ^ (-2 : ℤ) *
      (9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
       64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) +
       2 / (2 : ℝ) ^ l) + classB l) * (d : ℝ)

/-- Combine terminal costs, individual class estimates and the root charge.
The additive unit pays for the finite approximation. -/
theorem sum_joint_costs {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hc : 0 ≤ C)
    (tree : ChargeTree) (ht : tree.Valid) (hroot : tree.rootJ = 0)
    (L : ℕ) (cost : ℕ → ℝ) (hcost : ∀ l < L, cost l ≤ C * classAllowance d l)
    {terminal : ℝ} (hterm : terminal ≤ C * (d : ℝ)) :
    (terminal + ∑ l ∈ Finset.range L, cost l) / Real.sqrt (d : ℝ) +
      (tree.totalCharge - tree.totalPenalty 100) + 1 ≤
      C * (1 + C_class_total) * Real.sqrt (d : ℝ) + 1 := by
  have hsum : ∑ l ∈ Finset.range L, cost l ≤ C * (C_class_total * (d : ℝ)) := by
    refine (Finset.sum_le_sum (fun l hl => hcost l (Finset.mem_range.mp hl))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (eq_class_sum_total L d) hc
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  refine add_le_add_left ?_ 1
  refine (add_le_of_nonpos_right (eq_tree_absorption_root tree ht hroot)).trans ?_
  rw [div_le_iff₀ (by positivity), mul_assoc (C * (1 + C_class_total)), Real.mul_self_sqrt hp.le]
  linarith only [hsum, hterm]

/-- Finite-game step in Section 14. Each history must allow both signed tests at
the origin and at every candidate mark. Realization only needs a single history
for each prescription and strategy, and a uniform error of at most one.
The estimate on consistent laws remains an explicit input to this step. -/
theorem joint_game_marks {d n : ℕ} {v : Fin n → Fin d → ℝ}
    {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype Ω] [Nonempty Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B) (hBconv : Convex ℝ B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B)
    (hpconv : ∀ ω, ConvexOn ℝ B (p ω))
    (D : (Ω → ℝ) → Finset Ω)
    (hrealize : ∀ ρ ∈ ProbSimplex Ω, ∀ x ∈ B,
      ∃ (t : Fin n → ℝ) (G : ℝ → Fin d → ℝ), Function.Injective t ∧
        (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ s, s = 0 ∨ (∃ j, s = t j) → ∀ i : Fin d,
          (∃ ω ∈ D ρ, p ω x = G s i) ∧ (∃ ω ∈ D ρ, p ω x = -G s i)) ∧
        ∀ j, ‖trackingVec v t (t j) - (G (t j) - G 0)‖ ≤ 1)
    (hd : 1 ≤ d) {C : ℝ} (hc : 0 ≤ C)
    (hdual : ∀ ρ ∈ ProbSimplex Ω,
      (∀ ω : Ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex Ω | ω ∈ D σ}) →
      ∃ (tree : ChargeTree) (L : ℕ) (cost : ℕ → ℝ) (terminal : ℝ),
        tree.Valid ∧ tree.rootJ = 0 ∧ terminal ≤ C * (d : ℝ) ∧
        (∀ l < L, cost l ≤ C * classAllowance d l) ∧
        gameDual B p ρ ≤ (terminal + ∑ l ∈ Finset.range L, cost l) / Real.sqrt (d : ℝ) +
          (tree.totalCharge - tree.totalPenalty 100) + 1) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, ‖trackingVec v t (t j)‖ ≤ (2 * C * (1 + C_class_total) + 5) * Real.sqrt (d : ℝ) := by
  have hne : ∀ ρ ∈ ProbSimplex Ω, (D ρ).Nonempty := by
    intro ρ hρ
    obtain ⟨x, hx⟩ := hBne
    obtain ⟨_, _, _, _, htests, _⟩ := hrealize ρ hρ x hx
    obtain ⟨ω, hω, _⟩ := (htests 0 (Or.inl rfl) ⟨0, hd⟩).1
    exact ⟨ω, hω⟩
  let A := C * (1 + C_class_total) * Real.sqrt (d : ℝ)
  have hcons : ∀ ρ ∈ ProbSimplex Ω,
      (∀ ω : Ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex Ω | ω ∈ D σ}) →
      gameDual B p ρ ≤ A + 1 := by
    intro ρ hρ hsupport
    obtain ⟨tree, L, cost, _, ht, hj, hterm, hcost, hvalue⟩ := hdual ρ hρ hsupport
    exact hvalue.trans (sum_joint_costs hd hc tree ht hj L cost hcost hterm)
  obtain ⟨ρ, x, hρ, hx, hpay⟩ := lem_game hBne hBcomp hBconv hpcont hpconv D hne hcons
    (δ := 1) zero_lt_one
  obtain ⟨t, G, hi, ht, htests, he⟩ := hrealize ρ hρ x hx
  have ha : 0 ≤ A := by unfold A; have := C_class_total_pos; positivity
  have hG (s : ℝ) (hs : s = 0 ∨ ∃ j, s = t j) : ‖G s‖ ≤ A + 1 + 1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A + 1 + 1)]
    intro i
    obtain ⟨⟨u, hu, eu⟩, ⟨w, hw, ew⟩⟩ := htests s hs i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp (ew ▸ hpay w hw), eu ▸ hpay u hu⟩
  refine ⟨t, hi, ht, fun j => ?_⟩
  have hg := (norm_sub_le _ _).trans (add_le_add (hG (t j) (Or.inr ⟨j, rfl⟩)) (hG 0 (Or.inl rfl)))
  have htri := norm_add_le (trackingVec v t (t j) - (G (t j) - G 0)) (G (t j) - G 0)
  rw [sub_add_cancel] at htri
  refine (htri.trans (add_le_add (he j) hg)).trans ?_
  have hs : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  unfold A
  linarith only [hs]

end SharpSteinitz
