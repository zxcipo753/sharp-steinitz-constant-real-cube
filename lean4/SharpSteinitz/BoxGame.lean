module

public import SharpSteinitz.Games

@[expose] public section

/-! Finite feedback by scalar controls. Each slot is a scalar action at a
particular history and mesh point. Its radius is included in its column.
A policy is rounded before play. The admissible tests remember the rounded
policy, so we can bound the dual using exact tables for that policy. -/

namespace SharpSteinitz.Feedback

def box (I : Type) : Set (I → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)

lemma box_nonempty (I : Type) : (box I).Nonempty :=
  ⟨0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩

lemma box_compact (I : Type) : IsCompact (box I) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma box_convex (I : Type) : Convex ℝ (box I) :=
  convex_pi fun _ _ => convex_Icc _ _

/-- Scalar codebooks can be fixed before choosing the number of histories. -/
theorem scalar_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Finset ℝ, A.Nonempty ∧ (∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ a ∈ A, |x - a| ≤ δ := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).finite_cover_balls hδ
  have hall (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ∃ a ∈ hf.toFinset, |x - a| ≤ δ := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hc hx)
    obtain ⟨ham, had⟩ := Set.mem_iUnion.mp ha
    exact ⟨a, hf.mem_toFinset.mpr ham, (Real.dist_eq x a ▸ Metric.mem_ball.mp had).le⟩
  obtain ⟨a, ha, _⟩ := hall 0 ⟨by norm_num, by norm_num⟩
  exact ⟨hf.toFinset, ⟨a, ha⟩, fun _ h => hS (hf.mem_toFinset.mp h), hall⟩

variable {I Ω : Type} [Fintype I]

noncomputable def payoff (r : Ω → ℝ) (w : Ω → I → ℝ) (ω : Ω) (x : I → ℝ) : ℝ :=
  r ω + ∑ i, w ω i * x i

lemma payoff_cont (r : Ω → ℝ) (w : Ω → I → ℝ) (ω : Ω) :
    ContinuousOn (payoff r w ω) (box I) :=
  by
    unfold payoff
    exact (continuous_const.add (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_apply i))).continuousOn

lemma payoff_convex (r : Ω → ℝ) (w : Ω → I → ℝ) (ω : Ω) :
    ConvexOn ℝ (box I) (payoff r w ω) := by
  refine ⟨box_convex I, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    show ∀ i : I, w ω i * (a * x i) = a * (w ω i * x i) from fun _ => mul_left_comm ..,
    show ∀ i : I, w ω i * (b * y i) = b * (w ω i * y i) from fun _ => mul_left_comm ..,
    ← Finset.mul_sum]
  linear_combination -r ω * hab

variable [Fintype Ω]

/-- The exact dual penalty, with the expectation taken before the absolute
value. No independence of the chosen history and terminal test is assumed. -/
noncomputable def penalty (w : Ω → I → ℝ) (ρ : Ω → ℝ) : ℝ :=
  ∑ i, |∑ ω, ρ ω * w ω i|

theorem dual_eq (r : Ω → ℝ) (w : Ω → I → ℝ) (ρ : Ω → ℝ) :
    gameDual (box I) (payoff r w) ρ = ∑ ω, ρ ω * r ω - penalty w ρ := by
  let c := fun i => ∑ ω, ρ ω * w ω i
  have hid (x : I → ℝ) :
      ∑ ω, ρ ω * payoff r w ω x = ∑ ω, ρ ω * r ω + ∑ i, c i * x i := by
    simp only [payoff, mul_add, Finset.sum_add_distrib, Finset.mul_sum, c, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset I))]
  have hlo (x : I → ℝ) (hx : x ∈ box I) (i : I) : -|c i| ≤ c i * x i := by
    have ha := abs_le.mpr (hx i (Set.mem_univ _))
    apply (abs_le.mp (show |c i * x i| ≤ |c i| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ha)).1
  obtain ⟨x, hx, heq⟩ := gameDual_attained (box_nonempty I) (box_compact I) (payoff_cont r w) ρ
  apply le_antisymm
  · let y : I → ℝ := fun i => if 0 ≤ c i then -1 else 1
    have hy : y ∈ box I := by
      intro i _
      simp only [y, Set.mem_Icc]
      split <;> norm_num
    refine (gameDual_le (box_nonempty I) (box_compact I) (payoff_cont r w) ρ hy).trans_eq ?_
    rw [hid, sub_eq_add_neg, penalty, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i * y i = -|c i|
    by_cases h : 0 ≤ c i
    · simp [y, h, abs_of_nonneg h]
    · simp [y, h, abs_of_neg (lt_of_not_ge h)]
  · rw [← heq, hid, sub_eq_add_neg, penalty, ← Finset.sum_neg_distrib]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => hlo x hx i)

end SharpSteinitz.Feedback
