module

public import SharpSteinitz.BoxGame

@[expose] public section

namespace SharpSteinitz.Feedback

/-- An action in each scalar slot, followed by the reply record, a time
index (none denotes zero), and a signed coordinate. Off-path actions are
kept in the finite sample space. They need not be disclosed to the player. -/
abbrev Test (d n : ℕ) (I R : Type) (A : Finset ℝ) :=
  (I → ↥A) × R × Option (Fin n) × Fin d × Bool

/-- One finite response rule. The actions in the actual play are the
rounded values. The response can retain every mark needed for comparison.
The factors from the action radii and all interpolations belong in w. -/
structure Rule (d n : ℕ) (I R : Type) (A : Finset ℝ) where
  t : R → Fin n → ℝ
  inj : ∀ r, Function.Injective (t r)
  interior : ∀ r j, t r j ∈ Set.Ioo (0 : ℝ) 1
  w : R → Option (Fin n) → Fin d → I → ℝ
  play : (Test d n I R A → ℝ) → (I → ↥A) → R

namespace Rule

variable {d n : ℕ} {I R : Type} {A : Finset ℝ}
  (g : Rule d n I R A) (v : Fin n → Fin d → ℝ)

def sign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def weight (ω : Test d n I R A) : I → ℝ :=
  fun k => sign ω.2.2.2.2 * g.w ω.2.1 ω.2.2.1 ω.2.2.2.1 k

variable [Fintype I]

noncomputable def action (r : R) (u : Option (Fin n)) (i : Fin d) (x : I → ℝ) : ℝ :=
  ∑ k, g.w r u i k * x k

noncomputable def err (r : R) (u : Option (Fin n)) (i : Fin d) : ℝ :=
  match u with
  | none => 0
  | some j => trackingVec v (g.t r) (g.t r j) i

/-- The table part of the payoff for the rounded policy. Subtract only
the change in the action, so the freely optimized action is uncentered. -/
noncomputable def table (ω : Test d n I R A) : ℝ :=
  let a := fun k => (ω.1 k : ℝ)
  let r := ω.2.1
  let u := ω.2.2.1
  let i := ω.2.2.2.1
  sign ω.2.2.2.2 * (g.err v r u i - g.action r u i a + g.action r none i a)

noncomputable def value (a : I → ↥A) (r : R) (u : Option (Fin n)) (i : Fin d)
    (x : I → ℝ) : ℝ :=
  g.err v r u i - g.action r u i (fun k => a k) +
    g.action r none i (fun k => a k) + g.action r u i x

theorem payoff_eq (a : I → ↥A) (r : R) (u : Option (Fin n)) (i : Fin d)
    (s : Bool) (x : I → ℝ) :
    payoff (g.table v) g.weight (a, r, u, i, s) x = sign s * g.value v a r u i x := by
  simp only [payoff, table, value, weight, action, mul_add, Finset.mul_sum, mul_assoc]

/-- Uniform approximation along the realized history. The size of the
codebook is independent of the number of possible continuation histories. -/
theorem round_action {δ : ℝ}
    (hnet : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ a ∈ A, |y - a| ≤ δ)
    (hbudget : ∀ r u i, (∑ k, |g.w r u i k|) * δ ≤ 1)
    {x : I → ℝ} (hx : x ∈ box I) :
    ∃ a : I → ↥A, ∀ r u i, |g.action r u i x - g.action r u i (fun k => a k)| ≤ 1 := by
  have h (k : I) : ∃ a : ↥A, |x k - a| ≤ δ := by
    obtain ⟨a, ha, he⟩ := hnet (x k) (hx k (Set.mem_univ _))
    exact ⟨⟨a, ha⟩, he⟩
  choose a ha using h
  refine ⟨a, fun r u i => ?_⟩
  unfold action
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hbudget r u i))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha k) (abs_nonneg _)

variable [Fintype R] [DecidableEq I]

/-- Closed-support condition expressed solely in terms of the play rule. -/
def Consistent (ρ : Test d n I R A → ℝ) : Prop :=
  ∀ ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex (Test d n I R A) | g.play σ ω.1 = ω.2.1}

noncomputable def tests (ρ : Test d n I R A → ℝ) : Finset (Test d n I R A) := by
  classical
  exact Finset.univ.filter fun ω => g.play ρ ω.1 = ω.2.1

theorem mem_tests (ρ : Test d n I R A → ℝ) (ω : Test d n I R A) :
    ω ∈ g.tests ρ ↔ g.play ρ ω.1 = ω.2.1 := by
  classical
  simp [tests]

/-- The dual condition has no minimization or oracle for realizability.
One exact play per input law and rounded policy suffices. -/
def DualBound (B : ℝ) : Prop :=
  ∀ ρ ∈ ProbSimplex (Test d n I R A), g.Consistent ρ →
    ∑ ω, ρ ω * g.table v ω ≤ B + penalty g.weight ρ

theorem bound_marks (hd : 1 ≤ d) (hA : A.Nonempty) {δ B : ℝ} (hB : 0 ≤ B)
    (hnet : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ a ∈ A, |y - a| ≤ δ)
    (hbudget : ∀ r u i, (∑ k, |g.w r u i k|) * δ ≤ 1)
    (hdual : g.DualBound v B) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j, ‖trackingVec v t (t j)‖ ≤ 2 * B + 4 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  let π₀ : I → ↥A := fun _ => ⟨a₀, ha₀⟩
  let : Nonempty (Test d n I R A) := ⟨π₀, g.play 0 π₀, none, ⟨0, hd⟩, true⟩
  have hne : ∀ ρ ∈ ProbSimplex (Test d n I R A), (g.tests ρ).Nonempty :=
    fun ρ _ => ⟨(π₀, g.play ρ π₀, none, ⟨0, hd⟩, true), (g.mem_tests _ _).mpr rfl⟩
  have hcons : ∀ ρ ∈ ProbSimplex (Test d n I R A),
      (∀ ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex _ | ω ∈ g.tests σ}) →
        gameDual (box I) (payoff (g.table v) g.weight) ρ ≤ B := by
    intro ρ hρ hs
    rw [dual_eq, sub_le_iff_le_add]
    exact hdual ρ hρ fun ω hω => by simpa only [mem_tests] using hs ω hω
  obtain ⟨ρ, x, _, hx, hp⟩ := lem_game (box_nonempty I) (box_compact I) (box_convex I)
    (payoff_cont (g.table v) g.weight) (payoff_convex (g.table v) g.weight)
    g.tests hne hcons (δ := 1) zero_lt_one
  obtain ⟨a, ha⟩ := g.round_action hnet hbudget hx
  let r := g.play ρ a
  have hval (u : Option (Fin n)) (i : Fin d) : |g.value v a r u i x| ≤ B + 1 := by
    have hh (s : Bool) := hp (a, r, u, i, s) ((g.mem_tests _ _).mpr rfl)
    simp only [payoff_eq] at hh
    exact abs_le.mpr ⟨neg_le.mp (by simpa [sign] using hh false), by simpa [sign] using hh true⟩
  refine ⟨g.t r, g.inj r, g.interior r, fun j => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * B + 4)]
  intro i
  have h₀ := abs_le.mp (hval none i)
  have h₁ := abs_le.mp (hval (some j) i)
  have he₀ := abs_le.mp (ha r none i)
  have he₁ := abs_le.mp (ha r (some j) i)
  simp only [value, err] at h₀ h₁
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h₀, h₁, he₀, he₁]

end Rule
end SharpSteinitz.Feedback
