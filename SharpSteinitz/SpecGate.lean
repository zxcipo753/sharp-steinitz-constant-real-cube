module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! Statements in the language of the real cube. No imports from the proof. -/
namespace SharpSteinitz.SpecGate

theorem specGateAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
attribute [local instance] specGateAtLeastTwo2

/-- Theorem 1. The same positive constant works for all dimensions and lengths. -/
def tracking : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
    (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
    ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖∑ j, ((if t j ≤ s then (1 : ℝ) else 0) - s) • v j‖ ≤ C * Real.sqrt (d : ℝ)

/-- Hadamard witnesses for the lower bound, stated for every permutation. -/
def lower : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ n : ℕ, 1 ≤ n ∧ ∃ v : Fin n → Fin d → ℝ,
    (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
    ∀ π : Equiv.Perm (Fin n), ∃ (k : ℕ) (hk : k ≤ n),
      Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤
        ‖∑ j : Fin k, v (π (Fin.castLE hk j))‖

/-- Corollary 2, in terms of the orders themselves, including arbitrary totals. -/
def sharpOrders : Prop :=
  lower ∧ ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
    ∀ v : Fin n → Fin d → ℝ, (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
      ((∑ j, v j = 0) → ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
        ‖∑ j : Fin k, v (π (Fin.castLE hk j))‖ ≤ C * Real.sqrt (d : ℝ)) ∧
      ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
        ‖(∑ j : Fin k, v (π (Fin.castLE hk j))) - ((k : ℝ) / n) • (∑ j, v j)‖ ≤
          2 * C * Real.sqrt (d : ℝ)

end SharpSteinitz.SpecGate
