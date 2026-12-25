module

public import SharpSteinitz.Spec
public import SharpSteinitz.SpecGate

@[expose] public section

namespace SharpSteinitz.SpecGate

/-- The supremum of the permutation minima in Corollary 2, written without
the project's cube, discrepancy or prefix notation. -/
noncomputable def realCubeConstant (d : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n},
    ⨆ v : {v : Fin n.1 → Fin d → ℝ //
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0)},
      Finset.univ.inf' ⟨Equiv.refl _, Finset.mem_univ _⟩
        (fun π : Equiv.Perm (Fin n.1) =>
          Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
            (fun k : Fin (n.1 + 1) =>
              ‖∑ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖))

/-- The same C bounds the Steinitz constant and twice C bounds the
arbitrary-total error. -/
def sharpConstant : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    c * Real.sqrt (d : ℝ) ≤ realCubeConstant d ∧
    realCubeConstant d ≤ C * Real.sqrt (d : ℝ) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ v : Fin n → Fin d → ℝ,
      (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
      ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
        ‖(∑ j : Fin k, v (π (Fin.castLE hk j))) - ((k : ℝ) / n) • (∑ j, v j)‖ ≤
          2 * C * Real.sqrt (d : ℝ)

theorem constant_rfl (d : ℕ) : realCubeConstant d = steinitzConst d := rfl

theorem tracking_rfl : tracking =
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ j, v j ∈ Cube d) → ∃ t : Fin n → ℝ, Function.Injective t ∧
        (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖trackingVec v t s‖ ≤ C * Real.sqrt (d : ℝ)) := rfl

theorem lower_rfl : lower =
    (∀ d : ℕ, 1 ≤ d → ∃ n : ℕ, 1 ≤ n ∧ ∃ v : Fin n → Fin d → ℝ,
      (∀ j, v j ∈ Cube d) ∧ (∑ j, v j = 0) ∧
      ∀ π : Equiv.Perm (Fin n), ∃ (k : ℕ) (hk : k ≤ n),
        Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ ‖permPrefixSum v π k hk‖) := rfl

theorem orders_rfl : sharpOrders =
    (lower ∧ ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ v : Fin n → Fin d → ℝ, (∀ j, v j ∈ Cube d) →
        ((∑ j, v j = 0) → ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
          ‖permPrefixSum v π k hk‖ ≤ C * Real.sqrt (d : ℝ)) ∧
        ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
          ‖permPrefixSum v π k hk - ((k : ℝ) / n) • (∑ j, v j)‖ ≤
            2 * C * Real.sqrt (d : ℝ)) := rfl

end SharpSteinitz.SpecGate
