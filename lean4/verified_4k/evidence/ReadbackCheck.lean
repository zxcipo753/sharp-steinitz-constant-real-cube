import SharpSteinitz

-- Direct typecheck of all 4 closed SpecGate / PaperGates targets:
example : SharpSteinitz.SpecGate.tracking := SharpSteinitz.thm_tracking
example : SharpSteinitz.SpecGate.sharpOrders := SharpSteinitz.cor_sharp_orders
example : SharpSteinitz.SpecGate.sharpConstant := SharpSteinitz.cor_sharp_constant
example : SharpSteinitz.SpecGate.lower := SharpSteinitz.cube_lower_witness

-- Exact definitional (rfl) readbacks linking SpecGate/PaperGates to Spec:
example : SharpSteinitz.SpecGate.tracking =
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ j, v j ∈ SharpSteinitz.Cube d) → ∃ t : Fin n → ℝ, Function.Injective t ∧
        (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖SharpSteinitz.trackingVec v t s‖ ≤ C * Real.sqrt (d : ℝ)) := SharpSteinitz.SpecGate.tracking_rfl

example : SharpSteinitz.SpecGate.lower =
    (∀ d : ℕ, 1 ≤ d → ∃ n : ℕ, 1 ≤ n ∧ ∃ v : Fin n → Fin d → ℝ,
      (∀ j, v j ∈ SharpSteinitz.Cube d) ∧ (∑ j, v j = 0) ∧
      ∀ π : Equiv.Perm (Fin n), ∃ (k : ℕ) (hk : k ≤ n),
        Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ ‖SharpSteinitz.permPrefixSum v π k hk‖) :=
  SharpSteinitz.SpecGate.lower_rfl

example : SharpSteinitz.SpecGate.sharpOrders =
    (SharpSteinitz.SpecGate.lower ∧ ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ v : Fin n → Fin d → ℝ, (∀ j, v j ∈ SharpSteinitz.Cube d) →
        ((∑ j, v j = 0) → ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
          ‖SharpSteinitz.permPrefixSum v π k hk‖ ≤ C * Real.sqrt (d : ℝ)) ∧
        ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
          ‖SharpSteinitz.permPrefixSum v π k hk - ((k : ℝ) / n) • (∑ j, v j)‖ ≤
            2 * C * Real.sqrt (d : ℝ)) :=
  SharpSteinitz.SpecGate.orders_rfl

example (d : ℕ) : SharpSteinitz.SpecGate.realCubeConstant d = SharpSteinitz.steinitzConst d :=
  SharpSteinitz.SpecGate.constant_rfl d

#print axioms SharpSteinitz.subdivision_estimate
#print axioms SharpSteinitz.thm_tracking
#print axioms SharpSteinitz.cor_sharp_orders
#print axioms SharpSteinitz.cor_sharp_constant
#print axioms SharpSteinitz.cube_lower_witness
#print axioms SharpSteinitz.SpecGate.tracking_rfl
#print axioms SharpSteinitz.SpecGate.lower_rfl
#print axioms SharpSteinitz.SpecGate.orders_rfl
#print axioms SharpSteinitz.SpecGate.constant_rfl
