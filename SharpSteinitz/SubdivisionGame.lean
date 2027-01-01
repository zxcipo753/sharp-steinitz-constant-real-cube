module

public import SharpSteinitz.NodeControl
public import SharpSteinitz.LongGame
public import SharpSteinitz.ListCosts

@[expose] public section

namespace SharpSteinitz.Feedback

/-- The control weights of a subdivision. Labels j include the stage, entry
history, and sampled node. The likelihood L includes the indicator for
that history. It vanishes for slots not visited in the reply. -/
structure Controls (d n : ℕ) (J R : Type) where
  c : J → Cell d
  L : R → Option (Fin n) → J → ℝ
  nonneg : ∀ r u j, 0 ≤ L r u j

namespace Controls

variable {d n : ℕ} {J R : Type} (b : Controls d n J R)

abbrev Slots := Σ j, ↥(b.c j).supp

noncomputable def coeff (r : R) (u : Option (Fin n)) (i : Fin d) (k : b.Slots) : ℝ :=
  (b.c k.1).radius * (b.L r u k.1 * (b.c k.1).col k.2 i)

variable {A : Finset ℝ} (g : Rule d n b.Slots R A)

noncomputable def kernel (j : J) (ω : Test d n b.Slots R A) : ℝ :=
  b.L ω.2.1 ω.2.2.1 j

variable [Fintype J] [DecidableEq b.Slots] [Fintype R]

noncomputable def projectionBill (ν : Fin d × Bool → ℝ)
    (ρ : Test d n b.Slots R A → ℝ) : ℝ :=
  ∑ j, (b.c j).radius * (mass ρ (b.kernel j) *
    (b.c j).projection (lawMean (posterior ν (fun ω => ω.2.2.2) ρ (b.kernel j))))

theorem bill_le_penalty (hw : g.w = b.coeff) (ν : Fin d × Bool → ℝ)
    {ρ : Test d n b.Slots R A → ℝ} (hρ : IsProbVec ρ) :
    b.projectionBill ν ρ ≤ penalty g.weight ρ := by
  unfold projectionBill
  refine cover_cells (Ω := Test d n b.Slots R A) (ρ := ρ) b.c ν
    (fun ω => ω.2.2.2) hρ b.kernel (fun j ω => b.nonneg ω.2.1 ω.2.2.1 j) g.weight ?_
  intro ω j k
  simp only [Rule.weight, hw, coeff, kernel]
  ring

/-- The inequalities to be proved by the chronological responses. The tree
t is fixed before the law. The lists and charge data can depend on the law. -/
def Estimates (v : Fin n → Fin d → ℝ) (t : SubdivTree) (C : ℝ) : Prop :=
  ∀ ρ ∈ ProbSimplex (Test d n b.Slots R A), g.Consistent ρ →
    ∃ (a : CostLists d) (L : ℕ) (p : ChargeTree) (ν : Fin d × Bool → ℝ),
      IsProbVec ν ∧ p.Valid ∧ p.rootJ = 0 ∧ p.totalPenalty 90 ≤ b.projectionBill ν ρ ∧
      ∑ ω, ρ ω * g.table v ω ≤
        C * ((a.terminal t + ∑ l ∈ Finset.range L, a.bandCost t l) / Real.sqrt (d : ℝ)) +
          p.totalCharge

theorem dual_of_estimates (hd : 1 ≤ d) (hw : g.w = b.coeff)
    {C : ℝ} (hC : 0 ≤ C) {v : Fin n → Fin d → ℝ} {t : SubdivTree}
    (ht : t.Valid) (hr : t.rootRank = d) (he : b.Estimates g v t C) :
    g.DualBound v ((C * (CostLists.factor * (1 + C_class_total))) * Real.sqrt (d : ℝ)) := by
  intro ρ hρ hs
  obtain ⟨a, L, p, ν, _, hp, h0, hβ, hpay⟩ := he ρ hρ hs
  have hab := eq_tree_absorption p hp
  rw [h0, mul_zero, add_zero] at hab
  rw [mul_assoc C]
  exact hpay.trans (add_le_add (mul_le_mul_of_nonneg_left (a.total_le t hd ht hr L) hC)
    (hab.trans (hβ.trans (b.bill_le_penalty g hw ν hρ))))

end Controls
end SharpSteinitz.Feedback

namespace SharpSteinitz

/-- Remaining constructive step in the subdivision approach. There is no
quantification over continuous strategies in this obligation. One play rule
on finite codewords is needed, with a mesh tolerance fixed before the
possible action histories. -/
def SubdivisionEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n), ¬ LocalLength d n →
    ∀ (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d), (∑ j, v j = 0) →
      ¬ RankFits (columnRank v) d →
      ∃ (root : SteinitzNode d (rootNodeInput hd hn v hv)) (δ : ℝ), 0 < δ ∧
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ (J R : Type) (_ : Fintype J) (_ : Fintype R)
          (b : Feedback.Controls d n J R) (_ : DecidableEq b.Slots)
          (g : Feedback.Rule d n b.Slots R A),
          g.w = b.coeff ∧ (∀ r u i, (∑ k, |b.coeff r u i k|) * δ ≤ 1) ∧
          b.Estimates g v root.toSubdivTree C

theorem long_feedback_of_subdivision : SubdivisionEstimate → LongFeedback := by
  rintro ⟨C, hC, h⟩
  have hf := CostLists.factor_pos
  have ht := C_class_total_pos
  refine ⟨C * (CostLists.factor * (1 + C_class_total)), by positivity,
    fun {d n} hd hn hl v hv hz hhigh => ?_⟩
  obtain ⟨root, δ, hδ, hgame⟩ := h hd hn hl v hv hz hhigh
  refine ⟨δ, hδ, fun A hA hsub => ?_⟩
  obtain ⟨J, R, fj, fr, b, di, g, hw, hb, he⟩ := hgame A hA hsub
  refine ⟨b.Slots, R, inferInstance, di, fr, g, by rw [hw]; exact hb, ?_⟩
  have hd' : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  exact b.dual_of_estimates g hd' hw hC.le root.toSubdivTree_valid root.toSubdivTree_rootRank he

theorem paper_of_subdivision (h : SubdivisionEstimate) :
    SpecGate.tracking ∧ SpecGate.sharpOrders ∧ SpecGate.sharpConstant := by
  have ht := tracking_of_long_feedback (long_feedback_of_subdivision h)
  exact ⟨ht, sharpOrders_of_tracking ht, sharpConstant_of_tracking ht⟩

end SharpSteinitz
