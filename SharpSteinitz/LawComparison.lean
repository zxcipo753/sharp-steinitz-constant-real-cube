module
public import SharpSteinitz.Price

@[expose] public section

namespace SharpSteinitz

/-- Lemma 4 with the same multiplicative constant and the same forward
tangent remainder in both comparisons. -/
theorem lawchange_common_constant {d : ℕ} {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosSemidef)
    {K H : Submodule ℝ (Fin d → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (hμ : IsProbVec μ) :
    baseDelta Λ H K (lawU μ) ≤ 6000000 * (baseDelta Λ H K (lawU ν) + priceEntropy ν μ) ∧
    baseDelta Λ H K (lawU ν) ≤ 6000000 * (baseDelta Λ H K (lawU μ) + priceEntropy ν μ) := by
  obtain ⟨f,r⟩ := eq_lawchange hΛ hKH hν hμ
  have a := eq_pricemax hΛ hKH hν
  have b := eq_pricemax hΛ hKH hμ
  constructor
  · linarith only [f, a.1.trans a.2.1, priceEntropy_nonneg hν hμ]
  · linarith only [r, b.1.trans b.2.1]

end SharpSteinitz
