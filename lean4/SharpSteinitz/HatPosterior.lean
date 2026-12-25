module

public import SharpSteinitz.Observation
public import SharpSteinitz.Prior

@[expose] public section

namespace SharpSteinitz.Feedback

open Classical

variable {Ω : Type} [Fintype Ω] {d T : ℕ} {P : Fin T → Type}

noncomputable def likelihood {α : Type} (history : Ω → α) (p : α)
    (τ : Ω → ℝ) (e : ℕ) (s : Fin (2 ^ e)) (ω : Ω) : ℝ :=
  if history ω = p then hatWeight e (τ ω) s else 0

omit [Fintype Ω] in
lemma likelihood_nn {α : Type} (history : Ω → α) (p : α)
    (τ : Ω → ℝ) (e : ℕ) (s : Fin (2 ^ e)) (ω : Ω) :
    0 ≤ likelihood history p τ e s ω := by
  unfold likelihood
  split
  · exact hatWeight_nonneg ..
  · exact le_rfl

/-- Marginalization of one history and one mesh point from an arbitrary
increasing-precision list. The test f can depend on the full original atom. -/
theorem cell_average (ρ τ : Ω → ℝ) (e : Fin T → ℕ)
    (he : ∀ i : Fin T, ∀ h : i.val + 1 < T, e i ≤ e ⟨i.val + 1, h⟩)
    (pfx : ∀ i, Ω → P i) (i : Fin T) (p : P i) (s : Fin (2 ^ e i)) (f : Ω → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Ω × NodeTuple e => pfx i x.1 = p ∧ x.2 i = s),
      (ρ x.1 * hatChainProb τ e x.1 x.2) * f x.1) =
    ∑ ω, ρ ω * likelihood (pfx i) p τ (e i) s ω * f ω := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : pfx i ω = p
  · simp only [h, true_and, likelihood, ite_true]
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum,
      hatChainProb_marginal_eq τ e he]
  · simp [h, likelihood]

/-- The prescribed law depends on the cell, not the choice of intervening
scales. This allows different disclosure orders to use the same action. -/
theorem prescNodeLaw_eq_posterior (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    (ρ τ : Ω → ℝ) (e : Fin T → ℕ)
    (he : ∀ i : Fin T, ∀ h : i.val + 1 < T, e i ≤ e ⟨i.val + 1, h⟩)
    (pfx : ∀ i, Ω → P i) (i : Fin T) (p : P i) (s : Fin (2 ^ e i)) :
    prescNodeLaw ρ τ e pfx (fun ω => Pi.single (z ω) 1) ν i p s =
      posterior ν z ρ (likelihood (pfx i) p τ (e i) s) := by
  have hm := cell_average ρ τ e he pfx i p s (fun _ => 1)
  simp only [mul_one] at hm
  unfold prescNodeLaw posterior mass
  dsimp only
  rw [hm]
  split
  · rfl
  ext a
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
  rw [inv_mul_eq_div, flow]
  simpa only [eq_comm] using congrArg (fun y => y / (∑ ω, ρ ω * likelihood (pfx i) p τ (e i) s ω))
    (cell_average ρ τ e he pfx i p s (fun ω => if z ω = a then 1 else 0))

/-- Any selected node with positive hat weight at a positive terminal
test is a point of continuity of the prescription for this prefix. -/
theorem continuous_prescription {α : Type} (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) (history : Ω → α) (τ : Ω → ℝ) {e : ℕ}
    (s : Fin (2 ^ e)) (ω : Ω) (hp : 0 < ρ ω) (hw : 0 < hatWeight e (τ ω) s) :
    ContinuousAt (fun σ => posterior ν z σ (likelihood history (history ω) τ e s)) ρ :=
  posterior_continuousAt ν z (mass_pos hρ (likelihood_nn history (history ω) τ e s) hp (by simpa [likelihood] using hw))

/-- The cell formula used in the control penalty is a law martingale on
each ordered disclosure list, even when that list remembers all its earlier
samples. -/
theorem posterior_martingale {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (z : Ω → Fin d × Bool) {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (τ : Ω → ℝ) (e : Fin T → ℕ)
    (he : ∀ i : Fin T, ∀ h : i.val + 1 < T, e i ≤ e ⟨i.val + 1, h⟩)
    (pfx : ∀ i, Ω → P i)
    (href : ∀ (i : Fin T) (h : i.val + 1 < T) (ω u : Ω),
      pfx ⟨i.val + 1, h⟩ u = pfx ⟨i.val + 1, h⟩ ω → pfx i u = pfx i ω) :
    IsLawMartingale (extHatFiltration ρ hρ τ e pfx href)
      (fun t x => if h : t.val < T then
        let i : Fin T := ⟨t.val, h⟩
        posterior ν z ρ (likelihood (pfx i) (pfx i x.1) τ (e i) (x.2 i))
        else Pi.single (z x.1) 1) := by
  have hz (ω : Ω) : IsProbVec (Pi.single (z ω) (1 : ℝ)) := by
    constructor
    · intro a
      rw [Pi.single_apply]
      split <;> norm_num
    · simp [Finset.sum_pi_single']
  have hm := isLawMartingale_extHat hρ τ e pfx href hz hν
  simpa only [prescNodeLaw_eq_posterior ν z ρ τ e he] using hm

end SharpSteinitz.Feedback
