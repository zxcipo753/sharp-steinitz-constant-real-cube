module

public import SharpSteinitz.TreeSpec
public import SharpSteinitz.HatPosterior

@[expose] public section

namespace SharpSteinitz.Feedback

/-- A control cell is a fixed mesh node and a fixed entry history. Its
permitted suffix and matrix belong to the deterministic tree. -/
structure Cell (d : ℕ) where
  inp : NodeInput d
  core : NodeCore d inp
  supp : Finset (Fin core.data.k)

namespace Cell

variable {d : ℕ} (c : Cell d)

noncomputable def radius : ℝ := (bandT c.inp.q) ^ (90 : ℕ)

lemma radius_pos : 0 < c.radius := by
  unfold radius bandT
  positivity

noncomputable def col (k : ↥c.supp) : Fin d → ℝ :=
  c.inp.E.V.mulVec (c.core.S (fun i => c.core.Ymat i k))

noncomputable def control (a : ↥c.supp → ℝ) (k : Fin c.core.data.k) : ℝ :=
  if h : k ∈ c.supp then c.radius * a ⟨k, h⟩ else 0

/-- The box of radius T^90 is sufficient to absorb the tree charges, and
fits in the allowed Euclidean ball even for the largest suffix. -/
theorem feasible {a : ↥c.supp → ℝ} (ha : a ∈ box ↥c.supp) :
    (∀ k, k ∉ c.supp → c.control a k = 0) ∧
    l2Norm (c.control a) ≤ (bandT c.inp.q) ^ (100 : ℕ) := by
  refine ⟨fun k h => by simp [control, h], ?_⟩
  have hb (k) : |c.control a k| ≤ c.radius := by
    unfold control
    split
    · rename_i h
      rw [abs_mul, abs_of_pos c.radius_pos]
      exact mul_le_of_le_one_right c.radius_pos.le (abs_le.mpr (ha ⟨k, h⟩ (Set.mem_univ _)))
    · rw [abs_zero]; exact c.radius_pos.le
  have hq : (2 : ℝ) ≤ c.inp.q := by exact_mod_cast q_pos_of_largeBandDim c.inp.hq
  have hqt : (c.inp.q : ℝ) ^ 2 ≤ bandT c.inp.q := by
    simpa only [Real.rpow_two] using (eq_hierarchy c.inp.hq).1 2 (by norm_num) (by norm_num)
  have hk : (c.core.data.k : ℝ) ≤ 2 * c.inp.q := by exact_mod_cast c.core.hk_le
  have hk' : (c.core.data.k : ℝ) ≤ bandT c.inp.q := hk.trans
    (le_trans (by nlinarith only [hq] : 2 * (c.inp.q : ℝ) ≤ (c.inp.q : ℝ) ^ 2) hqt)
  have ht : 1 ≤ bandT c.inp.q := (by nlinarith only [hq] : 1 ≤ (c.inp.q : ℝ) ^ 2).trans hqt
  refine (euclidean_le_abs_sum (c.control a)).trans ((Finset.sum_le_sum fun k _ => hb k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk' c.radius_pos.le).trans ?_
  unfold radius
  rw [← pow_succ']
  exact pow_le_pow_right₀ ht (by decide)

noncomputable def projection (z : Fin d → ℝ) : ℝ :=
  bandProjNorm c.inp.E c.core.S c.core.Ymat c.supp z

lemma projection_eq (z : Fin d → ℝ) :
    c.projection z = Real.sqrt (∑ k : ↥c.supp, (dotProduct z (c.col k)) ^ 2) := by
  unfold projection bandProjNorm col
  rw [← Finset.sum_coe_sort]

end Cell

/-- Specialization of the box penalty to cells in the actual extended
spaces of the subdivision, with no lower bound on cell mass. -/
theorem cover_cells {Ω J : Type} [Fintype Ω] [Fintype J] {d : ℕ}
    (c : J → Cell d) (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) (L : J → Ω → ℝ) (hL : ∀ j ω, 0 ≤ L j ω)
    (w : Ω → (Σ j, ↥(c j).supp) → ℝ)
    (hw : ∀ ω j k, w ω ⟨j, k⟩ =
      (c j).radius * (L j ω * (Rule.sign (z ω).2 * (c j).col k (z ω).1))) :
    ∑ j, (c j).radius * (mass ρ (L j) *
      (c j).projection (lawMean (posterior ν z ρ (L j)))) ≤ penalty w ρ := by
  simp only [Cell.projection_eq]
  exact cover_projections ν z hρ L hL _ (fun j => (c j).radius_pos.le) (fun j => (c j).col) w hw

end SharpSteinitz.Feedback
