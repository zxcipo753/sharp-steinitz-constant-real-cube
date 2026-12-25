module

public import SharpSteinitz.Spec
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Section 2.1: Finite Games, Minimax Separation, Sperner's Lemma, Brouwer Fixed Point, and Consistent Tests

Formalizes Section 2.1 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- Probability simplex `ProbSimplex Ω` (`IsCompact`, `Convex`, nonempty).
- Minimax separation equality (`eq_separation`, Equation (2)):
  `min_{x ∈ B} max_{ω ∈ D} p_ω(x) = max_{supp ρ ⊆ D} F(ρ)`.
- Iterated barycentric subdivision `baryVerts`, exact interior facet involution & boundary
  bijection, Sperner's lemma (`sperner_lemma`), diameter shrinkage `(p/(p+1))^k`, and Brouwer's
  fixed point theorem on the probability simplex (`brouwer_simplex`).
- Lemma 3 (`lem_game`, Consistent tests).
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Part 1: Probability Simplex and Minimax Separation (Eq. (2)) -/

/-- The probability simplex `Δ(Ω) = {ρ : Ω → ℝ | (∀ ω, 0 ≤ ρ ω) ∧ ∑ ω, ρ ω = 1}`. -/
def ProbSimplex (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {ρ | IsProbVec ρ}

lemma isClosed_probSimplex (Ω : Type*) [Fintype Ω] : IsClosed (ProbSimplex Ω) := by
  have heq : ProbSimplex Ω =
      (⋂ ω : Ω, {ρ : Ω → ℝ | 0 ≤ ρ ω}) ∩ {ρ : Ω → ℝ | ∑ ω : Ω, ρ ω = 1} := by
    ext ρ; simp [ProbSimplex, IsProbVec]
  rw [heq]
  exact (isClosed_iInter fun ω => isClosed_le continuous_const (continuous_apply ω)).inter
    (isClosed_eq (continuous_finsetSum Finset.univ fun ω _ => continuous_apply ω) continuous_const)

lemma isCompact_probSimplex (Ω : Type*) [Fintype Ω] : IsCompact (ProbSimplex Ω) := by
  have hsub : ProbSimplex Ω ⊆ Set.pi Set.univ (fun _ : Ω => Set.Icc (0 : ℝ) 1) := by
    intro ρ hρ ω _
    refine ⟨hρ.1 ω, ?_⟩
    calc ρ ω ≤ ∑ ω' : Ω, ρ ω' := Finset.single_le_sum (fun ω' _ => hρ.1 ω') (Finset.mem_univ ω)
      _ = 1 := hρ.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_probSimplex Ω) hsub

lemma convex_probSimplex (Ω : Type*) [Fintype Ω] : Convex ℝ (ProbSimplex Ω) := by
  intro ρ hρ σ hσ a b ha hb hab
  refine ⟨fun ω => add_nonneg (mul_nonneg ha (hρ.1 ω)) (mul_nonneg hb (hσ.1 ω)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hρ.2, hσ.2, mul_one, hab]

/-- The dual value `F(ρ) = inf_{x ∈ B} ∑_ω ρ_ω p_ω(x)`. -/
noncomputable def gameDual {E Ω : Type*} [Fintype Ω] (B : Set E) (p : Ω → E → ℝ) (ρ : Ω → ℝ) : ℝ :=
  sInf ((fun x => ∑ ω : Ω, ρ ω * p ω x) '' B)

/-- Key scalar quadratic inequality for the separation proof:
`max(0, a + t b)^2 ≤ (max(0, a) + t b)^2` for all `a, b ∈ ℝ` and `t ≥ 0`. -/
private lemma max_zero_add_sq_le (a b : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    (max 0 (a + t * b)) ^ 2 ≤ (max 0 a + t * b) ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha]
    by_cases hab : 0 ≤ a + t * b
    · rw [max_eq_right hab]
    · rw [max_eq_left (le_of_not_ge hab)]; simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
  · rw [max_eq_left (le_of_not_ge ha), zero_add]
    by_cases hab : 0 ≤ a + t * b
    · rw [max_eq_right hab]
      have hlt : a + t * b ≤ t * b := by linarith
      nlinarith
    · rw [max_eq_left (le_of_not_ge hab)]; simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _

lemma gameDual_attained {E Ω : Type*} [TopologicalSpace E] [Fintype Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B) (ρ : Ω → ℝ) :
    ∃ x ∈ B, ∑ ω : Ω, ρ ω * p ω x = gameDual B p ρ := by
  have hcont : ContinuousOn (fun x => ∑ ω : Ω, ρ ω * p ω x) B :=
    continuousOn_finsetSum Finset.univ fun ω _ => continuousOn_const.mul (hpcont ω)
  obtain ⟨x, hxB, hxmin⟩ := hBcomp.exists_isMinOn hBne hcont
  refine ⟨x, hxB, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨∑ ω : Ω, ρ ω * p ω x, ⟨x, hxB, rfl⟩⟩ fun _ ⟨y, hyB, hy⟩ => ?_
    rw [← hy]; exact hxmin hyB
  · refine csInf_le ⟨∑ ω : Ω, ρ ω * p ω x, fun _ ⟨y, hyB, hy⟩ => ?_⟩ ⟨x, hxB, rfl⟩
    rw [← hy]; exact hxmin hyB

lemma gameDual_le {E Ω : Type*} [TopologicalSpace E] [Fintype Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B) (ρ : Ω → ℝ) {x : E} (hx : x ∈ B) :
    gameDual B p ρ ≤ ∑ ω : Ω, ρ ω * p ω x := by
  have hcont : ContinuousOn (fun y => ∑ ω : Ω, ρ ω * p ω y) B :=
    continuousOn_finsetSum Finset.univ fun ω _ => continuousOn_const.mul (hpcont ω)
  obtain ⟨x₁, _, hx₁min⟩ := hBcomp.exists_isMinOn hBne hcont
  refine csInf_le ⟨∑ ω : Ω, ρ ω * p ω x₁, fun _ ⟨y, hyB, hy⟩ => ?_⟩ ⟨x, hx, rfl⟩
  rw [← hy]; exact hx₁min hyB

lemma gameDual_continuous {E Ω : Type*} [TopologicalSpace E] [Fintype Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B) :
    Continuous (gameDual B p) := by
  have hbound : ∃ M : ℝ, 0 < M ∧ ∀ ω : Ω, ∀ x ∈ B, |p ω x| ≤ M := by
    have hω : ∀ ω : Ω, ∃ Mω : ℝ, 0 ≤ Mω ∧ ∀ x ∈ B, |p ω x| ≤ Mω := fun ω => by
      obtain ⟨x, _, hxmax⟩ := hBcomp.exists_isMaxOn hBne ((hpcont ω).abs)
      exact ⟨|p ω x|, abs_nonneg _, fun y hyB => hxmax hyB⟩
    choose Mω hMω_nn hMω using hω
    have hsum_nn : 0 ≤ ∑ ω : Ω, Mω ω := Finset.sum_nonneg fun ω _ => hMω_nn ω
    refine ⟨1 + ∑ ω : Ω, Mω ω, by linarith, fun ω x hxB => ?_⟩
    calc |p ω x| ≤ Mω ω := hMω ω x hxB
      _ ≤ ∑ ω' : Ω, Mω ω' := Finset.single_le_sum (fun ω' _ => hMω_nn ω') (Finset.mem_univ ω)
      _ ≤ 1 + ∑ ω' : Ω, Mω ω' := by linarith
  obtain ⟨M, hMpos, hM⟩ := hbound
  rw [Metric.continuous_iff]
  intro ρ ε hε
  refine ⟨ε / (2 * ((Fintype.card Ω : ℝ) + 1) * M), by positivity, fun σ hσ => ?_⟩
  rw [Real.dist_eq]
  have hdiff : ∀ x ∈ B, |(∑ ω : Ω, σ ω * p ω x) - (∑ ω : Ω, ρ ω * p ω x)| < ε := by
    intro x hxB
    have h1 : (∑ ω : Ω, σ ω * p ω x) - (∑ ω : Ω, ρ ω * p ω x) =
        ∑ ω : Ω, (σ ω - ρ ω) * p ω x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h1]
    calc |∑ ω : Ω, (σ ω - ρ ω) * p ω x|
        ≤ ∑ ω : Ω, |(σ ω - ρ ω) * p ω x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, |σ ω - ρ ω| * |p ω x| := by simp_rw [abs_mul]
      _ ≤ ∑ _ω : Ω, dist σ ρ * M := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have hdist : |σ ω - ρ ω| ≤ dist σ ρ := by
            simpa [Real.dist_eq] using dist_le_pi_dist σ ρ ω
          exact mul_le_mul hdist (hM ω x hxB) (abs_nonneg _) (dist_nonneg)
      _ = (Fintype.card Ω : ℝ) * (dist σ ρ * M) := by simp
      _ ≤ ((Fintype.card Ω : ℝ) + 1) * (dist σ ρ * M) := by
          have : 0 ≤ dist σ ρ * M := mul_nonneg dist_nonneg hMpos.le
          linarith
      _ < ((Fintype.card Ω : ℝ) + 1) * ((ε / (2 * ((Fintype.card Ω : ℝ) + 1) * M)) * M) := by
          have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) + 1 := by positivity
          exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hσ hMpos) hpos
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨xρ, hxρB, hxρ⟩ := gameDual_attained hBne hBcomp hpcont ρ
  obtain ⟨xσ, hxσB, hxσ⟩ := gameDual_attained hBne hBcomp hpcont σ
  have h1 : gameDual B p σ - gameDual B p ρ < ε := by
    have h2 : gameDual B p σ ≤ ∑ ω, σ ω * p ω xρ := gameDual_le hBne hBcomp hpcont σ hxρB
    have h3 : (∑ ω, σ ω * p ω xρ) - (∑ ω, ρ ω * p ω xρ) < ε :=
      (le_abs_self _).trans_lt (hdiff xρ hxρB)
    linarith
  have h2 : gameDual B p ρ - gameDual B p σ < ε := by
    have h3 : gameDual B p ρ ≤ ∑ ω, ρ ω * p ω xσ := gameDual_le hBne hBcomp hpcont ρ hxσB
    have h4 : (∑ ω, ρ ω * p ω xσ) - (∑ ω, σ ω * p ω xσ) < ε := by
      have := hdiff xσ hxσB
      rw [abs_sub_comm] at this
      exact (le_abs_self _).trans_lt this
    linarith
  rw [abs_lt]; constructor <;> linarith

lemma gameDual_concave {E Ω : Type*} [TopologicalSpace E] [Fintype Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B) :
    ConcaveOn ℝ Set.univ (gameDual B p) := by
  refine ⟨convex_univ, fun ρ _ σ _ a b ha hb _ => ?_⟩
  obtain ⟨x, hxB, hx⟩ := gameDual_attained hBne hBcomp hpcont (a • ρ + b • σ)
  rw [← hx]
  have hlin : ∑ ω : Ω, (a • ρ + b • σ) ω * p ω x =
      a * (∑ ω : Ω, ρ ω * p ω x) + b * (∑ ω : Ω, σ ω * p ω x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (gameDual_le hBne hBcomp hpcont ρ hxB) ha)
    (mul_le_mul_of_nonneg_left (gameDual_le hBne hBcomp hpcont σ hxB) hb)

/-- Minimax separation (Section 2.1, Equation (2)):
for compact convex `B` and continuous convex (in particular affine) payoffs `p_ω`,
`min_{x ∈ B} max_{ω ∈ D} p_ω(x) = max_{supp ρ ⊆ D} F(ρ)`. -/
theorem eq_separation {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Fintype Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B) (hBconv : Convex ℝ B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B)
    (hpconv : ∀ ω, ConvexOn ℝ B (p ω))
    {D : Finset Ω} (hD : D.Nonempty) :
    ∃ (x₀ : E) (ρ₀ : Ω → ℝ),
      x₀ ∈ B ∧ ρ₀ ∈ ProbSimplex Ω ∧ (∀ ω, ω ∉ D → ρ₀ ω = 0) ∧
      D.sup' hD (fun ω => p ω x₀) = gameDual B p ρ₀ ∧
      (∀ x ∈ B, D.sup' hD (fun ω => p ω x₀) ≤ D.sup' hD (fun ω => p ω x)) ∧
      (∀ ρ ∈ ProbSimplex Ω, (∀ ω, ω ∉ D → ρ ω = 0) → gameDual B p ρ ≤ gameDual B p ρ₀) := by
  classical
  -- Primal optimum `x₀ ∈ B` minimizing `M(x) = max_{ω ∈ D} p ω x`.
  have hMcont : ContinuousOn (fun x => D.sup' hD (fun ω => p ω x)) B := by
    have : ∀ (S : Finset Ω) (hS : S.Nonempty),
        ContinuousOn (fun x => S.sup' hS (fun ω => p ω x)) B := fun S => by
      refine Finset.induction_on S (fun h => (Finset.not_nonempty_empty h).elim) ?_
      intro a s has ih _
      by_cases hs : s.Nonempty
      · have heq : (fun x => (insert a s).sup' (Finset.insert_nonempty a s) (fun ω => p ω x)) =
            fun x => max (p a x) (s.sup' hs (fun ω => p ω x)) := by
          ext x; exact Finset.sup'_insert hs _
        rw [heq]
        exact ContinuousOn.sup (hpcont a) (ih hs)
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have heq : (fun x => (insert a s).sup' (Finset.insert_nonempty a s) (fun ω => p ω x)) =
            p a := by
          ext x; simp [hs_eq]
        rw [heq]
        exact hpcont a
    exact this D hD
  obtain ⟨x₀, hx₀B, hx₀min⟩ := hBcomp.exists_isMinOn hBne hMcont
  let V : ℝ := D.sup' hD (fun ω => p ω x₀)
  -- Dual compact set `S_D = {ρ ∈ ProbSimplex Ω | ∀ ω ∉ D, ρ ω = 0}`.
  let SD : Set (Ω → ℝ) := {ρ ∈ ProbSimplex Ω | ∀ ω, ω ∉ D → ρ ω = 0}
  have hSD_ne : SD.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := hD
    refine ⟨Pi.single ω₀ 1, ⟨⟨fun ω => ?_, ?_⟩, fun ω hω => ?_⟩⟩
    · by_cases h : ω = ω₀ <;> simp [Pi.single, h]
    · simp [Finset.sum_pi_single']
    · have hne : ω ≠ ω₀ := fun h => hω (h ▸ hω₀)
      simp [Pi.single, hne]
  have hSD_closed : IsClosed SD := by
    have h1 : SD = ProbSimplex Ω ∩ ⋂ (ω : Ω) (_ : ω ∉ D), {ρ : Ω → ℝ | ρ ω = 0} := by
      ext ρ; simp [SD]
    rw [h1]
    exact (isClosed_probSimplex Ω).inter
      (isClosed_iInter fun ω => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply ω) continuous_const)
  have hSD_comp : IsCompact SD :=
    (isCompact_probSimplex Ω).of_isClosed_subset hSD_closed (fun _ h => h.1)
  obtain ⟨ρ₀, hρ₀SD, hρ₀max⟩ := hSD_comp.exists_isMaxOn hSD_ne
    (gameDual_continuous hBne hBcomp hpcont).continuousOn
  -- Weak duality: `gameDual B p ρ ≤ V` for all `ρ ∈ SD`.
  have hweak : ∀ ρ ∈ SD, gameDual B p ρ ≤ V := by
    intro ρ hρ
    calc gameDual B p ρ ≤ ∑ ω : Ω, ρ ω * p ω x₀ := gameDual_le hBne hBcomp hpcont ρ hx₀B
      _ = ∑ ω ∈ D, ρ ω * p ω x₀ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ D) fun ω _ hω => ?_
          rw [hρ.2 ω hω, zero_mul]
      _ ≤ ∑ ω ∈ D, ρ ω * V := by
          refine Finset.sum_le_sum fun ω hω => ?_
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun ω' => p ω' x₀) hω) (hρ.1.1 ω)
      _ = (∑ ω ∈ D, ρ ω) * V := by rw [Finset.sum_mul]
      _ = (∑ ω : Ω, ρ ω) * V := by
          congr 1
          refine Finset.sum_subset (Finset.subset_univ D) fun ω _ hω => hρ.2 ω hω
      _ = V := by rw [hρ.1.2, one_mul]
  -- Strong duality: for every `α < V`, there exists `ρ ∈ SD` with `α ≤ gameDual B p ρ`.
  have hstrong : ∀ α : ℝ, α < V → ∃ ρ ∈ SD, α ≤ gameDual B p ρ := by
    intro α hα
    let g : E → ℝ := fun x => ∑ ω ∈ D, (max 0 (p ω x - α)) ^ 2
    have hgcont : ContinuousOn g B :=
      continuousOn_finsetSum D fun ω _ =>
        ((ContinuousOn.sup continuousOn_const ((hpcont ω).sub continuousOn_const)).pow 2)
    obtain ⟨x₁, hx₁B, hx₁min⟩ := hBcomp.exists_isMinOn hBne hgcont
    let w : Ω → ℝ := fun ω => if ω ∈ D then max 0 (p ω x₁ - α) else 0
    have hw_nn : ∀ ω, 0 ≤ w ω := fun ω => by
      dsimp only [w]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hV_le : V ≤ D.sup' hD (fun ω => p ω x₁) := hx₀min hx₁B
    obtain ⟨ω₁, hω₁D, hω₁eq⟩ := Finset.exists_mem_eq_sup' hD (fun ω => p ω x₁)
    have hω₁pos : 0 < w ω₁ := by
      dsimp only [w]; rw [ite_eq_left hω₁D]
      have : α < p ω₁ x₁ := by linarith
      exact lt_max_of_lt_right (by linarith)
    have hsum_w_pos : 0 < ∑ ω : Ω, w ω :=
      lt_of_lt_of_le hω₁pos (Finset.single_le_sum (fun ω _ => hw_nn ω) (Finset.mem_univ ω₁))
    have hsum_wsq_pos : 0 < ∑ ω ∈ D, (w ω) ^ 2 := by
      have hterm : 0 < (w ω₁) ^ 2 := sq_pos_of_pos hω₁pos
      exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun ω _ => sq_nonneg _) hω₁D)
    have hsep : ∀ x ∈ B, ∑ ω ∈ D, w ω * (p ω x - p ω x₁) ≥ 0 := by
      intro x hxB
      by_contra hneg
      push Not at hneg
      let A : ℝ := ∑ ω ∈ D, w ω * (p ω x - p ω x₁)
      let Q : ℝ := ∑ ω ∈ D, (p ω x - p ω x₁) ^ 2
      have hQnn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
      let t : ℝ := min 1 ((-A) / (Q + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hxtB : (1 - t) • x₁ + t • x ∈ B := hBconv hx₁B hxB (by linarith) ht_pos.le (by ring)
      have hgx : g ((1 - t) • x₁ + t • x) ≤ g x₁ + 2 * t * A + t ^ 2 * Q := by
        have hterm : ∀ ω ∈ D,
            (max 0 (p ω ((1 - t) • x₁ + t • x) - α)) ^ 2 ≤
              (w ω) ^ 2 + 2 * t * (w ω * (p ω x - p ω x₁)) + t ^ 2 * (p ω x - p ω x₁) ^ 2 := by
          intro ω hω
          have hcvx : p ω ((1 - t) • x₁ + t • x) ≤ (1 - t) * p ω x₁ + t * p ω x :=
            (hpconv ω).2 hx₁B hxB (by linarith) ht_pos.le (by ring)
          have hle1 : max 0 (p ω ((1 - t) • x₁ + t • x) - α) ≤
              max 0 ((p ω x₁ - α) + t * (p ω x - p ω x₁)) :=
            max_le_max_left 0 (by linarith)
          have hsq1 : (max 0 (p ω ((1 - t) • x₁ + t • x) - α)) ^ 2 ≤
              (max 0 ((p ω x₁ - α) + t * (p ω x - p ω x₁))) ^ 2 :=
            pow_le_pow_left₀ (le_max_left _ _) hle1 2
          have hsq2 := max_zero_add_sq_le (p ω x₁ - α) (p ω x - p ω x₁) ht_pos.le
          have hw_eq : w ω = max 0 (p ω x₁ - α) := by simp [w, hω]
          rw [← hw_eq] at hsq2
          calc (max 0 (p ω ((1 - t) • x₁ + t • x) - α)) ^ 2
              ≤ (w ω + t * (p ω x - p ω x₁)) ^ 2 := hsq1.trans hsq2
            _ = (w ω) ^ 2 + 2 * t * (w ω * (p ω x - p ω x₁)) +
                  t ^ 2 * (p ω x - p ω x₁) ^ 2 := by ring
        calc g ((1 - t) • x₁ + t • x)
            ≤ ∑ ω ∈ D, ((w ω) ^ 2 + 2 * t * (w ω * (p ω x - p ω x₁)) +
                t ^ 2 * (p ω x - p ω x₁) ^ 2) := Finset.sum_le_sum hterm
          _ = (∑ ω ∈ D, (w ω) ^ 2) + 2 * t * A + t ^ 2 * Q := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, Q]
          _ = g x₁ + 2 * t * A + t ^ 2 * Q := by
              congr 2; refine Finset.sum_congr rfl fun ω hω => by simp [w, hω]
      have hmin_le : g x₁ ≤ g ((1 - t) • x₁ + t • x) := hx₁min hxtB
      have htQ : t * (Q + 1) ≤ -A := by
        have ht2 : t ≤ (-A) / (Q + 1) := min_le_right _ _
        exact (le_div_iff₀ (by linarith)).mp ht2
      have hstrict : 2 * t * A + t ^ 2 * Q < 0 := by nlinarith
      linarith
    -- Normalize `w` to obtain `ρ ∈ SD`.
    let S : ℝ := ∑ ω : Ω, w ω
    let ρ : Ω → ℝ := fun ω => w ω / S
    have hρ_SD : ρ ∈ SD := by
      refine ⟨⟨fun ω => div_nonneg (hw_nn ω) hsum_w_pos.le, ?_⟩, fun ω hω => ?_⟩
      · dsimp only [ρ, S]; rw [← Finset.sum_div, div_self (ne_of_gt hsum_w_pos)]
      · simp [ρ, w, hω]
    refine ⟨ρ, hρ_SD, ?_⟩
    obtain ⟨x₂, hx₂B, hx₂⟩ := gameDual_attained hBne hBcomp hpcont ρ
    rw [← hx₂]
    have hsum_ge : ∑ ω ∈ D, w ω * p ω x₂ ≥ α * S + ∑ ω ∈ D, (w ω) ^ 2 := by
      have h1 := hsep x₂ hx₂B
      have h2 : ∑ ω ∈ D, w ω * p ω x₁ = α * (∑ ω ∈ D, w ω) + ∑ ω ∈ D, (w ω) ^ 2 := by
        have hterm : ∀ ω ∈ D, w ω * p ω x₁ = α * w ω + (w ω) ^ 2 := fun ω hω => by
          dsimp only [w]; rw [ite_eq_left hω]
          by_cases hpos : 0 ≤ p ω x₁ - α
          · rw [max_eq_right hpos]; ring
          · rw [max_eq_left (le_of_not_ge hpos)]; ring
        calc ∑ ω ∈ D, w ω * p ω x₁ = ∑ ω ∈ D, (α * w ω + (w ω) ^ 2) := Finset.sum_congr rfl hterm
          _ = α * (∑ ω ∈ D, w ω) + ∑ ω ∈ D, (w ω) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS_eq : ∑ ω ∈ D, w ω = S := by
        dsimp only [S]
        exact Finset.sum_subset (Finset.subset_univ D) fun ω _ hω => by simp [w, hω]
      have h3 : ∑ ω ∈ D, w ω * p ω x₂ - ∑ ω ∈ D, w ω * p ω x₁ ≥ 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa [mul_sub] using h1
      rw [hS_eq] at h2
      linarith
    have hρ_eq : ∑ ω : Ω, ρ ω * p ω x₂ = (∑ ω ∈ D, w ω * p ω x₂) / S := by
      have hsub : ∑ ω : Ω, ρ ω * p ω x₂ = ∑ ω ∈ D, ρ ω * p ω x₂ := by
        symm
        exact Finset.sum_subset (Finset.subset_univ D) fun ω _ hω => by simp [ρ, w, hω]
      rw [hsub, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => by dsimp only [ρ]; ring
    rw [hρ_eq, le_div_iff₀ hsum_w_pos]
    linarith
  have hV_eq : V = gameDual B p ρ₀ := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨ρ, hρSD, hρα⟩ := hstrong ((V + gameDual B p ρ₀) / 2) (by linarith)
      have hmax : gameDual B p ρ ≤ gameDual B p ρ₀ := hρ₀max hρSD
      linarith
    · exact hweak ρ₀ hρ₀SD
  exact ⟨x₀, ρ₀, hx₀B, hρ₀SD.1, hρ₀SD.2, hV_eq, fun x hx => hx₀min hx,
    fun ρ hρ1 hρ2 => hρ₀max ⟨hρ1, hρ2⟩⟩

/-! ### Part 2: Iterated Barycentric Subdivision, Sperner's Lemma, and Brouwer Fixed Point -/

/-- A `k`-fold barycentric simplex of dimension `p` is a `k`-tuple of permutations in `S_{p+1}`. -/
abbrev BarySimplex (p k : ℕ) := Fin k → Equiv.Perm (Fin (p + 1))

/-- The `r`-th vertex (`r : Fin (p + 1)`) of the `k`-fold barycentric simplex `σ` in `Δ^p`. -/
noncomputable def baryVerts (p : ℕ) : (k : ℕ) → BarySimplex p k → Fin (p + 1) → (Fin (p + 1) → ℝ)
  | 0, _, r => Pi.single r (1 : ℝ)
  | k + 1, σ, r =>
      ((1 : ℝ) / ((r.1 : ℝ) + 1)) •
        ∑ j : Fin (r.1 + 1), baryVerts p k (Fin.init σ) (σ (Fin.last k) ⟨j.1, by omega⟩)

lemma baryVerts_mem_probSimplex (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex p k) (r : Fin (p + 1)),
      baryVerts p k σ r ∈ ProbSimplex (Fin (p + 1))
  | 0, _, r => by
      refine ⟨fun i => ?_, by simp [baryVerts, Finset.sum_pi_single']⟩
      by_cases h : i = r <;> simp [baryVerts, Pi.single, h]
  | k + 1, σ, r => by
      have hih := baryVerts_mem_probSimplex p k (Fin.init σ)
      have hpos : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
      refine ⟨fun i => ?_, ?_⟩
      · simp only [baryVerts, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ => (hih _).1 i)
      · simp only [baryVerts, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ j : Fin (r.1 + 1),
            ∑ i : Fin (p + 1), baryVerts p k (Fin.init σ) (σ (Fin.last k) ⟨j.1, by omega⟩) i = 1 :=
          fun j => (hih _).2
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; field_simp

/-- Diameter contraction of one barycentric subdivision step:
for `0 ≤ a < b ≤ p`, `‖w(b) - w(a)‖ ≤ (p / (p + 1)) * max_{i, j} ‖v i - v j‖`. -/
private lemma bary_step_dist_le {p : ℕ} (v : Fin (p + 1) → Fin (p + 1) → ℝ)
    {D : ℝ} (hDnn : 0 ≤ D) (hD : ∀ i j, ‖v i - v j‖ ≤ D)
    (π : Equiv.Perm (Fin (p + 1))) (r s : Fin (p + 1)) :
    let w : Fin (p + 1) → Fin (p + 1) → ℝ := fun t =>
      ((1 : ℝ) / ((t.1 : ℝ) + 1)) • ∑ j : Fin (t.1 + 1), v (π ⟨j.1, by omega⟩)
    ‖w r - w s‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) * D := by
  intro w
  -- WLOG `r ≤ s`.
  suffices hle : ∀ a b : Fin (p + 1), a.1 ≤ b.1 → ‖w b - w a‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) * D by
    by_cases h : r.1 ≤ s.1
    · rw [norm_sub_rev]; exact hle r s h
    · exact hle s r (by omega)
  intro a b hab
  by_cases heq : a.1 = b.1
  · have : a = b := Fin.ext heq
    subst this; rw [sub_self, norm_zero]; positivity
  have hlt : a.1 < b.1 := by omega
  let m : ℕ := a.1 + 1
  let n : ℕ := b.1 + 1
  let diff : ℕ := b.1 - a.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiff_pos : (0 : ℝ) < (diff : ℝ) := by
    have : 0 < diff := by omega
    exact_mod_cast this
  have hmn : m + diff = n := by omega
  let A : Fin (p + 1) → ℝ := w a
  let U : Fin (p + 1) → ℝ := ((1 : ℝ) / (diff : ℝ)) •
    ∑ j : Fin diff, v (π ⟨m + j.1, by omega⟩)
  -- Express `w b` as `(m / n) • A + (diff / n) • U`.
  have hsplit : ∑ j : Fin n, v (π ⟨j.1, by omega⟩) =
      (∑ j : Fin m, v (π ⟨j.1, by omega⟩)) +
      ∑ j : Fin diff, v (π ⟨m + j.1, by omega⟩) := by
    let e : Fin (m + diff) ≃ Fin n := finCongr hmn
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
  have hwb : w b - A = ((diff : ℝ) / (n : ℝ)) • (U - A) := by
    ext c
    simp only [w, A, U, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsp := congrFun hsplit c
    simp only [Pi.add_apply, Finset.sum_apply] at hsp
    have hmn_r : (m : ℝ) + (diff : ℝ) = (n : ℝ) := by exact_mod_cast hmn
    have hm_r : (m : ℝ) = (a.1 : ℝ) + 1 := by simp [m]
    have hn_r : (n : ℝ) = (b.1 : ℝ) + 1 := by simp [n]
    rw [← hm_r, ← hn_r, hsp]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hdne : (diff : ℝ) ≠ 0 := ne_of_gt hdiff_pos
    field_simp
    rw [← hmn_r]; ring
  -- Bound `‖U - A‖ ≤ D` since both are averages of vertices `v _`.
  have hUA : ‖U - A‖ ≤ D := by
    have hexp : U - A = ((1 : ℝ) / ((diff : ℝ) * (m : ℝ))) •
        ∑ j : Fin diff, ∑ i : Fin m,
          (v (π ⟨m + j.1, by omega⟩) - v (π ⟨i.1, by omega⟩)) := by
      ext c
      simp only [U, A, w, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hm_r : (m : ℝ) = (a.1 : ℝ) + 1 := by simp [m]
      rw [← hm_r]
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hdne : (diff : ℝ) ≠ 0 := ne_of_gt hdiff_pos
      field_simp; rfl
    rw [hexp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / ((diff : ℝ) * (m : ℝ))) *
          ‖∑ j : Fin diff, ∑ i : Fin m, (v (π ⟨m + j.1, by omega⟩) - v (π ⟨i.1, by omega⟩))‖
        ≤ (1 / ((diff : ℝ) * (m : ℝ))) *
          ∑ j : Fin diff, ∑ i : Fin m, ‖v (π ⟨m + j.1, by omega⟩) - v (π ⟨i.1, by omega⟩)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ (1 / ((diff : ℝ) * (m : ℝ))) * ∑ _j : Fin diff, ∑ _i : Fin m, D := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hD _ _) (by positivity)
      _ = D := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have hdne : (diff : ℝ) ≠ 0 := ne_of_gt hdiff_pos
          field_simp
  have hfrac : (diff : ℝ) / (n : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h1 : diff + 1 ≤ n := by omega
    have h2 : n ≤ p + 1 := by omega
    have h1r : (diff : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2
    nlinarith
  rw [hwb, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hdiff_pos hn_pos)]
  calc ((diff : ℝ) / (n : ℝ)) * ‖U - A‖
      ≤ ((diff : ℝ) / (n : ℝ)) * D := mul_le_mul_of_nonneg_left hUA (div_pos hdiff_pos hn_pos).le
    _ ≤ ((p : ℝ) / ((p : ℝ) + 1)) * D := mul_le_mul_of_nonneg_right hfrac hDnn

/-- Iterated diameter shrinkage: after `k` barycentric subdivisions of `Δ^p`, every pair of
vertices of any simplex is at distance at most `(p / (p + 1))^k`. -/
lemma baryVerts_diam_le (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex p k) (r s : Fin (p + 1)),
      ‖baryVerts p k σ r - baryVerts p k σ s‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ k
  | 0, _, r, s => by
      simp only [pow_zero]
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simp only [baryVerts, Pi.sub_apply, Real.norm_eq_abs]
      by_cases hr : i = r
      · subst hr
        by_cases hs : i = s
        · subst hs; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hs]
      · by_cases hs : i = s
        · subst hs; simp [Pi.single_eq_same, Pi.single_eq_of_ne hr]
        · simp [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hs]
  | k + 1, σ, r, s => by
      have hih := baryVerts_diam_le p k (Fin.init σ)
      have hstep := bary_step_dist_le (baryVerts p k (Fin.init σ)) (by positivity) hih
        (σ (Fin.last k)) r s
      simpa only [baryVerts, pow_succ, mul_comm] using hstep

/-- Predicate: facet `(σ, r)` of `sd^k(Δ^p)` lies on the boundary of `Δ^p`. -/
def isBoundaryFacet (p : ℕ) : (k : ℕ) → BarySimplex p k → Fin (p + 1) → Prop
  | 0, _, _ => True
  | k + 1, σ, r => r = Fin.last p ∧ isBoundaryFacet p k (Fin.init σ) (σ (Fin.last k) (Fin.last p))

instance instDecidableIsBoundaryFacet (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex p k) (_r : Fin (p + 1)), Decidable (isBoundaryFacet p k σ _r)
  | 0, _, _ => isTrue trivial
  | k + 1, σ, _ =>
      letI := instDecidableIsBoundaryFacet p k (Fin.init σ) (σ (Fin.last k) (Fin.last p))
      inferInstanceAs (Decidable (_ ∧ _))

/-- Which original vertex `c : Fin (p + 1)` a boundary facet `(σ, r)` is opposite to. -/
def boundaryFace (p : ℕ) : (k : ℕ) → BarySimplex p k → Fin (p + 1) → Fin (p + 1)
  | 0, _, r => r
  | k + 1, σ, _ => boundaryFace p k (Fin.init σ) (σ (Fin.last k) (Fin.last p))

/-- Fixed-point-free involution on interior facets `(σ, r)` of `sd^k(Δ^p)`. -/
def flipFacet (p : ℕ) : (k : ℕ) → BarySimplex p k → Fin (p + 1) → BarySimplex p k
  | 0, σ, _ => σ
  | k + 1, σ, r =>
      if hr : r.1 < p then
        Fin.snoc (Fin.init σ)
          (σ (Fin.last k) * Equiv.swap r ⟨r.1 + 1, by omega⟩)
      else
        Fin.snoc (flipFacet p k (Fin.init σ) (σ (Fin.last k) (Fin.last p))) (σ (Fin.last k))

private lemma snoc_init_last {α : Type*} {k : ℕ} (σ : Fin (k + 1) → α) :
    Fin.snoc (Fin.init σ) (σ (Fin.last k)) = σ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.init]

/-- Swapping `r` and `r + 1` preserves the set of vertices summed in `baryVerts` for every `s ≠ r`. -/
private lemma baryVerts_swap_eq {p k : ℕ} (σ₀ : BarySimplex p k) (π : Equiv.Perm (Fin (p + 1)))
    {r s : Fin (p + 1)} (hr : r.1 < p) (hs : s ≠ r) :
    baryVerts p (k + 1) (Fin.snoc σ₀ (π * Equiv.swap r ⟨r.1 + 1, by omega⟩)) s =
      baryVerts p (k + 1) (Fin.snoc σ₀ π) s := by
  simp only [baryVerts, Fin.init_snoc, Fin.snoc_last]
  congr 1
  by_cases hlt : s.1 < r.1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ r := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have h2 : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ ⟨r.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hge : r.1 + 1 ≤ s.1 := by
      have hne : s.1 ≠ r.1 := fun h => hs (Fin.ext h)
      omega
    let sw : Equiv.Perm (Fin (s.1 + 1)) :=
      Equiv.swap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmatch :
        (Equiv.swap r ⟨r.1 + 1, by omega⟩) ⟨(sw j).1, by omega⟩ = ⟨j.1, by omega⟩ := by
      dsimp only [sw]
      let r_s : Fin (s.1 + 1) := ⟨r.1, by omega⟩
      let r1_s : Fin (s.1 + 1) := ⟨r.1 + 1, by omega⟩
      by_cases hj1 : j = r_s
      · have hsw : (Equiv.swap r_s r1_s) j = r1_s := by rw [hj1, Equiv.swap_apply_left]
        have harg : (⟨((Equiv.swap r_s r1_s) j).1, by omega⟩ : Fin (p + 1)) = ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hsw])
        rw [harg, Equiv.swap_apply_right]
        exact Fin.ext (by dsimp only; rw [hj1])
      · by_cases hj2 : j = r1_s
        · have hsw : (Equiv.swap r_s r1_s) j = r_s := by rw [hj2, Equiv.swap_apply_right]
          have harg : (⟨((Equiv.swap r_s r1_s) j).1, by omega⟩ : Fin (p + 1)) = r :=
            Fin.ext (by dsimp only; rw [hsw])
          rw [harg, Equiv.swap_apply_left]
          exact Fin.ext (by dsimp only; rw [hj2])
        · have hsw : (Equiv.swap r_s r1_s) j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
          have harg : (⟨((Equiv.swap r_s r1_s) j).1, by omega⟩ : Fin (p + 1)) = ⟨j.1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hsw])
          rw [harg]
          have hne1' : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ r := fun h =>
            hj1 (Fin.ext (by simpa [r_s] using congrArg Fin.val h))
          have hne2' : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ ⟨r.1 + 1, by omega⟩ := fun h =>
            hj2 (Fin.ext (by simpa [r1_s] using congrArg Fin.val h))
          exact Equiv.swap_apply_of_ne_of_ne hne1' hne2'
    simp only [Equiv.Perm.mul_apply, hmatch]

/-- All four properties of `flipFacet` on interior facets:
(1) stays interior, (2) involution, (3) fixed-point-free, (4) preserves `baryVerts` for `s ≠ r`. -/
lemma flipFacet_props (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex p k) (r : Fin (p + 1)), ¬isBoundaryFacet p k σ r →
      ¬isBoundaryFacet p k (flipFacet p k σ r) r ∧
      flipFacet p k (flipFacet p k σ r) r = σ ∧
      flipFacet p k σ r ≠ σ ∧
      ∀ s : Fin (p + 1), s ≠ r → baryVerts p k (flipFacet p k σ r) s = baryVerts p k σ s
  | 0, _, _, h => (h trivial).elim
  | k + 1, σ, r, h => by
      dsimp only [flipFacet]
      by_cases hr : r.1 < p
      · rw [dite_eq_left hr]
        have hlast_ne : r ≠ Fin.last p := fun heq => by
          have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
        refine ⟨fun hb => hlast_ne hb.1, ?_, ?_, fun s hs => ?_⟩
        · change flipFacet p (k + 1) _ r = σ
          unfold flipFacet
          rw [dite_eq_left hr, Fin.init_snoc, Fin.snoc_last]
          have hinv : (σ (Fin.last k) * Equiv.swap r ⟨r.1 + 1, by omega⟩) *
              Equiv.swap r ⟨r.1 + 1, by omega⟩ = σ (Fin.last k) := by
            rw [mul_assoc, Equiv.swap_mul_self, mul_one]
          rw [hinv, snoc_init_last]
        · intro heq
          have hlast := congrFun heq (Fin.last k)
          simp only [Fin.snoc_last] at hlast
          have happ := congrFun (congrArg DFunLike.coe hlast) r
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at happ
          have hinj := (σ (Fin.last k)).injective happ
          have := congrArg Fin.val hinj; dsimp only at this; omega
        · have h1 := baryVerts_swap_eq (Fin.init σ) (σ (Fin.last k)) hr hs
          simpa only [snoc_init_last] using h1
      · rw [dite_eq_right hr]
        have hr_last : r = Fin.last p := Fin.ext (by have := r.2; simp only [Fin.val_last]; omega)
        have hprev : ¬isBoundaryFacet p k (Fin.init σ) (σ (Fin.last k) (Fin.last p)) := fun hb =>
          h ⟨hr_last, hb⟩
        obtain ⟨h1, h2, h3, h4⟩ :=
          flipFacet_props p k (Fin.init σ) (σ (Fin.last k) (Fin.last p)) hprev
        refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
        · intro hb
          have hb2 := hb.2
          simp only [Fin.init_snoc, Fin.snoc_last] at hb2
          exact h1 hb2
        · change flipFacet p (k + 1) _ r = σ
          unfold flipFacet
          rw [dite_eq_right hr, Fin.init_snoc, Fin.snoc_last, h2, snoc_init_last]
        · intro heq
          have hinit : flipFacet p k (Fin.init σ) (σ (Fin.last k) (Fin.last p)) = Fin.init σ := by
            funext t
            have ht := congrFun heq t.castSucc
            simpa [Fin.snoc_castSucc, Fin.init] using ht
          exact h3 hinit
        · simp only [baryVerts, Fin.init_snoc, Fin.snoc_last]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_ne : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ Fin.last p := by
            intro heq
            have hval := congrArg Fin.val heq
            have hs_ne : s.1 ≠ p := fun hsp => hs (Fin.ext (by rw [hr_last]; exact hsp))
            have := j.2; simp only [Fin.val_last] at hval; omega
          have hπ_ne : σ (Fin.last k) ⟨j.1, by omega⟩ ≠ σ (Fin.last k) (Fin.last p) :=
            fun heq => hj_ne ((σ (Fin.last k)).injective heq)
          exact h4 _ hπ_ne

/-- On a boundary facet opposite original vertex `c`, every vertex `s ≠ r` has `c`-coordinate `0`. -/
lemma baryVerts_boundary_coord_zero (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex p k) (r : Fin (p + 1)),
      isBoundaryFacet p k σ r →
      ∀ s : Fin (p + 1), s ≠ r → baryVerts p k σ s (boundaryFace p k σ r) = 0
  | 0, _, r, _, s, hs => by
      simp only [baryVerts, boundaryFace]
      exact Pi.single_eq_of_ne (Ne.symm hs) _
  | k + 1, σ, r, hb, s, hs => by
      rcases hb with ⟨hr_last, hb_prev⟩
      simp only [baryVerts, boundaryFace, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hzero : ∑ j : Fin (s.1 + 1),
          baryVerts p k (Fin.init σ) (σ (Fin.last k) ⟨j.1, by omega⟩)
            (boundaryFace p k (Fin.init σ) (σ (Fin.last k) (Fin.last p))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj_ne : (⟨j.1, by omega⟩ : Fin (p + 1)) ≠ Fin.last p := by
          intro heq
          have hval := congrArg Fin.val heq
          have hs_ne : s.1 ≠ p := fun hsp => hs (Fin.ext (by rw [hr_last]; exact hsp))
          have := j.2; simp only [Fin.val_last] at hval; omega
        have hπ_ne : σ (Fin.last k) ⟨j.1, by omega⟩ ≠ σ (Fin.last k) (Fin.last p) :=
          fun heq => hj_ne ((σ (Fin.last k)).injective heq)
        exact baryVerts_boundary_coord_zero p k (Fin.init σ)
          (σ (Fin.last k) (Fin.last p)) hb_prev _ hπ_ne
      rw [hzero, mul_zero]

/-- Embed a point of `ℝ^{p+1}` into `ℝ^{p+2}` by placing `0` in the last coordinate. -/
def embedLast {p : ℕ} (x : Fin (p + 1) → ℝ) : Fin (p + 2) → ℝ :=
  Fin.snoc x 0

/-- Lift a permutation of `Fin (p + 1)` to `Fin (p + 2)` fixing `Fin.last (p + 1)`. -/
def liftPermLast {p : ℕ} (π : Equiv.Perm (Fin (p + 1))) : Equiv.Perm (Fin (p + 2)) where
  toFun := fun i => Fin.lastCases (Fin.last (p + 1)) (fun j => (π j).castSucc) i
  invFun := fun i => Fin.lastCases (Fin.last (p + 1)) (fun j => (π.symm j).castSucc) i
  left_inv := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

lemma liftPermLast_castSucc {p : ℕ} (π : Equiv.Perm (Fin (p + 1))) (j : Fin (p + 1)) :
    liftPermLast π j.castSucc = (π j).castSucc := by
  simp [liftPermLast]

lemma liftPermLast_last {p : ℕ} (π : Equiv.Perm (Fin (p + 1))) :
    liftPermLast π (Fin.last (p + 1)) = Fin.last (p + 1) := by
  simp [liftPermLast]

lemma liftPermLast_injective {p : ℕ} :
    Function.Injective (@liftPermLast p) := by
  intro π₁ π₂ h
  ext j
  have h1 := congrFun (congrArg DFunLike.coe h) j.castSucc
  simp only [liftPermLast_castSucc] at h1
  exact congrArg Fin.val (Fin.castSucc_injective _ h1)

lemma exists_liftPermLast_of_fix_last {p : ℕ} {π : Equiv.Perm (Fin (p + 2))}
    (hfix : π (Fin.last (p + 1)) = Fin.last (p + 1)) :
    ∃ π' : Equiv.Perm (Fin (p + 1)), liftPermLast π' = π := by
  have hcast : ∀ j : Fin (p + 1), (π j.castSucc).1 < p + 1 := fun j => by
    have hne : π j.castSucc ≠ Fin.last (p + 1) := by
      intro heq
      have := π.injective (heq.trans hfix.symm)
      exact Fin.castSucc_ne_last j this
    have hlt := (π j.castSucc).2
    have hne' : (π j.castSucc).1 ≠ p + 1 := fun hv => hne (Fin.ext hv)
    omega
  have hinv_fix : π.symm (Fin.last (p + 1)) = Fin.last (p + 1) := by
    rw [Equiv.symm_apply_eq]; exact hfix.symm
  have hcast_inv : ∀ j : Fin (p + 1), (π.symm j.castSucc).1 < p + 1 := fun j => by
    have hne : π.symm j.castSucc ≠ Fin.last (p + 1) := by
      intro heq
      have := π.symm.injective (heq.trans hinv_fix.symm)
      exact Fin.castSucc_ne_last j this
    have hlt := (π.symm j.castSucc).2
    have hne' : (π.symm j.castSucc).1 ≠ p + 1 := fun hv => hne (Fin.ext hv)
    omega
  let π' : Equiv.Perm (Fin (p + 1)) :=
    { toFun := fun j => ⟨(π j.castSucc).1, hcast j⟩
      invFun := fun j => ⟨(π.symm j.castSucc).1, hcast_inv j⟩
      left_inv := fun j => by
        ext; dsimp only
        have h1 : (⟨(π j.castSucc).1, hcast j⟩ : Fin (p + 1)).castSucc = π j.castSucc :=
          Fin.ext rfl
        rw [h1, Equiv.symm_apply_apply]; rfl
      right_inv := fun j => by
        ext; dsimp only
        have h1 : (⟨(π.symm j.castSucc).1, hcast_inv j⟩ : Fin (p + 1)).castSucc =
            π.symm j.castSucc := Fin.ext rfl
        rw [h1, Equiv.apply_symm_apply]; rfl }
  refine ⟨π', ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftPermLast_last, hfix]
  · simp [liftPermLast_castSucc, π']

/-- Lift a `k`-fold barycentric simplex of `Δ^p` to the boundary face opposite `Fin.last (p + 1)`
of `sd^k(Δ^{p+1})`. -/
def liftSimplexLast {p k : ℕ} (τ : BarySimplex p k) : BarySimplex (p + 1) k :=
  fun t => liftPermLast (τ t)

lemma liftSimplexLast_props (p : ℕ) :
    ∀ (k : ℕ) (τ : BarySimplex p k),
      isBoundaryFacet (p + 1) k (liftSimplexLast τ) (Fin.last (p + 1)) ∧
      boundaryFace (p + 1) k (liftSimplexLast τ) (Fin.last (p + 1)) = Fin.last (p + 1) ∧
      ∀ s : Fin (p + 1),
        baryVerts (p + 1) k (liftSimplexLast τ) s.castSucc = embedLast (baryVerts p k τ s)
  | 0, _ => by
      refine ⟨trivial, rfl, fun s => ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [baryVerts, embedLast, Pi.single, (Fin.castSucc_ne_last s).symm]
      · simp only [baryVerts, embedLast, Fin.snoc_castSucc]
        by_cases h : j = s
        · subst h; simp [Pi.single]
        · have h' : j.castSucc ≠ s.castSucc := fun heq => h (Fin.castSucc_injective _ heq)
          simp [Pi.single, h, h']
  | k + 1, τ => by
      have hinit : Fin.init (liftSimplexLast τ) = liftSimplexLast (Fin.init τ) := rfl
      obtain ⟨hb, hbf, hverts⟩ := liftSimplexLast_props p k (Fin.init τ)
      have hlast : liftSimplexLast τ (Fin.last k) (Fin.last (p + 1)) = Fin.last (p + 1) :=
        liftPermLast_last (τ (Fin.last k))
      refine ⟨⟨rfl, by rw [hinit, hlast]; exact hb⟩, by
        simp only [boundaryFace, hinit, hlast]; exact hbf, fun s => ?_⟩
      ext i
      simp only [baryVerts, hinit, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hterm : ∀ j : Fin (s.1 + 1),
          baryVerts (p + 1) k (liftSimplexLast (Fin.init τ))
            (liftSimplexLast τ (Fin.last k) ⟨j.1, by omega⟩) i =
          embedLast (baryVerts p k (Fin.init τ) (τ (Fin.last k) ⟨j.1, by omega⟩)) i := fun j => by
        have hj : (⟨j.1, by omega⟩ : Fin (p + 2)) = (⟨j.1, by omega⟩ : Fin (p + 1)).castSucc :=
          Fin.ext rfl
        rw [hj]
        dsimp only [liftSimplexLast]
        rw [liftPermLast_castSucc, hverts]
      simp_rw [hterm]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [embedLast]
      · simp only [embedLast, Fin.snoc_castSucc, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rfl

lemma boundary_last_iff_liftSimplexLast (p : ℕ) :
    ∀ (k : ℕ) (σ : BarySimplex (p + 1) k) (r : Fin (p + 2)),
      (isBoundaryFacet (p + 1) k σ r ∧ boundaryFace (p + 1) k σ r = Fin.last (p + 1)) ↔
      (r = Fin.last (p + 1) ∧ ∃ τ : BarySimplex p k, liftSimplexLast τ = σ)
  | 0, σ, r => by
      constructor
      · rintro ⟨_, hbf⟩
        refine ⟨hbf, Fin.elim0, funext fun i => i.elim0⟩
      · rintro ⟨hr, _, _⟩
        exact ⟨trivial, hr⟩
  | k + 1, σ, r => by
      constructor
      · rintro ⟨⟨hr_last, hb_prev⟩, hbf⟩
        have hprev := (boundary_last_iff_liftSimplexLast p k (Fin.init σ)
          (σ (Fin.last k) (Fin.last (p + 1)))).mp ⟨hb_prev, hbf⟩
        obtain ⟨hfix, τ₀, hτ₀⟩ := hprev
        obtain ⟨π', hπ'⟩ := exists_liftPermLast_of_fix_last hfix
        refine ⟨hr_last, Fin.snoc τ₀ π', ?_⟩
        ext t i
        refine Fin.lastCases ?_ (fun s => ?_) t
        · simp [liftSimplexLast, hπ']
        · have hs : liftSimplexLast τ₀ s = Fin.init σ s := congrFun hτ₀ s
          simpa [liftSimplexLast, Fin.init] using congrArg Fin.val (congrFun (congrArg DFunLike.coe hs) i)
      · rintro ⟨hr, τ, rfl⟩
        obtain ⟨hb, hbf, _⟩ := liftSimplexLast_props p (k + 1) τ
        exact ⟨hr ▸ hb, hr ▸ hbf⟩

/-- A coloring `col` is a Sperner labeling if every `x ∈ Δ^p` gets a label with `x (col x) > 0`. -/
def IsSperner (p : ℕ) (col : (Fin (p + 1) → ℝ) → Fin (p + 1)) : Prop :=
  ∀ x ∈ ProbSimplex (Fin (p + 1)), 0 < x (col x)

/-- A simplex `σ` is rainbow under `col` if its `p + 1` vertices realize all `p + 1` labels. -/
def IsRainbow (p k : ℕ) (col : (Fin (p + 1) → ℝ) → Fin (p + 1)) (σ : BarySimplex p k) : Prop :=
  Function.Surjective (fun r : Fin (p + 1) => col (baryVerts p k σ r))

/-- Finite double-counting parity lemma: if `S` has a fixed-point-free involution, `S.card` is even. -/
private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a)
    (hne : ∀ a ∈ S, f a ≠ a) : Even S.card := by
  classical
  -- Induction on `S.card`.
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hEmpty : S = ∅
    · subst hEmpty
      simp only [Finset.card_empty] at hn
      subst hn; exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hfa : f a ∈ S := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let S' : Finset α := (S.erase a).erase (f a)
      have hcard' : S'.card + 2 = S.card := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have hfa' : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa'
        omega
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have heven' : Even S'.card := by
        refine ih S'.card (by omega) S' ?_ (fun x hx => hinv x (hS'_sub hx))
          (fun x hx => hne x (hS'_sub hx)) rfl
        intro x hx
        have hxS : x ∈ S := hS'_sub hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro heq; exact hx2 (by rw [← hinv x hxS, heq, hinv a ha])
        · intro heq; exact hx1 (by rw [← hinv x hxS, heq])
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

open Classical in
/-- Sperner's Lemma on the `k`-fold barycentric subdivision of `Δ^p`:
the number of rainbow simplices is odd (in particular, at least one rainbow simplex exists). -/
theorem sperner_lemma (p k : ℕ) (col : (Fin (p + 1) → ℝ) → Fin (p + 1))
    (hcol : IsSperner p col) :
    Odd (Finset.univ.filter (IsRainbow p k col)).card := by
  induction p with
  | zero =>
    have hcard : (Finset.univ.filter (IsRainbow 0 k col)).card = 1 := by
      have hall : Finset.univ.filter (IsRainbow 0 k col) = Finset.univ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsRainbow]
        intro y
        exact ⟨0, Fin.ext (by have := y.2; omega)⟩
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      simp
    rw [hcard]; exact odd_one
  | succ p ih =>
    -- Define "door" facets `(σ, r)`: the `p + 1` vertices `s ≠ r` carry all labels `0, ..., p`.
    let IsDoor : BarySimplex (p + 1) k × Fin (p + 2) → Prop := fun ⟨σ, r⟩ =>
      ∀ c : Fin (p + 1), ∃ s : Fin (p + 2), s ≠ r ∧ col (baryVerts (p + 1) k σ s) = c.castSucc
    let doors : Finset (BarySimplex (p + 1) k × Fin (p + 2)) := Finset.univ.filter IsDoor
    -- Step 1: Count doors by simplex `σ`: rainbow → 1 door, non-rainbow → 0 or 2 doors.
    have hby_simplex : doors.card % 2 = (Finset.univ.filter (IsRainbow (p + 1) k col)).card % 2 := by
      have hsum_doors : doors.card =
          ∑ σ : BarySimplex (p + 1) k,
            (Finset.univ.filter (fun r : Fin (p + 2) => IsDoor (σ, r))).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => by rw [Finset.card_filter]
      rw [hsum_doors, Finset.card_filter]
      have hmod_term : ∀ σ : BarySimplex (p + 1) k,
          (Finset.univ.filter (fun r : Fin (p + 2) => IsDoor (σ, r))).card % 2 =
            (if IsRainbow (p + 1) k col σ then 1 else 0) % 2 := by
        intro σ
        let f : Fin (p + 2) → Fin (p + 2) := fun r => col (baryVerts (p + 1) k σ r)
        by_cases hr : IsRainbow (p + 1) k col σ
        · rw [ite_eq_left hr]
          have hbij : Function.Bijective f := (Finite.surjective_iff_bijective).mp hr
          obtain ⟨r₀, hr₀⟩ := hr (Fin.last (p + 1))
          have hset : Finset.univ.filter (fun r : Fin (p + 2) => IsDoor (σ, r)) = {r₀} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, IsDoor]
            constructor
            · intro hdoor
              by_contra hne
              have hfr_ne : f r ≠ Fin.last (p + 1) := fun heq => hne (hbij.1 (heq.trans hr₀.symm))
              have hlt : (f r).1 < p + 1 := by
                have := (f r).2
                have : (f r).1 ≠ p + 1 := fun hv => hfr_ne (Fin.ext hv)
                omega
              obtain ⟨s, hsne, hfs⟩ := hdoor ⟨(f r).1, hlt⟩
              have hfs_eq : f s = f r := Fin.ext (by simpa [f] using congrArg Fin.val hfs)
              exact hsne (hbij.1 hfs_eq)
            · intro hrr c
              rw [hrr]
              obtain ⟨s, hs⟩ := hr c.castSucc
              have hsne : s ≠ r₀ := fun heq => by
                rw [heq] at hs
                exact Fin.castSucc_ne_last c (hs.symm.trans hr₀)
              exact ⟨s, hsne, hs⟩
          rw [hset, Finset.card_singleton]
        · rw [ite_eq_right hr]
          by_cases hall : ∀ c : Fin (p + 1), ∃ s : Fin (p + 2), f s = c.castSucc
          · -- All `p + 1` labels `0..p` appear, `last` does NOT appear → some label appears twice
            -- and all others appear once → exactly 2 doors!
            have hno_last : ∀ s : Fin (p + 2), f s ≠ Fin.last (p + 1) := by
              intro s hs
              apply hr
              intro y
              refine Fin.lastCases ⟨s, hs⟩ (fun c => hall c) y
            have himg : Finset.univ.image f = Finset.univ.image Fin.castSucc := by
              ext y
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨s, rfl⟩
                have hne := hno_last s
                have hlt : (f s).1 < p + 1 := by
                  have := (f s).2; have : (f s).1 ≠ p + 1 := fun hv => hne (Fin.ext hv); omega
                exact ⟨⟨(f s).1, hlt⟩, Fin.ext rfl⟩
              · rintro ⟨c, rfl⟩; exact hall c
            -- Sum of fiber sizes over `c : Fin (p + 1)` is `p + 2`, each fiber ≥ 1,
            -- so `∑_c (fiber_c - 1) = 1`, meaning a unique `c₀` has fiber size 2 and all others 1!
            let fib : Fin (p + 1) → Finset (Fin (p + 2)) :=
              fun c => Finset.univ.filter (fun s => f s = c.castSucc)
            have hfib_pos : ∀ c, 1 ≤ (fib c).card := fun c => by
              obtain ⟨s, hs⟩ := hall c
              exact Finset.card_pos.mpr ⟨s, by simp [fib, hs]⟩
            have hfib_sum : ∑ c : Fin (p + 1), (fib c).card = p + 2 := by
              have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (p + 1))) :
                  Set (Fin (p + 1))) fib := by
                intro c₁ _ c₂ _ hne
                show Disjoint (fib c₁) (fib c₂)
                rw [Finset.disjoint_left]
                intro s h1 h2
                simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                exact hne (Fin.castSucc_injective _ (h1.symm.trans h2))
              have hunion : Finset.univ.biUnion fib = Finset.univ := by
                ext s
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fib,
                  Finset.mem_filter]
                have hne := hno_last s
                have hlt : (f s).1 < p + 1 := by
                  have := (f s).2; have : (f s).1 ≠ p + 1 := fun hv => hne (Fin.ext hv); omega
                exact ⟨⟨(f s).1, hlt⟩, Fin.ext rfl⟩
              rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            have hsub_sum : ∑ c : Fin (p + 1), ((fib c).card - 1) = 1 := by
              have hadd : ∑ c : Fin (p + 1), ((fib c).card - 1) +
                  ∑ _c : Fin (p + 1), 1 = ∑ c : Fin (p + 1), (fib c).card := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hfib_pos c)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                mul_one] at hadd
              omega
            -- There is a unique `c₀` with `(fib c₀).card = 2`, and `doors(σ) = fib c₀`.
            have hex : ∃ c₀ : Fin (p + 1), (fib c₀).card - 1 ≥ 1 := by
              by_contra h0
              push Not at h0
              have hz : ∑ c : Fin (p + 1), ((fib c).card - 1) = 0 :=
                Finset.sum_eq_zero fun c _ => by have := h0 c; omega
              omega
            obtain ⟨c₀, hc₀⟩ := hex
            have hc₀_le : (fib c₀).card - 1 ≤ 1 := by
              have := Finset.single_le_sum (f := fun c => (fib c).card - 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀)
              omega
            have hc₀_card : (fib c₀).card = 2 := by omega
            have hother : ∀ c ≠ c₀, (fib c).card = 1 := by
              intro c hcne
              have hpair : ((fib c).card - 1) + ((fib c₀).card - 1) ≤
                  ∑ c' : Fin (p + 1), ((fib c').card - 1) := by
                have h2 : ({c, c₀} : Finset (Fin (p + 1))) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun c' : Fin (p + 1) => (fib c').card - 1) h2 (fun _ _ _ => Nat.zero_le _)
                rwa [Finset.sum_pair hcne] at hle
              have := hfib_pos c
              omega
            have hdoor_eq : Finset.univ.filter (fun r : Fin (p + 2) => IsDoor (σ, r)) = fib c₀ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsDoor, fib]
              constructor
              · intro hdoor
                have hne := hno_last r
                have hlt : (f r).1 < p + 1 := by
                  have := (f r).2; have : (f r).1 ≠ p + 1 := fun hv => hne (Fin.ext hv); omega
                let cr : Fin (p + 1) := ⟨(f r).1, hlt⟩
                have hfr : f r = cr.castSucc := Fin.ext rfl
                obtain ⟨s, hsne, hfs⟩ := hdoor cr
                have hcard2 : 2 ≤ (fib cr).card := by
                  have hsub : ({r, s} : Finset (Fin (p + 2))) ⊆ fib cr := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> simp [fib, f, hfr, hfs]
                  calc 2 = ({r, s} : Finset (Fin (p + 2))).card := (Finset.card_pair hsne.symm).symm
                    _ ≤ (fib cr).card := Finset.card_le_card hsub
                have hcr_eq : cr = c₀ := by
                  by_contra hne'
                  have := hother cr hne'
                  omega
                rw [hfr, hcr_eq]
              · intro hfr c
                by_cases hcc : c = c₀
                · have hne_s : (fib c₀ \ {r}).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]
                    intro hemp
                    have hsub : fib c₀ ⊆ {r} := Finset.sdiff_eq_empty_iff_subset.mp hemp
                    have hle := Finset.card_le_card hsub
                    rw [hc₀_card, Finset.card_singleton] at hle
                    omega
                  obtain ⟨s, hs⟩ := hne_s
                  rw [Finset.mem_sdiff, Finset.mem_singleton] at hs
                  exact ⟨s, hs.2, by rw [hcc]; simpa [fib, f] using hs.1⟩
                · obtain ⟨s, hs⟩ := hall c
                  have hsne : s ≠ r := fun heq => by
                    rw [heq] at hs; exact hcc (Fin.castSucc_injective _ (hs.symm.trans hfr))
                  exact ⟨s, hsne, hs⟩
            rw [hdoor_eq, hc₀_card]
          · -- Some label `c` does not appear at all → 0 doors!
            push Not at hall
            obtain ⟨c, hc⟩ := hall
            have hemp : Finset.univ.filter (fun r : Fin (p + 2) => IsDoor (σ, r)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro r _ hdoor
              obtain ⟨s, _, hs⟩ := hdoor c
              exact hc s hs
            rw [hemp, Finset.card_empty]
      -- Sum mod 2 equals sum of mod 2s!
      have hsum_mod : ∀ (S : Finset (BarySimplex (p + 1) k))
          (g h : BarySimplex (p + 1) k → ℕ),
          (∀ a ∈ S, g a % 2 = h a % 2) → (∑ a ∈ S, g a) % 2 = (∑ a ∈ S, h a) % 2 := by
        intro S g h hgh
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s has ihS =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          have h1 := hgh a (Finset.mem_insert_self a s)
          have h2 := ihS fun b hb => hgh b (Finset.mem_insert_of_mem hb)
          omega
      exact hsum_mod Finset.univ _ _ fun σ _ => hmod_term σ
    -- Step 2: Partition doors into interior doors (even by `flipFacet`) and boundary doors.
    let intDoors := doors.filter (fun x => ¬isBoundaryFacet (p + 1) k x.1 x.2)
    let bdyDoors := doors.filter (fun x => isBoundaryFacet (p + 1) k x.1 x.2)
    have hsplit_doors : doors.card = intDoors.card + bdyDoors.card := by
      have h := Finset.card_filter_add_card_filter_not (s := doors)
        (fun x => isBoundaryFacet (p + 1) k x.1 x.2)
      dsimp only [intDoors, bdyDoors]; omega
    have hint_even : Even intDoors.card := by
      refine even_card_of_fpf_involution intDoors (fun x => (flipFacet (p + 1) k x.1 x.2, x.2))
        ?_ ?_ ?_
      · intro ⟨σ, r⟩ hx
        simp only [intDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨h1, _, _, h4⟩ := flipFacet_props (p + 1) k σ r hx.2
        refine ⟨fun c => ?_, h1⟩
        obtain ⟨s, hsne, hfs⟩ := hx.1 c
        exact ⟨s, hsne, by rw [h4 s hsne]; exact hfs⟩
      · intro ⟨σ, r⟩ hx
        simp only [intDoors, Finset.mem_filter] at hx
        obtain ⟨_, h2, _, _⟩ := flipFacet_props (p + 1) k σ r hx.2
        exact Prod.ext h2 rfl
      · intro ⟨σ, r⟩ hx heq
        simp only [intDoors, Finset.mem_filter] at hx
        obtain ⟨_, _, h3, _⟩ := flipFacet_props (p + 1) k σ r hx.2
        exact h3 (congrArg Prod.fst heq)
    -- Step 3: Bijection between `bdyDoors` and rainbow simplices of `sd^k(Δ^p)`.
    let col' : (Fin (p + 1) → ℝ) → Fin (p + 1) := fun x =>
      let y := col (embedLast x)
      if hy : y.1 < p + 1 then ⟨y.1, hy⟩ else 0
    have hcol'_sperner : IsSperner p col' := by
      intro x hx
      have hemb : embedLast x ∈ ProbSimplex (Fin (p + 2)) := by
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [embedLast]
          · simpa [embedLast] using hx.1 j
        · rw [Fin.sum_univ_castSucc]; simp [embedLast, hx.2]
      have hpos := hcol (embedLast x) hemb
      have hne_last : col (embedLast x) ≠ Fin.last (p + 1) := by
        intro heq; rw [heq] at hpos; simp [embedLast] at hpos
      have hlt : (col (embedLast x)).1 < p + 1 := by
        have := (col (embedLast x)).2
        have : (col (embedLast x)).1 ≠ p + 1 := fun hv => hne_last (Fin.ext hv)
        omega
      have hcol'_eq : (col' x).castSucc = col (embedLast x) := by
        ext; dsimp only [col', Fin.val_castSucc]; rw [dite_eq_left hlt]
      have h1 : embedLast x (col' x).castSucc = x (col' x) := by simp [embedLast]
      rw [← h1, hcol'_eq]
      exact hpos
    have hbdy_card : bdyDoors.card = (Finset.univ.filter (IsRainbow p k col')).card := by
      refine (Finset.card_bij (fun τ _ => (liftSimplexLast τ, Fin.last (p + 1))) ?_ ?_ ?_).symm
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsRainbow] at hτ
        obtain ⟨hb, _, hverts⟩ := liftSimplexLast_props p k τ
        simp only [bdyDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and, IsDoor]
        refine ⟨fun c => ?_, hb⟩
        obtain ⟨s, hs⟩ := hτ c
        refine ⟨s.castSucc, Fin.castSucc_ne_last s, ?_⟩
        rw [hverts s]
        have hemb : embedLast (baryVerts p k τ s) ∈ ProbSimplex (Fin (p + 2)) := by
          have hmem := baryVerts_mem_probSimplex p k τ s
          refine ⟨fun i => Fin.lastCases (by simp [embedLast]) (fun j => by
            simpa [embedLast] using hmem.1 j) i, by
            rw [Fin.sum_univ_castSucc]; simp [embedLast, hmem.2]⟩
        have hpos := hcol _ hemb
        have hne_last : col (embedLast (baryVerts p k τ s)) ≠ Fin.last (p + 1) := by
          intro heq; rw [heq] at hpos; simp [embedLast] at hpos
        have hlt : (col (embedLast (baryVerts p k τ s))).1 < p + 1 := by
          have := (col (embedLast (baryVerts p k τ s))).2
          have : (col (embedLast (baryVerts p k τ s))).1 ≠ p + 1 := fun hv => hne_last (Fin.ext hv)
          omega
        have hval : (col' (baryVerts p k τ s)).1 = (col (embedLast (baryVerts p k τ s))).1 := by
          dsimp only [col']; rw [dite_eq_left hlt]
        have hs' : col' (baryVerts p k τ s) = c := hs
        ext; rw [← hval, hs']; rfl
      · intro τ₁ _ τ₂ _ hEq
        have h1 : liftSimplexLast τ₁ = liftSimplexLast τ₂ := congrArg Prod.fst hEq
        funext t
        exact liftPermLast_injective (congrFun h1 t)
      · intro ⟨σ, r⟩ hx
        simp only [bdyDoors, doors, Finset.mem_filter, Finset.mem_univ, true_and, IsDoor] at hx
        obtain ⟨hdoor, hb⟩ := hx
        have hbf_last : boundaryFace (p + 1) k σ r = Fin.last (p + 1) := by
          by_contra hne
          have hlt : (boundaryFace (p + 1) k σ r).1 < p + 1 := by
            have := (boundaryFace (p + 1) k σ r).2
            have : (boundaryFace (p + 1) k σ r).1 ≠ p + 1 := fun hv => hne (Fin.ext hv)
            omega
          obtain ⟨s, hsne, hfs⟩ := hdoor ⟨(boundaryFace (p + 1) k σ r).1, hlt⟩
          have hfs_eq : col (baryVerts (p + 1) k σ s) = boundaryFace (p + 1) k σ r :=
            Fin.ext (congrArg Fin.val hfs)
          have hpos := hcol (baryVerts (p + 1) k σ s) (baryVerts_mem_probSimplex (p + 1) k σ s)
          rw [hfs_eq] at hpos
          have hzero := baryVerts_boundary_coord_zero (p + 1) k σ r hb s hsne
          linarith
        obtain ⟨hr_last, τ, hτ⟩ := (boundary_last_iff_liftSimplexLast p k σ r).mp ⟨hb, hbf_last⟩
        refine ⟨τ, ?_, Prod.ext hτ hr_last.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsRainbow]
        intro c
        obtain ⟨s, hsne, hfs⟩ := hdoor c
        have hs_lt : s.1 < p + 1 := by
          have := s.2
          have : s.1 ≠ p + 1 := fun hv => hsne (Fin.ext (by rw [hr_last]; exact hv))
          omega
        let s' : Fin (p + 1) := ⟨s.1, hs_lt⟩
        have hs_eq : s = s'.castSucc := Fin.ext rfl
        refine ⟨s', ?_⟩
        obtain ⟨_, _, hverts⟩ := liftSimplexLast_props p k τ
        rw [← hτ, hs_eq, hverts s'] at hfs
        ext; dsimp only [col']; rw [hfs]; simp [Fin.val_castSucc, c.2]
    have hbdy_odd : Odd bdyDoors.card := hbdy_card ▸ ih col' hcol'_sperner
    rw [Nat.odd_iff] at hbdy_odd ⊢
    rcases hint_even with ⟨m, hm⟩
    omega

/-- Brouwer's Fixed Point Theorem on the probability simplex `Δ(Ω)` (proved via Sperner's lemma
and iterated barycentric subdivision). -/
theorem brouwer_simplex {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f : (Ω → ℝ) → (Ω → ℝ)} (hf_cont : ContinuousOn f (ProbSimplex Ω))
    (hf_maps : ∀ ρ ∈ ProbSimplex Ω, f ρ ∈ ProbSimplex Ω) :
    ∃ ρ ∈ ProbSimplex Ω, f ρ = ρ := by
  classical
  -- Reduce to `Ω = Fin (p + 1)` via `Fintype.equivFin Ω`.
  have hcard_pos : 0 < Fintype.card Ω := Fintype.card_pos
  let p : ℕ := Fintype.card Ω - 1
  have hp : Fintype.card Ω = p + 1 := by omega
  let e : Fin (p + 1) ≃ Ω := (Fintype.equivFin Ω).symm.trans (Equiv.refl _) |>.trans
    (Equiv.refl _) |> fun _ => (finCongr hp.symm).trans (Fintype.equivFin Ω).symm
  let Φ : (Fin (p + 1) → ℝ) → (Ω → ℝ) := fun x ω => x (e.symm ω)
  let Ψ : (Ω → ℝ) → (Fin (p + 1) → ℝ) := fun ρ i => ρ (e i)
  have hΦΨ : ∀ ρ, Φ (Ψ ρ) = ρ := fun ρ => funext fun ω => by simp [Φ, Ψ]
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => funext fun i => by simp [Φ, Ψ]
  have hΦ_mem : ∀ x ∈ ProbSimplex (Fin (p + 1)), Φ x ∈ ProbSimplex Ω := fun x hx =>
    ⟨fun ω => hx.1 _, by simpa [Φ] using (Equiv.sum_comp e.symm x).trans hx.2⟩
  have hΨ_mem : ∀ ρ ∈ ProbSimplex Ω, Ψ ρ ∈ ProbSimplex (Fin (p + 1)) := fun ρ hρ =>
    ⟨fun i => hρ.1 _, by simpa [Ψ] using (Equiv.sum_comp e ρ).trans hρ.2⟩
  have hΦ_cont : Continuous Φ := continuous_pi fun ω => continuous_apply (e.symm ω)
  have hΨ_cont : Continuous Ψ := continuous_pi fun i => continuous_apply (e i)
  let g : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) := fun x => Ψ (f (Φ x))
  have hg_cont : ContinuousOn g (ProbSimplex (Fin (p + 1))) :=
    hΨ_cont.continuousOn.comp (hf_cont.comp hΦ_cont.continuousOn hΦ_mem) (Set.mapsTo_univ _ _)
  have hg_maps : ∀ x ∈ ProbSimplex (Fin (p + 1)), g x ∈ ProbSimplex (Fin (p + 1)) := fun x hx =>
    hΨ_mem _ (hf_maps _ (hΦ_mem x hx))
  -- Assume for contradiction that `g` has no fixed point on `ProbSimplex (Fin (p + 1))`.
  suffices hfix : ∃ x ∈ ProbSimplex (Fin (p + 1)), g x = x by
    obtain ⟨x, hx, hgx⟩ := hfix
    refine ⟨Φ x, hΦ_mem x hx, ?_⟩
    have := congrArg Φ hgx
    simpa [g, hΦΨ] using this
  by_contra hnofix
  push Not at hnofix
  -- For every `x ∈ Δ^p`, since `g x ≠ x` and both sum to `1`, there exists `j` with `x j > g x j`.
  have hex_gt : ∀ x ∈ ProbSimplex (Fin (p + 1)), ∃ j : Fin (p + 1), g x j < x j := by
    intro x hx
    by_contra hall
    push Not at hall
    have heq : ∀ j, x j = g x j := fun j => by
      by_contra hne
      have hlt : x j < g x j := lt_of_le_of_ne (hall j) hne
      have hsum_lt : ∑ i, x i < ∑ i, g x i :=
        Finset.sum_lt_sum (fun i _ => hall i) ⟨j, Finset.mem_univ j, hlt⟩
      linarith [hx.2, (hg_maps x hx).2]
    exact hnofix x hx (funext fun j => (heq j).symm)
  -- Sperner coloring: pick `j` with `g x j < x j` (so `x j > g x j ≥ 0`).
  let col : (Fin (p + 1) → ℝ) → Fin (p + 1) := fun x =>
    if hx : x ∈ ProbSimplex (Fin (p + 1)) then Classical.choose (hex_gt x hx) else 0
  have hcol_gt : ∀ x ∈ ProbSimplex (Fin (p + 1)), g x (col x) < x (col x) := fun x hx => by
    dsimp only [col]; rw [dite_eq_left hx]; exact Classical.choose_spec (hex_gt x hx)
  have hcol_sperner : IsSperner p col := fun x hx =>
    lt_of_le_of_lt ((hg_maps x hx).1 (col x)) (hcol_gt x hx)
  -- For each `k`, Sperner gives a rainbow simplex `σ_k` of `sd^k(Δ^p)`.
  have hrain : ∀ k : ℕ, ∃ σ : BarySimplex p k, IsRainbow p k col σ := fun k => by
    have hodd := sperner_lemma p k col hcol_sperner
    have hpos : 0 < (Finset.univ.filter (IsRainbow p k col)).card := by
      rcases hodd with ⟨m, hm⟩; omega
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩
  choose σ hσ using hrain
  -- Let `x_k = baryVerts p k (σ k) 0 ∈ Δ^p`; extract a convergent subsequence by compactness.
  let seq : ℕ → Fin (p + 1) → ℝ := fun k => baryVerts p k (σ k) 0
  have hseq_mem : ∀ k, seq k ∈ ProbSimplex (Fin (p + 1)) := fun k =>
    baryVerts_mem_probSimplex p k (σ k) 0
  obtain ⟨x_star, hx_star, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_probSimplex (Fin (p + 1))).tendsto_subseq hseq_mem
  -- For every label `j`, the vertex `y_{k, j}` of `σ_k` carrying label `j` also converges to `x_star`.
  have hle_all : ∀ j : Fin (p + 1), g x_star j ≤ x_star j := by
    intro j
    have hpick : ∀ k, ∃ r : Fin (p + 1), col (baryVerts p k (σ k) r) = j := fun k => hσ k j
    choose rj hrj using hpick
    let yseq : ℕ → Fin (p + 1) → ℝ := fun k => baryVerts p k (σ k) (rj k)
    have hyseq_mem : ∀ k, yseq k ∈ ProbSimplex (Fin (p + 1)) := fun k =>
      baryVerts_mem_probSimplex p k (σ k) (rj k)
    have hq_lt : ((p : ℝ) / ((p : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hdiam_lim : Filter.Tendsto (fun n => ((p : ℝ) / ((p : ℝ) + 1)) ^ (φ n))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).comp hφ_mono.tendsto_atTop
    have hy_lim : Filter.Tendsto (yseq ∘ φ) Filter.atTop (nhds x_star) := by
      rw [Metric.tendsto_atTop] at hφ_lim hdiam_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := hdiam_lim (ε / 2) (by linarith)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : dist (seq (φ n)) x_star < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      have hdist : dist (yseq (φ n)) (seq (φ n)) ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ (φ n) := by
        rw [dist_eq_norm]
        exact baryVerts_diam_le p (φ n) (σ (φ n)) (rj (φ n)) 0
      exact (dist_triangle (yseq (φ n)) (seq (φ n)) x_star).trans_lt (by linarith)
    have hgy_lim : Filter.Tendsto (fun n => g (yseq (φ n)) j) Filter.atTop (nhds (g x_star j)) := by
      have hcont_within : ContinuousWithinAt (fun x => g x j) (ProbSimplex (Fin (p + 1))) x_star :=
        ((continuous_apply j).comp_continuousOn hg_cont) x_star hx_star
      exact hcont_within.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
          (Filter.Eventually.of_forall fun n => hyseq_mem (φ n)))
    have hyj_lim : Filter.Tendsto (fun n => yseq (φ n) j) Filter.atTop (nhds (x_star j)) :=
      ((continuous_apply j).tendsto x_star).comp hy_lim
    have hineq : ∀ n, g (yseq (φ n)) j ≤ yseq (φ n) j := fun n => by
      have hgt := hcol_gt (yseq (φ n)) (hyseq_mem (φ n))
      rw [hrj (φ n)] at hgt
      exact hgt.le
    exact le_of_tendsto_of_tendsto hgy_lim hyj_lim (Filter.Eventually.of_forall hineq)
  -- Since `∑ g x_star = 1 = ∑ x_star` and `g x_star j ≤ x_star j` for all `j`, `g x_star = x_star`!
  have hfix_star : g x_star = x_star := by
    funext j
    by_contra hne
    have hlt : g x_star j < x_star j := lt_of_le_of_ne (hle_all j) hne
    have hsum_lt : ∑ i : Fin (p + 1), g x_star i < ∑ i : Fin (p + 1), x_star i :=
      Finset.sum_lt_sum (fun i _ => hle_all i) ⟨j, Finset.mem_univ j, hlt⟩
    linarith [hx_star.2, (hg_maps x_star hx_star).2]
  exact hnofix x_star hx_star hfix_star

/-! ### Part 3: Lemma 3 (`lem:game`, Consistent Tests) -/

open Classical in
/-- Distance from `ρ` to a set `K ⊆ Δ(Ω)`, taken to be `1` if `K` is empty (Section 2.1). -/
noncomputable def distToSet {Ω : Type*} [Fintype Ω] (K : Set (Ω → ℝ)) (ρ : Ω → ℝ) : ℝ :=
  if K.Nonempty then Metric.infDist ρ K else 1

lemma distToSet_nonneg {Ω : Type*} [Fintype Ω] (K : Set (Ω → ℝ)) (ρ : Ω → ℝ) :
    0 ≤ distToSet K ρ := by
  classical
  unfold distToSet; split_ifs
  · exact Metric.infDist_nonneg
  · exact zero_le_one

lemma distToSet_continuous {Ω : Type*} [Fintype Ω] (K : Set (Ω → ℝ)) :
    Continuous (distToSet K) := by
  classical
  unfold distToSet; split_ifs
  · exact Metric.continuous_infDist_pt K
  · exact continuous_const

lemma distToSet_eq_zero_iff {Ω : Type*} [Fintype Ω] {K : Set (Ω → ℝ)} (hK : IsClosed K)
    {ρ : Ω → ℝ} : distToSet K ρ = 0 ↔ ρ ∈ K := by
  classical
  unfold distToSet
  by_cases hne : K.Nonempty
  · rw [ite_eq_left hne, hK.mem_iff_infDist_zero hne]
  · rw [ite_eq_right hne]
    constructor
    · intro h; norm_num at h
    · intro h; exact (hne ⟨ρ, h⟩).elim

/-- Lemma 3 (`lem:game`, Consistent tests):
For compact convex `B` and continuous convex (affine) payoffs `p_ω`, if `D(ρ) ⊆ Ω` is nonempty for
every `ρ ∈ Δ(Ω)`, `K_ω = closure {ρ ∈ Δ(Ω) | ω ∈ D(ρ)}`, and `F(ρ) ≤ R` whenever `ρ` is
consistent (`ρ ω > 0 → ρ ∈ K_ω`), then for every `δ > 0` there exist `ρ ∈ Δ(Ω)` and `x ∈ B`
such that `p_ω(x) ≤ R + δ` for all `ω ∈ D(ρ)`. -/
theorem lem_game {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype Ω] [Nonempty Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B) (hBconv : Convex ℝ B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B)
    (hpconv : ∀ ω, ConvexOn ℝ B (p ω))
    (D : (Ω → ℝ) → Finset Ω) (hDne : ∀ ρ ∈ ProbSimplex Ω, (D ρ).Nonempty)
    {R : ℝ}
    (hcons : ∀ ρ ∈ ProbSimplex Ω,
      (∀ ω : Ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex Ω | ω ∈ D σ}) →
      gameDual B p ρ ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ : Ω → ℝ) (x : E), ρ ∈ ProbSimplex Ω ∧ x ∈ B ∧
      ∀ ω ∈ D ρ, p ω x ≤ R + δ := by
  classical
  let K : Ω → Set (Ω → ℝ) := fun ω => closure {σ ∈ ProbSimplex Ω | ω ∈ D σ}
  have hK_closed : ∀ ω, IsClosed (K ω) := fun _ => isClosed_closure
  let d : Ω → (Ω → ℝ) → ℝ := fun ω => distToSet (K ω)
  have hF_cont : Continuous (gameDual B p) := gameDual_continuous hBne hBcomp hpcont
  have hF_conc : ConcaveOn ℝ Set.univ (gameDual B p) := gameDual_concave hBne hBcomp hpcont
  -- Bound `|F(σ)| ≤ M_F` on compact `ProbSimplex Ω`.
  have hPne : (ProbSimplex Ω).Nonempty := by
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact ⟨Pi.single ω₀ 1, ⟨fun ω => by by_cases h : ω = ω₀ <;> simp [Pi.single, h],
      by simp [Finset.sum_pi_single']⟩⟩
  obtain ⟨σ_max, _, hσ_max⟩ := (isCompact_probSimplex Ω).exists_isMaxOn hPne hF_cont.continuousOn
  obtain ⟨σ_min, _, hσ_min⟩ := (isCompact_probSimplex Ω).exists_isMinOn hPne hF_cont.continuousOn
  let MF : ℝ := |gameDual B p σ_max| + |gameDual B p σ_min| + 1
  have hMF_bound : ∀ σ ∈ ProbSimplex Ω, |gameDual B p σ| ≤ MF := fun σ hσ => by
    have h1 : gameDual B p σ_min ≤ gameDual B p σ := hσ_min hσ
    have h2 : gameDual B p σ ≤ gameDual B p σ_max := hσ_max hσ
    dsimp only [MF]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (gameDual B p σ_min), abs_nonneg (gameDual B p σ_max)]
    · linarith [le_abs_self (gameDual B p σ_max), abs_nonneg (gameDual B p σ_min)]
  -- For each `n ≥ 1`, define the strictly concave objective `J_n(ρ, σ)` and its unique maximizer.
  let J : ℕ → (Ω → ℝ) → (Ω → ℝ) → ℝ := fun n ρ σ =>
    gameDual B p σ - ((n + 1 : ℕ) : ℝ) * (∑ ω : Ω, σ ω * d ω ρ) -
      (1 / ((n + 1 : ℕ) : ℝ)) * (∑ ω : Ω, (σ ω) ^ 2)
  have hJ_cont : ∀ n : ℕ, Continuous (fun z : (Ω → ℝ) × (Ω → ℝ) => J n z.1 z.2) := fun n => by
    dsimp only [J]
    refine ((hF_cont.comp continuous_snd).sub ?_).sub ?_
    · refine continuous_const.mul (continuous_finsetSum Finset.univ fun ω _ => ?_)
      exact ((continuous_apply ω).comp continuous_snd).mul
        ((distToSet_continuous (K ω)).comp continuous_fst)
    · refine continuous_const.mul (continuous_finsetSum Finset.univ fun ω _ => ?_)
      exact ((continuous_apply ω).comp continuous_snd).pow 2
  -- Strict concavity of `σ ↦ J n ρ σ` via strong concavity of `-∑ σ_ω^2`.
  have hJ_strict : ∀ n ρ, ∀ σ₁ ∈ ProbSimplex Ω, ∀ σ₂ ∈ ProbSimplex Ω, σ₁ ≠ σ₂ →
      let mid := ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂)
      (1 / 2 : ℝ) * J n ρ σ₁ + (1 / 2 : ℝ) * J n ρ σ₂ < J n ρ mid := by
    intro n ρ σ₁ _ σ₂ _ hne mid
    have h1 : (1 / 2 : ℝ) * gameDual B p σ₁ + (1 / 2 : ℝ) * gameDual B p σ₂ ≤
        gameDual B p mid := by
      simpa [mid, smul_eq_mul] using hF_conc.2 (Set.mem_univ σ₁) (Set.mem_univ σ₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hlin : ∑ ω, mid ω * d ω ρ =
        (1 / 2 : ℝ) * (∑ ω, σ₁ ω * d ω ρ) + (1 / 2 : ℝ) * (∑ ω, σ₂ ω * d ω ρ) := by
      simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    have hsq_strict : ∑ ω : Ω, (mid ω) ^ 2 <
        (1 / 2 : ℝ) * (∑ ω, (σ₁ ω) ^ 2) + (1 / 2 : ℝ) * (∑ ω, (σ₂ ω) ^ 2) := by
      have hdiff : ((1 / 2 : ℝ) * (∑ ω, (σ₁ ω) ^ 2) + (1 / 2 : ℝ) * (∑ ω, (σ₂ ω) ^ 2)) -
          ∑ ω, (mid ω) ^ 2 = (1 / 4 : ℝ) * ∑ ω, (σ₁ ω - σ₂ ω) ^ 2 := by
        simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      have hpos : 0 < ∑ ω : Ω, (σ₁ ω - σ₂ ω) ^ 2 := by
        have hex : ∃ ω, σ₁ ω ≠ σ₂ ω := Function.ne_iff.mp hne
        obtain ⟨ω₀, hω₀⟩ := hex
        have hle : (σ₁ ω₀ - σ₂ ω₀) ^ 2 ≤ ∑ ω : Ω, (σ₁ ω - σ₂ ω) ^ 2 :=
          Finset.single_le_sum (f := fun ω => (σ₁ ω - σ₂ ω) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ ω₀)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hω₀)) hle
      linarith
    have hn_pos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [J]
    nlinarith
  -- Existence and uniqueness of maximizer `T n ρ ∈ ProbSimplex Ω`.
  have hex_max : ∀ n ρ, ∃ σ ∈ ProbSimplex Ω, ∀ τ ∈ ProbSimplex Ω, J n ρ τ ≤ J n ρ σ := fun n ρ =>
    (isCompact_probSimplex Ω).exists_isMaxOn hPne
      ((hJ_cont n).comp (continuous_const.prodMk continuous_id)).continuousOn
  choose T hT_mem hT_max using hex_max
  have hT_uniq : ∀ n ρ, ∀ σ ∈ ProbSimplex Ω, (∀ τ ∈ ProbSimplex Ω, J n ρ τ ≤ J n ρ σ) →
      σ = T n ρ := by
    intro n ρ σ hσ hσmax
    by_contra hne
    let mid := (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • T n ρ
    have hmid : mid ∈ ProbSimplex Ω :=
      (convex_probSimplex Ω) hσ (hT_mem n ρ) (by norm_num) (by norm_num) (by norm_num)
    have hlt := hJ_strict n ρ σ hσ (T n ρ) (hT_mem n ρ) hne
    have h1 := hσmax mid hmid
    have h2 := hT_max n ρ mid hmid
    have h3 := hσmax (T n ρ) (hT_mem n ρ)
    have h4 := hT_max n ρ σ hσ
    linarith
  -- Continuity of `T n` on `ProbSimplex Ω` by compactness + uniqueness.
  have hT_cont : ∀ n, ContinuousOn (T n) (ProbSimplex Ω) := fun n => by
    rw [Metric.continuousOn_iff]
    intro ρ hρ ε hε
    by_contra hnot
    push Not at hnot
    have hex_seq : ∀ m : ℕ, ∃ ρ' ∈ ProbSimplex Ω,
        dist ρ' ρ < 1 / ((m + 1 : ℕ) : ℝ) ∧ ε ≤ dist (T n ρ') (T n ρ) :=
      fun m => hnot (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
    choose ρseq hρseq_mem hρseq_dist hTseq_dist using hex_seq
    obtain ⟨σ_lim, hσ_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_probSimplex Ω).tendsto_subseq (fun m => hT_mem n (ρseq m))
    have hρ_lim : Filter.Tendsto (fun m => ρseq (φ m)) Filter.atTop (nhds ρ) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun m hm => ?_⟩
      have hle : N ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hlt1 : 1 / ((φ m + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
        have hcast : (N : ℝ) + 1 ≤ ((φ m + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast Nat.add_le_add_right hle 1
        exact one_div_le_one_div_of_le (by positivity) hcast
      exact (hρseq_dist (φ m)).trans_le (hlt1.trans hN.le)
    have hmax_lim : ∀ τ ∈ ProbSimplex Ω, J n ρ τ ≤ J n ρ σ_lim := by
      intro τ hτ
      let fJ : (Ω → ℝ) × (Ω → ℝ) → ℝ := fun z => J n z.1 z.2
      have hfJ : Continuous fJ := hJ_cont n
      have hL : Filter.Tendsto (fun m => fJ (ρseq (φ m), τ)) Filter.atTop (nhds (fJ (ρ, τ))) :=
        (hfJ.tendsto (ρ, τ)).comp (hρ_lim.prodMk_nhds tendsto_const_nhds)
      have hpair : Filter.Tendsto (fun m => (ρseq (φ m), T n (ρseq (φ m)))) Filter.atTop
          (nhds (ρ, σ_lim)) :=
        hρ_lim.prodMk_nhds hφ_lim
      have hR : Filter.Tendsto (fun m => fJ (ρseq (φ m), T n (ρseq (φ m)))) Filter.atTop
          (nhds (fJ (ρ, σ_lim))) :=
        (hfJ.tendsto (ρ, σ_lim)).comp hpair
      exact le_of_tendsto_of_tendsto hL hR
        (Filter.Eventually.of_forall fun m => hT_max n (ρseq (φ m)) τ hτ)
    have heq : σ_lim = T n ρ := hT_uniq n ρ σ_lim hσ_lim_mem hmax_lim
    have hdist_lim : Filter.Tendsto (fun m => dist (T n (ρseq (φ m))) (T n ρ)) Filter.atTop
        (nhds (dist σ_lim (T n ρ))) :=
      (continuous_id.dist continuous_const).tendsto σ_lim |>.comp hφ_lim
    rw [heq, dist_self] at hdist_lim
    have hle0 : ε ≤ 0 := ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun m => hTseq_dist (φ m))
    linarith
  -- Apply Brouwer to get fixed point `ρ_n` for each `n`.
  have hex_fp : ∀ n : ℕ, ∃ ρ ∈ ProbSimplex Ω, T n ρ = ρ := fun n =>
    brouwer_simplex (hT_cont n) (fun ρ _ => hT_mem n ρ)
  choose ρn hρn_mem hρn_fp using hex_fp
  -- Extract a convergent subsequence `ρ_{φ k} → ρ_star`.
  obtain ⟨ρ_star, hρ_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_probSimplex Ω).tendsto_subseq hρn_mem
  -- At `ρ_n`, comparing with a point mass in `D(ρ_n)` shows `∑ (ρ_n)_ω d_ω(ρ_n) ≤ (2 MF + 1) / (n + 1)`.
  have hpen_bound : ∀ n : ℕ,
      ∑ ω : Ω, ρn n ω * d ω (ρn n) ≤ (2 * MF + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    obtain ⟨ω₀, hω₀⟩ := hDne (ρn n) (hρn_mem n)
    let e₀ : Ω → ℝ := Pi.single ω₀ 1
    have he₀_mem : e₀ ∈ ProbSimplex Ω :=
      ⟨fun ω => by by_cases h : ω = ω₀ <;> simp [e₀, Pi.single, h],
        by simp [e₀, Finset.sum_pi_single']⟩
    have hd₀ : d ω₀ (ρn n) = 0 := by
      rw [distToSet_eq_zero_iff (hK_closed ω₀)]
      exact subset_closure ⟨hρn_mem n, hω₀⟩
    have hsum_d₀ : ∑ ω : Ω, e₀ ω * d ω (ρn n) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases h : ω = ω₀
      · subst h; rw [hd₀, mul_zero]
      · simp [e₀, Pi.single, h]
    have hsum_sq0 : ∑ ω : Ω, (e₀ ω) ^ 2 = 1 := by
      have : ∀ ω : Ω, (e₀ ω) ^ 2 = e₀ ω := fun ω => by
        by_cases h : ω = ω₀ <;> simp [e₀, Pi.single, h]
      simp_rw [this]; exact he₀_mem.2
    have hmax := hT_max n (ρn n) e₀ he₀_mem
    rw [hρn_fp n] at hmax
    dsimp only [J] at hmax
    rw [hsum_d₀, mul_zero, sub_zero, hsum_sq0, mul_one] at hmax
    have hsq_nn : 0 ≤ ∑ ω : Ω, (ρn n ω) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF1 := (abs_le.mp (hMF_bound e₀ he₀_mem)).1
    have hF2 := (abs_le.mp (hMF_bound (ρn n) (hρn_mem n))).2
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1over : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast Nat.succ_pos n
    rw [le_div_iff₀ hn_pos]
    have hmul_nn : 0 ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ ω : Ω, (ρn n ω) ^ 2 :=
      mul_nonneg (by positivity) hsq_nn
    nlinarith
  -- Therefore `ρ_star` is consistent, hence `gameDual B p ρ_star ≤ R`.
  have hstar_cons : ∀ ω : Ω, 0 < ρ_star ω → ρ_star ∈ K ω := by
    intro ω hω_pos
    have hterm_lim : Filter.Tendsto (fun k => ρn (φ k) ω * d ω (ρn (φ k))) Filter.atTop
        (nhds (ρ_star ω * d ω ρ_star)) :=
      (((continuous_apply ω).tendsto ρ_star).comp hφ_lim).mul
        (((distToSet_continuous (K ω)).tendsto ρ_star).comp hφ_lim)
    have hupper_lim : Filter.Tendsto (fun k => (2 * MF + 1) / ((φ k + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2 * MF + 1) * ((1 : ℝ) / ((n : ℝ) + 1)))
          Filter.atTop (nhds ((2 * MF + 1) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      have h2 : (fun k => (2 * MF + 1) / ((φ k + 1 : ℕ) : ℝ)) =
          (fun n : ℕ => (2 * MF + 1) * ((1 : ℝ) / ((n : ℝ) + 1))) ∘ φ := by
        funext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_one_div]
      rw [h2]
      exact h1.comp hφ_mono.tendsto_atTop
    have hle0 : ρ_star ω * d ω ρ_star ≤ 0 := by
      refine le_of_tendsto_of_tendsto hterm_lim hupper_lim (Filter.Eventually.of_forall fun k => ?_)
      have hsingle : ρn (φ k) ω * d ω (ρn (φ k)) ≤ ∑ ω' : Ω, ρn (φ k) ω' * d ω' (ρn (φ k)) :=
        Finset.single_le_sum (f := fun ω' => ρn (φ k) ω' * d ω' (ρn (φ k)))
          (fun ω' _ => mul_nonneg ((hρn_mem (φ k)).1 ω') (distToSet_nonneg _ _))
          (Finset.mem_univ ω)
      exact hsingle.trans (hpen_bound (φ k))
    have hd0 : d ω ρ_star = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 hω_pos) (distToSet_nonneg _ _)
    exact (distToSet_eq_zero_iff (hK_closed ω)).mp hd0
  have hF_star : gameDual B p ρ_star ≤ R := hcons ρ_star hρ_star_mem hstar_cons
  -- Choose `k` large enough that `F(ρ_{φ k}) ≤ R + δ / 2` and `1 / (φ k + 1) ≤ δ / 2`.
  have hF_lim : Filter.Tendsto (fun k => gameDual B p (ρn (φ k))) Filter.atTop
      (nhds (gameDual B p ρ_star)) :=
    (hF_cont.tendsto ρ_star).comp hφ_lim
  rw [Metric.tendsto_atTop] at hF_lim
  obtain ⟨N₁, hN₁⟩ := hF_lim (δ / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
  let k : ℕ := max N₁ N₂
  let n : ℕ := φ k
  have hFn : gameDual B p (ρn n) ≤ R + δ / 2 := by
    have h := hN₁ k (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hn_inv : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ / 2 := by
    have hle : N₂ ≤ n := le_trans (le_max_right _ _) (hφ_mono.id_le k)
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N₂ : ℝ) + 1) := by
      have hcast : (N₂ : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
        push_cast; exact_mod_cast Nat.add_le_add_right hle 1
      exact one_div_le_one_div_of_le (by positivity) hcast
    exact h1.trans hN₂.le
  -- Every `σ ∈ ProbSimplex Ω` supported on `D(ρn n)` has `F(σ) ≤ F(ρn n) + 1 / (n + 1) ≤ R + δ`.
  have hdual_face : ∀ σ ∈ ProbSimplex Ω, (∀ ω, ω ∉ D (ρn n) → σ ω = 0) →
      gameDual B p σ ≤ R + δ := by
    intro σ hσ_mem hσ_supp
    have hsum_d : ∑ ω : Ω, σ ω * d ω (ρn n) = 0 := by
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hω : ω ∈ D (ρn n)
      · have hd0 : d ω (ρn n) = 0 :=
          (distToSet_eq_zero_iff (hK_closed ω)).mpr (subset_closure ⟨hρn_mem n, hω⟩)
        rw [hd0, mul_zero]
      · rw [hσ_supp ω hω, zero_mul]
    have hsum_sq_le : ∑ ω : Ω, (σ ω) ^ 2 ≤ 1 := by
      calc ∑ ω : Ω, (σ ω) ^ 2 ≤ ∑ ω : Ω, σ ω := by
            refine Finset.sum_le_sum fun ω _ => ?_
            have hle1 : σ ω ≤ 1 := by
              calc σ ω ≤ ∑ ω' : Ω, σ ω' :=
                    Finset.single_le_sum (fun ω' _ => hσ_mem.1 ω') (Finset.mem_univ ω)
                _ = 1 := hσ_mem.2
            nlinarith [hσ_mem.1 ω]
        _ = 1 := hσ_mem.2
    have hmax := hT_max n (ρn n) σ hσ_mem
    rw [hρn_fp n] at hmax
    dsimp only [J] at hmax
    rw [hsum_d, mul_zero, sub_zero] at hmax
    have hpen_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ∑ ω : Ω, ρn n ω * d ω (ρn n) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun ω _ => mul_nonneg ((hρn_mem n).1 ω) (distToSet_nonneg _ _))
    have hsq_nn : 0 ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ ω : Ω, (ρn n ω) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq_le : (1 / ((n + 1 : ℕ) : ℝ)) * ∑ ω : Ω, (σ ω) ^ 2 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      calc (1 / ((n + 1 : ℕ) : ℝ)) * ∑ ω : Ω, (σ ω) ^ 2
          ≤ (1 / ((n + 1 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
        _ = 1 / ((n + 1 : ℕ) : ℝ) := mul_one _
    linarith
  -- Apply `eq_separation` on `D(ρn n)` to obtain the required strategy `x ∈ B`!
  obtain ⟨x₀, σ₀, hx₀B, hσ₀mem, hσ₀supp, heq, _, _⟩ :=
    eq_separation hBne hBcomp hBconv hpcont hpconv (hDne (ρn n) (hρn_mem n))
  refine ⟨ρn n, x₀, hρn_mem n, hx₀B, fun ω hω => ?_⟩
  have h1 : p ω x₀ ≤ (D (ρn n)).sup' (hDne (ρn n) (hρn_mem n)) (fun ω' => p ω' x₀) :=
    Finset.le_sup' (fun ω' => p ω' x₀) hω
  exact h1.trans (heq.le.trans (hdual_face σ₀ hσ₀mem hσ₀supp))

end SharpSteinitz
