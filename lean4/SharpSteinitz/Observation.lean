module

public import SharpSteinitz.Feedback
public import SharpSteinitz.Hats

@[expose] public section

namespace SharpSteinitz.Feedback

/-! A cell consists of a history prefix and a sampled mesh point. The
likelihood of this cell may depend on the terminal test. The formulas below
use a single cell at a time, including cells of probability zero. -/

variable {Ω : Type} [Fintype Ω] {d : ℕ}

noncomputable def mass (ρ L : Ω → ℝ) : ℝ := ∑ ω, ρ ω * L ω

noncomputable def flow (z : Ω → Fin d × Bool) (ρ L : Ω → ℝ) (a : Fin d × Bool) : ℝ :=
  ∑ ω, ρ ω * L ω * (if z ω = a then 1 else 0)

noncomputable def posterior (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    (ρ L : Ω → ℝ) : Fin d × Bool → ℝ :=
  if mass ρ L = 0 then ν else fun a => flow z ρ L a / mass ρ L

lemma mass_nn {ρ L : Ω → ℝ} (hρ : IsProbVec ρ) (hL : ∀ ω, 0 ≤ L ω) :
    0 ≤ mass ρ L := Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (hL ω)

lemma mass_pos {ρ L : Ω → ℝ} (hρ : IsProbVec ρ) (hL : ∀ ω, 0 ≤ L ω)
    {ω : Ω} (hp : 0 < ρ ω) (hl : 0 < L ω) : 0 < mass ρ L :=
  (mul_pos hp hl).trans_le (Finset.single_le_sum
    (f := fun u => ρ u * L u) (fun u _ => mul_nonneg (hρ.1 u) (hL u)) (Finset.mem_univ ω))

lemma flow_nn (z : Ω → Fin d × Bool) {ρ L : Ω → ℝ} (hρ : IsProbVec ρ)
    (hL : ∀ ω, 0 ≤ L ω) (a : Fin d × Bool) : 0 ≤ flow z ρ L a :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (hρ.1 ω) (hL ω)) (by split <;> norm_num)

lemma sum_flow (z : Ω → Fin d × Bool) (ρ L : Ω → ℝ) : ∑ a, flow z ρ L a = mass ρ L := by
  unfold flow mass
  rw [Finset.sum_comm]
  simp

lemma posterior_prob {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν)
    (z : Ω → Fin d × Bool) {ρ L : Ω → ℝ} (hρ : IsProbVec ρ)
    (hL : ∀ ω, 0 ≤ L ω) : IsProbVec (posterior ν z ρ L) := by
  unfold posterior
  split
  · exact hν
  · rename_i h
    refine ⟨fun a => div_nonneg (flow_nn z hρ hL a) (mass_nn hρ hL), ?_⟩
    rw [← Finset.sum_div, sum_flow, div_self h]

lemma mass_posterior (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ L : Ω → ℝ} (hρ : IsProbVec ρ) (hL : ∀ ω, 0 ≤ L ω) (a : Fin d × Bool) :
    mass ρ L * posterior ν z ρ L a = flow z ρ L a := by
  unfold posterior
  split
  · rename_i h
    rw [h, zero_mul]
    exact le_antisymm (flow_nn z hρ hL a) ((Finset.single_le_sum
      (f := flow z ρ L) (fun b _ => flow_nn z hρ hL b) (Finset.mem_univ a)).trans_eq
        ((sum_flow z ρ L).trans h))
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem posterior_continuousAt (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ L : Ω → ℝ} (hp : 0 < mass ρ L) :
    ContinuousAt (fun σ => posterior ν z σ L) ρ := by
  have hc : Continuous (fun σ => mass σ L) :=
    continuous_finsetSum _ fun ω _ => (continuous_apply ω).mul continuous_const
  have hf (a) : Continuous (fun σ => flow z σ L a) :=
    continuous_finsetSum _ fun ω _ => ((continuous_apply ω).mul continuous_const).mul continuous_const
  have he : ∀ᶠ σ in nhds ρ, mass σ L ≠ 0 :=
    hc.continuousAt.eventually_ne hp.ne'
  have hq : ContinuousAt (fun σ a => flow z σ L a / mass σ L) ρ :=
    continuousAt_pi.mpr fun a => (hf a).continuousAt.div hc.continuousAt hp.ne'
  apply hq.congr
  filter_upwards [he] with σ hσ
  simp [posterior, hσ]

/-- Pairing against the sampled signed coordinate, averaged within one
cell. The identity is also valid at zero mass. -/
theorem conditional_pair (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ L : Ω → ℝ} (hρ : IsProbVec ρ) (hL : ∀ ω, 0 ≤ L ω) (v : Fin d → ℝ) :
    ∑ ω, ρ ω * (L ω * (Rule.sign (z ω).2 * v (z ω).1)) =
      mass ρ L * dotProduct (lawMean (posterior ν z ρ L)) v := by
  unfold dotProduct lawMean
  rw [Finset.mul_sum]
  simp only [← mul_assoc, mul_sub, mass_posterior ν z hρ hL, flow,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset Ω))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases h : z ω with ⟨i, s⟩
  cases s <;> simp [Rule.sign, Prod.mk.injEq, mul_ite, ite_mul]

lemma euclidean_le_abs_sum {K : Type} [Fintype K] (x : K → ℝ) :
    Real.sqrt (∑ k, x k ^ 2) ≤ ∑ k, |x k| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ k))
    (abs_nonneg _)

/-- All scalar slots at a cell have a common nonnegative radius. The
penalty pays the Euclidean projection norm for each cell separately. -/
theorem cover_projections {J : Type} [Fintype J] {K : J → Type} [∀ j, Fintype (K j)]
    (ν : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) (L : J → Ω → ℝ) (hL : ∀ j ω, 0 ≤ L j ω)
    (r : J → ℝ) (hr : ∀ j, 0 ≤ r j) (V : ∀ j, K j → Fin d → ℝ)
    (w : Ω → (Σ j, K j) → ℝ)
    (hw : ∀ ω j k, w ω ⟨j, k⟩ =
      r j * (L j ω * (Rule.sign (z ω).2 * V j k (z ω).1))) :
    ∑ j, r j * (mass ρ (L j) *
      Real.sqrt (∑ k, (dotProduct (lawMean (posterior ν z ρ (L j))) (V j k)) ^ 2)) ≤
      penalty w ρ := by
  unfold penalty
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have hm := mass_nn hρ (hL j)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (euclidean_le_abs_sum (fun k => dotProduct (lawMean (posterior ν z ρ (L j))) (V j k)))
      hm) (hr j)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : ∑ ω, ρ ω * w ω ⟨j, k⟩ =
      r j * (mass ρ (L j) * dotProduct (lawMean (posterior ν z ρ (L j))) (V j k)) := by
    rw [← conditional_pair ν z hρ (hL j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [hw, mul_left_comm]
  rw [he, abs_mul, abs_of_nonneg (hr j), abs_mul, abs_of_nonneg hm]

/-- A single compact witness at a positive prefix works for every relevant
continuation. Index J by all the conditioning cells used on these continuations.
The atom chosen to approximate the prefix can be different from the atom
giving a particular cell positive mass. -/
theorem Rule.shared_witness {n : ℕ} {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    {A : Finset ℝ} (g : Rule d n I R A)
    {ρ : Test d n I R A → ℝ} (hρ : IsProbVec ρ) (hs : g.Consistent ρ)
    {ω : Test d n I R A} (hp : 0 < ρ ω)
    {J W : Type} [TopologicalSpace W] [CompactSpace W]
    (ν : Fin d × Bool → ℝ) (L : J → Test d n I R A → ℝ)
    (hL : ∀ j u, 0 ≤ L j u) (hpos : ∀ j, ∃ u, 0 < ρ u ∧ 0 < L j u)
    (C : Set ((J → Fin d × Bool → ℝ) × W)) (hc : IsClosed C)
    (hpass : ∀ σ ∈ ProbSimplex _, g.play σ ω.1 = ω.2.1 →
      ∃ w : W, ((fun j => posterior ν (fun u => u.2.2.2) σ (L j)), w) ∈ C) :
    ∃ w : W, ((fun j => posterior ν (fun u => u.2.2.2) ρ (L j)), w) ∈ C := by
  let f := fun (σ : Test d n I R A → ℝ) j => posterior ν (fun u => u.2.2.2) σ (L j)
  have hf : ContinuousAt f ρ := by
    refine continuousAt_pi.mpr fun j => ?_
    obtain ⟨u, hu, hlu⟩ := hpos j
    exact posterior_continuousAt ν _ (mass_pos hρ (hL j) hu hlu)
  obtain ⟨σ, hσ, hlim⟩ := mem_closure_iff_seq_limit.mp (hs ω hp)
  have hclosed : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace _ hc
  have hx : f ρ ∈ Prod.fst '' C := by
    refine hclosed.mem_of_tendsto (hf.tendsto.comp hlim) (Filter.Eventually.of_forall fun m => ?_)
    obtain ⟨w, hw⟩ := hpass (σ m) (hσ m).1 (hσ m).2
    exact ⟨(f (σ m), w), hw, rfl⟩
  obtain ⟨⟨u, w⟩, hu, heq⟩ := hx
  change u = f ρ at heq
  subst u
  exact ⟨w, hu⟩

end SharpSteinitz.Feedback
