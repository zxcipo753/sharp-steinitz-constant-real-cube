module

public import SharpSteinitz.TreeRealize

@[expose] public section

/-!
# Section 13 Limit-Witness Extraction (`TreeWitness`): Compactness, Subtree Embeddings, and Shared Witnesses

Connects consistent laws `ρ ∈ ProbSimplex _` (`(treeRule ...).Consistent ρ`) to `ρ`'s exact
`Feedback.posterior` conditional laws at every node and band of the subdivision tree:
1. **Part 1**: `hatWeight_chapman_kolmogorov` & `hatWeight_pos_of_finer_pos` (5-line consequence of
   `eq_hats`!), `isCompact_subspace_extSeminorm` (from `PosDefOnΛ`), `isCompact_l1Ball_supp`,
   `isClosed_probSimplex`, and `isClosed_pair_le_costCb` (from `costCb_continuousOn_first`).
2. **Part 2**: `NodeEmbed` (embedding any subtree `t : SteinitzNode d inp` inside `root` with its
   exact stamp offset, `CtrlSite` lift, reply projection, incoming profile `q_in`, and `NodePlayCert`
   transfer), `NodeEmbed.root`, and `NodeEmbed.child`.
3. **Part 3**: `exists_consistent_sigma`, `consistent_bandR_witness` (extracting `(cInd, node, e)` at
   `ρ`'s exact `Feedback.posterior` for any fixed `μ`), and `consistent_largeBand_witness` (extracting
   `LargeBandDecomp` directly at `bandEntryEffExp β` and `ρ`'s exact `Feedback.posterior`, uniformly
   handling both `eff = raw` and coarse `h_star = .dyadic jStar < raw`!).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

/-! ### Part 1: Chapman–Kolmogorov Positivity, Compactness, and Closedness Helpers -/

lemma dyadicNode_injective (j : ℕ) : Function.Injective (dyadicNode j) := fun k₁ k₂ h => by
  unfold dyadicNode at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 := (div_left_inj' hpos.ne').mp h
  exact Fin.ext (by exact_mod_cast h1)

/-- Exact Chapman–Kolmogorov identity for periodic dyadic hat weights (`e₁ ≤ e₂`),
immediate from `eq_hats` applied to a single-node indicator! -/
theorem hatWeight_chapman_kolmogorov {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (τ : ℝ) (u : Fin (2 ^ e₁)) :
    ∑ k : Fin (2 ^ e₂), hatWeight e₂ τ k * hatWeight e₁ (dyadicNode e₂ k) u =
      hatWeight e₁ τ u := by
  let f : ℝ → ℝ := fun x => if x = dyadicNode e₁ u then 1 else 0
  have hI1 : ∀ x : ℝ, hatInterp (.dyadic e₁) f x = hatWeight e₁ x u := fun x => by
    change ∑ m : Fin (2 ^ e₁), hatWeight e₁ x m * (if dyadicNode e₁ m = dyadicNode e₁ u then (1 : ℝ) else 0) = _
    rw [Finset.sum_eq_single u]
    · simp
    · intro m _ hne
      have hnd : dyadicNode e₁ m ≠ dyadicNode e₁ u := fun h => hne (dyadicNode_injective e₁ h)
      simp [hnd]
    · intro hm; exact (hm (Finset.mem_univ u)).elim
  have hcomp := eq_hats (.dyadic e₂) (.dyadic e₁) f τ
  have hco : (DyadicScale.dyadic e₂).coarser (.dyadic e₁) = .dyadic e₁ := by
    simp [DyadicScale.coarser, min_eq_right hle]
  rw [hco, hI1 τ] at hcomp
  change (∑ k : Fin (2 ^ e₂), hatWeight e₂ τ k • hatInterp (.dyadic e₁) f (dyadicNode e₂ k)) =
    hatWeight e₁ τ u at hcomp
  simpa only [hI1, smul_eq_mul] using hcomp

/-- If `e₁ ≤ e₂`, `0 < hatWeight e₂ τ k`, and `0 < hatWeight e₁ (dyadicNode e₂ k) u`,
then `0 < hatWeight e₁ τ u`! -/
lemma hatWeight_pos_of_finer_pos {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) {τ : ℝ}
    {k : Fin (2 ^ e₂)} {u : Fin (2 ^ e₁)}
    (hk : 0 < hatWeight e₂ τ k) (hu : 0 < hatWeight e₁ (dyadicNode e₂ k) u) :
    0 < hatWeight e₁ τ u := by
  rw [← hatWeight_chapman_kolmogorov hle τ u]
  exact (mul_pos hk hu).trans_le (Finset.single_le_sum
    (f := fun k' : Fin (2 ^ e₂) => hatWeight e₂ τ k' * hatWeight e₁ (dyadicNode e₂ k') u)
    (fun k' _ => mul_nonneg (hatWeight_nonneg _ _ _) (hatWeight_nonneg _ _ _))
    (Finset.mem_univ k))

/-- Every finite-dimensional subspace `H` of `Fin m → ℝ` is closed. -/
lemma isClosed_submodule_fin {m : ℕ} (H : Submodule ℝ (Fin m → ℝ)) :
    IsClosed (H : Set (Fin m → ℝ)) :=
  Submodule.closed_of_finiteDimensional H

/-- On any subspace `H` where `PosDefOnΛ E H` holds, the `extSeminorm E` ball `{x ∈ H | ‖x‖_Λ ≤ B}`
is compact! -/
theorem isCompact_subspace_extSeminorm {d m : ℕ} {E : ExtSpace d m}
    {H : Submodule ℝ (Fin m → ℝ)} (hPos : PosDefOnΛ E H) (B : ℝ) :
    IsCompact { x : Fin m → ℝ | x ∈ H ∧ extSeminorm E x ≤ B } := by
  have hS_props := extSeminorm_props E
  have hclosed : IsClosed { x : Fin m → ℝ | x ∈ H ∧ extSeminorm E x ≤ B } :=
    (isClosed_submodule_fin H).inter (isClosed_le hS_props.2.2.2.2.2 continuous_const)
  let Sph : Set (Fin m → ℝ) := (H : Set (Fin m → ℝ)) ∩ Metric.sphere (0 : Fin m → ℝ) 1
  have hSph_comp : IsCompact Sph :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).inter_left (isClosed_submodule_fin H)
  by_cases hne : Sph.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hSph_comp.exists_isMinOn hne hS_props.2.2.2.2.2.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀.2
      rw [h0, norm_zero] at h1; norm_num at h1
    have hc₀_pos : 0 < extSeminorm E x₀ := by
      unfold extSeminorm
      exact Real.sqrt_pos.mpr (hPos x₀ hx₀.1 hx₀_ne)
    have hsub : { x : Fin m → ℝ | x ∈ H ∧ extSeminorm E x ≤ B } ⊆
        Metric.closedBall (0 : Fin m → ℝ) (max 0 (B / extSeminorm E x₀)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hx0 : x = 0
      · rw [hx0, norm_zero]; exact le_max_left _ _
      · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : Fin m → ℝ := ‖x‖⁻¹ • x
        have hu_mem : u ∈ Sph := by
          refine ⟨H.smul_mem _ hx.1, ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
        have h1 : extSeminorm E x₀ ≤ extSeminorm E u := hmin hu_mem
        have h2 : extSeminorm E u = ‖x‖⁻¹ * extSeminorm E x := by
          dsimp only [u]; rw [hS_props.2.2.2.1, abs_of_pos (inv_pos.mpr hnx_pos)]
        rw [h2] at h1
        have h3 : ‖x‖ * extSeminorm E x₀ ≤ extSeminorm E x := by
          have := mul_le_mul_of_nonneg_left h1 hnx_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hnx_pos.ne', one_mul] at this
        have h4 : ‖x‖ ≤ B / extSeminorm E x₀ := (le_div_iff₀ hc₀_pos).mpr (h3.trans hx.2)
        exact h4.trans (le_max_right _ _)
    exact (isCompact_closedBall (0 : Fin m → ℝ) (max 0 (B / extSeminorm E x₀))).of_isClosed_subset hclosed hsub
  · have hsub : { x : Fin m → ℝ | x ∈ H ∧ extSeminorm E x ≤ B } ⊆ Metric.closedBall (0 : Fin m → ℝ) 0 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hpos
      have hnx_pos : 0 < ‖x‖ := lt_of_not_ge hpos
      refine hne ⟨‖x‖⁻¹ • x, H.smul_mem _ hx.1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
    exact (isCompact_closedBall (0 : Fin m → ℝ) 0).of_isClosed_subset hclosed hsub

/-- The supported `ℓ¹` ball `{ c : Fin n → ℝ | (∀ j ∉ S, c j = 0) ∧ ∑_{j ∈ S} |c j| ≤ B }` is compact! -/
theorem isCompact_l1Ball_supp {n : ℕ} (S : Finset (Fin n)) (B : ℝ) :
    IsCompact { c : Fin n → ℝ | (∀ j, j ∉ S → c j = 0) ∧ ∑ j ∈ S, |c j| ≤ B } := by
  have h1 : IsClosed { c : Fin n → ℝ | ∀ j, j ∉ S → c j = 0 } := by
    have : { c : Fin n → ℝ | ∀ j, j ∉ S → c j = 0 } =
        ⋂ j : Fin n, ⋂ (_ : j ∉ S), { c : Fin n → ℝ | c j = 0 } := by ext; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const
  have h2 : IsClosed { c : Fin n → ℝ | ∑ j ∈ S, |c j| ≤ B } :=
    isClosed_le (continuous_finsetSum S fun j _ => continuous_abs.comp (continuous_apply j)) continuous_const
  have hsub : { c : Fin n → ℝ | (∀ j, j ∉ S → c j = 0) ∧ ∑ j ∈ S, |c j| ≤ B } ⊆
      Metric.closedBall (0 : Fin n → ℝ) (max 0 B) := by
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 B)]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j ∈ S
    · exact ((Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) hj).trans hc.2).trans (le_max_right 0 B)
    · rw [hc.1 j hj, abs_zero]; exact le_max_left 0 B
  exact (isCompact_closedBall (0 : Fin n → ℝ) (max 0 B)).of_isClosed_subset (h1.inter h2) hsub

/-- Closedness of the pairing-vs-`costCb` constraint over `(ν_table, w)` when `J` is finite! -/
lemma isClosed_pair_le_costCb {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m) (b : ℝ)
    (H K : Submodule ℝ (Fin m → ℝ)) (μ : Fin d × Bool → ℝ) (C : ℝ)
    {J W : Type} [Fintype J] [TopologicalSpace W]
    (nodeOf : W → J) (hnode_cont : ∀ j : J, IsClosed { w : W | nodeOf w = j })
    (vecOf : W → Fin m → ℝ) (hvec_cont : Continuous vecOf) :
    IsClosed { p : (J → Fin d × Bool → ℝ) × W |
      (∀ j, IsProbVec (p.1 j)) ∧
      |dotProduct (lawMean μ - lawMean (p.1 (nodeOf p.2))) (E.V.mulVec (vecOf p.2))| ≤
        C * costCb E b H K (p.1 (nodeOf p.2)) μ } := by
  have hlawMean_cont : Continuous (fun ν : Fin d × Bool → ℝ => lawMean ν) :=
    continuous_pi fun i => (continuous_apply (i, true)).sub (continuous_apply (i, false))
  have hV_cont : Continuous (fun e : Fin m → ℝ => E.V.mulVec e) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)
  have hdot_cont : ∀ j : J, Continuous (fun p : (J → Fin d × Bool → ℝ) × W =>
      |dotProduct (lawMean μ - lawMean (p.1 j)) (E.V.mulVec (vecOf p.2))|) := fun j => by
    refine continuous_abs.comp (continuous_finsetSum Finset.univ fun i _ => ?_)
    have h1 : Continuous (fun p : (J → Fin d × Bool → ℝ) × W => (lawMean μ - lawMean (p.1 j)) i) :=
      (continuous_apply i).comp (continuous_const.sub (hlawMean_cont.comp ((continuous_apply j).comp continuous_fst)))
    have h2 : Continuous (fun p : (J → Fin d × Bool → ℝ) × W => E.V.mulVec (vecOf p.2) i) :=
      (continuous_apply i).comp (hV_cont.comp (hvec_cont.comp continuous_snd))
    exact h1.mul h2
  have hprob_closed : IsClosed { p : (J → Fin d × Bool → ℝ) × W | ∀ j, IsProbVec (p.1 j) } := by
    have : { p : (J → Fin d × Bool → ℝ) × W | ∀ j, IsProbVec (p.1 j) } =
        ⋂ j : J, { p : (J → Fin d × Bool → ℝ) × W | p.1 j ∈ ProbSimplex (Fin d × Bool) } := by
      ext p; simp [ProbSimplex]
    rw [this]
    exact isClosed_iInter fun j => (isClosed_probSimplex (Fin d × Bool)).preimage ((continuous_apply j).comp continuous_fst)
  have hunion : { p : (J → Fin d × Bool → ℝ) × W |
      (∀ j, IsProbVec (p.1 j)) ∧
      |dotProduct (lawMean μ - lawMean (p.1 (nodeOf p.2))) (E.V.mulVec (vecOf p.2))| ≤
        C * costCb E b H K (p.1 (nodeOf p.2)) μ } =
      ⋃ j : J, { p : (J → Fin d × Bool → ℝ) × W |
        (∀ j', IsProbVec (p.1 j')) ∧ nodeOf p.2 = j ∧
        |dotProduct (lawMean μ - lawMean (p.1 j)) (E.V.mulVec (vecOf p.2))| ≤
          C * costCb E b H K (p.1 j) μ } := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp; exact ⟨nodeOf p.2, hp.1, rfl, hp.2⟩
    · rintro ⟨j, h1, rfl, h2⟩; exact ⟨h1, h2⟩
  rw [hunion]
  refine isClosed_iUnion_of_finite fun j => ?_
  let S_j : Set ((J → Fin d × Bool → ℝ) × W) :=
    { p | (∀ j', IsProbVec (p.1 j')) ∧ nodeOf p.2 = j }
  have hSj_closed : IsClosed S_j := hprob_closed.inter ((hnode_cont j).preimage continuous_snd)
  have hcost_contOn : ContinuousOn (fun p : (J → Fin d × Bool → ℝ) × W =>
      C * costCb E b H K (p.1 j) μ) S_j :=
    continuousOn_const.mul ((costCb_continuousOn_first hd E b H K μ).comp
      ((continuous_apply j).comp continuous_fst).continuousOn (fun p hp => hp.1 j))
  have hle_closed : IsClosed { p ∈ S_j | |dotProduct (lawMean μ - lawMean (p.1 j)) (E.V.mulVec (vecOf p.2))| ≤
      C * costCb E b H K (p.1 j) μ } := by
    -- Closedness of `{p ∈ S_j | f p ≤ g p}` when `S_j` is closed, `f` continuous, `g` ContinuousOn `S_j`:
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    by_cases hpS : p ∈ S_j
    · have hlt : C * costCb E b H K (p.1 j) μ < |dotProduct (lawMean μ - lawMean (p.1 j)) (E.V.mulVec (vecOf p.2))| := by
        by_contra hle; exact hp ⟨hpS, not_lt.mp hle⟩
      have hdiff_cont : ContinuousWithinAt (fun q : (J → Fin d × Bool → ℝ) × W =>
          |dotProduct (lawMean μ - lawMean (q.1 j)) (E.V.mulVec (vecOf q.2))| -
            C * costCb E b H K (q.1 j) μ) S_j p :=
        (hdot_cont j).continuousAt.continuousWithinAt.sub (hcost_contOn p hpS)
      have hpos_ev : ∀ᶠ q in nhdsWithin p S_j,
          0 < |dotProduct (lawMean μ - lawMean (q.1 j)) (E.V.mulVec (vecOf q.2))| -
            C * costCb E b H K (q.1 j) μ :=
        hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
      rw [eventually_nhdsWithin_iff] at hpos_ev
      filter_upwards [hpos_ev] with q hq hqmem
      exact (not_lt.mpr hqmem.2) (sub_pos.mp (hq hqmem.1))
    · filter_upwards [hSj_closed.isOpen_compl.mem_nhds hpS] with q hq hqmem
      exact hq hqmem.1
  convert hle_closed using 1
  ext p; simp [S_j, and_assoc]

/-! ### Part 2: Subtree Embeddings `SubtreeEmbed` Inside `root` -/

/-- Embedding of any subtree `t : SteinitzNode d inp` inside a root `SteinitzNode d rootInp`,
carrying its exact stamp offset, `CtrlSite` injection, reply projection, incoming profile `q_in`,
auxiliary row family `a_aux`, and `NodePlayCert` preservation! -/
structure SubtreeEmbed {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀)
    {inp : NodeInput d} (t : SteinitzNode d inp) where
  off : ℕ
  liftSite : CtrlSite t → CtrlSite (.mk rootCore rootChildren)
  hcell : ∀ s, (liftSite s).cell = s.cell
  hexp : ∀ s, (liftSite s).exp = s.exp
  hstamp : ∀ s, (liftSite s).stamp 0 = s.stamp off
  extract : NodeReply A (.mk rootCore rootChildren) → NodeReply A t
  hmask_extract : ∀ (k : ℕ) (r₁ r₂ : NodeReply A (.mk rootCore rootChildren)),
    NodeReply.mask hA 0 k r₁ = NodeReply.mask hA 0 k r₂ →
    NodeReply.mask hA off k (extract r₁) = NodeReply.mask hA off k (extract r₂)
  q_in : NodeReply A (.mk rootCore rootChildren) → ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))
  hq_in_prefix : ∀ (r₁ r₂ : NodeReply A (.mk rootCore rootChildren)),
    NodeReply.mask hA 0 off r₁ = NodeReply.mask hA 0 off r₂ → q_in r₁ = q_in r₂
  a_aux : ℕ+ → Fin inp.n_v → ℝ
  ha_aux : ∀ p j, |a_aux p j| ≤ 1
  hcert : ∀ (σ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    (_hσ : IsProbVec σ)
    (a : (treeControls (core := rootCore) (children := rootChildren) A hA).Slots → ↥A),
    let b := treeControls (core := rootCore) (children := rootChildren) A hA
    let r := (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).play σ a
    NodePlayCert hAsub t (q_in r) ha_aux off r (NodeReply.mask hA 0)
      (fun s h m k => a (Sigma.mk (Sigma.mk (liftSite s) (h, (hexp s).symm ▸ m))
        (cast (congrArg (fun c : Feedback.Cell d => ↥c.supp) (hcell s).symm) k)))
      (fun s h u => Feedback.posterior ν₀ (fun ω => ω.2.2.2) σ (b.kernel (Sigma.mk (liftSite s) (h, (hexp s).symm ▸ u))))
      ν₀ (extract r)

/-- Canonical embedding of `root` into itself. -/
noncomputable def SubtreeEmbed.root {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) :
    SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren) where
  off := 0
  liftSite := id
  hcell := fun _ => rfl
  hexp := fun _ => rfl
  hstamp := fun _ => rfl
  extract := id
  hmask_extract := fun _ _ _ hm => hm
  q_in := fun _ => rootProfile rootInp.q rootInp.n_v
  hq_in_prefix := fun _ _ _ => rfl
  a_aux := rootAux rootInp.n_v
  ha_aux := rootAux_abs_le_one rootInp.n_v
  hcert := fun _ hσ a => treeRule_cert hd A hA hAsub ν₀ hν₀ hσ a

/-- Descend a `SubtreeEmbed` into recursive small-band child `β` (`hSmall`, `hBig`, `hRet`). -/
noncomputable def SubtreeEmbed.child {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (emb : SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) :
    let hSome := core.childInput_eq_some β hSmall hBig hRet
    SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (children β (core.mkChildInput β hSmall hBig hRet) hSome) :=
  let hSome := core.childInput_eq_some β hSmall hBig hRet
  let cinp := core.mkChildInput β hSmall hBig hRet
  { off := SteinitzNode.bandStartStamp core children emb.off β + 1
    liftSite := fun sub => emb.liftSite (.child β cinp hSome sub)
    hcell := fun sub => emb.hcell (.child β cinp hSome sub)
    hexp := fun sub => emb.hexp (.child β cinp hSome sub)
    hstamp := fun sub => emb.hstamp (.child β cinp hSome sub)
    extract := fun r => (emb.extract r).childOf β hSome
    hmask_extract := fun k r₁ r₂ hm => mask_childOf_eq β hSome (emb.hmask_extract k r₁ r₂ hm)
    q_in := fun r => smallClipQPrime hAsub (emb.q_in r) emb.ha_aux (emb.extract r) β hSmall hBig
    hq_in_prefix := fun r₁ r₂ hm => by
      have hoff_le : emb.off ≤ SteinitzNode.bandStartStamp core children emb.off β + 1 := by
        have := off_le_bandStartStamp core children emb.off β; omega
      have hq_eq : emb.q_in r₁ = emb.q_in r₂ :=
        emb.hq_in_prefix r₁ r₂ (NodeReply.mask_refine hA hoff_le hm)
      have hentry : BandEntryEq β (emb.extract r₁) (emb.extract r₂) :=
        bandEntryEq_of_mask_eq (Nat.lt_succ_self _) (emb.hmask_extract _ r₁ r₂ hm)
      rw [hq_eq]
      exact smallClipQPrime_eq_of_bandEntryEq hAsub (emb.q_in r₂) emb.ha_aux hSmall hBig hentry
    a_aux := childAux core emb.a_aux β hSmall hBig hRet
    ha_aux := childAux_abs_le_one core emb.ha_aux β hSmall hBig hRet
    hcert := fun σ hσ a => (emb.hcert σ hσ a).2.1 β hSmall hBig hRet }

/-! ### Part 3: Consistency & Shared Limit Witnesses at `ρ`'s Exact `Feedback.posterior` -/

/-- For any consistent law `ρ` and any positive-probability atom `ω`, there exists at least one
`σ ∈ ProbSimplex _` reproducing `ω.2.1 = g.play σ ω.1`! -/
lemma exists_consistent_sigma {d n : ℕ} {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    {A : Finset ℝ} {g : Feedback.Rule d n I R A}
    {ρ : Feedback.Test d n I R A → ℝ} (hs : g.Consistent ρ)
    {ω : Feedback.Test d n I R A} (hp : 0 < ρ ω) :
    ∃ σ ∈ ProbSimplex (Feedback.Test d n I R A), g.play σ ω.1 = ω.2.1 := by
  have hmem := hs ω hp
  by_contra hemp
  push Not at hemp
  have hset : { σ ∈ ProbSimplex (Feedback.Test d n I R A) | g.play σ ω.1 = ω.2.1 } = ∅ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; exact hemp σ h1 h2
  rw [hset, closure_empty] at hmem
  exact hmem

/-- **Master Witness 1 (`consistent_bandR_witness`)**:
for ANY consistent law `ρ`, ANY `ω` with `0 < ρ ω`, ANY embedded node `emb` and band `β`, ANY
evaluation point `x ∈ [0, 1]` whose eligible `≥ 1/3` effective entry nodes all have positive
`hatWeight` at `treeTime ω.2.1 ω.2.2.1`, and ANY fixed probability law `μ`:
there exist `(cInd, node, e)` satisfying the exact `bandR` single-prior decomposition at `ρ`'s exact
`Feedback.posterior` law `ν_ρ node`! -/
theorem consistent_bandR_witness {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (emb : SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ (.mk core children))
    (β : Fin core.D.numBands)
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    {ω : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A}
    (hω : 0 < ρ ω)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpos_nodes : ∀ u : Fin (2 ^ core.bandEntryEffExp β),
      (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x u →
      0 < hatWeight (core.bandEntryEffExp β) (treeTime ω.2.1 ω.2.2.1) u)
    {μ : Fin d × Bool → ℝ} (hμ : IsProbVec μ) :
    let b := treeControls (core := rootCore) (children := rootChildren) A hA
    let H_g := augSubspace inp.K (coordSubspace (bandSuppG core.D β))
    let H_f := augSubspace inp.K (coordSubspace (bandSuppF core.D β))
    let sStart := SteinitzNode.bandStartStamp core children emb.off β
    let h_entry := NodeReply.mask hA 0 sStart ω.2.1
    let ν_ρ : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ := fun u =>
      Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
        (b.kernel (Sigma.mk (emb.liftSite (.start β)) (h_entry, (emb.hexp (.start β)).symm ▸ u)))
    ∃ (cInd : Fin inp.n_v → ℝ) (node : Fin (2 ^ core.bandEntryEffExp β))
      (e : Fin (inp.m + core.data.k) → ℝ),
      (∀ j, j ∉ core.bandCols β → cInd j = 0) ∧
      (∑ j ∈ core.bandCols β, |cInd j| ≤ C_fill_l1) ∧
      (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x node ∧
      e ∈ H_f ∧
      augJoin 0 (bandR hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x) -
        ((∑ j ∈ core.bandCols β, cInd j • core.vHat j) + e) ∈ H_g ∧
      extSeminorm core.Ehat e ≤ bandT inp.q ∧
      |dotProduct (lawMean μ - lawMean (ν_ρ node)) (core.Ehat.V.mulVec e)| ≤
        (2 * C_prior_final ^ (1 + logStar (2 + 2 * inp.q)) / Real.sqrt (d : ℝ)) *
          costCb core.Ehat (classB core.l) H_f H_g (ν_ρ node) μ := by
  classical
  intro b H_g H_f sStart h_entry ν_ρ
  let g := treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀
  let J := { u : Fin (2 ^ core.bandEntryEffExp β) // (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x u }
  have hPosF : PosDefOnΛ core.Ehat H_f := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  let W_c := { c : Fin inp.n_v → ℝ | (∀ j, j ∉ core.bandCols β → c j = 0) ∧ ∑ j ∈ core.bandCols β, |c j| ≤ C_fill_l1 }
  let W_e := { e : Fin (inp.m + core.data.k) → ℝ | e ∈ H_f ∧ extSeminorm core.Ehat e ≤ bandT inp.q }
  have hcomp_c : IsCompact W_c := isCompact_l1Ball_supp (core.bandCols β) C_fill_l1
  have hcomp_e : IsCompact W_e := isCompact_subspace_extSeminorm hPosF (bandT inp.q)
  have : CompactSpace ↥W_c := isCompact_iff_compactSpace.mp hcomp_c
  have : CompactSpace ↥W_e := isCompact_iff_compactSpace.mp hcomp_e
  let W := ↥W_c × J × ↥W_e
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  have : CompactSpace J := Finite.compactSpace
  let L : J → Feedback.Test d rootInp.n_v b.Slots (NodeReply A (.mk rootCore rootChildren)) A → ℝ := fun j =>
    b.kernel (Sigma.mk (emb.liftSite (.start β)) (h_entry, (emb.hexp (.start β)).symm ▸ j.1))
  have hL_nn : ∀ j u, 0 ≤ L j u := fun j u => b.nonneg u.2.1 u.2.2.1 _
  have hL_pos : ∀ j : J, ∃ u, 0 < ρ u ∧ 0 < L j u := fun j => by
    refine ⟨ω, hω, ?_⟩
    dsimp only [L, Feedback.Controls.kernel, b, treeControls]
    have hst : (emb.liftSite (.start β)).stamp 0 = sStart := emb.hstamp (.start β)
    rw [hst, ite_eq_left rfl]
    have hcast_hw : ∀ (e1 e2 : ℕ) (he : e1 = e2) (t : ℝ) (u : Fin (2 ^ e2)),
        hatWeight e1 t (he.symm ▸ u) = hatWeight e2 t u := fun e1 e2 he t u => by subst he; rfl
    rw [hcast_hw _ _ (emb.hexp (.start β)) _ j.1]
    exact hpos_nodes j.1 j.2
  let target : Fin (inp.m + core.data.k) → ℝ :=
    augJoin (0 : Fin inp.m → ℝ) (bandR hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x)
  let C_pair := 2 * C_prior_final ^ (1 + logStar (2 + 2 * inp.q)) / Real.sqrt (d : ℝ)
  let C_mod : Set ((J → Fin d × Bool → ℝ) × W) :=
    { p | target - ((∑ j ∈ core.bandCols β, p.2.1.1 j • core.vHat j) + p.2.2.2.1) ∈ H_g }
  have hC_mod_closed : IsClosed C_mod := by
    have hcont : Continuous (fun p : (J → Fin d × Bool → ℝ) × W =>
        target - ((∑ j ∈ core.bandCols β, p.2.1.1 j • core.vHat j) + p.2.2.2.1)) :=
      continuous_const.sub ((continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul continuous_const).add
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (isClosed_submodule_fin H_g).preimage hcont
  have hC_pair_closed : IsClosed { p : (J → Fin d × Bool → ℝ) × W |
      (∀ j, IsProbVec (p.1 j)) ∧
      |dotProduct (lawMean μ - lawMean (p.1 p.2.2.1)) (core.Ehat.V.mulVec p.2.2.2.1)| ≤
        C_pair * costCb core.Ehat (classB core.l) H_f H_g (p.1 p.2.2.1) μ } :=
    isClosed_pair_le_costCb hd core.Ehat (classB core.l) H_f H_g μ C_pair
      (fun w : W => w.2.1)
      (fun j => isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      (fun w : W => w.2.2.1)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  let C : Set ((J → Fin d × Bool → ℝ) × W) := C_mod ∩
    { p | (∀ j, IsProbVec (p.1 j)) ∧
      |dotProduct (lawMean μ - lawMean (p.1 p.2.2.1)) (core.Ehat.V.mulVec p.2.2.2.1)| ≤
        C_pair * costCb core.Ehat (classB core.l) H_f H_g (p.1 p.2.2.1) μ }
  have hC_closed : IsClosed C := hC_mod_closed.inter hC_pair_closed
  have hpass : ∀ σ ∈ ProbSimplex _, g.play σ ω.1 = ω.2.1 →
      ∃ w : W, ((fun j => Feedback.posterior ν₀ (fun u => u.2.2.2) σ (L j)), w) ∈ C := by
    intro σ hσ hplay
    have hcert := (emb.hcert σ hσ ω.1).1 β
    have hdecomp := (hcert.hbandR_decomp x hx0 hx1).2.2
    rw [hplay] at hdecomp
    obtain ⟨cInd, node, hc_supp, hc_l1, hwt, hmu⟩ := hdecomp
    obtain ⟨e, he_Hf, he_mod, he_sem, he_pair⟩ := hmu hμ
    refine ⟨(⟨cInd, hc_supp, hc_l1⟩, ⟨node, hwt⟩, ⟨e, he_Hf, he_sem⟩), he_mod,
      fun j => Feedback.posterior_prob hν₀ _ hσ (hL_nn j), he_pair⟩
  obtain ⟨⟨⟨cInd, hc_supp, hc_l1⟩, ⟨node, hwt⟩, ⟨e, he_Hf, he_sem⟩⟩, hmod, _, hpair⟩ :=
    g.shared_witness hρ hs hω ν₀ L hL_nn hL_pos C hC_closed hpass
  exact ⟨cInd, node, e, hc_supp, hc_l1, hwt, he_Hf, hmod, he_sem, hpair⟩

/-- **Master Witness 2 (`consistent_largeBand_witness`)**:
for ANY consistent law `ρ`, ANY `ω` with `0 < ρ ω`, ANY embedded node `emb`, ANY large band `β`,
and ANY evaluation point `x ∈ [0, 1]` at scale `core.bandExitScale β`:
returns `LargeBandDecomp` directly at **`core.bandEntryEffExp β`** and `ρ`'s exact `Feedback.posterior`
`ν_ρ` (holding for ALL `μ : IsProbVec μ`), uniformly handling both `eff = raw` and `jStar < raw`! -/
theorem consistent_largeBand_witness {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (emb : SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    {ω : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A}
    (hω : 0 < ρ ω)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx_scale :
      match core.bandExitScale β with
      | .zero => x = treeTime ω.2.1 ω.2.2.1
      | .dyadic j_exit =>
          ∃ k : Fin (2 ^ j_exit), x = dyadicNode j_exit k ∧ 0 < hatWeight j_exit (treeTime ω.2.1 ω.2.2.1) k) :
    let b := treeControls (core := rootCore) (children := rootChildren) A hA
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let sStart := SteinitzNode.bandStartStamp core children emb.off β
    let h_entry := NodeReply.mask hA 0 sStart ω.2.1
    let ν_ρ : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ := fun u =>
      Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
        (b.kernel (Sigma.mk (emb.liftSite (.start β)) (h_entry, (emb.hexp (.start β)).symm ▸ u)))
    Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q (core.bandEntryEffExp β) ν_ρ
      (core.bandCols β) core.vHat x
      (augJoin 0 (bandEta0 hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x))) := by
  classical
  intro b H_a H_e sStart h_entry ν_ρ
  let g := treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀
  -- First show that every eligible `eff` node `u` with `1/3 ≤ hatWeight eff x u` has `0 < hatWeight eff (treeTime ω) u`:
  have hpos_eff : ∀ u : Fin (2 ^ core.bandEntryEffExp β),
      (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x u →
      0 < hatWeight (core.bandEntryEffExp β) (treeTime ω.2.1 ω.2.2.1) u := by
    intro u hu
    cases hsc : core.bandExitScale β with
    | zero =>
        rw [hsc] at hx_scale; rw [← hx_scale]; linarith only [hu]
    | dyadic j_exit =>
        rw [hsc] at hx_scale
        obtain ⟨k, rfl, hk⟩ := hx_scale
        have hle : core.bandEntryEffExp β ≤ j_exit := by
          unfold NodeCore.bandExitScale at hsc
          cases hnxt : (core.D.bands β).nextStart with
          | none =>
              rw [hnxt] at hsc; dsimp only at hsc
              unfold NodeCore.bandEntryEffExp effScaleExp; rw [hsc]; exact min_le_left _ _
          | some e =>
              rw [hnxt] at hsc; dsimp only at hsc
              have hmono : core.bandEntryRawExp β ≤ bandMeshExpH inp.q e := by
                unfold NodeCore.bandEntryRawExp bandMeshExpH
                have hstep : (core.D.bands β).winStart ≤ e := by
                  rw [core.D.nextStart_eq β] at hnxt
                  split_ifs at hnxt with hlt'
                  injection hnxt with he; subst he
                  have h1 := (core.D.winStart_step β hlt').1
                  have hW0 : (0 : ℤ) ≤ (bandW inp.q : ℤ) := Nat.cast_nonneg _
                  omega
                have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
                exact Int.toNat_le_toNat (max_le_max_left 0 (mul_le_mul_of_nonneg_right (by omega) hL8))
              have hco := effScaleExp_spec inp.h_star (bandMeshExpH inp.q e)
              rw [hsc] at hco
              injection hco with hjEq
              rw [hjEq]; exact effScaleExp_mono inp.h_star hmono
        exact hatWeight_pos_of_finer_pos hle hk (by linarith only [hu])
  -- Helper: convert any `LargeBandDecomp` at `(e_raw, liftBandPrior ... ν_eff ν₀)` into one at `(e_eff, ν_eff)`!
  have hconv_decomp : ∀ (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ),
      LargeBandDecomp core.Ehat H_a H_e inp.q (core.bandEntryRawExp β)
        (liftBandPrior core β ν_eff ν₀) (core.bandCols β) core.vHat x
        (augJoin 0 (bandEta0 hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x)) →
      Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q (core.bandEntryEffExp β)
        ν_eff (core.bandCols β) core.vHat x
        (augJoin 0 (bandEta0 hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x))) := by
    intro ν_eff D0
    have hhw_cast : ∀ (e₁ e₂ : ℕ) (h : e₁ = e₂) (y : ℝ) (n : Fin (2 ^ e₂)),
        hatWeight e₁ y ⟨n.1, h.symm ▸ n.2⟩ = hatWeight e₂ y n := by
      rintro e₁ _ rfl y n; rfl
    by_cases hEq : core.bandEntryEffExp β = core.bandEntryRawExp β
    · exact ⟨{
        terms := fun r =>
          let tr := D0.terms r
          let u : Fin (2 ^ core.bandEntryEffExp β) := ⟨tr.node.1, hEq.symm ▸ tr.node.2⟩
          { node := u
            weight_ge := by
              rw [hhw_cast _ _ hEq x tr.node]; exact tr.weight_ge
            vec := tr.vec
            mem_H := tr.mem_H
            seminorm_le := tr.seminorm_le
            pair_le := fun {μ} hμ => by
              have hνeq := liftBandPrior_eq_of_eff_eq core β hEq ν_eff ν₀ tr.node
              rw [← hνeq]; exact tr.pair_le hμ }
        indCoeff := D0.indCoeff
        indCoeff_supp := D0.indCoeff_supp
        indCoeff_l1 := D0.indCoeff_l1
        mod_He := D0.mod_He }⟩
    · -- `eff < raw`, which forces `inp.h_star = .dyadic jStar` with `jStar < raw`!
      cases hStar : inp.h_star with
      | zero =>
          exfalso; apply hEq; unfold NodeCore.bandEntryEffExp effScaleExp; rw [hStar]
      | dyadic jStar =>
          have hlt : jStar < core.bandEntryRawExp β := by
            by_contra hge; push Not at hge
            apply hEq; unfold NodeCore.bandEntryEffExp effScaleExp; rw [hStar]; exact min_eq_right hge
          have hExit := bandExitScale_eq_entryEff_of_star_lt core β hStar hlt
          rw [hExit] at hx_scale
          obtain ⟨u, hxu, _⟩ := hx_scale
          exact ⟨{
            terms := fun r =>
              let tr := D0.terms r
              have hwt_raw : (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryRawExp β)
                  (dyadicNode (core.bandEntryEffExp β) u) tr.node := hxu ▸ tr.weight_ge
              have hcoarse := liftBandPrior_at_coarse_node core β hStar hlt ν_eff ν₀ u tr.node hwt_raw
              { node := u
                weight_ge := by rw [hxu, hcoarse.2]; norm_num
                vec := tr.vec
                mem_H := tr.mem_H
                seminorm_le := tr.seminorm_le
                pair_le := fun {μ} hμ => by rw [← hcoarse.1]; exact tr.pair_le hμ }
            indCoeff := D0.indCoeff
            indCoeff_supp := D0.indCoeff_supp
            indCoeff_l1 := D0.indCoeff_l1
            mod_He := D0.mod_He }⟩
  -- Now run `Feedback.Rule.shared_witness` over compact space `W = W_ind × (Fin 8 → J × W_vec)`!
  let J := { u : Fin (2 ^ core.bandEntryEffExp β) // (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x u }
  have hPosA : PosDefOnΛ core.Ehat H_a := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  let W_ind := { c : Fin inp.n_v → ℝ | (∀ j, j ∉ core.bandCols β → c j = 0) ∧ ∑ j ∈ core.bandCols β, |c j| ≤ 20 }
  let W_vec := { v : Fin (inp.m + core.data.k) → ℝ | v ∈ H_a ∧ extSeminorm core.Ehat v ≤ 4 * C_local * Real.sqrt (inp.q : ℝ) }
  have : CompactSpace ↥W_ind := isCompact_iff_compactSpace.mp (isCompact_l1Ball_supp (core.bandCols β) 20)
  have : CompactSpace ↥W_vec := isCompact_iff_compactSpace.mp (isCompact_subspace_extSeminorm hPosA _)
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  have : CompactSpace J := Finite.compactSpace
  let W := ↥W_ind × (Fin 8 → J × ↥W_vec)
  let L : J → Feedback.Test d rootInp.n_v b.Slots (NodeReply A (.mk rootCore rootChildren)) A → ℝ := fun j =>
    b.kernel (Sigma.mk (emb.liftSite (.start β)) (h_entry, (emb.hexp (.start β)).symm ▸ j.1))
  have hL_nn : ∀ j u, 0 ≤ L j u := fun j u => b.nonneg u.2.1 u.2.2.1 _
  have hL_pos : ∀ j : J, ∃ u, 0 < ρ u ∧ 0 < L j u := fun j => by
    refine ⟨ω, hω, ?_⟩
    dsimp only [L, Feedback.Controls.kernel, b, treeControls]
    have hst : (emb.liftSite (.start β)).stamp 0 = sStart := emb.hstamp (.start β)
    rw [hst, ite_eq_left rfl]
    have hcast_hw : ∀ (e1 e2 : ℕ) (he : e1 = e2) (t : ℝ) (u : Fin (2 ^ e2)),
        hatWeight e1 t (he.symm ▸ u) = hatWeight e2 t u := fun e1 e2 he t u => by subst he; rfl
    rw [hcast_hw _ _ (emb.hexp (.start β)) _ j.1]
    exact hpos_eff j.1 j.2
  let target : Fin (inp.m + core.data.k) → ℝ :=
    augJoin (0 : Fin inp.m → ℝ) (bandEta0 hAsub (emb.q_in ω.2.1) emb.ha_aux (emb.extract ω.2.1) β x)
  let C_mod : Set ((J → Fin d × Bool → ℝ) × W) :=
    { p | target - ((∑ r : Fin 8, (p.2.2 r).2.1) + ∑ j ∈ core.bandCols β, p.2.1.1 j • core.vHat j) ∈ H_e }
  have hC_mod_closed : IsClosed C_mod := by
    have hcont : Continuous (fun p : (J → Fin d × Bool → ℝ) × W =>
        target - ((∑ r : Fin 8, (p.2.2 r).2.1) + ∑ j ∈ core.bandCols β, p.2.1.1 j • core.vHat j)) :=
      continuous_const.sub ((continuous_finsetSum Finset.univ fun r _ =>
        continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply r).comp (continuous_snd.comp continuous_snd)))).add
        (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul continuous_const))
    exact (isClosed_submodule_fin H_e).preimage hcont
  let C_pair_all : Set ((J → Fin d × Bool → ℝ) × W) :=
    ⋂ (r : Fin 8), ⋂ (μ : ↥(ProbSimplex (Fin d × Bool))),
      { p : (J → Fin d × Bool → ℝ) × W |
        (∀ j, IsProbVec (p.1 j)) ∧
        |dotProduct (lawMean μ.1 - lawMean (p.1 (p.2.2 r).1)) (core.Ehat.V.mulVec (p.2.2 r).2.1)| ≤
          (4 * C_local / Real.sqrt (d : ℝ)) * costCb core.Ehat 1 H_a H_e (p.1 (p.2.2 r).1) μ.1 }
  have hC_pair_closed : IsClosed C_pair_all :=
    isClosed_iInter fun r => isClosed_iInter fun μ =>
      isClosed_pair_le_costCb hd core.Ehat 1 H_a H_e μ.1 (4 * C_local / Real.sqrt (d : ℝ))
        (fun w : W => (w.2 r).1)
        (fun j => isClosed_eq (continuous_fst.comp ((continuous_apply r).comp continuous_snd)) continuous_const)
        (fun w : W => (w.2 r).2.1)
        (continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply r).comp continuous_snd)))
  let C : Set ((J → Fin d × Bool → ℝ) × W) := C_mod ∩ C_pair_all
  have hC_closed : IsClosed C := hC_mod_closed.inter hC_pair_closed
  have hpass : ∀ σ ∈ ProbSimplex _, g.play σ ω.1 = ω.2.1 →
      ∃ w : W, ((fun j => Feedback.posterior ν₀ (fun u => u.2.2.2) σ (L j)), w) ∈ C := by
    intro σ hσ hplay
    have hcert := (emb.hcert σ hσ ω.1).1 β
    obtain ⟨_, _, _, ⟨D_raw⟩⟩ := hcert.hlarge_decomp hLarge x hx0 hx1
    rw [hplay] at D_raw
    let ν_σ : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ := fun u =>
      Feedback.posterior ν₀ (fun u' => u'.2.2.2) σ
        (b.kernel (Sigma.mk (emb.liftSite (.start β)) (h_entry, (emb.hexp (.start β)).symm ▸ u)))
    obtain ⟨D_eff⟩ := hconv_decomp ν_σ D_raw
    refine ⟨(⟨D_eff.indCoeff, D_eff.indCoeff_supp, D_eff.indCoeff_l1⟩,
      fun r => (⟨(D_eff.terms r).node, (D_eff.terms r).weight_ge⟩,
        ⟨(D_eff.terms r).vec, (D_eff.terms r).mem_H, (D_eff.terms r).seminorm_le⟩)),
      D_eff.mod_He, ?_⟩
    rw [Set.mem_iInter]; intro r; rw [Set.mem_iInter]; intro μ
    refine ⟨fun j => Feedback.posterior_prob hν₀ _ hσ (hL_nn j), ?_⟩
    have hp := (D_eff.terms r).pair_le μ.2
    exact hp.trans_eq (by ring)
  obtain ⟨⟨⟨indCoeff, hsupp, hl1⟩, terms⟩, hmod, hpair_all⟩ :=
    g.shared_witness hρ hs hω ν₀ L hL_nn hL_pos C hC_closed hpass
  refine ⟨{
    terms := fun r =>
      { node := (terms r).1.1
        weight_ge := (terms r).1.2
        vec := (terms r).2.1
        mem_H := (terms r).2.2.1
        seminorm_le := (terms r).2.2.2
        pair_le := fun {μ} hμ => by
          have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hpair_all r) ⟨μ, hμ⟩
          exact h1.2.trans_eq (by ring) }
    indCoeff := indCoeff
    indCoeff_supp := hsupp
    indCoeff_l1 := hl1
    mod_He := hmod }⟩

end SharpSteinitz
