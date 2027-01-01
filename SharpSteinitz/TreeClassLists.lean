module

public import SharpSteinitz.TreeBounds

@[expose] public section

/-!
# Section 13–14 Per-Class Disjoint Lists (`perClass l 0..3`) (`TreeClassLists`)

Builds and bounds the four disjoint per-class `Comparisons d` lists for every class `l`:
1. **`perClass l 0` (`class_u0_list_bound`)**: clipping terms `bandU0` across all bands `β` of all
   `v ∈ feRoot.nodesInClass l`.
2. **`perClass l 1` (`class_dv_list_bound`)**: nonroot node residuals `nodeDv` across all nonroot
   `v ∈ feRoot.nodesInClass l`, plus parent-charged accounting `nonrootEntryCharge_sum_le` for the
   entry `dualNormK v.inp.E v.inp.H` terms.
3. **`perClass l 2` & `perClass l 3` (`class_bandR_parity_list_bound`)**: even (`par = 0`) and odd
   (`par = 1`) band interpolation differences `bandR` evaluated at `bandBdryScale β` (`P_β` for
   nonfinal `β`, `X_v` for final `β`), via `consistent_bandR_witness` + `costCb_le_of_le_one` +
   `eq_projection_single` + `hatChainProb_factor3_any`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

/-! ### Part 1: Class Helpers, Dyadic Positivity, Corridor Rank, & `nonrootEntryCharge` -/

lemma C_prior_final_ge_one : (1 : ℝ) ≤ C_prior_final := by
  unfold C_prior_final
  have h1 : (1 : ℝ) ≤ C_prior_base := by
    unfold C_prior_base
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (1 : ℝ) ≤ C_prior_step ^ (4 : ℕ) := one_le_pow₀ C_prior_step_ge_one
  exact one_le_mul_of_one_le_of_one_le h1 h2

lemma C_prior_final_pow_le_class {q l : ℕ} (hq_hi : q < 2 ^ (l + 1)) :
    C_prior_final ^ (1 + logStar (2 + 2 * q)) ≤
      C_prior_final * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
  have hge1 : (1 : ℝ) ≤ C_prior_final := C_prior_final_ge_one
  have hls : logStar (2 + 2 * q) ≤ 1 + logStar (2 + 2 ^ (l + 1)) := by
    by_cases hq0 : q = 0
    · subst hq0; simp [logStar_le_two]
    · have hgt2 : 2 < 2 + 2 * q := by omega
      rw [logStar_gt_two hgt2]
      have hclog : Nat.clog 2 (2 + 2 * q) ≤ l + 2 := by
        rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
        have h1 : 2 + 2 * q ≤ 2 * 2 ^ (l + 1) := by omega
        have h2 : 2 * 2 ^ (l + 1) = 2 ^ (l + 2) := by rw [pow_succ']; ring
        omega
      have hl_le : l + 2 ≤ 2 + 2 ^ (l + 1) := by
        have : l + 1 ≤ 2 ^ (l + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
        omega
      have hmono := logStar_mono (hclog.trans hl_le)
      omega
  calc C_prior_final ^ (1 + logStar (2 + 2 * q))
      ≤ C_prior_final ^ (1 + (1 + logStar (2 + 2 ^ (l + 1)))) :=
        pow_le_pow_right₀ hge1 (by omega)
    _ = C_prior_final * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
        rw [show 1 + (1 + logStar (2 + 2 ^ (l + 1))) = (1 + logStar (2 + 2 ^ (l + 1))) + 1 by omega,
          pow_succ']

/-- Exact dyadic positivity inheritance via `eq_hats`: for ANY `j₁ ≤ j₂`, if `hatWeight j₂ t k > 0`
and `hatWeight j₁ (dyadicNode j₂ k) u > 0`, then `hatWeight j₁ t u > 0`! -/
lemma hatWeight_pos_of_dyadic_pos {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {t : ℝ}
    {k : Fin (2 ^ j₂)} {u : Fin (2 ^ j₁)}
    (hk : 0 < hatWeight j₂ t k) (hu : 0 < hatWeight j₁ (dyadicNode j₂ k) u) :
    0 < hatWeight j₁ t u :=
  hatWeight_pos_of_finer_pos hle hk hu

lemma NodeCore.numBands_le_bandT_sq {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) :
    (core.D.numBands : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by
  have h1 := core.D.numBands_le
  have hB1 : (1 : ℝ) ≤ (bandB inp.q : ℝ) := by
    unfold bandB; have hL30 := bandL_ge_two_pow_30 inp.hq
    have : 1 ≤ bandL inp.q := by omega
    exact_mod_cast one_le_pow₀ this
  have hq_div : (inp.q : ℝ) / (bandB inp.q : ℝ) ≤ (inp.q : ℝ) :=
    div_le_self (by positivity) hB1
  have hdom := bandT_dominates_constants inp.hq
  have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
  have hqT : (inp.q : ℝ) ≤ bandT inp.q := (le_self_pow₀ hq1 (by omega : 4 ≠ 0)).trans hdom.2.2.1
  nlinarith only [h1, hq_div, hqT, hdom.2.1]

lemma NodeCore.bandEntryEffExp_le_bdryEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandEntryEffExp β ≤ core.bandBdryEffExp β :=
  (core.bandEntryEffExp_le_exitEffExp β hβ).trans (core.bandExitEffExp_le_bdryEffExp β hβ)

/-- Exact sum of corridor ranks `finrank (H_f β ⊓ H_g β⊥)` across all bands `β` equals `core.boundaryRank`! -/
lemma NodeCore.sum_corridor_finrank_eq_boundaryRank {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) :
    (∑ β : Fin core.D.numBands,
      (Module.finrank ℝ ↥(augSubspace inp.K (coordSubspace (bandSuppF core.D β)) ⊓
        euclidOrthComp (augSubspace inp.K (coordSubspace (bandSuppG core.D β)))) : ℝ)) =
    (core.boundaryRank : ℝ) := by
  classical
  unfold NodeCore.boundaryRank
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun β : Fin core.D.numBands => (core.D.bands β).nextStart.isSome)]
  have hnon : (∑ β ∈ Finset.univ.filter (fun β : Fin core.D.numBands => ¬ (core.D.bands β).nextStart.isSome),
      (Module.finrank ℝ ↥(augSubspace inp.K (coordSubspace (bandSuppF core.D β)) ⊓
        euclidOrthComp (augSubspace inp.K (coordSubspace (bandSuppG core.D β)))) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hnone : (core.D.bands β).nextStart = none := by
      have h := (Finset.mem_filter.mp hβ).2
      cases hns : (core.D.bands β).nextStart <;> simp [hns] at h ⊢
    have hFG : bandSuppF core.D β = bandSuppG core.D β := by unfold bandSuppF bandSuppG; rw [hnone]
    have hbot : augSubspace inp.K (coordSubspace (bandSuppF core.D β)) ⊓
        euclidOrthComp (augSubspace inp.K (coordSubspace (bandSuppG core.D β))) = ⊥ := by
      rw [hFG]
      ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hx, hxo⟩
        have hdot : dotProduct x x = 0 := hxo x hx
        have hsq : ∑ i, (x i) ^ 2 = 0 := by
          simpa only [dotProduct, sq] using hdot
        funext i
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp hsq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp h0
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    rw [hbot]; simp
  rw [hnon, add_zero]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hsome := (Finset.mem_filter.mp hβ).2
  cases hns : (core.D.bands β).nextStart with
  | none => simp [hns] at hsome
  | some e =>
      rw [band_corridor_rank_eq inp.hq inp.K core.D β hns]
      push_cast
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
      constructor
      · intro h; exact ⟨e, rfl, h.1, h.2⟩
      · rintro ⟨_, rfl, h1, h2⟩; exact ⟨h1, h2⟩

/-- Pairwise helper for `List.flatMap`. -/
lemma pairwise_flatMap {α β : Type*} {R : β → β → Prop} {xs : List α} {f : α → List β}
    (hinner : ∀ x ∈ xs, (f x).Pairwise R)
    (hcross : xs.Pairwise (fun x y => ∀ a ∈ f x, ∀ b ∈ f y, R a b)) :
    (xs.flatMap f).Pairwise R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.pairwise_cons] at hcross
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hinner x (List.mem_cons_self ..),
        ih (fun y hy => hinner y (List.mem_cons_of_mem _ hy)) hcross.2, ?_⟩
      intro a ha b hb
      obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
      exact hcross.1 y hy a ha b hby

/-- Every node in `fe.nodesInClass l` has exact class `v.core.l = l`! -/
lemma FullNodeEmbed.mem_nodesInClass_l_eq {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (l : ℕ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t)
      {v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀},
      v ∈ fe.nodesInClass l → v.core.l = l
  | inp, .mk core children, fe, v, hv => by
      classical
      unfold FullNodeEmbed.nodesInClass at hv
      by_cases hl : core.l = l
      · rw [ite_eq_left hl] at hv
        rw [List.mem_singleton.mp hv]; exact hl
      · rw [ite_eq_right hl] at hv
        obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp hv
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
        by_cases hS : (core.D.bands β).isLarge = false
        · by_cases hB' : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hR : 1 ≤ (core.smallSetup β hS hB').retIdx.card
            · simp only [dite_eq_left hS, dite_eq_left hB', dite_eq_left hR] at hvB
              exact FullNodeEmbed.mem_nodesInClass_l_eq l (fe.child β hS hB' hR) hvB
            · simp [hS, hB', hR] at hvB
          · simp [hS, hB'] at hvB
        · simp [hS] at hvB

/-- Entry `dualNormK v.inp.E v.inp.H` charge for a nonroot node (`0` at the root). -/
noncomputable def FullNodeEmbed.nonrootEntryCharge {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : ℝ :=
  if h : v.inp.isRoot = false then
    scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 v.fe.inStamp ω.2.1) (.dyadic v.fe.inExp)
      (dualNormK_sublinear (v.inp.hnonRoot_pd h))
  else 0

/-- Every nonroot child's `nonrootEntryCharge` is paid directly by its parent's `(bandT q)^5 * (B + J)`! -/
theorem FullNodeEmbed.nonrootEntryCharge_sum_le {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ) :
    ∀ {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
        (.mk core children))
      (L : ℕ), core.l < L →
      (∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v => FullNodeEmbed.nonrootEntryCharge ρ v).sum) ≤
        FullNodeEmbed.nonrootEntryCharge ρ ⟨inp, core, children, fe⟩ +
        ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v =>
          (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  classical
  have hsub_empty : ∀ (l : ℕ) {inp'' : NodeInput d} (t'' : SteinitzNode d inp'')
      (fe'' : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t''),
      t''.rootClass < l → fe''.nodesInClass l = [] := by
    intro l inp'' t''
    induction t'' with
    | @mk inp'' cc cch ih2 =>
        intro fe'' hlt
        change cc.l < l at hlt
        unfold FullNodeEmbed.nodesInClass
        rw [ite_eq_right (by omega : cc.l ≠ l), List.flatten_eq_nil_iff]
        intro B hB'
        obtain ⟨β', _, rfl⟩ := List.mem_map.mp hB'
        by_cases h1 : (cc.D.bands β').isLarge = false
        · by_cases h2 : IsLargeBandDim (∑ i ∈ (cc.D.bands β').groups, cc.data.r i)
          · by_cases h3 : 1 ≤ (cc.smallSetup β' h1 h2).retIdx.card
            · simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
              have hch_lt : (cch β' (cc.mkChildInput β' h1 h2 h3) (cc.childInput_eq_some β' h1 h2 h3)).rootClass < l := by
                cases hcc : cch β' (cc.mkChildInput β' h1 h2 h3) (cc.childInput_eq_some β' h1 h2 h3) with
                | mk cc2 _ => have := child_class_lt cc β' h1 h2 h3 cc2; change cc2.l < l; omega
              exact ih2 β' _ _ (fe''.child β' h1 h2 h3) hch_lt
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
  have hcls_decomp : ∀ (F : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ → ℝ)
      {inp' : NodeInput d} {cCore : NodeCore d inp'}
      {cCh : ∀ (β : Fin cCore.D.numBands) (cinp : NodeInput d),
        cCore.childInput β = some cinp → SteinitzNode d cinp}
      (fe' : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ (.mk cCore cCh))
      (L' : ℕ), cCore.l < L' →
      (∑ l ∈ Finset.range L', ((fe'.nodesInClass l).map F).sum) =
        F ⟨inp', cCore, cCh, fe'⟩ +
        ∑ β : Fin cCore.D.numBands,
          if hS : (cCore.D.bands β).isLarge = false then
            if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
              if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                ∑ l ∈ Finset.range L', (((fe'.child β hS hB hR).nodesInClass l).map F).sum
              else 0
            else 0
          else 0 := by
    intro F inp' cCore cCh fe' L' hL'
    have hself_mem : cCore.l ∈ Finset.range L' := Finset.mem_range.mpr hL'
    rw [← Finset.add_sum_erase _ _ hself_mem]
    have hself : ((fe'.nodesInClass cCore.l).map F).sum = F ⟨inp', cCore, cCh, fe'⟩ := by
      unfold FullNodeEmbed.nodesInClass; simp
    rw [hself]
    congr 1
    have hother : ∀ l ∈ (Finset.range L').erase cCore.l,
        ((fe'.nodesInClass l).map F).sum =
        ∑ β : Fin cCore.D.numBands,
          if hS : (cCore.D.bands β).isLarge = false then
            if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
              if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                (((fe'.child β hS hB hR).nodesInClass l).map F).sum
              else 0
            else 0
          else 0 := fun l hl => by
      have hne : cCore.l ≠ l := (Finset.mem_erase.mp hl).1.symm
      conv_lhs => unfold FullNodeEmbed.nodesInClass
      rw [ite_eq_right hne, List.map_flatten, List.sum_flatten, List.map_map, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun β _ => ?_
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hother, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs with hS hB hR
    · conv_rhs => rw [← Finset.add_sum_erase _ _ hself_mem]
      have hch_lt : (cCh β (cCore.mkChildInput β hS hB hR) (cCore.childInput_eq_some β hS hB hR)).rootClass < cCore.l := by
        cases hcc : cCh β (cCore.mkChildInput β hS hB hR) (cCore.childInput_eq_some β hS hB hR) with
        | mk cc2 _ => exact child_class_lt cCore β hS hB hR cc2
      rw [hsub_empty cCore.l _ (fe'.child β hS hB hR) hch_lt]; simp
    · simp
    · simp
    · simp
  let selfCharge : ∀ {inp' : NodeInput d} {t' : SteinitzNode d inp'},
      FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t' → ℝ :=
    fun {inp'} {t'} fe' => match t', fe' with
      | .mk cCore cCh, fe'' => FullNodeEmbed.nonrootEntryCharge ρ ⟨inp', cCore, cCh, fe''⟩
  have hrec : ∀ {inp' : NodeInput d} (t' : SteinitzNode d inp')
      (fe' : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t')
      (L' : ℕ), t'.rootClass < L' →
      (∑ l ∈ Finset.range L', ((fe'.nodesInClass l).map fun v => FullNodeEmbed.nonrootEntryCharge ρ v).sum) ≤
        selfCharge fe' +
        ∑ l ∈ Finset.range L', ((fe'.nodesInClass l).map fun v =>
          (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    intro inp' t'
    induction t' with
    | @mk inp' cCore cCh ih =>
        intro fe' L' hL'
        change cCore.l < L' at hL'
        rw [hcls_decomp (fun v => FullNodeEmbed.nonrootEntryCharge ρ v) fe' L' hL',
          hcls_decomp (fun v => (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) fe' L' hL']
        dsimp only
        have hch_le : ∀ β : Fin cCore.D.numBands,
            (if hS : (cCore.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                  ∑ l ∈ Finset.range L', (((fe'.child β hS hB hR).nodesInClass l).map
                    fun v => FullNodeEmbed.nonrootEntryCharge ρ v).sum
                else 0
              else 0
            else 0) ≤
            (bandT inp'.q) ^ (3 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe') +
            (if hS : (cCore.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                  ∑ l ∈ Finset.range L', (((fe'.child β hS hB hR).nodesInClass l).map
                    fun v => (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum
                else 0
              else 0
            else 0) := fun β => by
          have hT_nn : 0 ≤ bandT inp'.q := by linarith [(bandT_dominates_constants inp'.hq).1]
          have hBJ_nn : 0 ≤ nodeB ρ fe' + nodeJ ρ fe' := add_nonneg (nodeB_nonneg hρ fe') (nodeJ_nonneg hρ fe')
          by_cases hS : (cCore.D.bands β).isLarge = false
          · by_cases hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i)
            · by_cases hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
                have hSome := cCore.childInput_eq_some β hS hB hR
                have hch_lt : (cCh β (cCore.mkChildInput β hS hB hR) hSome).rootClass < L' := by
                  cases hcc : cCh β (cCore.mkChildInput β hS hB hR) hSome with
                  | mk cc2 _ => have := child_class_lt cCore β hS hB hR cc2; change cc2.l < L'; omega
                have hih := ih β _ hSome (fe'.child β hS hB hR) L' hch_lt
                have hgen : ∀ (ch : SteinitzNode d (cCore.mkChildInput β hS hB hR))
                    (fc : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ ch),
                    fc.inStamp = SteinitzNode.bandStartStamp cCore cCh fe'.emb.off β →
                    fc.inExp = cCore.bandEntryEffExp β →
                    (∑ l ∈ Finset.range L', ((fc.nodesInClass l).map fun v => FullNodeEmbed.nonrootEntryCharge ρ v).sum) ≤
                      selfCharge fc +
                      (∑ l ∈ Finset.range L', ((fc.nodesInClass l).map fun v =>
                        (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum) →
                    (∑ l ∈ Finset.range L', ((fc.nodesInClass l).map fun v => FullNodeEmbed.nonrootEntryCharge ρ v).sum) ≤
                      (bandT inp'.q) ^ (3 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe') +
                      (∑ l ∈ Finset.range L', ((fc.nodesInClass l).map fun v =>
                        (bandT v.inp.q) ^ (5 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum) := by
                  rintro ⟨cc2, cch2⟩ fc2 hfc2_st hfc2_e hih2
                  have hnr : (cCore.mkChildInput β hS hB hR).isRoot = false := rfl
                  have hPosA : PosDefOnΛ cCore.Ehat (augSubspace inp'.K (coordSubspace (bandSuppA cCore.D β))) := by
                    rw [cCore.hEhat_eq]
                    exact posDefOnΛ_aug inp'.E inp'.hPosDef _ cCore.S cCore.Ymat (bandAugWPen inp'.q) (bandAugWPen_pos inp'.hq)
                  have hst_le : SteinitzNode.bandStartStamp cCore cCh fe'.emb.off β ≤ fe'.outStamp := by
                    have h1 := bandAfterStamp_le_end cCore cCh fe'.emb.off β
                    unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
                    have := fe'.hoff_le_out; omega
                  have hsc_le : (DyadicScale.dyadic (cCore.bandEntryEffExp β)).le inp'.h_star := by
                    cases hst : inp'.h_star with
                    | zero => trivial
                    | dyadic jStar => change effScaleExp inp'.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
                  have h1 := dualNormK_aug_scaleExp_le hρ fe' (bandSuppA cCore.D β) hPosA
                    (SteinitzNode.bandStartStamp cCore cCh fe'.emb.off β) hst_le
                    (.dyadic (cCore.bandEntryEffExp β)) hsc_le
                  have h2 := start_bandProjNorm_le_nodeB hρ fe' β
                  have hbound := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (pow_nonneg hT_nn _))
                  have heq_ch : FullNodeEmbed.nonrootEntryCharge ρ ⟨cCore.mkChildInput β hS hB hR, cc2, cch2, fc2⟩ =
                      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
                        (fun ω => NodeReply.mask hA 0 (SteinitzNode.bandStartStamp cCore cCh fe'.emb.off β) ω.2.1)
                        (.dyadic (cCore.bandEntryEffExp β)) (dualNormK_sublinear hPosA) := by
                    unfold FullNodeEmbed.nonrootEntryCharge
                    rw [dite_eq_left hnr]
                    have hcast : ∀ (s1 s2 e1 e2 : ℕ), s1 = s2 → e1 = e2 →
                        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
                          (fun ω => NodeReply.mask hA 0 s1 ω.2.1) (.dyadic e1) (dualNormK_sublinear hPosA) =
                        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
                          (fun ω => NodeReply.mask hA 0 s2 ω.2.1) (.dyadic e2) (dualNormK_sublinear hPosA) := by
                      rintro _ _ _ _ rfl rfl; rfl
                    exact hcast _ _ _ _ hfc2_st hfc2_e
                  exact hih2.trans (add_le_add (heq_ch.le.trans hbound) le_rfl)
                exact hgen (cCh β (cCore.mkChildInput β hS hB hR) hSome) (fe'.child β hS hB hR) rfl rfl hih
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR, add_zero]
                exact mul_nonneg (pow_nonneg hT_nn _) hBJ_nn
            · simp only [dite_eq_left hS, dite_eq_right hB, add_zero]
              exact mul_nonneg (pow_nonneg hT_nn _) hBJ_nn
          · simp only [dite_eq_right hS, add_zero]
            exact mul_nonneg (pow_nonneg hT_nn _) hBJ_nn
        have hsum_ch := Finset.sum_le_sum (s := Finset.univ) fun β _ => hch_le β
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ch
        have hnb := cCore.numBands_le_bandT_sq
        have hT_nn : 0 ≤ bandT inp'.q := by linarith [(bandT_dominates_constants inp'.hq).1]
        have hBJ_nn : 0 ≤ nodeB ρ fe' + nodeJ ρ fe' := add_nonneg (nodeB_nonneg hρ fe') (nodeJ_nonneg hρ fe')
        have hprod : (cCore.D.numBands : ℝ) * ((bandT inp'.q) ^ (3 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe')) ≤
            (bandT inp'.q) ^ (5 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe') := by
          have h1 := mul_le_mul_of_nonneg_right hnb (mul_nonneg (pow_nonneg hT_nn 3) hBJ_nn)
          linarith only [h1, show (bandT inp'.q) ^ (2 : ℕ) * ((bandT inp'.q) ^ (3 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe')) =
            (bandT inp'.q) ^ (5 : ℕ) * (nodeB ρ fe' + nodeJ ρ fe') by ring]
        linarith only [hsum_ch, hprod]
  intro inp core children fe L hL
  exact hrec (.mk core children) fe L hL

/-! ### Part 2: `perClass l 0` — Clipping List (`class_u0_list_bound`) -/

/-- A node-band pair belonging to class `l`. -/
structure PackedClassBand {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) where
  node : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
  β : Fin node.core.D.numBands

noncomputable def PackedClassBand.exitStamp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (pb : PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : ℕ :=
  if hβ : pb.β.1 + 1 < pb.node.core.D.numBands then
    SteinitzNode.bandStartStamp pb.node.core pb.node.children pb.node.fe.emb.off ⟨pb.β.1 + 1, hβ⟩
  else pb.node.fe.outStamp

/-- Exit interval `[entry(v, β), exit(v, β)]` with prices `(Γ(H_a β), Γ(H_e β))` (for `perClass l 0`). -/
noncomputable def PackedClassBand.toExitInterval {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (pb : PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DisjointInterval d where
  sStamp := SteinitzNode.bandStartStamp pb.node.core pb.node.children pb.node.fe.emb.off pb.β
  sExp := pb.node.core.bandEntryEffExp pb.β
  sPrice := PriceFunc.ofExtSpace hd pb.node.core.Ehat
    (augSubspace pb.node.inp.K (coordSubspace (bandSuppA pb.node.core.D pb.β)))
  sPrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  eStamp := pb.exitStamp
  eScale := pb.node.core.bandExitScale pb.β
  ePrice := PriceFunc.ofExtSpace hd pb.node.core.Ehat
    (augSubspace pb.node.inp.K (coordSubspace (bandSuppE pb.node.core.D pb.β)))
  ePrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  hstamp := by
    unfold PackedClassBand.exitStamp
    split_ifs with hβ
    · exact bandStartStamp_mono _ _ _ (Nat.le_succ _)
    · have h1 := bandAfterStamp_le_end pb.node.core pb.node.children pb.node.fe.emb.off pb.β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
      have := pb.node.fe.hoff_le_out; omega
  hexp := by
    by_cases hβ : pb.β.1 + 1 < pb.node.core.D.numBands
    · rw [pb.node.core.bandExitScale_eq_dyadic pb.β hβ]
      exact pb.node.core.bandEntryEffExp_le_exitEffExp pb.β hβ
    · have hnxt : (pb.node.core.D.bands pb.β).nextStart = none := by
        rw [pb.node.core.D.nextStart_eq pb.β, dite_eq_right hβ]
      have hEq : pb.node.core.bandExitScale pb.β = pb.node.inp.h_star := by
        unfold NodeCore.bandExitScale; rw [hnxt]
      rw [hEq]
      cases hst : pb.node.inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          change effScaleExp pb.node.inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
  hprice := fun u hu => PriceFunc.ofExtSpace_mono_subspace hd pb.node.core.Ehat
    (augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions pb.node.inp.hq pb.node.core.D pb.β
      exact h.2.1.trans h.2.2.1))) hu
  hzero := fun hz u hu => by
    have hfin : ¬ pb.β.1 + 1 < pb.node.core.D.numBands := by
      intro hβ
      have hdy := pb.node.core.bandExitScale_eq_dyadic pb.β hβ
      change pb.node.core.bandExitScale pb.β = .zero at hz
      rw [hdy] at hz; cases hz
    have hnxt : (pb.node.core.D.bands pb.β).nextStart = none := by
      rw [pb.node.core.D.nextStart_eq pb.β, dite_eq_right hfin]
    have hpar_zero : pb.node.inp.h_star = .zero := by
      change pb.node.core.bandExitScale pb.β = .zero at hz
      unfold NodeCore.bandExitScale at hz; rw [hnxt] at hz; exact hz
    have hK_bot : pb.node.inp.K = ⊥ := (pb.node.fe.hzero_right hpar_zero).2
    have hE0 : bandSuppE pb.node.core.D pb.β = ∅ := by unfold bandSuppE; rw [hnxt]
    have hbot : augSubspace pb.node.inp.K (coordSubspace (bandSuppE pb.node.core.D pb.β)) = ⊥ := by
      rw [hK_bot, hE0]
      ext x; simp only [augSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot, Finset.notMem_empty,
        not_false_eq_true, forall_const]
      constructor
      · rintro ⟨hL, hR⟩
        rw [← augJoin_augLeft_augRight x, hL, show augRight x = 0 from funext hR]
        ext i; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) i
      · rintro rfl; exact ⟨funext fun _ => rfl, fun _ => rfl⟩
    change extGamma pb.node.core.Ehat _ u = 0
    rw [hbot]; exact extGamma_bot_eq_zero hd pb.node.core.Ehat hu

/-- **Master Bound 2 — Clipping List (`perClass l 0`, `class_u0_list_bound`)**:
bounds the sum of `bandU0` terms across ALL bands `β` of ALL nodes `v ∈ feRoot.nodesInClass l`! -/
theorem class_u0_list_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (feRoot : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren))
    (l : ℕ) :
    ∃ C_u0 : Comparisons d,
      |((feRoot.nodesInClass l).map fun v =>
        ∑ β : Fin v.core.D.numBands,
          ∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (v.core.Ehat.V.mulVec (hatInterp (v.core.bandExitScale β)
              (bandU0 hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β)
              (treeTime ω.2.1 ω.2.2.1)))).sum| ≤
      (2 * 10 ^ (30 : ℕ) * C_clip_l1) *
        ((classB l) ^ (-2 : ℤ) * (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) +
         classB l * C_u0.cost) / Real.sqrt (d : ℝ) +
      ((feRoot.nodesInClass l).map fun v =>
        (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  classical
  let ΩT := Feedback.Test d rootInp.n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let nodes := feRoot.nodesInClass l
  let pbs : List (PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :=
    nodes.flatMap fun v => (List.finRange v.core.D.numBands).map fun β => ⟨v, β⟩
  let items : List (DisjointInterval d) := pbs.map PackedClassBand.toExitInterval
  have hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) := by
    rw [List.pairwise_map]
    refine pairwise_flatMap (fun v _ => ?_) ((feRoot.nodesInClass_spec l).2.imp ?_)
    · rw [List.pairwise_map]
      have hfr : (List.finRange v.core.D.numBands).Pairwise (fun β₁ β₂ : Fin v.core.D.numBands => β₁.1 < β₂.1) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
      refine hfr.imp fun {β₁ β₂} hlt => ?_
      have hβ₁ : β₁.1 + 1 < v.core.D.numBands := by omega
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · dsimp only [PackedClassBand.toExitInterval, PackedClassBand.exitStamp]
        rw [dite_eq_left hβ₁]
        exact bandStartStamp_mono v.core v.children v.fe.emb.off (show (⟨β₁.1 + 1, hβ₁⟩ : Fin v.core.D.numBands).1 ≤ β₂.1 by dsimp only; omega)
      · dsimp only [PackedClassBand.toExitInterval]
        rw [v.core.bandExitScale_eq_dyadic β₁ hβ₁]
        change v.core.bandExitEffExp β₁ ≤ v.core.bandEntryEffExp β₂
        rw [v.core.bandExitEffExp_eq_nextEntry β₁ hβ₁]
        exact effScaleExp_mono v.inp.h_star (v.core.bandEntryRawExp_mono (show (⟨β₁.1 + 1, hβ₁⟩ : Fin v.core.D.numBands).1 ≤ β₂.1 by dsimp only; omega))
      · dsimp only [PackedClassBand.toExitInterval]
        have hsub : bandSuppA v.core.D β₂ ⊆ bandSuppE v.core.D β₁ := by
          rw [v.core.bandSuppE_eq_next_bandSuppA β₁ hβ₁]
          unfold bandSuppA bandCutSupp
          have hws := v.core.D.winStart_mono (β₁ := ⟨β₁.1 + 1, hβ₁⟩) (β₂ := β₂) (by dsimp only; omega)
          intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
        exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat (augSubspace_mono le_rfl (coordSubspace_mono hsub)) hu
    · intro v₁ v₂ h12 pb₁ hpb₁ pb₂ hpb₂
      obtain ⟨β₁, _, rfl⟩ := List.mem_map.mp hpb₁
      obtain ⟨β₂, _, rfl⟩ := List.mem_map.mp hpb₂
      have hout1 : (PackedClassBand.mk v₁ β₁).exitStamp ≤ v₁.fe.outStamp := by
        unfold PackedClassBand.exitStamp
        split_ifs with hβ₁
        · rw [← bandAfterStamp_eq_nextStart v₁.core v₁.children v₁.fe.emb.off β₁ hβ₁]
          exact (bandAfterStamp_le_end v₁.core v₁.children v₁.fe.emb.off β₁).trans v₁.fe.hoff_le_out
        · exact le_rfl
      have hin2 : v₂.fe.inStamp ≤ SteinitzNode.bandStartStamp v₂.core v₂.children v₂.fe.emb.off β₂ :=
        v₂.fe.hin_le_off.trans (off_le_bandStartStamp v₂.core v₂.children v₂.fe.emb.off β₂)
      have hsc1 : (v₁.core.bandExitScale β₁).le v₁.outScale := by
        dsimp only [PackedNode.outScale]
        by_cases hβ₁ : β₁.1 + 1 < v₁.core.D.numBands
        · rw [v₁.core.bandExitScale_eq_dyadic β₁ hβ₁]
          cases hst : v₁.inp.h_star with
          | zero => trivial
          | dyadic jStar => change effScaleExp v₁.inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
        · have hnxt : (v₁.core.D.bands β₁).nextStart = none := by rw [v₁.core.D.nextStart_eq β₁, dite_eq_right hβ₁]
          have hEq : v₁.core.bandExitScale β₁ = v₁.inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
          rw [hEq]; exact DyadicScale.le_refl _
      have hsc2 : v₂.fe.inExp ≤ v₂.core.bandEntryEffExp β₂ :=
        (v₂.fe.hnonroot_in v₂.core v₂.children rfl).trans
          (effScaleExp_mono v₂.inp.h_star (v₂.core.bandEntryRawExp_mono (Nat.zero_le β₂.1)))
      refine ⟨hout1.trans (h12.1.trans hin2), DyadicScale.le_trans hsc1 (DyadicScale.le_trans h12.2.1 hsc2), fun u hu => ?_⟩
      have hp1 : (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K).val u ≤
          (PriceFunc.ofExtSpace hd v₁.core.Ehat (augSubspace v₁.inp.K (coordSubspace (bandSuppE v₁.core.D β₁)))).val u := by
        rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v₁.core hu]
        exact PriceFunc.ofExtSpace_mono_subspace hd v₁.core.Ehat (augSubspace_mono le_rfl bot_le) hu
      have hp2 : (PriceFunc.ofExtSpace hd v₂.core.Ehat (augSubspace v₂.inp.K (coordSubspace (bandSuppA v₂.core.D β₂)))).val u ≤
          (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H).val u :=
        PriceFunc.ofExtSpace_aug_le hd v₂.core (bandSuppA v₂.core.D β₂) hu
      exact hp2.trans ((h12.2.2 u hu).trans hp1)
  let C := DisjointInterval.toComparisons (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
  let _ : Fintype C.Ω := C.finite
  refine ⟨C, ?_⟩
  have hitem : ∀ idx : Fin pbs.length,
      let pb := pbs[idx.1]'idx.2
      let iC : Fin items.length := ⟨idx.1, by simp [items]⟩
      |∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (pb.node.core.Ehat.V.mulVec (hatInterp (pb.node.core.bandExitScale pb.β)
            (bandU0 hAsub (pb.node.fe.emb.q_in ω.2.1) pb.node.fe.emb.ha_aux (pb.node.fe.emb.extract ω.2.1) pb.β)
            (treeTime ω.2.1 ω.2.2.1)))| ≤
      (2 * 10 ^ (30 : ℕ) * C_clip_l1) *
        ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) +
      (bandT pb.node.inp.q) ^ (8 : ℕ) * (nodeB ρ pb.node.fe + nodeJ ρ pb.node.fe) := fun idx => by
    intro pb iC
    let v := pb.node
    let β := pb.β
    let inp := v.inp
    let core := v.core
    let fe := v.fe
    have hv_mem : v ∈ feRoot.nodesInClass l := by
      have hpb_mem : pb ∈ pbs := List.getElem_mem idx.2
      obtain ⟨v', hv', hβ'⟩ := List.mem_flatMap.mp hpb_mem
      obtain ⟨β', _, hEq⟩ := List.mem_map.mp hβ'
      have : v = v' := congrArg PackedClassBand.node hEq.symm
      rw [this]; exact hv'
    have hvl : core.l = l := feRoot.mem_nodesInClass_l_eq l hv_mem
    have hbudget := eq_classes_budget inp.hq inp.hqd core.hl_lo core.hl_hi
    rw [hvl] at hbudget
    have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hbudget.2.1.1
    have hb_le1 : classB l ≤ 1 := hbudget.2.1.2
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    have hPosA : PosDefOnΛ core.Ehat H_a := by
      rw [core.hEhat_eq]
      exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
    have hPosE : PosDefOnΛ core.Ehat H_e := by
      rw [core.hEhat_eq]
      exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
    have hEa : H_e ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1))
    have hitem_eq : items[iC.1]'iC.2 = pb.toExitInterval := by simp [items, pb, iC]
    have hU0_pfx : ∀ (ω₁ ω₂ : ΩT),
        NodeReply.mask hA 0 pb.exitStamp ω₁.2.1 = NodeReply.mask hA 0 pb.exitStamp ω₂.2.1 →
        ∀ t, bandU0 hAsub (fe.emb.q_in ω₁.2.1) fe.emb.ha_aux (fe.emb.extract ω₁.2.1) β t =
          bandU0 hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux (fe.emb.extract ω₂.2.1) β t := fun ω₁ ω₂ hm t => by
      have hafter_le : SteinitzNode.bandAfterStamp core v.children fe.emb.off β ≤ pb.exitStamp := by
        unfold PackedClassBand.exitStamp
        split_ifs with hβ
        · rw [bandAfterStamp_eq_nextStart core v.children fe.emb.off β hβ]
        · exact (bandAfterStamp_le_end core v.children fe.emb.off β).trans fe.hoff_le_out
      obtain ⟨hq, hentry, _, _⟩ := fe.mask_ge_after_imp β hafter_le hm
      rw [hq]
      exact congrFun (bandU0_eq_of_bandEntryEq hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux hentry) t
    have hU0_bd : ∀ (ω : ΩT) (t : ℝ), 0 < ρ ω → 0 ≤ t → t ≤ 1 →
        bandU0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t ∈ H_a ∧
        extStarNorm core.Ehat (bandU0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) ≤
          2 * C_clip_l1 := fun ω t hρ_pos ht0 ht1 => by
      obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
      have hcert := (fe.emb.hcert σ hσ ω.1).1 β
      have h0norm : extStarNorm core.Ehat (0 : Fin (inp.m + core.data.k) → ℝ) = 0 := by
        have := (extStarNorm_props core.Ehat).2.1 0 0; simpa using this
      have hCclip_nn : 0 ≤ 2 * C_clip_l1 := by unfold C_clip_l1 C_direct_row; norm_num
      by_cases hL : (core.D.bands β).isLarge = true
      · have h0 := (hcert.hlarge_decomp hL t ht0 ht1).1
        rw [hplay] at h0; rw [h0]; exact ⟨H_a.zero_mem, h0norm.le.trans hCclip_nn⟩
      · have hS : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
        by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
        · have hrc := hcert.hrec_small hS hBig t ht0 ht1
          rw [hplay] at hrc; exact ⟨hrc.1, hrc.2.1⟩
        · have h0 := (hcert.hdirect_small hS hBig t ht0 ht1).1
          rw [hplay] at h0; rw [h0]; exact ⟨H_a.zero_mem, h0norm.le.trans hCclip_nn⟩
    have hCclip_nn : 0 ≤ 2 * C_clip_l1 := by unfold C_clip_l1 C_direct_row; norm_num
    have hsb := DisjointInterval.single_interval_bound hd (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
      (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
      (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
      core.Ehat hEa hPosA hb_lo hb_le1
      (fun u _ => by rw [hitem_eq]; rfl)
      (fun u _ => by rw [hitem_eq]; rfl)
      (fun ω t => bandU0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)
      (fun ω₁ ω₂ hm t => by rw [hitem_eq] at hm; exact hU0_pfx ω₁ ω₂ hm t)
      hCclip_nn hU0_bd hτ01
    rw [hitem_eq] at hsb
    dsimp only [PackedClassBand.toExitInterval] at hsb
    have hdom := bandT_dominates_constants inp.hq
    have hT_ge1 := hdom.1
    have hT_ge100 := hdom.2.1
    have hT_nn : 0 ≤ bandT inp.q := by linarith only [hT_ge1]
    have hBJ_nn : 0 ≤ nodeB ρ fe + nodeJ ρ fe := add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)
    have hst_start_le : SteinitzNode.bandStartStamp core v.children fe.emb.off β ≤ fe.outStamp := by
      have h1 := bandAfterStamp_le_end core v.children fe.emb.off β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
      have h2 := fe.hoff_le_out
      dsimp only [core, fe] at h1 h2 ⊢
      omega
    have hsc_start_le : (DyadicScale.dyadic (core.bandEntryEffExp β)).le inp.h_star := by
      cases hst : inp.h_star with
      | zero => trivial
      | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
    have hst_exit_le : pb.exitStamp ≤ fe.outStamp := by
      unfold PackedClassBand.exitStamp
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core v.children fe.emb.off β hβ]
        exact (bandAfterStamp_le_end core v.children fe.emb.off β).trans fe.hoff_le_out
      · exact le_rfl
    have hsc_exit_le : (core.bandExitScale β).le inp.h_star := by
      by_cases hβ : β.1 + 1 < core.D.numBands
      · rw [core.bandExitScale_eq_dyadic β hβ]
        cases hst : inp.h_star with
        | zero => trivial
        | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
      · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
        have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
        rw [hEq]; exact DyadicScale.le_refl _
    have hHa_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 (SteinitzNode.bandStartStamp core v.children fe.emb.off β) ω.2.1)
        (.dyadic (core.bandEntryEffExp β)) (dualNormK_sublinear hPosA) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
      (dualNormK_aug_scaleExp_le hρ fe (bandSuppA core.D β) hPosA _ hst_start_le _ hsc_start_le).trans
        (mul_le_mul_of_nonneg_left (add_le_add (start_bandProjNorm_le_nodeB hρ fe β) le_rfl) (pow_nonneg hT_nn _))
    have hHe_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1)
        (core.bandExitScale β) (dualNormK_sublinear hPosE) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
      (dualNormK_aug_scaleExp_le hρ fe (bandSuppE core.D β) hPosE _ hst_exit_le _ hsc_exit_le).trans
        (mul_le_mul_of_nonneg_left (add_le_add (exit_bandProjNorm_le_nodeB hρ fe β) le_rfl) (pow_nonneg hT_nn _))
    have hproj : 50 * (2 * C_clip_l1) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) +
        51 * (2 * C_clip_l1) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) ≤
        (bandT inp.q) ^ (8 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
      have hc202 : 202 * C_clip_l1 * (bandT inp.q) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (8 : ℕ) := by
        have h202 : (202 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
        have h1 : 202 * C_clip_l1 ≤ (bandT inp.q) ^ (3 : ℕ) := by
          have := mul_le_mul h202 hdom.2.2.2.2.2.1 (by linarith only [hCclip_nn]) (pow_nonneg hT_nn 2)
          linarith only [this, show (bandT inp.q) ^ (2 : ℕ) * bandT inp.q = (bandT inp.q) ^ (3 : ℕ) by ring]
        have h6 : (bandT inp.q) ^ (6 : ℕ) ≤ (bandT inp.q) ^ (8 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hT_nn 3)
        linarith only [h2, h6, show (bandT inp.q) ^ (3 : ℕ) * (bandT inp.q) ^ (3 : ℕ) = (bandT inp.q) ^ (6 : ℕ) by ring]
      have heq : 50 * (2 * C_clip_l1) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) +
          51 * (2 * C_clip_l1) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) =
          (202 * C_clip_l1 * (bandT inp.q) ^ (3 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hc202 hBJ_nn
    have h1 := mul_le_mul_of_nonneg_left hHa_le (by linarith only [hCclip_nn] : 0 ≤ 50 * (2 * C_clip_l1))
    have h2 := mul_le_mul_of_nonneg_left hHe_le (by linarith only [hCclip_nn] : 0 ≤ 51 * (2 * C_clip_l1))
    have hrew : ((10 : ℝ) ^ (30 : ℕ) * (2 * C_clip_l1) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) =
        (2 * 10 ^ (30 : ℕ) * C_clip_l1) *
          ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) := by ring
    refine hsb.trans ?_
    linarith only [h1, h2, hproj, hrew]
  -- Sum over `pbs` and match with `nodes.map ...` and `classSum`:
  have hLHS_eq : ((nodes.map fun v =>
      ∑ β : Fin v.core.D.numBands,
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (v.core.Ehat.V.mulVec (hatInterp (v.core.bandExitScale β)
            (bandU0 hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β)
            (treeTime ω.2.1 ω.2.2.1)))).sum) =
      ∑ idx : Fin pbs.length,
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((pbs[idx.1]'idx.2).node.core.Ehat.V.mulVec (hatInterp ((pbs[idx.1]'idx.2).node.core.bandExitScale (pbs[idx.1]'idx.2).β)
            (bandU0 hAsub ((pbs[idx.1]'idx.2).node.fe.emb.q_in ω.2.1) (pbs[idx.1]'idx.2).node.fe.emb.ha_aux
              ((pbs[idx.1]'idx.2).node.fe.emb.extract ω.2.1) (pbs[idx.1]'idx.2).β)
            (treeTime ω.2.1 ω.2.2.1))) := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange pbs.length).map (fun idx : Fin pbs.length => pbs[idx.1]'idx.2) = pbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange pbs.length).map fun idx : Fin pbs.length =>
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((pbs[idx.1]'idx.2).node.core.Ehat.V.mulVec (hatInterp ((pbs[idx.1]'idx.2).node.core.bandExitScale (pbs[idx.1]'idx.2).β)
            (bandU0 hAsub ((pbs[idx.1]'idx.2).node.fe.emb.q_in ω.2.1) (pbs[idx.1]'idx.2).node.fe.emb.ha_aux
              ((pbs[idx.1]'idx.2).node.fe.emb.extract ω.2.1) (pbs[idx.1]'idx.2).β)
            (treeTime ω.2.1 ω.2.2.1)))) =
        pbs.map fun pb => ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (pb.node.core.Ehat.V.mulVec (hatInterp (pb.node.core.bandExitScale pb.β)
            (bandU0 hAsub (pb.node.fe.emb.q_in ω.2.1) pb.node.fe.emb.ha_aux (pb.node.fe.emb.extract ω.2.1) pb.β)
            (treeTime ω.2.1 ω.2.2.1))) := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [pbs]
    have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [List.map_flatMap, hsum_flatMap]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    rw [List.map_map, ← Fin.sum_univ_def]
    rfl
  have hlen_eq : (pbs.length : ℝ) =
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) := by
    rw [← feRoot.sum_nodesInClass_eq_classSum l (fun _ b _ => (b : ℝ))]
    change ((nodes.flatMap fun v => (List.finRange v.core.D.numBands).map fun β => PackedClassBand.mk v β).length : ℝ) = _
    rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun v _ => ?_; simp
  let eLen : Fin pbs.length ≃ Fin C.m := finCongr (by change pbs.length = items.length; simp [items])
  have hsum_cost : (∑ idx : Fin pbs.length, DisjointInterval.intervalCost C (eLen idx)) = C.cost := by
    rw [← DisjointInterval.sum_intervalCost_eq_cost C, ← eLen.sum_comp]
  have hsum_proj : (∑ idx : Fin pbs.length,
      (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (8 : ℕ) *
        (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) ≤
      (nodes.map fun v => (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange pbs.length).map (fun idx : Fin pbs.length => pbs[idx.1]'idx.2) = pbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange pbs.length).map fun idx : Fin pbs.length =>
        (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (8 : ℕ) *
          (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) =
        pbs.map fun pb => (bandT pb.node.inp.q) ^ (8 : ℕ) * (nodeB ρ pb.node.fe + nodeJ ρ pb.node.fe) := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [pbs]
    have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [List.map_flatMap, hsum_flatMap]
    have hlist_le : ∀ {α : Type} (xs : List α) (f g : α → ℝ), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
      intro α xs f g hfg
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    refine hlist_le nodes _ _ fun v _ => ?_
    rw [List.map_map, ← Fin.sum_univ_def]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnb := v.core.numBands_le_bandT_sq
    have hT_nn : 0 ≤ bandT v.inp.q := by linarith [(bandT_dominates_constants v.inp.hq).1]
    have hBJ_nn : 0 ≤ nodeB ρ v.fe + nodeJ ρ v.fe := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
    have h1 := mul_le_mul_of_nonneg_right hnb (mul_nonneg (pow_nonneg hT_nn 8) hBJ_nn)
    linarith only [h1, show (bandT v.inp.q) ^ (2 : ℕ) * ((bandT v.inp.q) ^ (8 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) =
      (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) by ring]
  rw [hLHS_eq]
  calc |∑ idx : Fin pbs.length, _|
      ≤ ∑ idx : Fin pbs.length, |∑ ω : ΩT, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin pbs.length,
          ((2 * 10 ^ (30 : ℕ) * C_clip_l1) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C (eLen idx)) / Real.sqrt (d : ℝ) +
          (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (8 : ℕ) *
            (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) :=
        Finset.sum_le_sum fun idx _ => hitem idx
    _ ≤ (2 * 10 ^ (30 : ℕ) * C_clip_l1) *
          ((classB l) ^ (-2 : ℤ) * (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) +
           classB l * C.cost) / Real.sqrt (d : ℝ) +
        (nodes.map fun v => (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ hsum_proj
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_cost, hlen_eq]
        exact le_of_eq (by ring)

/-! ### Part 3: `perClass l 1` — Nonroot `nodeDv` List (`class_dv_list_bound`) -/

/-- Node interval `[inStamp, outStamp]` with prices `(Γ(v.E, v.H), Γ(v.E, v.K))` (for `perClass l 1`). -/
noncomputable def PackedNode.toNodeInterval {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DisjointInterval d where
  sStamp := v.fe.inStamp
  sExp := v.fe.inExp
  sPrice := PriceFunc.ofExtSpace hd v.inp.E v.inp.H
  sPrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  eStamp := v.fe.outStamp
  eScale := v.outScale
  ePrice := PriceFunc.ofExtSpace hd v.inp.E v.inp.K
  ePrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  hstamp := v.fe.hin_le_off.trans ((Nat.le_add_right _ _).trans v.fe.hoff_le_out)
  hexp := by
    dsimp only [PackedNode.outScale]
    have h := v.fe.hscale_in_le_star
    cases hst : v.inp.h_star with
    | zero => trivial
    | dyadic jStar => rw [hst] at h; exact h
  hprice := fun u hu => PriceFunc.ofExtSpace_mono_subspace hd v.inp.E v.inp.hKH hu
  hzero := fun hz u hu => by
    have hK_bot : v.inp.K = ⊥ := (v.fe.hzero_right hz).2
    change extGamma v.inp.E v.inp.K u = 0
    rw [hK_bot]; exact extGamma_bot_eq_zero hd v.inp.E hu

/-- **Master Bound 3 — Nonroot Residual List (`perClass l 1`, `class_dv_list_bound`)**:
bounds the sum of `nodeDv` terms across ALL nonroot nodes `v ∈ feRoot.nodesInClass l`! -/
theorem class_dv_list_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (feRoot : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren))
    (l : ℕ) :
    ∃ C_dv : Comparisons d,
      |((feRoot.nodesInClass l).map fun v =>
        if v.inp.isRoot = false then
          ∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (v.inp.E.V.mulVec (hatInterp v.inp.h_star
              (nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1))
              (treeTime ω.2.1 ω.2.2.1)))
        else 0).sum| ≤
      (10 : ℝ) ^ (30 : ℕ) *
        ((classB l) ^ (-2 : ℤ) * (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ)) +
         classB l * C_dv.cost) / Real.sqrt (d : ℝ) +
      ((feRoot.nodesInClass l).map fun v =>
        50 * FullNodeEmbed.nonrootEntryCharge ρ v + 51 * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  classical
  let ΩT := Feedback.Test d rootInp.n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let nodes := feRoot.nodesInClass l
  let nrNodes := nodes.filter fun v => !v.inp.isRoot
  let items : List (DisjointInterval d) := nrNodes.map PackedNode.toNodeInterval
  have hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) := by
    rw [List.pairwise_map]
    exact ((feRoot.nodesInClass_spec l).2.filter _).imp fun h => h
  let C := DisjointInterval.toComparisons (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
  let _ : Fintype C.Ω := C.finite
  refine ⟨C, ?_⟩
  have hitem : ∀ idx : Fin nrNodes.length,
      let v := nrNodes[idx.1]'idx.2
      let iC : Fin items.length := ⟨idx.1, by simp [items]⟩
      |∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (v.inp.E.V.mulVec (hatInterp v.inp.h_star
            (nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1))
            (treeTime ω.2.1 ω.2.2.1)))| ≤
      (10 : ℝ) ^ (30 : ℕ) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) +
      (50 * FullNodeEmbed.nonrootEntryCharge ρ v + 51 * (nodeB ρ v.fe + nodeJ ρ v.fe)) := fun idx => by
    intro v iC
    have hv_flt := List.mem_filter.mp (List.getElem_mem idx.2)
    have hv_mem : v ∈ feRoot.nodesInClass l := hv_flt.1
    have hnr : v.inp.isRoot = false := by simpa using hv_flt.2
    have hvl : v.core.l = l := feRoot.mem_nodesInClass_l_eq l hv_mem
    have hbudget := eq_classes_budget v.inp.hq v.inp.hqd v.core.hl_lo v.core.hl_hi
    rw [hvl] at hbudget
    have hitem_eq : items[iC.1]'iC.2 = v.toNodeInterval := by simp [items, v, iC]
    have hdv_pfx : ∀ (ω₁ ω₂ : ΩT),
        NodeReply.mask hA 0 v.fe.outStamp ω₁.2.1 = NodeReply.mask hA 0 v.fe.outStamp ω₂.2.1 →
        ∀ t, nodeDv hAsub (v.fe.emb.q_in ω₁.2.1) (v.fe.emb.extract ω₁.2.1) t =
          nodeDv hAsub (v.fe.emb.q_in ω₂.2.1) (v.fe.emb.extract ω₂.2.1) t := fun ω₁ ω₂ hm t => by
      obtain ⟨hq, hex⟩ := v.fe.mask_ge_out_imp le_rfl hm
      rw [hq, hex]
    have hdv_bd : ∀ (ω : ΩT) (t : ℝ), 0 < ρ ω → 0 ≤ t → t ≤ 1 →
        nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1) t ∈ v.inp.H ∧
        extStarNorm v.inp.E (nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1) t) ≤ 1 := fun ω t hρ_pos ht0 ht1 => by
      obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
      have h3 := (v.fe.emb.hcert σ hσ ω.1).2.2.1 t ht0 ht1
      rw [hplay] at h3; exact ⟨h3.1, h3.2.1⟩
    have hsb := DisjointInterval.single_interval_bound hd (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
      (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
      (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
      v.inp.E v.inp.hKH (v.inp.hnonRoot_pd hnr) hbudget.2.1.1 hbudget.2.1.2
      (fun u _ => by rw [hitem_eq]; rfl)
      (fun u _ => by rw [hitem_eq]; rfl)
      (fun ω t => nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1) t)
      (fun ω₁ ω₂ hm t => by rw [hitem_eq] at hm; exact hdv_pfx ω₁ ω₂ hm t)
      zero_le_one hdv_bd hτ01
    rw [hitem_eq] at hsb
    dsimp only [PackedNode.toNodeInterval, PackedNode.outScale] at hsb
    have hch : FullNodeEmbed.nonrootEntryCharge ρ v =
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 v.fe.inStamp ω.2.1) (.dyadic v.fe.inExp)
          (dualNormK_sublinear (v.inp.hnonRoot_pd hnr)) := by
      unfold FullNodeEmbed.nonrootEntryCharge; rw [dite_eq_left hnr]
    have hB_nn := nodeB_nonneg hρ v.fe
    have hJ_eq : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 v.fe.outStamp ω.2.1) v.inp.h_star
        (dualNormK_sublinear (posDefOnΛ_mono v.inp.hKH (v.inp.hnonRoot_pd hnr))) = nodeJ ρ v.fe := rfl
    refine hsb.trans ?_
    rw [hch, hJ_eq]
    have hrew : ((10 : ℝ) ^ (30 : ℕ) * 1 / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) =
        (10 : ℝ) ^ (30 : ℕ) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) := by ring
    linarith only [hrew, hB_nn]
  -- Sum over `nrNodes` vs `nodes`:
  have hfilter_sum : ∀ {α : Type} (xs : List α) (p : α → Bool) (f : α → ℝ),
      ((xs.map fun x => if p x = true then f x else 0).sum) = ((xs.filter p).map f).sum := by
    intro α xs p f
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hpx : p x <;> simp [ih]
  have hLHS_eq : ((nodes.map fun v =>
      if v.inp.isRoot = false then
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (v.inp.E.V.mulVec (hatInterp v.inp.h_star
            (nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1))
            (treeTime ω.2.1 ω.2.2.1)))
      else 0).sum) =
      ∑ idx : Fin nrNodes.length,
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((nrNodes[idx.1]'idx.2).inp.E.V.mulVec (hatInterp (nrNodes[idx.1]'idx.2).inp.h_star
            (nodeDv hAsub ((nrNodes[idx.1]'idx.2).fe.emb.q_in ω.2.1) ((nrNodes[idx.1]'idx.2).fe.emb.extract ω.2.1))
            (treeTime ω.2.1 ω.2.2.1))) := by
    let fDv : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ → ℝ := fun v =>
      ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
        (v.inp.E.V.mulVec (hatInterp v.inp.h_star
          (nodeDv hAsub (v.fe.emb.q_in ω.2.1) (v.fe.emb.extract ω.2.1))
          (treeTime ω.2.1 ω.2.2.1)))
    have h1 : (nodes.map fun v => if v.inp.isRoot = false then fDv v else 0) =
        nodes.map fun v => if (!v.inp.isRoot) = true then fDv v else 0 :=
      List.map_congr_left fun v _ => by cases v.inp.isRoot <;> rfl
    change (nodes.map fun v => if v.inp.isRoot = false then fDv v else 0).sum =
      ∑ idx : Fin nrNodes.length, fDv (nrNodes[idx.1]'idx.2)
    rw [h1, hfilter_sum nodes (fun v => !v.inp.isRoot) fDv, Fin.sum_univ_def]
    have hfin : (List.finRange nrNodes.length).map (fun idx : Fin nrNodes.length => nrNodes[idx.1]'idx.2) = nrNodes :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    change (nrNodes.map fDv).sum = _
    conv_lhs => rw [← hfin, List.map_map]
    rfl
  have hlen_le : (nrNodes.length : ℝ) ≤
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ)) := by
    rw [← feRoot.sum_nodesInClass_eq_classSum l (fun _ _ _ => (1 : ℝ))]
    have h1 : (nodes.map fun _ => (1 : ℝ)).sum = (nodes.length : ℝ) := by simp
    rw [h1]
    exact_mod_cast List.length_filter_le (fun v => !v.inp.isRoot) nodes
  let eLen : Fin nrNodes.length ≃ Fin C.m := finCongr (by change nrNodes.length = items.length; simp [items])
  have hsum_cost : (∑ idx : Fin nrNodes.length, DisjointInterval.intervalCost C (eLen idx)) = C.cost := by
    rw [← DisjointInterval.sum_intervalCost_eq_cost C, ← eLen.sum_comp]
  have hproj_le : (∑ idx : Fin nrNodes.length,
      (50 * FullNodeEmbed.nonrootEntryCharge ρ (nrNodes[idx.1]'idx.2) +
       51 * (nodeB ρ (nrNodes[idx.1]'idx.2).fe + nodeJ ρ (nrNodes[idx.1]'idx.2).fe))) ≤
      (nodes.map fun v => 50 * FullNodeEmbed.nonrootEntryCharge ρ v + 51 * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange nrNodes.length).map (fun idx : Fin nrNodes.length => nrNodes[idx.1]'idx.2) = nrNodes :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange nrNodes.length).map fun idx : Fin nrNodes.length =>
        50 * FullNodeEmbed.nonrootEntryCharge ρ (nrNodes[idx.1]'idx.2) +
        51 * (nodeB ρ (nrNodes[idx.1]'idx.2).fe + nodeJ ρ (nrNodes[idx.1]'idx.2).fe)) =
        nrNodes.map fun v => 50 * FullNodeEmbed.nonrootEntryCharge ρ v + 51 * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [nrNodes]
    rw [← hfilter_sum nodes (fun v => !v.inp.isRoot)]
    have hlist_le : ∀ {α : Type} (xs : List α) (f g : α → ℝ), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
      intro α xs f g hfg
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    refine hlist_le nodes _ _ fun v _ => ?_
    split_ifs
    · exact le_rfl
    · have hch_nn : 0 ≤ FullNodeEmbed.nonrootEntryCharge ρ v := by
        unfold FullNodeEmbed.nonrootEntryCharge; split_ifs
        · exact scaleLawExp_nonneg hρ ..
        · exact le_rfl
      have hBJ_nn := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
      linarith only [hch_nn, hBJ_nn]
  rw [hLHS_eq]
  calc |∑ idx : Fin nrNodes.length, _|
      ≤ ∑ idx : Fin nrNodes.length, |∑ ω : ΩT, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin nrNodes.length,
          ((10 : ℝ) ^ (30 : ℕ) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C (eLen idx)) / Real.sqrt (d : ℝ) +
          (50 * FullNodeEmbed.nonrootEntryCharge ρ (nrNodes[idx.1]'idx.2) +
           51 * (nodeB ρ (nrNodes[idx.1]'idx.2).fe + nodeJ ρ (nrNodes[idx.1]'idx.2).fe))) :=
        Finset.sum_le_sum fun idx _ => hitem idx
    _ ≤ (10 : ℝ) ^ (30 : ℕ) *
          ((classB l) ^ (-2 : ℤ) * (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ)) +
           classB l * C.cost) / Real.sqrt (d : ℝ) +
        (nodes.map fun v => 50 * FullNodeEmbed.nonrootEntryCharge ρ v + 51 * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ hproj_le
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_cost]
        have hsd : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
        have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
        have hnum : (10 : ℝ) ^ (30 : ℕ) * ((nrNodes.length : ℝ) * (classB l) ^ (-2 : ℤ) + classB l * C.cost) ≤
            (10 : ℝ) ^ (30 : ℕ) * ((classB l) ^ (-2 : ℤ) * (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ)) +
              classB l * C.cost) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          rw [mul_comm (nrNodes.length : ℝ)]
          exact mul_le_mul_of_nonneg_left hlen_le hcb_nn
        exact div_le_div_of_nonneg_right hnum hsd

/-! ### Part 4: `perClass l 2` & `perClass l 3` — Even/Odd `bandR` at `P_β` (`class_bandR_parity_list_bound`) -/

/-- Expectation of `bandR` evaluated at `bandBdryScale β` (`P_β` for nonfinal `β`, `X_v` for final `β`). -/
noncomputable def bandRPExp {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (β : Fin v.core.D.numBands) : ℝ :=
  ∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
    (v.core.Ehat.V.mulVec (hatInterp (v.core.bandBdryScale β)
      (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β s))
      (treeTime ω.2.1 ω.2.2.1)))

/-- Boundary interval `[entry(v, β), bdry(v, β)]` with prices `(Γ(H_a β), Γ(H_g β))` (for `perClass l 2, 3`). -/
noncomputable def PackedClassBand.toBdryInterval {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (pb : PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DisjointInterval d where
  sStamp := SteinitzNode.bandStartStamp pb.node.core pb.node.children pb.node.fe.emb.off pb.β
  sExp := pb.node.core.bandEntryEffExp pb.β
  sPrice := PriceFunc.ofExtSpace hd pb.node.core.Ehat
    (augSubspace pb.node.inp.K (coordSubspace (bandSuppA pb.node.core.D pb.β)))
  sPrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  eStamp := pb.exitStamp
  eScale := pb.node.core.bandBdryScale pb.β
  ePrice := PriceFunc.ofExtSpace hd pb.node.core.Ehat
    (augSubspace pb.node.inp.K (coordSubspace (bandSuppG pb.node.core.D pb.β)))
  ePrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  hstamp := by
    unfold PackedClassBand.exitStamp
    split_ifs with hβ
    · exact bandStartStamp_mono _ _ _ (Nat.le_succ _)
    · have h1 := bandAfterStamp_le_end pb.node.core pb.node.children pb.node.fe.emb.off pb.β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
      have := pb.node.fe.hoff_le_out; omega
  hexp := by
    by_cases hβ : pb.β.1 + 1 < pb.node.core.D.numBands
    · rw [pb.node.core.bandBdryScale_eq_dyadic pb.β hβ]
      exact pb.node.core.bandEntryEffExp_le_bdryEffExp pb.β hβ
    · have hnxt : (pb.node.core.D.bands pb.β).nextStart = none := by
        rw [pb.node.core.D.nextStart_eq pb.β, dite_eq_right hβ]
      have hEq : pb.node.core.bandBdryScale pb.β = pb.node.inp.h_star := by
        unfold NodeCore.bandBdryScale; rw [hnxt]
      rw [hEq]
      cases hst : pb.node.inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          change effScaleExp pb.node.inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
  hprice := fun u hu => PriceFunc.ofExtSpace_mono_subspace hd pb.node.core.Ehat
    (augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions pb.node.inp.hq pb.node.core.D pb.β
      exact h.1.trans (h.2.1.trans h.2.2.1)))) hu
  hzero := fun hz u hu => by
    have hfin : ¬ pb.β.1 + 1 < pb.node.core.D.numBands := by
      intro hβ
      have hdy := pb.node.core.bandBdryScale_eq_dyadic pb.β hβ
      change pb.node.core.bandBdryScale pb.β = .zero at hz
      rw [hdy] at hz; cases hz
    have hnxt : (pb.node.core.D.bands pb.β).nextStart = none := by
      rw [pb.node.core.D.nextStart_eq pb.β, dite_eq_right hfin]
    have hpar_zero : pb.node.inp.h_star = .zero := by
      change pb.node.core.bandBdryScale pb.β = .zero at hz
      unfold NodeCore.bandBdryScale at hz; rw [hnxt] at hz; exact hz
    have hK_bot : pb.node.inp.K = ⊥ := (pb.node.fe.hzero_right hpar_zero).2
    have hG0 : bandSuppG pb.node.core.D pb.β = ∅ := by unfold bandSuppG; rw [hnxt]
    have hbot : augSubspace pb.node.inp.K (coordSubspace (bandSuppG pb.node.core.D pb.β)) = ⊥ := by
      rw [hK_bot, hG0]
      ext x; simp only [augSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot, Finset.notMem_empty,
        not_false_eq_true, forall_const]
      constructor
      · rintro ⟨hL, hR⟩
        rw [← augJoin_augLeft_augRight x, hL, show augRight x = 0 from funext hR]
        ext i; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) i
      · rintro rfl; exact ⟨funext fun _ => rfl, fun _ => rfl⟩
    change extGamma pb.node.core.Ehat _ u = 0
    rw [hbot]; exact extGamma_bot_eq_zero hd pb.node.core.Ehat hu

/-- Per-item bound for a single band `pb = (v, β)` in the even/odd `bandR` parity list (`perClass l 2, 3`). -/
private lemma bandR_parity_item_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (l : ℕ)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (iC : Fin items.length)
    (pb : PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (hitem_eq : items[iC.1]'iC.2 = pb.toBdryInterval)
    (hvl : pb.node.core.l = l) :
    let ΩT := Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A
    let C := DisjointInterval.toComparisons (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
      (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
      (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
    let corRank := Module.finrank ℝ ↥(augSubspace pb.node.inp.K (coordSubspace (bandSuppF pb.node.core.D pb.β)) ⊓
      euclidOrthComp (augSubspace pb.node.inp.K (coordSubspace (bandSuppG pb.node.core.D pb.β))))
    |bandRPExp ρ pb.node pb.β| ≤
      (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) *
        C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
        ((classB l) ^ (-2 : ℤ) * ((corRank : ℝ) + 1) + classB l * DisjointInterval.intervalCost C iC) /
        Real.sqrt (d : ℝ) +
      (bandT pb.node.inp.q) ^ (23 : ℕ) * (nodeB ρ pb.node.fe + nodeJ ρ pb.node.fe) := by
  classical
  intro ΩT C corRank
  let _ : Fintype C.Ω := C.finite
  let L := DisjointInterval.buildList items hpair
  let v := pb.node
  let β := pb.β
  let inp := v.inp
  let core := v.core
  let fe := v.fe
  have hbudget := eq_classes_budget inp.hq inp.hqd core.hl_lo core.hl_hi
  rw [hvl] at hbudget
  have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hbudget.2.1.1
  have hb_le1 : classB l ≤ 1 := hbudget.2.1.2
  have hb_pos : 0 < classB l := by unfold classB; positivity
  let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
  let H_f := augSubspace inp.K (coordSubspace (bandSuppF core.D β))
  let H_g := augSubspace inp.K (coordSubspace (bandSuppG core.D β))
  have hPosA : PosDefOnΛ core.Ehat H_a := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  have hPosG : PosDefOnΛ core.Ehat H_g := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  have hGF : H_g ≤ H_f := augSubspace_mono le_rfl (coordSubspace_mono (by
    have h := bandSupp_inclusions inp.hq core.D β; exact h.1.trans h.2.1))
  have hFA : H_f ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (bandSupp_inclusions inp.hq core.D β).2.2.1)
  have hGA : H_g ≤ H_a := hGF.trans hFA
  have hgs := DisjointInterval.gamma_start_stop_eq
    (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
  have hcost_nn : 0 ≤ DisjointInterval.intervalCost C iC := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)) ?_
    have hlam := C.mart.prob (C.start iC) x
    have hμ := C.mart.prob (C.stop iC x) x
    have hu : ∀ j, 1 ≤ lawU (C.μ (C.start iC) x) j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam.1 (j, true)) (hlam.1 (j, false)))]
    rw [hgs.1 x _ hu, hgs.2 x _ hu]
    have hsub := (items[iC.1]'iC.2).hprice _ hu
    have hent := priceEntropy_nonneg hlam hμ
    linarith only [hsub, hent]
  have hdom := bandT_dominates_constants inp.hq
  have hT_ge1 := hdom.1
  have hT_ge100 := hdom.2.1
  have hT_nn : 0 ≤ bandT inp.q := by linarith only [hT_ge1]
  have hBJ_nn : 0 ≤ nodeB ρ fe + nodeJ ρ fe := add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)
  have hafter_le : SteinitzNode.bandAfterStamp core v.children fe.emb.off β ≤ pb.exitStamp := by
    unfold PackedClassBand.exitStamp
    split_ifs with hβ
    · rw [bandAfterStamp_eq_nextStart core v.children fe.emb.off β hβ]
    · exact (bandAfterStamp_le_end core v.children fe.emb.off β).trans fe.hoff_le_out
  have hR_pfx : ∀ (ω₁ ω₂ : ΩT),
      NodeReply.mask hA 0 pb.exitStamp ω₁.2.1 = NodeReply.mask hA 0 pb.exitStamp ω₂.2.1 →
      ∀ t, augJoin (0 : Fin inp.m → ℝ) (bandR hAsub (fe.emb.q_in ω₁.2.1) fe.emb.ha_aux (fe.emb.extract ω₁.2.1) β t) =
        augJoin (0 : Fin inp.m → ℝ) (bandR hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux (fe.emb.extract ω₂.2.1) β t) :=
    fun ω₁ ω₂ hm t => by
      obtain ⟨hq, hentry, hbody, hfin⟩ := fe.mask_ge_after_imp β hafter_le hm
      rw [hq]
      exact congrArg (augJoin 0) (congrFun (bandR_eq_of_band_eq hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux hentry hbody hfin) t)
  have hstart_lt : 2 * iC.1 < L.len := (DisjointInterval.buildList_len_bound items hpair iC).1
  let startI : Fin (L.len + 1) := ⟨2 * iC.1, by omega⟩
  let stopI : Fin (L.len + 1) := ⟨2 * iC.1 + 1, by
    rw [DisjointInterval.buildList_len]; have := (DisjointInterval.buildList_len_bound items hpair iC).2; omega⟩
  let startF : Fin L.len := ⟨2 * iC.1, hstart_lt⟩
  have hget_s := DisjointInterval.buildList_get_start items hpair iC
  let sStamp := SteinitzNode.bandStartStamp core v.children fe.emb.off β
  let sExp := core.bandEntryEffExp β
  have hstart_st : L.stampFn startF = sStamp := by
    have h1 : L.stampFn startF = (items[iC.1]'iC.2).sStamp := congrArg DisclosureStage.stamp hget_s
    rw [hitem_eq] at h1; exact h1
  have hstart_e : L.eFn startF = sExp := by
    have h1 : L.eFn startF = (items[iC.1]'iC.2).sExp := congrArg DisclosureStage.exp hget_s
    rw [hitem_eq] at h1; exact h1
  have hlin : ∀ ω : ΩT, core.Ehat.V.mulVec (hatInterp (core.bandBdryScale β)
      (fun s => augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β s))
      (treeTime ω.2.1 ω.2.2.1)) =
      hatInterp (core.bandBdryScale β) (fun t => core.Ehat.V.mulVec
        (augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)))
        (treeTime ω.2.1 ω.2.2.1) := fun ω =>
    (hatInterp_linear_map core.Ehat.V.mulVecLin (core.bandBdryScale β) _ _).symm
  have hpair_stop := DisjointInterval.pairing_eq_stop (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
    (fun ω t => core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)))
    (fun ω₁ ω₂ hm t => by rw [hitem_eq] at hm; rw [hR_pfx ω₁ ω₂ hm t])
  rw [hitem_eq] at hpair_stop
  dsimp only [PackedClassBand.toBdryInterval] at hpair_stop
  have hLHS_rew : bandRPExp ρ v β =
      ∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
            (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)))) := by
    unfold bandRPExp
    trans (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
      (hatInterp (core.bandBdryScale β) (fun t => core.Ehat.V.mulVec
        (augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)))
        (treeTime ω.2.1 ω.2.2.1)))
    · exact Finset.sum_congr rfl fun ω _ => by rw [hlin ω]
    · exact hpair_stop
  refine (congrArg abs hLHS_rew).trans_le ?_
  have hF_nn : ∀ x : ΩT × NodeTuple L.eFn, 0 ≤ ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 :=
    fun x => mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)
  have hF_sum1 : ∑ x : ΩT × NodeTuple L.eFn, ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hatChainProb_sum_one, mul_one]; exact hρ.2
  let bCtrl := treeControls (core := rootCore) (children := rootChildren) A hA
  let ν_ρ : ΩT → Fin (2 ^ sExp) → Fin d × Bool → ℝ := fun ω u =>
    Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
      (bCtrl.kernel (Sigma.mk (fe.emb.liftSite (.start β))
        (NodeReply.mask hA 0 sStamp ω.2.1, (fe.emb.hexp (.start β)).symm ▸ u)))
  have hν_eq_start : ∀ (x : ΩT × NodeTuple L.eFn) (u : Fin (2 ^ L.eFn startF)),
      Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
        (Feedback.likelihood (fun ω => NodeReply.mask hA 0 (L.stampFn startF) ω.2.1)
          (NodeReply.mask hA 0 (L.stampFn startF) x.1.2.1)
          (fun ω => treeTime ω.2.1 ω.2.2.1) (L.eFn startF) u) =
      ν_ρ x.1 (hstart_e ▸ u) := fun x u => by
    congr 1; funext ω'
    dsimp only [Feedback.likelihood, Feedback.Controls.kernel, bCtrl, treeControls]
    rw [fe.emb.hstamp (.start β), hstart_st]
    have hst_rfl : CtrlSite.stamp fe.emb.off (CtrlSite.start (core := core) (children := v.children) β) = sStamp := rfl
    rw [hst_rfl]
    split_ifs
    · have hcast : ∀ (e1 e2 e3 : ℕ) (h12 : e1 = e2) (h32 : e3 = e2) (t : ℝ) (w : Fin (2 ^ e1)),
          hatWeight e1 t w = hatWeight e3 t (h32.symm ▸ (h12 ▸ w)) := by rintro _ _ _ rfl rfl _ _; rfl
      exact hcast _ _ _ hstart_e (fe.emb.hexp (.start β)) _ u
    · rfl
  let tailEval : ΩT → (∀ r : { r : Fin L.len // stopI.1 ≤ r.1 }, Fin (2 ^ L.eFn r.1)) → Fin d × Bool → ℝ :=
    fun ω tail =>
      if hlt : stopI.1 < L.len then
        Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
          (Feedback.likelihood (fun u => NodeReply.mask hA 0 (L.stampFn ⟨stopI.1, hlt⟩) u.2.1)
            (NodeReply.mask hA 0 (L.stampFn ⟨stopI.1, hlt⟩) ω.2.1)
            (fun u => treeTime u.2.1 u.2.2.1) (L.eFn ⟨stopI.1, hlt⟩) (tail ⟨⟨stopI.1, hlt⟩, le_rfl⟩))
      else Pi.single ω.2.2.2 (1 : ℝ)
  have htail_eq_μ : ∀ x : ΩT × NodeTuple L.eFn, tailEval x.1 (fun r => x.2 r.1) = C.μ stopI x := fun _ => rfl
  let C_p : ℝ := 2 * C_prior_final ^ (1 + logStar (2 + 2 * inp.q))
  have hCp_pos : 0 < C_p := by have := C_prior_final_ge_one; positivity
  let WitPred : ΩT → ℝ → (Fin d × Bool → ℝ) → (Fin (2 ^ sExp) × (Fin inp.n_v → ℝ) × (Fin (inp.m + core.data.k) → ℝ)) → Prop :=
    fun ω t μ w =>
      (∀ j, j ∉ core.bandCols β → w.2.1 j = 0) ∧
      (∑ j ∈ core.bandCols β, |w.2.1 j| ≤ C_fill_l1) ∧
      (1 / 3 : ℝ) ≤ hatWeight sExp t w.1 ∧
      w.2.2 ∈ H_f ∧
      augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) -
        ((∑ j ∈ core.bandCols β, w.2.1 j • core.vHat j) + w.2.2) ∈ H_g ∧
      extSeminorm core.Ehat w.2.2 ≤ bandT inp.q ∧
      |dotProduct (lawMean μ - lawMean (ν_ρ ω w.1)) (core.Ehat.V.mulVec w.2.2)| ≤
        (C_p / Real.sqrt (d : ℝ)) * costCb core.Ehat (classB core.l) H_f H_g (ν_ρ ω w.1) μ
  have hex_wit : ∀ (ω : ΩT) (J : NodeTuple L.eFn),
      0 < ρ ω * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J →
      let t := stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J stopI
      (∃ w, WitPred ω t (C.μ stopI (ω, J)) w) ∧
      extSeminorm core.Ehat (augJoin 0 (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)) ≤
        (bandT inp.q) ^ (17 : ℕ) := fun ω J hpos => by
    intro t
    have hρ_pos : 0 < ρ ω := by
      by_contra hle; push Not at hle
      have h0 : ρ ω = 0 := le_antisymm hle (hρ.1 ω); rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hch_pos : 0 < hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J := by
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (hatChainProb_nonneg ..); rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have ht01 : 0 ≤ t ∧ t ≤ 1 := by
      dsimp only [t]; unfold stageTime
      split_ifs with hlt
      · exact ⟨by unfold dyadicNode; positivity, by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (J _).2.le⟩
      · exact hτ01 ω hρ_pos
    have hpos_nodes : ∀ u : Fin (2 ^ sExp), (1 / 3 : ℝ) ≤ hatWeight sExp t u →
        0 < hatWeight sExp (treeTime ω.2.1 ω.2.2.1) u := fun u hu => by
      have hu_pos : 0 < hatWeight sExp t u := by linarith only [hu]
      cases hsc : core.bandBdryScale β with
      | zero =>
          have hsc' : (items[iC.1]'iC.2).eScale = .zero := by rw [hitem_eq]; exact hsc
          have heq : 2 * iC.1 + 1 = L.len := DisjointInterval.buildList_stop_zero items hpair iC hsc'
          have ht_eq : t = treeTime ω.2.1 ω.2.2.1 := by
            dsimp only [t]; unfold stageTime; rw [dite_eq_right (by dsimp only [stopI]; omega)]
          rwa [← ht_eq]
      | dyadic j_bdry =>
          have hsc' : (items[iC.1]'iC.2).eScale = .dyadic j_bdry := by rw [hitem_eq]; exact hsc
          obtain ⟨hlt, hget⟩ := DisjointInterval.buildList_get_stop_dyadic items hpair iC j_bdry hsc'
          let jF : Fin L.len := ⟨2 * iC.1 + 1, hlt⟩
          have he_eq : L.eFn jF = j_bdry := congrArg DisclosureStage.exp hget
          have hle : sExp ≤ j_bdry := by
            have h1 := pb.toBdryInterval.hexp
            dsimp only [PackedClassBand.toBdryInterval] at h1
            rw [hsc] at h1; exact h1
          have hwp := hatWeight_pos_of_chain_pos L.eFn_mono hch_pos jF
          have hlt' : stopI.1 < L.len := hlt
          have ht_eq : t = dyadicNode j_bdry (he_eq ▸ J jF) := by
            dsimp only [t]; unfold stageTime; rw [dite_eq_left hlt']
            have hc : ∀ (e1 e2 : ℕ) (h : e1 = e2) (k : Fin (2 ^ e1)),
                dyadicNode e1 k = dyadicNode e2 (h ▸ k) := by rintro _ _ rfl _; rfl
            exact hc _ _ he_eq (J jF)
          have hwp' : 0 < hatWeight j_bdry (treeTime ω.2.1 ω.2.2.1) (he_eq ▸ J jF) := by
            have hc : ∀ (e1 e2 : ℕ) (h : e1 = e2) (y : ℝ) (k : Fin (2 ^ e1)),
                hatWeight e1 y k = hatWeight e2 y (h ▸ k) := by rintro _ _ rfl _ _; rfl
            rwa [← hc _ _ he_eq]
          rw [ht_eq] at hu_pos
          exact hatWeight_pos_of_dyadic_pos hle hwp' hu_pos
    have hμ_p : IsProbVec (C.μ stopI (ω, J)) := C.mart.prob stopI (ω, J)
    obtain ⟨cInd, node, e, hc0, hc1, hw_ge, heF, hmod, hsem_e, hpair_e⟩ :=
      consistent_bandR_witness fe.emb β hρ hs hρ_pos ht01.1 ht01.2 hpos_nodes hμ_p
    obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
    have hR_sem := ((fe.emb.hcert σ hσ ω.1).1 β).hbandR_decomp t ht01.1 ht01.2
    rw [hplay] at hR_sem
    exact ⟨⟨(node, cInd, e), hc0, hc1, hw_ge, heF, hmod, hsem_e, hpair_e⟩, hR_sem.2.1⟩
  let μOfTime : ΩT → ℝ → Fin d × Bool → ℝ := fun ω t =>
    if hlt : stopI.1 < L.len then
      let jF : Fin L.len := ⟨stopI.1, hlt⟩
      if hk : ∃ k : Fin (2 ^ L.eFn jF), dyadicNode (L.eFn jF) k = t then
        Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
          (Feedback.likelihood (fun u => NodeReply.mask hA 0 (L.stampFn jF) u.2.1)
            (NodeReply.mask hA 0 (L.stampFn jF) ω.2.1)
            (fun u => treeTime u.2.1 u.2.2.1) (L.eFn jF) (Classical.choose hk))
      else Pi.single ω.2.2.2 (1 : ℝ)
    else Pi.single ω.2.2.2 (1 : ℝ)
  have hμOfTime_eq : ∀ x : ΩT × NodeTuple L.eFn,
      μOfTime x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI) = C.μ stopI x := fun x => by
    dsimp only [μOfTime]; unfold stageTime
    by_cases hlt : stopI.1 < L.len
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have hex : ∃ k : Fin (2 ^ L.eFn ⟨stopI.1, hlt⟩), dyadicNode (L.eFn ⟨stopI.1, hlt⟩) k =
          dyadicNode (L.eFn ⟨stopI.1, hlt⟩) (x.2 ⟨stopI.1, hlt⟩) := ⟨x.2 ⟨stopI.1, hlt⟩, rfl⟩
      rw [dite_eq_left hex]
      have hk_eq : Classical.choose hex = x.2 ⟨stopI.1, hlt⟩ := by
        have h := Classical.choose_spec hex
        unfold dyadicNode at h
        have hpos : (2 : ℝ) ^ L.eFn ⟨stopI.1, hlt⟩ ≠ 0 := by positivity
        exact Fin.ext (Nat.cast_injective ((div_left_inj' hpos).mp h))
      rw [hk_eq]
      change _ = (if h : stopI.1 < L.len then _ else _); rw [dite_eq_left hlt]
    · rw [dite_eq_right hlt]
      change _ = (if h : stopI.1 < L.len then _ else _); rw [dite_eq_right hlt]
  let getNode' : ΩT → ℝ → Fin (2 ^ L.eFn startF) := fun ω t =>
    if h : ∃ w, WitPred ω t (μOfTime ω t) w then hstart_e.symm ▸ (Classical.choose h).1
    else ⟨0, pow_pos (by decide) _⟩
  let gTerm : ΩT → (∀ r : { r : Fin L.len // stopI.1 ≤ r.1 }, Fin (2 ^ L.eFn r.1)) → Fin (2 ^ L.eFn startF) → ℝ :=
    fun ω tail u =>
      let lam := ν_ρ ω (hstart_e ▸ u)
      let μ := tailEval ω tail
      (C_p / Real.sqrt (d : ℝ)) *
        (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) +
          classB l * ((extGamma core.Ehat H_a (lawU lam) - extGamma core.Ehat H_g (lawU lam)) + priceEntropy lam μ)) +
      bandT inp.q * dualNormK core.Ehat H_a (lawMean lam)
  have hg_nn : ∀ ω tail u, 0 ≤ gTerm ω tail u := fun ω tail u => by
    dsimp only [gTerm]
    have hlam_p : IsProbVec (ν_ρ ω (hstart_e ▸ u)) :=
      Feedback.posterior_prob hν₀ _ hρ (fun u' => bCtrl.nonneg u'.2.1 u'.2.2.1 _)
    have hμ_p : IsProbVec (tailEval ω tail) := by
      dsimp only [tailEval]; split_ifs
      · exact Feedback.posterior_prob hν₀ _ hρ (fun ω' => Feedback.likelihood_nn _ _ _ _ _ ω')
      · exact ⟨fun x => by by_cases hx : x = ω.2.2.2 <;> simp [hx], by simp⟩
    have hu : ∀ j, 1 ≤ lawU (ν_ρ ω (hstart_e ▸ u)) j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
    have hG := (extGamma_mono_subspace hd core.Ehat hGA hu).1
    have hE := priceEntropy_nonneg hlam_p hμ_p
    have hd_nn := dualNormK_nonneg hPosA (lawMean (ν_ρ ω (hstart_e ▸ u)))
    have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
    have h1 : 0 ≤ 2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) +
        classB l * ((extGamma core.Ehat H_a (lawU (ν_ρ ω (hstart_e ▸ u))) -
          extGamma core.Ehat H_g (lawU (ν_ρ ω (hstart_e ▸ u)))) + priceEntropy (ν_ρ ω (hstart_e ▸ u)) (tailEval ω tail)) :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two hcb_nn) (Nat.cast_nonneg _))
        (mul_nonneg hb_pos.le (by linarith only [hG, hE]))
    exact add_nonneg (mul_nonneg (div_nonneg hCp_pos.le (Real.sqrt_nonneg _)) h1) (mul_nonneg hT_nn hd_nn)
  have hpt : ∀ x : ΩT × NodeTuple L.eFn,
      (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
          (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))))| ≤
      (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        (gTerm x.1 (fun k => x.2 k.1) (getNode' x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)) +
         ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
           ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
             (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
             priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) +
         (50 * (2 * C_fill_l1)) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) +
         (51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ)) * dualNormK core.Ehat H_g (lawMean (C.μ stopI x))) := fun x => by
    by_cases hp0 : ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 = 0
    · rw [hp0, zero_mul, zero_mul]
    · have hpos : 0 < ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 :=
        lt_of_le_of_ne (hF_nn x) (Ne.symm hp0)
      obtain ⟨hw_ex0, hsem0⟩ := hex_wit x.1 x.2 hpos
      let t := stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI
      have hw_ex : ∃ w, WitPred x.1 t (μOfTime x.1 t) w := by rwa [hμOfTime_eq x]
      let w := Classical.choose hw_ex
      have hw_spec : WitPred x.1 t (C.μ stopI x) w := by
        rw [← hμOfTime_eq x]; exact Classical.choose_spec hw_ex
      have hget : hstart_e ▸ getNode' x.1 t = w.1 := by
        dsimp only [getNode', w]; rw [dite_eq_left hw_ex]
        have hc : ∀ (e1 e2 : ℕ) (h : e1 = e2) (k : Fin (2 ^ e2)), h ▸ (h.symm ▸ k) = k := by rintro _ _ rfl _; rfl
        exact hc _ _ hstart_e _
      let w_ind : Fin (inp.m + core.data.k) → ℝ := ∑ j ∈ core.bandCols β, w.2.1 j • core.vHat j
      let e_vec : Fin (inp.m + core.data.k) → ℝ := w.2.2
      let rem : Fin (inp.m + core.data.k) → ℝ :=
        augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t) - (w_ind + e_vec)
      have hsplit : augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t) =
          e_vec + w_ind + rem := by dsimp only [rem]; abel
      have hμ_p : IsProbVec (C.μ stopI x) := C.mart.prob stopI x
      have hlam_p : IsProbVec (C.μ startI x) := C.mart.prob startI x
      have hν_p : IsProbVec (ν_ρ x.1 w.1) :=
        Feedback.posterior_prob hν₀ _ hρ (fun u' => bCtrl.nonneg u'.2.1 u'.2.2.1 _)
      -- (1) Bound `e_vec` via `gTerm`:
      have he_bd : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec e_vec)| ≤
          gTerm x.1 (fun k => x.2 k.1) (getNode' x.1 t) := by
        have hsp : dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec e_vec) =
            dotProduct (lawMean (C.μ stopI x) - lawMean (ν_ρ x.1 w.1)) (core.Ehat.V.mulVec e_vec) +
            dotProduct (lawMean (ν_ρ x.1 w.1)) (core.Ehat.V.mulVec e_vec) := by rw [sub_dotProduct]; ring
        have h1 := hw_spec.2.2.2.2.2.2
        rw [hvl] at h1
        have hcb := costCb_le_of_le_one hd core.Ehat hb_pos hb_le1 hGF hν_p hμ_p
        have hfr : (Module.finrank ℝ H_f : ℝ) - (Module.finrank ℝ H_g : ℝ) = (corRank : ℝ) :=
          finrank_sub_eq_finrank_inf_orth hGF
        rw [hfr] at hcb
        have hu_ν : ∀ j, 1 ≤ lawU (ν_ρ x.1 w.1) j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν_p.1 (j, true)) (hν_p.1 (j, false)))]
        have hGfa : extGamma core.Ehat H_f (lawU (ν_ρ x.1 w.1)) ≤ extGamma core.Ehat H_a (lawU (ν_ρ x.1 w.1)) :=
          (extGamma_mono_subspace hd core.Ehat hFA hu_ν).1
        have hcb' : costCb core.Ehat (classB l) H_f H_g (ν_ρ x.1 w.1) (C.μ stopI x) ≤
            2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) +
              classB l * ((extGamma core.Ehat H_a (lawU (ν_ρ x.1 w.1)) - extGamma core.Ehat H_g (lawU (ν_ρ x.1 w.1))) +
                priceEntropy (ν_ρ x.1 w.1) (C.μ stopI x)) := by
          have := mul_le_mul_of_nonneg_left (show (extGamma core.Ehat H_f (lawU (ν_ρ x.1 w.1)) - extGamma core.Ehat H_g (lawU (ν_ρ x.1 w.1))) +
              priceEntropy (ν_ρ x.1 w.1) (C.μ stopI x) ≤
              (extGamma core.Ehat H_a (lawU (ν_ρ x.1 w.1)) - extGamma core.Ehat H_g (lawU (ν_ρ x.1 w.1))) +
              priceEntropy (ν_ρ x.1 w.1) (C.μ stopI x) by linarith only [hGfa]) hb_pos.le
          linarith only [hcb, this]
        have h1' := h1.trans (mul_le_mul_of_nonneg_left hcb' (div_nonneg hCp_pos.le (Real.sqrt_nonneg _)))
        have h2 : |dotProduct (lawMean (ν_ρ x.1 w.1)) (core.Ehat.V.mulVec e_vec)| ≤
            bandT inp.q * dualNormK core.Ehat H_a (lawMean (ν_ρ x.1 w.1)) :=
          (abs_dotProduct_le_dualNormK hPosA _ (hFA hw_spec.2.2.2.1)).trans
            (mul_le_mul_of_nonneg_right hw_spec.2.2.2.2.2.1 (dualNormK_nonneg hPosA _))
        rw [hsp]
        have htri := abs_add_le (dotProduct (lawMean (C.μ stopI x) - lawMean (ν_ρ x.1 w.1)) (core.Ehat.V.mulVec e_vec))
          (dotProduct (lawMean (ν_ρ x.1 w.1)) (core.Ehat.V.mulVec e_vec))
        dsimp only [gTerm]; rw [hget, htail_eq_μ]
        linarith only [htri, h1', h2]
      -- (2) Bound `w_ind` via `eq_projection_single`:
      have hw_Ha : w_ind ∈ H_a := Submodule.sum_mem H_a fun j hj => H_a.smul_mem _ (core.vHat_mem_bandHa β hj)
      have hCfill_nn : 0 ≤ 2 * C_fill_l1 := by unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
      have hw_star : extStarNorm core.Ehat w_ind ≤ 2 * C_fill_l1 := by
        have hsub := extStarNorm_sum_le core.Ehat (core.bandCols β) (fun j => w.2.1 j • core.vHat j)
        have hsum1 : (∑ j ∈ core.bandCols β, extStarNorm core.Ehat (w.2.1 j • core.vHat j)) ≤
            ∑ j ∈ core.bandCols β, |w.2.1 j| * 2 :=
          Finset.sum_le_sum fun j _ => by
            rw [(extStarNorm_props core.Ehat).2.1]
            exact mul_le_mul_of_nonneg_left (core.vHat_norm_le_two j) (abs_nonneg _)
        rw [← Finset.sum_mul] at hsum1
        linarith only [hsub, hsum1, hw_spec.2.1]
      have hwind_bd : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind)| ≤
          ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
            ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) +
          50 * (2 * C_fill_l1) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) +
          51 * (2 * C_fill_l1) * dualNormK core.Ehat H_g (lawMean (C.μ stopI x)) := by
        have h1 := eq_projection_single hd core.Ehat hGA hPosA hb_lo hb_le1 hlam_p hμ_p hw_Ha hCfill_nn hw_star
        have hu : ∀ j, 1 ≤ lawU (C.μ startI x) j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
        have h1s : (C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_a (lawU (C.μ startI x)) := by
          have h := hgs.1 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
        have h2s : (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_g (lawU (C.μ startI x)) := by
          have h := hgs.2 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
        have hcost : costIb core.Ehat (classB l) H_a H_g (C.μ startI x) (C.μ stopI x) =
            (classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)) := by
          unfold costIb; rw [h1s, h2s]; rfl
        rw [hcost] at h1
        have hrew : (10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) *
            ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) / Real.sqrt (d : ℝ) =
          ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
            ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) := by ring
        linarith only [h1, hrew]
      -- (3) Bound `rem ∈ H_g`:
      have hrem_sem : extSeminorm core.Ehat rem ≤ (bandT inp.q) ^ (18 : ℕ) := by
        have hw_sem : extSeminorm core.Ehat w_ind ≤ 2 * C_fill_l1 := (le_max_right _ _).trans hw_star
        have hsub1 : extSeminorm core.Ehat rem ≤
            extSeminorm core.Ehat (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t)) +
            extSeminorm core.Ehat w_ind + extSeminorm core.Ehat e_vec := by
          dsimp only [rem]; rw [sub_eq_add_neg]
          have h1 := (extSeminorm_props core.Ehat).2.2.2.2.1
            (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t))
            (-(w_ind + e_vec))
          rw [(extSeminorm_props core.Ehat).2.2.1] at h1
          have h2 := (extSeminorm_props core.Ehat).2.2.2.2.1 w_ind e_vec
          linarith only [h1, h2]
        have hT1 : bandT inp.q ≤ (bandT inp.q) ^ (17 : ℕ) := le_self_pow₀ hT_ge1 (by omega)
        have hcf : 2 * C_fill_l1 ≤ 2 * (bandT inp.q) ^ (17 : ℕ) := by
          linarith only [hdom.2.2.2.2.2.2, hT1]
        have hpow18 : 4 * (bandT inp.q) ^ (17 : ℕ) ≤ (bandT inp.q) ^ (18 : ℕ) := by
          rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 17]
        linarith only [hsub1, hsem0, hw_sem, hw_spec.2.2.2.2.2.1, hT1, hcf, hpow18]
      have hrem_bd : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| ≤
          (bandT inp.q) ^ (18 : ℕ) * dualNormK core.Ehat H_g (lawMean (C.μ stopI x)) :=
        (abs_dotProduct_le_dualNormK hPosG _ hw_spec.2.2.2.2.1).trans
          (mul_le_mul_of_nonneg_right hrem_sem (dualNormK_nonneg hPosG _))
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
      have htri1 : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec e_vec) +
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind) +
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| ≤
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec e_vec)| +
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind)| +
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri1, he_bd, hwind_bd, hrem_bd]
  have hfac3 : (∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1)
            (getNode' x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))) ≤
      3 * ∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1) (x.2 startF) := by
    refine hatChainProb_factor3_any hρ (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn L.eFn_mono
      startF stopI (by dsimp only [startF, stopI]; omega) getNode' ?_ gTerm hg_nn
    intro ω J hpos
    obtain ⟨hw_ex0, _⟩ := hex_wit ω J hpos
    have hw_ex : ∃ w, WitPred ω (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J stopI)
        (μOfTime ω (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J stopI)) w := by
      rwa [hμOfTime_eq (ω, J)]
    dsimp only [getNode']; rw [dite_eq_left hw_ex]
    have hcast : ∀ (e1 e2 : ℕ) (h : e1 = e2) (y : ℝ) (k : Fin (2 ^ e2)),
        hatWeight e1 y (h.symm ▸ k) = hatWeight e2 y k := by rintro _ _ rfl _ _; rfl
    rw [hcast _ _ hstart_e]
    exact (Classical.choose_spec hw_ex).2.2.1
  have hstart_eq := DisjointInterval.expect_start_sublinear (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC (dualNormK_sublinear hPosA)
  have hstop_eq := DisjointInterval.expect_stop_sublinear (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC (dualNormK_sublinear hPosG)
  rw [hitem_eq] at hstart_eq hstop_eq
  dsimp only [PackedClassBand.toBdryInterval] at hstart_eq hstop_eq
  have hg_eval : (∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1) (x.2 startF)) =
      (C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) + classB l * DisjointInterval.intervalCost C iC) +
      bandT inp.q * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) := by
    have hpt_eq : ∀ x : ΩT × NodeTuple L.eFn,
        gTerm x.1 (fun k => x.2 k.1) (x.2 startF) =
        ((C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ)) +
         (C_p / Real.sqrt (d : ℝ)) * (classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
           (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
           priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)))) +
        bandT inp.q * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) := fun x => by
      have hμs : C.μ startI x = ν_ρ x.1 (hstart_e ▸ x.2 startF) := by
        have h1 : C.μ startI x = Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
            (Feedback.likelihood (fun ω => NodeReply.mask hA 0 (L.stampFn startF) ω.2.1)
              (NodeReply.mask hA 0 (L.stampFn startF) x.1.2.1)
              (fun ω => treeTime ω.2.1 ω.2.2.1) (L.eFn startF) (x.2 startF)) := by
          have hlt' : startI.1 < L.len := hstart_lt
          change (if h : startI.1 < L.len then _ else _) = _; rw [dite_eq_left hlt']
        rw [h1, hν_eq_start]
      have hlam_p : IsProbVec (C.μ startI x) := C.mart.prob startI x
      have hu : ∀ j, 1 ≤ lawU (C.μ startI x) j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
      have h1s : (C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_a (lawU (C.μ startI x)) := by
        have h := hgs.1 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
      have h2s : (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_g (lawU (C.μ startI x)) := by
        have h := hgs.2 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
      have hpe : priceEntropy (C.μ startI x) (C.μ stopI x) =
          priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x) := rfl
      dsimp only [gTerm]; rw [← hμs, htail_eq_μ, h1s, h2s, hpe]; ring
    have hsplit3 : (∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            gTerm x.1 (fun k => x.2 k.1) (x.2 startF)) =
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ)))) +
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((C_p / Real.sqrt (d : ℝ)) * (classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
            (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
            priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) +
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (bandT inp.q * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hpt_eq x]; ring
    have h1 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        ((C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ)))) =
        (C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ)) := by
      rw [← Finset.sum_mul, hF_sum1, one_mul]
    have h2 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        ((C_p / Real.sqrt (d : ℝ)) * (classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
          (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
          priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
        (C_p / Real.sqrt (d : ℝ)) * (classB l * DisjointInterval.intervalCost C iC) := by
      unfold DisjointInterval.intervalCost
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      have hFp : C.F.p x = ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 := rfl
      rw [hFp]; ring
    have h3 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        (bandT inp.q * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) =
        bandT inp.q * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) := by
      rw [← hstart_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    rw [hsplit3, h1, h2, h3]; ring
  have hsum_all : |∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
            (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))))| ≤
      3 * ((C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) + classB l * DisjointInterval.intervalCost C iC) +
        bandT inp.q * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA)) +
      ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
        ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) +
      (50 * (2 * C_fill_l1)) * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) +
      (51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ)) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1) (core.bandBdryScale β) (dualNormK_sublinear hPosG) := by
    have h1 : |∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
              (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))))| ≤
        ∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
              (augJoin 0 (bandR hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hF_nn x)])
    have hsum4 : ∀ f1 f2 f3 f4 : ΩT × NodeTuple L.eFn → ℝ,
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * (f1 x + f2 x + f3 x + f4 x)) =
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f1 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f2 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f3 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f4 x) := fun f1 f2 f3 f4 => by
      simp_rw [mul_add, Finset.sum_add_distrib]
    refine h1.trans ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
    rw [hsum4]
    have hfac3' := hfac3.trans_eq (congrArg (3 * ·) hg_eval)
    have hwind_sum : (∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
              ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
        ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) := by
      have hs2 : (∑ x : ΩT × NodeTuple L.eFn,
            (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
              (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
                ((classB l) ^ (-2 : ℤ) + classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                  (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                  priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
          (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) * (classB l) ^ (-2 : ℤ))) +
          (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
              (classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have ha : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) * (classB l) ^ (-2 : ℤ))) =
          ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) * (classB l) ^ (-2 : ℤ) := by
        rw [← Finset.sum_mul, hF_sum1, one_mul]
      have hb : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
            (classB l * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
          ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) * (classB l * DisjointInterval.intervalCost C iC) := by
        unfold DisjointInterval.intervalCost
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        have hFp : C.F.p x = ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 := rfl
        rw [hFp]; ring
      rw [hs2, ha, hb]; ring
    have hHa_sum : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((50 * (2 * C_fill_l1)) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) =
        (50 * (2 * C_fill_l1)) * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) := by
      rw [← hstart_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    have hHg_sum : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ)) * dualNormK core.Ehat H_g (lawMean (C.μ stopI x)))) =
        (51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ)) *
          scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
            (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1) (core.bandBdryScale β) (dualNormK_sublinear hPosG) := by
      rw [← hstop_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    exact add_le_add (add_le_add (add_le_add hfac3' hwind_sum.le) hHa_sum.le) hHg_sum.le
  -- Bound cost part & projection part cleanly:
  have hcost_part : 3 * ((C_p / Real.sqrt (d : ℝ)) * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) + classB l * DisjointInterval.intervalCost C iC)) +
      ((10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) / Real.sqrt (d : ℝ)) *
        ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) ≤
      (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) *
        C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
        ((classB l) ^ (-2 : ℤ) * ((corRank : ℝ) + 1) + classB l * DisjointInterval.intervalCost C iC) /
        Real.sqrt (d : ℝ) := by
    have hq_hi : inp.q < 2 ^ (l + 1) := by have := core.hl_hi; rwa [hvl] at this
    have hCp_cls : C_p ≤ 2 * C_prior_final * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
      dsimp only [C_p]; have := C_prior_final_pow_le_class hq_hi; linarith only [this]
    have hP_ge1 : 1 ≤ C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := one_le_pow₀ C_prior_final_ge_one
    have hP_nn : 0 ≤ C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by linarith only [hP_ge1]
    have hPf_nn : 0 ≤ C_prior_final := by linarith only [C_prior_final_ge_one]
    have hCf_nn : 0 ≤ C_fill_l1 := by unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
    have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
    have hcr_nn : 0 ≤ (corRank : ℝ) := Nat.cast_nonneg _
    have hA_le : 6 * C_p ≤ (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
      have h1 : 6 * C_p ≤ 12 * C_prior_final * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by linarith only [hCp_cls]
      nlinarith only [h1, hCf_nn, hP_nn]
    have hB_le : 3 * C_p + 2 * 10 ^ (30 : ℕ) * C_fill_l1 ≤
        (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
      have h1 : 3 * C_p ≤ 6 * C_prior_final * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by linarith only [hCp_cls]
      have h2 : 2 * 10 ^ (30 : ℕ) * C_fill_l1 ≤ 2 * 10 ^ (30 : ℕ) * C_fill_l1 * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) :=
        le_mul_of_one_le_right (by positivity) hP_ge1
      nlinarith only [h1, h2, hPf_nn, hP_nn]
    have hC_le : 2 * 10 ^ (30 : ℕ) * C_fill_l1 ≤
        (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) := by
      have h2 : 2 * 10 ^ (30 : ℕ) * C_fill_l1 ≤ 2 * 10 ^ (30 : ℕ) * C_fill_l1 * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) :=
        le_mul_of_one_le_right (by positivity) hP_ge1
      nlinarith only [h2, hPf_nn, hP_nn]
    have hcost_nn : 0 ≤ DisjointInterval.intervalCost C iC := by
      unfold DisjointInterval.intervalCost
      refine Finset.sum_nonneg fun x _ => mul_nonneg (C.F.hp_nn x)
        (add_nonneg ?_ (priceEntropy_nonneg (C.mart.prob _ x) (C.mart.prob _ x)))
      have hlam_p := C.mart.prob (C.start iC) x
      have hu : ∀ j, 1 ≤ lawU (C.μ (C.start iC) x) j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
      have h1s := hgs.1 x (lawU (C.μ (C.start iC) x)) hu; rw [hitem_eq] at h1s
      have h2s := hgs.2 x (lawU (C.μ (C.start iC) x)) hu; rw [hitem_eq] at h2s
      rw [h1s, h2s]; exact sub_nonneg.mpr (extGamma_mono_subspace hd core.Ehat hGA hu).1
    have hnum : 3 * (C_p * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) + classB l * DisjointInterval.intervalCost C iC)) +
        (10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC) ≤
        (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
          ((classB l) ^ (-2 : ℤ) * ((corRank : ℝ) + 1) + classB l * DisjointInterval.intervalCost C iC) := by
      have ht1 := mul_le_mul_of_nonneg_right hA_le (mul_nonneg hcb_nn hcr_nn)
      have ht2 := mul_le_mul_of_nonneg_right hC_le hcb_nn
      have ht3 := mul_le_mul_of_nonneg_right hB_le (mul_nonneg hb_pos.le hcost_nn)
      linarith only [ht1, ht2, ht3]
    calc _ = (3 * (C_p * (2 * (classB l) ^ (-2 : ℤ) * (corRank : ℝ) + classB l * DisjointInterval.intervalCost C iC)) +
          (10 : ℝ) ^ (30 : ℕ) * (2 * C_fill_l1) * ((classB l) ^ (-2 : ℤ) + classB l * DisjointInterval.intervalCost C iC)) /
          Real.sqrt (d : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  have hproj_part : (3 * bandT inp.q + 50 * (2 * C_fill_l1)) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) +
      (51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ)) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1) (core.bandBdryScale β) (dualNormK_sublinear hPosG) ≤
      (bandT inp.q) ^ (23 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
    have hst_start_le : sStamp ≤ fe.outStamp := by
      have h1 := bandAfterStamp_le_end core v.children fe.emb.off β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
      have h2 := fe.hoff_le_out
      dsimp only [sStamp, core, fe] at h1 h2 ⊢
      omega
    have hsc_start_le : (DyadicScale.dyadic sExp).le inp.h_star := by
      cases hst : inp.h_star with
      | zero => trivial
      | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
    have hst_exit_le : pb.exitStamp ≤ fe.outStamp := by
      unfold PackedClassBand.exitStamp
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core v.children fe.emb.off β hβ]
        exact (bandAfterStamp_le_end core v.children fe.emb.off β).trans fe.hoff_le_out
      · exact le_rfl
    have hsc_bdry_le : (core.bandBdryScale β).le inp.h_star := by
      by_cases hβ : β.1 + 1 < core.D.numBands
      · rw [core.bandBdryScale_eq_dyadic β hβ]
        cases hst : inp.h_star with
        | zero => trivial
        | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
      · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
        have hEq : core.bandBdryScale β = inp.h_star := by unfold NodeCore.bandBdryScale; rw [hnxt]
        rw [hEq]; exact DyadicScale.le_refl _
    have hHa_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
      (dualNormK_aug_scaleExp_le hρ fe (bandSuppA core.D β) hPosA _ hst_start_le _ hsc_start_le).trans
        (mul_le_mul_of_nonneg_left (add_le_add (start_bandProjNorm_le_nodeB hρ fe β) le_rfl) (pow_nonneg hT_nn _))
    have hHg_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1) (core.bandBdryScale β) (dualNormK_sublinear hPosG) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
      (dualNormK_aug_scaleExp_le hρ fe (bandSuppG core.D β) hPosG _ hst_exit_le _ hsc_bdry_le).trans
        (mul_le_mul_of_nonneg_left (add_le_add (bdry_bandProjNorm_le_nodeB hρ fe β) le_rfl) (pow_nonneg hT_nn _))
    have hT1_18 : bandT inp.q ≤ (bandT inp.q) ^ (18 : ℕ) := le_self_pow₀ hT_ge1 (by omega)
    have h103 : 3 * bandT inp.q + 50 * (2 * C_fill_l1) ≤ (bandT inp.q) ^ (19 : ℕ) := by
      have h1 : 3 * bandT inp.q + 100 * C_fill_l1 ≤ 103 * bandT inp.q := by linarith only [hdom.2.2.2.2.2.2]
      have h103_le : (103 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
      have h2 : 103 * bandT inp.q ≤ (bandT inp.q) ^ (3 : ℕ) := by
        have := mul_le_mul_of_nonneg_right h103_le hT_nn
        linarith only [this, show (bandT inp.q) ^ (2 : ℕ) * bandT inp.q = (bandT inp.q) ^ (3 : ℕ) by ring]
      have h3 : (bandT inp.q) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (19 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
      linarith only [h1, h2, h3]
    have h102 : 51 * (2 * C_fill_l1) + (bandT inp.q) ^ (18 : ℕ) ≤ (bandT inp.q) ^ (19 : ℕ) := by
      have h102_le : (102 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
      have hcf_nn : 0 ≤ C_fill_l1 := by unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
      have h1 : 102 * C_fill_l1 ≤ (bandT inp.q) ^ (3 : ℕ) := by
        have := mul_le_mul h102_le hdom.2.2.2.2.2.2 hcf_nn (pow_nonneg hT_nn 2)
        linarith only [this, show (bandT inp.q) ^ (2 : ℕ) * bandT inp.q = (bandT inp.q) ^ (3 : ℕ) by ring]
      have h2 : (bandT inp.q) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (18 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
      have h3 : 2 * (bandT inp.q) ^ (18 : ℕ) ≤ (bandT inp.q) ^ (19 : ℕ) := by
        rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 18]
      linarith only [h1, h2, h3]
    have hHa_nn := scaleLawExp_nonneg hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 sStamp ω.2.1) (.dyadic sExp) (dualNormK_sublinear hPosA)
    have hHg_nn := scaleLawExp_nonneg hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 pb.exitStamp ω.2.1) (core.bandBdryScale β) (dualNormK_sublinear hPosG)
    have ha1 := (mul_le_mul_of_nonneg_right h103 hHa_nn).trans (mul_le_mul_of_nonneg_left hHa_le (pow_nonneg hT_nn _))
    have hg1 := (mul_le_mul_of_nonneg_right h102 hHg_nn).trans (mul_le_mul_of_nonneg_left hHg_le (pow_nonneg hT_nn _))
    have h22_23 : 2 * (bandT inp.q) ^ (22 : ℕ) ≤ (bandT inp.q) ^ (23 : ℕ) := by
      rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 22]
    have hsum_bj : (bandT inp.q) ^ (19 : ℕ) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) +
        (bandT inp.q) ^ (19 : ℕ) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) =
        (2 * (bandT inp.q) ^ (22 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by ring
    calc _ ≤ (2 * (bandT inp.q) ^ (22 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by linarith only [ha1, hg1, hsum_bj]
      _ ≤ (bandT inp.q) ^ (23 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := mul_le_mul_of_nonneg_right h22_23 hBJ_nn
  refine hsum_all.trans ?_
  dsimp only [inp, core, β, fe, corRank] at hcost_part hproj_part ⊢
  linarith only [hcost_part, hproj_part]

/-- **Master Bound 4 — Even/Odd `bandR` Parity Lists (`perClass l 2` & `perClass l 3`)**:
for each parity `par : Fin 2`, builds `C_par : Comparisons d` and bounds `∑_{v ∈ class l} ∑_{β % 2 = par} bandRPExp ρ v β`! -/
theorem class_bandR_parity_list_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (feRoot : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren))
    (l : ℕ) (par : Fin 2) :
    ∃ C_par : Comparisons d,
      |((feRoot.nodesInClass l).map fun v =>
        ∑ β ∈ Finset.univ.filter (fun β : Fin v.core.D.numBands => β.1 % 2 = par.1),
          bandRPExp ρ v β).sum| ≤
      (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) *
        C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
        ((classB l) ^ (-2 : ℤ) *
          ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ r => (r : ℝ)) +
           (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ))) +
         classB l * C_par.cost) / Real.sqrt (d : ℝ) +
      ((feRoot.nodesInClass l).map fun v =>
        (bandT v.inp.q) ^ (25 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  classical
  let ΩT := Feedback.Test d rootInp.n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let nodes := feRoot.nodesInClass l
  let pbs : List (PackedClassBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :=
    nodes.flatMap fun v =>
      ((List.finRange v.core.D.numBands).filter fun β => β.1 % 2 == par.1).map fun β => ⟨v, β⟩
  let items : List (DisjointInterval d) := pbs.map PackedClassBand.toBdryInterval
  have hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) := by
    rw [List.pairwise_map]
    refine pairwise_flatMap (fun v _ => ?_) ((feRoot.nodesInClass_spec l).2.imp ?_)
    · rw [List.pairwise_map]
      have hflt : ((List.finRange v.core.D.numBands).filter fun β => β.1 % 2 == par.1).Pairwise
          (fun β₁ β₂ => β₁.1 < β₂.1 ∧ β₁.1 % 2 = par.1 ∧ β₂.1 % 2 = par.1) := by
        have h1 : (List.finRange v.core.D.numBands).Pairwise (fun β₁ β₂ : Fin v.core.D.numBands => β₁.1 < β₂.1) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
        have h2 := h1.filter (fun β : Fin v.core.D.numBands => β.1 % 2 == par.1)
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab =>
          ⟨hab, by simpa using (List.mem_filter.mp ha).2, by simpa using (List.mem_filter.mp hb).2⟩) h2
      refine hflt.imp fun {β₁ β₂} ⟨hlt, hp1, hp2⟩ => ?_
      have h2 : β₁.1 + 2 ≤ β₂.1 := by omega
      have hβ₁ : β₁.1 + 1 < v.core.D.numBands := by omega
      have hβ₂ : β₁.1 + 2 < v.core.D.numBands := by omega
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · dsimp only [PackedClassBand.toBdryInterval, PackedClassBand.exitStamp]
        rw [dite_eq_left hβ₁]
        exact bandStartStamp_mono v.core v.children v.fe.emb.off (show (⟨β₁.1 + 1, hβ₁⟩ : Fin v.core.D.numBands).1 ≤ β₂.1 by dsimp only; omega)
      · dsimp only [PackedClassBand.toBdryInterval]
        rw [v.core.bandBdryScale_eq_dyadic β₁ hβ₁]
        exact (v.core.bandBdryEffExp_le_entryEffExp_add_two β₁ hβ₂).trans
          (effScaleExp_mono v.inp.h_star (v.core.bandEntryRawExp_mono (show (⟨β₁.1 + 2, hβ₂⟩ : Fin v.core.D.numBands).1 ≤ β₂.1 by dsimp only; omega)))
      · dsimp only [PackedClassBand.toBdryInterval]
        have hsub1 : bandSuppA v.core.D β₂ ⊆ bandSuppA v.core.D ⟨β₁.1 + 2, hβ₂⟩ := by
          unfold bandSuppA bandCutSupp
          have hws := v.core.D.winStart_mono (β₁ := ⟨β₁.1 + 2, hβ₂⟩) (β₂ := β₂) (by dsimp only; omega)
          intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
        have hsub : bandSuppA v.core.D β₂ ⊆ bandSuppG v.core.D β₁ :=
          hsub1.trans (v.core.bandSuppA_add_two_subset_bandSuppG β₁ hβ₂)
        exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat (augSubspace_mono le_rfl (coordSubspace_mono hsub)) hu
    · intro v₁ v₂ h12 pb₁ hpb₁ pb₂ hpb₂
      obtain ⟨β₁, _, rfl⟩ := List.mem_map.mp hpb₁
      obtain ⟨β₂, _, rfl⟩ := List.mem_map.mp hpb₂
      have hout1 : (PackedClassBand.mk v₁ β₁).exitStamp ≤ v₁.fe.outStamp := by
        unfold PackedClassBand.exitStamp
        split_ifs with hβ₁
        · rw [← bandAfterStamp_eq_nextStart v₁.core v₁.children v₁.fe.emb.off β₁ hβ₁]
          exact (bandAfterStamp_le_end v₁.core v₁.children v₁.fe.emb.off β₁).trans v₁.fe.hoff_le_out
        · exact le_rfl
      have hin2 : v₂.fe.inStamp ≤ SteinitzNode.bandStartStamp v₂.core v₂.children v₂.fe.emb.off β₂ :=
        v₂.fe.hin_le_off.trans (off_le_bandStartStamp v₂.core v₂.children v₂.fe.emb.off β₂)
      have hsc1 : (v₁.core.bandBdryScale β₁).le v₁.outScale := by
        dsimp only [PackedNode.outScale]
        by_cases hβ₁ : β₁.1 + 1 < v₁.core.D.numBands
        · rw [v₁.core.bandBdryScale_eq_dyadic β₁ hβ₁]
          cases hst : v₁.inp.h_star with
          | zero => trivial
          | dyadic jStar => change effScaleExp v₁.inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
        · have hnxt : (v₁.core.D.bands β₁).nextStart = none := by rw [v₁.core.D.nextStart_eq β₁, dite_eq_right hβ₁]
          have hEq : v₁.core.bandBdryScale β₁ = v₁.inp.h_star := by unfold NodeCore.bandBdryScale; rw [hnxt]
          rw [hEq]; exact DyadicScale.le_refl _
      have hsc2 : v₂.fe.inExp ≤ v₂.core.bandEntryEffExp β₂ :=
        (v₂.fe.hnonroot_in v₂.core v₂.children rfl).trans
          (effScaleExp_mono v₂.inp.h_star (v₂.core.bandEntryRawExp_mono (Nat.zero_le β₂.1)))
      refine ⟨hout1.trans (h12.1.trans hin2), DyadicScale.le_trans hsc1 (DyadicScale.le_trans h12.2.1 hsc2), fun u hu => ?_⟩
      have hp1 : (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K).val u ≤
          (PriceFunc.ofExtSpace hd v₁.core.Ehat (augSubspace v₁.inp.K (coordSubspace (bandSuppG v₁.core.D β₁)))).val u := by
        rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v₁.core hu]
        exact PriceFunc.ofExtSpace_mono_subspace hd v₁.core.Ehat (augSubspace_mono le_rfl bot_le) hu
      have hp2 : (PriceFunc.ofExtSpace hd v₂.core.Ehat (augSubspace v₂.inp.K (coordSubspace (bandSuppA v₂.core.D β₂)))).val u ≤
          (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H).val u :=
        PriceFunc.ofExtSpace_aug_le hd v₂.core (bandSuppA v₂.core.D β₂) hu
      exact hp2.trans ((h12.2.2 u hu).trans hp1)
  let C := DisjointInterval.toComparisons (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
  refine ⟨C, ?_⟩
  let C_R : ℝ := (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) *
    C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1)))
  have hCR_nn : 0 ≤ C_R := by
    have := C_prior_final_ge_one
    have : 0 ≤ C_fill_l1 := by unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
    positivity
  have hfilter_finRange : ∀ (n : ℕ) (p : Fin n → Bool) (f : Fin n → ℝ),
      (((List.finRange n).filter p).map f).sum = ∑ β ∈ Finset.univ.filter (fun β : Fin n => p β = true), f β := by
    intro n p f
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.sum_toFinset _ hnodup]
    congr 1; ext β; simp
  have hLHS_eq : ((nodes.map fun v =>
      ∑ β ∈ Finset.univ.filter (fun β : Fin v.core.D.numBands => β.1 % 2 = par.1), bandRPExp ρ v β).sum) =
      ∑ idx : Fin pbs.length, bandRPExp ρ (pbs[idx.1]'idx.2).node (pbs[idx.1]'idx.2).β := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange pbs.length).map (fun idx : Fin pbs.length => pbs[idx.1]'idx.2) = pbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange pbs.length).map fun idx : Fin pbs.length =>
        bandRPExp ρ (pbs[idx.1]'idx.2).node (pbs[idx.1]'idx.2).β) =
        pbs.map fun pb => bandRPExp ρ pb.node pb.β := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [pbs]
    have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [List.map_flatMap, hsum_flatMap]
    congr 1; refine List.map_congr_left fun v _ => ?_
    rw [List.map_map, hfilter_finRange]
    exact Finset.sum_congr (by ext β; simp) fun _ _ => rfl
  let eLen : Fin pbs.length ≃ Fin C.m := finCongr (by change pbs.length = items.length; simp [items])
  have hsum_cost : (∑ idx : Fin pbs.length, DisjointInterval.intervalCost C (eLen idx)) = C.cost := by
    rw [← DisjointInterval.sum_intervalCost_eq_cost C, ← eLen.sum_comp]
  have hlist_le : ∀ {α : Type} (xs : List α) (f g : α → ℝ), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro α xs f g hfg
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
  have hsum_rank : (∑ idx : Fin pbs.length,
      ((Module.finrank ℝ ↥(augSubspace (pbs[idx.1]'idx.2).node.inp.K
          (coordSubspace (bandSuppF (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)) ⊓
        euclidOrthComp (augSubspace (pbs[idx.1]'idx.2).node.inp.K
          (coordSubspace (bandSuppG (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)))) : ℝ) + 1)) ≤
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ r => (r : ℝ)) +
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) := by
    rw [← feRoot.sum_nodesInClass_eq_classSum l (fun _ _ r => (r : ℝ)),
      ← feRoot.sum_nodesInClass_eq_classSum l (fun _ b _ => (b : ℝ)), Fin.sum_univ_def]
    have hfin : (List.finRange pbs.length).map (fun idx : Fin pbs.length => pbs[idx.1]'idx.2) = pbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange pbs.length).map fun idx : Fin pbs.length =>
        ((Module.finrank ℝ ↥(augSubspace (pbs[idx.1]'idx.2).node.inp.K
            (coordSubspace (bandSuppF (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)) ⊓
          euclidOrthComp (augSubspace (pbs[idx.1]'idx.2).node.inp.K
            (coordSubspace (bandSuppG (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)))) : ℝ) + 1)) =
        pbs.map fun pb => (Module.finrank ℝ ↥(augSubspace pb.node.inp.K (coordSubspace (bandSuppF pb.node.core.D pb.β)) ⊓
          euclidOrthComp (augSubspace pb.node.inp.K (coordSubspace (bandSuppG pb.node.core.D pb.β)))) : ℝ) + 1 := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [pbs]
    have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [List.map_flatMap, hsum_flatMap]
    have hsum_add : ((nodes.map fun v => (v.core.boundaryRank : ℝ)).sum) +
        ((nodes.map fun v => (v.core.D.numBands : ℝ)).sum) =
        (nodes.map fun v => (v.core.boundaryRank : ℝ) + (v.core.D.numBands : ℝ)).sum := by
      clear * -; induction nodes with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
    rw [hsum_add]
    refine hlist_le nodes _ _ fun v _ => ?_
    rw [List.map_map, hfilter_finRange]
    have hsub : ∑ β ∈ Finset.univ.filter (fun β : Fin v.core.D.numBands => (β.1 % 2 == par.1) = true),
        ((Module.finrank ℝ ↥(augSubspace v.inp.K (coordSubspace (bandSuppF v.core.D β)) ⊓
          euclidOrthComp (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D β)))) : ℝ) + 1) ≤
        ∑ β : Fin v.core.D.numBands,
          ((Module.finrank ℝ ↥(augSubspace v.inp.K (coordSubspace (bandSuppF v.core.D β)) ⊓
            euclidOrthComp (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D β)))) : ℝ) + 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one
    refine hsub.trans_eq ?_
    rw [Finset.sum_add_distrib, v.core.sum_corridor_finrank_eq_boundaryRank]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_proj : (∑ idx : Fin pbs.length,
      (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (23 : ℕ) *
        (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) ≤
      (nodes.map fun v => (bandT v.inp.q) ^ (25 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange pbs.length).map (fun idx : Fin pbs.length => pbs[idx.1]'idx.2) = pbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hmap : ((List.finRange pbs.length).map fun idx : Fin pbs.length =>
        (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (23 : ℕ) *
          (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) =
        pbs.map fun pb => (bandT pb.node.inp.q) ^ (23 : ℕ) * (nodeB ρ pb.node.fe + nodeJ ρ pb.node.fe) := by
      conv_rhs => rw [← hfin, List.map_map]
      rfl
    rw [hmap]
    dsimp only [pbs]
    have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [List.map_flatMap, hsum_flatMap]
    refine hlist_le nodes _ _ fun v _ => ?_
    rw [List.map_map, hfilter_finRange]
    have hT_nn : 0 ≤ bandT v.inp.q := by linarith [(bandT_dominates_constants v.inp.hq).1]
    have hBJ_nn : 0 ≤ nodeB ρ v.fe + nodeJ ρ v.fe := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
    have hsub : ∑ _β ∈ Finset.univ.filter (fun β : Fin v.core.D.numBands => (β.1 % 2 == par.1) = true),
        (bandT v.inp.q) ^ (23 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) ≤
        ∑ _β : Fin v.core.D.numBands, (bandT v.inp.q) ^ (23 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (pow_nonneg hT_nn _) hBJ_nn
    refine hsub.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right v.core.numBands_le_bandT_sq (mul_nonneg (pow_nonneg hT_nn 23) hBJ_nn)
    linarith only [h1, show (bandT v.inp.q) ^ (2 : ℕ) * ((bandT v.inp.q) ^ (23 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) =
      (bandT v.inp.q) ^ (25 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) by ring]
  rw [hLHS_eq]
  calc |∑ idx : Fin pbs.length, bandRPExp ρ (pbs[idx.1]'idx.2).node (pbs[idx.1]'idx.2).β|
      ≤ ∑ idx : Fin pbs.length, |bandRPExp ρ (pbs[idx.1]'idx.2).node (pbs[idx.1]'idx.2).β| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin pbs.length,
          (C_R * ((classB l) ^ (-2 : ℤ) * ((Module.finrank ℝ ↥(augSubspace (pbs[idx.1]'idx.2).node.inp.K
              (coordSubspace (bandSuppF (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)) ⊓
            euclidOrthComp (augSubspace (pbs[idx.1]'idx.2).node.inp.K
              (coordSubspace (bandSuppG (pbs[idx.1]'idx.2).node.core.D (pbs[idx.1]'idx.2).β)))) : ℝ) + 1) +
            classB l * DisjointInterval.intervalCost C (eLen idx)) / Real.sqrt (d : ℝ) +
          (bandT (pbs[idx.1]'idx.2).node.inp.q) ^ (23 : ℕ) *
            (nodeB ρ (pbs[idx.1]'idx.2).node.fe + nodeJ ρ (pbs[idx.1]'idx.2).node.fe)) :=
        Finset.sum_le_sum fun idx _ => by
          have hv_mem : (pbs[idx.1]'idx.2).node ∈ feRoot.nodesInClass l := by
            have hpb_mem : pbs[idx.1]'idx.2 ∈ pbs := List.getElem_mem idx.2
            obtain ⟨v', hv', hβ'⟩ := List.mem_flatMap.mp hpb_mem
            obtain ⟨β', _, hEq⟩ := List.mem_map.mp hβ'
            have : (pbs[idx.1]'idx.2).node = v' := congrArg PackedClassBand.node hEq.symm
            rw [this]; exact hv'
          exact bandR_parity_item_bound hρ hs hτ01 l items hpair (eLen idx) (pbs[idx.1]'idx.2)
            (by simp [items, eLen]) (feRoot.mem_nodesInClass_l_eq l hv_mem)
    _ ≤ C_R * ((classB l) ^ (-2 : ℤ) *
            ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ r => (r : ℝ)) +
             (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ))) +
          classB l * C.cost) / Real.sqrt (d : ℝ) +
        (nodes.map fun v => (bandT v.inp.q) ^ (25 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ hsum_proj
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_cost]
        have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum_rank hcb_nn) le_rfl) hCR_nn)
          (Real.sqrt_nonneg _)

end SharpSteinitz
