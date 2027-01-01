module

public import SharpSteinitz.TreeDelayedLists

@[expose] public section

/-!
# Final Assembly (`TreeEstimates`): `ChargeTree` Realization, `Feedback.Controls.Estimates`, `SubdivisionEstimate`, and End-to-End `SpecGate` Proofs

Assembles all six per-class comparison lists (`perClass l 0..5`), the primary terminal-band list
(`primary`), the root residual bound (`≤ 1`), the direct `bandY` projection bound, and the exact
`ChargeTree` matching `b.projectionBill ν₀ ρ` to prove:
1. `tree_estimates : (treeControls A hA).Estimates (treeRule ...) v root.toSubdivTree C_est_master`
2. `subdivision_estimate : SubdivisionEstimate`
3. `thm_tracking : SpecGate.tracking`
4. `cor_sharp_orders : SpecGate.sharpOrders`
5. `cor_sharp_constant : SpecGate.sharpConstant`
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite
  instFintypeOptCase instDecidableEqOptCase

/-! ### Part 1: Elementary List & Cost Helpers -/

lemma Comparisons.cost_nonneg {d : ℕ} (a : Comparisons d) : 0 ≤ a.cost := by
  let _ : Fintype a.Ω := a.finite
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ =>
    mul_nonneg (a.F.hp_nn ω)
      (add_nonneg ?_ (priceEntropy_nonneg (a.mart.prob _ ω) (a.mart.prob _ ω)))
  have hu : ∀ j, 1 ≤ lawU (a.μ (a.start i) ω) j := fun j => by
    unfold lawU lawUnsigned
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (add_nonneg ((a.mart.prob (a.start i) ω).1 (j, true)) ((a.mart.prob (a.start i) ω).1 (j, false)))]
  have hdec : ∀ (s t : Fin (a.T + 1)), s ≤ t →
      (a.Γ t ω).val (lawU (a.μ (a.start i) ω)) ≤ (a.Γ s ω).val (lawU (a.μ (a.start i) ω)) := by
    intro s t hst
    rcases s with ⟨s, hs⟩; rcases t with ⟨t, ht⟩
    change s ≤ t at hst
    induction hst with
    | refl => exact le_rfl
    | @step m hm ih => exact (a.decreasing ⟨m, by omega⟩ ω _ hu).trans (ih (by omega))
  exact sub_nonneg.mpr (hdec _ _ (a.ordered i ω))

private lemma list_map_sum_nonneg {α : Type} (xs : List α) (f : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf x (List.mem_cons_self ..)) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private lemma list_map_sum_le {α : Type} (xs : List α) (f g : α → ℝ)
    (hfg : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))

private lemma list_map_add_sum {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_mul_sum {α : Type} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_flatMap_real {α : Type} (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-! ### Part 2: `ChargeTree` Construction, Validity, Penalty Identity, and Class Decomposition -/

section TreeAssembly

instance instDecidableIsLargeBandDim (q : ℕ) : Decidable (IsLargeBandDim q) :=
  Nat.decLe 10000 (Nat.log 2 (bandL q))

variable {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
variable {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
variable {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
  rootCore.childInput β = some cinp → SteinitzNode d cinp}
variable {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}

/-- Helper: `fe.nodesInClass l = []` whenever `t.rootClass < l`. -/
private lemma nodesInClass_eq_nil_of_lt (l : ℕ) :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      t.rootClass < l → fe.nodesInClass l = [] := by
  intro inp t
  induction t with
  | @mk inp' cCore cCh ih =>
      intro fe hlt
      change cCore.l < l at hlt
      unfold FullNodeEmbed.nodesInClass
      rw [ite_eq_right (by omega : cCore.l ≠ l), List.flatten_eq_nil_iff]
      intro B hB'
      obtain ⟨β', _, rfl⟩ := List.mem_map.mp hB'
      by_cases h1 : (cCore.D.bands β').isLarge = false
      · by_cases h2 : IsLargeBandDim (∑ i ∈ (cCore.D.bands β').groups, cCore.data.r i)
        · by_cases h3 : 1 ≤ (cCore.smallSetup β' h1 h2).retIdx.card
          · simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
            have hch_lt : (cCh β' (cCore.mkChildInput β' h1 h2 h3) (cCore.childInput_eq_some β' h1 h2 h3)).rootClass < l := by
              cases hcc : cCh β' (cCore.mkChildInput β' h1 h2 h3) (cCore.childInput_eq_some β' h1 h2 h3) with
              | mk cc2 _ => have := child_class_lt cCore β' h1 h2 h3 cc2; change cc2.l < l; omega
            exact ih β' _ _ (fe.child β' h1 h2 h3) hch_lt
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]

/-- Helper: recursive split of `∑ l ∈ Finset.range L, ((fe.nodesInClass l).map F).sum` for `core.l < L`. -/
private lemma sum_nodesInClass_range_decomp
    (F : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ → ℝ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children))
    (L : ℕ) (hL : core.l < L) :
    (∑ l ∈ Finset.range L, ((fe.nodesInClass l).map F).sum) =
      F ⟨inp, core, children, fe⟩ +
      ∑ β : Fin core.D.numBands,
        if hS : (core.D.bands β).isLarge = false then
          if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
            if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
              ∑ l ∈ Finset.range L, (((fe.child β hS hB hR).nodesInClass l).map F).sum
            else 0
          else 0
        else 0 := by
  have hself_mem : core.l ∈ Finset.range L := Finset.mem_range.mpr hL
  rw [← Finset.add_sum_erase _ _ hself_mem]
  have hself : ((fe.nodesInClass core.l).map F).sum = F ⟨inp, core, children, fe⟩ := by
    unfold FullNodeEmbed.nodesInClass; simp
  rw [hself]
  congr 1
  have hother : ∀ l ∈ (Finset.range L).erase core.l,
      ((fe.nodesInClass l).map F).sum =
      ∑ β : Fin core.D.numBands,
        if hS : (core.D.bands β).isLarge = false then
          if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
            if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
              (((fe.child β hS hB hR).nodesInClass l).map F).sum
            else 0
          else 0
        else 0 := fun l hl => by
    have hne : core.l ≠ l := (Finset.mem_erase.mp hl).1.symm
    conv_lhs => unfold FullNodeEmbed.nodesInClass
    rw [ite_eq_right hne, List.map_flatten, List.sum_flatten, List.map_map, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hS : (core.D.bands β).isLarge = false
    · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
      · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
        · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
        · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR, List.map_nil, List.sum_nil]
      · simp only [dite_eq_left hS, dite_eq_right hB, List.map_nil, List.sum_nil]
    · simp only [dite_eq_right hS, List.map_nil, List.sum_nil]
  rw [Finset.sum_congr rfl hother, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs with hS hB hR
  · conv_rhs => rw [← Finset.add_sum_erase _ _ hself_mem]
    have hch_lt : (children β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR)).rootClass < core.l := by
      cases hcc : children β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR) with
      | mk cc2 _ => exact child_class_lt core β hS hB hR cc2
    rw [nodesInClass_eq_nil_of_lt core.l _ (fe.child β hS hB hR) hch_lt]; simp
  · simp
  · simp
  · simp

/-- Every node in `fe.nodesInClass l` has `isRoot = false` whenever the subtree root has `isRoot = false`. -/
private lemma nodesInClass_nonroot_isRoot_false (l : ℕ) :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      inp.isRoot = false → ∀ v ∈ fe.nodesInClass l, v.inp.isRoot = false := by
  intro inp t
  induction t with
  | @mk inp' cCore cCh ih =>
      intro fe hnr v hv
      unfold FullNodeEmbed.nodesInClass at hv
      split_ifs at hv with hcl
      · rw [List.mem_singleton.mp hv]; exact hnr
      · obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp hv
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
        by_cases h1 : (cCore.D.bands β).isLarge = false
        · by_cases h2 : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i)
          · by_cases h3 : 1 ≤ (cCore.smallSetup β h1 h2).retIdx.card
            · simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3] at hvB
              exact ih β _ _ (fe.child β h1 h2 h3) rfl v hvB
            · simp [h1, h2, h3] at hvB
          · simp [h1, h2] at hvB
        · simp [h1] at hvB

/-- At the root (`rootInp.isRoot = true`), splitting off `isRoot = true` from `∑ l < rootCore.l + 1`
leaves the single root term plus the exact `isRoot = false` filtered sum! -/
private lemma sum_nodesInClass_split_root
    (feRoot : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren))
    (hRootTrue : rootInp.isRoot = true)
    (F : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ → ℝ) :
    (∑ l ∈ Finset.range (rootCore.l + 1), ((feRoot.nodesInClass l).map F).sum) =
      F ⟨rootInp, rootCore, rootChildren, feRoot⟩ +
      ∑ l ∈ Finset.range (rootCore.l + 1),
        ((feRoot.nodesInClass l).map fun v => if v.inp.isRoot = false then F v else 0).sum := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htop1 : ((feRoot.nodesInClass rootCore.l).map F).sum = F ⟨rootInp, rootCore, rootChildren, feRoot⟩ := by
    unfold FullNodeEmbed.nodesInClass; simp
  have htop2 : ((feRoot.nodesInClass rootCore.l).map fun v => if v.inp.isRoot = false then F v else 0).sum = 0 := by
    unfold FullNodeEmbed.nodesInClass; simp [hRootTrue]
  have hlow : ∀ l ∈ Finset.range rootCore.l,
      ((feRoot.nodesInClass l).map F).sum =
      ((feRoot.nodesInClass l).map fun v => if v.inp.isRoot = false then F v else 0).sum := fun l hl => by
    have hlt : l < rootCore.l := Finset.mem_range.mp hl
    congr 1; refine List.map_congr_left fun v hv => ?_
    have hnr : v.inp.isRoot = false := by
      unfold FullNodeEmbed.nodesInClass at hv
      rw [ite_eq_right (by omega : rootCore.l ≠ l)] at hv
      obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp hv
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
      by_cases h1 : (rootCore.D.bands β).isLarge = false
      · by_cases h2 : IsLargeBandDim (∑ i ∈ (rootCore.D.bands β).groups, rootCore.data.r i)
        · by_cases h3 : 1 ≤ (rootCore.smallSetup β h1 h2).retIdx.card
          · simp only [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3] at hvB
            exact nodesInClass_nonroot_isRoot_false l _ (feRoot.child β h1 h2 h3) rfl v hvB
          · simp [h1, h2, h3] at hvB
        · simp [h1, h2] at hvB
      · simp [h1] at hvB
    rw [ite_eq_left hnr]
  rw [htop1, htop2, add_zero, Finset.sum_congr rfl hlow, add_comm]

/-- Construct the `ChargeTree` directly from `fe : FullNodeEmbed ... t` with local charge
`C_loc := (bandT inp.q)^50 * (nodeB ρ fe + nodeJ ρ fe)`. -/
noncomputable def buildChargeTree
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp},
      FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t →
      ChargeTree
  | inp, .mk core _, fe =>
    let chList : List ChargeTree :=
      (List.finRange core.D.numBands).flatMap fun β =>
        if hS : (core.D.bands β).isLarge = false then
          if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
            if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
              [buildChargeTree ρ (fe.child β hS hB hR)]
            else []
          else []
        else []
    .node inp.q (nodeB ρ fe) (nodeJ ρ fe)
      ((bandT inp.q) ^ (50 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) chList

lemma buildChargeTree_rootQ
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {t : SteinitzNode d inp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t) :
    (buildChargeTree ρ fe).rootQ = inp.q := by
  cases t; rfl

lemma buildChargeTree_rootJ
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {t : SteinitzNode d inp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t) :
    (buildChargeTree ρ fe).rootJ = nodeJ ρ fe := by
  cases t; rfl

/-- `buildChargeTree ρ fe` satisfies `ChargeTree.Valid` for every probability law `ρ`! -/
theorem buildChargeTree_valid
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      (buildChargeTree ρ fe).Valid := by
  intro inp t
  induction t with
  | @mk inp' core children ih =>
      intro fe
      unfold buildChargeTree ChargeTree.Valid
      have hB_nn := nodeB_nonneg hρ fe
      have hJ_nn := nodeJ_nonneg hρ fe
      have hT_nn : 0 ≤ bandT inp'.q := by linarith [(bandT_dominates_constants inp'.hq).1]
      refine ⟨inp'.hq, hB_nn, hJ_nn, mul_nonneg (pow_nonneg hT_nn _) (add_nonneg hB_nn hJ_nn), le_rfl, ?_, ?_⟩
      · have hlen_le : ((List.finRange core.D.numBands).flatMap fun β =>
            if hS : (core.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
                if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
                  [buildChargeTree ρ (fe.child β hS hB hR)]
                else []
              else []
            else []).length ≤ core.D.numBands := by
          rw [List.length_flatMap]
          have h1 : ∀ (xs : List (Fin core.D.numBands)) (f : Fin core.D.numBands → List ChargeTree),
              (∀ x ∈ xs, (f x).length ≤ 1) → (xs.map fun x => (f x).length).sum ≤ xs.length := by
            intro xs f hf
            induction xs with
            | nil => simp
            | cons x xs ihs =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hf x (List.mem_cons_self ..)
                have := ihs fun y hy => hf y (List.mem_cons_of_mem _ hy)
                omega
          refine (h1 _ _ fun β _ => by split_ifs <;> simp).trans_eq (by simp)
        have h8q : core.D.numBands ≤ 8 * inp'.q := core.numBands_le_eight_q
        exact_mod_cast (hlen_le.trans (h8q.trans (by omega : 8 * inp'.q ≤ 100 * inp'.q)))
      · intro w hw
        obtain ⟨β, _, hwβ⟩ := List.mem_flatMap.mp hw
        by_cases hS : (core.D.bands β).isLarge = false
        · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
            · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR, List.mem_singleton] at hwβ
              subst hwβ
              refine ⟨ih β _ (core.childInput_eq_some β hS hB hR) (fe.child β hS hB hR), ?_, ?_⟩
              · rw [buildChargeTree_rootQ]
                exact bandT_child_pow60_le inp'.hq (core.D.rank_small β hS)
              · rw [buildChargeTree_rootJ]
                exact nodeJ_child_le hρ fe β hS hB hR
            · simp [hS, hB, hR] at hwβ
          · simp [hS, hB] at hwβ
        · simp [hS] at hwβ

/-- Clean polymorphic split of any sum over `CtrlSite (.mk core children)` into band starts,
previous boundaries, and child subtrees (completely independent of `siteBill` / `Feedback.Test`!). -/
private lemma sum_ctrlSite_split {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (f : CtrlSite (.mk core children) → ℝ) :
    (∑ s : CtrlSite (.mk core children), f s) =
      (∑ β : Fin core.D.numBands,
        (f (.start β) + if hβ : 0 < β.1 then f (.bdryPrev β hβ) else 0)) +
      ∑ β : Fin core.D.numBands,
        if hS : (core.D.bands β).isLarge = false then
          if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
            if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
              ∑ sub : CtrlSite (children β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR)),
                f (.child β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR) sub)
            else 0
          else 0
        else 0 := by
  rw [← (CtrlSite.equiv core children).symm.sum_comp, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ _u : PUnit.{1}, f ((CtrlSite.equiv core children).symm ⟨β, .inl _u⟩)) = f (.start β) :=
    Fintype.sum_unique _
  have h2 : (∑ h : PLift (0 < β.1), f ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl h)⟩)) =
      if hβ : 0 < β.1 then f (.bdryPrev β hβ) else 0 := by
    by_cases hβ : 0 < β.1
    · rw [dite_eq_left hβ, Fintype.sum_eq_single ⟨hβ⟩ (fun x hx => absurd (Subsingleton.elim x ⟨hβ⟩) hx)]; rfl
    · rw [dite_eq_right hβ]
      have : IsEmpty (PLift (0 < β.1)) := ⟨fun h => hβ h.down⟩
      exact Fintype.sum_empty _
  have h3 : (∑ sub : OptCase (core.childInput β) (fun cinp h => CtrlSite (children β cinp h)) (fun _ => PEmpty),
      f ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩)) =
      if hS : (core.D.bands β).isLarge = false then
        if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
          if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
            ∑ sub : CtrlSite (children β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR)),
              f (.child β (core.mkChildInput β hS hB hR) (core.childInput_eq_some β hS hB hR) sub)
          else 0
        else 0
      else 0 := by
    by_cases hS : (core.D.bands β).isLarge = false
    · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
      · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
        · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
          have hSome := core.childInput_eq_some β hS hB hR
          let eC := OptCase.equivSome
            (F := fun cinp' h' => CtrlSite (children β cinp' h')) (G := fun _ => PEmpty) hSome
          rw [← eC.sum_comp]
          refine Finset.sum_congr rfl fun sub _ => ?_
          have hinv : (CtrlSite.equiv core children).symm ⟨β, .inr (.inr (eC sub))⟩ =
              CtrlSite.child β (core.mkChildInput β hS hB hR) hSome sub :=
            (CtrlSite.equiv core children).symm_apply_apply (CtrlSite.child β (core.mkChildInput β hS hB hR) hSome sub)
          rw [hinv]
        · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR]
          have hN : core.childInput β = none := by unfold NodeCore.childInput; simp [hS, hB, hR]
          have := OptCase.isEmpty_of_none hN (F := fun cinp h => CtrlSite (children β cinp h)) (G := fun _ => PEmpty)
          exact Fintype.sum_empty _
      · simp only [dite_eq_left hS, dite_eq_right hB]
        have hN : core.childInput β = none := by unfold NodeCore.childInput; simp [hS, hB]
        have := OptCase.isEmpty_of_none hN (F := fun cinp h => CtrlSite (children β cinp h)) (G := fun _ => PEmpty)
        exact Fintype.sum_empty _
    · simp only [dite_eq_right hS]
      have hN : core.childInput β = none := by unfold NodeCore.childInput; simp [hS]
      have := OptCase.isEmpty_of_none hN (F := fun cinp h => CtrlSite (children β cinp h)) (G := fun _ => PEmpty)
      exact Fintype.sum_empty _
  rw [h1, h2, h3]; ring

/-- Exact recursive identity: `(buildChargeTree ρ fe).totalPenalty 90` equals the exact sum of
`cell.radius * siteBill` over all `CtrlSite`s in subtree `t`! -/
theorem buildChargeTree_totalPenalty_eq
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      (buildChargeTree ρ fe).totalPenalty 90 =
        ∑ s : CtrlSite t, (fe.emb.liftSite s).cell.radius * siteBill hA ν₀ ρ (fe.emb.liftSite s) := by
  intro inp t
  induction t with
  | @mk inp' core children ih =>
      intro fe
      unfold buildChargeTree ChargeTree.totalPenalty
      rw [List.map_flatMap, list_sum_flatMap_real, ← Fin.sum_univ_def,
        sum_ctrlSite_split core children (fun s => (fe.emb.liftSite s).cell.radius * siteBill hA ν₀ ρ (fe.emb.liftSite s))]
      congr 1
      · unfold nodeB; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hr1 : (fe.emb.liftSite (.start β)).cell.radius = (bandT inp'.q) ^ (90 : ℕ) := by
          rw [fe.emb.hcell]; unfold Feedback.Cell.radius CtrlSite.cell; rfl
        rw [hr1, mul_add]
        refine congrArg (fun x : ℝ => (bandT inp'.q) ^ (90 : ℕ) * siteBill hA ν₀ ρ (fe.emb.liftSite (.start β)) + x) ?_
        by_cases hβ : 0 < β.1
        · simp only [hβ, ↓reduceDIte]
          have hr2 : (fe.emb.liftSite (.bdryPrev β hβ)).cell.radius = (bandT inp'.q) ^ (90 : ℕ) := by
            rw [fe.emb.hcell]; unfold Feedback.Cell.radius CtrlSite.cell; rfl
          rw [hr2]
        · simp only [hβ, ↓reduceDIte, mul_zero]
      · refine Finset.sum_congr rfl fun β _ => ?_
        by_cases hS : (core.D.bands β).isLarge = false
        · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
            · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]
              exact ih β _ (core.childInput_eq_some β hS hB hR) (fe.child β hS hB hR)
            · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR, List.map_nil, List.sum_nil]
          · simp only [dite_eq_left hS, dite_eq_right hB, List.map_nil, List.sum_nil]
        · simp only [dite_eq_right hS, List.map_nil, List.sum_nil]

/-- Exact class-sum decomposition of `(buildChargeTree ρ fe).totalCharge`! -/
theorem buildChargeTree_totalCharge_eq
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ) :
    ∀ {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
        (.mk core children))
      (L : ℕ), core.l < L →
      (buildChargeTree ρ fe).totalCharge =
        ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v =>
          (bandT v.inp.q) ^ (50 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  have hrec : ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t)
      (L : ℕ), t.rootClass < L →
      (buildChargeTree ρ fe).totalCharge =
        ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v =>
          (bandT v.inp.q) ^ (50 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    intro inp t
    induction t with
    | @mk inp' core children ih =>
        intro fe L hL
        change core.l < L at hL
        rw [sum_nodesInClass_range_decomp (fun v => (bandT v.inp.q) ^ (50 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) fe L hL]
        unfold buildChargeTree ChargeTree.totalCharge
        rw [List.map_flatMap, list_sum_flatMap_real, ← Fin.sum_univ_def]
        congr 1
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases hS : (core.D.bands β).isLarge = false
        · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
            · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]
              have hSome := core.childInput_eq_some β hS hB hR
              have hch_lt : (children β (core.mkChildInput β hS hB hR) hSome).rootClass < L := by
                cases hcc : children β (core.mkChildInput β hS hB hR) hSome with
                | mk cc2 _ => have := child_class_lt core β hS hB hR cc2; change cc2.l < L; omega
              exact ih β _ hSome (fe.child β hS hB hR) L hch_lt
            · simp [hS, hB, hR]
          · simp [hS, hB]
        · simp [hS]
  intro inp core children fe L hL
  exact hrec (.mk core children) fe L hL

/-- Primary terminal-band projection charges are bounded by `∑ l < L, ∑_{v ∈ class l} T^27 (B_v + J_v)`. -/
private lemma terminalBands_proj_le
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
      (fe.terminalBands.map fun tb =>
        (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum ≤
      ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v =>
        (bandT v.inp.q) ^ (27 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  have hrec : ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t)
      (L : ℕ), t.rootClass < L →
      (fe.terminalBands.map fun tb =>
        (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum ≤
      ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v =>
        (bandT v.inp.q) ^ (27 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    intro inp t
    induction t with
    | @mk inp' core children ih =>
        intro fe L hL
        change core.l < L at hL
        rw [sum_nodesInClass_range_decomp (fun v => (bandT v.inp.q) ^ (27 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) fe L hL]
        conv_lhs => unfold FullNodeEmbed.terminalBands
        rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map, ← Fin.sum_univ_def]
        have hT_nn : 0 ≤ bandT inp'.q := by linarith [(bandT_dominates_constants inp'.hq).1]
        have hBJ_nn : 0 ≤ nodeB ρ fe + nodeJ ρ fe := add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)
        refine (Finset.sum_le_sum (g := fun β : Fin core.D.numBands =>
            (bandT inp'.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) +
            (if hS : (core.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
                if hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card then
                  ∑ l ∈ Finset.range L, (((fe.child β hS hB hR).nodesInClass l).map fun v =>
                    (bandT v.inp.q) ^ (27 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum
                else 0
              else 0
            else 0)) fun β _ => ?_).trans ?_
        · dsimp only [Function.comp_apply]
          by_cases hS : (core.D.bands β).isLarge = false
          · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
            · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
                have hSome := core.childInput_eq_some β hS hB hR
                have hch_lt : (children β (core.mkChildInput β hS hB hR) hSome).rootClass < L := by
                  cases hcc : children β (core.mkChildInput β hS hB hR) hSome with
                  | mk cc2 _ => have := child_class_lt core β hS hB hR cc2; change cc2.l < L; omega
                exact (ih β _ hSome (fe.child β hS hB hR) L hch_lt).trans
                  (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hT_nn _) hBJ_nn))
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero]; exact le_rfl
            · simp only [dite_eq_left hS, dite_eq_right hB, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]; exact le_rfl
          · simp only [dite_eq_right hS, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]; exact le_rfl
        · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hnb := core.numBands_le_bandT_sq
          have hmul := mul_le_mul_of_nonneg_right hnb (mul_nonneg (pow_nonneg hT_nn 25) hBJ_nn)
          have hpow_eq : (bandT inp'.q) ^ (2 : ℕ) * ((bandT inp'.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) =
              (bandT inp'.q) ^ (27 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by ring
          linarith only [hmul, hpow_eq]
  intro inp core children fe L hL
  exact hrec (.mk core children) fe L hL

end TreeAssembly

/-! ### Part 3: Master Constant `C_est_master`, `tree_estimates`, `SubdivisionEstimate`, and `SpecGate` -/

/-- Universal absolute constant for `Feedback.Controls.Estimates` and `SubdivisionEstimate`. -/
noncomputable def C_est_master : ℝ :=
  10 ^ (33 : ℕ) * (C_direct_abs + C_local + C_clip_l1 + C_fill_l1 + C_prior_final + 1)

private lemma C_clip_l1_pos : 0 < C_clip_l1 := by
  unfold C_clip_l1 C_direct_row; norm_num

private lemma C_fill_l1_pos : 0 < C_fill_l1 := by
  unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num

lemma C_est_master_pos : 0 < C_est_master := by
  have h1 := C_direct_abs_pos
  have h2 := C_local_pos
  have h3 := C_clip_l1_pos
  have h4 := C_fill_l1_pos
  have h5 : (1 : ℝ) ≤ C_prior_final := C_prior_final_ge_one
  unfold C_est_master; positivity

/-- **Core Chronological Estimate (`tree_estimates`)**:
for any `root : SteinitzNode d (rootNodeInput hd hn v hv)` and any nonempty codebook `A ⊆ [-1, 1]`,
`treeControls A hA` and `treeRule` satisfy `Feedback.Controls.Estimates` with universal constant `C_est_master`! -/
theorem tree_estimates {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {rootCore : NodeCore d (rootNodeInput hd hn v hv)}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) :
    let hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
    let ν₀ := uniformProbVec d
    let hν₀ := uniformProbVec_isProbVec hd1
    (treeControls (core := rootCore) (children := rootChildren) A hA).Estimates
      (treeRule (core := rootCore) (children := rootChildren) hd1 A hA hAsub ν₀ hν₀)
      v (SteinitzNode.mk rootCore rootChildren).toSubdivTree C_est_master := by
  classical
  intro hd1 ν₀ hν₀ ρ hρ hs
  let root : SteinitzNode d (rootNodeInput hd hn v hv) := .mk rootCore rootChildren
  let b := treeControls (core := rootCore) (children := rootChildren) A hA
  let g := treeRule (core := rootCore) (children := rootChildren) hd1 A hA hAsub ν₀ hν₀
  let ΩT := Feedback.Test d (rootNodeInput hd hn v hv).n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let feRoot := FullNodeEmbed.root (rootCore := rootCore) (rootChildren := rootChildren)
    hA hAsub hd1 (fun _ => rfl) ν₀ hν₀
  let L : ℕ := rootCore.l + 1
  have hL : rootCore.l < L := Nat.lt_succ_self _
  have hτ01 : ∀ ω : ΩT, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1 := fun ω hω =>
    (treeRule_table_eq_dot_nodeRemVec hd hn v hv hA hAsub hν₀ hs hω).2
  -- 1. Extract all comparison lists (`primary` + `perClass l 0..5`) via `Classical.choose`:
  have hPrim := primary_list_bound hρ hs hτ01 feRoot
  let C_prim : Comparisons d := Classical.choose hPrim
  have hPrim_spec := Classical.choose_spec hPrim
  have hU0 : ∀ l : ℕ, _ := fun l => class_u0_list_bound hρ hs hτ01 feRoot l
  have hDv : ∀ l : ℕ, _ := fun l => class_dv_list_bound hρ hs hτ01 feRoot l
  have hR0 : ∀ l : ℕ, _ := fun l => class_bandR_parity_list_bound hρ hs hτ01 feRoot l 0
  have hR1 : ∀ l : ℕ, _ := fun l => class_bandR_parity_list_bound hρ hs hτ01 feRoot l 1
  have hTail : ∀ l : ℕ, _ := fun l => class_bandR_tail_lists_bound hρ hs hτ01 feRoot l
  let a : CostLists d :=
    { primary := C_prim
      perClass := fun l j =>
        match j.1 with
        | 0 => Classical.choose (hU0 l)
        | 1 => Classical.choose (hDv l)
        | 2 => Classical.choose (hR0 l)
        | 3 => Classical.choose (hR1 l)
        | 4 => Classical.choose (hTail l)
        | _ => Classical.choose (Classical.choose_spec (hTail l)) }
  let p : ChargeTree := buildChargeTree ρ feRoot
  refine ⟨a, L, p, ν₀, hν₀, buildChargeTree_valid hρ feRoot, ?_, ?_, ?_⟩
  · -- `p.rootJ = 0`
    rw [buildChargeTree_rootJ]
    exact nodeJ_root_eq_zero hd hn v hv ρ
  · -- `p.totalPenalty 90 ≤ b.projectionBill ν₀ ρ` (exact equality!)
    rw [buildChargeTree_totalPenalty_eq]
    exact (sum_siteBill_eq_projectionBill hA ν₀ ρ).le
  · -- Main payoff inequality:
    -- Step A: Expand `∑ ω, ρ ω * g.table v ω` into `terminalBands` + `rootDv` + `∑_{l < L} (6 class sums)`!
    have hpay_eq : (∑ ω : ΩT, ρ ω * g.table v ω) =
        (∑ tb ∈ (List.finRange feRoot.terminalBands.length).toFinset,
          ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            ((feRoot.terminalBands[tb.1]'tb.2).termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))) +
        (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((rootNodeInput hd hn v hv).E.V.mulVec
            (hatInterp (rootNodeInput hd hn v hv).h_star
              (nodeDv hAsub (feRoot.emb.q_in ω.2.1) (feRoot.emb.extract ω.2.1))
              (treeTime ω.2.1 ω.2.2.1)))) +
        ∑ l ∈ Finset.range L,
          (((feRoot.nodesInClass l).map fun vN =>
              if vN.inp.isRoot = false then
                ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.inp.E.V.mulVec (hatInterp vN.inp.h_star
                    (nodeDv hAsub (vN.fe.emb.q_in ω.2.1) (vN.fe.emb.extract ω.2.1))
                    (treeTime ω.2.1 ω.2.2.1)))
              else 0).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandU0 hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1)))).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1)))).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 0),
                bandRPExp ρ vN β).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 1),
                bandRPExp ρ vN β).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                    (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                      (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                      (treeTime ω.2.1 ω.2.2.1)))) -
                 bandRPExp ρ vN β)).sum) := by
      have hdot_list : ∀ {α : Type} (xs : List α) (f : α → Fin d → ℝ) (z : Fin d → ℝ),
          dotProduct z (xs.map f).sum = (xs.map fun x => dotProduct z (f x)).sum := by
        intro α xs f z
        induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, dotProduct_add, ih]
      have hsum_list_omega : ∀ {α : Type} (xs : List α) (f : α → ΩT → ℝ),
          (∑ ω : ΩT, ρ ω * (xs.map fun x => f x ω).sum) = (xs.map fun x => ∑ ω : ΩT, ρ ω * f x ω).sum := by
        intro α xs f
        induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      have hstep1 : (∑ ω : ΩT, ρ ω * g.table v ω) =
          (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (nodeRemVec hAsub (t := root) (feRoot.emb.q_in ω.2.1) feRoot.emb.ha_aux (feRoot.emb.extract ω.2.1)
              (treeTime ω.2.1 ω.2.2.1))) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hp0 : ρ ω = 0
        · rw [hp0, zero_mul, zero_mul]
        · have hρ_pos : 0 < ρ ω := lt_of_le_of_ne (hρ.1 ω) (Ne.symm hp0)
          rw [(treeRule_table_eq_dot_nodeRemVec hd hn v hv hA hAsub hν₀ hs hρ_pos).1]
          rfl
      rw [hstep1]
      simp_rw [FullNodeEmbed.nodeRemVec_flat_sum _ _ feRoot L hL, dotProduct_add, mul_add, Finset.sum_add_distrib,
        hdot_list, hsum_list_omega, dotProduct_sum, hdot_list, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm_eq : (feRoot.terminalBands.map fun tb =>
          ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))).sum =
          ∑ tb ∈ (List.finRange feRoot.terminalBands.length).toFinset,
            ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              ((feRoot.terminalBands[tb.1]'tb.2).termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1)) := by
        have htf : (List.finRange feRoot.terminalBands.length).toFinset = Finset.univ := by ext x; simp
        rw [htf, Fin.sum_univ_def]
        have hfin : (List.finRange feRoot.terminalBands.length).map
            (fun idx : Fin feRoot.terminalBands.length => feRoot.terminalBands[idx.1]'idx.2) =
            feRoot.terminalBands := List.ext_getElem (by simp) (fun i h1 h2 => by simp)
        conv_lhs => rw [← hfin, List.map_map]
        rfl
      have hloc_split : ∀ l : ℕ,
          (∑ ω : ΩT, ρ ω * ((feRoot.nodesInClass l).map fun vN =>
            dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) (vN.localRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))).sum) =
          ((feRoot.nodesInClass l).map fun vN =>
            ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              (vN.inp.E.V.mulVec (hatInterp vN.inp.h_star
                (nodeDv hAsub (vN.fe.emb.q_in ω.2.1) (vN.fe.emb.extract ω.2.1))
                (treeTime ω.2.1 ω.2.2.1)))).sum +
          (((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandU0 hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1)))).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1)))).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 0),
                bandRPExp ρ vN β).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 1),
                bandRPExp ρ vN β).sum +
           ((feRoot.nodesInClass l).map fun vN =>
              ∑ β : Fin vN.core.D.numBands,
                ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                    (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                      (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                      (treeTime ω.2.1 ω.2.2.1)))) -
                 bandRPExp ρ vN β)).sum) := fun l => by
        rw [hsum_list_omega]
        simp_rw [← list_map_add_sum]
        congr 1; refine List.map_congr_left fun vN _ => ?_
        unfold PackedNode.localRemVec
        simp_rw [dotProduct_add, mul_add]
        rw [Finset.sum_add_distrib]
        simp_rw [dotProduct_sum, dotProduct_add, Finset.mul_sum, mul_add]
        rw [Finset.sum_comm]
        have hband_eq : (∑ β : Fin vN.core.D.numBands, ∑ ω : ΩT,
              (ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandU0 hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1))) +
               ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                    (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1))) +
               ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                    (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                    (treeTime ω.2.1 ω.2.2.1))))) =
            (∑ β : Fin vN.core.D.numBands, ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                  (bandU0 hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                  (treeTime ω.2.1 ω.2.2.1)))) +
            (∑ β : Fin vN.core.D.numBands, ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                  (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                  (treeTime ω.2.1 ω.2.2.1)))) +
            (∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 0), bandRPExp ρ vN β) +
            (∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 1), bandRPExp ρ vN β) +
            (∑ β : Fin vN.core.D.numBands,
              ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                    (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                    (treeTime ω.2.1 ω.2.2.1)))) -
               bandRPExp ρ vN β)) := by
          simp_rw [Finset.sum_add_distrib]
          have hpar_split : (∑ β : Fin vN.core.D.numBands, bandRPExp ρ vN β) =
              (∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 0), bandRPExp ρ vN β) +
              (∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 1), bandRPExp ρ vN β) := by
            rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun β _ h0 h1 => by omega)]
            congr 1; ext β; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
          have hR_split : (∑ β : Fin vN.core.D.numBands, ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                  (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                  (treeTime ω.2.1 ω.2.2.1)))) =
              (∑ β : Fin vN.core.D.numBands, bandRPExp ρ vN β) +
              (∑ β : Fin vN.core.D.numBands,
                ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                    (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                      (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                      (treeTime ω.2.1 ω.2.2.1)))) -
                 bandRPExp ρ vN β)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun β _ => by ring
          linarith only [hpar_split, hR_split]
        linarith only [hband_eq]
      rw [Finset.sum_congr rfl fun l _ => hloc_split l]
      simp_rw [Finset.sum_add_distrib]
      have hdv_split := sum_nodesInClass_split_root feRoot rfl (fun vN =>
        ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (vN.inp.E.V.mulVec (hatInterp vN.inp.h_star
            (nodeDv hAsub (vN.fe.emb.q_in ω.2.1) (vN.fe.emb.extract ω.2.1))
            (treeTime ω.2.1 ω.2.2.1))))
      rw [hterm_eq, hdv_split]
      ring
    -- Step B: Bound root + primary (`≤ C_est_master * a.terminal / √d + primary_proj`):
    have hroot_dv := root_dv_exp_le_one hd hn v hv hρ hs
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hone_le_sd : (1 : ℝ) ≤ (d : ℝ) / Real.sqrt (d : ℝ) := by
      rw [one_le_div hsd_pos]
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact (Real.sqrt_le_sqrt (by nlinarith only [hd1_r] : (d : ℝ) ≤ (d : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hd_pos.le)
    have hprim_term : (∑ tb ∈ (List.finRange feRoot.terminalBands.length).toFinset,
          ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            ((feRoot.terminalBands[tb.1]'tb.2).termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))) +
        (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((rootNodeInput hd hn v hv).E.V.mulVec
            (hatInterp (rootNodeInput hd hn v hv).h_star
              (nodeDv hAsub (feRoot.emb.q_in ω.2.1) (feRoot.emb.extract ω.2.1))
              (treeTime ω.2.1 ω.2.2.1)))) ≤
        C_est_master * (a.terminal root.toSubdivTree / Real.sqrt (d : ℝ)) +
        (feRoot.terminalBands.map fun tb =>
          (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum := by
      have h1 := (le_abs_self _).trans hPrim_spec
      have h2 := (le_abs_self _).trans hroot_dv
      have hleaf_nn : 0 ≤ (SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum := by
        rw [← feRoot.sum_terminalBands_eq_leafRankSum]
        exact list_map_sum_nonneg _ _ fun _ _ => Nat.cast_nonneg _
      have hcp_nn : 0 ≤ a.primary.cost := a.primary.cost_nonneg
      have hC_ge1 : (1 : ℝ) ≤ C_est_master := by
        have h1' := C_direct_abs_pos
        have h2' := C_local_pos
        have h3' := C_clip_l1_pos
        have h4' := C_fill_l1_pos
        have h5' : (1 : ℝ) ≤ C_prior_final := C_prior_final_ge_one
        unfold C_est_master; nlinarith only [h1', h2', h3', h4', h5']
      have hCt_le : 10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1) ≤ C_est_master := by
        have h3' := C_clip_l1_pos
        have h4' := C_fill_l1_pos
        have h5' : (1 : ℝ) ≤ C_prior_final := C_prior_final_ge_one
        unfold C_est_master; nlinarith only [h3', h4', h5']
      have hmain1 : (1 : ℝ) ≤ C_est_master * ((d : ℝ) / Real.sqrt (d : ℝ)) := by
        nlinarith only [hone_le_sd, hC_ge1]
      have hmain2 : (10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)) *
            ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + a.primary.cost) / Real.sqrt (d : ℝ) ≤
          C_est_master * (((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + a.primary.cost) / Real.sqrt (d : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hCt_le (div_nonneg (add_nonneg hleaf_nn hcp_nn) hsd_pos.le)
      have hterm_eq : C_est_master * (a.terminal root.toSubdivTree / Real.sqrt (d : ℝ)) =
          C_est_master * ((d : ℝ) / Real.sqrt (d : ℝ)) +
          C_est_master * (((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + a.primary.cost) / Real.sqrt (d : ℝ)) := by
        unfold CostLists.terminal; dsimp only [root]; ring
      have h1' : (∑ tb ∈ (List.finRange feRoot.terminalBands.length).toFinset,
          ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            ((feRoot.terminalBands[tb.1]'tb.2).termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))) ≤
          (10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)) *
            ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + a.primary.cost) / Real.sqrt (d : ℝ) +
          (feRoot.terminalBands.map fun tb =>
            (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum := h1
      have h2' : (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((rootNodeInput hd hn v hv).E.V.mulVec
            (hatInterp (rootNodeInput hd hn v hv).h_star
              (nodeDv hAsub (feRoot.emb.q_in ω.2.1) (feRoot.emb.extract ω.2.1))
              (treeTime ω.2.1 ω.2.2.1)))) ≤ 1 := h2
      linarith only [h1', h2', hmain1, hmain2, hterm_eq]
    -- Step C: Bound every class `l < L`!
    have hclass_bd : ∀ l : ℕ,
        (((feRoot.nodesInClass l).map fun vN =>
            if vN.inp.isRoot = false then
              ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.inp.E.V.mulVec (hatInterp vN.inp.h_star
                  (nodeDv hAsub (vN.fe.emb.q_in ω.2.1) (vN.fe.emb.extract ω.2.1))
                  (treeTime ω.2.1 ω.2.2.1)))
            else 0).sum +
         ((feRoot.nodesInClass l).map fun vN =>
            ∑ β : Fin vN.core.D.numBands,
              ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                  (bandU0 hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                  (treeTime ω.2.1 ω.2.2.1)))).sum +
         ((feRoot.nodesInClass l).map fun vN =>
            ∑ β : Fin vN.core.D.numBands,
              ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                  (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                  (treeTime ω.2.1 ω.2.2.1)))).sum +
         ((feRoot.nodesInClass l).map fun vN =>
            ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 0),
              bandRPExp ρ vN β).sum +
         ((feRoot.nodesInClass l).map fun vN =>
            ∑ β ∈ Finset.univ.filter (fun β : Fin vN.core.D.numBands => β.1 % 2 = 1),
              bandRPExp ρ vN β).sum +
         ((feRoot.nodesInClass l).map fun vN =>
            ∑ β : Fin vN.core.D.numBands,
              ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
                  (vN.core.Ehat.V.mulVec (hatInterp vN.inp.h_star
                    (fun s => augJoin 0 (bandR hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β s))
                    (treeTime ω.2.1 ω.2.2.1)))) -
               bandRPExp ρ vN β)).sum) ≤
        C_est_master * (a.bandCost root.toSubdivTree l / Real.sqrt (d : ℝ)) +
        ((feRoot.nodesInClass l).map fun vN =>
          50 * FullNodeEmbed.nonrootEntryCharge ρ vN +
          ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
            2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
            (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum := fun l => by
      have hu0 := (le_abs_self _).trans (Classical.choose_spec (hU0 l))
      have hdv := (le_abs_self _).trans (Classical.choose_spec (hDv l))
      have hr0 := (le_abs_self _).trans (Classical.choose_spec (hR0 l))
      have hr1 := (le_abs_self _).trans (Classical.choose_spec (hR1 l))
      have htl := (le_abs_self _).trans (Classical.choose_spec (Classical.choose_spec (hTail l)))
      have hY : ((feRoot.nodesInClass l).map fun vN =>
          ∑ β : Fin vN.core.D.numBands,
            ∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              (vN.core.Ehat.V.mulVec (hatInterp (vN.core.bandExitScale β)
                (bandY hAsub (vN.fe.emb.q_in ω.2.1) vN.fe.emb.ha_aux (vN.fe.emb.extract ω.2.1) β)
                (treeTime ω.2.1 ω.2.2.1)))).sum ≤
          ((feRoot.nodesInClass l).map fun vN =>
            (bandT vN.inp.q) ^ (22 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum :=
        list_map_sum_le _ _ _ fun vN _ =>
          ((Finset.sum_le_sum fun β _ => le_abs_self _).trans (node_bandY_sum_le hρ hs hτ01 vN.fe))
      -- Compare the `1 / √d` main terms to `C_est_master * (a.bandCost root.toSubdivTree l / √d)`:
      let Sr := root.toSubdivTree.classSum l (fun _ _ r => (r : ℝ))
      let Sb := root.toSubdivTree.classSum l (fun _ b _ => (b : ℝ))
      let S1 := root.toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ))
      let Pl := C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1)))
      let bl := classB l
      have hSr_nn : 0 ≤ Sr := by
        dsimp only [Sr]; rw [← feRoot.sum_nodesInClass_eq_classSum]; exact list_map_sum_nonneg _ _ fun _ _ => Nat.cast_nonneg _
      have hSb_nn : 0 ≤ Sb := by
        dsimp only [Sb]; rw [← feRoot.sum_nodesInClass_eq_classSum]; exact list_map_sum_nonneg _ _ fun _ _ => Nat.cast_nonneg _
      have hS1_nn : 0 ≤ S1 := by
        dsimp only [S1]; rw [← feRoot.sum_nodesInClass_eq_classSum]; exact list_map_sum_nonneg _ _ fun _ _ => zero_le_one
      have hPl_ge1 : (1 : ℝ) ≤ Pl := one_le_pow₀ C_prior_final_ge_one
      have hbl_nn : 0 ≤ bl := by unfold bl classB; positivity
      have hblm2_nn : 0 ≤ bl ^ (-2 : ℤ) := by unfold bl classB; positivity
      have hc_nn : ∀ j : Fin 6, 0 ≤ (a.perClass l j).cost := fun j => (a.perClass l j).cost_nonneg
      have hsum6 : (∑ j : Fin 6, (a.perClass l j).cost) =
          (Classical.choose (hU0 l)).cost + (Classical.choose (hDv l)).cost +
          (Classical.choose (hR0 l)).cost + (Classical.choose (hR1 l)).cost +
          (Classical.choose (hTail l)).cost + (Classical.choose (Classical.choose_spec (hTail l))).cost := by
        rw [Fin.sum_univ_six]; rfl
      have hCdir_pos := C_direct_abs_pos
      have hCloc_pos := C_local_pos
      have hCclip_pos := C_clip_l1_pos
      have hCfill_pos := C_fill_l1_pos
      have hCpri_ge1 : (1 : ℝ) ≤ C_prior_final := C_prior_final_ge_one
      have hmain_num :
          (2 * 10 ^ (30 : ℕ) * C_clip_l1) * (bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost) +
          (10 : ℝ) ^ (30 : ℕ) * (bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost) +
          (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * Pl *
            (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR0 l)).cost) +
          (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * Pl *
            (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR1 l)).cost) +
          (3 * 10 ^ (30 : ℕ)) *
            (bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) ≤
          C_est_master * a.bandCost root.toSubdivTree l := by
        have hband_eq : a.bandCost root.toSubdivTree l =
            Pl * (bl ^ (-2 : ℤ) * (Sr + Sb + S1) + bl * ∑ j : Fin 6, (a.perClass l j).cost) := rfl
        rw [hband_eq, hsum6]
        have hu0_c : 0 ≤ bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost :=
          add_nonneg (mul_nonneg hblm2_nn hSb_nn) (mul_nonneg hbl_nn (hc_nn 0))
        have hdv_c : 0 ≤ bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost :=
          add_nonneg (mul_nonneg hblm2_nn hS1_nn) (mul_nonneg hbl_nn (hc_nn 1))
        have htl_c : 0 ≤ bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
            (Classical.choose (Classical.choose_spec (hTail l))).cost) :=
          add_nonneg (mul_nonneg hblm2_nn (add_nonneg hSb_nn hS1_nn)) (mul_nonneg hbl_nn (add_nonneg (hc_nn 4) (hc_nn 5)))
        have hp1 : (2 * 10 ^ (30 : ℕ) * C_clip_l1) * (bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost) ≤
            (2 * 10 ^ (30 : ℕ) * C_clip_l1) * Pl * (bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost) := by
          have := mul_le_mul_of_nonneg_left hPl_ge1 (by positivity : 0 ≤ 2 * 10 ^ (30 : ℕ) * C_clip_l1)
          nlinarith only [this, hu0_c]
        have hp2 : (10 : ℝ) ^ (30 : ℕ) * (bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost) ≤
            (10 : ℝ) ^ (30 : ℕ) * Pl * (bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost) := by
          have := mul_le_mul_of_nonneg_left hPl_ge1 (by positivity : 0 ≤ (10 : ℝ) ^ (30 : ℕ))
          nlinarith only [this, hdv_c]
        have hp5 : (3 * 10 ^ (30 : ℕ)) * (bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) ≤
            (3 * 10 ^ (30 : ℕ)) * Pl * (bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) := by
          have := mul_le_mul_of_nonneg_left hPl_ge1 (by positivity : 0 ≤ (3 * 10 ^ (30 : ℕ) : ℝ))
          nlinarith only [this, htl_c]
        have hPl_nn : 0 ≤ Pl := by linarith only [hPl_ge1]
        have hA_le : 2 * 10 ^ (30 : ℕ) * C_clip_l1 + 10 ^ (30 : ℕ) +
            2 * (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) + 3 * 10 ^ (30 : ℕ) ≤ C_est_master := by
          unfold C_est_master; nlinarith only [hCdir_pos, hCloc_pos, hCclip_pos, hCfill_pos, hCpri_ge1]
        have h_Sr : (2 * (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1)) * (bl ^ (-2 : ℤ) * Sr) ≤
            C_est_master * (bl ^ (-2 : ℤ) * Sr) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos]) (mul_nonneg hblm2_nn hSr_nn)
        have h_Sb : (2 * 10 ^ (30 : ℕ) * C_clip_l1 + 2 * (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) + 3 * 10 ^ (30 : ℕ)) *
            (bl ^ (-2 : ℤ) * Sb) ≤ C_est_master * (bl ^ (-2 : ℤ) * Sb) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le]) (mul_nonneg hblm2_nn hSb_nn)
        have h_S1 : (10 ^ (30 : ℕ) + 3 * 10 ^ (30 : ℕ)) * (bl ^ (-2 : ℤ) * S1) ≤ C_est_master * (bl ^ (-2 : ℤ) * S1) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos, hCfill_pos, hCpri_ge1]) (mul_nonneg hblm2_nn hS1_nn)
        have h_c0 : (2 * 10 ^ (30 : ℕ) * C_clip_l1) * (bl * (Classical.choose (hU0 l)).cost) ≤
            C_est_master * (bl * (Classical.choose (hU0 l)).cost) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCfill_pos, hCpri_ge1]) (mul_nonneg hbl_nn (hc_nn 0))
        have h_c1 : (10 : ℝ) ^ (30 : ℕ) * (bl * (Classical.choose (hDv l)).cost) ≤
            C_est_master * (bl * (Classical.choose (hDv l)).cost) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos, hCfill_pos, hCpri_ge1]) (mul_nonneg hbl_nn (hc_nn 1))
        have h_c2 : (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * (bl * (Classical.choose (hR0 l)).cost) ≤
            C_est_master * (bl * (Classical.choose (hR0 l)).cost) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos, hCfill_pos, hCpri_ge1]) (mul_nonneg hbl_nn (hc_nn 2))
        have h_c3 : (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * (bl * (Classical.choose (hR1 l)).cost) ≤
            C_est_master * (bl * (Classical.choose (hR1 l)).cost) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos, hCfill_pos, hCpri_ge1]) (mul_nonneg hbl_nn (hc_nn 3))
        have h_c45 : (3 * 10 ^ (30 : ℕ)) * (bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) ≤
            C_est_master * (bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hA_le, hCclip_pos, hCfill_pos, hCpri_ge1])
            (mul_nonneg hbl_nn (add_nonneg (hc_nn 4) (hc_nn 5)))
        have hcomb_Pl := mul_le_mul_of_nonneg_left
          (show (2 * 10 ^ (30 : ℕ) * C_clip_l1) * (bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost) +
              (10 : ℝ) ^ (30 : ℕ) * (bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost) +
              (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR0 l)).cost) +
              (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR1 l)).cost) +
              (3 * 10 ^ (30 : ℕ)) * (bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
                (Classical.choose (Classical.choose_spec (hTail l))).cost)) ≤
              C_est_master * (bl ^ (-2 : ℤ) * (Sr + Sb + S1) + bl * ((Classical.choose (hU0 l)).cost +
                (Classical.choose (hDv l)).cost + (Classical.choose (hR0 l)).cost + (Classical.choose (hR1 l)).cost +
                (Classical.choose (hTail l)).cost + (Classical.choose (Classical.choose_spec (hTail l))).cost)) by
            linarith only [h_Sr, h_Sb, h_S1, h_c0, h_c1, h_c2, h_c3, h_c45]) hPl_nn
        linarith only [hp1, hp2, hp5, hcomb_Pl]
      have hmain_div :
          (2 * 10 ^ (30 : ℕ) * C_clip_l1) * (bl ^ (-2 : ℤ) * Sb + bl * (Classical.choose (hU0 l)).cost) / Real.sqrt (d : ℝ) +
          (10 : ℝ) ^ (30 : ℕ) * (bl ^ (-2 : ℤ) * S1 + bl * (Classical.choose (hDv l)).cost) / Real.sqrt (d : ℝ) +
          (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * Pl *
            (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR0 l)).cost) / Real.sqrt (d : ℝ) +
          (12 * C_prior_final + 2 * 10 ^ (30 : ℕ) * C_fill_l1) * Pl *
            (bl ^ (-2 : ℤ) * (Sr + Sb) + bl * (Classical.choose (hR1 l)).cost) / Real.sqrt (d : ℝ) +
          (3 * 10 ^ (30 : ℕ)) *
            (bl ^ (-2 : ℤ) * (Sb + S1) + bl * ((Classical.choose (hTail l)).cost +
              (Classical.choose (Classical.choose_spec (hTail l))).cost)) / Real.sqrt (d : ℝ) ≤
          C_est_master * (a.bandCost root.toSubdivTree l / Real.sqrt (d : ℝ)) := by
        have hrew : C_est_master * (a.bandCost root.toSubdivTree l / Real.sqrt (d : ℝ)) =
            (C_est_master * a.bandCost root.toSubdivTree l) / Real.sqrt (d : ℝ) := by ring
        rw [hrew, ← add_div, ← add_div, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right hmain_num hsd_pos.le
      have hproj_eq :
          ((feRoot.nodesInClass l).map fun vN => (bandT vN.inp.q) ^ (10 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum +
          ((feRoot.nodesInClass l).map fun vN =>
            50 * FullNodeEmbed.nonrootEntryCharge ρ vN + 51 * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum +
          ((feRoot.nodesInClass l).map fun vN => (bandT vN.inp.q) ^ (22 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum +
          ((feRoot.nodesInClass l).map fun vN => (bandT vN.inp.q) ^ (25 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum +
          ((feRoot.nodesInClass l).map fun vN => (bandT vN.inp.q) ^ (25 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum +
          ((feRoot.nodesInClass l).map fun vN => (bandT vN.inp.q) ^ (10 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum =
          ((feRoot.nodesInClass l).map fun vN =>
            50 * FullNodeEmbed.nonrootEntryCharge ρ vN +
            ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
              2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
              (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum := by
        simp_rw [← list_map_add_sum]
        congr 1; refine List.map_congr_left fun vN _ => by ring
      dsimp only [Fin.val_zero, Fin.val_one] at hr0 hr1
      dsimp only [Sr, Sb, S1, Pl, bl, root] at hmain_div ⊢
      linarith only [hu0, hdv, hY, hr0, hr1, htl, hmain_div, hproj_eq]
    -- Step D: Sum all classes `l < L`, absorb `50 * nonrootEntryCharge` + `terminalBands` into `p.totalCharge`!
    have hsum_cls := Finset.sum_le_sum (s := Finset.range L) fun l _ => hclass_bd l
    conv at hsum_cls => rhs; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hnr_root : FullNodeEmbed.nonrootEntryCharge ρ ⟨rootNodeInput hd hn v hv, rootCore, rootChildren, feRoot⟩ = 0 := by
      unfold FullNodeEmbed.nonrootEntryCharge; simp [rootNodeInput]
    have hnr_sum := FullNodeEmbed.nonrootEntryCharge_sum_le hρ feRoot L hL
    rw [hnr_root, zero_add] at hnr_sum
    have hterm_proj := terminalBands_proj_le hρ feRoot L hL
    have hall_proj_le :
        (feRoot.terminalBands.map fun tb =>
          (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum +
        ∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
          50 * FullNodeEmbed.nonrootEntryCharge ρ vN +
          ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
            2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
            (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum ≤
        p.totalCharge := by
      rw [buildChargeTree_totalCharge_eq ρ feRoot L hL]
      have hsplit_nr : (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            50 * FullNodeEmbed.nonrootEntryCharge ρ vN +
            ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
              2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
              (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum) =
          50 * (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            FullNodeEmbed.nonrootEntryCharge ρ vN).sum) +
          ∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
              2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
              (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum := by
        simp_rw [list_map_add_sum, list_map_mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit_nr]
      have h50_nr : 50 * (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            FullNodeEmbed.nonrootEntryCharge ρ vN).sum) ≤
          ∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            50 * (bandT vN.inp.q) ^ (5 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum := by
        refine (mul_le_mul_of_nonneg_left hnr_sum (by norm_num)).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← list_map_mul_sum]
        congr 1; refine List.map_congr_left fun vN _ => by ring
      have hcomb : (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            (bandT vN.inp.q) ^ (27 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum) +
          (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            50 * (bandT vN.inp.q) ^ (5 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum) +
          (∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
              2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) *
              (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum) ≤
          ∑ l ∈ Finset.range L, ((feRoot.nodesInClass l).map fun vN =>
            (bandT vN.inp.q) ^ (50 : ℕ) * (nodeB ρ vN.fe + nodeJ ρ vN.fe)).sum := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        simp_rw [← list_map_add_sum]
        refine list_map_sum_le _ _ _ fun vN _ => ?_
        have hT1 := (bandT_dominates_constants vN.inp.hq).1
        have hT100 := (bandT_dominates_constants vN.inp.hq).2.1
        have hT_nn : 0 ≤ bandT vN.inp.q := by linarith only [hT1]
        have hBJ_nn := add_nonneg (nodeB_nonneg hρ vN.fe) (nodeJ_nonneg hρ vN.fe)
        have hcoeff : (bandT vN.inp.q) ^ (27 : ℕ) + 50 * (bandT vN.inp.q) ^ (5 : ℕ) +
            ((bandT vN.inp.q) ^ (10 : ℕ) + 51 + (bandT vN.inp.q) ^ (22 : ℕ) +
              2 * (bandT vN.inp.q) ^ (25 : ℕ) + (bandT vN.inp.q) ^ (10 : ℕ)) ≤
            (bandT vN.inp.q) ^ (50 : ℕ) := by
          have h5 : (bandT vN.inp.q) ^ (5 : ℕ) ≤ (bandT vN.inp.q) ^ (27 : ℕ) := pow_le_pow_right₀ hT1 (by decide)
          have h10 : (bandT vN.inp.q) ^ (10 : ℕ) ≤ (bandT vN.inp.q) ^ (27 : ℕ) := pow_le_pow_right₀ hT1 (by decide)
          have h22 : (bandT vN.inp.q) ^ (22 : ℕ) ≤ (bandT vN.inp.q) ^ (27 : ℕ) := pow_le_pow_right₀ hT1 (by decide)
          have h25 : (bandT vN.inp.q) ^ (25 : ℕ) ≤ (bandT vN.inp.q) ^ (27 : ℕ) := pow_le_pow_right₀ hT1 (by decide)
          have h1_27 : (1 : ℝ) ≤ (bandT vN.inp.q) ^ (27 : ℕ) := one_le_pow₀ hT1
          have h107 : (107 : ℝ) ≤ (bandT vN.inp.q) ^ (2 : ℕ) := by nlinarith only [hT100]
          have h29 : (bandT vN.inp.q) ^ (29 : ℕ) ≤ (bandT vN.inp.q) ^ (50 : ℕ) := pow_le_pow_right₀ hT1 (by decide)
          have hmul := mul_le_mul_of_nonneg_right h107 (pow_nonneg hT_nn 27)
          have hpow29 : (bandT vN.inp.q) ^ (2 : ℕ) * (bandT vN.inp.q) ^ (27 : ℕ) = (bandT vN.inp.q) ^ (29 : ℕ) := by ring
          linarith only [h5, h10, h22, h25, h1_27, h29, hmul, hpow29]
        have hmul := mul_le_mul_of_nonneg_right hcoeff hBJ_nn
        linarith only [hmul]
      linarith only [hterm_proj, h50_nr, hcomb]
    have hadd_div : C_est_master * (a.terminal root.toSubdivTree / Real.sqrt (d : ℝ)) +
        C_est_master * ((∑ l ∈ Finset.range L, a.bandCost root.toSubdivTree l) / Real.sqrt (d : ℝ)) =
        C_est_master * ((a.terminal root.toSubdivTree + ∑ l ∈ Finset.range L, a.bandCost root.toSubdivTree l) /
          Real.sqrt (d : ℝ)) := by ring
    dsimp only [root, b, g] at hpay_eq hprim_term hsum_cls hadd_div
    rw [hpay_eq]
    linarith only [hprim_term, hsum_cls, hall_proj_le, hadd_div]

/-- **Unconditional Proof of `SharpSteinitz.SubdivisionEstimate`**! -/
theorem subdivision_estimate : SubdivisionEstimate := by
  refine ⟨C_est_master, C_est_master_pos, fun {d n} hd hn _hl v hv _hz _hhigh => ?_⟩
  obtain ⟨root⟩ := exists_rootSteinitzNode hd hn v hv
  cases root with
  | mk rootCore rootChildren =>
      refine ⟨.mk rootCore rootChildren, treeBudgetDelta (.mk rootCore rootChildren),
        treeBudgetDelta_pos _, fun A hA hAsub => ?_⟩
      have hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
      let ν₀ := uniformProbVec d
      let hν₀ := uniformProbVec_isProbVec hd1
      exact ⟨TreeCellIdx (.mk rootCore rootChildren) A, NodeReply A (.mk rootCore rootChildren),
        inferInstance, inferInstance,
        treeControls (core := rootCore) (children := rootChildren) A hA, inferInstance,
        treeRule (core := rootCore) (children := rootChildren) hd1 A hA hAsub ν₀ hν₀,
        rfl, treeControls_budget A hA, tree_estimates hd hn v hv A hA hAsub⟩

/-- **Theorem 1 (`SpecGate.tracking`)**: unconditional, end-to-end Lean 4 proof! -/
theorem thm_tracking : SpecGate.tracking :=
  (paper_of_subdivision subdivision_estimate).1

/-- **Corollary 2 (`SpecGate.sharpOrders`)**: unconditional, end-to-end Lean 4 proof! -/
theorem cor_sharp_orders : SpecGate.sharpOrders :=
  (paper_of_subdivision subdivision_estimate).2.1

/-- **Sharp Constant (`SpecGate.sharpConstant`)**: unconditional, end-to-end Lean 4 proof! -/
theorem cor_sharp_constant : SpecGate.sharpConstant :=
  (paper_of_subdivision subdivision_estimate).2.2

end SharpSteinitz
