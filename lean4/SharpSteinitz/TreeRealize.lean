module

public import SharpSteinitz.TreeBandBridge
public import SharpSteinitz.HatPosterior

@[expose] public section

/-!
# Section 12–13 Chronological Play Engine (`TreeRealize`): `playNode`, `NodePlayCert`, and `treeRule`

Constructs the chronological recursive tree realization engine `playNode` and the finite
`Feedback.Rule` `treeRule`:
1. **Part 1**: Root linear profile `rootProfile`, root auxiliary row `rootAux`, reply update
   operators, `mask_eq_of_prefix_agree`, `ctrlSite_stamp_bounds`, and `AmbientPlayCtx`.
2. **Part 2**: `BandPlayCert` and recursive `NodePlayCert` (completely independent of `splice`),
   together with `BandPlayCert.transfer_amb` / `NodePlayCert.transfer_amb` and `BandPlayCert.of_band_eq`.
3. **Part 3**: `playBandsSpec` (structural recursion over bands `0..numBands`) and `playNodeSpec`
   (structural recursion over `SteinitzNode`), invoking `large_band_bridge`, `direct_small_band_bridge`,
   `rec_small_band_bridge`, `band_fill_bridge`, and `subdivision_rough_and_residual`.
4. **Part 4**: `rootAmbientCtx`, `treeRule`, `treeRule_cert`, `treeRule_validMarks`, `treeRule_hmatch`,
   and `treeRule_table_eq`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

private lemma OptCase.map_mkSome_eq {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h)
    {a : α} (h : o = some a) (x : F a h) :
    OptCase.map f g (OptCase.mkSome (G := G) h x) = OptCase.mkSome (G := G) h (f a h x) := by
  subst h; rfl

private lemma OptCase.getNone_mkNone_eq {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (h : o = none) (x : G h) :
    OptCase.getNone h (OptCase.mkNone (F := F) (G := G) h x) = x := by
  subst h; rfl

private lemma OptCase.map_eq_of_none {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h)
    (h : o = none) (x y : OptCase o F G)
    (hxy : g h (OptCase.getNone h x) = g h (OptCase.getNone h y)) :
    OptCase.map f g x = OptCase.map f g y := by
  subst h; exact hxy

lemma largePrelimOf_mkNone {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands)
    (hNone : core.childInput β = none) (hLarge : (core.D.bands β).isLarge = true)
    (f : ↥(core.bandCols β) → ↥(largeBandGrid (core.bandCols β).card))
    (hTB : TermBody (core.D.bands β).isLarge core β =
      (↥(core.bandCols β) → ↥(largeBandGrid (core.bandCols β).card)))
    (hbody : (r β).2.2.1 = OptCase.mkNone (F := fun cinp h => NodeReply A (children β cinp h))
      (G := fun _ => TermBody (core.D.bands β).isLarge core β) hNone (hTB.mpr f)) :
    r.largePrelimOf β hNone hLarge = f := by
  unfold NodeReply.largePrelimOf
  rw [hbody, OptCase.getNone_mkNone_eq]
  have hcast : ∀ {α γ : Type} (h₁ h₂ : α = γ) (x : γ), h₁.mp (h₂.mpr x) = x := by
    rintro α γ rfl _ x; rfl
  exact hcast _ hTB f

/-! ### Part 1: Root Profile, Reply Updates, Prefix Masking, and `AmbientPlayCtx` -/

/-- Canonical identity profile `q_j(x) = x` at the root of the subdivision tree. -/
noncomputable def rootProfile (q n : ℕ) : ProfilePackage n ((bandD q) ^ (-100 : ℝ)) :=
  ProfilePackage.uniform n (Real.rpow_nonneg (by unfold bandD; positivity) _)

lemma rootProfile_eval (q n : ℕ) (j : Fin n) (x : ℝ) :
    (rootProfile q n).eval j x = x :=
  ProfilePackage.uniform_eval n _ j x

/-- Root auxiliary row sequence (`a_aux p j = 1` identically). -/
def rootAux (n : ℕ) : ℕ+ → Fin n → ℝ := fun _ _ => 1

lemma rootAux_abs_le_one (n : ℕ) (p : ℕ+) (j : Fin n) : |rootAux n p j| ≤ 1 := by
  simp [rootAux]

lemma rootAux_one (n : ℕ) (j : Fin n) : rootAux n 1 j = 1 := rfl

/-- Helper: every `CtrlSite` stamp lies in `[off, off + t.numStamps)`. -/
lemma ctrlSite_stamp_bounds {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp} (off : ℕ) (s : CtrlSite t),
      off ≤ s.stamp off ∧ s.stamp off < off + t.numStamps
  | _, .mk core children, off, .start β => by
      change off ≤ SteinitzNode.bandStartStamp core children off β ∧
        SteinitzNode.bandStartStamp core children off β < off + (SteinitzNode.mk core children).numStamps
      have h1 := off_le_bandStartStamp core children off β
      have h2 := bandAfterStamp_le_end core children off β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h2
      omega
  | _, .mk core children, off, .bdryPrev β _ => by
      change off ≤ SteinitzNode.bandStartStamp core children off β ∧
        SteinitzNode.bandStartStamp core children off β < off + (SteinitzNode.mk core children).numStamps
      have h1 := off_le_bandStartStamp core children off β
      have h2 := bandAfterStamp_le_end core children off β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h2
      omega
  | _, .mk core children, off, .child β cinp h sub => by
      change off ≤ sub.stamp (SteinitzNode.bandStartStamp core children off β + 1) ∧
        sub.stamp (SteinitzNode.bandStartStamp core children off β + 1) <
          off + (SteinitzNode.mk core children).numStamps
      have hsub := ctrlSite_stamp_bounds (SteinitzNode.bandStartStamp core children off β + 1) sub
      have h1 := off_le_bandStartStamp core children off β
      have h2 := bandAfterStamp_le_end core children off β
      have hcs : SteinitzNode.bandChildStamps core children β = (children β cinp h).numStamps := by
        unfold SteinitzNode.bandChildStamps
        split
        · rename_i cinp' hc'
          have : cinp' = cinp := Option.some.inj (hc'.symm.trans h)
          subst this; rfl
        · rename_i hn; cases hn.symm.trans h
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h2
      omega

/-- Helper: `childInput β = some cinp` yields `(hSmall, hBig, hRet)` and `cinp = mkChildInput`. -/
lemma NodeCore.childInput_some_elim {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β : Fin core.D.numBands} {cinp : NodeInput d} (h : core.childInput β = some cinp) :
    ∃ (hSmall : (core.D.bands β).isLarge = false)
      (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
      (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
      cinp = core.mkChildInput β hSmall hBig hRet := by
  unfold NodeCore.childInput at h
  dsimp only at h
  split_ifs at h with hSmall hBig hRet
  injection h with hEq
  exact ⟨hSmall, hBig, hRet, hEq.symm⟩

/-- Helper: `bandChildStamps` for a `some` child equals `child.numStamps`. -/
lemma bandChildStamps_eq_some {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (β : Fin core.D.numBands) {cinp : NodeInput d} (h : core.childInput β = some cinp) :
    SteinitzNode.bandChildStamps core children β = (children β cinp h).numStamps := by
  unfold SteinitzNode.bandChildStamps
  split
  · rename_i cinp' hc'
    have : cinp' = cinp := Option.some.inj (hc'.symm.trans h)
    subst this; rfl
  · rename_i hn; cases hn.symm.trans h

/-- Master chronological prefix-masking equality lemma. -/
lemma mask_eq_of_prefix_agree {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {off k : ℕ} {r₁ r₂ : NodeReply A (.mk core children)}
    (h : ∀ β : Fin core.D.numBands,
      (SteinitzNode.bandStartStamp core children off β < k →
        (r₁ β).1 = (r₂ β).1 ∧ (r₁ β).2.1 = (r₂ β).2.1) ∧
      (∀ (cinp : NodeInput d) (hc : core.childInput β = some cinp),
        NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k (r₁.childOf β hc) =
        NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k (r₂.childOf β hc)) ∧
      (SteinitzNode.bandRepStamp core children off β < k →
        (r₁ β).2.2.1 = (r₂ β).2.2.1 ∧ (r₁ β).2.2.2 = (r₂ β).2.2.2)) :
    NodeReply.mask hA off k r₁ = NodeReply.mask hA off k r₂ := by
  funext β
  obtain ⟨hSt, hCh, hRp⟩ := h β
  dsimp only [NodeReply.mask]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · by_cases hs : SteinitzNode.bandStartStamp core children off β < k
    · simp only [hs, ↓reduceIte]; exact (hSt hs).1
    · simp only [hs, ↓reduceIte]
  · by_cases hs : SteinitzNode.bandStartStamp core children off β < k
    · simp only [hs, ↓reduceIte]; exact (hSt hs).2
    · simp only [hs, ↓reduceIte]
  · rcases Option.eq_none_or_eq_some (core.childInput β) with ho | ⟨cinp, ho⟩
    · by_cases hr : SteinitzNode.bandRepStamp core children off β < k
      · rw [(hRp hr).1]
      · exact OptCase.map_eq_of_none _ _ ho (r₁ β).2.2.1 (r₂ β).2.2.1 (by simp only [hr, ↓reduceIte])
    · have hmap_some : ∀ r : NodeReply A (.mk core children),
          OptCase.map
            (fun _cinp _h rc => NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k rc)
            (fun _ tb => if SteinitzNode.bandRepStamp core children off β < k then tb else
              TermBody.default (core.D.bands β).isLarge core β)
            (r β).2.2.1 =
          OptCase.mkSome (G := fun _ => TermBody (core.D.bands β).isLarge core β) ho
            (NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k (r.childOf β ho)) := fun r => by
        have hEq : (r β).2.2.1 = OptCase.mkSome (G := fun _ => TermBody (core.D.bands β).isLarge core β) ho (r.childOf β ho) :=
          ((OptCase.equivSome (F := fun cinp' h' => NodeReply A (children β cinp' h'))
            (G := fun _ => TermBody (core.D.bands β).isLarge core β) ho).right_inv (r β).2.2.1).symm
        conv_lhs => rw [hEq]
        exact OptCase.map_mkSome_eq
          (F := fun cinp' h' => NodeReply A (children β cinp' h'))
          (G := fun _ => TermBody (core.D.bands β).isLarge core β) _ _ ho (r.childOf β ho)
      rw [hmap_some r₁, hmap_some r₂, hCh cinp ho]
  · by_cases hr : SteinitzNode.bandRepStamp core children off β < k
    · simp only [hr, ↓reduceIte]; exact (hRp hr).2
    · simp only [hr, ↓reduceIte]

/-- Update band `β` of a `NodeReply` with a full new band entry. -/
noncomputable def updateBandEntry {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands)
    (aS : Fin (2 ^ core.bandEntryEffExp β) → ↥(bandSuppA core.D β) → ↥A)
    (aB : PLift (0 < β.1) → Fin (2 ^ core.bandBdryEffExp (prevBandIdx β)) → ↥(bandSuppG core.D (prevBandIdx β)) → ↥A)
    (body : OptCase (core.childInput β) (fun cinp h => NodeReply A (children β cinp h))
      (fun _ => TermBody (core.D.bands β).isLarge core β))
    (tFin : ↥(core.bandCols β) → ↥(bandPerturbGrid inp.q (core.bandCols β).card)) :
    NodeReply A (.mk core children) :=
  fun β' =>
    if h : β' = β then
      h ▸ (aS, aB, body, tFin)
    else r β'

lemma updateBandEntry_self {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands) {aS aB body tFin} :
    updateBandEntry r β aS aB body tFin β = (aS, aB, body, tFin) := by
  unfold updateBandEntry; simp

lemma updateBandEntry_ne {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) {β β' : Fin core.D.numBands} (hne : β' ≠ β)
    {aS aB body tFin} :
    updateBandEntry r β aS aB body tFin β' = r β' := by
  unfold updateBandEntry; rw [dite_eq_right hne]

/-- Update ONLY the child reply slot of band `β`. -/
noncomputable def updateChildReply {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) {cinp : NodeInput d} (hSome : core.childInput β = some cinp)
    (rc : NodeReply A (children β cinp hSome)) : NodeReply A (.mk core children) :=
  updateBandEntry r β (r β).1 (r β).2.1 (OptCase.mkSome hSome rc) (r β).2.2.2

lemma updateChildReply_childOf {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) {cinp : NodeInput d} (hSome : core.childInput β = some cinp)
    (rc : NodeReply A (children β cinp hSome)) :
    (updateChildReply r β hSome rc).childOf β hSome = rc := by
  unfold NodeReply.childOf updateChildReply
  rw [updateBandEntry_self]
  exact (OptCase.equivSome (F := fun cinp' h' => NodeReply A (children β cinp' h'))
    (G := fun _ => TermBody (core.D.bands β).isLarge core β) hSome).left_inv rc

lemma mask_updateChildReply {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (off k : ℕ)
    (β : Fin core.D.numBands) {cinp : NodeInput d} (hSome : core.childInput β = some cinp)
    {rc₁ rc₂ : NodeReply A (children β cinp hSome)}
    (h : NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k rc₁ =
         NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k rc₂) :
    NodeReply.mask hA off k (updateChildReply r β hSome rc₁) =
      NodeReply.mask hA off k (updateChildReply r β hSome rc₂) := by
  funext β'
  by_cases hβ' : β' = β
  · rcases hβ' with rfl
    dsimp only [NodeReply.mask, updateChildReply]
    rw [updateBandEntry_self, updateBandEntry_self]
    dsimp only
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    rw [OptCase.map_mkSome_eq (F := fun cinp' h' => NodeReply A (children β' cinp' h'))
        (G := fun _ => TermBody (core.D.bands β').isLarge core β') _ _ hSome rc₁,
      OptCase.map_mkSome_eq (F := fun cinp' h' => NodeReply A (children β' cinp' h'))
        (G := fun _ => TermBody (core.D.bands β').isLarge core β') _ _ hSome rc₂, h]
  · dsimp only [NodeReply.mask, updateChildReply]
    rw [updateBandEntry_ne r hβ', updateBandEntry_ne r hβ']

/-- Ambient chronological context passed recursively down `playNodeSpec`. -/
structure AmbientPlayCtx (A : Finset ℝ) (hA : A.Nonempty) {d : ℕ} {inp : NodeInput d}
    (t : SteinitzNode d inp) (off : ℕ) where
  R_amb : Type
  splice : NodeReply A t → R_amb
  maskAmb : ℕ → R_amb → R_amb
  hmask_splice : ∀ (k : ℕ) (r₁ r₂ : NodeReply A t),
    NodeReply.mask hA off k r₁ = NodeReply.mask hA off k r₂ →
    maskAmb k (splice r₁) = maskAmb k (splice r₂)
  readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A
  ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ
  hν_prob : ∀ s h u, IsProbVec (ν_at s h u)

/-- Restrict an `AmbientPlayCtx` to child `β` with fixed prefix `r_act`. -/
noncomputable def AmbientPlayCtx.forChild {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {off : ℕ} (ctx : AmbientPlayCtx A hA (.mk core children) off)
    (β : Fin core.D.numBands) {cinp : NodeInput d} (hSome : core.childInput β = some cinp)
    (r_act : NodeReply A (.mk core children)) :
    AmbientPlayCtx A hA (children β cinp hSome) (SteinitzNode.bandStartStamp core children off β + 1) where
  R_amb := ctx.R_amb
  splice := fun rc => ctx.splice (updateChildReply r_act β hSome rc)
  maskAmb := ctx.maskAmb
  hmask_splice := fun k _rc₁ _rc₂ hm =>
    ctx.hmask_splice k _ _ (mask_updateChildReply r_act off k β hSome hm)
  readAct := fun sub h m k => ctx.readAct (.child β cinp hSome sub) h m k
  ν_at := fun sub h u => ctx.ν_at (.child β cinp hSome sub) h u
  hν_prob := fun sub h u => ctx.hν_prob (.child β cinp hSome sub) h u

/-! ### Part 2: `BandPlayCert` and Recursive `NodePlayCert` (Independent of `splice`) -/

/-- Full per-band verification certificate for band `β` of node `.mk core children`. -/
structure BandPlayCert {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (off : ℕ) {R_amb : Type} (r_amb : R_amb) (maskAmb : ℕ → R_amb → R_amb)
    (readAct : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A)
    (ν_at : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ)
    (ν₀ : Fin d × Bool → ℝ)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) : Prop where
  hact_start : ∀ m k,
    readAct (.start β) (maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb) m k = (r β).1 m k
  hact_bdry : ∀ (hβ : 0 < β.1) m k,
    readAct (.bdryPrev β hβ) (maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb) m k = (r β).2.1 ⟨hβ⟩ m k
  hmarks_end : ∀ j ∈ core.bandCols β,
    (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) ≤ r.marks j ∧
    r.marks j ≤ 1 - (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ)
  hmarks_sep : ∀ j₁ ∈ core.bandCols β, ∀ j₂ ∈ core.bandCols β, j₁ ≠ j₂ →
    (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) ≤ |r.marks j₁ - r.marks j₂|
  hmarks_cross : ∀ β' : Fin core.D.numBands, β'.1 < β.1 →
    ∀ j ∈ core.bandCols β, ∀ j' ∈ core.bandCols β',
      (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) ≤ |r.marks j - r.marks j'|
  hmarks_crowd : ∀ u : ℝ,
    (((core.bandCols β).filter fun j =>
      u ≤ r.marks j ∧ r.marks j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β).card : ℝ))).card : ℝ) ≤
      C_prelim_crowd + 1
  hmarks_raw : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
    l2Norm (bandEta hAsub q_in r β x) ≤ (bandT inp.q) ^ (14 : ℝ) ∧
    (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if r.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤
      (inp.q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) ∧
    (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if r.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤
      (bandT inp.q) ^ (14 : ℝ) * (p.1 : ℝ) ^ 12)
  hbandR_decomp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    let H_g := augSubspace inp.K (coordSubspace (bandSuppG core.D β))
    let H_f := augSubspace inp.K (coordSubspace (bandSuppF core.D β))
    let ν_eff := ν_at (.start β) (maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb)
    l2Norm (bandR hAsub q_in ha r β x) ≤ 2 * (bandT inp.q) ^ (14 : ℝ) ∧
    extSeminorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β x)) ≤ (bandT inp.q) ^ (17 : ℕ) ∧
    ∃ (cInd : Fin inp.n_v → ℝ) (node : Fin (2 ^ core.bandEntryEffExp β)),
      (∀ j, j ∉ core.bandCols β → cInd j = 0) ∧
      (∑ j ∈ core.bandCols β, |cInd j| ≤ C_fill_l1) ∧
      (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x node ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        ∃ e : Fin (inp.m + core.data.k) → ℝ,
          e ∈ H_f ∧
          augJoin 0 (bandR hAsub q_in ha r β x) - ((∑ j ∈ core.bandCols β, cInd j • core.vHat j) + e) ∈ H_g ∧
          extSeminorm core.Ehat e ≤ bandT inp.q ∧
          |dotProduct (lawMean μ - lawMean (ν_eff node)) (core.Ehat.V.mulVec e)| ≤
            (2 * C_prior_final ^ (1 + logStar (2 + 2 * inp.q)) / Real.sqrt (d : ℝ)) *
              costCb core.Ehat (classB core.l) H_f H_g (ν_eff node) μ
  hbandR_var : ∀ e : ℤ, (core.D.bands β).nextStart = some e →
    bandR hAsub q_in ha r β 0 = 0 ∧ bandR hAsub q_in ha r β 1 = 0 ∧
    ∃ contPart : ℝ → Fin core.data.k → ℝ,
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ b : Fin core.data.k,
        bandR hAsub q_in ha r β x b =
          (∑ j ∈ core.bandCols β, (if r.marks j ≤ x then (1 : ℝ) else 0) * core.data.Z b j) + contPart x b) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        l2Norm (contPart y - contPart x) ≤
          (bandT inp.q) ^ (15 : ℝ) * (((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))) * (y - x))
  hlarge_decomp : (core.D.bands β).isLarge = true →
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let ν_eff := ν_at (.start β) (maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb)
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      bandU0 hAsub q_in ha r β x = 0 ∧
      bandY hAsub q_in ha r β x = 0 ∧
      bandTermW hAsub q_in ha r β x = augJoin 0 (bandEta0 hAsub q_in ha r β x) ∧
      Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q (core.bandEntryRawExp β)
        (liftBandPrior core β ν_eff ν₀) (core.bandCols β) core.vHat x
        (augJoin 0 (bandEta0 hAsub q_in ha r β x)))
  hdirect_small : (core.D.bands β).isLarge = false →
    ¬ IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) →
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      bandU0 hAsub q_in ha r β x = 0 ∧
      bandTermW hAsub q_in ha r β x ∈ H_a ∧
      extStarNorm core.Ehat (bandTermW hAsub q_in ha r β x) ≤
        C_direct_lift * ((2 + ∑ i ∈ (core.D.bands β).groups, core.data.r i : ℕ) : ℝ) ^ (15 : ℕ) ∧
      (∑ i ∈ (core.D.bands β).groups, core.data.r i = 0 → bandTermW hAsub q_in ha r β x = 0) ∧
      bandY hAsub q_in ha r β x ∈ H_e ∧
      extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ)
  hrec_small : (core.D.bands β).isLarge = false →
    IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) →
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      bandU0 hAsub q_in ha r β x ∈ H_a ∧
      extStarNorm core.Ehat (bandU0 hAsub q_in ha r β x) ≤ 2 * C_clip_l1 ∧
      bandY hAsub q_in ha r β x ∈ H_e ∧
      extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ)

/-- Transfer `BandPlayCert` when `r_amb` changes while preserving `maskAmb (bandStartStamp off β)`,
AND `r` changes only on bands strictly after `β`! -/
lemma BandPlayCert.transfer {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb₁ r_amb₂ : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν_at : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ}
    {r₁ r₂ : NodeReply A (.mk core children)} {β : Fin core.D.numBands}
    (hcert : BandPlayCert hAsub q_in ha off r_amb₁ maskAmb readAct ν_at ν₀ r₁ β)
    (hamb : maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb₁ =
            maskAmb (SteinitzNode.bandStartStamp core children off β) r_amb₂)
    (hband : ∀ β' : Fin core.D.numBands, β'.1 ≤ β.1 → r₁ β' = r₂ β') :
    BandPlayCert hAsub q_in ha off r_amb₂ maskAmb readAct ν_at ν₀ r₂ β := by
  have hentry : BandEntryEq β r₁ r₂ := fun β' hle => by
    have h := hband β' hle; exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
  have hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1 := by rw [hband β le_rfl]
  have hfin : (r₁ β).2.2.2 = (r₂ β).2.2.2 := by rw [hband β le_rfl]
  have hmarks_le : ∀ β' : Fin core.D.numBands, β'.1 ≤ β.1 → ∀ j ∈ core.bandCols β', r₁.marks j = r₂.marks j := by
    intro β' hle j hj
    have hbOf : core.D.bandOf (core.data.groupOf j) = β' := (core.mem_bandCols_iff β' j).mp hj
    unfold NodeReply.marks; dsimp only
    have hEq := hband β' hle
    have h1 : ∀ r : NodeReply A (.mk core children),
        ((r (core.D.bandOf (core.data.groupOf j))).2.2.2 ⟨j, (core.mem_bandCols_iff _ j).mpr rfl⟩ : ℝ) =
        ((r β').2.2.2 ⟨j, hj⟩ : ℝ) := fun r => by
      subst hbOf; rfl
    rw [h1 r₁, h1 r₂, hEq]
  have hmarks_β : ∀ j ∈ core.bandCols β, r₁.marks j = r₂.marks j := hmarks_le β le_rfl
  have hprof : ∀ j ∈ core.bandCols β, ∀ x, bandProf hAsub q_in r₁ j x = bandProf hAsub q_in r₂ j x :=
    fun _ hj x => bandProf_eq_of_bandEntryEq hAsub q_in hentry hj x
  have heta0 : bandEta0 hAsub q_in ha r₁ β = bandEta0 hAsub q_in ha r₂ β :=
    bandEta0_eq_of_band_eq hAsub q_in ha hentry hbody
  have heta : bandEta hAsub q_in r₁ β = bandEta hAsub q_in r₂ β :=
    bandEta_eq_of_band_eq hAsub q_in hentry hfin
  have hU0 : bandU0 hAsub q_in ha r₁ β = bandU0 hAsub q_in ha r₂ β :=
    bandU0_eq_of_bandEntryEq hAsub q_in ha hentry
  have hW : bandTermW hAsub q_in ha r₁ β = bandTermW hAsub q_in ha r₂ β :=
    bandTermW_eq_of_band_eq hAsub q_in ha hentry hbody
  have hY : bandY hAsub q_in ha r₁ β = bandY hAsub q_in ha r₂ β :=
    bandY_eq_of_band_eq hAsub q_in ha hentry hbody
  have hR : bandR hAsub q_in ha r₁ β = bandR hAsub q_in ha r₂ β :=
    bandR_eq_of_band_eq hAsub q_in ha hentry hbody hfin
  refine {
    hact_start := fun m k => by rw [← hamb, ← hband β le_rfl]; exact hcert.hact_start m k
    hact_bdry := fun hβ m k => by rw [← hamb, ← hband β le_rfl]; exact hcert.hact_bdry hβ m k
    hmarks_end := fun j hj => by rw [← hmarks_β j hj]; exact hcert.hmarks_end j hj
    hmarks_sep := fun j₁ hj₁ j₂ hj₂ hne => by
      rw [← hmarks_β j₁ hj₁, ← hmarks_β j₂ hj₂]; exact hcert.hmarks_sep j₁ hj₁ j₂ hj₂ hne
    hmarks_cross := fun β' hlt j hj j' hj' => by
      rw [← hmarks_β j hj, ← hmarks_le β' hlt.le j' hj']; exact hcert.hmarks_cross β' hlt j hj j' hj'
    hmarks_crowd := fun u => by
      have hfeq : ((core.bandCols β).filter fun j =>
          u ≤ r₂.marks j ∧ r₂.marks j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β).card : ℝ))) =
          ((core.bandCols β).filter fun j =>
          u ≤ r₁.marks j ∧ r₁.marks j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β).card : ℝ))) := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, hp⟩ => ⟨hm, by rwa [hmarks_β j hm]⟩, fun ⟨hm, hp⟩ => ⟨hm, by rwa [← hmarks_β j hm]⟩⟩
      rw [hfeq]; exact hcert.hmarks_crowd u
    hmarks_raw := fun x hx0 hx1 => by
      obtain ⟨h1, h2, h3⟩ := hcert.hmarks_raw x hx0 hx1
      refine ⟨by rw [← heta]; exact h1, fun c => ?_, fun p => ?_⟩
      · have hEq : (∑ j ∈ core.bandCols β, ((if r₂.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r₂ j x) *
            (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q))) =
          ∑ j ∈ core.bandCols β, ((if r₁.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r₁ j x) *
            (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) :=
          Finset.sum_congr rfl fun j hj => by rw [← hmarks_β j hj, ← hprof j hj x]
        rw [hEq]; exact h2 c
      · have hEq : (∑ j ∈ core.bandCols β, ((if r₂.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r₂ j x) * a_aux p j) =
          ∑ j ∈ core.bandCols β, ((if r₁.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r₁ j x) * a_aux p j :=
          Finset.sum_congr rfl fun j hj => by rw [← hmarks_β j hj, ← hprof j hj x]
        rw [hEq]; exact h3 p
    hbandR_decomp := fun x hx0 hx1 => by
      dsimp only; rw [← hR, ← hamb]; exact hcert.hbandR_decomp x hx0 hx1
    hbandR_var := fun e hnxt => by
      obtain ⟨h0, h1, cp, hcp_eq, hcp_lip⟩ := hcert.hbandR_var e hnxt
      refine ⟨by rw [← hR]; exact h0, by rw [← hR]; exact h1, cp, fun x hx0 hx1 b => ?_, hcp_lip⟩
      rw [← hR, hcp_eq x hx0 hx1 b]
      congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hmarks_β j hj]
    hlarge_decomp := fun hL x hx0 hx1 => by
      rw [← hU0, ← hY, ← hW, ← heta0, ← hamb]; exact hcert.hlarge_decomp hL x hx0 hx1
    hdirect_small := fun hS hNB x hx0 hx1 => by
      rw [← hU0, ← hW, ← hY]; exact hcert.hdirect_small hS hNB x hx0 hx1
    hrec_small := fun hS hB x hx0 hx1 => by
      rw [← hU0, ← hY]; exact hcert.hrec_small hS hB x hx0 hx1 }

/-- Full recursive node verification certificate across subtree `t` (independent of `splice`). -/
def NodePlayCert {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (_q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} (_ha : ∀ p j, |a_aux p j| ≤ 1)
      (_off : ℕ) {R_amb : Type} (_r_amb : R_amb) (_maskAmb : ℕ → R_amb → R_amb)
      (_readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A)
      (_ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ)
      (_ν₀ : Fin d × Bool → ℝ)
      (_r : NodeReply A t), Prop
  | inp, .mk core children, q_in, a_aux, ha, off, _R_amb, r_amb, maskAmb, readAct, ν_at, ν₀, r =>
      -- (1) Every band has its full `BandPlayCert`:
      (∀ β : Fin core.D.numBands, BandPlayCert hAsub q_in ha off r_amb maskAmb readAct ν_at ν₀ r β) ∧
      -- (2) Every recursive small-band child has its full `NodePlayCert`:
      (∀ (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
         (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
         (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
         let hSome := core.childInput_eq_some β hSmall hBig hRet
         let cinp := core.mkChildInput β hSmall hBig hRet
         NodePlayCert hAsub (children β cinp hSome)
           (smallClipQPrime hAsub q_in ha r β hSmall hBig)
           (childAux_abs_le_one core ha β hSmall hBig hRet)
           (SteinitzNode.bandStartStamp core children off β + 1)
           r_amb maskAmb
           (fun sub => readAct (.child β cinp hSome sub))
           (fun sub => ν_at (.child β cinp hSome sub))
           ν₀ (r.childOf β hSome)) ∧
      -- (3) Node-level rough & residual guarantees from `subdivision_rough_and_residual`:
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        nodeDv hAsub q_in r x ∈ inp.H ∧
        extStarNorm inp.E (nodeDv hAsub q_in r x) ≤ 1 ∧
        extStarNorm inp.E (core.liftedError (fun j => (if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x)) ≤
          (bandT inp.q) ^ (160 : ℝ)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin inp.n_v, ((if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * a_aux p j| ≤
          (bandT inp.q) ^ (150 : ℝ) * (p.1 : ℝ) ^ 12) ∧
      (∀ j : Fin inp.n_v,
        (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ) ≤ r.marks j ∧
        r.marks j ≤ 1 - (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ)) ∧
      (∀ j₁ j₂ : Fin inp.n_v, j₁ ≠ j₂ →
        (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ) ≤ |r.marks j₁ - r.marks j₂|) ∧
      (∀ u w : ℝ, 0 ≤ w →
        ((Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1).card : ℝ) * w ≤ (bandD inp.q) ^ (-1 : ℝ) →
        ((Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1 ∧
          u ≤ r.marks i ∧ r.marks i ≤ u + w).card : ℝ) ≤ 1)

/-- Transfer `NodePlayCert` across ambient replies agreeing on all timestamps `< off + t.numStamps`. -/
lemma NodePlayCert.transfer_amb {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
      {off : ℕ} {R_amb : Type} {r_amb₁ r_amb₂ : R_amb} {maskAmb : ℕ → R_amb → R_amb}
      {readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
      {ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
      {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A t},
      NodePlayCert hAsub t q_in ha off r_amb₁ maskAmb readAct ν_at ν₀ r →
      (∀ k : ℕ, off ≤ k → k < off + t.numStamps → maskAmb k r_amb₁ = maskAmb k r_amb₂) →
      NodePlayCert hAsub t q_in ha off r_amb₂ maskAmb readAct ν_at ν₀ r
  | _inp, .mk core children, _q_in, _a_aux, _ha, off, _R_amb, _r_amb₁, _r_amb₂, _maskAmb, _readAct, _ν_at, _ν₀, _r,
    ⟨hBands, hCh, hNode⟩, hamb => by
      refine ⟨fun β => (hBands β).transfer (hamb _ (off_le_bandStartStamp core children off β) (by
        have h2 := bandAfterStamp_le_end core children off β
        unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h2; omega)) (fun _ _ => rfl),
        fun β hSmall hBig hRet => ?_, hNode⟩
      let hSome := core.childInput_eq_some β hSmall hBig hRet
      exact NodePlayCert.transfer_amb (hCh β hSmall hBig hRet) fun k hk1 hk2 =>
        hamb k (by have := off_le_bandStartStamp core children off β; omega) (by
          have h2 := bandAfterStamp_le_end core children off β
          have hcs := bandChildStamps_eq_some core children β hSome
          unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h2; omega)

/-- Every `NodePlayCert` implies `r.validMarks`. -/
lemma NodePlayCert.validMarks {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν_at : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A (.mk core children)}
    (hcert : NodePlayCert hAsub (.mk core children) q_in ha off r_amb maskAmb readAct ν_at ν₀ r) :
    r.validMarks := by
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hnv_pos : (0 : ℝ) < (inp.n_v : ℝ) := by exact_mod_cast inp.hn_v
  have hgap : (0 : ℝ) < (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ) := div_pos (Real.rpow_pos_of_pos hT_pos _) hnv_pos
  refine ⟨fun j₁ j₂ heq => ?_, fun j => ?_⟩
  · by_contra hne
    have hsep := hcert.2.2.2.2.2.1 j₁ j₂ hne
    rw [heq, sub_self, abs_zero] at hsep
    linarith only [hsep, hgap]
  · have h1 := hcert.2.2.2.2.1 j
    exact ⟨by linarith only [h1.1, hgap], by linarith only [h1.2, hgap]⟩

/-- Every `NodePlayCert` implies `hmatch` across ALL `CtrlSite`s in subtree `t`! -/
lemma NodePlayCert.hmatch {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
      {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
      {readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
      {ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
      {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A t},
      NodePlayCert hAsub t q_in ha off r_amb maskAmb readAct ν_at ν₀ r →
      ∀ (s : CtrlSite t) (m : Fin (2 ^ s.exp)) (k : ↥s.cell.supp),
        readAct s (maskAmb (s.stamp off) r_amb) m k = CtrlSite.readAct r s m k
  | _inp, .mk core children, _q_in, _a_aux, _ha, off, _R_amb, _r_amb, _maskAmb, _readAct, _ν_at, _ν₀, _r,
    ⟨hBands, hCh, _⟩, .start β, m, k => (hBands β).hact_start m k
  | _inp, .mk core children, _q_in, _a_aux, _ha, off, _R_amb, _r_amb, _maskAmb, _readAct, _ν_at, _ν₀, _r,
    ⟨hBands, hCh, _⟩, .bdryPrev β hβ, m, k => (hBands β).hact_bdry hβ m k
  | _inp, .mk core children, _q_in, _a_aux, _ha, off, _R_amb, _r_amb, _maskAmb, _readAct, _ν_at, _ν₀, _r,
    ⟨_hBands, hCh, _⟩, .child β cinp hSome sub, m, k => by
      obtain ⟨hSmall, hBig, hRet, rfl⟩ := core.childInput_some_elim hSome
      exact NodePlayCert.hmatch (hCh β hSmall hBig hRet) sub m k

/-! ### Part 3: Chronological Band Loop (`playBandsSpec`) & Recursive Node Play (`playNodeSpec`) -/

/-- Helper: transport `NodePlayCert` across equal `q_in` and `r`. -/
lemma NodePlayCert.of_eq {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ}
    {inp : NodeInput d} {t : SteinitzNode d inp}
    {q₁ q₂ : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ} {r₁ r₂ : NodeReply A t}
    (hq : q₁ = q₂) (hr : r₁ = r₂)
    (hc : NodePlayCert hAsub t q₁ ha off r_amb maskAmb readAct ν_at ν₀ r₁) :
    NodePlayCert hAsub t q₂ ha off r_amb maskAmb readAct ν_at ν₀ r₂ := by
  subst hq; subst hr; exact hc

/-- Helper: transport `NodePlayCert` across equal `ν_at` functions. -/
lemma NodePlayCert.of_ν_eq {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ}
    {inp : NodeInput d} {t : SteinitzNode d inp}
    {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν₁ ν₂ : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A t}
    (hν : ν₁ = ν₂)
    (hc : NodePlayCert hAsub t q_in ha off r_amb maskAmb readAct ν₁ ν₀ r) :
    NodePlayCert hAsub t q_in ha off r_amb maskAmb readAct ν₂ ν₀ r := by
  subst hν; exact hc

/-- Helper: extract the exact hypothesis bundle of `rec_small_band_bridge` from any child `NodePlayCert`. -/
lemma NodePlayCert.rec_small_hyp {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {inp : NodeInput d} {t : SteinitzNode d inp}
    {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν_at : (s : CtrlSite t) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A t}
    (hcc : NodePlayCert hAsub t q_in ha off r_amb maskAmb readAct ν_at ν₀ r) :
    (∀ u, (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ) ≤ r.marksAny u ∧
          r.marksAny u ≤ 1 - (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ)) ∧
    (∀ u₁ u₂, u₁ ≠ u₂ → (bandT inp.q) ^ (-40 : ℝ) / (inp.n_v : ℝ) ≤ |r.marksAny u₁ - r.marksAny u₂|) ∧
    (∀ x, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ u, ((if r.marksAny u ≤ x then (1 : ℝ) else 0) - q_in.eval u x) * a_aux p u| ≤
        (bandT inp.q) ^ (150 : ℝ) * (p.1 : ℝ) ^ 12) ∧
    (∀ u w, 0 ≤ w →
      ((Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1).card : ℝ) * w ≤ (bandD inp.q) ^ (-1 : ℝ) →
      ((Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1 ∧ u ≤ r.marksAny i ∧ r.marksAny i ≤ u + w).card : ℝ) ≤ 1) ∧
    (∀ x, 0 ≤ x → x ≤ 1 →
      extStarNorm inp.E (t.liftedErrorAny fun u => (if r.marksAny u ≤ x then (1 : ℝ) else 0) - q_in.eval u x) ≤
        (bandT inp.q) ^ (160 : ℝ) ∧
      t.liftedErrorAny (fun u => (if r.marksAny u ≤ x then (1 : ℝ) else 0) - q_in.eval u x) -
        ∑ u, ((if r.marksAny u ≤ x then (1 : ℝ) else 0) - q_in.eval u x) • inp.cols u ∈ inp.K) := by
  cases t with
  | mk cCore cCh =>
    exact ⟨hcc.2.2.2.2.1, hcc.2.2.2.2.2.1, hcc.2.2.2.1, hcc.2.2.2.2.2.2, fun x hx0 hx1 =>
      ⟨(hcc.2.2.1 x hx0 hx1).2.2, cCore.liftedError_mod _⟩⟩

/-- Helper: marks at `updateBandEntry` on band `β` match `tFin`. -/
lemma marks_updateBandEntry_self {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands) {aS aB body tFin}
    {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) :
    (updateBandEntry r β aS aB body tFin).marks j = (tFin ⟨j, hj⟩ : ℝ) := by
  have hbOf : core.D.bandOf (core.data.groupOf j) = β := (core.mem_bandCols_iff β j).mp hj
  unfold NodeReply.marks; dsimp only
  have h1 : ∀ r' : NodeReply A (.mk core children),
      ((r' (core.D.bandOf (core.data.groupOf j))).2.2.2 ⟨j, (core.mem_bandCols_iff _ j).mpr rfl⟩ : ℝ) =
      ((r' β).2.2.2 ⟨j, hj⟩ : ℝ) := fun r' => by subst hbOf; rfl
  rw [h1, updateBandEntry_self]

/-- Helper: marks at `updateBandEntry` on any band `β' ≠ β` match `r.marks`. -/
lemma marks_updateBandEntry_ne {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) {β β' : Fin core.D.numBands} (hne : β' ≠ β)
    {aS aB body tFin} {j : Fin inp.n_v} (hj : j ∈ core.bandCols β') :
    (updateBandEntry r β aS aB body tFin).marks j = r.marks j := by
  have hbOf : core.D.bandOf (core.data.groupOf j) = β' := (core.mem_bandCols_iff β' j).mp hj
  unfold NodeReply.marks; dsimp only
  have h1 : ∀ r' : NodeReply A (.mk core children),
      ((r' (core.D.bandOf (core.data.groupOf j))).2.2.2 ⟨j, (core.mem_bandCols_iff _ j).mpr rfl⟩ : ℝ) =
      ((r' β').2.2.2 ⟨j, hj⟩ : ℝ) := fun r' => by subst hbOf; rfl
  rw [h1, h1, updateBandEntry_ne r hne]

/-- Helper: execute a single band `β` body (large, recursive small, or direct small),
isolated as its own definition to keep tactic elaboration fast and lean. -/
noncomputable def playBandBody {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {off : ℕ} (ctx : AmbientPlayCtx A hA (.mk core children) off)
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (playChild : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d) (hSome : core.childInput β = some cinp)
      (cCtx : AmbientPlayCtx A hA (children β cinp hSome) (SteinitzNode.bandStartStamp core children off β + 1))
      (qC : ProfilePackage cinp.n_v ((bandD cinp.q) ^ (-100 : ℝ)))
      (aC : ℕ+ → Fin cinp.n_v → ℝ) (haC : ∀ p j, |aC p j| ≤ 1) (_haC1 : ∀ j, aC 1 j = 1),
      { rc : NodeReply A (children β cinp hSome) //
        NodePlayCert hAsub (children β cinp hSome) qC haC
          (SteinitzNode.bandStartStamp core children off β + 1)
          (cCtx.splice rc) cCtx.maskAmb cCtx.readAct cCtx.ν_at ν₀ rc })
    (r_prev : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) :
    let sStart : ℕ := SteinitzNode.bandStartStamp core children off β
    let h_entry := ctx.maskAmb sStart (ctx.splice r_prev)
    let aStart := ctx.readAct (.start β) h_entry
    let aBdry : PLift (0 < β.1) → Fin (2 ^ core.bandBdryEffExp (prevBandIdx β)) → ↥(bandSuppG core.D (prevBandIdx β)) → ↥A :=
      fun ⟨hβ⟩ => ctx.readAct (.bdryPrev β hβ) h_entry
    let r_act := updateBandEntry r_prev β aStart aBdry (r_prev β).2.2.1 (r_prev β).2.2.2
    let ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ := ctx.ν_at (.start β) h_entry
    { body : OptCase (core.childInput β) (fun cinp h => NodeReply A (children β cinp h))
        (fun _ => TermBody (core.D.bands β).isLarge core β) //
      let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
      let t0 := prelimMarks hAsub q_in ha r_body β
      let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
      let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
      let isFinal := (core.D.bands β).nextStart.isNone
      (∀ j ∈ core.bandCols β, 0 < t0 j ∧ t0 j < 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (bandEta0 hAsub q_in ha r_body β x) ≤ (bandT inp.q) ^ (12 : ℝ) ∧
        (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) * E0 c j| ≤ (inp.q : ℝ) ^ (110 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) * a_aux p j| ≤ (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
      (∀ u : ℝ, (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / ((core.bandCols β).card : ℝ)).card : ℝ) ≤ C_prelim_crowd) ∧
      (isFinal = false → ∀ c : Fin (2 ^ j_e),
        (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
          t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell) ∧
      ((core.D.bands β).isLarge = true → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        bandU0 hAsub q_in ha r_body β x = 0 ∧
        bandY hAsub q_in ha r_body β x = 0 ∧
        bandTermW hAsub q_in ha r_body β x = augJoin 0 (bandEta0 hAsub q_in ha r_body β x) ∧
        Nonempty (LargeBandDecomp core.Ehat (augSubspace inp.K (coordSubspace (bandSuppA core.D β)))
          (augSubspace inp.K (coordSubspace (bandSuppE core.D β))) inp.q (core.bandEntryRawExp β)
          (liftBandPrior core β ν_eff ν₀) (core.bandCols β) core.vHat x
          (augJoin 0 (bandEta0 hAsub q_in ha r_body β x)))) ∧
      ((core.D.bands β).isLarge = false → ¬ IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) →
        ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          bandU0 hAsub q_in ha r_body β x = 0 ∧
          bandTermW hAsub q_in ha r_body β x ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) ∧
          extStarNorm core.Ehat (bandTermW hAsub q_in ha r_body β x) ≤
            C_direct_lift * ((2 + ∑ i ∈ (core.D.bands β).groups, core.data.r i : ℕ) : ℝ) ^ (15 : ℕ) ∧
          (∑ i ∈ (core.D.bands β).groups, core.data.r i = 0 → bandTermW hAsub q_in ha r_body β x = 0) ∧
          bandY hAsub q_in ha r_body β x ∈ augSubspace inp.K (coordSubspace (bandSuppE core.D β)) ∧
          extSeminorm core.Ehat (bandY hAsub q_in ha r_body β x) ≤ (bandT inp.q) ^ (17 : ℕ)) ∧
      ((core.D.bands β).isLarge = false → IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) →
        ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          bandU0 hAsub q_in ha r_body β x ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) ∧
          extStarNorm core.Ehat (bandU0 hAsub q_in ha r_body β x) ≤ 2 * C_clip_l1 ∧
          bandY hAsub q_in ha r_body β x ∈ augSubspace inp.K (coordSubspace (bandSuppE core.D β)) ∧
          extSeminorm core.Ehat (bandY hAsub q_in ha r_body β x) ≤ (bandT inp.q) ^ (17 : ℕ)) ∧
      (∀ (hSmall : (core.D.bands β).isLarge = false)
         (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
         (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
         let hSome := core.childInput_eq_some β hSmall hBig hRet
         let cinp := core.mkChildInput β hSmall hBig hRet
         NodePlayCert hAsub (children β cinp hSome)
           (smallClipQPrime hAsub q_in ha r_body β hSmall hBig)
           (childAux_abs_le_one core ha β hSmall hBig hRet)
           (sStart + 1) (ctx.splice r_body) ctx.maskAmb
           (fun sub => ctx.readAct (.child β cinp hSome sub))
           (fun sub => ctx.ν_at (.child β cinp hSome sub))
           ν₀ (r_body.childOf β hSome)) } := by
  classical
  intro sStart h_entry aStart aBdry r_act ν_eff
  have hν_eff : ∀ u, IsProbVec (ν_eff u) := ctx.hν_prob (.start β) h_entry
  let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
  by_cases hLarge : (core.D.bands β).isLarge = true
  · have hNone : core.childInput β = none := by
      unfold NodeCore.childInput; dsimp only; rw [dite_eq_right (by rw [hLarge]; decide)]
    have hLB := large_band_bridge hAsub hd q_in ha r_act β hLarge ν_eff hν_eff hν₀
    let t0_raw := Classical.choose hLB
    have ht0_spec := Classical.choose_spec hLB
    have hTB : TermBody (core.D.bands β).isLarge core β =
        (↥(core.bandCols β) → ↥(largeBandGrid (core.bandCols β).card)) := by
      unfold TermBody; rw [ite_eq_left hLarge]
    let tb : TermBody (core.D.bands β).isLarge core β :=
      hTB.mpr (fun j => ⟨t0_raw j.1, ht0_spec.1 j.1 j.2⟩)
    let body := OptCase.mkNone (F := fun cinp h => NodeReply A (children β cinp h))
      (G := fun _ => TermBody (core.D.bands β).isLarge core β) hNone tb
    refine ⟨body, ?_⟩
    let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
    have hentry_ab : BandEntryEq β r_act r_body := fun β' _ => by
      by_cases hEq : β' = β
      · subst β'
        have hrb : r_body β = (aStart, aBdry, body, (r_act β).2.2.2) := updateBandEntry_self r_act β
        have hra : r_act β = (aStart, aBdry, (r_prev β).2.2.1, (r_prev β).2.2.2) := updateBandEntry_self r_prev β
        rw [hrb, hra]; exact ⟨rfl, rfl⟩
      · have hrb : r_body β' = r_act β' := updateBandEntry_ne r_act hEq
        rw [hrb]; exact ⟨rfl, rfl⟩
    have hprof_ab : ∀ j ∈ core.bandCols β, ∀ x,
        bandProf hAsub q_in r_body j x = bandProf hAsub q_in r_act j x := fun _ hj x =>
      (bandProf_eq_of_bandEntryEq hAsub q_in hentry_ab hj x).symm
    have ht0_eq : ∀ j ∈ core.bandCols β, prelimMarks hAsub q_in ha r_body β j = t0_raw j := fun j hj => by
      dsimp only [prelimMarks]
      rw [dite_eq_left hj, dite_eq_left hLarge]
      have hbody_eq : (r_body β).2.2.1 = body :=
        congrArg (fun p => p.2.2.1) (updateBandEntry_self r_act β)
      have hlp := largePrelimOf_mkNone r_body β hNone hLarge (fun j' => ⟨t0_raw j'.1, ht0_spec.1 j'.1 j'.2⟩) hTB hbody_eq
      rw [hlp]
    have heta0_eq : ∀ x, bandEta0 hAsub q_in ha r_body β x =
        fun b => ∑ j ∈ core.bandCols β, ((if t0_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_act j x) * core.data.Z b j := fun x => by
      ext b; unfold bandEta0
      exact Finset.sum_congr rfl fun j hj => by rw [ht0_eq j hj, hprof_ab j hj x]
    refine ⟨fun j hj => by rw [ht0_eq j hj]; exact ht0_spec.2.1 j hj,
      fun x hx0 hx1 => ?_, fun u => ?_, fun hnotFin c => ?_, fun _ x hx0 hx1 => ?_,
      fun hS => (by rw [hLarge] at hS; cases hS),
      fun hS => (by rw [hLarge] at hS; cases hS),
      fun hS => (by rw [hLarge] at hS; cases hS)⟩
    · obtain ⟨hZ, hE, hA_err⟩ := ht0_spec.2.2.1 x hx0 hx1
      refine ⟨by rw [heta0_eq x]; exact hZ, fun c => ?_, fun p => ?_⟩
      · have hEq : (∑ j ∈ core.bandCols β, ((if prelimMarks hAsub q_in ha r_body β j ≤ x then (1 : ℝ) else 0) -
            bandProf hAsub q_in r_body j x) * (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q))) =
          ∑ j ∈ core.bandCols β, ((if t0_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_act j x) *
            (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) :=
          Finset.sum_congr rfl fun j hj => by rw [ht0_eq j hj, hprof_ab j hj x]
        rw [hEq]; exact hE c
      · have hEq : (∑ j ∈ core.bandCols β, ((if prelimMarks hAsub q_in ha r_body β j ≤ x then (1 : ℝ) else 0) -
            bandProf hAsub q_in r_body j x) * a_aux p j) =
          ∑ j ∈ core.bandCols β, ((if t0_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_act j x) * a_aux p j :=
          Finset.sum_congr rfl fun j hj => by rw [ht0_eq j hj, hprof_ab j hj x]
        rw [hEq]; exact hA_err p
    · have hfeq : ((core.bandCols β).filter fun j =>
          u ≤ prelimMarks hAsub q_in ha r_body β j ∧
          prelimMarks hAsub q_in ha r_body β j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / ((core.bandCols β).card : ℝ)) =
          ((core.bandCols β).filter fun j =>
          u ≤ t0_raw j ∧ t0_raw j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / ((core.bandCols β).card : ℝ)) := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, hp⟩ => ⟨hm, by rwa [← ht0_eq j hm]⟩, fun ⟨hm, hp⟩ => ⟨hm, by rwa [ht0_eq j hm]⟩⟩
      rw [hfeq]; exact ht0_spec.2.2.2.1 u
    · have hfeq : ((core.bandCols β).filter fun j =>
          core.isSlowBand β j = true ∧ dyadicNode j_e c < prelimMarks hAsub q_in ha r_body β j ∧
          prelimMarks hAsub q_in ha r_body β j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) =
          ((core.bandCols β).filter fun j =>
          core.isSlowBand β j = true ∧ dyadicNode j_e c < t0_raw j ∧
          t0_raw j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, hp⟩ => ⟨hm, by rwa [← ht0_eq j hm]⟩, fun ⟨hm, hp⟩ => ⟨hm, by rwa [ht0_eq j hm]⟩⟩
      rw [hfeq]; exact ht0_spec.2.2.2.2.1 hnotFin c
    · have hU : bandU0 hAsub q_in ha r_body β x = 0 := by unfold bandU0; rw [dite_eq_left hLarge]
      have hW : bandTermW hAsub q_in ha r_body β x = augJoin 0 (bandEta0 hAsub q_in ha r_body β x) := by
        unfold bandTermW; rw [dite_eq_left hLarge]
      have hY : bandY hAsub q_in ha r_body β x = 0 := by unfold bandY; rw [hW, hU, sub_self, sub_zero]
      exact ⟨hU, hY, hW, by rw [heta0_eq x]; exact ht0_spec.2.2.2.2.2 x hx0 hx1⟩
  · have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hLarge
    by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
    · by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
      · let hSome := core.childInput_eq_some β hSmall hBig hRet
        let cinp := core.mkChildInput β hSmall hBig hRet
        let qP := smallClipQPrime hAsub q_in ha r_act β hSmall hBig
        let cCtx := ctx.forChild β hSome r_act
        let childPlay := playChild β cinp hSome cCtx qP
          (childAux core a_aux β hSmall hBig hRet)
          (childAux_abs_le_one core ha β hSmall hBig hRet)
          (childAux_one core a_aux β hSmall hBig hRet)
        let rc := childPlay.1
        have hrc_cert := childPlay.2
        let body := OptCase.mkSome (F := fun cinp' h => NodeReply A (children β cinp' h))
          (G := fun _ => TermBody (core.D.bands β).isLarge core β) hSome rc
        refine ⟨body, ?_⟩
        let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
        have hr_body_eq : r_body = updateChildReply r_act β hSome rc := by
          funext β'; by_cases hβ' : β' = β
          · subst β'
            have h1 : r_body β = (aStart, aBdry, body, (r_act β).2.2.2) := updateBandEntry_self r_act β
            have h2 : updateChildReply r_act β hSome rc β = ((r_act β).1, (r_act β).2.1, body, (r_act β).2.2.2) :=
              updateBandEntry_self r_act β
            have h3 : r_act β = (aStart, aBdry, (r_prev β).2.2.1, (r_prev β).2.2.2) := updateBandEntry_self r_prev β
            rw [h1, h2, h3]
            rfl
          · exact (updateBandEntry_ne r_act hβ').trans (updateBandEntry_ne r_act hβ').symm
        have hentry_ab : BandEntryEq β r_act r_body := fun β' _ => by
          by_cases hEq : β' = β
          · subst β'
            have h1 : r_body β = (aStart, aBdry, body, (r_act β).2.2.2) := updateBandEntry_self r_act β
            have h2 : r_act β = (aStart, aBdry, (r_prev β).2.2.1, (r_prev β).2.2.2) := updateBandEntry_self r_prev β
            rw [h1, h2]; exact ⟨rfl, rfl⟩
          · have h1 : r_body β' = r_act β' := updateBandEntry_ne r_act hEq
            rw [h1]; exact ⟨rfl, rfl⟩
        have hqP_eq : qP = smallClipQPrime hAsub q_in ha r_body β hSmall hBig :=
          smallClipQPrime_eq_of_bandEntryEq hAsub q_in ha hSmall hBig hentry_ab
        have hchOf : rc = r_body.childOf β hSome := by
          rw [hr_body_eq, updateChildReply_childOf]
        have hrc_cert' : NodePlayCert hAsub (children β cinp hSome)
            (smallClipQPrime hAsub q_in ha r_body β hSmall hBig)
            (childAux_abs_le_one core ha β hSmall hBig hRet)
            (sStart + 1) (ctx.splice r_body) ctx.maskAmb
            (fun sub => ctx.readAct (.child β cinp hSome sub))
            (fun sub => ctx.ν_at (.child β cinp hSome sub))
            ν₀ (r_body.childOf β hSome) := by
          have h1 : NodePlayCert hAsub (children β cinp hSome) qP
              (childAux_abs_le_one core ha β hSmall hBig hRet)
              (sStart + 1) (ctx.splice r_body) ctx.maskAmb
              (fun sub => ctx.readAct (.child β cinp hSome sub))
              (fun sub => ctx.ν_at (.child β cinp hSome sub))
              ν₀ rc := by
            rw [hr_body_eq]; exact hrc_cert
          exact NodePlayCert.of_eq hqP_eq hchOf h1
        have hbridge := rec_small_band_bridge hAsub q_in ha r_body β hSmall hBig
          (fun _ => hrc_cert'.rec_small_hyp)
        exact ⟨hbridge.1, hbridge.2.1, hbridge.2.2.1, hbridge.2.2.2.1,
          fun hL => (hLarge hL).elim,
          fun _ hNB => (hNB hBig).elim,
          fun _ _ => hbridge.2.2.2.2,
          fun _ _ _ => hrc_cert'⟩
      · have hNone : core.childInput β = none := by
          unfold NodeCore.childInput; dsimp only
          rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet]
        let body := OptCase.mkNone (F := fun cinp h => NodeReply A (children β cinp h))
          (G := fun _ => TermBody (core.D.bands β).isLarge core β)
          hNone (TermBody.default (core.D.bands β).isLarge core β)
        refine ⟨body, ?_⟩
        let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
        have hbridge := rec_small_band_bridge hAsub q_in ha r_body β hSmall hBig
          (fun hRet' => (hRet hRet').elim)
        exact ⟨hbridge.1, hbridge.2.1, hbridge.2.2.1, hbridge.2.2.2.1,
          fun hL => (hLarge hL).elim,
          fun _ hNB => (hNB hBig).elim,
          fun _ _ => hbridge.2.2.2.2,
          fun _ _ hRet' => (hRet hRet').elim⟩
    · have hNone : core.childInput β = none := by
        unfold NodeCore.childInput; dsimp only
        rw [dite_eq_left hSmall, dite_eq_right hBig]
      let body := OptCase.mkNone (F := fun cinp h => NodeReply A (children β cinp h))
        (G := fun _ => TermBody (core.D.bands β).isLarge core β)
        hNone (TermBody.default (core.D.bands β).isLarge core β)
      refine ⟨body, ?_⟩
      let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
      have hbridge := direct_small_band_bridge hAsub q_in ha r_body β hSmall hBig
      exact ⟨hbridge.1, hbridge.2.1, hbridge.2.2.1, hbridge.2.2.2.1,
        fun hL => (hLarge hL).elim,
        fun _ _ => hbridge.2.2.2.2,
        fun _ hB => (hBig hB).elim,
        fun _ hB => (hBig hB).elim⟩

/-- Helper: execute a single band step `m → m + 1`, updating `r_prev` to `r_next` and transferring
all `< m` band and child certificates. -/
noncomputable def playBandStep {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1) (ha1 : ∀ j, a_aux 1 j = 1)
    {off : ℕ} (ctx : AmbientPlayCtx A hA (.mk core children) off)
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (playChild : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d) (hSome : core.childInput β = some cinp)
      (cCtx : AmbientPlayCtx A hA (children β cinp hSome) (SteinitzNode.bandStartStamp core children off β + 1))
      (qC : ProfilePackage cinp.n_v ((bandD cinp.q) ^ (-100 : ℝ)))
      (aC : ℕ+ → Fin cinp.n_v → ℝ) (haC : ∀ p j, |aC p j| ≤ 1) (_haC1 : ∀ j, aC 1 j = 1),
      { rc : NodeReply A (children β cinp hSome) //
        NodePlayCert hAsub (children β cinp hSome) qC haC
          (SteinitzNode.bandStartStamp core children off β + 1)
          (cCtx.splice rc) cCtx.maskAmb cCtx.readAct cCtx.ν_at ν₀ rc })
    (m : ℕ) (hm : m + 1 ≤ core.D.numBands)
    (r_prev : NodeReply A (.mk core children))
    (hprev_bands : ∀ β : Fin core.D.numBands, β.1 < m →
      BandPlayCert hAsub q_in ha off (ctx.splice r_prev) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r_prev β)
    (hprev_ch : ∀ (β : Fin core.D.numBands), β.1 < m →
      ∀ (hSmall : (core.D.bands β).isLarge = false)
        (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
        (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
        let hSome := core.childInput_eq_some β hSmall hBig hRet
        let cinp := core.mkChildInput β hSmall hBig hRet
        NodePlayCert hAsub (children β cinp hSome)
          (smallClipQPrime hAsub q_in ha r_prev β hSmall hBig)
          (childAux_abs_le_one core ha β hSmall hBig hRet)
          (SteinitzNode.bandStartStamp core children off β + 1)
          (ctx.splice r_prev) ctx.maskAmb
          (fun sub => ctx.readAct (.child β cinp hSome sub))
          (fun sub => ctx.ν_at (.child β cinp hSome sub))
          ν₀ (r_prev.childOf β hSome)) :
    { r : NodeReply A (.mk core children) //
      (∀ β : Fin core.D.numBands, β.1 < m + 1 →
        BandPlayCert hAsub q_in ha off (ctx.splice r) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r β) ∧
      (∀ (β : Fin core.D.numBands), β.1 < m + 1 →
        ∀ (hSmall : (core.D.bands β).isLarge = false)
          (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
          (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
          let hSome := core.childInput_eq_some β hSmall hBig hRet
          let cinp := core.mkChildInput β hSmall hBig hRet
          NodePlayCert hAsub (children β cinp hSome)
            (smallClipQPrime hAsub q_in ha r β hSmall hBig)
            (childAux_abs_le_one core ha β hSmall hBig hRet)
            (SteinitzNode.bandStartStamp core children off β + 1)
            (ctx.splice r) ctx.maskAmb
            (fun sub => ctx.readAct (.child β cinp hSome sub))
            (fun sub => ctx.ν_at (.child β cinp hSome sub))
            ν₀ (r.childOf β hSome)) } := by
  classical
  let β : Fin core.D.numBands := ⟨m, by omega⟩
  let sStart : ℕ := SteinitzNode.bandStartStamp core children off β
  let sRep : ℕ := SteinitzNode.bandRepStamp core children off β
  let h_entry := ctx.maskAmb sStart (ctx.splice r_prev)
  let aStart := ctx.readAct (.start β) h_entry
  let aBdry : PLift (0 < β.1) → Fin (2 ^ core.bandBdryEffExp (prevBandIdx β)) → ↥(bandSuppG core.D (prevBandIdx β)) → ↥A :=
    fun ⟨hβ⟩ => ctx.readAct (.bdryPrev β hβ) h_entry
  let r_act := updateBandEntry r_prev β aStart aBdry (r_prev β).2.2.1 (r_prev β).2.2.2
  let ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ := ctx.ν_at (.start β) h_entry
  have hν_eff : ∀ u, IsProbVec (ν_eff u) := ctx.hν_prob (.start β) h_entry
  let bodyPack := playBandBody hA hAsub hd q_in ha ctx hν₀ playChild r_prev β
  let body := bodyPack.1
  have hbody_spec := bodyPack.2
  let r_body := updateBandEntry r_act β aStart aBdry body (r_act β).2.2.2
  -- Step 3: Fill & perturb via `band_fill_bridge`, avoiding all earlier bands `β' < β`:
  let earlierMarks : Finset ℝ :=
    (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).biUnion fun β' =>
      (core.bandCols β').image r_prev.marks
  have hearlier_dens : ∀ u : ℝ,
      ((earlierMarks.filter fun y => |y - u| ≤ 2 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ)).card : ℝ) ≤
        C_earlier_dens * ((inp.q : ℝ) + 1) :=
    band_earlier_marks_density core β r_prev.marks fun β' hlt => (hprev_bands β' hlt).hmarks_crowd
  have hfill := band_fill_bridge hAsub hd q_in ha ha1 r_body β ν_eff hν_eff
    (prelimMarks hAsub q_in ha r_body β)
    hbody_spec.1 hbody_spec.2.1 hbody_spec.2.2.1 hbody_spec.2.2.2.1
    earlierMarks hearlier_dens
  let tFinal_raw := Classical.choose hfill
  have htF := Classical.choose_spec hfill
  let tFinalGrid : ↥(core.bandCols β) → ↥(bandPerturbGrid inp.q (core.bandCols β).card) :=
    fun j => ⟨tFinal_raw j.1, htF.1 j.1 j.2⟩
  let r_next := updateBandEntry r_body β aStart aBdry body tFinalGrid
  -- Relate `r_next` to `r_prev`, `r_act`, and `r_body` cleanly:
  have hr_next_self : r_next β = (aStart, aBdry, body, tFinalGrid) :=
    updateBandEntry_self r_body β
  have hr_body_self : r_body β = (aStart, aBdry, body, (r_act β).2.2.2) :=
    updateBandEntry_self r_act β
  have hr_next_ne : ∀ β' : Fin core.D.numBands, β' ≠ β → r_next β' = r_prev β' := fun β' hne =>
    (updateBandEntry_ne r_body hne).trans ((updateBandEntry_ne r_act hne).trans (updateBandEntry_ne r_prev hne))
  have hmask_start_eq : ∀ k : ℕ, k ≤ sStart →
      ctx.maskAmb k (ctx.splice r_prev) = ctx.maskAmb k (ctx.splice r_next) := fun k hk =>
    ctx.hmask_splice k r_prev r_next (mask_eq_of_prefix_agree fun β' => by
      by_cases hlt : β'.1 < β.1
      · have hne : β' ≠ β := fun h => by subst h; omega
        have heq := (hr_next_ne β' hne).symm
        exact ⟨fun _ => ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq⟩,
          fun cinp hc => by unfold NodeReply.childOf; rw [heq],
          fun _ => ⟨congrArg (fun p => p.2.2.1) heq, congrArg (fun p => p.2.2.2) heq⟩⟩
      · have hst_ge : sStart ≤ SteinitzNode.bandStartStamp core children off β' :=
          bandStartStamp_mono core children off (by omega)
        have hns : ¬ SteinitzNode.bandStartStamp core children off β' < k := by omega
        have hnr : ¬ SteinitzNode.bandRepStamp core children off β' < k := by
          unfold SteinitzNode.bandRepStamp; omega
        exact ⟨fun h => (hns h).elim, fun cinp hc => by
          rw [NodeReply.mask_of_le_off hA _ k (by omega), NodeReply.mask_of_le_off hA _ k (by omega)],
          fun h => (hnr h).elim⟩)
  have hmask_rep_eq : ∀ k : ℕ, k ≤ sRep →
      ctx.maskAmb k (ctx.splice r_body) = ctx.maskAmb k (ctx.splice r_next) := fun k hk =>
    ctx.hmask_splice k r_body r_next (mask_eq_of_prefix_agree fun β' => by
      by_cases hEq : β' = β
      · subst hEq
        have h1 : (r_body β).1 = (r_next β).1 := by rw [hr_body_self, hr_next_self]
        have h2 : (r_body β).2.1 = (r_next β).2.1 := by rw [hr_body_self, hr_next_self]
        have h3 : (r_body β).2.2.1 = (r_next β).2.2.1 := by rw [hr_body_self, hr_next_self]
        exact ⟨fun _ => ⟨h1, h2⟩, fun cinp hc => by unfold NodeReply.childOf; rw [h3],
          fun hlt => (not_lt.mpr hk hlt).elim⟩
      · have heq : r_body β' = r_next β' := (updateBandEntry_ne r_body hEq).symm
        exact ⟨fun _ => ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq⟩,
          fun cinp hc => by unfold NodeReply.childOf; rw [heq],
          fun _ => ⟨congrArg (fun p => p.2.2.1) heq, congrArg (fun p => p.2.2.2) heq⟩⟩)
  have hentry_bn : BandEntryEq β r_body r_next := fun β' _ => by
    by_cases hEq : β' = β
    · subst hEq; rw [hr_body_self, hr_next_self]; exact ⟨rfl, rfl⟩
    · have heq : r_body β' = r_next β' := (updateBandEntry_ne r_body hEq).symm
      exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq⟩
  have hbody_bn : (r_body β).2.2.1 = (r_next β).2.2.1 := by rw [hr_body_self, hr_next_self]
  -- Build `BandPlayCert` for band `β` on `r_next`!
  have hβ_cert : BandPlayCert hAsub q_in ha off (ctx.splice r_next) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r_next β := by
    have hmarks_β : ∀ j ∈ core.bandCols β, r_next.marks j = tFinal_raw j := fun j hj =>
      marks_updateBandEntry_self r_body β hj
    have hprof_bn : ∀ j ∈ core.bandCols β, ∀ x,
        bandProf hAsub q_in r_next j x = bandProf hAsub q_in r_body j x := fun _ hj x =>
      (bandProf_eq_of_bandEntryEq hAsub q_in hentry_bn hj x).symm
    have heta0_bn : bandEta0 hAsub q_in ha r_next β = bandEta0 hAsub q_in ha r_body β :=
      (bandEta0_eq_of_band_eq hAsub q_in ha hentry_bn hbody_bn).symm
    have heta_eq : ∀ x, bandEta hAsub q_in r_next β x =
        fun b => ∑ j ∈ core.bandCols β, ((if tFinal_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) * core.data.Z b j := fun x => by
      ext b; unfold bandEta
      exact Finset.sum_congr rfl fun j hj => by rw [hmarks_β j hj, hprof_bn j hj x]
    have hR_eq : ∀ x, bandR hAsub q_in ha r_next β x =
        (fun b => ∑ j ∈ core.bandCols β, ((if tFinal_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) * core.data.Z b j) -
          hatInterp (core.bandLocalExitScale β) (bandEta0 hAsub q_in ha r_body β) x := fun x => by
      unfold bandR; rw [heta_eq x, heta0_bn]
    have hU0_bn : bandU0 hAsub q_in ha r_next β = bandU0 hAsub q_in ha r_body β :=
      (bandU0_eq_of_bandEntryEq hAsub q_in ha hentry_bn).symm
    have hW_bn : bandTermW hAsub q_in ha r_next β = bandTermW hAsub q_in ha r_body β :=
      (bandTermW_eq_of_band_eq hAsub q_in ha hentry_bn hbody_bn).symm
    have hY_bn : bandY hAsub q_in ha r_next β = bandY hAsub q_in ha r_body β :=
      (bandY_eq_of_band_eq hAsub q_in ha hentry_bn hbody_bn).symm
    have hstart_eq : ctx.maskAmb sStart (ctx.splice r_next) = h_entry :=
      (hmask_start_eq sStart le_rfl).symm
    refine {
      hact_start := fun m k => by rw [hr_next_self, hstart_eq]
      hact_bdry := fun hβ m k => by rw [hr_next_self, hstart_eq]
      hmarks_end := fun j hj => by rw [hmarks_β j hj]; exact htF.2.1 j hj
      hmarks_sep := fun j₁ hj₁ j₂ hj₂ hne => by
        rw [hmarks_β j₁ hj₁, hmarks_β j₂ hj₂]; exact htF.2.2.1 j₁ hj₁ j₂ hj₂ hne
      hmarks_cross := fun β' hlt j hj j' hj' => by
        have hne : β' ≠ β := fun h => by subst h; omega
        have hm' : r_next.marks j' = r_prev.marks j' := by
          have hbOf : core.D.bandOf (core.data.groupOf j') = β' := (core.mem_bandCols_iff β' j').mp hj'
          unfold NodeReply.marks; dsimp only
          have h1 : ∀ r' : NodeReply A (.mk core children),
              ((r' (core.D.bandOf (core.data.groupOf j'))).2.2.2 ⟨j', (core.mem_bandCols_iff _ j').mpr rfl⟩ : ℝ) =
              ((r' β').2.2.2 ⟨j', hj'⟩ : ℝ) := fun r' => by subst hbOf; rfl
          rw [h1 r_next, h1 r_prev, hr_next_ne β' hne]
        rw [hmarks_β j hj, hm']
        refine htF.2.2.2.1 j hj (r_prev.marks j') ?_
        exact Finset.mem_biUnion.mpr ⟨β', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_image_of_mem r_prev.marks hj'⟩
      hmarks_crowd := fun u => by
        have hfeq : ((core.bandCols β).filter fun j =>
            u ≤ r_next.marks j ∧ r_next.marks j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β).card : ℝ))) =
            ((core.bandCols β).filter fun j =>
            u ≤ tFinal_raw j ∧ tFinal_raw j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β).card : ℝ))) := by
          ext j; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hm, hp⟩ => ⟨hm, by rwa [← hmarks_β j hm]⟩, fun ⟨hm, hp⟩ => ⟨hm, by rwa [hmarks_β j hm]⟩⟩
        rw [hfeq]; exact htF.2.2.2.2.1 u
      hmarks_raw := fun x hx0 hx1 => by
        obtain ⟨h1, h2, h3⟩ := htF.2.2.2.2.2.1 x hx0 hx1
        refine ⟨by rw [heta_eq x]; exact h1, fun c => ?_, fun p => ?_⟩
        · have hEq : (∑ j ∈ core.bandCols β, ((if r_next.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_next j x) *
              (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q))) =
            ∑ j ∈ core.bandCols β, ((if tFinal_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) *
              (core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) :=
            Finset.sum_congr rfl fun j hj => by rw [hmarks_β j hj, hprof_bn j hj x]
          rw [hEq]; exact h2 c
        · have hEq : (∑ j ∈ core.bandCols β, ((if r_next.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_next j x) * a_aux p j) =
            ∑ j ∈ core.bandCols β, ((if tFinal_raw j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r_body j x) * a_aux p j :=
            Finset.sum_congr rfl fun j hj => by rw [hmarks_β j hj, hprof_bn j hj x]
          rw [hEq]; exact h3 p
      hbandR_decomp := fun x hx0 hx1 => by
        dsimp only; rw [hR_eq x, hstart_eq]; exact htF.2.2.2.2.2.2.1 x hx0 hx1
      hbandR_var := fun e hnxt => by
        obtain ⟨h0, h1, cp, hcp_eq, hcp_lip⟩ := htF.2.2.2.2.2.2.2 e hnxt
        refine ⟨by rw [hR_eq 0]; exact h0, by rw [hR_eq 1]; exact h1, cp, fun x hx0 hx1 b => ?_, hcp_lip⟩
        rw [hR_eq x]
        refine (hcp_eq x hx0 hx1 b).trans ?_
        congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hmarks_β j hj]
      hlarge_decomp := fun hL x hx0 hx1 => by
        rw [hU0_bn, hY_bn, hW_bn, heta0_bn, hstart_eq]
        exact hbody_spec.2.2.2.2.1 hL x hx0 hx1
      hdirect_small := fun hS hNB x hx0 hx1 => by
        rw [hU0_bn, hW_bn, hY_bn]
        exact hbody_spec.2.2.2.2.2.1 hS hNB x hx0 hx1
      hrec_small := fun hS hB x hx0 hx1 => by
        rw [hU0_bn, hY_bn]
        exact hbody_spec.2.2.2.2.2.2.1 hS hB x hx0 hx1 }
  -- Return `r_next` and transfer all `< m` bands and children cleanly!
  refine ⟨r_next, fun β' hlt' => ?_, fun β' hlt' hSmall hBig hRet => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt_m | hEq_m
    · have hβ'le : β'.1 ≤ β.1 := Nat.le_of_lt hlt_m
      have hst_le : SteinitzNode.bandStartStamp core children off β' ≤ sStart :=
        bandStartStamp_mono core children off hβ'le
      exact (hprev_bands β' hlt_m).transfer (hmask_start_eq _ hst_le) fun β'' hle'' =>
        (hr_next_ne β'' (fun h => Nat.ne_of_lt (Nat.lt_of_le_of_lt hle'' hlt_m) (congrArg Fin.val h))).symm
    · have hβ'eq : β' = β := Fin.ext hEq_m
      subst hβ'eq; exact hβ_cert
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt_m | hEq_m
    · have hne : β' ≠ β := fun h => Nat.ne_of_lt hlt_m (congrArg Fin.val h)
      have hentry' : BandEntryEq β' r_prev r_next := fun β'' hle'' => by
        have h := (hr_next_ne β'' (fun h => Nat.ne_of_lt (Nat.lt_of_le_of_lt hle'' hlt_m) (congrArg Fin.val h))).symm
        exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
      have hqP' : smallClipQPrime hAsub q_in ha r_prev β' hSmall hBig =
          smallClipQPrime hAsub q_in ha r_next β' hSmall hBig :=
        smallClipQPrime_eq_of_bandEntryEq hAsub q_in ha hSmall hBig hentry'
      have hch' : r_prev.childOf β' (core.childInput_eq_some β' hSmall hBig hRet) =
          r_next.childOf β' (core.childInput_eq_some β' hSmall hBig hRet) := by
        unfold NodeReply.childOf; rw [hr_next_ne β' hne]
      refine NodePlayCert.of_eq hqP' hch'
        (NodePlayCert.transfer_amb (hprev_ch β' hlt_m hSmall hBig hRet) fun k _ hk2 =>
          hmask_start_eq k ?_)
      have hcs := bandChildStamps_eq_some core children β' (core.childInput_eq_some β' hSmall hBig hRet)
      have hlt_β : β'.1 < β.1 := hlt_m
      have haft := bandAfterStamp_le_start_of_lt core children off (β₁ := β') (β₂ := β) hlt_β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at haft
      omega
    · have hβ'eq : β' = β := Fin.ext hEq_m
      subst hβ'eq
      have hqP_bn : smallClipQPrime hAsub q_in ha r_body β hSmall hBig =
          smallClipQPrime hAsub q_in ha r_next β hSmall hBig :=
        smallClipQPrime_eq_of_bandEntryEq hAsub q_in ha hSmall hBig hentry_bn
      have hch_bn : r_body.childOf β (core.childInput_eq_some β hSmall hBig hRet) =
          r_next.childOf β (core.childInput_eq_some β hSmall hBig hRet) := by
        unfold NodeReply.childOf; rw [hbody_bn]
      refine NodePlayCert.of_eq hqP_bn hch_bn
        (NodePlayCert.transfer_amb (hbody_spec.2.2.2.2.2.2.2 hSmall hBig hRet) fun k _ hk2 =>
          hmask_rep_eq k ?_)
      have hcs := bandChildStamps_eq_some core children β (core.childInput_eq_some β hSmall hBig hRet)
      dsimp only [sRep]; unfold SteinitzNode.bandRepStamp; omega

/-- Helper: execute bands `0, ..., m - 1` chronologically, maintaining `BandPlayCert` and child `NodePlayCert`
for every completed band `β.1 < m`! -/
noncomputable def playBandsSpec {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1) (ha1 : ∀ j, a_aux 1 j = 1)
    {off : ℕ} (ctx : AmbientPlayCtx A hA (.mk core children) off)
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (playChild : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d) (hSome : core.childInput β = some cinp)
      (cCtx : AmbientPlayCtx A hA (children β cinp hSome) (SteinitzNode.bandStartStamp core children off β + 1))
      (qC : ProfilePackage cinp.n_v ((bandD cinp.q) ^ (-100 : ℝ)))
      (aC : ℕ+ → Fin cinp.n_v → ℝ) (haC : ∀ p j, |aC p j| ≤ 1) (_haC1 : ∀ j, aC 1 j = 1),
      { rc : NodeReply A (children β cinp hSome) //
        NodePlayCert hAsub (children β cinp hSome) qC haC
          (SteinitzNode.bandStartStamp core children off β + 1)
          (cCtx.splice rc) cCtx.maskAmb cCtx.readAct cCtx.ν_at ν₀ rc }) :
    ∀ (m : ℕ) (_hm : m ≤ core.D.numBands),
      { r : NodeReply A (.mk core children) //
        (∀ β : Fin core.D.numBands, β.1 < m →
          BandPlayCert hAsub q_in ha off (ctx.splice r) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r β) ∧
        (∀ (β : Fin core.D.numBands), β.1 < m →
          ∀ (hSmall : (core.D.bands β).isLarge = false)
            (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
            (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
            let hSome := core.childInput_eq_some β hSmall hBig hRet
            let cinp := core.mkChildInput β hSmall hBig hRet
            NodePlayCert hAsub (children β cinp hSome)
              (smallClipQPrime hAsub q_in ha r β hSmall hBig)
              (childAux_abs_le_one core ha β hSmall hBig hRet)
              (SteinitzNode.bandStartStamp core children off β + 1)
              (ctx.splice r) ctx.maskAmb
              (fun sub => ctx.readAct (.child β cinp hSome sub))
              (fun sub => ctx.ν_at (.child β cinp hSome sub))
              ν₀ (r.childOf β hSome)) }
  | 0, _ => ⟨NodeReply.default hA (.mk core children),
      fun β h => (Nat.not_lt_zero β.1 h).elim,
      fun β h => (Nat.not_lt_zero β.1 h).elim⟩
  | m + 1, hm =>
      let prev := playBandsSpec hA hAsub hd q_in ha ha1 ctx hν₀ playChild m (by omega)
      playBandStep hA hAsub hd q_in ha ha1 ctx hν₀ playChild m hm prev.1 prev.2.1 prev.2.2

/-- **Recursive Chronological Node Play (`playNodeSpec`)**: structural recursion on `t : SteinitzNode d inp`,
returning `{ r : NodeReply A t // NodePlayCert ... r }`! -/
noncomputable def playNodeSpec {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1) (_ha1 : ∀ j, a_aux 1 j = 1)
      {off : ℕ} (ctx : AmbientPlayCtx A hA t off)
      {ν₀ : Fin d × Bool → ℝ} (_hν₀ : IsProbVec ν₀),
      { r : NodeReply A t //
        NodePlayCert hAsub t q_in ha off (ctx.splice r) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r }
  | inp, .mk core children, q_in, a_aux, ha, ha1, off, ctx, ν₀, hν₀ => by
      let res := playBandsSpec hA hAsub hd q_in ha ha1 ctx hν₀
        (fun β cinp hSome cCtx qC _aC haC haC1 =>
          playNodeSpec hA hAsub hd (children β cinp hSome) qC haC haC1 cCtx hν₀)
        core.D.numBands le_rfl
      let r := res.1
      have hBands : ∀ β : Fin core.D.numBands,
          BandPlayCert hAsub q_in ha off (ctx.splice r) ctx.maskAmb ctx.readAct ctx.ν_at ν₀ r β :=
        fun β => res.2.1 β β.2
      have hCh : ∀ (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
          (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
          (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
          let hSome := core.childInput_eq_some β hSmall hBig hRet
          let cinp := core.mkChildInput β hSmall hBig hRet
          NodePlayCert hAsub (children β cinp hSome)
            (smallClipQPrime hAsub q_in ha r β hSmall hBig)
            (childAux_abs_le_one core ha β hSmall hBig hRet)
            (SteinitzNode.bandStartStamp core children off β + 1)
            (ctx.splice r) ctx.maskAmb
            (fun sub => ctx.readAct (.child β cinp hSome sub))
            (fun sub => ctx.ν_at (.child β cinp hSome sub))
            ν₀ (r.childOf β hSome) :=
        fun β => res.2.2 β β.2
      -- Invoke `subdivision_rough_and_residual` to close all 3 rough bounds + `nodeDv` + `liftedError`!
      have hRough := subdivision_rough_and_residual inp.hq inp.hn_v inp.E core.data core.hk_le core.D
        core.S core.hS_mem core.hS_norm core.Ymat core.hY_eq core.hY_op
        q_in.eval (bandProf hAsub q_in r) r.nodeCtrlTot
        (fun x _ _ => nodeCtrlTot_l2Norm_le hAsub r x)
        r.marks a_aux ha
        (fun x hx0 hx1 => (bandProf_impl_bounds hAsub q_in r hx0 hx1).1)
        (fun x hx0 hx1 => (bandProf_impl_bounds hAsub q_in r hx0 hx1).2.1)
        (fun x hx0 hx1 => (bandProf_impl_bounds hAsub q_in r hx0 hx1).2.2)
        (fun β x hx0 hx1 => (hBands β).hmarks_raw x hx0 hx1)
        (fun β => ⟨(hBands β).hmarks_end, (hBands β).hmarks_sep, fun β' hlt j hj j' hj' =>
          (hBands β).hmarks_cross β' hlt j hj j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)⟩)
      refine ⟨r, hBands, hCh, fun x hx0 hx1 => ?_, hRough.2.1, hRough.2.2.1, hRough.2.2.2.1, fun u w hw hmw => ?_⟩
      · obtain ⟨hdv_H, _, _, hdv_norm, hD_norm⟩ := hRough.1 x hx0 hx1
        have hdv_eq : nodeDv hAsub q_in r x =
            core.S (fun row => ∑ j : Fin inp.n_v, ((if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * core.data.E row j) +
            core.S (core.Ymat.mulVec (fun b => (∑ j : Fin inp.n_v, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j) -
              r.nodeCtrlTot x b)) := by
          unfold nodeDv NodeCore.residual NodeCore.outputMap
          refine congrArg₂ (· + ·) ?_ ?_
          · congr 1; ext row; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
            congr 2; ext b; unfold NodeCore.zError
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        have hD_eq : core.liftedError (fun j => (if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) =
            core.S (fun row => ∑ j : Fin inp.n_v, ((if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * core.coord (inp.cols j) row) := by
          unfold NodeCore.liftedError; congr 1; ext row
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hdv_eq, hD_eq]
        exact ⟨hdv_H, hdv_norm, hD_norm⟩
      · have h1 := hRough.2.2.2.2 (Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1)
          core.hdist_band_size u w hw hmw
        have hfeq : ((Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1).filter
            fun j => u ≤ r.marks j ∧ r.marks j ≤ u + w) =
            (Finset.univ.filter fun i : Fin inp.n_v => inp.colClass i = 1 ∧ u ≤ r.marks i ∧ r.marks i ≤ u + w) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfeq] at h1
        exact_mod_cast h1

/-! ### Part 4: Root Ambient Context & Finite `Feedback.Rule` `treeRule` -/

/-- Root `AmbientPlayCtx` induced by any law `σ : Test → ℝ` (falling back to `ν₀` if `¬ IsProbVec σ`)
and any rounded action table `a : b.Slots → ↥A`. -/
noncomputable def rootAmbientCtx {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty)
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀)
    (σ : Feedback.Test d inp.n_v (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A → ℝ)
    (a : (treeControls (core := core) (children := children) A hA).Slots → ↥A) :
    AmbientPlayCtx A hA (.mk core children) 0 := by
  classical
  let b := treeControls (core := core) (children := children) A hA
  exact {
    R_amb := NodeReply A (.mk core children)
    splice := id
    maskAmb := NodeReply.mask hA 0
    hmask_splice := fun _ _ _ hm => hm
    readAct := fun s h m k => a (Sigma.mk (Sigma.mk s (h, m)) k)
    ν_at := fun s h u =>
      if IsProbVec σ then
        Feedback.posterior ν₀ (fun ω => ω.2.2.2) σ (b.kernel (Sigma.mk s (h, u)))
      else ν₀
    hν_prob := fun s h u => by
      split_ifs with hσ
      · exact Feedback.posterior_prob hν₀ _ hσ (fun ω => b.nonneg ω.2.1 ω.2.2.1 _)
      · exact hν₀ }

/-- **The Chronological Finite Feedback Play Rule (`treeRule`)** for a fixed `SteinitzNode` root
and finite rounded codebook `A`. -/
noncomputable def treeRule {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) :
    Feedback.Rule d inp.n_v
      (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A where
  t := NodeReply.ruleMarks
  inj := NodeReply.ruleMarks_inj
  interior := NodeReply.ruleMarks_interior
  w := (treeControls (core := core) (children := children) A hA).coeff
  play := fun σ a =>
    (playNodeSpec hA hAsub hd (.mk core children)
      (rootProfile inp.q inp.n_v) (rootAux_abs_le_one inp.n_v) (rootAux_one inp.n_v)
      (rootAmbientCtx A hA ν₀ hν₀ σ a) hν₀).1

/-- Main certificate of `treeRule`: for EVERY `σ ∈ ProbSimplex _` and rounded policy `a`,
`r := (treeRule ...).play σ a` satisfies `NodePlayCert` with `σ`'s exact `Feedback.posterior` laws! -/
theorem treeRule_cert {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀)
    {σ : Feedback.Test d inp.n_v (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A → ℝ}
    (hσ : IsProbVec σ)
    (a : (treeControls (core := core) (children := children) A hA).Slots → ↥A) :
    let b := treeControls (core := core) (children := children) A hA
    let r := (treeRule (core := core) (children := children) hd A hA hAsub ν₀ hν₀).play σ a
    NodePlayCert hAsub (.mk core children) (rootProfile inp.q inp.n_v)
      (rootAux_abs_le_one inp.n_v) 0 r (NodeReply.mask hA 0)
      (fun s h m k => a (Sigma.mk (Sigma.mk s (h, m)) k))
      (fun s h u => Feedback.posterior ν₀ (fun ω => ω.2.2.2) σ (b.kernel (Sigma.mk s (h, u))))
      ν₀ r := by
  classical
  have hc := (playNodeSpec hA hAsub hd (.mk core children)
    (rootProfile inp.q inp.n_v) (rootAux_abs_le_one inp.n_v) (rootAux_one inp.n_v)
    (rootAmbientCtx A hA ν₀ hν₀ σ a) hν₀).2
  have hν_eq : (rootAmbientCtx (core := core) (children := children) A hA ν₀ hν₀ σ a).ν_at =
      fun s h u => Feedback.posterior ν₀ (fun ω => ω.2.2.2) σ
        ((treeControls (core := core) (children := children) A hA).kernel (Sigma.mk s (h, u))) := by
    funext s h u; unfold rootAmbientCtx; simp only [hσ, ↓reduceIte]
  exact NodePlayCert.of_ν_eq hν_eq hc

/-- Exact root `table` identity: for EVERY `σ ∈ ProbSimplex _`, `a`, `r = (treeRule ...).play σ a`,
`u`, `i`, `s` at `rootNodeInput hd hn v hv`,
`g.table v (a, r, u, i, s) = 0` if `u = none`, and
`= sign s * nodeRemVec ... (rootProfile ...) (rootAux ...) r (r.marks j) i` if `u = some j`! -/
theorem treeRule_table_eq {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {core : NodeCore d (rootNodeInput hd hn v hv)}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀)
    {σ : Feedback.Test d n (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A → ℝ}
    (hσ : IsProbVec σ)
    (a : (treeControls (core := core) (children := children) A hA).Slots → ↥A)
    (u : Option (Fin n)) (i : Fin d) (s : Bool) :
    let hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
    let g := treeRule (core := core) (children := children) hd1 A hA hAsub ν₀ hν₀
    let r := g.play σ a
    g.table v (a, r, u, i, s) =
      match u with
      | none => 0
      | some j => Feedback.Rule.sign s *
          nodeRemVec hAsub (t := .mk core children) (rootProfile d n) (rootAux_abs_le_one n) r (r.marks j) i := by
  have hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  let g := treeRule (core := core) (children := children) hd1 A hA hAsub ν₀ hν₀
  let r := g.play σ a
  have hcert := treeRule_cert hd1 A hA hAsub ν₀ hν₀ hσ a
  exact root_table_eq_nodeRemVec hd hn v hv hA hAsub g rfl rfl r hcert.validMarks a hcert.hmatch u i s

end SharpSteinitz
