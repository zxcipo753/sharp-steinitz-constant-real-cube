module

public import SharpSteinitz.SubdivisionGame
public import SharpSteinitz.NodeIdentity

@[expose] public section

/-!
# Chronological Tree Reply Types, Control Cells, Prefix Masking, and A-Independent Budget

Defines the finite chronological reply type `NodeReply A t`, the control site index `CtrlSite t`,
the timestamp-based prefix masking operator `NodeReply.mask`, the `Feedback.Controls` instance
`treeControls`, the exact `A`-independent coefficient budget `treeBudgetDelta`, and the exact
recursive decomposition of `g.action r u i a - g.action r none i a`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

/-! ### Part 1: Effective Dyadic Exponents, Band Columns, and Grid Inhabitants -/

/-- Effective dyadic exponent of `h_star.coarser (.dyadic jRaw)` (always a finite `ℕ`). -/
def effScaleExp (h_star : DyadicScale) (jRaw : ℕ) : ℕ :=
  match h_star with
  | .zero => jRaw
  | .dyadic jStar => min jStar jRaw

lemma effScaleExp_spec (h_star : DyadicScale) (jRaw : ℕ) :
    h_star.coarser (.dyadic jRaw) = .dyadic (effScaleExp h_star jRaw) := by
  cases h_star <;> rfl

lemma effScaleExp_le_raw (h_star : DyadicScale) (jRaw : ℕ) :
    effScaleExp h_star jRaw ≤ jRaw := by
  cases h_star with
  | zero => exact le_rfl
  | dyadic jStar => exact min_le_right jStar jRaw

lemma effScaleExp_mono (h_star : DyadicScale) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    effScaleExp h_star j₁ ≤ effScaleExp h_star j₂ := by
  cases h_star with
  | zero => exact h
  | dyadic jStar => exact min_le_min_left jStar h

lemma effScaleExp_le_dyadic {jStar jRaw : ℕ} :
    effScaleExp (.dyadic jStar) jRaw ≤ jStar :=
  min_le_left jStar jRaw

lemma effScaleExp_coarser_dyadic (h_star : DyadicScale) (j₁ j₂ : ℕ) :
    effScaleExp (h_star.coarser (.dyadic j₁)) j₂ = effScaleExp h_star (min j₁ j₂) := by
  cases h_star with
  | zero => rfl
  | dyadic jStar => simp [DyadicScale.coarser, effScaleExp, min_assoc]

/-- Columns belonging to band `β` of `core`. -/
def NodeCore.bandCols {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : Finset (Fin inp.n_v) :=
  Finset.univ.filter fun j : Fin inp.n_v => core.data.groupOf j ∈ (core.D.bands β).groups

lemma NodeCore.bandCols_card_pos {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : 1 ≤ (core.bandCols β).card := by
  obtain ⟨i0, hi0⟩ := (core.D.bands β).groups_nonempty
  have hc := core.data.grpCard_pos i0
  rw [core.data.grpCard_eq i0] at hc
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hc
  exact Finset.card_pos.mpr
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, (Finset.mem_filter.mp hj0).2 ▸ hi0⟩⟩

lemma NodeCore.mem_bandCols_iff {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (j : Fin inp.n_v) :
    j ∈ core.bandCols β ↔ core.D.bandOf (core.data.groupOf j) = β := by
  simp only [NodeCore.bandCols, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem := core.D.mem_bandOf (core.data.groupOf j)
  constructor
  · intro h
    by_contra hne
    exact Finset.disjoint_left.mp (core.D.band_disj _ _ hne) hmem h
  · rintro rfl; exact hmem

/-- Raw entry exponent `bandMeshExpH q a`. -/
def NodeCore.bandEntryRawExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  bandMeshExpH inp.q (core.D.bands β).winStart

/-- Raw exit exponent `bandMeshExpH q e` for nonfinal band `β`, or `0` for final band. -/
def NodeCore.bandExitRawExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  match (core.D.bands β).nextStart with
  | some e => bandMeshExpH inp.q e
  | none => 0

/-- Raw internal-boundary exponent `bandMeshExpS q e` for nonfinal band `β`, or `0` for final band. -/
def NodeCore.bandBdryRawExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  match (core.D.bands β).nextStart with
  | some e => bandMeshExpS inp.q e
  | none => 0

/-- Effective entry exponent `h_* ∨ h_a` (always a finite `ℕ`). -/
def NodeCore.bandEntryEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  effScaleExp inp.h_star (core.bandEntryRawExp β)

/-- Effective internal-boundary exponent `h_* ∨ s_e`. -/
def NodeCore.bandBdryEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  effScaleExp inp.h_star (core.bandBdryRawExp β)

/-- Effective exit exponent `h_* ∨ h_e` (for nonfinal bands). -/
def NodeCore.bandExitEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : ℕ :=
  effScaleExp inp.h_star (core.bandExitRawExp β)

lemma NodeCore.bandEntryScale_eq_dyadic {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) :
    core.bandEntryScale β = .dyadic (core.bandEntryEffExp β) :=
  effScaleExp_spec inp.h_star (core.bandEntryRawExp β)

lemma NodeCore.bandBdryScale_eq_dyadic {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandBdryScale β = .dyadic (core.bandBdryEffExp β) := by
  unfold NodeCore.bandBdryScale NodeCore.bandBdryEffExp NodeCore.bandBdryRawExp
  rw [core.D.nextStart_eq β, dite_eq_left hβ]
  exact effScaleExp_spec inp.h_star _

lemma NodeCore.bandExitScale_eq_dyadic {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandExitScale β = .dyadic (core.bandExitEffExp β) := by
  unfold NodeCore.bandExitScale NodeCore.bandExitEffExp NodeCore.bandExitRawExp
  rw [core.D.nextStart_eq β, dite_eq_left hβ]
  exact effScaleExp_spec inp.h_star _

lemma largeBandGrid_nonempty {n_tot : ℕ} (hn : 1 ≤ n_tot) : (largeBandGrid n_tot).Nonempty := by
  refine ⟨(1 : ℝ) / (10000 * (n_tot : ℝ)), ?_⟩
  unfold largeBandGrid
  exact Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simp⟩

lemma bandPerturbGrid_nonempty (q n_band : ℕ) : (bandPerturbGrid q n_band).Nonempty := by
  have hres : 2 ≤ bandPerturbRes q n_band := le_max_left _ _
  refine ⟨(1 : ℝ) / (bandPerturbRes q n_band : ℝ), ?_⟩
  unfold bandPerturbGrid
  exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩

noncomputable def largeBandGridDefault {n_tot : ℕ} (hn : 1 ≤ n_tot) : ↥(largeBandGrid n_tot) :=
  ⟨(1 : ℝ) / (10000 * (n_tot : ℝ)),
    Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simp⟩⟩

noncomputable def bandPerturbGridDefault (q n_band : ℕ) : ↥(bandPerturbGrid q n_band) :=
  ⟨(1 : ℝ) / (bandPerturbRes q n_band : ℝ), by
    have hres : 2 ≤ bandPerturbRes q n_band := le_max_left _ _
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩⟩

/-! ### Part 2: Chronological Timestamps on `SteinitzNode` -/

/-- Total number of chronological stamps inside subtree `t`:
each band `β` takes `1` (controls `aStart β` & `aBdryPrev β`) + `child.numStamps` + `1` (band reply). -/
noncomputable def SteinitzNode.numStamps {d : ℕ} : ∀ {inp : NodeInput d}, SteinitzNode d inp → ℕ
  | _, .mk core children =>
      ∑ β : Fin core.D.numBands,
        (1 + (match h : core.childInput β with
              | some cinp => (children β cinp h).numStamps
              | none => 0) + 1)

/-- Number of stamps inside band `β`'s child subtree (`0` if terminal). -/
noncomputable def SteinitzNode.bandChildStamps {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (β : Fin core.D.numBands) : ℕ :=
  match h : core.childInput β with
  | some cinp => (children β cinp h).numStamps
  | none => 0

/-- Starting timestamp of band `β` (where `aStart β` and `aBdryPrev β` are recorded). -/
noncomputable def SteinitzNode.bandStartStamp {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) : ℕ :=
  off + ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
    (1 + SteinitzNode.bandChildStamps core children β' + 1)

/-- Reply timestamp of band `β` (where `t0 β` and `tFinal β` are recorded). -/
noncomputable def SteinitzNode.bandRepStamp {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) : ℕ :=
  SteinitzNode.bandStartStamp core children off β + 1 + SteinitzNode.bandChildStamps core children β

/-- Timestamp immediately after band `β` completes (`bandRepStamp + 1`). -/
noncomputable def SteinitzNode.bandAfterStamp {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) : ℕ :=
  SteinitzNode.bandRepStamp core children off β + 1

lemma bandStartStamp_zero {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) :
    SteinitzNode.bandStartStamp core children off ⟨0, core.hnumBands_pos⟩ = off := by
  unfold SteinitzNode.bandStartStamp
  have : (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < 0) = ∅ := by
    ext β'; simp
  rw [this, Finset.sum_empty, add_zero]

lemma bandAfterStamp_eq_nextStart {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    SteinitzNode.bandAfterStamp core children off β =
      SteinitzNode.bandStartStamp core children off ⟨β.1 + 1, hβ⟩ := by
  unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp SteinitzNode.bandStartStamp
  have hfilt : (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1 + 1) =
      insert β (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1) := by
    ext β'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hEq | hlt'
      · exact Or.inl (Fin.ext hEq)
      · exact Or.inr hlt'
    · rintro (rfl | hlt') <;> omega
  have hnotmem : β ∉ Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1 := by simp
  rw [hfilt, Finset.sum_insert hnotmem]
  omega

lemma bandAfterStamp_le_end {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) :
    SteinitzNode.bandAfterStamp core children off β ≤ off + (SteinitzNode.mk core children).numStamps := by
  unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp SteinitzNode.bandStartStamp
    SteinitzNode.numStamps SteinitzNode.bandChildStamps
  have hsub : insert β (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnotmem : β ∉ Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1 := by simp
  have hle := Finset.sum_le_sum_of_subset hsub
    (f := fun β' : Fin core.D.numBands => 1 + (match h : core.childInput β' with
      | some cinp => (children β' cinp h).numStamps | none => 0) + 1)
  rw [Finset.sum_insert hnotmem] at hle
  omega

lemma bandAfterStamp_last {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) (hlast : β.1 + 1 = core.D.numBands) :
    SteinitzNode.bandAfterStamp core children off β = off + (SteinitzNode.mk core children).numStamps := by
  unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp SteinitzNode.bandStartStamp
    SteinitzNode.numStamps SteinitzNode.bandChildStamps
  let S : Finset (Fin core.D.numBands) := Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1
  have huniv : insert β S = Finset.univ := by
    ext β'; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := β'.2
    rcases eq_or_lt_of_le (show β'.1 ≤ β.1 by omega) with hEq | hlt'
    · exact Or.inl (Fin.ext hEq)
    · exact Or.inr hlt'
  have hnotmem : β ∉ S := by simp [S]
  let f : Fin core.D.numBands → ℕ := fun β' =>
    1 + (match h : core.childInput β' with
      | some cinp => (children β' cinp h).numStamps | none => 0) + 1
  have hsum : ∑ β' : Fin core.D.numBands, f β' = f β + ∑ β' ∈ S, f β' := by
    rw [← huniv, Finset.sum_insert hnotmem]
  change off + (∑ β' ∈ S, f β') + 1 + (match h : core.childInput β with
      | some cinp => (children β cinp h).numStamps | none => 0) + 1 =
    off + ∑ β' : Fin core.D.numBands, f β'
  rw [hsum]; dsimp only [f]; omega

lemma bandStartStamp_mono {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) {β₁ β₂ : Fin core.D.numBands} (h : β₁.1 ≤ β₂.1) :
    SteinitzNode.bandStartStamp core children off β₁ ≤
      SteinitzNode.bandStartStamp core children off β₂ := by
  unfold SteinitzNode.bandStartStamp
  refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset fun β' hβ' => ?_) off
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ' ⊢
  omega

lemma bandAfterStamp_le_start_of_lt {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) {β₁ β₂ : Fin core.D.numBands} (h : β₁.1 < β₂.1) :
    SteinitzNode.bandAfterStamp core children off β₁ ≤
      SteinitzNode.bandStartStamp core children off β₂ := by
  have h1 : β₁.1 + 1 < core.D.numBands := by have := β₂.2; omega
  rw [bandAfterStamp_eq_nextStart core children off β₁ h1]
  exact bandStartStamp_mono core children off (show (⟨β₁.1 + 1, h1⟩ : Fin core.D.numBands).1 ≤ β₂.1 by dsimp only; omega)

lemma off_le_bandStartStamp {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp)
    (off : ℕ) (β : Fin core.D.numBands) :
    off ≤ SteinitzNode.bandStartStamp core children off β :=
  Nat.le_add_right off _

/-! ### Part 3: Clean `Option`/`Bool` Dependent Helpers & Finite Reply Type `NodeReply A t` -/

/-- Helper index for the previous band `β - 1` (safe for all `β`, only used when `0 < β.1`). -/
def prevBandIdx {m : ℕ} (β : Fin m) : Fin m :=
  ⟨β.1 - 1, by have := β.2; omega⟩

/-- Dependent eliminator over `Option α`: avoids nested `match`/`cast` in recursive types. -/
def OptCase {α : Type*} (o : Option α) (F : ∀ a : α, o = some a → Type) (G : o = none → Type) : Type :=
  match o with
  | some a => F a rfl
  | none => G rfl

@[instance_reducible]
noncomputable def instFintypeOptCase {α : Type*} (o : Option α)
    (F : ∀ a : α, o = some a → Type) (G : o = none → Type)
    [∀ a h, Fintype (F a h)] [∀ h, Fintype (G h)] : Fintype (OptCase o F G) := by
  cases o with
  | some a => exact inferInstanceAs (Fintype (F a rfl))
  | none => exact inferInstanceAs (Fintype (G rfl))

@[instance_reducible]
noncomputable def instDecidableEqOptCase {α : Type*} (o : Option α)
    (F : ∀ a : α, o = some a → Type) (G : o = none → Type)
    [∀ a h, DecidableEq (F a h)] [∀ h, DecidableEq (G h)] : DecidableEq (OptCase o F G) := by
  cases o with
  | some a => exact inferInstanceAs (DecidableEq (F a rfl))
  | none => exact inferInstanceAs (DecidableEq (G rfl))

attribute [local instance] instFintypeOptCase instDecidableEqOptCase

/-- Terminal band body type: `largeBandGrid` marks if `isLarge`, `PUnit` otherwise. -/
noncomputable def TermBody (isLarge : Bool) {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp) (β : Fin core.D.numBands) : Type :=
  if isLarge = true then ↥(core.bandCols β) → ↥(largeBandGrid (core.bandCols β).card) else PUnit

@[instance_reducible]
noncomputable def instFintypeTermBody (isLarge : Bool) {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp) (β : Fin core.D.numBands) : Fintype (TermBody isLarge core β) := by
  classical
  cases isLarge <;> dsimp only [TermBody] <;> simp <;> exact inferInstance

@[instance_reducible]
noncomputable def instDecidableEqTermBody (isLarge : Bool) {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp) (β : Fin core.D.numBands) : DecidableEq (TermBody isLarge core β) := by
  classical
  cases isLarge <;> dsimp only [TermBody] <;> simp <;> exact inferInstance

attribute [local instance] instFintypeTermBody instDecidableEqTermBody

noncomputable def TermBody.default (isLarge : Bool) {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp) (β : Fin core.D.numBands) : TermBody isLarge core β :=
  match isLarge with
  | true => by
      dsimp only [TermBody]; rw [ite_eq_left rfl]
      exact fun _ => largeBandGridDefault (core.bandCols_card_pos β)
  | false => by
      dsimp only [TermBody]; rw [ite_eq_right (by decide)]
      exact PUnit.unit

/-- Build an `OptCase` value cleanly by matching `o`. -/
def OptCase.mk {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h) (g : ∀ h, G h) : OptCase o F G := by
  cases o with
  | some a => exact f a rfl
  | none => exact g rfl

/-- Map an `OptCase` value cleanly by matching `o`. -/
def OptCase.map {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h) (x : OptCase o F G) : OptCase o F G := by
  cases o with
  | some a => exact f a rfl x
  | none => exact g rfl x

/-- Eliminator for `OptCase` into a non-dependent target type. -/
def OptCase.elim {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    {C : Type*} (f : ∀ a h, F a h → C) (g : ∀ h, G h → C) (x : OptCase o F G) : C := by
  cases o with
  | some a => exact f a rfl x
  | none => exact g rfl x

lemma OptCase.map_eq_mk {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h)
    (f' : ∀ a h, F a h) (g' : ∀ h, G h) (x : OptCase o F G)
    (hf : ∀ a h y, f a h y = f' a h) (hg : ∀ h y, g h y = g' h) :
    OptCase.map f g x = OptCase.mk f' g' := by
  cases o with
  | some a => exact hf a rfl x
  | none => exact hg rfl x

lemma OptCase.map_id {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h) (x : OptCase o F G)
    (hf : ∀ a h y, f a h y = y) (hg : ∀ h y, g h y = y) :
    OptCase.map f g x = x := by
  cases o with
  | some a => exact hf a rfl x
  | none => exact hg rfl x

lemma OptCase.map_map {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} (f₁ f₂ : ∀ a h, F a h → F a h) (g₁ g₂ : ∀ h, G h → G h)
    (f₃ : ∀ a h, F a h → F a h) (g₃ : ∀ h, G h → G h) (x : OptCase o F G)
    (hf : ∀ a h y, f₁ a h (f₂ a h y) = f₃ a h y) (hg : ∀ h y, g₁ h (g₂ h y) = g₃ h y) :
    OptCase.map f₁ g₁ (OptCase.map f₂ g₂ x) = OptCase.map f₃ g₃ x := by
  cases o with
  | some a => exact hf a rfl x
  | none => exact hg rfl x

lemma OptCase.elim_apply {α β : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} {C : β → Type*}
    (f : ∀ a h, F a h → ∀ b, C b) (g : ∀ h, G h → ∀ b, C b) (x : OptCase o F G) (b : β) :
    OptCase.elim f g x b = OptCase.elim (fun a h y => f a h y b) (fun h y => g h y b) x := by
  cases o <;> rfl

/-- Finite chronological reply record for subtree `t` with rounded action codebook `A`. -/
noncomputable def NodeReply (A : Finset ℝ) {d : ℕ} : ∀ {inp : NodeInput d}, SteinitzNode d inp → Type
  | inp, .mk core children =>
      ∀ β : Fin core.D.numBands,
        (Fin (2 ^ core.bandEntryEffExp β) → ↥(bandSuppA core.D β) → ↥A) ×
        (PLift (0 < β.1) →
          Fin (2 ^ core.bandBdryEffExp (prevBandIdx β)) →
            ↥(bandSuppG core.D (prevBandIdx β)) → ↥A) ×
        OptCase (core.childInput β)
          (fun cinp h => NodeReply A (children β cinp h))
          (fun _ => TermBody (core.D.bands β).isLarge core β) ×
        (↥(core.bandCols β) → ↥(bandPerturbGrid inp.q (core.bandCols β).card))

@[instance_reducible]
noncomputable def instFintypeNodeReply (A : Finset ℝ) {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), Fintype (NodeReply A t)
  | _, .mk core children => by
      classical
      haveI (β : Fin core.D.numBands) (cinp : NodeInput d) (h : core.childInput β = some cinp) :
          Fintype (NodeReply A (children β cinp h)) :=
        instFintypeNodeReply A (children β cinp h)
      dsimp only [NodeReply]
      exact inferInstance

@[instance_reducible]
noncomputable def instDecidableEqNodeReply (A : Finset ℝ) {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), DecidableEq (NodeReply A t)
  | _, .mk core children => by
      classical
      haveI (β : Fin core.D.numBands) (cinp : NodeInput d) (h : core.childInput β = some cinp) :
          DecidableEq (NodeReply A (children β cinp h)) :=
        instDecidableEqNodeReply A (children β cinp h)
      dsimp only [NodeReply]
      exact inferInstance

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply

/-- Canonical default inhabitant of `NodeReply A t`, used for masking future stamps. -/
noncomputable def NodeReply.default {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), NodeReply A t
  | inp, .mk core children =>
      let a0 : ↥A := ⟨hA.choose, hA.choose_spec⟩
      fun β =>
        (fun _ _ => a0,
         fun _ _ _ => a0,
         OptCase.mk (fun cinp h => NodeReply.default hA (children β cinp h))
           (fun _ => TermBody.default (core.D.bands β).isLarge core β),
         fun _ => bandPerturbGridDefault inp.q (core.bandCols β).card)

/-- Chronological prefix masking: preserves all fields with timestamp `< k`, replacing fields
with timestamp `≥ k` by `NodeReply.default hA`. -/
noncomputable def NodeReply.mask {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, ℕ → ℕ → NodeReply A t → NodeReply A t
  | _inp, .mk core children, off, k, r =>
      let defR := NodeReply.default hA (.mk core children)
      fun β =>
        let sStart := SteinitzNode.bandStartStamp core children off β
        let sRep := SteinitzNode.bandRepStamp core children off β
        (if sStart < k then (r β).1 else (defR β).1,
         if sStart < k then (r β).2.1 else (defR β).2.1,
         OptCase.map
           (fun _cinp _h rc => NodeReply.mask hA (sStart + 1) k rc)
           (fun _ tb => if sRep < k then tb else TermBody.default (core.D.bands β).isLarge core β)
           (r β).2.2.1,
         if sRep < k then (r β).2.2.2 else (defR β).2.2.2)

lemma NodeReply.mask_of_le_off {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp} (off k : ℕ) (_hk : k ≤ off) (r : NodeReply A t),
      NodeReply.mask hA off k r = NodeReply.default hA t
  | _inp, .mk core children, off, k, hk, r => by
      funext β
      have hs0 : off ≤ SteinitzNode.bandStartStamp core children off β :=
        off_le_bandStartStamp core children off β
      have hns : ¬ SteinitzNode.bandStartStamp core children off β < k := by omega
      have hnr : ¬ SteinitzNode.bandRepStamp core children off β < k := by
        unfold SteinitzNode.bandRepStamp; omega
      dsimp only [NodeReply.mask]
      simp only [hns, hnr, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      exact OptCase.map_eq_mk _ _ _ _ (r β).2.2.1
        (fun cinp hc rc => NodeReply.mask_of_le_off hA
          (SteinitzNode.bandStartStamp core children off β + 1) k (by omega) rc)
        (fun _ _ => rfl)

lemma NodeReply.mask_of_end_le {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp} (off k : ℕ)
      (_hk : off + t.numStamps ≤ k) (r : NodeReply A t),
      NodeReply.mask hA off k r = r
  | _inp, .mk core children, off, k, hk, r => by
      funext β
      have hafter := bandAfterStamp_le_end core children off β
      have hs : SteinitzNode.bandStartStamp core children off β < k := by
        unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at hafter; omega
      have hrp : SteinitzNode.bandRepStamp core children off β < k := by
        unfold SteinitzNode.bandAfterStamp at hafter; omega
      dsimp only [NodeReply.mask]
      simp only [hs, hrp, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      exact OptCase.map_id _ _ (r β).2.2.1
        (fun cinp hc rc => NodeReply.mask_of_end_le hA
          (SteinitzNode.bandStartStamp core children off β + 1) k (by
            have hcs : SteinitzNode.bandChildStamps core children β = (children β cinp hc).numStamps := by
              unfold SteinitzNode.bandChildStamps
              split
              · rename_i cinp' hc'
                have : cinp' = cinp := Option.some.inj (hc'.symm.trans hc)
                subst this; rfl
              · rename_i hnone; cases hnone.symm.trans hc
            unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at hafter
            omega) rc)
        (fun _ _ => rfl)

lemma NodeReply.mask_mask {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp} (off k₁ k₂ : ℕ) (r : NodeReply A t),
      NodeReply.mask hA off k₁ (NodeReply.mask hA off k₂ r) =
        NodeReply.mask hA off (min k₁ k₂) r
  | _inp, .mk core children, off, k₁, k₂, r => by
      funext β
      dsimp only [NodeReply.mask]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · by_cases h1 : SteinitzNode.bandStartStamp core children off β < k₁ <;>
          by_cases h2 : SteinitzNode.bandStartStamp core children off β < k₂ <;>
          simp [h1, h2]
      · by_cases h1 : SteinitzNode.bandStartStamp core children off β < k₁ <;>
          by_cases h2 : SteinitzNode.bandStartStamp core children off β < k₂ <;>
          simp [h1, h2]
      · exact OptCase.map_map _ _ _ _ _ _ (r β).2.2.1
          (fun _ _ rc => NodeReply.mask_mask hA
            (SteinitzNode.bandStartStamp core children off β + 1) k₁ k₂ rc)
          (fun _ _ => by
            by_cases h1 : SteinitzNode.bandRepStamp core children off β < k₁ <;>
              by_cases h2 : SteinitzNode.bandRepStamp core children off β < k₂ <;>
              simp [h1, h2])
      · by_cases h1 : SteinitzNode.bandRepStamp core children off β < k₁ <;>
          by_cases h2 : SteinitzNode.bandRepStamp core children off β < k₂ <;>
          simp [h1, h2]

lemma NodeReply.mask_refine {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ} {inp : NodeInput d}
    {t : SteinitzNode d inp} {off k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {r₁ r₂ : NodeReply A t}
    (h : NodeReply.mask hA off k₂ r₁ = NodeReply.mask hA off k₂ r₂) :
    NodeReply.mask hA off k₁ r₁ = NodeReply.mask hA off k₁ r₂ := by
  have h1 := congrArg (NodeReply.mask hA off k₁) h
  rwa [NodeReply.mask_mask, NodeReply.mask_mask, Nat.min_eq_left hk] at h1

/-! ### Part 4: Extracting Marks & Child Replies from `NodeReply` -/

/-- Final marks `Fin inp.n_v → ℝ` recorded by `r : NodeReply A (.mk core children)`. -/
noncomputable def NodeReply.marks {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (j : Fin inp.n_v) : ℝ :=
  let β := core.D.bandOf (core.data.groupOf j)
  ((r β).2.2.2 ⟨j, (core.mem_bandCols_iff β j).mpr rfl⟩ : ℝ)

/-- Validity predicate for root marks: injective and strictly inside `(0, 1)`. -/
def NodeReply.validMarks {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) : Prop :=
  Function.Injective r.marks ∧ ∀ j : Fin inp.n_v, r.marks j ∈ Set.Ioo (0 : ℝ) 1

/-- Always-injective, always-interior marks for `Feedback.Rule.t`, coinciding with `r.marks`
whenever `r.validMarks` holds (in particular for every reply produced by `g.play`). -/
noncomputable def NodeReply.ruleMarks {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) : Fin inp.n_v → ℝ := by
  classical
  exact if r.validMarks then r.marks else fun j => ((j.1 : ℝ) + 1) / ((inp.n_v : ℝ) + 1)

lemma NodeReply.ruleMarks_inj {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) : Function.Injective r.ruleMarks := by
  classical
  unfold ruleMarks
  split_ifs with hv
  · exact hv.1
  · intro j₁ j₂ heq
    have hpos : (0 : ℝ) < (inp.n_v : ℝ) + 1 := by positivity
    have h1 := (div_left_inj' hpos.ne').mp heq
    exact Fin.ext (by exact_mod_cast (by linarith only [h1] : (j₁.1 : ℝ) = (j₂.1 : ℝ)))

lemma NodeReply.ruleMarks_interior {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (j : Fin inp.n_v) :
    r.ruleMarks j ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  unfold ruleMarks
  split_ifs with hv
  · exact hv.2 j
  · have hpos : (0 : ℝ) < (inp.n_v : ℝ) + 1 := by positivity
    have hjlt : (j.1 : ℝ) + 1 < (inp.n_v : ℝ) + 1 := by
      have : j.1 < inp.n_v := j.2; exact_mod_cast (by omega : j.1 + 1 < inp.n_v + 1)
    exact ⟨div_pos (by positivity) hpos, (div_lt_one hpos).mpr hjlt⟩

lemma NodeReply.ruleMarks_eq_marks {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {r : NodeReply A (.mk core children)} (hv : r.validMarks) :
    r.ruleMarks = r.marks := by
  classical
  unfold ruleMarks; rw [ite_eq_left hv]

/-- Extract the `some` branch of an `OptCase`. -/
def OptCase.getSome {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} {a : α} (h : o = some a) (x : OptCase o F G) : F a h := by
  subst h; exact x

/-- Extract the `none` branch of an `OptCase`. -/
def OptCase.getNone {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} (h : o = none) (x : OptCase o F G) : G h := by
  subst h; exact x

/-- Extract the child reply of band `β` when `core.childInput β = some cinp`. -/
noncomputable def NodeReply.childOf {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands)
    {cinp : NodeInput d} (h : core.childInput β = some cinp) :
    NodeReply A (children β cinp h) :=
  OptCase.getSome h (r β).2.2.1

/-- Extract large-band preliminary marks of band `β` when `core.childInput β = none` and `isLarge = true`. -/
noncomputable def NodeReply.largePrelimOf {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands)
    (hNone : core.childInput β = none) (hLarge : (core.D.bands β).isLarge = true) :
    ↥(core.bandCols β) → ↥(largeBandGrid (core.bandCols β).card) := by
  have tb : TermBody (core.D.bands β).isLarge core β := OptCase.getNone hNone (r β).2.2.1
  unfold TermBody at tb; rw [ite_eq_left hLarge] at tb
  exact tb

/-! ### Part 5: Control Sites `CtrlSite t`, `treeControls`, Budget `δ`, and Action Identity -/

/-- All control sites in subtree `t`, as a clean indexed inductive type. -/
inductive CtrlSite {d : ℕ} : ∀ {inp : NodeInput d}, SteinitzNode d inp → Type where
  | start {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (β : Fin core.D.numBands) : CtrlSite (.mk core children)
  | bdryPrev {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (β : Fin core.D.numBands) (hβ : 0 < β.1) : CtrlSite (.mk core children)
  | child {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (β : Fin core.D.numBands) (cinp : NodeInput d) (h : core.childInput β = some cinp)
      (sub : CtrlSite (children β cinp h)) : CtrlSite (.mk core children)

/-- Construct the `some` branch of an `OptCase`. -/
def OptCase.mkSome {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} {a : α} (h : o = some a) (x : F a h) : OptCase o F G := by
  subst h; exact x

/-- Construct the `none` branch of an `OptCase`. -/
def OptCase.mkNone {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} (h : o = none) (x : G h) : OptCase o F G := by
  subst h; exact x

/-- Dependent eliminator on an `OptCase`. -/
def OptCase.recOn {α : Type*} {o : Option α} {F : ∀ a : α, o = some a → Type}
    {G : o = none → Type} {motive : OptCase o F G → Sort*}
    (hSome : ∀ a (h : o = some a) (p : F a h), motive (OptCase.mkSome h p))
    (hNone : ∀ (h : o = none) (q : G h), motive (OptCase.mkNone h q))
    (x : OptCase o F G) : motive x := by
  cases o with
  | some a => exact hSome a rfl x
  | none => exact hNone rfl x

lemma OptCase.elim_mkSome {α : Type*} {C : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → C) (g : ∀ h, G h → C)
    {a : α} (h : o = some a) (x : F a h) :
    OptCase.elim f g (OptCase.mkSome h x) = f a h x := by
  subst h; rfl

lemma OptCase.elim_eq_getSome {α : Type*} {C : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → C) (g : ∀ h, G h → C)
    {a : α} (h : o = some a) (x : OptCase o F G) :
    OptCase.elim f g x = f a h (OptCase.getSome h x) := by
  subst h; rfl

lemma OptCase.elim_eq_getNone {α : Type*} {C : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (f : ∀ a h, F a h → C) (g : ∀ h, G h → C)
    (h : o = none) (x : OptCase o F G) :
    OptCase.elim f g x = g h (OptCase.getNone h x) := by
  subst h; rfl

def OptCase.equivSome {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    {a : α} (h : o = some a) : F a h ≃ OptCase o F G where
  toFun := OptCase.mkSome h
  invFun := OptCase.getSome h
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl

lemma OptCase.isEmpty_of_none {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type}
    (h : o = none) [IsEmpty (G h)] : IsEmpty (OptCase o F G) := by
  subst h; exact ‹IsEmpty (G rfl)›

/-- Equivalence decomposing `CtrlSite (.mk core children)` into band start, previous boundary, and child sites. -/
noncomputable def CtrlSite.equiv {d : ℕ} {inp : NodeInput d}
    (core : NodeCore d inp)
    (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp) :
    CtrlSite (.mk core children) ≃
      Σ β : Fin core.D.numBands,
        PUnit.{1} ⊕
        PLift (0 < β.1) ⊕
        OptCase (core.childInput β) (fun cinp h => CtrlSite (children β cinp h)) (fun _ => PEmpty) where
  toFun
    | .start β => ⟨β, .inl PUnit.unit⟩
    | .bdryPrev β hβ => ⟨β, .inr (.inl ⟨hβ⟩)⟩
    | .child β _ h sub => ⟨β, .inr (.inr (OptCase.mkSome h sub))⟩
  invFun
    | ⟨β, .inl _⟩ => .start β
    | ⟨β, .inr (.inl ⟨hβ⟩)⟩ => .bdryPrev β hβ
    | ⟨β, .inr (.inr sub)⟩ =>
        OptCase.elim (fun cinp h s => CtrlSite.child β cinp h s) (fun _ e => PEmpty.elim e) sub
  left_inv s := by
    cases s with
    | start β => rfl
    | bdryPrev β hβ => rfl
    | child β cinp h sub =>
        exact OptCase.elim_mkSome
          (fun cinp h s => CtrlSite.child β cinp h s) (fun _ e => PEmpty.elim e) h sub
  right_inv p := by
    rcases p with ⟨β, u | ⟨hβ⟩ | sub⟩
    · rfl
    · rfl
    · rcases Option.eq_none_or_eq_some (core.childInput β) with ho | ⟨cinp, ho⟩
      · exact ((OptCase.isEmpty_of_none ho).false sub).elim
      · have hsub : OptCase.mkSome ho (OptCase.getSome ho sub) = sub :=
          (OptCase.equivSome ho).right_inv sub
        rw [← hsub]
        dsimp only
        rw [OptCase.elim_mkSome]
        rfl

@[instance_reducible]
noncomputable def instFintypeCtrlSite {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), Fintype (CtrlSite t)
  | _, .mk core children => by
      classical
      haveI (β : Fin core.D.numBands) (cinp : NodeInput d) (h : core.childInput β = some cinp) :
          Fintype (CtrlSite (children β cinp h)) :=
        instFintypeCtrlSite (children β cinp h)
      exact Fintype.ofEquiv _ (CtrlSite.equiv core children).symm

@[instance_reducible]
noncomputable def instDecidableEqCtrlSite {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), DecidableEq (CtrlSite t)
  | _, .mk core children => by
      classical
      haveI (β : Fin core.D.numBands) (cinp : NodeInput d) (h : core.childInput β = some cinp) :
          DecidableEq (CtrlSite (children β cinp h)) :=
        instDecidableEqCtrlSite (children β cinp h)
      exact (CtrlSite.equiv core children).decidableEq

attribute [local instance] instFintypeCtrlSite instDecidableEqCtrlSite

/-- The `Feedback.Cell d` owned by control site `s`. -/
noncomputable def CtrlSite.cell {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, CtrlSite t → Feedback.Cell d
  | inp, .mk core _, .start β => ⟨inp, core, bandSuppA core.D β⟩
  | inp, .mk core _, .bdryPrev β _ => ⟨inp, core, bandSuppG core.D (prevBandIdx β)⟩
  | _, .mk _ _, .child _ _ _ sub => CtrlSite.cell sub

/-- Effective dyadic mesh exponent of control site `s`. -/
noncomputable def CtrlSite.exp {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, CtrlSite t → ℕ
  | _, .mk core _, .start β => core.bandEntryEffExp β
  | _, .mk core _, .bdryPrev β _ => core.bandBdryEffExp (prevBandIdx β)
  | _, .mk _ _, .child _ _ _ sub => CtrlSite.exp sub

/-- Chronological timestamp at which control site `s` observes its entry history. -/
noncomputable def CtrlSite.stamp {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, ℕ → CtrlSite t → ℕ
  | _, .mk core children, off, .start β => SteinitzNode.bandStartStamp core children off β
  | _, .mk core children, off, .bdryPrev β _ => SteinitzNode.bandStartStamp core children off β
  | _, .mk core children, off, .child β _ _ sub =>
      CtrlSite.stamp (SteinitzNode.bandStartStamp core children off β + 1) sub

/-- Read the played rounded action stored in `r` at control site `s`. -/
noncomputable def CtrlSite.readAct {A : Finset ℝ} {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, NodeReply A t → (s : CtrlSite t) →
      Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A
  | _, .mk _ _, r, .start β => (r β).1
  | _, .mk _ _, r, .bdryPrev β hβ => (r β).2.1 ⟨hβ⟩
  | _, .mk _ _, r, .child β _ h sub => CtrlSite.readAct (r.childOf β h) sub

/-- Cell index `J` for `Feedback.Controls`: `(site, entryHistory, meshNode)`. -/
abbrev TreeCellIdx {d : ℕ} {inp : NodeInput d} (root : SteinitzNode d inp) (A : Finset ℝ) :=
  Σ s : CtrlSite root, NodeReply A root × Fin (2 ^ s.exp)

/-- Time evaluated by `treeControls` at reply `r` and time index `u : Option (Fin n)`. -/
noncomputable def treeTime {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (u : Option (Fin inp.n_v)) : ℝ :=
  match u with
  | none => 0
  | some j => r.ruleMarks j

/-- `Feedback.Controls` instance for a `SteinitzNode` root and codebook `A`. -/
noncomputable def treeControls {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty) :
    Feedback.Controls d inp.n_v (TreeCellIdx (.mk core children) A) (NodeReply A (.mk core children)) where
  c j := j.1.cell
  L r u j :=
    if NodeReply.mask hA 0 (j.1.stamp 0) r = j.2.1 then
      hatWeight j.1.exp (treeTime r u) j.2.2
    else 0
  nonneg r u j := by
    split_ifs
    · exact hatWeight_nonneg _ _ _
    · exact le_rfl

/-- Deterministic `A`-independent upper bound on `∑ k, |b.coeff r u i k|` across all `r, u, i`. -/
noncomputable def treeBudgetNorm {d : ℕ} {inp : NodeInput d} (root : SteinitzNode d inp) : ℝ :=
  ∑ s : CtrlSite root,
    s.cell.radius * ∑ k : ↥s.cell.supp, ∑ i : Fin d, |s.cell.col k i|

lemma treeBudgetNorm_nonneg {d : ℕ} {inp : NodeInput d} (root : SteinitzNode d inp) :
    0 ≤ treeBudgetNorm root :=
  Finset.sum_nonneg fun s _ => mul_nonneg s.cell.radius_pos.le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Rounding tolerance `δ > 0` fixed purely from `root`, BEFORE choosing codebook `A`! -/
noncomputable def treeBudgetDelta {d : ℕ} {inp : NodeInput d} (root : SteinitzNode d inp) : ℝ :=
  (treeBudgetNorm root + 1)⁻¹

lemma treeBudgetDelta_pos {d : ℕ} {inp : NodeInput d} (root : SteinitzNode d inp) :
    0 < treeBudgetDelta root := by
  unfold treeBudgetDelta
  have := treeBudgetNorm_nonneg root
  positivity

/-- **Exact `A`-independent budget bound**: for EVERY codebook `A`, reply `r`, time index `u`,
and output coordinate `i`, `(∑ k, |(treeControls A hA).coeff r u i k|) * treeBudgetDelta root ≤ 1`! -/
theorem treeControls_budget {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (A : Finset ℝ) (hA : A.Nonempty)
    (r : NodeReply A (.mk core children)) (u : Option (Fin inp.n_v)) (i : Fin d) :
    (∑ k : (treeControls (core := core) (children := children) A hA).Slots,
      |(treeControls (core := core) (children := children) A hA).coeff r u i k|) *
      treeBudgetDelta (.mk core children) ≤ 1 := by
  classical
  let root : SteinitzNode d inp := .mk core children
  let b := treeControls (core := core) (children := children) A hA
  have hsum_le : ∑ k : b.Slots, |b.coeff r u i k| ≤ treeBudgetNorm root := by
    rw [Fintype.sum_sigma]
    change ∑ j : TreeCellIdx root A,
      ∑ k : ↥j.1.cell.supp, |j.1.cell.radius * (b.L r u j * j.1.cell.col k i)| ≤ treeBudgetNorm root
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Fintype.sum_prod_type]
    have huniq : ∀ h : NodeReply A root, h ≠ NodeReply.mask hA 0 (s.stamp 0) r →
        ∑ m : Fin (2 ^ s.exp), ∑ k : ↥s.cell.supp,
          |s.cell.radius * (b.L r u ⟨s, (h, m)⟩ * s.cell.col k i)| = 0 := fun h hne => by
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
      have hL0 : b.L r u ⟨s, (h, m)⟩ = 0 := by
        show (if NodeReply.mask hA 0 (s.stamp 0) r = h then _ else 0) = 0
        exact ite_eq_right (Ne.symm hne)
      simp [hL0]
    rw [Finset.sum_eq_single (NodeReply.mask hA 0 (s.stamp 0) r)
      (fun h _ hne => huniq h hne) (fun hm => (hm (Finset.mem_univ _)).elim)]
    have hEq : ∑ m : Fin (2 ^ s.exp), ∑ k : ↥s.cell.supp,
        |s.cell.radius * (b.L r u ⟨s, (NodeReply.mask hA 0 (s.stamp 0) r, m)⟩ * s.cell.col k i)| =
        s.cell.radius * ∑ k : ↥s.cell.supp, |s.cell.col k i| := by
      have hterm : ∀ m k,
          |s.cell.radius * (b.L r u ⟨s, (NodeReply.mask hA 0 (s.stamp 0) r, m)⟩ * s.cell.col k i)| =
          hatWeight s.exp (treeTime r u) m * (s.cell.radius * |s.cell.col k i|) := fun m k => by
        have hL : b.L r u ⟨s, (NodeReply.mask hA 0 (s.stamp 0) r, m)⟩ = hatWeight s.exp (treeTime r u) m := by
          show (if NodeReply.mask hA 0 (s.stamp 0) r = NodeReply.mask hA 0 (s.stamp 0) r then _ else 0) = _
          exact ite_eq_left rfl
        rw [hL, abs_mul, abs_mul, abs_of_pos s.cell.radius_pos,
          abs_of_nonneg (hatWeight_nonneg _ _ _)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hatWeight_sum_one, one_mul]
    rw [hEq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) s.cell.radius_pos.le
    exact Finset.single_le_sum (f := fun j : Fin d => |s.cell.col k j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hnn := treeBudgetNorm_nonneg root
  unfold treeBudgetDelta
  rw [mul_inv_le_iff₀ (by linarith only [hnn])]
  linarith only [hsum_le]

/-! ### Part 6: Total Nodal Control Vector & Exact Action Sum Identity -/

/-- Total implemented control vector `cActTot r x : Fin core.data.k → ℝ` at node `t` from the
actions stored inside `r : NodeReply A (.mk core children)`. -/
noncomputable def NodeReply.nodeCtrlTot {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (x : ℝ) (b : Fin core.data.k) : ℝ :=
  ∑ β : Fin core.D.numBands,
    ((if hb : b ∈ bandSuppA core.D β then
        (bandT inp.q) ^ (90 : ℕ) *
          hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x
      else 0) +
     (if hβ : 0 < β.1 then
        if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
          (bandT inp.q) ^ (90 : ℕ) *
            hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
              (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
        else 0
      else 0))

/-- Recursive sum of all implemented control outputs `V (S (Y *ᵥ cActTot x))` across subtree `t`. -/
noncomputable def NodeReply.treeActionVec {A : Finset ℝ} {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}, NodeReply A t → ℝ → Fin d → ℝ
  | inp, .mk core children, r, x =>
      inp.E.V.mulVec (core.outputMap (r.nodeCtrlTot x)) +
      ∑ β : Fin core.D.numBands,
        OptCase.elim
          (fun cinp h rc => NodeReply.treeActionVec (t := children β cinp h) rc x)
          (fun _ _ => 0) (r β).2.2.1

/-- Helper: `hatWeight j x m - hatWeight j 0 m` sums against `c m` to `hatCtrlScalar j c x`. -/
lemma sum_hatWeight_sub_zero_mul (j : ℕ) (c : Fin (2 ^ j) → ℝ) (x : ℝ) :
    ∑ m : Fin (2 ^ j), (hatWeight j x m - hatWeight j 0 m) * c m =
      hatCtrlScalar j c x := by
  have h0 : ∀ m : Fin (2 ^ j), hatWeight j 0 m = if m = ⟨0, pow_pos (by decide) j⟩ then 1 else 0 := fun m => by
    unfold hatWeight
    have hl : leftCellIdx j 0 = ⟨0, pow_pos (by decide) j⟩ := by ext; simp [leftCellIdx]
    have hf : cellFrac j 0 = 0 := by simp [cellFrac]
    rw [hl, hf, sub_zero]
    split_ifs <;> norm_num
  simp only [sub_mul, Finset.sum_sub_distrib, h0, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold hatCtrlScalar
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hatWeight_sum_one, one_mul]

/-- Recursive identity: summing `(hatWeight s.exp x m - hatWeight s.exp 0 m) * radius * col k i * readAct r s m k`
over all `s : CtrlSite t` equals `(NodeReply.treeActionVec r x) i`! -/
lemma sum_ctrlSite_action_eq_treeActionVec {A : Finset ℝ} {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp} (r : NodeReply A t) (x : ℝ) (i : Fin d),
      (∑ s : CtrlSite t, ∑ m : Fin (2 ^ s.exp), ∑ k : ↥s.cell.supp,
        s.cell.radius * ((hatWeight s.exp x m - hatWeight s.exp 0 m) * s.cell.col k i) *
          (CtrlSite.readAct r s m k : ℝ)) =
      NodeReply.treeActionVec r x i
  | inp, .mk core children, r, x, i => by
      classical
      have hcell_sum : ∀ (supp : Finset (Fin core.data.k)) (e : ℕ)
          (act : Fin (2 ^ e) → ↥supp → ↥A),
          (∑ m : Fin (2 ^ e), ∑ k : ↥supp,
            (bandT inp.q) ^ (90 : ℕ) *
              ((hatWeight e x m - hatWeight e 0 m) *
                inp.E.V.mulVec (core.S (fun c => core.Ymat c k.1)) i) * (act m k : ℝ)) =
          inp.E.V.mulVec (core.outputMap (fun b : Fin core.data.k =>
            if hb : b ∈ supp then
              (bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar e (fun m => (act m ⟨b, hb⟩ : ℝ)) x
            else 0)) i := fun supp e act => by
        rw [Finset.sum_comm]
        have h1 : ∀ k : ↥supp,
            (∑ m : Fin (2 ^ e), (bandT inp.q) ^ (90 : ℕ) *
              ((hatWeight e x m - hatWeight e 0 m) *
                inp.E.V.mulVec (core.S (fun c => core.Ymat c k.1)) i) * (act m k : ℝ)) =
            ((bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar e (fun m => (act m k : ℝ)) x) *
              inp.E.V.mulVec (core.S (fun c => core.Ymat c k.1)) i := fun k => by
          rw [← sum_hatWeight_sub_zero_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        simp_rw [h1]
        have hlin : ∀ z : Fin core.data.k → ℝ,
            inp.E.V.mulVec (core.outputMap z) i =
              ∑ b : Fin core.data.k, z b * inp.E.V.mulVec (core.S (fun c => core.Ymat c b)) i := fun z => by
          have hz : z = ∑ b : Fin core.data.k, z b • Pi.single b (1 : ℝ) := by
            ext b; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hz]
          simp only [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 2
          change core.S (core.Ymat.mulVec (Pi.single b (1 : ℝ))) = core.S (fun c => core.Ymat c b)
          congr 1; ext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hlin]
        symm
        calc ∑ b : Fin core.data.k, (if hb : b ∈ supp then
              (bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar e (fun m => (act m ⟨b, hb⟩ : ℝ)) x else 0) *
              inp.E.V.mulVec (core.S (fun c => core.Ymat c b)) i
            = ∑ b ∈ Finset.univ.filter (fun b => b ∈ supp),
                (if hb : b ∈ supp then
                  (bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar e (fun m => (act m ⟨b, hb⟩ : ℝ)) x else 0) *
                  inp.E.V.mulVec (core.S (fun c => core.Ymat c b)) i := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
              have hnot : b ∉ supp := by simpa using hb
              simp [hnot]
          _ = ∑ k : ↥supp,
                ((bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar e (fun m => (act m k : ℝ)) x) *
                  inp.E.V.mulVec (core.S (fun c => core.Ymat c k.1)) i := by
              have hf : Finset.univ.filter (fun b : Fin core.data.k => b ∈ supp) = supp := by
                ext b; simp
              rw [hf, ← Finset.sum_attach supp]
              refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      rw [← (CtrlSite.equiv core children).symm.sum_comp, Fintype.sum_sigma]
      have hband : ∀ β : Fin core.D.numBands,
          (∑ u, ∑ m, ∑ k,
            ((CtrlSite.equiv core children).symm ⟨β, u⟩).cell.radius *
              ((hatWeight ((CtrlSite.equiv core children).symm ⟨β, u⟩).exp x m -
                hatWeight ((CtrlSite.equiv core children).symm ⟨β, u⟩).exp 0 m) *
                ((CtrlSite.equiv core children).symm ⟨β, u⟩).cell.col k i) *
              (CtrlSite.readAct r ((CtrlSite.equiv core children).symm ⟨β, u⟩) m k : ℝ)) =
          (inp.E.V.mulVec (core.outputMap (fun b =>
            (if hb : b ∈ bandSuppA core.D β then
              (bandT inp.q) ^ (90 : ℕ) *
                hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x
            else 0) +
            (if hβ : 0 < β.1 then
              if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
                (bandT inp.q) ^ (90 : ℕ) *
                  hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
                    (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
              else 0
            else 0))) i) +
          (OptCase.elim
            (fun cinp h rc => NodeReply.treeActionVec (t := children β cinp h) rc x i)
            (fun _ _ => 0) (r β).2.2.1) := fun β => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hstart : (∑ u : PUnit, ∑ m, ∑ k,
            ((CtrlSite.equiv core children).symm ⟨β, .inl u⟩).cell.radius *
              ((hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inl u⟩).exp x m -
                hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inl u⟩).exp 0 m) *
                ((CtrlSite.equiv core children).symm ⟨β, .inl u⟩).cell.col k i) *
              (CtrlSite.readAct r ((CtrlSite.equiv core children).symm ⟨β, .inl u⟩) m k : ℝ)) =
            inp.E.V.mulVec (core.outputMap (fun b =>
              if hb : b ∈ bandSuppA core.D β then
                (bandT inp.q) ^ (90 : ℕ) *
                  hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x
              else 0)) i := by
          rw [Fintype.sum_unique]
          exact hcell_sum (bandSuppA core.D β) (core.bandEntryEffExp β) (r β).1
        have hbdry : (∑ u : PLift (0 < β.1), ∑ m, ∑ k,
            ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl u)⟩).cell.radius *
              ((hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl u)⟩).exp x m -
                hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl u)⟩).exp 0 m) *
                ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl u)⟩).cell.col k i) *
              (CtrlSite.readAct r ((CtrlSite.equiv core children).symm ⟨β, .inr (.inl u)⟩) m k : ℝ)) =
            inp.E.V.mulVec (core.outputMap (fun b =>
              if hβ : 0 < β.1 then
                if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
                  (bandT inp.q) ^ (90 : ℕ) *
                    hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
                      (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
                else 0
              else 0)) i := by
          by_cases hβ : 0 < β.1
          · have : Unique (PLift (0 < β.1)) := ⟨⟨⟨hβ⟩⟩, fun ⟨_⟩ => rfl⟩
            rw [Fintype.sum_unique]
            simp only [hβ, ↓reduceDIte]
            exact hcell_sum (bandSuppG core.D (prevBandIdx β))
              (core.bandBdryEffExp (prevBandIdx β)) ((r β).2.1 ⟨hβ⟩)
          · have : IsEmpty (PLift (0 < β.1)) := ⟨fun ⟨h⟩ => hβ h⟩
            rw [Fintype.sum_empty]
            simp [hβ, show (fun _ : Fin core.data.k => (0 : ℝ)) = 0 from rfl]
        have hchild : (∑ sub : OptCase (core.childInput β) (fun cinp h => CtrlSite (children β cinp h)) (fun _ => PEmpty),
            ∑ m, ∑ k,
              ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩).cell.radius *
                ((hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩).exp x m -
                  hatWeight ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩).exp 0 m) *
                  ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩).cell.col k i) *
                (CtrlSite.readAct r ((CtrlSite.equiv core children).symm ⟨β, .inr (.inr sub)⟩) m k : ℝ)) =
            OptCase.elim
              (fun cinp h rc => NodeReply.treeActionVec (t := children β cinp h) rc x i)
              (fun _ _ => 0) (r β).2.2.1 := by
          rcases Option.eq_none_or_eq_some (core.childInput β) with ho | ⟨cinp, ho⟩
          · have : IsEmpty (OptCase (core.childInput β) (fun cinp h => CtrlSite (children β cinp h)) (fun _ => PEmpty)) :=
              OptCase.isEmpty_of_none ho
            rw [Fintype.sum_empty, OptCase.elim_eq_getNone _ _ ho (r β).2.2.1]
          · have hch_eq : ∀ sub : CtrlSite (children β cinp ho),
                (CtrlSite.equiv core children).symm ⟨β, .inr (.inr (OptCase.mkSome ho sub))⟩ =
                  CtrlSite.child β cinp ho sub := fun sub =>
              (CtrlSite.equiv core children).symm_apply_apply (CtrlSite.child β cinp ho sub)
            let eC := OptCase.equivSome
              (F := fun cinp' h' => CtrlSite (children β cinp' h')) (G := fun _ => PEmpty) ho
            rw [← eC.sum_comp]
            have hbody : OptCase.elim (fun cinp' h' rc => NodeReply.treeActionVec (t := children β cinp' h') rc x i)
                (fun _ _ => 0) (r β).2.2.1 =
                NodeReply.treeActionVec (r.childOf β ho) x i :=
              OptCase.elim_eq_getSome _ _ ho (r β).2.2.1
            rw [hbody, ← sum_ctrlSite_action_eq_treeActionVec (r.childOf β ho) x i]
            refine Finset.sum_congr rfl fun sub _ => ?_
            have hEq : (CtrlSite.equiv core children).symm ⟨β, .inr (.inr (eC sub))⟩ =
                CtrlSite.child β cinp ho sub := hch_eq sub
            rw [hEq]; rfl
        rw [hstart, hbdry, hchild, ← add_assoc]
        congr 1
        rw [← Pi.add_apply, ← Matrix.mulVec_add, ← map_add]
        rfl
      simp_rw [hband, Finset.sum_add_distrib]
      conv_rhs => unfold NodeReply.treeActionVec
      unfold NodeReply.nodeCtrlTot
      simp only [Pi.add_apply, Finset.sum_apply]
      congr 1
      · have hsum_fn : (fun b : Fin core.data.k => ∑ β : Fin core.D.numBands,
            ((if hb : b ∈ bandSuppA core.D β then
                (bandT inp.q) ^ (90 : ℕ) *
                  hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x
              else 0) +
             (if hβ : 0 < β.1 then
                if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
                  (bandT inp.q) ^ (90 : ℕ) *
                    hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
                      (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
                else 0
              else 0))) =
            ∑ β : Fin core.D.numBands, fun b : Fin core.data.k =>
              ((if hb : b ∈ bandSuppA core.D β then
                  (bandT inp.q) ^ (90 : ℕ) *
                    hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x
                else 0) +
               (if hβ : 0 < β.1 then
                  if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
                    (bandT inp.q) ^ (90 : ℕ) *
                      hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
                        (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
                  else 0
                else 0)) := by ext b; rw [Finset.sum_apply]
        rw [hsum_fn, map_sum, Matrix.mulVec_sum, Finset.sum_apply]
      · refine Finset.sum_congr rfl fun β _ => ?_
        exact (OptCase.elim_apply
          (fun cinp h rc => NodeReply.treeActionVec (t := children β cinp h) rc x)
          (fun _ _ => (0 : Fin d → ℝ)) (r β).2.2.1 i).symm

/-- Exact action difference identity for `Feedback.Rule`: if `a` agrees with `r`'s stored actions
on all cells along `r`'s realized path, then
`g.action r u i a - g.action r none i a = (NodeReply.treeActionVec r (treeTime r u)) i`! -/
theorem treeControls_action_sub_zero {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} (hA : A.Nonempty)
    (g : Feedback.Rule d inp.n_v (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A)
    (hw : g.w = (treeControls (core := core) (children := children) A hA).coeff)
    (r : NodeReply A (.mk core children))
    (a : (treeControls (core := core) (children := children) A hA).Slots → ↥A)
    (hmatch : ∀ (s : CtrlSite (.mk core children)) (m : Fin (2 ^ s.exp)) (k : ↥s.cell.supp),
      a (Sigma.mk (Sigma.mk s (NodeReply.mask hA 0 (s.stamp 0) r, m)) k) = CtrlSite.readAct r s m k)
    (u : Option (Fin inp.n_v)) (i : Fin d) :
    g.action r u i (fun k => (a k : ℝ)) - g.action r none i (fun k => (a k : ℝ)) =
      NodeReply.treeActionVec r (treeTime r u) i := by
  classical
  let root : SteinitzNode d inp := .mk core children
  let b := treeControls (core := core) (children := children) A hA
  unfold Feedback.Rule.action
  rw [hw, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
  change ∑ j : TreeCellIdx root A, ∑ k : ↥j.1.cell.supp,
    (b.coeff r u i (Sigma.mk j k) * (a (Sigma.mk j k) : ℝ) -
      b.coeff r none i (Sigma.mk j k) * (a (Sigma.mk j k) : ℝ)) = _
  rw [Fintype.sum_sigma]
  rw [← sum_ctrlSite_action_eq_treeActionVec r (treeTime r u) i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (NodeReply.mask hA 0 (s.stamp 0) r)
    (fun h _ hne => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => by
      have hLu : b.L r u (Sigma.mk s (h, m)) = 0 := by
        show (if NodeReply.mask hA 0 (s.stamp 0) r = h then _ else 0) = 0
        exact ite_eq_right (Ne.symm hne)
      have hL0 : b.L r none (Sigma.mk s (h, m)) = 0 := by
        show (if NodeReply.mask hA 0 (s.stamp 0) r = h then _ else 0) = 0
        exact ite_eq_right (Ne.symm hne)
      simp only [Feedback.Controls.coeff, hLu, hL0, zero_mul, mul_zero, sub_self])
    (fun hm => (hm (Finset.mem_univ _)).elim)]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hmatch s m k]
  simp only [Feedback.Controls.coeff, b, treeControls, ↓reduceIte, treeTime]
  ring

end SharpSteinitz
