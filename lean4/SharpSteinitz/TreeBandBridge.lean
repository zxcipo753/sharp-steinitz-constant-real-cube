module

public import SharpSteinitz.TreeBandImpl
public import SharpSteinitz.Observation

@[expose] public section

/-!
# Section 12–13 Bridge (`TreeBandBridge`): Prefix-Invariance, Geometric Band Bounds, and Single-Band Realization Bridges

Provides the clean deterministic and single-band realization bridges connecting `TreeBandImpl` to
`large_band_realize`, `direct_band_assign`, `small_band_clip`, `band_fill_and_perturb`, and
`subdivision_rough_and_residual`:
1. **Part 1**: Prefix-invariance (`BandEntryEq`, `BandAfterEq`) of `largeBandQTilde`, `smallBandQTilde`,
   `bandProf`, `smallClipTF`, `smallClipQPrime`, `directBandMarks`, `directBandLift`, `bandU0`,
   `prelimMarks`, `bandEta0`, `bandEta`, `bandTermW`, `bandY`, `bandR` under chronological masking.
2. **Part 2**: Analytic & geometric band helpers (`extSeminorm_augJoin_zero_le`,
   `band_vHat_diff_mem_augK`, `card_bin_lt_le`, `band_earlier_marks_density`,
   `band_slow_count_small`, `band_corridor_rank_budget`, `liftBandPrior`).
3. **Part 3**: Unified single-band realization bridges (`large_band_bridge`, `direct_small_band_bridge`,
   `rec_small_band_bridge`, and `band_fill_bridge`).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

/-! ### Part 1: Prefix-Invariance Under Chronological Masking -/

/-- Two replies agree on all entry and previous-boundary action blocks through band `β`. -/
def BandEntryEq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (β : Fin core.D.numBands) (r₁ r₂ : NodeReply A (.mk core children)) : Prop :=
  ∀ β' : Fin core.D.numBands, β'.1 ≤ β.1 →
    (r₁ β').1 = (r₂ β').1 ∧ (r₁ β').2.1 = (r₂ β').2.1

lemma bandEntryEq_of_mask_eq {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {off k : ℕ} {β : Fin core.D.numBands}
    (hk : SteinitzNode.bandStartStamp core children off β < k)
    {r₁ r₂ : NodeReply A (.mk core children)}
    (hm : NodeReply.mask hA off k r₁ = NodeReply.mask hA off k r₂) :
    BandEntryEq β r₁ r₂ := by
  intro β' hle
  have hlt : SteinitzNode.bandStartStamp core children off β' < k :=
    lt_of_le_of_lt (bandStartStamp_mono core children off hle) hk
  have heq := congrFun hm β'
  dsimp only [NodeReply.mask] at heq
  simp only [hlt, ↓reduceIte] at heq
  exact ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).1⟩

lemma mask_band_eq_of_after_le {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {off k : ℕ} {β : Fin core.D.numBands}
    (hk : SteinitzNode.bandAfterStamp core children off β ≤ k)
    {r₁ r₂ : NodeReply A (.mk core children)}
    (hm : NodeReply.mask hA off k r₁ = NodeReply.mask hA off k r₂) :
    r₁ β = r₂ β := by
  have hrep : SteinitzNode.bandRepStamp core children off β < k := by
    unfold SteinitzNode.bandAfterStamp at hk; omega
  have hst : SteinitzNode.bandStartStamp core children off β < k := by
    unfold SteinitzNode.bandRepStamp at hrep; omega
  have heq := congrFun hm β
  dsimp only [NodeReply.mask] at heq
  simp only [hst, hrep, ↓reduceIte] at heq
  have h1 : (r₁ β).1 = (r₂ β).1 := (Prod.mk.inj heq).1
  have h2 : (r₁ β).2.1 = (r₂ β).2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
  have h3m := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
  have h4 : (r₁ β).2.2.2 = (r₂ β).2.2.2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
  have h3 : (r₁ β).2.2.1 = (r₂ β).2.2.1 := by
    have hmap_id : ∀ x : OptCase (core.childInput β)
        (fun cinp h => NodeReply A (children β cinp h))
        (fun _ => TermBody (core.D.bands β).isLarge core β),
        OptCase.map (fun _ _ rc => NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k rc)
          (fun _ tb => tb) x = x := fun x =>
      OptCase.map_id _ _ x
        (fun cinp hc rc => NodeReply.mask_of_end_le hA _ _ (by
          have hcs : SteinitzNode.bandChildStamps core children β = (children β cinp hc).numStamps := by
            unfold SteinitzNode.bandChildStamps
            split
            · rename_i cinp' hc'
              have : cinp' = cinp := Option.some.inj (hc'.symm.trans hc)
              subst this; rfl
            · rename_i hn; cases hn.symm.trans hc
          unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at hk; omega) rc)
        (fun _ _ => rfl)
    rw [hmap_id, hmap_id] at h3m
    exact h3m
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private lemma optCase_getSome_map {α : Type*} {o : Option α}
    {F : ∀ a : α, o = some a → Type} {G : o = none → Type} {a : α} (h : o = some a)
    (f : ∀ a h, F a h → F a h) (g : ∀ h, G h → G h) (x : OptCase o F G) :
    OptCase.getSome h (OptCase.map f g x) = f a h (OptCase.getSome h x) := by
  subst h; rfl

lemma mask_childOf_eq {A : Finset ℝ} {hA : A.Nonempty} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {off k : ℕ} (β : Fin core.D.numBands) {cinp : NodeInput d} (h : core.childInput β = some cinp)
    {r₁ r₂ : NodeReply A (.mk core children)}
    (hm : NodeReply.mask hA off k r₁ = NodeReply.mask hA off k r₂) :
    NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k (r₁.childOf β h) =
      NodeReply.mask hA (SteinitzNode.bandStartStamp core children off β + 1) k (r₂.childOf β h) := by
  have heq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (congrFun hm β)).2).2).1
  have hres := congrArg (OptCase.getSome h) heq
  simpa only [optCase_getSome_map, NodeReply.childOf] using hres

lemma largeCtrlC_eq_of_bandEntryEq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {β : Fin core.D.numBands} (hLarge : (core.D.bands β).isLarge = true)
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    r₁.largeCtrlC β hLarge = r₂.largeCtrlC β hLarge := by
  funext ℓ α m b
  unfold NodeReply.largeCtrlC
  by_cases h0 : core.largeCtrlJ β ℓ α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hℓ : ℓ = 0
    · rw [dite_eq_left hℓ, dite_eq_left hℓ]
      by_cases hlt : α.1 / 2 < core.D.numBands
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hmod : α.1 % 2 = 0
        · rw [dite_eq_left hmod, dite_eq_left hmod]
          by_cases hle : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 ≤ β.1
          · rw [dite_eq_left hle, dite_eq_left hle]
            by_cases hb : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppA core.D ⟨α.1 / 2, hlt⟩
            · rw [dite_eq_left hb, dite_eq_left hb]
              exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
                (congrFun (congrFun (heq ⟨α.1 / 2, hlt⟩ hle).1 _) _)
            · rw [dite_eq_right hb, dite_eq_right hb]
          · rw [dite_eq_right hle, dite_eq_right hle]
        · rw [dite_eq_right hmod, dite_eq_right hmod]
          by_cases hlt2 : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 + 1 < β.1
          · rw [dite_eq_left hlt2, dite_eq_left hlt2]
            dsimp only at hlt2
            by_cases hb : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppG core.D ⟨α.1 / 2, hlt⟩
            · rw [dite_eq_left hb, dite_eq_left hb]
              exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
                (congrFun (congrFun (congrFun (heq ⟨α.1 / 2 + 1, by have := β.2; omega⟩ (by dsimp only; omega)).2 _) _) _)
            · rw [dite_eq_right hb, dite_eq_right hb]
          · rw [dite_eq_right hlt2, dite_eq_right hlt2]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    · rw [dite_eq_right hℓ, dite_eq_right hℓ]
      by_cases hαβ : α.1 = 0 ∧ 0 < β.1
      · rw [dite_eq_left hαβ, dite_eq_left hαβ]
        by_cases hb : b ∈ (core.largeSplit β hLarge).availBlk 1 ∧ b ∈ bandSuppG core.D (prevBandIdx β)
        · rw [dite_eq_left hb, dite_eq_left hb]
          exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
            (congrFun (congrFun (congrFun (heq β le_rfl).2 _) _) _)
        · rw [dite_eq_right hb, dite_eq_right hb]
      · rw [dite_eq_right hαβ, dite_eq_right hαβ]

lemma smallCtrlC_eq_of_bandEntryEq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    r₁.smallCtrlC β = r₂.smallCtrlC β := by
  funext α m b
  unfold NodeReply.smallCtrlC
  by_cases h0 : core.smallCtrlJ β α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : α.1 / 2 < core.D.numBands
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hmod : α.1 % 2 = 0
      · rw [dite_eq_left hmod, dite_eq_left hmod]
        by_cases hle : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 ≤ β.1
        · rw [dite_eq_left hle, dite_eq_left hle]
          by_cases hb : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppA core.D ⟨α.1 / 2, hlt⟩
          · rw [dite_eq_left hb, dite_eq_left hb]
            exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
              (congrFun (congrFun (heq ⟨α.1 / 2, hlt⟩ hle).1 _) _)
          · rw [dite_eq_right hb, dite_eq_right hb]
        · rw [dite_eq_right hle, dite_eq_right hle]
      · rw [dite_eq_right hmod, dite_eq_right hmod]
        by_cases hlt1 : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 < β.1
        · rw [dite_eq_left hlt1, dite_eq_left hlt1]
          dsimp only at hlt1
          by_cases hb : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppG core.D ⟨α.1 / 2, hlt⟩
          · rw [dite_eq_left hb, dite_eq_left hb]
            exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
              (congrFun (congrFun (congrFun (heq ⟨α.1 / 2 + 1, by have := β.2; omega⟩ (by dsimp only; omega)).2 _) _) _)
          · rw [dite_eq_right hb, dite_eq_right hb]
        · rw [dite_eq_right hlt1, dite_eq_right hlt1]
    · rw [dite_eq_right hlt, dite_eq_right hlt]

private lemma choose_eq_of_arg_eq {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} (h : a₁ = a₂) (h₁ : ∃ b, P a₁ b) (h₂ : ∃ b, P a₂ b) :
    Classical.choose h₁ = Classical.choose h₂ := by
  subst h; rfl

lemma largeBandQTilde_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {β : Fin core.D.numBands} (hLarge : (core.D.bands β).isLarge = true)
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) (ℓ : Fin 2) :
    largeBandQTilde hAsub q_in r₁ β hLarge ℓ = largeBandQTilde hAsub q_in r₂ β hLarge ℓ :=
  choose_eq_of_arg_eq (P := fun (cAct : (α : Fin core.numActSlots) → Fin (2 ^ core.largeCtrlJ β ℓ α) → Fin core.data.k → ℝ)
      (Q : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ))) =>
      ∀ (j : Fin inp.n_v) (x : ℝ), 0 ≤ x → x ≤ 1 →
        Q.eval j x = q_in.eval j x +
          ∑ α : Fin core.numActSlots, ∑ b : Fin core.data.k,
            (core.largeSplit β hLarge).R' ℓ j b * hatCtrlScalar (core.largeCtrlJ β ℓ α) (fun m => cAct α m b) x)
    (congrFun (largeCtrlC_eq_of_bandEntryEq hLarge heq) ℓ) _ _

lemma smallBandQTilde_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    smallBandQTilde hAsub q_in r₁ β = smallBandQTilde hAsub q_in r₂ β :=
  choose_eq_of_arg_eq (P := fun (cAct : (α : Fin core.numActSlots) → Fin (2 ^ core.smallCtrlJ β α) → Fin core.data.k → ℝ)
      (Q : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ))) =>
      ∀ (j : Fin inp.n_v) (x : ℝ), 0 ≤ x → x ≤ 1 →
        Q.eval j x = q_in.eval j x +
          ∑ α : Fin core.numActSlots, ∑ b : Fin core.data.k,
            core.smallBandR β j b * hatCtrlScalar (core.smallCtrlJ β α) (fun m => cAct α m b) x)
    (smallCtrlC_eq_of_bandEntryEq heq) _ _

lemma bandProf_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) (x : ℝ) :
    bandProf hAsub q_in r₁ j x = bandProf hAsub q_in r₂ j x := by
  by_cases hL : (core.D.bands β).isLarge = true
  · rw [bandProf_large_eq hAsub q_in r₁ β hL hj x, bandProf_large_eq hAsub q_in r₂ β hL hj x,
      largeBandQTilde_eq_of_bandEntryEq hAsub q_in hL heq 0,
      largeBandQTilde_eq_of_bandEntryEq hAsub q_in hL heq 1]
  · have hS : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
    rw [bandProf_small_eq hAsub q_in r₁ β hS hj x, bandProf_small_eq hAsub q_in r₂ β hS hj x,
      smallBandQTilde_eq_of_bandEntryEq hAsub q_in heq]

lemma smallClipTF_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands} (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    smallClipTF hAsub q_in ha r₁ β hSmall hBig = smallClipTF hAsub q_in ha r₂ β hSmall hBig := by
  let S := core.smallSetup β hSmall hBig
  let F : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) → Fin inp.n_v → ℝ := fun Q =>
    Classical.choose (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
      S.eBand S.heBand_img S.childData0 Q (core.isSlowBand β) a_aux ha).2.2
  exact congrArg F (smallBandQTilde_eq_of_bandEntryEq hAsub q_in heq)

lemma smallClipQPrime_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands} (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    smallClipQPrime hAsub q_in ha r₁ β hSmall hBig = smallClipQPrime hAsub q_in ha r₂ β hSmall hBig := by
  let S := core.smallSetup β hSmall hBig
  let F : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) →
      ProfilePackage S.retIdx.card ((bandD (∑ i ∈ (core.D.bands β).groups, core.data.r i)) ^ (-100 : ℝ)) := fun Q =>
    cast (congrArg (fun Fset : Finset (Fin (core.bandCols β).card) =>
        ProfilePackage Fset.card ((bandD (∑ i ∈ (core.D.bands β).groups, core.data.r i)) ^ (-100 : ℝ))) S.hret_eq)
      (Classical.choose (Classical.choose_spec
        (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
          S.eBand S.heBand_img S.childData0 Q (core.isSlowBand β) a_aux ha).2.2))
  exact congrArg F (smallBandQTilde_eq_of_bandEntryEq hAsub q_in heq)

lemma directBandQ_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    directBandQ hAsub q_in r₁ β = directBandQ hAsub q_in r₂ β := by
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  have hM_ge : (10 : ℝ) ^ (9 : ℕ) ≤ (bandM inp.q) ^ (200 : ℝ) := by
    have h1 : (10 : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ bandM inp.q :=
      (bandT_ge_two_pow_100 inp.hq).trans (by simpa using (eq_hierarchy inp.hq).2.1 1 (by norm_num) (by norm_num))
    exact h1.trans (h2.trans ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (bandM_gt_one inp.hq).le (by norm_num))))
  have hle : (bandM inp.q) ^ (-200 : ℝ) ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      Real.rpow_neg bandM_pos.le]
    exact inv_anti₀ (by positivity) hM_ge
  let F : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) → ProfilePackage (core.bandCols β).card ((10 : ℝ) ^ (-9 : ℤ)) := fun Q =>
    let P := Q.restrict eB
    { z := P.z, γ := P.γ, m_l := P.m_l, c_l := P.c_l,
      hz := P.hz, hγ0 := P.hγ0, hγ1 := P.hγ1, hm_ge := P.hm_ge, hc_nn := P.hc_nn,
      hγ_bound := P.hγ_bound, hc_sum := P.hc_sum, hc_le := P.hc_le.trans hle }
  exact congrArg F (smallBandQTilde_eq_of_bandEntryEq hAsub q_in heq)

lemma directBandMarks_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    directBandMarks hAsub q_in ha r₁ β = directBandMarks hAsub q_in ha r₂ β := by
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  let F : ProfilePackage (core.bandCols β).card ((10 : ℝ) ^ (-9 : ℤ)) → Fin (core.bandCols β).card → ℝ := fun Q =>
    Classical.choose (direct_band_assign (core.bandCols_card_pos β) core.Ehat
      (K := augSubspace inp.K (coordSubspace (bandSuppE core.D β)))
      (H := augSubspace inp.K (coordSubspace (bandSuppA core.D β)))
      (augSubspace_mono le_rfl (coordSubspace_mono (by
        have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1)))
      (fun u => core.vHat (eB u))
      (fun u => core.vHat_mem_bandHa β (Finset.orderEmbOfFin_mem (core.bandCols β) rfl u))
      (fun u => core.vHat_norm_le_two (eB u))
      Q (fun u => core.isSlowBand β (eB u))
      (fun p u => packBandAux core a_aux p (eB u))
      (fun p u => packBandAux_abs_le_one core ha p (eB u)))
  exact congrArg F (directBandQ_eq_of_bandEntryEq hAsub q_in heq)

lemma directBandLift_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    directBandLift hAsub q_in ha r₁ β = directBandLift hAsub q_in ha r₂ β := by
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  let F : ProfilePackage (core.bandCols β).card ((10 : ℝ) ^ (-9 : ℤ)) → ℝ → Fin (inp.m + core.data.k) → ℝ := fun Q =>
    Classical.choose (Classical.choose_spec (direct_band_assign (core.bandCols_card_pos β) core.Ehat
      (K := augSubspace inp.K (coordSubspace (bandSuppE core.D β)))
      (H := augSubspace inp.K (coordSubspace (bandSuppA core.D β)))
      (augSubspace_mono le_rfl (coordSubspace_mono (by
        have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1)))
      (fun u => core.vHat (eB u))
      (fun u => core.vHat_mem_bandHa β (Finset.orderEmbOfFin_mem (core.bandCols β) rfl u))
      (fun u => core.vHat_norm_le_two (eB u))
      Q (fun u => core.isSlowBand β (eB u))
      (fun p u => packBandAux core a_aux p (eB u))
      (fun p u => packBandAux_abs_le_one core ha p (eB u))))
  exact congrArg F (directBandQ_eq_of_bandEntryEq hAsub q_in heq)

lemma bandU0_eq_of_bandEntryEq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂) :
    bandU0 hAsub q_in ha r₁ β = bandU0 hAsub q_in ha r₂ β := by
  classical
  let F : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) → ℝ → Fin (inp.m + core.data.k) → ℝ := fun Q x =>
    if hL : (core.D.bands β).isLarge = true then 0
    else
      have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
        if hx : 0 ≤ x ∧ x ≤ 1 then
          let S := core.smallSetup β hSmall hBig
          let hspec := Classical.choose_spec (Classical.choose_spec
            (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
              S.eBand S.heBand_img S.childData0 Q (core.isSlowBand β) a_aux ha).2.2)
          let cClip := Classical.choose (hspec.2.2.2.2.2 x hx.1 hx.2)
          ∑ j ∈ smallClipSet core β hSmall hBig, cClip j • core.vHat j
        else 0
      else 0
  exact congrArg F (smallBandQTilde_eq_of_bandEntryEq hAsub q_in heq)

lemma prelimMarks_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1) (j : Fin inp.n_v) :
    prelimMarks hAsub q_in ha r₁ β j = prelimMarks hAsub q_in ha r₂ β j := by
  classical
  unfold prelimMarks
  by_cases hj : j ∈ core.bandCols β
  · rw [dite_eq_left hj, dite_eq_left hj]
    by_cases hL : (core.D.bands β).isLarge = true
    · rw [dite_eq_left hL, dite_eq_left hL]
      unfold NodeReply.largePrelimOf
      simp_rw [hbody]
    · rw [dite_eq_right hL, dite_eq_right hL]
      have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
      · rw [dite_eq_left hBig, dite_eq_left hBig]
        by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
        · rw [dite_eq_left hRet, dite_eq_left hRet]
          let S := core.smallSetup β hSmall hBig
          let eRet : Fin S.retIdx.card ↪ Fin (core.bandCols β).card := (S.retIdx.orderEmbOfFin rfl).toEmbedding
          by_cases hu : ∃ u : Fin S.retIdx.card, S.eBand (eRet u) = j
          · rw [dite_eq_left hu, dite_eq_left hu]
            unfold NodeReply.childOf; simp_rw [hbody]
          · rw [dite_eq_right hu, dite_eq_right hu]
            exact congrFun (smallClipTF_eq_of_bandEntryEq hAsub q_in ha hSmall hBig heq) j
        · rw [dite_eq_right hRet, dite_eq_right hRet]
          exact congrFun (smallClipTF_eq_of_bandEntryEq hAsub q_in ha hSmall hBig heq) j
      · rw [dite_eq_right hBig, dite_eq_right hBig]
        exact congrFun (directBandMarks_eq_of_bandEntryEq hAsub q_in ha heq) _
  · rw [dite_eq_right hj, dite_eq_right hj]

lemma bandEta0_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1) :
    bandEta0 hAsub q_in ha r₁ β = bandEta0 hAsub q_in ha r₂ β := by
  funext x b
  unfold bandEta0
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [prelimMarks_eq_of_band_eq hAsub q_in ha heq hbody j,
    bandProf_eq_of_bandEntryEq hAsub q_in heq hj x]

lemma bandTermW_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1) :
    bandTermW hAsub q_in ha r₁ β = bandTermW hAsub q_in ha r₂ β := by
  classical
  funext x
  unfold bandTermW
  by_cases hL : (core.D.bands β).isLarge = true
  · rw [dite_eq_left hL, dite_eq_left hL, bandEta0_eq_of_band_eq hAsub q_in ha heq hbody]
  · rw [dite_eq_right hL, dite_eq_right hL]
    have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
    by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
    · rw [dite_eq_left hBig, dite_eq_left hBig]
      by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
      · simp only [hRet, ↓reduceDIte]
        congr 1; funext u
        unfold NodeReply.childOf
        rw [hbody, smallClipQPrime_eq_of_bandEntryEq hAsub q_in ha hSmall hBig heq]
      · simp only [hRet, ↓reduceDIte]
    · rw [dite_eq_right hBig, dite_eq_right hBig]
      exact congrFun (directBandLift_eq_of_bandEntryEq hAsub q_in ha heq) x

lemma bandY_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1) :
    bandY hAsub q_in ha r₁ β = bandY hAsub q_in ha r₂ β := by
  funext x
  unfold bandY
  rw [bandEta0_eq_of_band_eq hAsub q_in ha heq hbody,
    bandTermW_eq_of_band_eq hAsub q_in ha heq hbody,
    bandU0_eq_of_bandEntryEq hAsub q_in ha heq]

private lemma nodeReply_fin_eq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {r₁ r₂ : NodeReply A (.mk core children)}
    {β₁ β₂ : Fin core.D.numBands} (hβ : β₁ = β₂)
    (hfin : (r₁ β₂).2.2.2 = (r₂ β₂).2.2.2)
    (j : Fin inp.n_v) (hj : j ∈ core.bandCols β₁) :
    ((r₁ β₁).2.2.2 ⟨j, hj⟩ : ℝ) = ((r₂ β₁).2.2.2 ⟨j, hj⟩ : ℝ) := by
  subst hβ; exact congrArg Subtype.val (congrFun hfin ⟨j, hj⟩)

lemma marks_eq_on_band {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (hfin : (r₁ β).2.2.2 = (r₂ β).2.2.2)
    {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) :
    r₁.marks j = r₂.marks j :=
  nodeReply_fin_eq ((core.mem_bandCols_iff β j).mp hj) hfin j _

lemma bandEta_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hfin : (r₁ β).2.2.2 = (r₂ β).2.2.2) :
    bandEta hAsub q_in r₁ β = bandEta hAsub q_in r₂ β := by
  funext x b
  unfold bandEta
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [marks_eq_on_band hfin hj, bandProf_eq_of_bandEntryEq hAsub q_in heq hj x]

lemma bandR_eq_of_band_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    {β : Fin core.D.numBands}
    {r₁ r₂ : NodeReply A (.mk core children)} (heq : BandEntryEq β r₁ r₂)
    (hbody : (r₁ β).2.2.1 = (r₂ β).2.2.1) (hfin : (r₁ β).2.2.2 = (r₂ β).2.2.2) :
    bandR hAsub q_in ha r₁ β = bandR hAsub q_in ha r₂ β := by
  funext x
  unfold bandR
  rw [bandEta_eq_of_band_eq hAsub q_in heq hfin, bandEta0_eq_of_band_eq hAsub q_in ha heq hbody]

/-! ### Part 2: Analytic & Geometric Band Helpers -/

/-- Seminorm bound for `augJoin 0 z` in `core.Ehat`: `≤ (bandT inp.q) * l2Norm z`! -/
lemma extSeminorm_augJoin_zero_le {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (z : Fin core.data.k → ℝ) :
    extSeminorm core.Ehat (augJoin 0 z) ≤ bandT inp.q * l2Norm z := by
  have hq2 := q_pos_of_largeBandDim inp.hq
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by exact_mod_cast (by omega : 0 < inp.q)
  have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hw_le1 : bandAugWPen inp.q ≤ 1 := by
    unfold bandAugWPen
    have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by linarith only [hq_big]
    have hT1 : (1 : ℝ) ≤ bandT inp.q := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans (bandT_ge_two_pow_100 inp.hq)
    have h1 : (inp.q : ℝ) ^ (-4 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hq1 (by omega)
    have h2 : (bandT inp.q) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hT1 (by omega)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith only [h1])
  have hS_sem : extSeminorm inp.E (core.S (core.Ymat.mulVec z)) ≤
      4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z := by
    have h1 : extSeminorm inp.E (core.S (core.Ymat.mulVec z)) ≤
        extStarNorm inp.E (core.S (core.Ymat.mulVec z)) := le_max_right _ _
    have h2 := core.hS_norm (core.Ymat.mulVec z)
    have h3 := core.hY_op z
    have hz_nn := l2Norm_nonneg z
    have hrt : Real.sqrt (inp.q : ℝ) ≤ (inp.q : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
    calc extSeminorm inp.E (core.S (core.Ymat.mulVec z))
        ≤ 2 * Real.sqrt (inp.q : ℝ) * l2Norm (core.Ymat.mulVec z) := h1.trans h2
      _ ≤ 2 * (inp.q : ℝ) * (2 * (inp.q : ℝ) * l2Norm z) := by
          have := l2Norm_nonneg (core.Ymat.mulVec z); gcongr
      _ = 4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z := by ring
  have hquad : dotProduct (augJoin 0 z) (core.Ehat.Λ.mulVec (augJoin 0 z)) ≤
      (4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z + l2Norm z) ^ 2 := by
    rw [core.hEhat_eq, augExtSpace_quad]
    have hphi : augPhi core.S core.Ymat (augJoin 0 z) = core.S (core.Ymat.mulVec z) := by
      rw [augPhi_augJoin, zero_add]
    have hright : augRight (augJoin (0 : Fin inp.m → ℝ) z) = z := augRight_augJoin 0 z
    rw [hphi, hright]
    have hE_sq : dotProduct (core.S (core.Ymat.mulVec z)) (inp.E.Λ.mulVec (core.S (core.Ymat.mulVec z))) =
        (extSeminorm inp.E (core.S (core.Ymat.mulVec z))) ^ 2 := by
      unfold extSeminorm
      rw [Real.sq_sqrt]
      simpa only [star_trivial] using inp.E.hΛ.dotProduct_mulVec_nonneg _
    have hE_le : (extSeminorm inp.E (core.S (core.Ymat.mulVec z))) ^ 2 ≤
        (4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z) ^ 2 :=
      pow_le_pow_left₀ ((extSeminorm_props inp.E).1 _) hS_sem 2
    have hz_sq : l2NormSq z = (l2Norm z) ^ 2 := (Real.sq_sqrt (l2NormSq_nonneg z)).symm
    have hw_z : bandAugWPen inp.q * l2NormSq z ≤ (l2Norm z) ^ 2 := by
      rw [hz_sq]; exact mul_le_of_le_one_left (sq_nonneg _) hw_le1
    have hcross : 0 ≤ 2 * (4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z) * l2Norm z := by
      have := l2Norm_nonneg z; positivity
    rw [hE_sq]; nlinarith only [hE_le, hw_z, hcross]
  have h4q_T : 4 * (inp.q : ℝ) ^ (2 : ℕ) + 1 ≤ bandT inp.q := by
    have h1 : 4 * (inp.q : ℝ) ^ (2 : ℕ) + 1 ≤ (inp.q : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith only [hq_big]
    exact h1.trans ((eq_hierarchy inp.hq).1 3 (by norm_num) (by norm_num))
  have hsqrt := Real.sqrt_le_sqrt hquad
  rw [Real.sqrt_sq (by have := l2Norm_nonneg z; positivity)] at hsqrt
  exact hsqrt.trans (by
    have := l2Norm_nonneg z
    calc 4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z + l2Norm z
        = (4 * (inp.q : ℝ) ^ (2 : ℕ) + 1) * l2Norm z := by ring
      _ ≤ bandT inp.q * l2Norm z := mul_le_mul_of_nonneg_right h4q_T this)

/-- For any coefficients `c` on `S ⊆ Fin inp.n_v`, `∑ j ∈ S, c j • core.vHat j` agrees with
`augJoin 0 (fun b => ∑ j ∈ S, c j * core.data.Z b j)` modulo `augSubspace inp.K ⊥`! -/
lemma band_vHat_diff_mem_augK {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (S : Finset (Fin inp.n_v)) (c : Fin inp.n_v → ℝ) :
    (∑ j ∈ S, c j • core.vHat j) -
      augJoin 0 (fun b : Fin core.data.k => ∑ j ∈ S, c j * core.data.Z b j) ∈
      augSubspace inp.K (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) := by
  have hdiff_eq : (∑ j ∈ S, c j • core.vHat j) -
      augJoin 0 (fun b : Fin core.data.k => ∑ j ∈ S, c j * core.data.Z b j) =
      augJoin (∑ j ∈ S, c j • (inp.cols j - core.S (core.coord (inp.cols j)))) 0 := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, core.hvHat_eq,
        augJoin, Fin.addCases_left, Pi.zero_apply, sub_zero]
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, core.hvHat_eq,
        augJoin, Fin.addCases_right, Pi.zero_apply, sub_self]
  rw [hdiff_eq]
  refine augJoin_mem_augSubspace.mpr ⟨?_, Submodule.zero_mem _⟩
  refine Submodule.sum_mem inp.K fun j _ => Submodule.smul_mem inp.K (c j) ?_
  have h := inp.K.neg_mem (core.hS_mod _ (inp.hcols_H j))
  rwa [neg_sub] at h

/-- Card bound for any subset `S` of columns whose group bin is strictly less than `B : ℤ`: `≤ 4 * M^B`! -/
lemma card_bin_lt_subset_le {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (B : ℤ) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, (bandBin q (data.nPre (data.groupOf j)) : ℤ) < B) :
    (S.card : ℝ) ≤ 4 * (bandM q) ^ (B : ℝ) := by
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hB : B ≤ 0
  · have hemp : S = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := hS j hj; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · push Not at hB
    let k : ℕ := B.toNat
    have hk_eq : (k : ℤ) = B := Int.toNat_of_nonneg hB.le
    let N : ℕ := (2 ^ ((bandL q) ^ 8)) ^ k
    have hN_real : (N : ℝ) = (bandM q) ^ (B : ℝ) := by
      unfold bandM
      rw [← hk_eq, Int.cast_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; rw [← Real.rpow_natCast]; norm_num
    have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin n => data.nPre (data.groupOf j) ≤ N) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : (bandBin q (data.nPre (data.groupOf j)) : ℤ) < (k : ℤ) := hk_eq.symm ▸ hS j hj
      have hle_k : bandBin q (data.nPre (data.groupOf j)) + 1 ≤ k := by omega
      have hM_gt1 : 1 < bandM q := by
        unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
      have h1 := (bandBin_bounds hq (data.nPre_pos (data.groupOf j))).2
      have h2 : (bandM q) ^ ((bandBin q (data.nPre (data.groupOf j)) + 1 : ℕ) : ℝ) ≤ (bandM q) ^ (B : ℝ) := by
        rw [← hk_eq, Int.cast_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast hle_k)
      have h3 : (data.nPre (data.groupOf j) : ℝ) < (N : ℝ) := hN_real ▸ (h1.trans_le h2)
      exact Nat.le_of_lt (by exact_mod_cast h3)
    have hcard_le : (S.card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin n => data.nPre (data.groupOf j) ≤ N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    have hfib : (Finset.univ.filter fun j : Fin n => data.nPre (data.groupOf j) ≤ N).card =
        ∑ i ∈ Finset.univ.filter (fun i : Fin data.m => data.nPre i ≤ N), data.grpCard i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := data.groupOf)
        (t := Finset.univ.filter fun i : Fin data.m => data.nPre i ≤ N)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [data.grpCard_eq i]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hi).2, h⟩⟩
    calc (S.card : ℝ)
        ≤ ((Finset.univ.filter fun j : Fin n => data.nPre (data.groupOf j) ≤ N).card : ℝ) := hcard_le
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin data.m => data.nPre i ≤ N), (data.grpCard i : ℝ) := by
          rw [hfib, Nat.cast_sum]
      _ ≤ 4 * (N : ℝ) := data.sum_card_le_four N
      _ = 4 * (bandM q) ^ (B : ℝ) := by rw [hN_real]

/-- For every earlier band `β' < β`, `n_{β'} ≤ 8 * n_β`! -/
lemma bandCols_card_ratio_of_lt {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β' β : Fin core.D.numBands} (hlt : β'.1 < β.1) :
    ((core.bandCols β').card : ℝ) ≤ 8 * ((core.bandCols β).card : ℝ) := by
  have hM_gt1 : 1 < bandM inp.q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
  have h1 : ((core.bandCols β').card : ℝ) ≤ 4 * (bandM inp.q) ^ ((core.D.bands β).winStart : ℝ) := by
    refine card_bin_lt_subset_le inp.hq core.data (core.D.bands β).winStart (core.bandCols β') fun j hj => ?_
    have hlt1 : β'.1 + 1 < core.D.numBands := by have := β.2; omega
    have hnxt : (core.D.bands β').nextStart = some (core.D.bands ⟨β'.1 + 1, hlt1⟩).winStart := by
      rw [core.D.nextStart_eq β', dite_eq_left hlt1]
    have hbin := core.D.bin_lt_next β' _ hnxt _ (Finset.mem_filter.mp hj).2
    have hmono := bandWinStart_mono core.D (β₁ := ⟨β'.1 + 1, hlt1⟩) (β₂ := β) (by dsimp only; omega)
    omega
  obtain ⟨i₀, hi₀⟩ := (core.D.bands β).groups_nonempty
  have hsub : (Finset.univ.filter fun j : Fin inp.n_v => core.data.groupOf j = i₀) ⊆ core.bandCols β := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2 ▸ hi₀⟩
  have hcard_ge : (core.data.grpCard i₀ : ℝ) ≤ ((core.bandCols β).card : ℝ) := by
    rw [core.data.grpCard_eq i₀]; exact_mod_cast Finset.card_le_card hsub
  have hnpre_ge : (bandM inp.q) ^ ((core.D.bands β).winStart : ℝ) ≤ (core.data.nPre i₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast core.D.bin_ge_start β i₀ hi₀)).trans
      (bandBin_bounds inp.hq (core.data.nPre_pos i₀)).1
  have h2 := (core.data.nPre_card_bounds i₀).1
  linarith only [h1, hcard_ge, hnpre_ge, h2]

/-- Earlier-band crowding density hypothesis (`hearlier_dens` of `band_fill_and_perturb`):
if every earlier band `β' < β` satisfies `≤ C_prelim_crowd + 1` marks in intervals of length
`T^{-20} / (2 n_{β'})`, then all earlier marks satisfy `≤ C_earlier_dens * (q + 1)` in intervals
`|y - u| ≤ 2 T^{-21} / n_β`! -/
lemma band_earlier_marks_density {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (marks : Fin inp.n_v → ℝ)
    (hprev_crowd : ∀ β' : Fin core.D.numBands, β'.1 < β.1 → ∀ u : ℝ,
      (((core.bandCols β').filter fun j =>
          u ≤ marks j ∧ marks j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β').card : ℝ))).card : ℝ) ≤
        C_prelim_crowd + 1) :
    let earlierMarks : Finset ℝ :=
      (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).biUnion
        fun β' => (core.bandCols β').image marks
    ∀ u : ℝ,
      ((earlierMarks.filter fun y =>
          |y - u| ≤ 2 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ)).card : ℝ) ≤
        C_earlier_dens * ((inp.q : ℝ) + 1) := by
  classical
  intro earlierMarks u
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT inp.q := bandT_ge_two_pow_100 inp.hq
  have hnb_pos : (0 : ℝ) < ((core.bandCols β).card : ℝ) := by exact_mod_cast core.bandCols_card_pos β
  set rβ : ℝ := 2 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ)
  have hcard_le : (earlierMarks.filter fun y => |y - u| ≤ rβ).card ≤
      ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
        ((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).card := by
    have hsub : earlierMarks.filter (fun y => |y - u| ≤ rβ) ⊆
        (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).biUnion
          fun β' => ((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).image marks := by
      intro y hy
      obtain ⟨hymem, hyabs⟩ := Finset.mem_filter.mp hy
      obtain ⟨β', hβ', hyim⟩ := Finset.mem_biUnion.mp hymem
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyim
      refine Finset.mem_biUnion.mpr ⟨β', hβ', Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩⟩
      have habs := abs_le.mp hyabs
      exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
    calc (earlierMarks.filter fun y => |y - u| ≤ rβ).card
        ≤ ((Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).biUnion
            fun β' => ((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).image marks).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
            (((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).image marks).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
            ((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hper : ∀ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
      (((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).card : ℝ) ≤
        C_prelim_crowd + 1 := fun β' hβ' => by
    have hlt := (Finset.mem_filter.mp hβ').2
    have hnb'_pos : (0 : ℝ) < ((core.bandCols β').card : ℝ) := by exact_mod_cast core.bandCols_card_pos β'
    have hrat := bandCols_card_ratio_of_lt core hlt
    have hwidth : 2 * rβ ≤ (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β').card : ℝ)) := by
      dsimp only [rβ]
      have hT64 : (64 : ℝ) ≤ bandT inp.q := by linarith only [hT_big, show (64 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
      have hTpow : (bandT inp.q) ^ (-21 : ℝ) * bandT inp.q = (bandT inp.q) ^ (-20 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (bandT inp.q)]
        rw [← Real.rpow_add hT_pos]; norm_num
      rw [show 2 * (2 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ)) =
        4 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ) by ring,
        div_le_div_iff₀ hnb_pos (by positivity)]
      calc 4 * (bandT inp.q) ^ (-21 : ℝ) * (2 * ((core.bandCols β').card : ℝ))
          ≤ 4 * (bandT inp.q) ^ (-21 : ℝ) * (2 * (8 * ((core.bandCols β).card : ℝ))) := by gcongr
        _ = (64 : ℝ) * (bandT inp.q) ^ (-21 : ℝ) * ((core.bandCols β).card : ℝ) := by ring
        _ ≤ bandT inp.q * (bandT inp.q) ^ (-21 : ℝ) * ((core.bandCols β).card : ℝ) := by gcongr
        _ = (bandT inp.q) ^ (-20 : ℝ) * ((core.bandCols β).card : ℝ) := by rw [mul_comm (bandT inp.q), hTpow]
    have hsub : (core.bandCols β').filter (fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ) ⊆
        (core.bandCols β').filter (fun j => u - rβ ≤ marks j ∧
          marks j ≤ (u - rβ) + (bandT inp.q) ^ (-20 : ℝ) / (2 * ((core.bandCols β').card : ℝ))) := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨h1, h2, by linarith only [h3, hwidth]⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hprev_crowd β' hlt (u - rβ))
  have hnb_6 : ((Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).card : ℝ) ≤ 6 * ((inp.q : ℝ) + 1) := by
    have h1 : (Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).card ≤ core.D.numBands :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    have h2 : (core.D.numBands : ℝ) ≤ 16 * (1 + (inp.q : ℝ) / (bandB inp.q : ℝ)) := core.D.numBands_le
    have hB_ge : (16 : ℝ) ≤ (bandB inp.q : ℝ) := by
      have hL := bandL_ge_two_pow_30 inp.hq
      unfold bandB
      have h16 : (16 : ℝ) ≤ (bandL inp.q : ℝ) := by
        exact_mod_cast ((by decide : 16 ≤ 2 ^ 30).trans hL)
      have hB1 : (bandL inp.q : ℝ) ≤ ((bandL inp.q : ℝ)) ^ (4000 : ℕ) :=
        le_self_pow₀ (by linarith only [h16]) (Nat.succ_ne_zero _)
      rw [Nat.cast_pow]; exact h16.trans hB1
    have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 0 < inp.q)
    have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
    have hdiv : (inp.q : ℝ) / (bandB inp.q : ℝ) ≤ (inp.q : ℝ) / 16 :=
      div_le_div_of_nonneg_left hq_pos.le (by norm_num) hB_ge
    calc ((Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).card : ℝ)
        ≤ (core.D.numBands : ℝ) := by exact_mod_cast h1
      _ ≤ 16 * (1 + (inp.q : ℝ) / (bandB inp.q : ℝ)) := h2
      _ ≤ 16 * (1 + (inp.q : ℝ) / 16) := by gcongr
      _ = 16 + (inp.q : ℝ) := by ring
      _ ≤ 6 * ((inp.q : ℝ) + 1) := by linarith only [hq_big]
  calc ((earlierMarks.filter fun y => |y - u| ≤ rβ).card : ℝ)
      ≤ ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
          (((core.bandCols β').filter fun j => u - rβ ≤ marks j ∧ marks j ≤ u + rβ).card : ℝ) :=
        (Nat.cast_le.mpr hcard_le).trans_eq (Nat.cast_sum _ _)
    _ ≤ ∑ _β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1), (C_prelim_crowd + 1) :=
        Finset.sum_le_sum hper
    _ = ((Finset.univ.filter fun β' : Fin core.D.numBands => β'.1 < β.1).card : ℝ) * (C_prelim_crowd + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * ((inp.q : ℝ) + 1)) * (C_prelim_crowd + 1) :=
        mul_le_mul_of_nonneg_right hnb_6 (by unfold C_prelim_crowd; norm_num)
    _ = C_earlier_dens * ((inp.q : ℝ) + 1) := by unfold C_earlier_dens; ring

/-- Slow-column count bound on any band `β` (for `h_e = bandMeshH q e` when nonfinal, or any `h_e > 0` when final). -/
lemma band_slow_count_small {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) :
    let h_e : ℝ := match (core.D.bands β).nextStart with
      | some e => (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))
      | none => 1
    (((core.bandCols β).filter fun j => core.isSlowBand β j = true).card : ℝ) * h_e ≤
      4 * (bandM inp.q) ^ (-200 : ℝ) := by
  have hM_pos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
  cases hnxt : (core.D.bands β).nextStart with
  | none =>
      dsimp only
      have hemp : (core.bandCols β).filter (fun j => core.isSlowBand β j = true) = ∅ := by
        ext j; simp [core.hisSlow_def β j, hnxt]
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  | some e =>
      dsimp only
      have hcard : (((core.bandCols β).filter fun j => core.isSlowBand β j = true).card : ℝ) ≤
          4 * (bandM inp.q) ^ ((e - 1200 : ℤ) : ℝ) := by
        refine card_bin_lt_subset_le inp.hq core.data (e - 1200) _ fun j hj => ?_
        have hs := (Finset.mem_filter.mp hj).2
        rw [core.hisSlow_def β j, hnxt, decide_eq_true_eq] at hs
        exact hs
      have hhe : (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ)) ≤ (bandM inp.q) ^ (1000 - (e : ℝ)) := by
        rw [← bandMeshH_eq_dyadic]; exact min_le_right _ _
      calc (((core.bandCols β).filter fun j => core.isSlowBand β j = true).card : ℝ) *
            (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))
          ≤ (4 * (bandM inp.q) ^ ((e - 1200 : ℤ) : ℝ)) * (bandM inp.q) ^ (1000 - (e : ℝ)) := by gcongr
        _ = 4 * ((bandM inp.q) ^ ((e : ℝ) - 1200) * (bandM inp.q) ^ (1000 - (e : ℝ))) := by push_cast; ring
        _ = 4 * (bandM inp.q) ^ (-200 : ℝ) := by
            rw [← Real.rpow_add hM_pos]; congr 2; ring

/-- Corridor rank bounds for `band_fill_and_perturb`: `finrank ≤ 2 q` and `2 * finrank ≤ (classB l)^6 * d`! -/
lemma band_corridor_rank_budget {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) :
    let H_g := augSubspace inp.K (coordSubspace (bandSuppG core.D β))
    let H_f := augSubspace inp.K (coordSubspace (bandSuppF core.D β))
    Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * inp.q ∧
    2 * (Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℝ) ≤ (classB core.l) ^ 6 * (d : ℝ) := by
  intro H_g H_f
  have hle2q : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * inp.q := by
    have hinc := bandSupp_inclusions inp.hq core.D β
    rw [augSubspace_coord_quot_finrank inp.K (hinc.1.trans hinc.2.1)]
    calc (bandSuppF core.D β \ bandSuppG core.D β).card
        ≤ (Finset.univ : Finset (Fin core.data.k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = core.data.k := by simp
      _ ≤ 2 * inp.q := core.hk_le
  refine ⟨hle2q, ?_⟩
  cases hnxt : (core.D.bands β).nextStart with
  | none =>
      have h0 : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) = 0 := by
        have hinc := bandSupp_inclusions inp.hq core.D β
        rw [augSubspace_coord_quot_finrank inp.K (hinc.1.trans hinc.2.1)]
        unfold bandSuppF bandSuppG; rw [hnxt]; simp
      rw [h0, Nat.cast_zero, mul_zero]; positivity
  | some e =>
      have hfin := band_corridor_rank_eq inp.hq inp.K core.D β hnxt
      have hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin core.data.m =>
            e - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
            (bandBin inp.q (core.data.nPre i) : ℤ) < e + 1200), (core.data.r i : ℝ)) ≤
          4800 * (inp.q : ℝ) / (bandW inp.q : ℝ) := by
        have h1 := core.D.boundaryRank_le
        have hmem : β ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => (core.D.bands β').nextStart.isSome) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hnxt]; rfl⟩
        have hsingle := Finset.single_le_sum
          (f := fun β' : Fin core.D.numBands =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin core.data.m =>
              ∃ e', (core.D.bands β').nextStart = some e' ∧ e' - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
                (bandBin inp.q (core.data.nPre i) : ℤ) < e' + 1200), (core.data.r i : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hmem
        have hfilt : (Finset.univ.filter fun i : Fin core.data.m =>
              ∃ e', (core.D.bands β).nextStart = some e' ∧ e' - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
                (bandBin inp.q (core.data.nPre i) : ℤ) < e' + 1200) =
            Finset.univ.filter (fun i : Fin core.data.m =>
              e - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
              (bandBin inp.q (core.data.nPre i) : ℤ) < e + 1200) := by
          ext i; simp [hnxt]
        rw [hfilt] at hsingle
        exact hsingle.trans h1
      have hW_ge : ((1 + core.l : ℕ) : ℝ) ^ (256 : ℕ) ≤ (bandW inp.q : ℝ) := by
        have hL_ge : 1 + core.l ≤ bandL inp.q := by
          have hpow : 2 ^ (core.l + 1) ≤ 2 ^ (bandL inp.q) := by
            have h1 : 2 ^ (core.l + 1) ≤ 2 * inp.q := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 core.hl_lo
            have h2 : 2 * inp.q ≤ 2 ^ (bandL inp.q) := Nat.le_pow_clog (by decide) (2 * inp.q)
            exact h1.trans h2
          have hle : core.l + 1 ≤ bandL inp.q := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
          omega
        unfold bandW
        exact_mod_cast Nat.pow_le_pow_left hL_ge 256
      have hBud := (eq_classes_budget inp.hq inp.hqd core.hl_lo core.hl_hi).1
      have hqd_r : (inp.q : ℝ) ≤ (d : ℝ) := by exact_mod_cast inp.hqd
      have hq_nn : (0 : ℝ) ≤ (inp.q : ℝ) := Nat.cast_nonneg _
      have hW_pos : (0 : ℝ) < (bandW inp.q : ℝ) := by
        have : (0 : ℝ) < ((1 + core.l : ℕ) : ℝ) ^ (256 : ℕ) := by positivity
        linarith only [this, hW_ge]
      calc 2 * (Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℝ)
          = 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin core.data.m =>
              e - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
              (bandBin inp.q (core.data.nPre i) : ℤ) < e + 1200), (core.data.r i : ℝ) := by
            rw [hfin, Nat.cast_sum]
        _ ≤ 2 * (4800 * (inp.q : ℝ) / (bandW inp.q : ℝ)) := by gcongr
        _ = (9600 / (bandW inp.q : ℝ)) * (inp.q : ℝ) := by ring
        _ ≤ (9600 / ((1 + core.l : ℕ) : ℝ) ^ (256 : ℕ)) * (d : ℝ) := by gcongr
        _ ≤ ((1 / 2 : ℝ) * (classB core.l) ^ 6) * (d : ℝ) := by gcongr
        _ ≤ (classB core.l) ^ 6 * (d : ℝ) := by
            have : 0 ≤ (classB core.l) ^ 6 * (d : ℝ) := by positivity
            linarith only [this]

/-- Large-band period hypotheses (`hL_np` and `hL_card_p` of `large_band_realize`). -/
lemma largeBandPeriod_np_and_card {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true) :
    let split := core.largeSplit β hLarge
    (∀ ℓ, 1 ≤ largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ → ∀ j ∈ split.inList ℓ,
      (bandM inp.q) ^ (100 : ℝ) ≤
        (core.data.nPre (core.data.groupOf j) : ℝ) *
          (2 : ℝ) ^ (-(largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ))) ∧
    (∀ ℓ, ((split.inList ℓ).card : ℝ) *
        (2 : ℝ) ^ (-(largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ)) ≤
      4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 100)) := by
  intro split
  have hM_pos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM inp.q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
  have hL8_pos : (0 : ℤ) < (bandL inp.q : ℤ) ^ 8 := by have := bandL_ge_two_pow_30 inp.hq; positivity
  set a : ℤ := (core.D.bands β).winStart
  have hcard_band : ((core.bandCols β).card : ℝ) ≤ 4 * (bandM inp.q) ^ ((a + (bandW inp.q : ℤ) : ℤ) : ℝ) :=
    card_bin_lt_subset_le inp.hq core.data (a + bandW inp.q) (core.bandCols β) fun j hj =>
      core.D.large_bin_lt β hLarge _ (Finset.mem_filter.mp hj).2
  constructor
  · intro ℓ hp1 j hj
    have hj_band : j ∈ core.bandCols β := by
      have h1 : j ∈ split.inList 0 ∪ split.inList 1 := by
        fin_cases ℓ; exact Finset.mem_union_left _ hj; exact Finset.mem_union_right _ hj
      rw [split.hunion] at h1; exact h1
    fin_cases ℓ
    · change (bandM inp.q) ^ (100 : ℝ) ≤ (core.data.nPre (core.data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 0 : ℤ))
      change 0 < largeBandPeriodExp inp.q a 0 at hp1
      have ha_gt : 100 < a := by
        unfold largeBandPeriodExp at hp1; simp at hp1
        have hpos : 0 < (a - 100) * ((bandL inp.q : ℤ) ^ 8) := by omega
        nlinarith only [hpos, hL8_pos]
      have hpow : (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 0 : ℤ)) = (bandM inp.q) ^ (100 - (a : ℝ)) := by
        unfold largeBandPeriodExp bandM
        rw [ite_eq_left rfl]
        have hnn : (0 : ℤ) ≤ (a - 100) * ((bandL inp.q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_pos.le
        rw [max_eq_right hnn, Int.toNat_of_nonneg hnn, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have hnpre : (bandM inp.q) ^ (a : ℝ) ≤ (core.data.nPre (core.data.groupOf j) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast core.D.bin_ge_start β _ (Finset.mem_filter.mp hj_band).2)).trans
          (bandBin_bounds inp.hq (core.data.nPre_pos _)).1
      rw [hpow]
      calc (bandM inp.q) ^ (100 : ℝ) = (bandM inp.q) ^ (a : ℝ) * (bandM inp.q) ^ (100 - (a : ℝ)) := by
            rw [← Real.rpow_add hM_pos]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnpre (by positivity)
    · change (bandM inp.q) ^ (100 : ℝ) ≤ (core.data.nPre (core.data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 1 : ℤ))
      have hsp := split.hlist1_split j hj
      have ha_nn : 0 ≤ a := by
        have hstep := (core.D.winStart_step (prevBandIdx β) (by dsimp only [prevBandIdx]; have := β.2; omega)).2
        have hEq : (⟨(prevBandIdx β).1 + 1, by dsimp only [prevBandIdx]; have := β.2; omega⟩ : Fin core.D.numBands) = β :=
          Fin.ext (by dsimp only [prevBandIdx]; omega)
        rw [hEq] at hstep; exact hstep
      have hpow : (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 1 : ℤ)) = (bandM inp.q) ^ (-200 - (a : ℝ)) := by
        unfold largeBandPeriodExp bandM
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        have hnn : (0 : ℤ) ≤ (a + 200) * ((bandL inp.q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_pos.le
        rw [Int.toNat_of_nonneg hnn, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have hnpre : (bandM inp.q) ^ ((a : ℝ) + 1200) ≤ (core.data.nPre (core.data.groupOf j) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast hsp.2.2)).trans
          (bandBin_bounds inp.hq (core.data.nPre_pos _)).1
      rw [hpow]
      calc (bandM inp.q) ^ (100 : ℝ) ≤ (bandM inp.q) ^ (1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
        _ = (bandM inp.q) ^ ((a : ℝ) + 1200) * (bandM inp.q) ^ (-200 - (a : ℝ)) := by
            rw [← Real.rpow_add hM_pos]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnpre (by positivity)
  · intro ℓ
    have hsub : split.inList ℓ ⊆ core.bandCols β := fun j hj => by
      have h1 : j ∈ split.inList 0 ∪ split.inList 1 := by
        fin_cases ℓ; exact Finset.mem_union_left _ hj; exact Finset.mem_union_right _ hj
      rw [split.hunion] at h1; exact h1
    have hcard_le : ((split.inList ℓ).card : ℝ) ≤ 4 * (bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ)) := by
      have h1 : ((split.inList ℓ).card : ℝ) ≤ ((core.bandCols β).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      exact h1.trans (by push_cast at hcard_band; exact hcard_band)
    fin_cases ℓ
    · change ((split.inList 0).card : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 0 : ℤ)) ≤
          4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 100)
      have hpow_le : (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 0 : ℤ)) ≤ (bandM inp.q) ^ (100 - (a : ℝ)) := by
        unfold largeBandPeriodExp bandM
        rw [ite_eq_left rfl]
        by_cases ha : a ≤ 100
        · have hmax : max (0 : ℤ) ((a - 100) * ((bandL inp.q : ℤ) ^ 8)) = 0 :=
            max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8_pos.le)
          rw [hmax, Int.toNat_zero, Nat.cast_zero, neg_zero, zpow_zero, ← Real.rpow_mul (by norm_num)]
          exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_nonneg (by positivity) (by have ha_r : (a : ℝ) ≤ 100 := by exact_mod_cast ha
                                            linarith only [ha_r])))
        · push Not at ha
          have hnn : (0 : ℤ) ≤ (a - 100) * ((bandL inp.q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_pos.le
          rw [max_eq_right hnn, Int.toNat_of_nonneg hnn, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by push_cast; ring))
      have hcard0 : ((split.inList 0).card : ℝ) ≤ 4 * (bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ)) := hcard_le
      calc ((split.inList 0).card : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 0 : ℤ))
          ≤ (4 * (bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ))) * (bandM inp.q) ^ (100 - (a : ℝ)) :=
            mul_le_mul hcard0 hpow_le (by positivity) (by positivity)
        _ = 4 * ((bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ)) * (bandM inp.q) ^ (100 - (a : ℝ))) := by ring
        _ = 4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 100) := by
            rw [← Real.rpow_add hM_pos]; congr 2; ring
    · change ((split.inList 1).card : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 1 : ℤ)) ≤
          4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 100)
      by_cases hβ0 : β.1 = 0
      · rw [split.hprev0 hβ0, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
      · have ha_nn : 0 ≤ a := by
          have hstep := (core.D.winStart_step (prevBandIdx β) (by dsimp only [prevBandIdx]; have := β.2; omega)).2
          have hEq : (⟨(prevBandIdx β).1 + 1, by dsimp only [prevBandIdx]; have := β.2; omega⟩ : Fin core.D.numBands) = β :=
            Fin.ext (by dsimp only [prevBandIdx]; omega)
          rw [hEq] at hstep; exact hstep
        have hpow : (2 : ℝ) ^ (-(largeBandPeriodExp inp.q a 1 : ℤ)) = (bandM inp.q) ^ (-200 - (a : ℝ)) := by
          unfold largeBandPeriodExp bandM
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
          have hnn : (0 : ℤ) ≤ (a + 200) * ((bandL inp.q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_pos.le
          rw [Int.toNat_of_nonneg hnn, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [hpow]
        have hcard1 : ((split.inList 1).card : ℝ) ≤ 4 * (bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ)) := hcard_le
        calc ((split.inList 1).card : ℝ) * (bandM inp.q) ^ (-200 - (a : ℝ))
            ≤ (4 * (bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ))) * (bandM inp.q) ^ (-200 - (a : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard1 (by positivity)
          _ = 4 * ((bandM inp.q) ^ ((a : ℝ) + (bandW inp.q : ℝ)) * (bandM inp.q) ^ (-200 - (a : ℝ))) := by ring
          _ = 4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) - 200) := by
              rw [← Real.rpow_add hM_pos]; congr 2; ring
          _ ≤ 4 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 100) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith)) (by norm_num)

lemma NodeCore.bandEntryEffExp_le_raw {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : core.bandEntryEffExp β ≤ core.bandEntryRawExp β := by
  unfold NodeCore.bandEntryEffExp effScaleExp
  cases inp.h_star with
  | zero => exact le_rfl
  | dyadic jStar => exact min_le_right jStar _

lemma hatWeight_at_dyadicNode (j : ℕ) (k m : Fin (2 ^ j)) :
    hatWeight j (dyadicNode j k) m = if m = k then 1 else 0 := by
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hk_lt : (k.1 : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast k.2
  have hfr : Int.fract (dyadicNode j k) = dyadicNode j k :=
    Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hk_lt⟩
  have hmul : Int.fract (dyadicNode j k) * ((2 ^ j : ℕ) : ℝ) = (k.1 : ℝ) := by
    rw [hfr, dyadicNode]; push_cast; field_simp
  have hcf : cellFrac j (dyadicNode j k) = 0 := by
    unfold cellFrac; rw [hmul]; exact Int.fract_natCast k.1
  have hl : leftCellIdx j (dyadicNode j k) = k := by
    ext; dsimp only [leftCellIdx]; rw [hmul, Int.floor_natCast]; simp
  unfold hatWeight
  rw [hcf, hl, sub_zero]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk]

/-- Lift a prescribed prior family on the effective entry mesh `2^{-bandEntryEffExp β}` up to the
raw entry mesh `2^{-bandEntryRawExp β}` (identity when `eff = raw`; agrees at every coarse node
`u * 2^{raw - eff}` when `eff < raw`, and falls back to `ν₀` at strictly intermediate nodes). -/
noncomputable def liftBandPrior {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands)
    (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ)
    (ν₀ : Fin d × Bool → ℝ) (k : Fin (2 ^ core.bandEntryRawExp β)) : Fin d × Bool → ℝ :=
  let e_eff := core.bandEntryEffExp β
  let e_raw := core.bandEntryRawExp β
  let shift := 2 ^ (e_raw - e_eff)
  if k.1 % shift = 0 then
    ν_eff ⟨k.1 / shift, by
      have hle : e_eff ≤ e_raw := core.bandEntryEffExp_le_raw β
      have hpow : 2 ^ e_raw = shift * 2 ^ e_eff := by
        dsimp only [shift]; rw [← pow_add, Nat.sub_add_cancel hle]
      have hk : k.1 < shift * 2 ^ e_eff := hpow ▸ k.2
      exact (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr (by rw [mul_comm]; exact hk)⟩
  else ν₀

lemma liftBandPrior_prob {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands)
    {ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ}
    (hν_eff : ∀ u, IsProbVec (ν_eff u))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (k : Fin (2 ^ core.bandEntryRawExp β)) :
    IsProbVec (liftBandPrior core β ν_eff ν₀ k) := by
  dsimp only [liftBandPrior]
  split_ifs
  · exact hν_eff _
  · exact hν₀

/-- Whenever `core.bandEntryEffExp β = core.bandEntryRawExp β`, `liftBandPrior` is literally `ν_eff`! -/
lemma liftBandPrior_eq_of_eff_eq {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hEq : core.bandEntryEffExp β = core.bandEntryRawExp β)
    (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ)
    (ν₀ : Fin d × Bool → ℝ) (k : Fin (2 ^ core.bandEntryRawExp β)) :
    liftBandPrior core β ν_eff ν₀ k = ν_eff ⟨k.1, hEq.symm ▸ k.2⟩ := by
  unfold liftBandPrior
  have hsh : 2 ^ (core.bandEntryRawExp β - core.bandEntryEffExp β) = 1 := by rw [hEq, Nat.sub_self, pow_zero]
  simp only [hsh, Nat.mod_one, ↓reduceIte, Nat.div_one]

/-- When `inp.h_star = .dyadic jStar` with `jStar < core.bandEntryRawExp β`, `core.bandEntryEffExp β = jStar`,
`core.bandExitScale β = .dyadic jStar`, AND at EVERY coarse node `t = dyadicNode jStar u`, any
`node : Fin (2 ^ bandEntryRawExp β)` with `1/3 ≤ hatWeight (bandEntryRawExp β) t node` MUST equal
`u * 2^{raw - jStar}`, so `liftBandPrior core β ν_eff ν₀ node = ν_eff u` and `hatWeight jStar t u = 1`! -/
lemma liftBandPrior_at_coarse_node {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) {jStar : ℕ} (_hStar : inp.h_star = .dyadic jStar)
    (_hlt : jStar < core.bandEntryRawExp β)
    (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ)
    (ν₀ : Fin d × Bool → ℝ)
    (u : Fin (2 ^ core.bandEntryEffExp β))
    (node : Fin (2 ^ core.bandEntryRawExp β))
    (hw : (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryRawExp β) (dyadicNode (core.bandEntryEffExp β) u) node) :
    liftBandPrior core β ν_eff ν₀ node = ν_eff u ∧
    hatWeight (core.bandEntryEffExp β) (dyadicNode (core.bandEntryEffExp β) u) u = 1 := by
  let e_eff := core.bandEntryEffExp β
  let e_raw := core.bandEntryRawExp β
  have hle : e_eff ≤ e_raw := core.bandEntryEffExp_le_raw β
  let shift := 2 ^ (e_raw - e_eff)
  have hsh_pos : 0 < shift := pow_pos (by decide) _
  have hpow : 2 ^ e_raw = shift * 2 ^ e_eff := by
    dsimp only [shift]; rw [← pow_add, Nat.sub_add_cancel hle]
  let k_exact : Fin (2 ^ e_raw) := ⟨u.1 * shift, by
    have hu : u.1 < 2 ^ e_eff := u.2
    rw [hpow, mul_comm u.1 shift]; exact Nat.mul_lt_mul_of_pos_left hu hsh_pos⟩
  have hnode_eq_t : dyadicNode e_eff u = dyadicNode e_raw k_exact := by
    unfold dyadicNode; dsimp only [k_exact]
    have hpow_r : ((2 : ℝ) ^ e_raw) = (shift : ℝ) * ((2 : ℝ) ^ e_eff) := by exact_mod_cast hpow
    rw [Nat.cast_mul, hpow_r, mul_comm (shift : ℝ), mul_div_mul_right _ _ (by positivity)]
  have hnode_eq : node = k_exact := by
    rw [hnode_eq_t, hatWeight_at_dyadicNode] at hw
    by_contra hne
    rw [ite_eq_right hne] at hw
    norm_num at hw
  refine ⟨?_, by rw [hatWeight_at_dyadicNode, ite_eq_left rfl]⟩
  subst hnode_eq
  unfold liftBandPrior; dsimp only
  have hmod : (u.1 * shift) % shift = 0 := Nat.mul_mod_left u.1 shift
  change (if (u.1 * shift) % shift = 0 then ν_eff ⟨(u.1 * shift) / shift, _⟩ else ν₀) = ν_eff u
  rw [ite_eq_left hmod]
  congr 1; exact Fin.ext (Nat.mul_div_cancel u.1 hsh_pos)

/-- Helper: when `inp.h_star = .dyadic jStar` and `jStar < core.bandEntryRawExp β`,
`core.bandExitScale β = .dyadic (core.bandEntryEffExp β)`. -/
lemma bandExitScale_eq_entryEff_of_star_lt {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) {jStar : ℕ} (hStar : inp.h_star = .dyadic jStar)
    (hlt : jStar < core.bandEntryRawExp β) :
    core.bandExitScale β = .dyadic (core.bandEntryEffExp β) := by
  have heff : core.bandEntryEffExp β = jStar := by
    unfold NodeCore.bandEntryEffExp effScaleExp; rw [hStar]; exact min_eq_left hlt.le
  rw [heff]
  unfold NodeCore.bandExitScale
  cases hnxt : (core.D.bands β).nextStart with
  | none => exact hStar
  | some e =>
      rw [hStar]; dsimp only [DyadicScale.coarser]
      have hmono : core.bandEntryRawExp β ≤ bandMeshExpH inp.q e := by
        unfold NodeCore.bandEntryRawExp bandMeshExpH
        have hstep : (core.D.bands β).winStart ≤ e := by
          rw [core.D.nextStart_eq β] at hnxt
          split_ifs at hnxt with hlt'
          injection hnxt with he
          subst he
          have h1 := (core.D.winStart_step β hlt').1
          have hW0 : (0 : ℤ) ≤ (bandW inp.q : ℤ) := Nat.cast_nonneg _
          omega
        have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
        exact Int.toNat_le_toNat (max_le_max_left 0 (mul_le_mul_of_nonneg_right (by omega) hL8))
      rw [min_eq_left (hlt.le.trans hmono)]

/-! ### Part 3: Single-Band Realization Bridges -/

/-- **Bridge 1 (Large Band)**: invokes `large_band_realize` for a large band `β`, producing
preliminary marks `t0` in `largeBandGrid` with ALL `band_fill_and_perturb` prelim hypotheses AND
`LargeBandDecomp` for `augJoin 0 η0` (with `bandU0 = 0`, `bandY = 0`)! -/
theorem large_band_bridge {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ)
    (hν_eff : ∀ u, IsProbVec (ν_eff u))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) :
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let n_b := (core.bandCols β).card
    let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
    let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
    let isFinal := (core.D.bands β).nextStart.isNone
    ∃ t0 : Fin inp.n_v → ℝ,
      (∀ j ∈ core.bandCols β, t0 j ∈ largeBandGrid n_b) ∧
      (∀ j ∈ core.bandCols β, 0 < t0 j ∧ t0 j < 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (fun b : Fin core.data.k =>
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) ≤
          (bandT inp.q) ^ (12 : ℝ) ∧
        (∀ c : Fin inp.q,
          |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤
            (inp.q : ℝ) ^ (110 : ℕ)) ∧
        (∀ p : ℕ+,
          |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤
            (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
      (∀ u : ℝ,
        (((core.bandCols β).filter fun j =>
          u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ C_prelim_crowd) ∧
      (isFinal = false → ∀ c : Fin (2 ^ j_e),
        (((core.bandCols β).filter fun j =>
          core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
          t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q (core.bandEntryRawExp β)
          (liftBandPrior core β ν_eff ν₀) (core.bandCols β) core.vHat x
          (augJoin 0 (fun b : Fin core.data.k =>
            ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j)))) := by
  classical
  intro H_a H_e n_b E0 j_e isFinal
  let split := core.largeSplit β hLarge
  have hHeHa : H_e ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (by
    have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1))
  have hs_lo : bandB inp.q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) := by
    rw [band_rank_eq_finrank inp.hq inp.K core.D β]
    exact core.D.rank_large β hLarge
  have hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * inp.q := by
    rw [band_rank_eq_finrank inp.hq inp.K core.D β]
    calc ∑ i ∈ (core.D.bands β).groups, core.data.r i
        ≤ ∑ i : Fin core.data.m, core.data.r i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = core.data.k := core.data.k_eq.symm
      _ ≤ 2 * inp.q := core.hk_le
  have hvHat_mod_He : ∀ (ℓ : Fin 2) (c : Fin inp.n_v → ℝ),
      (∀ j, j ∉ split.inList ℓ → c j = 0) →
      (∀ b ∈ split.availBlk ℓ, ∑ j ∈ split.inList ℓ, c j * core.data.Z b j = 0) →
      (∑ j ∈ split.inList ℓ, c j • core.vHat j) ∈ H_e := fun ℓ c _ hcZ => by
    have hdiff := band_vHat_diff_mem_augK core (split.inList ℓ) c
    have hdiff_He : (∑ j ∈ split.inList ℓ, c j • core.vHat j) -
        augJoin 0 (fun b => ∑ j ∈ split.inList ℓ, c j * core.data.Z b j) ∈ H_e :=
      augSubspace_mono le_rfl bot_le hdiff
    have hz_He : augJoin (0 : Fin inp.m → ℝ) (fun b => ∑ j ∈ split.inList ℓ, c j * core.data.Z b j) ∈ H_e := by
      refine augJoin_mem_augSubspace.mpr ⟨inp.K.zero_mem, fun b hbE => ?_⟩
      by_cases hbA : b ∈ bandSuppA core.D β
      · have hinc := bandSupp_inclusions inp.hq core.D β
        have hb_curr : core.data.blockOf b ∈ (core.D.bands β).groups := by
          have : b ∈ bandSuppA core.D β \ bandSuppE core.D β := Finset.mem_sdiff.mpr ⟨hbA, hbE⟩
          rw [hinc.2.2.2] at this; exact (Finset.mem_filter.mp this).2
        by_cases hℓ : ℓ = 0
        · subst hℓ
          exact hcZ b (by rw [split.havail_eq 0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_curr, Or.inl rfl⟩)
        · have hℓ1 : ℓ = 1 := by fin_cases ℓ; exact absurd rfl hℓ; rfl
          subst hℓ1
          by_cases hbin : 0 < β.1 ∧ (core.D.bands β).winStart + 1200 ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ)
          · exact hcZ b (by rw [split.havail_eq 1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_curr, Or.inr hbin⟩)
          · refine Finset.sum_eq_zero fun j hj => ?_
            have hsp := split.hlist1_split j hj
            have hlt_bin : (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) <
                (bandBin inp.q (core.data.nPre (core.data.groupOf j)) : ℤ) := by
              have : ¬ (core.D.bands β).winStart + 1200 ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) :=
                fun h => hbin ⟨hsp.1, h⟩
              omega
            have hlt_nPre : core.data.nPre (core.data.blockOf b) < core.data.nPre (core.data.groupOf j) := by
              by_contra hge; push Not at hge
              have : bandBin inp.q (core.data.nPre (core.data.groupOf j)) ≤
                  bandBin inp.q (core.data.nPre (core.data.blockOf b)) :=
                Nat.div_le_div_right (Nat.log_mono_right hge)
              omega
            have hlt_idx : (core.data.blockOf b).1 < (core.data.groupOf j).1 := by
              by_contra hge; push Not at hge
              have := core.data.nPre_mono (show core.data.groupOf j ≤ core.data.blockOf b from hge); omega
            rw [core.data.Z_lower_tri b j hlt_idx, mul_zero]
      · refine Finset.sum_eq_zero fun j hj => ?_
        have hj_band : j ∈ core.bandCols β := by
          have h1 : j ∈ split.inList 0 ∪ split.inList 1 := by
            fin_cases ℓ; exact Finset.mem_union_left _ hj; exact Finset.mem_union_right _ hj
          rw [split.hunion] at h1; exact h1
        have hlt_cut : (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) < (core.D.bands β).winStart := by
          simp [bandSuppA, bandCutSupp] at hbA; exact hbA
        have hge_cut := core.D.bin_ge_start β _ (Finset.mem_filter.mp hj_band).2
        have hlt_nPre : core.data.nPre (core.data.blockOf b) < core.data.nPre (core.data.groupOf j) := by
          by_contra hge; push Not at hge
          have : bandBin inp.q (core.data.nPre (core.data.groupOf j)) ≤
              bandBin inp.q (core.data.nPre (core.data.blockOf b)) :=
            Nat.div_le_div_right (Nat.log_mono_right hge)
          omega
        have hlt_idx : (core.data.blockOf b).1 < (core.data.groupOf j).1 := by
          by_contra hge; push Not at hge
          have := core.data.nPre_mono (show core.data.groupOf j ≤ core.data.blockOf b from hge); omega
        rw [core.data.Z_lower_tri b j hlt_idx, mul_zero]
    have hadd := H_e.add_mem hdiff_He hz_He
    rwa [sub_add_cancel] at hadd
  have hPer := largeBandPeriod_np_and_card core β hLarge
  let h_e_real : ℝ := match (core.D.bands β).nextStart with
    | some e => (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))
    | none => 1
  have hhe_pos : 0 < h_e_real := by
    dsimp only [h_e_real]; cases (core.D.bands β).nextStart <;> positivity
  have hslow_sm : (((split.inList 0 ∪ split.inList 1).filter fun j => core.isSlowBand β j = true).card : ℝ) *
      h_e_real ≤ 4 * (bandM inp.q) ^ (-200 : ℝ) := by
    rw [split.hunion]; exact band_slow_count_small core β
  obtain ⟨t0, ht_grid, ht_end, ht_sep, ht_slow, ht_raw, ht_decomp⟩ :=
    large_band_realize hd inp.hq inp.hqd core.Ehat hHeHa hs_lo hs_hi core.data core.D β
      split.inList split.hdisj split.hunion core.vHat
      (fun j hj => core.vHat_mem_bandHa β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      (fun j _ => core.vHat_norm_le_two j)
      split.availBlk hvHat_mod_He
      split.R' split.hR'_diag split.hR'_supp split.hR'_entry split.hImpl split.hR'_l1
      split.hgrp_size hPer.1 hPer.2 q_in core.two_numBands_le_64q
      (core.largeCtrlJ β) (r.largeCtrlC β hLarge)
      (fun ℓ α m b => largeCtrlC_bd hAsub r β hLarge ℓ α m b)
      (fun ℓ α b hne => largeCtrlC_act_p r β hLarge ℓ α b hne)
      (largeBandQTilde hAsub q_in r β hLarge)
      (fun ℓ j _ hx0 hx1 => largeBandQTilde_eval hAsub q_in r β hLarge ℓ j hx0 hx1)
      (core.bandEntryRawExp β) rfl
      (liftBandPrior core β ν_eff ν₀) (liftBandPrior_prob core β hν_eff hν₀)
      a_aux ha (core.isSlowBand β)
      (fun j₁ j₂ hg => by rw [core.hisSlow_def, core.hisSlow_def, hg])
      h_e_real hhe_pos hslow_sm
  have hband_eq : split.inList 0 ∪ split.inList 1 = core.bandCols β := split.hunion
  have hqBand_eq : ∀ j ∈ core.bandCols β, ∀ x : ℝ,
      (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
       else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x) = bandProf hAsub q_in r j x := fun j hj x =>
    (bandProf_large_eq hAsub q_in r β hLarge hj x).symm
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast core.bandCols_card_pos β
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT inp.q := bandT_ge_two_pow_100 inp.hq
  have hT_gt1 : 1 < bandT inp.q := by linarith only [hT_big, show (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
  refine ⟨t0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := ht_grid j (hband_eq.symm ▸ hj)
    rwa [hband_eq] at h1
  · intro j hj
    have h1 := ht_end j (hband_eq.symm ▸ hj)
    have hpos : (0 : ℝ) < 1 / (2000 * ((split.inList 0 ∪ split.inList 1).card : ℝ)) := by rw [hband_eq]; positivity
    exact ⟨by linarith only [h1.1, hpos], by linarith only [h1.2, hpos]⟩
  · intro x hx0 hx1
    obtain ⟨hE, hZ, hA_err⟩ := ht_raw x hx0 hx1
    have hZeq : (fun b : Fin core.data.k => ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) =
        (fun b : Fin core.data.k => ∑ j ∈ split.inList 0 ∪ split.inList 1, ((if t0 j ≤ x then (1 : ℝ) else 0) -
          (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
           else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x)) * core.data.Z b j) := by
      ext b; rw [hband_eq]; refine Finset.sum_congr rfl fun j hj => by rw [hqBand_eq j hj x]
    have hT10_12 : (bandT inp.q) ^ (10 : ℝ) ≤ (bandT inp.q) ^ (12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    refine ⟨by rw [hZeq]; exact hZ.trans hT10_12, fun c => ?_, fun p => ?_⟩
    · have hEeq : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j) =
          ∑ j ∈ split.inList 0 ∪ split.inList 1, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
             else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x)) * E0 c j := by
        rw [hband_eq]; refine Finset.sum_congr rfl fun j hj => by rw [hqBand_eq j hj x]
      rw [hEeq]
      have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_ge_1000_of_large inp.hq; linarith
      exact (hE c).trans (pow_le_pow_right₀ hq1 (by decide : 100 ≤ 110))
    · have hAeq : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j) =
          ∑ j ∈ split.inList 0 ∪ split.inList 1, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
             else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x)) * a_aux p j := by
        rw [hband_eq]; refine Finset.sum_congr rfl fun j hj => by rw [hqBand_eq j hj x]
      rw [hAeq]
      exact (hA_err p).trans (mul_le_mul_of_nonneg_right hT10_12 (by positivity))
  · -- Crowding: `t0` has separation `≥ 1 / (2000 * n_b) > T^{-1} / n_b`, so ≤ 1 mark in any `T^{-1}/n_b` interval!
    intro u
    have hcard1 : ((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      obtain ⟨h1m, h1l, h1r⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨h2m, h2l, h2r⟩ := Finset.mem_filter.mp hj₂
      have hsep := ht_sep j₁ (hband_eq.symm ▸ h1m) j₂ (hband_eq.symm ▸ h2m) hne
      rw [hband_eq] at hsep
      have habs : |t0 j₁ - t0 j₂| ≤ (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) :=
        abs_le.mpr ⟨by linarith only [h1l, h2r], by linarith only [h1r, h2l]⟩
      have hT2000 : (bandT inp.q) ^ (-1 : ℝ) < 1 / 2000 := by
        rw [Real.rpow_neg_one, inv_lt_comm₀ hT_pos (by norm_num), one_div, inv_inv]
        linarith only [hT_big, show (2000 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
      have hlt : (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) < 1 / (2000 * (n_b : ℝ)) := by
        rw [show (1 : ℝ) / (2000 * (n_b : ℝ)) = (1 / 2000) / (n_b : ℝ) by ring]
        exact div_lt_div_of_pos_right hT2000 hnb_pos
      linarith only [hsep, habs, hlt]
    have h1 : (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard1
    unfold C_prelim_crowd; linarith only [h1]
  · intro hnotFin c
    cases hnxt : (core.D.bands β).nextStart with
    | none => simp [isFinal, hnxt] at hnotFin
    | some e =>
        have hsub : (core.bandCols β).filter (fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) ⊆
            (split.inList 0 ∪ split.inList 1).filter (fun j => core.isSlowBand β j = true ∧
              dyadicNode j_e c ≤ t0 j ∧ t0 j ≤ dyadicNode j_e c + h_e_real) := fun j hj => by
          obtain ⟨hm, hs, hl, hr⟩ := Finset.mem_filter.mp hj
          refine Finset.mem_filter.mpr ⟨hband_eq.symm ▸ hm, hs, hl.le, ?_⟩
          have heq_j : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
          have heq_h : h_e_real = (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ)) := by dsimp only [h_e_real]; rw [hnxt]
          rw [heq_h, ← heq_j]; exact hr
        have h1 : (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ 20 :=
          (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (ht_slow (dyadicNode j_e c))
        unfold C_slow_cell C_direct_dist C_direct_row; linarith only [h1]
  · intro x hx0 hx1
    obtain ⟨D0⟩ := ht_decomp x hx0 hx1
    have herr_eq : (∑ j ∈ split.inList 0 ∪ split.inList 1, ((if t0 j ≤ x then (1 : ℝ) else 0) -
          (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
           else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x)) • core.vHat j) =
        ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j := by
      rw [hband_eq]; refine Finset.sum_congr rfl fun j hj => by rw [hqBand_eq j hj x]
    have hdiff_He : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
        augJoin 0 (fun b : Fin core.data.k =>
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) ∈ H_e :=
      augSubspace_mono le_rfl bot_le (band_vHat_diff_mem_augK core (core.bandCols β) _)
    refine ⟨{
      terms := D0.terms
      indCoeff := D0.indCoeff
      indCoeff_supp := fun j hj => D0.indCoeff_supp j (by rwa [hband_eq])
      indCoeff_l1 := by rw [← hband_eq]; exact D0.indCoeff_l1
      mod_He := ?_ }⟩
    have hm : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
        ((∑ r : Fin 8, (D0.terms r).vec) + ∑ j ∈ core.bandCols β, D0.indCoeff j • core.vHat j) ∈ H_e := by
      have hm0 := D0.mod_He
      have hEq_vec : (∑ j ∈ split.inList 0 ∪ split.inList 1, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
             else (largeBandQTilde hAsub q_in r β hLarge 1).eval j x)) • core.vHat j) -
          ((∑ r : Fin 8, (D0.terms r).vec) + ∑ j ∈ split.inList 0 ∪ split.inList 1, D0.indCoeff j • core.vHat j) =
          (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
          ((∑ r : Fin 8, (D0.terms r).vec) + ∑ j ∈ core.bandCols β, D0.indCoeff j • core.vHat j) :=
        congrArg₂ Sub.sub herr_eq (congrArg _ (Finset.sum_congr hband_eq fun _ _ => rfl))
      exact hEq_vec ▸ hm0
    have hsub := H_e.sub_mem hm hdiff_He
    have halg : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
          ((∑ r : Fin 8, (D0.terms r).vec) + ∑ j ∈ core.bandCols β, D0.indCoeff j • core.vHat j) -
        ((∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
          augJoin 0 (fun b : Fin core.data.k =>
            ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j)) =
        augJoin 0 (fun b : Fin core.data.k =>
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) -
          ((∑ r : Fin 8, (D0.terms r).vec) + ∑ j ∈ core.bandCols β, D0.indCoeff j • core.vHat j) := by abel
    rwa [halg] at hsub

/-- **Bridge 2 (Direct Small Band)**: verifies ALL `band_fill_and_perturb` prelim hypotheses AND
`bandTermW` / `bandU0` / `bandY` bounds for a direct small band (`isLarge = false`, `¬ IsLargeBandDim r_β`). -/
theorem direct_small_band_bridge {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hNotBig : ¬ IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)) :
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let n_b := (core.bandCols β).card
    let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
    let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
    let isFinal := (core.D.bands β).nextStart.isNone
    let t0 := prelimMarks hAsub q_in ha r β
    (∀ j ∈ core.bandCols β, 0 < t0 j ∧ t0 j < 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      l2Norm (bandEta0 hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (12 : ℝ) ∧
      (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤ (inp.q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤ (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
    (∀ u : ℝ, (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ C_prelim_crowd) ∧
    (isFinal = false → ∀ c : Fin (2 ^ j_e),
      (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
        t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      bandU0 hAsub q_in ha r β x = 0 ∧
      bandTermW hAsub q_in ha r β x ∈ H_a ∧
      extStarNorm core.Ehat (bandTermW hAsub q_in ha r β x) ≤
        C_direct_lift * ((2 + ∑ i ∈ (core.D.bands β).groups, core.data.r i : ℕ) : ℝ) ^ (15 : ℕ) ∧
      (∑ i ∈ (core.D.bands β).groups, core.data.r i = 0 → bandTermW hAsub q_in ha r β x = 0) ∧
      bandY hAsub q_in ha r β x ∈ H_e ∧
      extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ)) := by
  classical
  intro H_a H_e n_b E0 j_e isFinal t0
  let eB : Fin n_b ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  let eIso := (core.bandCols β).orderIsoOfFin rfl
  have heB_iso : ∀ (u : Fin n_b), eB u = (eIso u).1 := fun _ => rfl
  have hnotL : (core.D.bands β).isLarge ≠ true := by rw [hSmall]; decide
  have ht0_eq : ∀ j (hj : j ∈ core.bandCols β),
      t0 j = directBandMarks hAsub q_in ha r β (eIso.symm ⟨j, hj⟩) := fun j hj => by
    dsimp only [t0, prelimMarks]
    rw [dite_eq_left hj, dite_eq_right hnotL, dite_eq_right hNotBig]
  have ht0_emb : ∀ u : Fin n_b, t0 (eB u) = directBandMarks hAsub q_in ha r β u := fun u => by
    have hj : eB u ∈ core.bandCols β := Finset.orderEmbOfFin_mem (core.bandCols β) rfl u
    rw [ht0_eq (eB u) hj]
    congr 1; exact eIso.symm_apply_apply u
  have hU0 : ∀ x, bandU0 hAsub q_in ha r β x = 0 := fun x => by
    dsimp only [bandU0]; rw [dite_eq_right hnotL, dite_eq_right hNotBig]
  have hW_eq : ∀ x, bandTermW hAsub q_in ha r β x = directBandLift hAsub q_in ha r β x := fun x => by
    dsimp only [bandTermW]; rw [dite_eq_right hnotL, dite_eq_right hNotBig]
  have hspec := Classical.choose_spec (Classical.choose_spec (direct_band_assign (core.bandCols_card_pos β) core.Ehat
    (K := H_e) (H := H_a)
    (augSubspace_mono le_rfl (coordSubspace_mono (by have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1)))
    (fun u => core.vHat (eB u))
    (fun u => core.vHat_mem_bandHa β (Finset.orderEmbOfFin_mem (core.bandCols β) rfl u))
    (fun u => core.vHat_norm_le_two (eB u))
    (directBandQ hAsub q_in r β)
    (fun u => core.isSlowBand β (eB u))
    (fun p u => packBandAux core a_aux p (eB u))
    (fun p u => packBandAux_abs_le_one core ha p (eB u))))
  change Function.Injective (directBandMarks hAsub q_in ha r β) ∧
    (∀ j, directBandMarks hAsub q_in ha r β j ∈ profileCandidateSet n_b ∅) ∧
    (∀ j, 1 / (150000 * (n_b : ℝ)) ≤ directBandMarks hAsub q_in ha r β j ∧
      directBandMarks hAsub q_in ha r β j ≤ 1 - 1 / (150000 * (n_b : ℝ))) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → 1 / (150000 * (n_b : ℝ)) ≤ |directBandMarks hAsub q_in ha r β j₁ - directBandMarks hAsub q_in ha r β j₂|) ∧
    (∀ x, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ u : Fin n_b, ((if directBandMarks hAsub q_in ha r β u ≤ x then (1 : ℝ) else 0) - (directBandQ hAsub q_in r β).eval u x) *
        packBandAux core a_aux p (eB u)| ≤
        C_direct_row * ((2 + Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) + p.1 : ℕ) : ℝ) ^ (12 : ℕ)) ∧
    (∀ u w_len : ℝ, 0 ≤ w_len → ((Finset.univ.filter fun i : Fin n_b => core.isSlowBand β (eB i) = true).card : ℝ) * w_len ≤ 1 →
      ((Finset.univ.filter fun i : Fin n_b => core.isSlowBand β (eB i) = true ∧
        u ≤ directBandMarks hAsub q_in ha r β i ∧ directBandMarks hAsub q_in ha r β i ≤ u + w_len).card : ℝ) ≤ C_direct_dist) ∧
    (∀ x, 0 ≤ x → x ≤ 1 →
      directBandLift hAsub q_in ha r β x ∈ H_a ∧
      directBandLift hAsub q_in ha r β x -
        (∑ u : Fin n_b, ((if directBandMarks hAsub q_in ha r β u ≤ x then (1 : ℝ) else 0) - (directBandQ hAsub q_in r β).eval u x) •
          core.vHat (eB u)) ∈ H_e ∧
      extStarNorm core.Ehat (directBandLift hAsub q_in ha r β x) ≤
        C_direct_lift * ((2 + Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℕ) : ℝ) ^ (15 : ℕ) ∧
      (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) = 0 → directBandLift hAsub q_in ha r β x = 0)) at hspec
  obtain ⟨_, _, h_end, h_sep, h_aux, h_dist, h_lift⟩ := hspec
  have hrank_eq : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) = ∑ i ∈ (core.D.bands β).groups, core.data.r i :=
    band_rank_eq_finrank inp.hq inp.K core.D β
  set r_β : ℕ := ∑ i ∈ (core.D.bands β).groups, core.data.r i
  have hr_lt_q : (r_β : ℝ) ≤ (inp.q : ℝ) := by
    have hlt := core.D.rank_small β hSmall
    have h2B := (eq_hierarchy inp.hq).2.2.2.1
    have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_ge_1000_of_large inp.hq; linarith
    have hq4 : (inp.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp.q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)).trans_eq (Real.rpow_one _)
    exact (by exact_mod_cast hlt.le : (r_β : ℝ) ≤ (2 * bandB inp.q : ℝ)).trans (h2B.le.trans hq4)
  have hsum_emb_real : ∀ (f : Fin inp.n_v → ℝ),
      (∑ j ∈ core.bandCols β, f j) = ∑ u : Fin n_b, f (eB u) := fun f => by
    symm
    refine Finset.sum_nbij (fun u => eB u) (fun u _ => Finset.orderEmbOfFin_mem (core.bandCols β) rfl u)
      (fun _ _ _ _ h => eB.injective h)
      (fun j hj => ⟨eIso.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (eIso.apply_symm_apply ⟨j, hj⟩)⟩)
      (fun _ _ => rfl)
  have hsum_emb_vec : ∀ (f : Fin inp.n_v → Fin (inp.m + core.data.k) → ℝ),
      (∑ j ∈ core.bandCols β, f j) = ∑ u : Fin n_b, f (eB u) := fun f => by
    symm
    refine Finset.sum_nbij (fun u => eB u) (fun u _ => Finset.orderEmbOfFin_mem (core.bandCols β) rfl u)
      (fun _ _ _ _ h => eB.injective h)
      (fun j hj => ⟨eIso.symm ⟨j, hj⟩, Finset.mem_univ _, congrArg Subtype.val (eIso.apply_symm_apply ⟨j, hj⟩)⟩)
      (fun _ _ => rfl)
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast core.bandCols_card_pos β
  have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by linarith only [hq_big]
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT inp.q := bandT_ge_two_pow_100 inp.hq
  have hT_gt1 : 1 < bandT inp.q := by linarith only [hT_big, show (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
  have hHier := eq_hierarchy inp.hq
  have hCdir_le : C_direct_row ≤ (inp.q : ℝ) ^ (5 : ℕ) :=
    (by unfold C_direct_row; norm_num : C_direct_row ≤ (1000 : ℝ) ^ (5 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 5)
  -- Helper: reindex `bandCols β` sum to `Fin n_b` for any `p : ℕ+`.
  have hpack_err : ∀ x, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * packBandAux core a_aux p j| ≤
        C_direct_row * ((2 + r_β + p.1 : ℕ) : ℝ) ^ (12 : ℕ) := fun x hx0 hx1 p => by
    rw [hsum_emb_real]
    have h1 := h_aux x hx0 hx1 p
    rw [hrank_eq] at h1
    refine (le_of_eq (congrArg abs (Finset.sum_congr rfl fun u _ => ?_))).trans h1
    have hmem_u : eB u ∈ core.bandCols β := Finset.orderEmbOfFin_mem (core.bandCols β) rfl u
    rw [ht0_emb u, bandProf_small_eq hAsub q_in r β hSmall hmem_u x, directBandQ_eval]
  have hZ_bound : ∀ x, 0 ≤ x → x ≤ 1 → l2Norm (bandEta0 hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (12 : ℝ) := fun x hx0 hx1 => by
    have hcoord : ∀ b : Fin core.data.k, |bandEta0 hAsub q_in ha r β x b| ≤
        (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) * (C_direct_row * ((2 + r_β + (b.1 + 2) : ℕ) : ℝ) ^ (12 : ℕ)) := fun b => by
      let p : ℕ+ := ⟨b.1 + 2, by omega⟩
      have hp_eq : ∀ j, packBandAux core a_aux p j = core.data.Z b j / (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) := fun j => by
        unfold packBandAux
        rw [dite_eq_right (by dsimp only [p]; omega), dite_eq_left (by dsimp only [p]; have := b.2; omega)]
        congr 2
      have h1 := hpack_err x hx0 hx1 p
      have hden : 0 < 4 * bandT inp.q * Real.sqrt (inp.q : ℝ) := by positivity
      have hsum_eq : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * packBandAux core a_aux p j) =
          bandEta0 hAsub q_in ha r β x b / (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) := by
        unfold bandEta0; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by rw [hp_eq j]; ring
      rw [hsum_eq, abs_div, abs_of_pos hden, div_le_iff₀ hden] at h1
      have hp1 : p.1 = b.1 + 2 := rfl
      rw [hp1] at h1
      linarith only [h1]
    have hbase : ∀ b : Fin core.data.k, ((2 + r_β + (b.1 + 2) : ℕ) : ℝ) ≤ 4 * (inp.q : ℝ) := fun b => by
      have hb_lt : b.1 < 2 * inp.q := lt_of_lt_of_le b.2 core.hk_le
      have hb_r : (b.1 : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast hb_lt.le
      push_cast; linarith only [hr_lt_q, hb_r, hq_big]
    have hcoord2 : ∀ b : Fin core.data.k, |bandEta0 hAsub q_in ha r β x b| ≤
        (4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ)) := fun b => by
      have hrt : Real.sqrt (inp.q : ℝ) ≤ (inp.q : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      calc |bandEta0 hAsub q_in ha r β x b|
          ≤ (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) * (C_direct_row * ((2 + r_β + (b.1 + 2) : ℕ) : ℝ) ^ (12 : ℕ)) := hcoord b
        _ ≤ (4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ)) := by
            have := hbase b; have hC0 : 0 ≤ C_direct_row := by unfold C_direct_row; norm_num
            gcongr
    have hnorm_le : l2Norm (bandEta0 hAsub q_in ha r β x) ≤
        Real.sqrt (2 * (inp.q : ℝ)) * ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) := by
      unfold l2Norm l2NormSq
      have hsum : ∑ b : Fin core.data.k, (bandEta0 hAsub q_in ha r β x b) ^ 2 ≤
          (2 * (inp.q : ℝ)) * ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ^ 2 := by
        calc ∑ b : Fin core.data.k, (bandEta0 hAsub q_in ha r β x b) ^ 2
            ≤ ∑ _b : Fin core.data.k, ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ^ 2 :=
              Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord2 b) 2
          _ = (core.data.k : ℝ) * ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (2 * (inp.q : ℝ)) * ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ^ 2 := by
              have : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
              exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    have hpow_T : Real.sqrt (2 * (inp.q : ℝ)) * ((4 * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ≤ (bandT inp.q) ^ (11 : ℝ) := by
      have hrt : Real.sqrt (2 * (inp.q : ℝ)) ≤ 2 * (inp.q : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have hc : (8 : ℝ) * (4 : ℝ) ^ (12 : ℕ) ≤ (inp.q : ℝ) ^ (3 : ℕ) := by
        have h1 : (8 : ℝ) * (4 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (3 : ℕ) := by norm_num
        exact h1.trans (pow_le_pow_left₀ (by norm_num) hq_big 3)
      have h1 : Real.sqrt (2 * (inp.q : ℝ)) * ((4 * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) ≤
          (inp.q : ℝ) ^ (22 : ℝ) := by
        rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc _ ≤ (2 * (inp.q : ℝ)) * ((4 * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) := by gcongr
          _ = ((8 : ℝ) * (4 : ℝ) ^ (12 : ℕ)) * (inp.q : ℝ) ^ (19 : ℕ) := by ring
          _ ≤ (inp.q : ℝ) ^ (3 : ℕ) * (inp.q : ℝ) ^ (19 : ℕ) := by gcongr
          _ = (inp.q : ℝ) ^ (22 : ℕ) := by ring
      exact h1.trans ((hHier.1 22 (by norm_num) (by norm_num)).trans
        ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
    calc l2Norm (bandEta0 hAsub q_in ha r β x)
        ≤ bandT inp.q * (Real.sqrt (2 * (inp.q : ℝ)) * ((4 * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ)))) := by
          linarith only [hnorm_le, show Real.sqrt (2 * (inp.q : ℝ)) * ((4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ))) =
            bandT inp.q * (Real.sqrt (2 * (inp.q : ℝ)) * ((4 * (inp.q : ℝ)) * ((inp.q : ℝ) ^ (5 : ℕ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ)))) by ring]
      _ ≤ bandT inp.q * (bandT inp.q) ^ (11 : ℝ) := by gcongr
      _ = (bandT inp.q) ^ (12 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
          rw [← Real.rpow_add hT_pos]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := h_end (eIso.symm ⟨j, hj⟩)
    rw [ht0_eq j hj]
    have hpos : (0 : ℝ) < 1 / (150000 * (n_b : ℝ)) := by positivity
    exact ⟨by linarith only [h1.1, hpos], by linarith only [h1.2, hpos]⟩
  · intro x hx0 hx1
    refine ⟨hZ_bound x hx0 hx1, fun c => ?_, fun p => ?_⟩
    · let p : ℕ+ := ⟨2 + core.data.k + c.1, by omega⟩
      have hp_eq : ∀ j, packBandAux core a_aux p j = E0 c j := fun j => by
        unfold packBandAux E0
        rw [dite_eq_right (by dsimp only [p]; omega),
          dite_eq_right (by dsimp only [p]; omega),
          dite_eq_left (by dsimp only [p]; have := c.2; omega)]
        congr 2; exact Fin.ext (by dsimp only [p]; omega)
      have h1 := hpack_err x hx0 hx1 p
      have hsum : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * packBandAux core a_aux p j) =
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j :=
        Finset.sum_congr rfl fun j _ => by rw [hp_eq j]
      rw [hsum] at h1
      have hbase : ((2 + r_β + p.1 : ℕ) : ℝ) ≤ 5 * (inp.q : ℝ) := by
        have hk_r : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
        have hc_r : (c.1 : ℝ) ≤ (inp.q : ℝ) := by exact_mod_cast c.2.le
        dsimp only [p]; push_cast; linarith only [hr_lt_q, hk_r, hc_r, hq_big]
      calc _ ≤ C_direct_row * ((2 + r_β + p.1 : ℕ) : ℝ) ^ (12 : ℕ) := h1
        _ ≤ (inp.q : ℝ) ^ (5 : ℕ) * (5 * (inp.q : ℝ)) ^ (12 : ℕ) := by gcongr
        _ = (5 : ℝ) ^ (12 : ℕ) * (inp.q : ℝ) ^ (17 : ℕ) := by ring
        _ ≤ (inp.q : ℝ) ^ (3 : ℕ) * (inp.q : ℝ) ^ (17 : ℕ) := by
            gcongr; exact (by norm_num : (5 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 3)
        _ = (inp.q : ℝ) ^ (20 : ℕ) := by ring
        _ ≤ (inp.q : ℝ) ^ (110 : ℕ) := pow_le_pow_right₀ (by linarith only [hq_big]) (by decide)
    · let p' : ℕ+ := ⟨1 + core.data.k + inp.q + p.1, by have := p.2; omega⟩
      have hp_eq : ∀ j, packBandAux core a_aux p' j = a_aux p j := fun j => by
        unfold packBandAux
        rw [dite_eq_right (by dsimp only [p']; have := p.2; omega),
          dite_eq_right (by dsimp only [p']; have := p.2; omega),
          dite_eq_right (by dsimp only [p']; have := p.2; omega)]
        congr 1; exact Subtype.ext (by dsimp only [p']; omega)
      have h1 := hpack_err x hx0 hx1 p'
      have hsum : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * packBandAux core a_aux p' j) =
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j :=
        Finset.sum_congr rfl fun j _ => by rw [hp_eq j]
      rw [hsum] at h1
      have hbase : ((2 + r_β + p'.1 : ℕ) : ℝ) ≤ (6 * (inp.q : ℝ)) * (p.1 : ℝ) := by
        have hk_r : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
        have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
        dsimp only [p']; push_cast; nlinarith only [hr_lt_q, hk_r, hp1, hq_big]
      have hq_T12 : (inp.q : ℝ) ^ (5 : ℕ) * (6 * (inp.q : ℝ)) ^ (12 : ℕ) ≤ (bandT inp.q) ^ (12 : ℝ) := by
        have h1 : (inp.q : ℝ) ^ (5 : ℕ) * (6 * (inp.q : ℝ)) ^ (12 : ℕ) ≤ (inp.q : ℝ) ^ (21 : ℝ) := by
          rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc _ = (6 : ℝ) ^ (12 : ℕ) * (inp.q : ℝ) ^ (17 : ℕ) := by ring
            _ ≤ (inp.q : ℝ) ^ (4 : ℕ) * (inp.q : ℝ) ^ (17 : ℕ) := by
                gcongr; exact (by norm_num : (6 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
            _ = (inp.q : ℝ) ^ (21 : ℕ) := by ring
        exact h1.trans ((hHier.1 21 (by norm_num) (by norm_num)).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
      calc _ ≤ C_direct_row * ((2 + r_β + p'.1 : ℕ) : ℝ) ^ (12 : ℕ) := h1
        _ ≤ (inp.q : ℝ) ^ (5 : ℕ) * ((6 * (inp.q : ℝ)) * (p.1 : ℝ)) ^ (12 : ℕ) := by gcongr
        _ = ((inp.q : ℝ) ^ (5 : ℕ) * (6 * (inp.q : ℝ)) ^ (12 : ℕ)) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
        _ ≤ (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by gcongr
  · intro u
    have hcard1 : ((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      obtain ⟨h1m, h1l, h1r⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨h2m, h2l, h2r⟩ := Finset.mem_filter.mp hj₂
      have hu_ne : eIso.symm ⟨j₁, h1m⟩ ≠ eIso.symm ⟨j₂, h2m⟩ := fun h => hne (congrArg Subtype.val (eIso.symm.injective h))
      have hsep := h_sep _ _ hu_ne
      rw [← ht0_eq j₁ h1m, ← ht0_eq j₂ h2m] at hsep
      have habs : |t0 j₁ - t0 j₂| ≤ (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) :=
        abs_le.mpr ⟨by linarith only [h1l, h2r], by linarith only [h1r, h2l]⟩
      have hT150 : (bandT inp.q) ^ (-1 : ℝ) < 1 / 150000 := by
        rw [Real.rpow_neg_one, inv_lt_comm₀ hT_pos (by norm_num), one_div, inv_inv]
        linarith only [hT_big, show (150000 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
      have hlt : (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) < 1 / (150000 * (n_b : ℝ)) := by
        rw [show (1 : ℝ) / (150000 * (n_b : ℝ)) = (1 / 150000) / (n_b : ℝ) by ring]
        exact div_lt_div_of_pos_right hT150 hnb_pos
      linarith only [hsep, habs, hlt]
    have h1 : (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard1
    unfold C_prelim_crowd; linarith only [h1]
  · intro hnotFin c
    cases hnxt : (core.D.bands β).nextStart with
    | none => simp [isFinal, hnxt] at hnotFin
    | some e =>
        have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
        have hslow_card_eq : (Finset.univ.filter fun i : Fin n_b => core.isSlowBand β (eB i) = true).card =
            ((core.bandCols β).filter fun j => core.isSlowBand β j = true).card := by
          refine Finset.card_nbij (fun i => eB i)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem (core.bandCols β) rfl i, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => eB.injective h)
            (fun j hj => ⟨eIso.symm ⟨j, (Finset.mem_filter.mp hj).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have heq : eB (eIso.symm ⟨j, (Finset.mem_filter.mp hj).1⟩) = j :=
                  congrArg Subtype.val (eIso.apply_symm_apply ⟨j, (Finset.mem_filter.mp hj).1⟩)
                rw [heq]; exact (Finset.mem_filter.mp hj).2⟩,
              congrArg Subtype.val (eIso.apply_symm_apply ⟨j, (Finset.mem_filter.mp hj).1⟩)⟩)
        have hmw : ((Finset.univ.filter fun i : Fin n_b => core.isSlowBand β (eB i) = true).card : ℝ) *
            (2 : ℝ) ^ (-(j_e : ℤ)) ≤ 1 := by
          rw [hslow_card_eq, hje_eq]
          have hsm := band_slow_count_small core β
          dsimp only at hsm; rw [hnxt] at hsm
          have hM_gt1 : 1 < bandM inp.q := by
            unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
              (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
          have hM200 : 4 * (bandM inp.q) ^ (-200 : ℝ) ≤ 1 := by
            have hM2 : (2 : ℝ) ≤ bandM inp.q := by
              unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 inp.hq)) : (1 : ℝ) ≤ (bandL inp.q : ℝ) ^ (8 : ℕ))
            have h4 : (4 : ℝ) ≤ (bandM inp.q) ^ (200 : ℝ) := by
              calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
                _ ≤ (bandM inp.q) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 2
                _ = (bandM inp.q) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
                _ ≤ (bandM inp.q) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
            have hpos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
            calc 4 * (bandM inp.q) ^ (-200 : ℝ)
                ≤ (bandM inp.q) ^ (200 : ℝ) * (bandM inp.q) ^ (-200 : ℝ) := by gcongr
              _ = 1 := by rw [← Real.rpow_add hpos]; simp
          exact hsm.trans hM200
        have hcnt : ((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card ≤
            (Finset.univ.filter fun i : Fin n_b => core.isSlowBand β (eB i) = true ∧
              dyadicNode j_e c ≤ directBandMarks hAsub q_in ha r β i ∧
              directBandMarks hAsub q_in ha r β i ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card := by
          refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ core.bandCols β then eIso.symm ⟨j, hj⟩ else ⟨0, core.bandCols_card_pos β⟩)
            (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_)
          · obtain ⟨hm, hs, hl, hr⟩ := Finset.mem_filter.mp hj
            dsimp only
            rw [dite_eq_left hm]
            have heB_j : eB (eIso.symm ⟨j, hm⟩) = j := congrArg Subtype.val (eIso.apply_symm_apply ⟨j, hm⟩)
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, by rw [heB_j]; exact hs, ?_, ?_⟩
            · rw [← ht0_eq j hm]; exact hl.le
            · rw [← ht0_eq j hm]; exact hr
          · have hm1 := (Finset.mem_filter.mp hj₁).1
            have hm2 := (Finset.mem_filter.mp hj₂).1
            dsimp only at heq
            rw [dite_eq_left hm1, dite_eq_left hm2] at heq
            exact congrArg Subtype.val (eIso.symm.injective heq)
        have h1 := (Nat.cast_le.mpr hcnt).trans (h_dist (dyadicNode j_e c) _ (by positivity) hmw)
        unfold C_slow_cell; linarith only [h1]
  · intro x hx0 hx1
    obtain ⟨hW_H, hW_mod, hW_norm, hW_0⟩ := h_lift x hx0 hx1
    rw [hrank_eq] at hW_norm hW_0
    have hY_He : bandY hAsub q_in ha r β x ∈ H_e := by
      unfold bandY; rw [hU0 x, sub_zero, hW_eq x]
      have hsum_v : (∑ u : Fin n_b, ((if directBandMarks hAsub q_in ha r β u ≤ x then (1 : ℝ) else 0) -
            (directBandQ hAsub q_in r β).eval u x) • core.vHat (eB u)) =
          ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j := by
        rw [hsum_emb_vec]; refine Finset.sum_congr rfl fun u _ => ?_
        have hmem_u : eB u ∈ core.bandCols β := Finset.orderEmbOfFin_mem (core.bandCols β) rfl u
        rw [ht0_emb u, bandProf_small_eq hAsub q_in r β hSmall hmem_u x, directBandQ_eval]
      rw [hsum_v] at hW_mod
      have hdiff : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
          augJoin 0 (bandEta0 hAsub q_in ha r β x) ∈ H_e :=
        augSubspace_mono (K₁ := inp.K) (K₂ := inp.K) le_rfl
          (bot_le : (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) ≤ coordSubspace (bandSuppE core.D β))
          (band_vHat_diff_mem_augK core (core.bandCols β) (fun j => (if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x))
      have hneg := H_e.neg_mem (H_e.add_mem hW_mod hdiff)
      have halg : -((directBandLift hAsub q_in ha r β x -
            ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) +
          ((∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) • core.vHat j) -
            augJoin 0 (bandEta0 hAsub q_in ha r β x))) =
          augJoin 0 (bandEta0 hAsub q_in ha r β x) - directBandLift hAsub q_in ha r β x := by abel
      rwa [halg] at hneg
    have hY_sem : extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ) := by
      unfold bandY; rw [hU0 x, sub_zero, hW_eq x]
      have htri := (extSeminorm_props core.Ehat).2.2.2.2.1 (augJoin 0 (bandEta0 hAsub q_in ha r β x)) (-directBandLift hAsub q_in ha r β x)
      rw [← sub_eq_add_neg, (extSeminorm_props core.Ehat).2.2.1] at htri
      have h1 : extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub q_in ha r β x)) ≤ (bandT inp.q) ^ (13 : ℝ) := by
        calc extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub q_in ha r β x))
            ≤ bandT inp.q * l2Norm (bandEta0 hAsub q_in ha r β x) := extSeminorm_augJoin_zero_le core _
          _ ≤ bandT inp.q * (bandT inp.q) ^ (12 : ℝ) := by gcongr; exact hZ_bound x hx0 hx1
          _ = (bandT inp.q) ^ (13 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
              rw [← Real.rpow_add hT_pos]; norm_num
      have h2 : extSeminorm core.Ehat (directBandLift hAsub q_in ha r β x) ≤ bandT inp.q := by
        have hsem : extSeminorm core.Ehat (directBandLift hAsub q_in ha r β x) ≤
            C_direct_lift * ((2 + r_β : ℕ) : ℝ) ^ (15 : ℕ) := (le_max_right _ _).trans hW_norm
        have hbd : C_direct_lift * ((2 + r_β : ℕ) : ℝ) ^ (15 : ℕ) ≤ (inp.q : ℝ) ^ (25 : ℝ) := by
          rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hC : C_direct_lift ≤ (inp.q : ℝ) ^ (6 : ℕ) :=
            (by unfold C_direct_lift C_direct_row; norm_num : C_direct_lift ≤ (1000 : ℝ) ^ (6 : ℕ)).trans
              (pow_le_pow_left₀ (by norm_num) hq_big 6)
          have hC0 : 0 ≤ C_direct_lift := by unfold C_direct_lift C_direct_row; norm_num
          have hr2 : ((2 + r_β : ℕ) : ℝ) ≤ 2 * (inp.q : ℝ) := by push_cast; linarith only [hr_lt_q, hq_big]
          calc _ ≤ (inp.q : ℝ) ^ (6 : ℕ) * (2 * (inp.q : ℝ)) ^ (15 : ℕ) := by gcongr
            _ = (2 : ℝ) ^ (15 : ℕ) * (inp.q : ℝ) ^ (21 : ℕ) := by ring
            _ ≤ (inp.q : ℝ) ^ (4 : ℕ) * (inp.q : ℝ) ^ (21 : ℕ) := by
                gcongr; exact (by norm_num : (2 : ℝ) ^ (15 : ℕ) ≤ (1000 : ℝ) ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
            _ = (inp.q : ℝ) ^ (25 : ℕ) := by ring
        exact hsem.trans (hbd.trans (hHier.1 25 (by norm_num) (by norm_num)))
      have h13_16 : (bandT inp.q) ^ (13 : ℝ) + bandT inp.q ≤ (bandT inp.q) ^ (17 : ℕ) := by
        rw [show (bandT inp.q) ^ (17 : ℕ) = (bandT inp.q) ^ (17 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        have h13 : (bandT inp.q) ^ (13 : ℝ) ≤ (bandT inp.q) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
        have h1' : bandT inp.q ≤ (bandT inp.q) ^ (16 : ℝ) := (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
        have h2T : 2 * (bandT inp.q) ^ (16 : ℝ) ≤ (bandT inp.q) ^ (17 : ℝ) := by
          have hT2 : (2 : ℝ) ≤ bandT inp.q := by linarith only [hT_big, show (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
          calc 2 * (bandT inp.q) ^ (16 : ℝ) ≤ bandT inp.q * (bandT inp.q) ^ (16 : ℝ) := by gcongr
            _ = (bandT inp.q) ^ (17 : ℝ) := by
                conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
                rw [← Real.rpow_add hT_pos]; norm_num
        linarith only [h13, h1', h2T]
      linarith only [htri, h1, h2, h13_16]
    exact ⟨hU0 x, hW_eq x ▸ hW_H, hW_eq x ▸ hW_norm, fun hr0 => (hW_eq x).trans (hW_0 hr0), hY_He, hY_sem⟩

private lemma profilePackage_cast_eval {α : Type*} {s₁ s₂ : Finset α} {C : ℝ} (h : s₁ = s₂)
    (q : ProfilePackage s₁.card C) (i : Fin s₂.card) (x : ℝ) :
    (cast (congrArg (fun F : Finset α => ProfilePackage F.card C) h) q).eval i x =
      q.eval ⟨i.1, h.symm ▸ i.2⟩ x := by
  subst h; rfl

private lemma orderEmbOfFin_cast_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} (h : s₁ = s₂)
    (i : Fin s₂.card) :
    (s₁.orderEmbOfFin rfl).toEmbedding ⟨i.1, h.symm ▸ i.2⟩ = (s₂.orderEmbOfFin rfl).toEmbedding i := by
  subst h; rfl

/-- Clean existential spec of `bandU0` on a recursive small band (avoids unifying `Classical.choose` inside large proofs). -/
private lemma bandU0_rec_spec {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let S := core.smallSetup β hSmall hBig
    let F_idx : Finset (Fin (core.bandCols β).card) :=
      if bandMeshH inp.q (core.D.bands β).winStart = 1 then ∅
      else Finset.univ.filter fun u : Fin (core.bandCols β).card =>
        (S.childData0.nPre (S.childData0.groupOf u) : ℝ) < (bandM inp.q) ^ (-50 : ℝ) / bandMeshLam inp.q (core.D.bands β).winStart
    let F : Finset (Fin inp.n_v) := F_idx.image S.eBand
    let currBlk : Finset (Fin core.data.k) := Finset.univ.filter fun b => core.data.blockOf b ∈ (core.D.bands β).groups
    let tF := smallClipTF hAsub q_in ha r β hSmall hBig
    let qTilde := smallBandQTilde hAsub q_in r β
    let j_lam := bandMeshExpLam inp.q (core.D.bands β).winStart
    let zF : ℝ → Fin core.data.k → ℝ := fun x' b =>
      ∑ j ∈ F, ((if tF j ≤ x' then (1 : ℝ) else 0) - qTilde.eval j x') * core.data.Z b j
    let uClip : ℝ → Fin core.data.k → ℝ := fun x' b =>
      if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) x' else 0
    ∃ cClip : Fin inp.n_v → ℝ,
      bandU0 hAsub q_in ha r β x = ∑ j ∈ smallClipSet core β hSmall hBig, cClip j • core.vHat j ∧
      (∀ j, j ∉ F → cClip j = 0) ∧
      (∑ j ∈ F, |cClip j| ≤ C_clip_l1) ∧
      (∀ b ∈ currBlk,
        zF x b - ∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j =
          ∑ j ∈ F, cClip j * core.data.Z b j) := by
  intro S F_idx F currBlk tF qTilde j_lam zF uClip
  have hspec := Classical.choose_spec (Classical.choose_spec
    (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
      S.eBand S.heBand_img S.childData0 qTilde (core.isSlowBand β) a_aux ha).2.2)
  refine ⟨Classical.choose (hspec.2.2.2.2.2 x hx0 hx1), ?_, Classical.choose_spec (hspec.2.2.2.2.2 x hx0 hx1)⟩
  unfold bandU0
  simp only [hSmall, Bool.false_eq_true, ↓reduceDIte, hBig, hx0, hx1, and_self]

/-- **Bridge 3 (Recursive Small Band)**: given child's rough/residual properties (when `1 ≤ retIdx.card`,
or unconditionally when `retIdx.card = 0`), verifies ALL `band_fill_and_perturb` prelim hypotheses AND
`bandU0` / `bandY` bounds (using the exact `ER_zero` cancellation on `E0`!)! -/
theorem rec_small_band_bridge {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hChild : ∀ hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card,
      let hSome := core.childInput_eq_some β hSmall hBig hRet
      let cinp := core.mkChildInput β hSmall hBig hRet
      let ch := children β cinp hSome
      let rch := r.childOf β hSome
      let qP := smallClipQPrime hAsub q_in ha r β hSmall hBig
      (∀ u : Fin cinp.n_v,
        (bandT cinp.q) ^ (-40 : ℝ) / (cinp.n_v : ℝ) ≤ NodeReply.marksAny rch u ∧
        NodeReply.marksAny rch u ≤ 1 - (bandT cinp.q) ^ (-40 : ℝ) / (cinp.n_v : ℝ)) ∧
      (∀ u₁ u₂ : Fin cinp.n_v, u₁ ≠ u₂ →
        (bandT cinp.q) ^ (-40 : ℝ) / (cinp.n_v : ℝ) ≤ |NodeReply.marksAny rch u₁ - NodeReply.marksAny rch u₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ u : Fin cinp.n_v, ((if NodeReply.marksAny rch u ≤ x then (1 : ℝ) else 0) - qP.eval u x) *
          childAux core a_aux β hSmall hBig hRet p u| ≤
          (bandT cinp.q) ^ (150 : ℝ) * (p.1 : ℝ) ^ 12) ∧
      (∀ u w : ℝ, 0 ≤ w →
        (((Finset.univ.filter fun i : Fin cinp.n_v => cinp.colClass i = 1).card : ℝ) * w ≤ (bandD cinp.q) ^ (-1 : ℝ)) →
        ((Finset.univ.filter fun i : Fin cinp.n_v => cinp.colClass i = 1 ∧
          u ≤ NodeReply.marksAny rch i ∧ NodeReply.marksAny rch i ≤ u + w).card : ℝ) ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        extStarNorm core.Ehat (ch.liftedErrorAny (fun u => (if NodeReply.marksAny rch u ≤ x then (1 : ℝ) else 0) - qP.eval u x)) ≤
          (bandT cinp.q) ^ (160 : ℝ) ∧
        ch.liftedErrorAny (fun u => (if NodeReply.marksAny rch u ≤ x then (1 : ℝ) else 0) - qP.eval u x) -
          (∑ u : Fin cinp.n_v, ((if NodeReply.marksAny rch u ≤ x then (1 : ℝ) else 0) - qP.eval u x) • cinp.cols u) ∈ cinp.K)) :
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let n_b := (core.bandCols β).card
    let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
    let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
    let isFinal := (core.D.bands β).nextStart.isNone
    let t0 := prelimMarks hAsub q_in ha r β
    (∀ j ∈ core.bandCols β, 0 < t0 j ∧ t0 j < 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      l2Norm (bandEta0 hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (12 : ℝ) ∧
      (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤ (inp.q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤ (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
    (∀ u : ℝ, (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ C_prelim_crowd) ∧
    (isFinal = false → ∀ c : Fin (2 ^ j_e),
      (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
        t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      bandU0 hAsub q_in ha r β x ∈ H_a ∧
      extStarNorm core.Ehat (bandU0 hAsub q_in ha r β x) ≤ 2 * C_clip_l1 ∧
      bandY hAsub q_in ha r β x ∈ H_e ∧
      extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ)) := by
  intro H_a H_e n_b E0 j_e isFinal t0
  let S := core.smallSetup β hSmall hBig
  let r_β : ℕ := ∑ i ∈ (core.D.bands β).groups, core.data.r i
  have hB_img : Finset.univ.image S.eBand = core.bandCols β := S.heBand_img
  have hnotL : (core.D.bands β).isLarge ≠ true := by rw [hSmall]; decide
  have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by linarith only [hq_big]
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT inp.q := bandT_ge_two_pow_100 inp.hq
  have hT_gt1 : 1 < bandT inp.q := by linarith only [hT_big, show (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
  have hM_pos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM inp.q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy inp.hq
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast core.bandCols_card_pos β
  -- Unpack `small_band_clip` specification cleanly (preserving exact decidability instances)!
  have hclip_all := small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
    S.eBand S.heBand_img S.childData0 (smallBandQTilde hAsub q_in r β) (core.isSlowBand β) a_aux ha
  have hclip_spec := Classical.choose_spec (Classical.choose_spec hclip_all.2.2)
  let F_idx : Finset (Fin n_b) :=
    if bandMeshH inp.q (core.D.bands β).winStart = 1 then ∅
    else Finset.univ.filter fun u : Fin n_b =>
      (S.childData0.nPre (S.childData0.groupOf u) : ℝ) < (bandM inp.q) ^ (-50 : ℝ) / bandMeshLam inp.q (core.D.bands β).winStart
  let F : Finset (Fin inp.n_v) := F_idx.image S.eBand
  have hret_eq_sdiff : Finset.univ \ F_idx = S.retIdx := S.hret_eq
  have hF_eq_smallClip : F = smallClipSet core β hSmall hBig := by
    ext j
    constructor
    · intro hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu_ret => ?_⟩, rfl⟩
      have hu_sd : u ∈ Finset.univ \ F_idx := hret_eq_sdiff.symm ▸ hu_ret
      exact (Finset.mem_sdiff.mp hu_sd).2 hu
    · intro hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      have hu_not : u ∉ S.retIdx := (Finset.mem_sdiff.mp hu).2
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      by_contra hu_notF
      exact hu_not (hret_eq_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notF⟩)
  have hF_sub : F ⊆ core.bandCols β := fun j hj => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    exact hB_img ▸ Finset.mem_image_of_mem S.eBand (Finset.mem_univ u)
  let currBlk : Finset (Fin core.data.k) := Finset.univ.filter fun b => core.data.blockOf b ∈ (core.D.bands β).groups
  let tF := Classical.choose hclip_all.2.2
  have htF_eq_def : tF = smallClipTF hAsub q_in ha r β hSmall hBig := rfl
  let qTilde := smallBandQTilde hAsub q_in r β
  let j_lam := bandMeshExpLam inp.q (core.D.bands β).winStart
  let zF : ℝ → Fin core.data.k → ℝ := fun x b =>
    ∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * core.data.Z b j
  let uClip : ℝ → Fin core.data.k → ℝ := fun x b =>
    if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) x else 0
  let qP_raw := Classical.choose (Classical.choose_spec hclip_all.2.2)
  have hqP_eval : ∀ (i : Fin S.retIdx.card) (x : ℝ),
      (smallClipQPrime hAsub q_in ha r β hSmall hBig).eval i x =
        qP_raw.eval ⟨i.1, S.hret_eq.symm ▸ i.2⟩ x := fun i x =>
    profilePackage_cast_eval S.hret_eq qP_raw i x
  have htF_sep := hclip_spec.1
  have htF_raw := hclip_spec.2.1
  have htF_slow := hclip_spec.2.2.1
  have hqP_eq_raw := hclip_spec.2.2.2.1
  have homit := hclip_spec.2.2.2.2.1
  classical
  -- Bijection between `S.retIdx.card` and `core.bandCols β \ F`!
  let eRet : Fin S.retIdx.card ↪ Fin n_b := (S.retIdx.orderEmbOfFin rfl).toEmbedding
  have hret_mem_sdiff : ∀ u : Fin S.retIdx.card, S.eBand (eRet u) ∈ core.bandCols β \ F := fun u => by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact hB_img ▸ Finset.mem_image_of_mem S.eBand (Finset.mem_univ _)
    · intro hmem
      obtain ⟨v, hvF, hvEq⟩ := Finset.mem_image.mp hmem
      have hveq : v = eRet u := S.eBand.injective hvEq
      have hu_ret : eRet u ∈ S.retIdx := Finset.orderEmbOfFin_mem S.retIdx rfl u
      have hu_sdiff : eRet u ∈ Finset.univ \ F_idx := hret_eq_sdiff.symm ▸ hu_ret
      exact (Finset.mem_sdiff.mp hu_sdiff).2 (hveq ▸ hvF)
  have hsdiff_eq_image : core.bandCols β \ F = Finset.univ.image (fun u : Fin S.retIdx.card => S.eBand (eRet u)) := by
    ext j; constructor
    · intro hj
      obtain ⟨hjB, hjnotF⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hB_img.symm ▸ hjB)
      have hv_not : v ∉ F_idx := fun hv => hjnotF (Finset.mem_image_of_mem S.eBand hv)
      have hv_ret : v ∈ S.retIdx := hret_eq_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not⟩
      let u := (S.retIdx.orderIsoOfFin rfl).symm ⟨v, hv_ret⟩
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      congr 1; exact congrArg Subtype.val ((S.retIdx.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv_ret⟩)
    · intro hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact hret_mem_sdiff u
  have hsum_ret : ∀ f : Fin inp.n_v → ℝ,
      (∑ j ∈ core.bandCols β \ F, f j) = ∑ u : Fin S.retIdx.card, f (S.eBand (eRet u)) := fun f => by
    rw [hsdiff_eq_image, Finset.sum_image]
    intro u₁ _ u₂ _ h; exact eRet.injective (S.eBand.injective h)
  have hsum_split : ∀ f : Fin inp.n_v → ℝ,
      (∑ j ∈ core.bandCols β, f j) = (∑ j ∈ F, f j) + ∑ j ∈ core.bandCols β \ F, f j := fun f =>
    (Finset.sum_sdiff hF_sub).symm.trans (add_comm _ _)
  -- Connect `t0` on `F` vs `bandCols β \ F`:
  have ht0_on_F : ∀ j ∈ F, t0 j = tF j := fun j hj => by
    have hjB : j ∈ core.bandCols β := hF_sub hj
    dsimp only [t0, prelimMarks]
    rw [dite_eq_left hjB, dite_eq_right hnotL, dite_eq_left hBig]
    by_cases hRet : 1 ≤ S.retIdx.card
    · rw [dite_eq_left hRet]
      have hno : ¬ ∃ u : Fin S.retIdx.card, S.eBand (eRet u) = j := by
        rintro ⟨u, rfl⟩; exact (Finset.mem_sdiff.mp (hret_mem_sdiff u)).2 hj
      rw [dite_eq_right hno, ← htF_eq_def]
    · rw [dite_eq_right hRet, ← htF_eq_def]
  have ht0_on_ret : ∀ (hRet : 1 ≤ S.retIdx.card) (u : Fin S.retIdx.card),
      t0 (S.eBand (eRet u)) = NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) u := fun hRet u => by
    have hjB : S.eBand (eRet u) ∈ core.bandCols β := (Finset.mem_sdiff.mp (hret_mem_sdiff u)).1
    dsimp only [t0, prelimMarks]
    rw [dite_eq_left hjB, dite_eq_right hnotL, dite_eq_left hBig, dite_eq_left hRet]
    have hex : ∃ u' : Fin S.retIdx.card, S.eBand (eRet u') = S.eBand (eRet u) := ⟨u, rfl⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = u := eRet.injective (S.eBand.injective hex.choose_spec)
    congr 1
  -- Exact `qPrime` formula indexed by `Fin S.retIdx.card`:
  have hqP_formula : ∀ (u : Fin S.retIdx.card) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (smallClipQPrime hAsub q_in ha r β hSmall hBig).eval u x =
        qTilde.eval (S.eBand (eRet u)) x - ∑ b ∈ currBlk, core.data.R (S.eBand (eRet u)) b * uClip x b := fun u x hx0 hx1 => by
    rw [hqP_eval]
    have h1 := hqP_eq_raw ⟨u.1, S.hret_eq.symm ▸ u.2⟩ x hx0 hx1
    have heRet_eq : S.eBand (((Finset.univ \ F_idx).orderEmbOfFin rfl).toEmbedding ⟨u.1, S.hret_eq.symm ▸ u.2⟩) =
        S.eBand (eRet u) := congrArg S.eBand (orderEmbOfFin_cast_eq hret_eq_sdiff u)
    refine h1.trans (congrArg₂ Sub.sub (congrArg (fun j => qTilde.eval j x) heRet_eq) ?_)
    exact Finset.sum_congr rfl fun b _ => congrArg₂ Mul.mul (congrArg (fun j => core.data.R j b) heRet_eq) rfl
  -- Child scale hierarchy: `(bandT r_β)^C ≤ q` and `bandD r_β ≤ q` for `C ≤ 10^{30}`!
  have hr1 : 1 ≤ r_β := by have := q_pos_of_largeBandDim S.hr_large; omega
  have hT_r_le_D_r : bandT r_β ≤ bandD r_β := by
    unfold bandT bandD
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hLr1 : (1 : ℝ) ≤ (bandL r_β : ℝ) := by
      have := bandL_ge_two_pow_30 S.hr_large
      have h1 : 1 ≤ 2 ^ 30 := by decide
      exact_mod_cast h1.trans this
    exact pow_le_pow_right₀ hLr1 (by decide : 4 ≤ 300)
  have hD_r_le_q : ∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (bandD r_β) ^ C ≤ (inp.q : ℝ) := fun C hC0 hC1 =>
    (hHier.2.2.2.2 r_β hr1 S.hr_lt.le).2 C hC0 hC1
  have hT_r_pow_le_q : ∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (bandT r_β) ^ C ≤ (inp.q : ℝ) := fun C hC0 hC1 =>
    (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hT_r_le_D_r hC0).trans (hD_r_le_q C hC0 hC1)
  -- `l2Norm (uClip x) ≤ T^3` for all `x ∈ [0, 1]`:
  have huClip_l2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → l2Norm (uClip x) ≤ (bandT inp.q) ^ (3 : ℝ) := fun x _ _ => by
    have hnode_le : ∀ k : Fin (2 ^ j_lam), l2Norm (zF (dyadicNode j_lam k)) ≤ (bandT inp.q) ^ (3 : ℝ) := fun k => by
      have hk0 : 0 ≤ dyadicNode j_lam k := by unfold dyadicNode; positivity
      have hk1 : dyadicNode j_lam k ≤ 1 := by
        unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast k.2.le
      exact (htF_raw (dyadicNode j_lam k) hk0 hk1).1
    have hpt : ∀ b : Fin core.data.k, |uClip x b| ≤
        |∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (zF (dyadicNode j_lam k) b - zF 0 b)| := fun b => by
      dsimp only [uClip]; split_ifs
      · unfold hatCtrlScalar; dsimp only
        have h0 : dyadicNode j_lam ⟨0, pow_pos (by decide) j_lam⟩ = 0 := by unfold dyadicNode; simp
        rw [h0]
      · rw [abs_zero]; exact abs_nonneg _
    have hvec : l2Norm (uClip x) ≤
        l2Norm (∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k • (zF (dyadicNode j_lam k) - zF 0)) := by
      unfold l2Norm l2NormSq
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun b _ => ?_)
      rw [← sq_abs (uClip x b),
        ← sq_abs ((∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k • (zF (dyadicNode j_lam k) - zF 0)) b)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := hpt b
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using this
    have hz0 : zF 0 = 0 := by
      ext b; dsimp only [zF]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : 0 < tF j := by
        have hne : F.Nonempty := ⟨j, hj⟩
        have h1 := (htF_sep hne).2.1 j hj
        have hpos : (0 : ℝ) < 1 / (150000 * (F.card : ℝ)) :=
          div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)))
        exact lt_of_lt_of_le hpos h1.1
      rw [ite_eq_right (not_le.mpr hlt), qTilde.eval_zero j, sub_self, zero_mul]
    have htri : l2Norm (∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k • (zF (dyadicNode j_lam k) - zF 0)) ≤
        ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * l2Norm (zF (dyadicNode j_lam k)) := by
      refine (l2Norm_sum_le_vec Finset.univ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [hz0, sub_zero]
      have hsm : ∀ (c : ℝ) (v : Fin core.data.k → ℝ), 0 ≤ c → l2Norm (c • v) = c * l2Norm v := fun c v hc => by
        unfold l2Norm l2NormSq
        have hsq : ∑ b : Fin core.data.k, (c * v b) ^ 2 = c ^ 2 * ∑ b : Fin core.data.k, (v b) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        simpa only [Pi.smul_apply, smul_eq_mul] using
          (by rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] : Real.sqrt (∑ b, (c * v b) ^ 2) = c * Real.sqrt (∑ b, (v b) ^ 2))
      exact le_of_eq (hsm _ _ (hatWeight_nonneg _ _ _))
    calc l2Norm (uClip x)
        ≤ ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * l2Norm (zF (dyadicNode j_lam k)) := hvec.trans htri
      _ ≤ ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (bandT inp.q) ^ (3 : ℝ) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hnode_le k) (hatWeight_nonneg _ _ _)
      _ = (bandT inp.q) ^ (3 : ℝ) := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
  -- Helper: `R j b' = 0` for `j ∉ bandCols β` when `b' ∈ currBlk`!
  have hR_zero_out : ∀ j : Fin inp.n_v, j ∉ core.bandCols β → ∀ b' ∈ currBlk, core.data.R j b' = 0 := fun j hj b' hb' => by
    refine core.data.R_block_diag j b' fun hEq => hj ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ (Finset.mem_filter.mp hb').2⟩
  -- Key `E0` cancellation identity on `bandCols β \ F`:
  -- `∑_{j ∈ bandCols \ F} (∑_{b' ∈ currBlk} R j b' * uClip x b') * E0 c j = - ∑_{j ∈ F} (∑_{b' ∈ currBlk} R j b' * uClip x b') * E0 c j`!
  have hE0_cancel : ∀ x c,
      (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) =
      -(∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) := fun x c => by
    have htot : (∑ j ∈ core.bandCols β, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) = 0 := by
      have hall : (∑ j ∈ core.bandCols β, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) =
          ∑ j : Fin inp.n_v, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finset.sum_eq_zero fun b' hb' => by rw [hR_zero_out j hj b' hb', zero_mul], zero_mul]
      rw [hall]
      calc ∑ j : Fin inp.n_v, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j
          = ∑ j : Fin inp.n_v, ∑ b' ∈ currBlk, uClip x b' * (core.data.E c j * core.data.R j b' / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b' _ => by unfold E0; ring
        _ = ∑ b' ∈ currBlk, uClip x b' * ((∑ j : Fin inp.n_v, core.data.E c j * core.data.R j b') / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by
              rw [← Finset.mul_sum, Finset.sum_div]
        _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [core.data.ER_zero c b', zero_div, mul_zero]
    rw [hsum_split] at htot
    linarith only [htot]
  -- Key `Z` identity on `bandCols β \ F`:
  -- `∑_{j ∈ bandCols \ F} (∑_{b' ∈ currBlk} R j b' * uClip x b') * Z b j = uClip x b - ∑_{j ∈ F} (∑_{b' ∈ currBlk} R j b' * uClip x b') * Z b j`!
  have hZ_cancel : ∀ x b,
      (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j) =
      uClip x b - ∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j := fun x b => by
    have htot : (∑ j ∈ core.bandCols β, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j) = uClip x b := by
      have hall : (∑ j ∈ core.bandCols β, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j) =
          ∑ j : Fin inp.n_v, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finset.sum_eq_zero fun b' hb' => by rw [hR_zero_out j hj b' hb', zero_mul], zero_mul]
      rw [hall]
      calc ∑ j : Fin inp.n_v, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j
          = ∑ b' ∈ currBlk, uClip x b' * (∑ j : Fin inp.n_v, core.data.Z b j * core.data.R j b') := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ b' ∈ currBlk, uClip x b' * (if b = b' then 1 else 0) :=
            Finset.sum_congr rfl fun b' _ => by rw [core.data.ZR_id b b']
        _ = if b ∈ currBlk then uClip x b else 0 := by simp
        _ = uClip x b := by dsimp only [uClip]; split_ifs <;> rfl
    rw [hsum_split] at htot
    linarith only [htot]
  -- Helper: bound child auxiliary sum `|∑ u, (1_{t_ch u ≤ x} - qP u x) * packBandAux p (eBand (eRet u))| ≤ q * p^12`!
  have hchild_pack_err : ∀ x, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
          (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p j| ≤
        (inp.q : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := fun x hx0 hx1 p => by
    rw [hsum_ret]
    by_cases hRet : 1 ≤ S.retIdx.card
    · have hch_p := (hChild hRet).2.2.1 x hx0 hx1 p
      have hEq : (∑ u : Fin S.retIdx.card, ((if t0 (S.eBand (eRet u)) ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval (S.eBand (eRet u)) x - ∑ b' ∈ currBlk, core.data.R (S.eBand (eRet u)) b' * uClip x b')) *
            packBandAux core a_aux p (S.eBand (eRet u))) =
          ∑ u : Fin (core.mkChildInput β hSmall hBig hRet).n_v,
            ((if NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) u ≤ x then (1 : ℝ) else 0) -
              (smallClipQPrime hAsub q_in ha r β hSmall hBig).eval u x) *
            childAux core a_aux β hSmall hBig hRet p u :=
        Finset.sum_congr rfl fun u _ => by rw [ht0_on_ret hRet u, hqP_formula u x hx0 hx1]; rfl
      rw [hEq]
      exact hch_p.trans (mul_le_mul_of_nonneg_right (hT_r_pow_le_q 150 (by norm_num) (by norm_num)) (by positivity))
    · have h0 : S.retIdx.card = 0 := by omega
      have hEmp : IsEmpty (Fin S.retIdx.card) := by rw [h0]; infer_instance
      rw [Finset.sum_eq_zero fun u _ => (hEmp.false u).elim, abs_zero]; positivity
  -- Bound `l2Norm (bandEta0)` ≤ `T^{12}` (reusable for both `ht0_raw` and `bandY` seminorm!):
  have hEta0_l2 : ∀ x, 0 ≤ x → x ≤ 1 → l2Norm (bandEta0 hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (12 : ℝ) := fun x hx0 hx1 => by
    -- Split `bandEta0 = zF + childZ - (uClip - omitZ)`!
    let childZ : Fin core.data.k → ℝ := fun b =>
      ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
        (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j
    let omitZ : Fin core.data.k → ℝ := fun b =>
      ∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j
    have heq_vec : bandEta0 hAsub q_in ha r β x = zF x + childZ + (-uClip x) + omitZ := by
      ext b; simp only [Pi.add_apply, Pi.neg_apply]
      unfold bandEta0; rw [hsum_split]
      have hFpart : (∑ j ∈ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) = zF x b :=
        Finset.sum_congr rfl fun j hj => by
          rw [ht0_on_F j hj, bandProf_small_eq hAsub q_in r β hSmall (hF_sub hj) x]
      have hRpart : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) =
          childZ b - (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [bandProf_small_eq hAsub q_in r β hSmall (Finset.mem_sdiff.mp hj).1 x]; ring
      rw [hFpart, hRpart, hZ_cancel x b]; ring
    have hchildZ_l2 : l2Norm childZ ≤ (bandT inp.q) ^ (11 : ℝ) := by
      have hcoord : ∀ b : Fin core.data.k, |childZ b| ≤ (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) * ((inp.q : ℝ) * (b.1 + 2 : ℝ) ^ (12 : ℕ)) := fun b => by
        let p : ℕ+ := ⟨b.1 + 2, by omega⟩
        have hp_eq : ∀ j, packBandAux core a_aux p j = core.data.Z b j / (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) := fun j => by
          unfold packBandAux
          rw [dite_eq_right (by dsimp only [p]; omega), dite_eq_left (by dsimp only [p]; have := b.2; omega)]
          congr 2
        have h1 := hchild_pack_err x hx0 hx1 p
        have hden : 0 < 4 * bandT inp.q * Real.sqrt (inp.q : ℝ) := by positivity
        have hsum_eq : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p j) =
            childZ b / (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) := by
          dsimp only [childZ]; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by rw [hp_eq j]; ring
        rw [hsum_eq, abs_div, abs_of_pos hden, div_le_iff₀ hden] at h1
        dsimp only [p] at h1; push_cast at h1; linarith only [h1]
      have hcoord2 : ∀ b : Fin core.data.k, |childZ b| ≤ 4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ) := fun b => by
        have hrt : Real.sqrt (inp.q : ℝ) ≤ (inp.q : ℝ) :=
          (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
        have hb : (b.1 : ℝ) + 2 ≤ 3 * (inp.q : ℝ) := by
          have : (b.1 : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast (lt_of_lt_of_le b.2 core.hk_le).le
          linarith only [this, hq_big]
        calc |childZ b| ≤ (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) * ((inp.q : ℝ) * (b.1 + 2 : ℝ) ^ (12 : ℕ)) := hcoord b
          _ ≤ (4 * bandT inp.q * (inp.q : ℝ)) * ((inp.q : ℝ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) := by gcongr
          _ = 4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ) := by ring
      have hnorm : l2Norm childZ ≤ Real.sqrt (2 * (inp.q : ℝ)) * (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) := by
        unfold l2Norm l2NormSq
        have hs : ∑ b : Fin core.data.k, (childZ b) ^ 2 ≤
            (2 * (inp.q : ℝ)) * (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ^ 2 := by
          calc ∑ b : Fin core.data.k, (childZ b) ^ 2
              ≤ ∑ _b : Fin core.data.k, (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ^ 2 :=
                Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord2 b) 2
            _ = (core.data.k : ℝ) * (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (2 * (inp.q : ℝ)) * (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ^ 2 := by
                have : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
                exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hpow_T : Real.sqrt (2 * (inp.q : ℝ)) * (4 * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ≤ (bandT inp.q) ^ (10 : ℝ) := by
        have hrt : Real.sqrt (2 * (inp.q : ℝ)) ≤ 2 * (inp.q : ℝ) :=
          (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq (by positivity))
        have h1 : Real.sqrt (2 * (inp.q : ℝ)) * (4 * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) ≤ (inp.q : ℝ) ^ (18 : ℝ) := by
          rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc _ ≤ (2 * (inp.q : ℝ)) * (4 * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) := by gcongr
            _ = (8 * (3 : ℝ) ^ (12 : ℕ)) * (inp.q : ℝ) ^ (15 : ℕ) := by ring
            _ ≤ (inp.q : ℝ) ^ (3 : ℕ) * (inp.q : ℝ) ^ (15 : ℕ) := by
                gcongr; exact (by norm_num : (8 : ℝ) * (3 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 3)
            _ = (inp.q : ℝ) ^ (18 : ℕ) := by ring
        exact h1.trans ((hHier.1 18 (by norm_num) (by norm_num)).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
      calc l2Norm childZ
          ≤ bandT inp.q * (Real.sqrt (2 * (inp.q : ℝ)) * (4 * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ))) := by
            linarith only [hnorm, show Real.sqrt (2 * (inp.q : ℝ)) * (4 * bandT inp.q * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ)) =
              bandT inp.q * (Real.sqrt (2 * (inp.q : ℝ)) * (4 * (inp.q : ℝ) ^ (2 : ℕ) * (3 * (inp.q : ℝ)) ^ (12 : ℕ))) by ring]
        _ ≤ bandT inp.q * (bandT inp.q) ^ (10 : ℝ) := by gcongr
        _ = (bandT inp.q) ^ (11 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
            rw [← Real.rpow_add hT_pos]; norm_num
    have homit_l2 : l2Norm omitZ ≤ 1 := by
      have h1 := (homit x hx0 hx1).1
      have hMle1 : (bandM inp.q) ^ (-500 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)).trans_eq (Real.rpow_zero _)
      exact (le_add_of_nonneg_right (l2Norm_nonneg _)).trans (h1.trans hMle1)
    have hneg_u : l2Norm (-uClip x) = l2Norm (uClip x) := by unfold l2Norm l2NormSq; simp
    have htri : l2Norm (bandEta0 hAsub q_in ha r β x) ≤
        l2Norm (zF x) + l2Norm childZ + l2Norm (uClip x) + l2Norm omitZ := by
      rw [heq_vec]
      calc l2Norm (zF x + childZ + -uClip x + omitZ)
          ≤ l2Norm (zF x + childZ + -uClip x) + l2Norm omitZ := l2Norm_add_le_vec (zF x + childZ + -uClip x) omitZ
        _ ≤ l2Norm (zF x + childZ) + l2Norm (-uClip x) + l2Norm omitZ :=
            add_le_add (l2Norm_add_le_vec (zF x + childZ) (-uClip x)) le_rfl
        _ ≤ l2Norm (zF x) + l2Norm childZ + l2Norm (-uClip x) + l2Norm omitZ :=
            add_le_add (add_le_add (l2Norm_add_le_vec (zF x) childZ) le_rfl) le_rfl
        _ = l2Norm (zF x) + l2Norm childZ + l2Norm (uClip x) + l2Norm omitZ := by rw [hneg_u]
    have h3 : (bandT inp.q) ^ (3 : ℝ) ≤ (bandT inp.q) ^ (11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    have h1 : (1 : ℝ) ≤ (bandT inp.q) ^ (11 : ℝ) := (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
    have h4T : 4 * (bandT inp.q) ^ (11 : ℝ) ≤ (bandT inp.q) ^ (12 : ℝ) := by
      have hT4 : (4 : ℝ) ≤ bandT inp.q := by linarith only [hT_big, show (4 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
      calc 4 * (bandT inp.q) ^ (11 : ℝ) ≤ bandT inp.q * (bandT inp.q) ^ (11 : ℝ) := by gcongr
        _ = (bandT inp.q) ^ (12 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
            rw [← Real.rpow_add hT_pos]; norm_num
    have hzF_le : l2Norm (zF x) ≤ (bandT inp.q) ^ (3 : ℝ) := (htF_raw x hx0 hx1).1
    linarith only [htri, hzF_le, hchildZ_l2, huClip_l2 x hx0 hx1, homit_l2, h3, h1, h4T]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `0 < t0 j < 1`
    intro j hj
    by_cases hjF : j ∈ F
    · rw [ht0_on_F j hjF]
      have hne : F.Nonempty := ⟨j, hjF⟩
      have h1 := (htF_sep hne).2.1 j hjF
      have hpos : (0 : ℝ) < 1 / (150000 * (F.card : ℝ)) :=
        div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)))
      exact ⟨lt_of_lt_of_le hpos h1.1, lt_of_le_of_lt h1.2 (sub_lt_self 1 hpos)⟩
    · have hjs : j ∈ core.bandCols β \ F := Finset.mem_sdiff.mpr ⟨hj, hjF⟩
      rw [hsdiff_eq_image] at hjs
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hjs
      have hRet : 1 ≤ S.retIdx.card := Nat.pos_of_ne_zero (fun h0 => by have := u.2; omega)
      rw [ht0_on_ret hRet u]
      have h1 := (hChild hRet).1 u
      have hpos : (0 : ℝ) < (bandT (core.mkChildInput β hSmall hBig hRet).q) ^ (-40 : ℝ) /
          ((core.mkChildInput β hSmall hBig hRet).n_v : ℝ) := by
        have hT_r_pos : 0 < bandT r_β := bandT_pos
        have hnv : (0 : ℝ) < (S.retIdx.card : ℝ) := by exact_mod_cast hRet
        exact div_pos (Real.rpow_pos_of_pos hT_r_pos _) hnv
      exact ⟨by linarith only [h1.1, hpos], by linarith only [h1.2, hpos]⟩
  · -- (2) `ht0_raw` (`Z`, `E0`, `a_aux`)
    intro x hx0 hx1
    refine ⟨hEta0_l2 x hx0 hx1, fun c => ?_, fun p => ?_⟩
    · -- `E0`: `zF` (`≤ q^{30}`) + child (`≤ q * (2+k+c)^{12}`) + omitted (`≤ M^{-500} ≤ 1`) ≤ `q^{110}`!
      let p : ℕ+ := ⟨2 + core.data.k + c.1, by omega⟩
      have hp_eq : ∀ j, packBandAux core a_aux p j = E0 c j := fun j => by
        unfold packBandAux E0
        rw [dite_eq_right (by dsimp only [p]; omega), dite_eq_right (by dsimp only [p]; omega),
          dite_eq_left (by dsimp only [p]; have := c.2; omega)]
        congr 2; exact Fin.ext (by dsimp only [p]; omega)
      have hsplit : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j) =
          (∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j) +
          (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p j) +
          (∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) := by
        rw [hsum_split]
        have hF_eq' : (∑ j ∈ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j) =
            ∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j :=
          Finset.sum_congr rfl fun j hj => by rw [ht0_on_F j hj, bandProf_small_eq hAsub q_in r β hSmall (hF_sub hj) x]
        have hR_eq' : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j) =
            (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p j) -
            (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => by
            rw [bandProf_small_eq hAsub q_in r β hSmall (Finset.mem_sdiff.mp hj).1 x, hp_eq j]; ring
        rw [hF_eq', hR_eq', hE0_cancel x c]; ring
      rw [hsplit]
      have h1 := (htF_raw x hx0 hx1).2.1 c
      have h2 := hchild_pack_err x hx0 hx1 p
      have h3 : |∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j| ≤ 1 := by
        have hcoord : |∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j| ≤
            l2Norm (fun c' => ∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c' j) := by
          rw [← Real.sqrt_sq_eq_abs]; unfold l2Norm l2NormSq
          exact Real.sqrt_le_sqrt (Finset.single_le_sum
            (f := fun c' => (∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c' j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ c))
        have hMle1 : (bandM inp.q) ^ (-500 : ℝ) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)).trans_eq (Real.rpow_zero _)
        exact hcoord.trans ((le_add_of_nonneg_left (l2Norm_nonneg _)).trans ((homit x hx0 hx1).1.trans hMle1))
      have h2_le : (inp.q : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) ≤ (inp.q : ℝ) ^ (20 : ℕ) := by
        have hp_le : (p.1 : ℝ) ≤ 4 * (inp.q : ℝ) := by
          have hk_r : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
          have hc_r : (c.1 : ℝ) ≤ (inp.q : ℝ) := by exact_mod_cast c.2.le
          dsimp only [p]; push_cast; linarith only [hk_r, hc_r, hq_big]
        calc (inp.q : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) ≤ (inp.q : ℝ) * (4 * (inp.q : ℝ)) ^ (12 : ℕ) := by gcongr
          _ = (4 : ℝ) ^ (12 : ℕ) * (inp.q : ℝ) ^ (13 : ℕ) := by ring
          _ ≤ (inp.q : ℝ) ^ (7 : ℕ) * (inp.q : ℝ) ^ (13 : ℕ) := by
              gcongr; exact (by norm_num : (4 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (7 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 7)
          _ = (inp.q : ℝ) ^ (20 : ℕ) := by ring
      have htri : |((∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j) +
            (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p j)) +
          (∑ j ∈ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * E0 c j)| ≤
          (inp.q : ℝ) ^ (30 : ℕ) + (inp.q : ℝ) ^ (20 : ℕ) + 1 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 (h2.trans h2_le))) h3)
      have hq30 : (inp.q : ℝ) ^ (30 : ℕ) + (inp.q : ℝ) ^ (20 : ℕ) + 1 ≤ (inp.q : ℝ) ^ (110 : ℕ) := by
        have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by linarith only [hq_big]
        have h20 : (inp.q : ℝ) ^ (20 : ℕ) ≤ (inp.q : ℝ) ^ (30 : ℕ) := pow_le_pow_right₀ hq1 (by decide)
        have h1' : (1 : ℝ) ≤ (inp.q : ℝ) ^ (30 : ℕ) := one_le_pow₀ hq1
        have h3q : 3 * (inp.q : ℝ) ^ (30 : ℕ) ≤ (inp.q : ℝ) ^ (110 : ℕ) := by
          have h3 : (3 : ℝ) ≤ (inp.q : ℝ) ^ (80 : ℕ) := (by linarith only [hq_big] : (3 : ℝ) ≤ (inp.q : ℝ)).trans
            ((pow_one _).symm.trans_le (pow_le_pow_right₀ hq1 (by decide)))
          calc 3 * (inp.q : ℝ) ^ (30 : ℕ) ≤ (inp.q : ℝ) ^ (80 : ℕ) * (inp.q : ℝ) ^ (30 : ℕ) := by gcongr
            _ = (inp.q : ℝ) ^ (110 : ℕ) := by ring
        linarith only [h20, h1', h3q]
      exact htri.trans hq30
    · -- `a_aux p`: `zF` (`≤ q^{30} p^{12}`) + child (`≤ q (4 q p)^{12}`) + shift (`≤ T^5`) ≤ `T^{12} p^{12}`!
      let p' : ℕ+ := ⟨1 + core.data.k + inp.q + p.1, by have := p.2; omega⟩
      have hp_eq : ∀ j, packBandAux core a_aux p' j = a_aux p j := fun j => by
        unfold packBandAux
        rw [dite_eq_right (by dsimp only [p']; have := p.2; omega),
          dite_eq_right (by dsimp only [p']; have := p.2; omega),
          dite_eq_right (by dsimp only [p']; have := p.2; omega)]
        congr 1; exact Subtype.ext (by dsimp only [p']; omega)
      have hsplit : (∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j) =
          (∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j) +
          (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p' j) -
          (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * a_aux p j) := by
        rw [hsum_split]
        have hF_eq' : (∑ j ∈ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j) =
            ∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j :=
          Finset.sum_congr rfl fun j hj => by rw [ht0_on_F j hj, bandProf_small_eq hAsub q_in r β hSmall (hF_sub hj) x]
        have hR_eq' : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j) =
            (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p' j) -
            (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * a_aux p j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => by
            rw [bandProf_small_eq hAsub q_in r β hSmall (Finset.mem_sdiff.mp hj).1 x, hp_eq j]; ring
        rw [hF_eq', hR_eq']; ring
      rw [hsplit]
      have h1 := (htF_raw x hx0 hx1).2.2 p
      have h2 := hchild_pack_err x hx0 hx1 p'
      have h3 := (homit x hx0 hx1).2 (a_aux p) (ha p)
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
      have hp12 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ hp1
      have h2_le : (inp.q : ℝ) * (p'.1 : ℝ) ^ (12 : ℕ) ≤ (inp.q : ℝ) ^ (30 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := by
        have hp'_le : (p'.1 : ℝ) ≤ (5 * (inp.q : ℝ)) * (p.1 : ℝ) := by
          have hk_r : (core.data.k : ℝ) ≤ 2 * (inp.q : ℝ) := by exact_mod_cast core.hk_le
          dsimp only [p']; push_cast; nlinarith only [hk_r, hp1, hq_big]
        calc (inp.q : ℝ) * (p'.1 : ℝ) ^ (12 : ℕ)
            ≤ (inp.q : ℝ) * ((5 * (inp.q : ℝ)) * (p.1 : ℝ)) ^ (12 : ℕ) := by gcongr
          _ = ((5 : ℝ) ^ (12 : ℕ) * (inp.q : ℝ) ^ (13 : ℕ)) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
          _ ≤ ((inp.q : ℝ) ^ (17 : ℕ) * (inp.q : ℝ) ^ (13 : ℕ)) * (p.1 : ℝ) ^ (12 : ℕ) := by
              gcongr; exact (by norm_num : (5 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (17 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 17)
          _ = (inp.q : ℝ) ^ (30 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
      have hq30_T : (inp.q : ℝ) ^ (30 : ℕ) ≤ bandT inp.q := by
        rw [show (inp.q : ℝ) ^ (30 : ℕ) = (inp.q : ℝ) ^ (30 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        exact hHier.1 30 (by norm_num) (by norm_num)
      have htri : |((∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j) +
            (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p' j)) -
          (∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * a_aux p j)| ≤
          (bandT inp.q + bandT inp.q + (bandT inp.q) ^ (5 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by
        calc _ ≤ |(∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j) +
              (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
                (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * packBandAux core a_aux p' j)| +
            |∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * a_aux p j| := abs_sub _ _
          _ ≤ (bandT inp.q * (p.1 : ℝ) ^ (12 : ℕ) + bandT inp.q * (p.1 : ℝ) ^ (12 : ℕ)) + (bandT inp.q) ^ (5 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
              refine add_le_add ((abs_add_le _ _).trans (add_le_add (h1.trans (by gcongr)) ((h2.trans h2_le).trans (by gcongr)))) ?_
              exact h3.trans (le_mul_of_one_le_right (by positivity) hp12)
          _ = _ := by ring
      have hT5_12 : bandT inp.q + bandT inp.q + (bandT inp.q) ^ (5 : ℝ) ≤ (bandT inp.q) ^ (12 : ℝ) := by
        have h1_5 : bandT inp.q ≤ (bandT inp.q) ^ (5 : ℝ) :=
          (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
        have h3_12 : 3 * (bandT inp.q) ^ (5 : ℝ) ≤ (bandT inp.q) ^ (12 : ℝ) := by
          have h3 : (3 : ℝ) ≤ (bandT inp.q) ^ (7 : ℝ) :=
            (by linarith only [hT_big, show (3 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num] : (3 : ℝ) ≤ bandT inp.q).trans
              ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
          calc 3 * (bandT inp.q) ^ (5 : ℝ) ≤ (bandT inp.q) ^ (7 : ℝ) * (bandT inp.q) ^ (5 : ℝ) := by gcongr
            _ = (bandT inp.q) ^ (12 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        linarith only [h1_5, h3_12]
      exact htri.trans (mul_le_mul_of_nonneg_right hT5_12 (by positivity))
  · -- (3) Crowding `≤ 2 ≤ C_prelim_crowd` (`≤ 1` in `F` + `≤ 1` in `bandCols \ F`)!
    intro u
    have hF_le1 : (F.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      obtain ⟨h1m, h1l, h1r⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨h2m, h2l, h2r⟩ := Finset.mem_filter.mp hj₂
      have hneF : F.Nonempty := ⟨j₁, h1m⟩
      have hsep : 1 / (150000 * (F.card : ℝ)) ≤ |t0 j₁ - t0 j₂| := by
        rw [ht0_on_F j₁ h1m, ht0_on_F j₂ h2m]
        exact (htF_sep hneF).2.2 j₁ h1m j₂ h2m hne
      have habs : |t0 j₁ - t0 j₂| ≤ (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) :=
        abs_le.mpr ⟨by linarith only [h1l, h2r], by linarith only [h1r, h2l]⟩
      have hF_le_nb : (F.card : ℝ) ≤ (n_b : ℝ) := by exact_mod_cast Finset.card_le_card hF_sub
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hneF
      have hT150 : (bandT inp.q) ^ (-1 : ℝ) < 1 / 150000 := by
        rw [Real.rpow_neg_one, inv_lt_comm₀ hT_pos (by norm_num), one_div, inv_inv]
        linarith only [hT_big, show (150000 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
      have hlt : (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) < 1 / (150000 * (F.card : ℝ)) := by
        calc (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)
            < (1 / 150000) / (n_b : ℝ) := div_lt_div_of_pos_right hT150 hnb_pos
          _ ≤ (1 / 150000) / (F.card : ℝ) := div_le_div_of_nonneg_left (by norm_num) hF_pos hF_le_nb
          _ = 1 / (150000 * (F.card : ℝ)) := by ring
      linarith only [hsep, habs, hlt]
    have hR_le1 : ((core.bandCols β \ F).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      obtain ⟨h1m, h1l, h1r⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨h2m, h2l, h2r⟩ := Finset.mem_filter.mp hj₂
      rw [hsdiff_eq_image] at h1m h2m
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1m
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2m
      have hRet : 1 ≤ S.retIdx.card := Nat.pos_of_ne_zero (fun h0 => by have := u₁.2; omega)
      have hu_ne : u₁ ≠ u₂ := fun h => hne (by rw [h])
      have hsep := (hChild hRet).2.1 u₁ u₂ hu_ne
      rw [← ht0_on_ret hRet u₁, ← ht0_on_ret hRet u₂] at hsep
      change (bandT r_β) ^ (-40 : ℝ) / (S.retIdx.card : ℝ) ≤ |t0 (S.eBand (eRet u₁)) - t0 (S.eBand (eRet u₂))| at hsep
      have habs : |t0 (S.eBand (eRet u₁)) - t0 (S.eBand (eRet u₂))| ≤ (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) :=
        abs_le.mpr ⟨by linarith only [h1l, h2r], by linarith only [h1r, h2l]⟩
      have hret_le_nb : (S.retIdx.card : ℝ) ≤ (n_b : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.subset_univ S.retIdx)).trans_eq (by simp; rfl)
      have hret_pos : (0 : ℝ) < (S.retIdx.card : ℝ) := by exact_mod_cast hRet
      have hTr_lt : (bandT inp.q) ^ (-1 : ℝ) < (bandT r_β) ^ (-40 : ℝ) := by
        have hTr40 : (bandT r_β) ^ (40 : ℝ) < bandT inp.q := by
          have h1 := hT_r_pow_le_q 40 (by norm_num) (by norm_num)
          have hq_lt_T : (inp.q : ℝ) < bandT inp.q := by
            have hq2 := hHier.1 2 (by norm_num) (by norm_num)
            have hlt : (inp.q : ℝ) < (inp.q : ℝ) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith only [hq_big]
            exact hlt.trans_le hq2
          exact h1.trans_lt hq_lt_T
        have hTr_pos : 0 < bandT r_β := bandT_pos
        have hTr40_pos : 0 < (bandT r_β) ^ (40 : ℝ) := Real.rpow_pos_of_pos hTr_pos _
        rw [Real.rpow_neg hT_pos.le, Real.rpow_one, Real.rpow_neg hTr_pos.le]
        exact inv_strictAnti₀ hTr40_pos hTr40
      have hlt : (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ) < (bandT r_β) ^ (-40 : ℝ) / (S.retIdx.card : ℝ) := by
        calc (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)
            < (bandT r_β) ^ (-40 : ℝ) / (n_b : ℝ) := div_lt_div_of_pos_right hTr_lt hnb_pos
          _ ≤ (bandT r_β) ^ (-40 : ℝ) / (S.retIdx.card : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt bandT_pos) _) hret_pos hret_le_nb
      linarith only [hsep, habs, hlt]
    have hsplit_c : ((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤
        (F.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card +
        ((core.bandCols β \ F).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card := by
      have hsub : (core.bandCols β).filter (fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)) ⊆
          (F.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)) ∪
          ((core.bandCols β \ F).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)) := fun j hj => by
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
        by_cases hjF : j ∈ F
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjF, hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm, hjF⟩, hp⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ 2 := by
      have h12 : (F.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card +
          ((core.bandCols β \ F).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / (n_b : ℝ)).card ≤ 2 :=
        Nat.add_le_add hF_le1 hR_le1
      exact_mod_cast (hsplit_c.trans h12)
    unfold C_prelim_crowd; linarith only [h2]
  · -- (4) Slow cell count `≤ C_direct_dist + 1 ≤ C_slow_cell`!
    intro hnotFin c
    cases hnxt : (core.D.bands β).nextStart with
    | none => simp [isFinal, hnxt] at hnotFin
    | some e =>
        have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
        have hsm := band_slow_count_small core β
        dsimp only at hsm; rw [hnxt] at hsm; dsimp only at hsm; rw [← hje_eq] at hsm
        have hM200_le_invq : 4 * (bandM inp.q) ^ (-200 : ℝ) ≤ (inp.q : ℝ) ^ (-1 : ℝ) := by
          have hqM : 4 * (inp.q : ℝ) ≤ (bandM inp.q) ^ (200 : ℝ) := by
            have h1 : 4 * (inp.q : ℝ) ≤ (inp.q : ℝ) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith only [hq_big]
            have h2 := hHier.1 2 (by norm_num) (by norm_num)
            have h3 : bandT inp.q ≤ bandM inp.q := by simpa using hHier.2.1 1 (by norm_num) (by norm_num)
            have h4 : bandM inp.q ≤ (bandM inp.q) ^ (200 : ℝ) :=
              (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))
            exact h1.trans (h2.trans (h3.trans h4))
          rw [Real.rpow_neg hM_pos.le, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc (4 : ℝ) = (inp.q : ℝ)⁻¹ * (4 * (inp.q : ℝ)) := by field_simp
            _ ≤ (inp.q : ℝ)⁻¹ * (bandM inp.q) ^ (200 : ℝ) := by gcongr
        have hF_slow : ((F.filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_direct_dist := by
          have hmw : ((F.filter fun j => core.isSlowBand β j = true).card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) ≤ 1 := by
            have hsub : F.filter (fun j => core.isSlowBand β j = true) ⊆
                (core.bandCols β).filter (fun j => core.isSlowBand β j = true) :=
              Finset.filter_subset_filter _ hF_sub
            have hle : ((F.filter fun j => core.isSlowBand β j = true).card : ℝ) ≤
                (((core.bandCols β).filter fun j => core.isSlowBand β j = true).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            have hinv1 : (inp.q : ℝ) ^ (-1 : ℝ) ≤ 1 :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_big]) (by norm_num)).trans_eq (Real.rpow_zero _)
            exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (hsm.trans (hM200_le_invq.trans hinv1))
          have hsub : F.filter (fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
                t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) ⊆
              F.filter (fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c ≤ tF j ∧
                tF j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) := fun j hj => by
            obtain ⟨hm, hs, hl, hr⟩ := Finset.mem_filter.mp hj
            rw [ht0_on_F j hm] at hl hr
            exact Finset.mem_filter.mpr ⟨hm, hs, hl.le, hr⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (htF_slow (dyadicNode j_e c) _ (by positivity) hmw)
        have hR_slow : (((core.bandCols β \ F).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ 1 := by
          by_cases hRet : 1 ≤ S.retIdx.card
          · have hD_le_q : bandD r_β ≤ (inp.q : ℝ) := by simpa using hD_r_le_q 1 (by norm_num) (by norm_num)
            have hinvq_le_invD : (inp.q : ℝ) ^ (-1 : ℝ) ≤ (bandD r_β) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, Real.rpow_neg_one]
              exact inv_anti₀ (by unfold bandD; positivity) hD_le_q
            have hdist_le : ((Finset.univ.filter fun i : Fin (core.mkChildInput β hSmall hBig hRet).n_v =>
                  (core.mkChildInput β hSmall hBig hRet).colClass i = 1).card : ℝ) ≤
                (((core.bandCols β).filter fun j => core.isSlowBand β j = true).card : ℝ) := by
              have hcard : (Finset.univ.filter fun i : Fin S.retIdx.card =>
                    (if core.isSlowBand β (S.eBand (eRet i)) then (1 : Fin 2) else 0) = 1).card ≤
                  ((core.bandCols β).filter fun j => core.isSlowBand β j = true).card := by
                refine Finset.card_le_card_of_injOn (fun i => S.eBand (eRet i)) (fun i hi => ?_)
                  (fun i₁ _ i₂ _ h => eRet.injective (S.eBand.injective h))
                have hcls := (Finset.mem_filter.mp hi).2
                have hslow : core.isSlowBand β (S.eBand (eRet i)) = true := by
                  by_contra hf
                  have : core.isSlowBand β (S.eBand (eRet i)) = false := Bool.eq_false_iff.mpr hf
                  rw [this] at hcls; exact absurd hcls (by decide)
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hret_mem_sdiff i)).1, hslow⟩
              exact_mod_cast hcard
            have hmw_ch : ((Finset.univ.filter fun i : Fin (core.mkChildInput β hSmall hBig hRet).n_v =>
                  (core.mkChildInput β hSmall hBig hRet).colClass i = 1).card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) ≤
                (bandD (core.mkChildInput β hSmall hBig hRet).q) ^ (-1 : ℝ) :=
              (mul_le_mul_of_nonneg_right hdist_le (by positivity)).trans (hsm.trans (hM200_le_invq.trans hinvq_le_invD))
            have hch1 := (hChild hRet).2.2.2.1 (dyadicNode j_e c) _ (by positivity) hmw_ch
            have hcnt : ((core.bandCols β \ F).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
                  t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card ≤
                (Finset.univ.filter fun i : Fin (core.mkChildInput β hSmall hBig hRet).n_v =>
                  (core.mkChildInput β hSmall hBig hRet).colClass i = 1 ∧
                  dyadicNode j_e c ≤ NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) i ∧
                  NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) i ≤
                    dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card := by
              refine Finset.card_le_card_of_injOn
                (fun j => if hj : j ∈ core.bandCols β \ F then (Finset.mem_image.mp (hsdiff_eq_image ▸ hj)).choose else ⟨0, hRet⟩)
                (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_)
              · obtain ⟨hm, hs, hl, hr⟩ := Finset.mem_filter.mp hj
                dsimp only
                rw [dite_eq_left hm]
                let u_ch : Fin S.retIdx.card := (Finset.mem_image.mp (hsdiff_eq_image ▸ hm)).choose
                have hspec_u : S.eBand (eRet u_ch) = j := (Finset.mem_image.mp (hsdiff_eq_image ▸ hm)).choose_spec.2
                rw [Finset.mem_coe, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                · change (if core.isSlowBand β (S.eBand (eRet u_ch)) then (1 : Fin 2) else 0) = 1
                  rw [hspec_u, hs]; rfl
                · change dyadicNode j_e c ≤ NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) u_ch
                  rw [← ht0_on_ret hRet u_ch, hspec_u]; exact hl.le
                · change NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) u_ch ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))
                  rw [← ht0_on_ret hRet u_ch, hspec_u]; exact hr
              · have hm1 := (Finset.mem_filter.mp hj₁).1
                have hm2 := (Finset.mem_filter.mp hj₂).1
                dsimp only at heq
                rw [dite_eq_left hm1, dite_eq_left hm2] at heq
                have hs1 := (Finset.mem_image.mp (hsdiff_eq_image ▸ hm1)).choose_spec.2
                have hs2 := (Finset.mem_image.mp (hsdiff_eq_image ▸ hm2)).choose_spec.2
                exact hs1.symm.trans ((congrArg (fun u => S.eBand (eRet u)) heq).trans hs2)
            exact (by exact_mod_cast hcnt : (_ : ℝ) ≤ _).trans hch1
          · have h0 : S.retIdx.card = 0 := Nat.eq_zero_of_not_pos hRet
            have hemp : core.bandCols β \ F = ∅ := by
              rw [hsdiff_eq_image]; have : IsEmpty (Fin S.retIdx.card) := by rw [h0]; infer_instance
              simp
            rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]; norm_num
        have htot : (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤
            ((F.filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) +
            (((core.bandCols β \ F).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
              t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) := by
          have hsub : (core.bandCols β).filter (fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
                t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) ⊆
              (F.filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
                t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) ∪
              ((core.bandCols β \ F).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
                t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) := fun j hj => by
            obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
            by_cases hjF : j ∈ F
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjF, hp⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm, hjF⟩, hp⟩)
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        unfold C_slow_cell; linarith only [htot, hF_slow, hR_slow]
  · -- (5) `bandU0` (`∈ H_a`, `extStarNorm ≤ 2 * C_clip_l1`) and `bandY` (`∈ H_e`, `extSeminorm ≤ T^{17}`)!
    intro x hx0 hx1
    obtain ⟨cClip, hU0_eq0, _, hcClip_l1, hcClip_Z⟩ := bandU0_rec_spec hAsub q_in ha r β hSmall hBig hx0 hx1
    have hU0_eq : bandU0 hAsub q_in ha r β x = ∑ j ∈ F, cClip j • core.vHat j := by
      rwa [← hF_eq_smallClip] at hU0_eq0
    have hU0_Ha : bandU0 hAsub q_in ha r β x ∈ H_a := by
      rw [hU0_eq]
      exact Submodule.sum_mem H_a fun j hj => Submodule.smul_mem H_a _ (core.vHat_mem_bandHa β (hF_sub hj))
    have hU0_norm : extStarNorm core.Ehat (bandU0 hAsub q_in ha r β x) ≤ 2 * C_clip_l1 := by
      rw [hU0_eq]
      have htri : extStarNorm core.Ehat (∑ j ∈ F, cClip j • core.vHat j) ≤
          ∑ j ∈ F, |cClip j| * extStarNorm core.Ehat (core.vHat j) := by
        have hsum_le : ∀ (s : Finset (Fin inp.n_v)),
            extStarNorm core.Ehat (∑ j ∈ s, cClip j • core.vHat j) ≤
              ∑ j ∈ s, |cClip j| * extStarNorm core.Ehat (core.vHat j) := by
          intro s; induction s using Finset.induction_on with
          | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              have h0 : extStarNorm core.Ehat 0 = 0 := by simpa using (extStarNorm_props core.Ehat).2.1 (0 : ℝ) 0
              rw [h0]
          | insert a s ha_s ih =>
              rw [Finset.sum_insert ha_s, Finset.sum_insert ha_s]
              exact ((extStarNorm_props core.Ehat).2.2.1 _ _).trans
                (add_le_add (by rw [(extStarNorm_props core.Ehat).2.1]) ih)
        exact hsum_le F
      calc extStarNorm core.Ehat (∑ j ∈ F, cClip j • core.vHat j)
          ≤ ∑ j ∈ F, |cClip j| * extStarNorm core.Ehat (core.vHat j) := htri
        _ ≤ ∑ j ∈ F, |cClip j| * 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (core.vHat_norm_le_two j) (abs_nonneg _)
        _ = 2 * ∑ j ∈ F, |cClip j| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ 2 * C_clip_l1 := mul_le_mul_of_nonneg_left hcClip_l1 (by norm_num)
    -- Show `bandTermW` agrees modulo `H_e` with `∑ u, (1_{t_ch u ≤ x} - qP u x) • vHat (eBand (eRet u))`,
    -- AND has `extStarNorm core.Ehat (bandTermW ... x) ≤ q`!
    have hW_props :
        (bandTermW hAsub q_in ha r β x -
          ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) • core.vHat j) ∈ H_e ∧
        extStarNorm core.Ehat (bandTermW hAsub q_in ha r β x) ≤ (inp.q : ℝ) := by
      unfold bandTermW
      simp only [hSmall, Bool.false_eq_true, ↓reduceDIte, hBig]
      by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
      · simp only [hRet, ↓reduceDIte]
        have hch := (hChild hRet).2.2.2.2 x hx0 hx1
        have hsum_v : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) • core.vHat j) =
            ∑ u : Fin (core.mkChildInput β hSmall hBig hRet).n_v,
              ((if NodeReply.marksAny (r.childOf β (core.childInput_eq_some β hSmall hBig hRet)) u ≤ x then (1 : ℝ) else 0) -
                (smallClipQPrime hAsub q_in ha r β hSmall hBig).eval u x) •
              (core.mkChildInput β hSmall hBig hRet).cols u := by
          rw [hsdiff_eq_image, Finset.sum_image (fun u₁ _ u₂ _ h => eRet.injective (S.eBand.injective h))]
          refine Finset.sum_congr rfl fun u _ => by rw [ht0_on_ret hRet u, hqP_formula u x hx0 hx1]; rfl
        rw [hsum_v]
        exact ⟨hch.2, hch.1.trans (hT_r_pow_le_q 160 (by norm_num) (by norm_num))⟩
      · simp only [hRet, ↓reduceDIte]
        have h0 : S.retIdx.card = 0 := Nat.eq_zero_of_not_pos hRet
        have hemp : core.bandCols β \ F = ∅ := by
          rw [hsdiff_eq_image]; have : IsEmpty (Fin S.retIdx.card) := by rw [h0]; infer_instance
          simp
        rw [hemp, Finset.sum_empty, sub_zero]
        have h0n : extStarNorm core.Ehat 0 = 0 := by simpa using (extStarNorm_props core.Ehat).2.1 (0 : ℝ) 0
        exact ⟨H_e.zero_mem, h0n.le.trans hq_pos.le⟩
    -- Prove `bandY ∈ H_e` using `hcClip_Z` (`eq:clipping`)!
    have hY_He : bandY hAsub q_in ha r β x ∈ H_e := by
      unfold bandY
      -- Compare `augJoin 0 (bandEta0) - ∑_{bandCols\F} (1_{t0} - qP) • vHat - bandU0` modulo `augSubspace inp.K ⊥`!
      let W_v := ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
        (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) • core.vHat j
      have hW_He : W_v - bandTermW hAsub q_in ha r β x ∈ H_e := by
        have := H_e.neg_mem hW_props.1; rwa [neg_sub] at this
      have hdiff_W : W_v - augJoin 0 (fun b : Fin core.data.k =>
          ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j) ∈ H_e :=
        augSubspace_mono le_rfl bot_le (band_vHat_diff_mem_augK core (core.bandCols β \ F) _)
      have hdiff_U : bandU0 hAsub q_in ha r β x -
          augJoin 0 (fun b : Fin core.data.k => ∑ j ∈ F, cClip j * core.data.Z b j) ∈ H_e := by
        rw [hU0_eq]; exact augSubspace_mono le_rfl bot_le (band_vHat_diff_mem_augK core F cClip)
      have hcoord_He : augJoin (0 : Fin inp.m → ℝ) (fun b : Fin core.data.k =>
          bandEta0 hAsub q_in ha r β x b -
          (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
            (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j) -
          (∑ j ∈ F, cClip j * core.data.Z b j)) ∈ H_e := by
        refine augJoin_mem_augSubspace.mpr ⟨inp.K.zero_mem, fun b hbE => ?_⟩
        by_cases hbA : b ∈ bandSuppA core.D β
        · have hinc := bandSupp_inclusions inp.hq core.D β
          have hb_curr : b ∈ currBlk := by
            have : b ∈ bandSuppA core.D β \ bandSuppE core.D β := Finset.mem_sdiff.mpr ⟨hbA, hbE⟩
            rw [hinc.2.2.2] at this; exact this
          have heta_split : bandEta0 hAsub q_in ha r β x b =
              zF x b + ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * core.data.Z b j := by
            unfold bandEta0; rw [hsum_split]
            congr 1
            · exact Finset.sum_congr rfl fun j hj => by
                change ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j = _
                rw [ht0_on_F j hj, bandProf_small_eq hAsub q_in r β hSmall (hF_sub hj) x]
            · exact Finset.sum_congr rfl fun j hj => by rw [bandProf_small_eq hAsub q_in r β hSmall (Finset.mem_sdiff.mp hj).1 x]
          have hsub_ret : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * core.data.Z b j) -
              (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
                (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j) =
              -(∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hclip_b : zF x b - ∑ j ∈ core.bandCols β \ F, (∑ b' ∈ currBlk, core.data.R j b' * uClip x b') * core.data.Z b j =
              ∑ j ∈ F, cClip j * core.data.Z b j := hcClip_Z b hb_curr
          dsimp only; linarith only [heta_split, hsub_ret, hclip_b]
        · -- `b ∉ bandSuppA`: `Z b j = 0` for EVERY `j ∈ bandCols β`!
          have hZ0 : ∀ j ∈ core.bandCols β, core.data.Z b j = 0 := fun j hj => by
            have hlt_cut : (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) < (core.D.bands β).winStart := by
              simp [bandSuppA, bandCutSupp] at hbA; exact hbA
            have hge_cut := core.D.bin_ge_start β _ (Finset.mem_filter.mp hj).2
            have hlt_nPre : core.data.nPre (core.data.blockOf b) < core.data.nPre (core.data.groupOf j) := by
              by_contra hge; push Not at hge
              have : bandBin inp.q (core.data.nPre (core.data.groupOf j)) ≤
                  bandBin inp.q (core.data.nPre (core.data.blockOf b)) :=
                Nat.div_le_div_right (Nat.log_mono_right hge)
              omega
            have hlt_idx : (core.data.blockOf b).1 < (core.data.groupOf j).1 := by
              by_contra hge; push Not at hge
              have := core.data.nPre_mono (show core.data.groupOf j ≤ core.data.blockOf b from hge); omega
            exact core.data.Z_lower_tri b j hlt_idx
          have h1 : bandEta0 hAsub q_in ha r β x b = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hZ0 j hj, mul_zero]
          have h2 : (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hZ0 j (Finset.mem_sdiff.mp hj).1, mul_zero]
          have h3 : (∑ j ∈ F, cClip j * core.data.Z b j) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hZ0 j (hF_sub hj), mul_zero]
          dsimp only; rw [h1, h2, h3]; ring
      have hcomb := H_e.sub_mem (H_e.add_mem (H_e.sub_mem hcoord_He hdiff_W) hW_He) hdiff_U
      have halg : (augJoin (0 : Fin inp.m → ℝ) (fun b : Fin core.data.k =>
            bandEta0 hAsub q_in ha r β x b -
            (∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j) -
            (∑ j ∈ F, cClip j * core.data.Z b j)) -
          (W_v - augJoin 0 (fun b : Fin core.data.k =>
            ∑ j ∈ core.bandCols β \ F, ((if t0 j ≤ x then (1 : ℝ) else 0) -
              (qTilde.eval j x - ∑ b' ∈ currBlk, core.data.R j b' * uClip x b')) * core.data.Z b j)) +
          (W_v - bandTermW hAsub q_in ha r β x)) -
        (bandU0 hAsub q_in ha r β x - augJoin 0 (fun b : Fin core.data.k => ∑ j ∈ F, cClip j * core.data.Z b j)) =
          augJoin 0 (bandEta0 hAsub q_in ha r β x) - bandTermW hAsub q_in ha r β x - bandU0 hAsub q_in ha r β x := by
        ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Pi.sub_apply, Pi.add_apply, augJoin, Fin.addCases_left, Pi.zero_apply]; ring
        · simp only [Pi.sub_apply, Pi.add_apply, augJoin, Fin.addCases_right]; ring
      rwa [halg] at hcomb
    -- Prove `extSeminorm core.Ehat (bandY x) ≤ T^{17}`!
    have hY_sem : extSeminorm core.Ehat (bandY hAsub q_in ha r β x) ≤ (bandT inp.q) ^ (17 : ℕ) := by
      unfold bandY
      have htri1 := (extSeminorm_props core.Ehat).2.2.2.2.1 (augJoin 0 (bandEta0 hAsub q_in ha r β x) - bandTermW hAsub q_in ha r β x) (-bandU0 hAsub q_in ha r β x)
      rw [← sub_eq_add_neg, (extSeminorm_props core.Ehat).2.2.1] at htri1
      have htri2 := (extSeminorm_props core.Ehat).2.2.2.2.1 (augJoin 0 (bandEta0 hAsub q_in ha r β x)) (-bandTermW hAsub q_in ha r β x)
      rw [← sub_eq_add_neg, (extSeminorm_props core.Ehat).2.2.1] at htri2
      have h1 : extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub q_in ha r β x)) ≤ (bandT inp.q) ^ (13 : ℝ) := by
        calc extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub q_in ha r β x))
            ≤ bandT inp.q * l2Norm (bandEta0 hAsub q_in ha r β x) := extSeminorm_augJoin_zero_le core _
          _ ≤ bandT inp.q * (bandT inp.q) ^ (12 : ℝ) := by gcongr; exact hEta0_l2 x hx0 hx1
          _ = (bandT inp.q) ^ (13 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
              rw [← Real.rpow_add hT_pos]; norm_num
      have h2 : extSeminorm core.Ehat (bandTermW hAsub q_in ha r β x) ≤ bandT inp.q :=
        ((le_max_right _ _).trans hW_props.2).trans (by simpa using hHier.1 1 (by norm_num) (by norm_num))
      have h3 : extSeminorm core.Ehat (bandU0 hAsub q_in ha r β x) ≤ bandT inp.q := by
        have hC : 2 * C_clip_l1 ≤ (2 : ℝ) ^ (100 : ℕ) := by unfold C_clip_l1 C_direct_row; norm_num
        exact ((le_max_right _ _).trans hU0_norm).trans (hC.trans hT_big)
      have hsum_17 : (bandT inp.q) ^ (13 : ℝ) + bandT inp.q + bandT inp.q ≤ (bandT inp.q) ^ (17 : ℕ) := by
        rw [show (bandT inp.q) ^ (17 : ℕ) = (bandT inp.q) ^ (17 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        have h13 : (bandT inp.q) ^ (13 : ℝ) ≤ (bandT inp.q) ^ (16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
        have h1' : bandT inp.q ≤ (bandT inp.q) ^ (16 : ℝ) := (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
        have h3T : 3 * (bandT inp.q) ^ (16 : ℝ) ≤ (bandT inp.q) ^ (17 : ℝ) := by
          have hT3 : (3 : ℝ) ≤ bandT inp.q := by linarith only [hT_big, show (3 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
          calc 3 * (bandT inp.q) ^ (16 : ℝ) ≤ bandT inp.q * (bandT inp.q) ^ (16 : ℝ) := by gcongr
            _ = (bandT inp.q) ^ (17 : ℝ) := by
                conv_lhs => lhs; rw [← Real.rpow_one (bandT inp.q)]
                rw [← Real.rpow_add hT_pos]; norm_num
        linarith only [h13, h1', h3T]
      linarith only [htri1, htri2, h1, h2, h3, hsum_17]
    exact ⟨hU0_Ha, hU0_norm, hY_He, hY_sem⟩

/-- **Bridge 4 (Band Fill & Perturb)**: invokes `band_fill_and_perturb` for ANY band `β`, returning
final marks `tFinal` in `bandPerturbGrid` with ALL spacing, earlier-avoidance, crowding, raw
(`η`, `E0`, `a_aux`), `bandR` single-prior decomposition at `ν_eff`, `extSeminorm (augJoin 0 R_a) ≤ T^{17}`,
and nonfinal `eq:variation` bounds! -/
theorem band_fill_bridge {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1) (ha1 : ∀ j, a_aux 1 j = 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands)
    (ν_eff : Fin (2 ^ core.bandEntryEffExp β) → Fin d × Bool → ℝ)
    (hν_eff : ∀ u, IsProbVec (ν_eff u))
    (t0 : Fin inp.n_v → ℝ)
    (ht0_01 : ∀ j ∈ core.bandCols β, 0 < t0 j ∧ t0 j < 1)
    (ht0_raw : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
      l2Norm (fun b : Fin core.data.k => ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) ≤ (bandT inp.q) ^ (12 : ℝ) ∧
      (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤ (inp.q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤ (bandT inp.q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12))
    (ht0_crowd : ∀ u : ℝ,
      (((core.bandCols β).filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT inp.q) ^ (-1 : ℝ) / ((core.bandCols β).card : ℝ)).card : ℝ) ≤ C_prelim_crowd)
    (ht0_slow : (core.D.bands β).nextStart.isNone = false →
      let j_e := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
      ∀ c : Fin (2 ^ j_e),
        (((core.bandCols β).filter fun j => core.isSlowBand β j = true ∧ dyadicNode j_e c < t0 j ∧
          t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell)
    (earlierMarks : Finset ℝ)
    (hearlier_dens : ∀ u : ℝ,
      ((earlierMarks.filter fun y => |y - u| ≤ 2 * (bandT inp.q) ^ (-21 : ℝ) / ((core.bandCols β).card : ℝ)).card : ℝ) ≤
        C_earlier_dens * ((inp.q : ℝ) + 1)) :
    let H_g := augSubspace inp.K (coordSubspace (bandSuppG core.D β))
    let H_f := augSubspace inp.K (coordSubspace (bandSuppF core.D β))
    let n_b := (core.bandCols β).card
    let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun c j => core.data.E c j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
    let η0 : ℝ → Fin core.data.k → ℝ := fun x b =>
      ∑ j ∈ core.bandCols β, ((if t0 j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j
    ∃ tFinal : Fin inp.n_v → ℝ,
      let η : ℝ → Fin core.data.k → ℝ := fun x b =>
        ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j
      let R_a : ℝ → Fin core.data.k → ℝ := fun x => η x - hatInterp (core.bandLocalExitScale β) η0 x
      (∀ j ∈ core.bandCols β, tFinal j ∈ bandPerturbGrid inp.q n_b) ∧
      (∀ j ∈ core.bandCols β, (bandT inp.q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ tFinal j ∧
        tFinal j ≤ 1 - (bandT inp.q) ^ (-25 : ℝ) / (n_b : ℝ)) ∧
      (∀ j₁ ∈ core.bandCols β, ∀ j₂ ∈ core.bandCols β, j₁ ≠ j₂ →
        (bandT inp.q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ |tFinal j₁ - tFinal j₂|) ∧
      (∀ j ∈ core.bandCols β, ∀ y ∈ earlierMarks,
        (bandT inp.q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ |tFinal j - y|) ∧
      (∀ u : ℝ, (((core.bandCols β).filter fun j =>
        u ≤ tFinal j ∧ tFinal j ≤ u + (bandT inp.q) ^ (-20 : ℝ) / (2 * (n_b : ℝ))).card : ℝ) ≤ C_prelim_crowd + 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (η x) ≤ (bandT inp.q) ^ (14 : ℝ) ∧
        (∀ c : Fin inp.q, |∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * E0 c j| ≤
          (inp.q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * a_aux p j| ≤
          (bandT inp.q) ^ (14 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (R_a x) ≤ 2 * (bandT inp.q) ^ (14 : ℝ) ∧
        extSeminorm core.Ehat (augJoin 0 (R_a x)) ≤ (bandT inp.q) ^ (17 : ℕ) ∧
        ∃ (cInd : Fin inp.n_v → ℝ) (node : Fin (2 ^ core.bandEntryEffExp β)),
          (∀ j, j ∉ core.bandCols β → cInd j = 0) ∧
          (∑ j ∈ core.bandCols β, |cInd j| ≤ C_fill_l1) ∧
          (1 / 3 : ℝ) ≤ hatWeight (core.bandEntryEffExp β) x node ∧
          ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ e : Fin (inp.m + core.data.k) → ℝ,
              e ∈ H_f ∧
              augJoin 0 (R_a x) - ((∑ j ∈ core.bandCols β, cInd j • core.vHat j) + e) ∈ H_g ∧
              extSeminorm core.Ehat e ≤ bandT inp.q ∧
              |dotProduct (lawMean μ - lawMean (ν_eff node)) (core.Ehat.V.mulVec e)| ≤
                (2 * C_prior_final ^ (1 + logStar (2 + 2 * inp.q)) / Real.sqrt (d : ℝ)) *
                  costCb core.Ehat (classB core.l) H_f H_g (ν_eff node) μ) ∧
      (∀ e : ℤ, (core.D.bands β).nextStart = some e →
        R_a 0 = 0 ∧ R_a 1 = 0 ∧
        ∃ contPart : ℝ → Fin core.data.k → ℝ,
          (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ b : Fin core.data.k,
            R_a x b = (∑ j ∈ core.bandCols β, (if tFinal j ≤ x then (1 : ℝ) else 0) * core.data.Z b j) + contPart x b) ∧
          (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
            l2Norm (contPart y - contPart x) ≤
              (bandT inp.q) ^ (15 : ℝ) * ((n_b : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))) * (y - x))) := by
  classical
  intro H_g H_f n_b E0 η0
  set j_e : ℕ := match (core.D.bands β).nextStart with | some e => bandMeshExpH inp.q e | none => 0
  set isFinal : Bool := (core.D.bands β).nextStart.isNone
  have hHgHf : H_g ≤ H_f := augSubspace_mono le_rfl (coordSubspace_mono (by
    have h := bandSupp_inclusions inp.hq core.D β; exact h.1.trans h.2.1))
  have hPosG : PosDefOnΛ core.Ehat H_g := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  have hcor := band_corridor_rank_budget core β
  let isSlow_fill : Fin inp.n_v → Bool := if isFinal then (fun _ => true) else core.isSlowBand β
  have hvHat_fast : ∀ j ∈ core.bandCols β, isSlow_fill j = false →
      core.vHat j ∈ H_f ∧ extStarNorm core.Ehat (core.vHat j) ≤ 2 := fun j hj hfast => by
    refine ⟨?_, core.vHat_norm_le_two j⟩
    cases hnxt : (core.D.bands β).nextStart with
    | none =>
        have hfinT : isFinal = true := by dsimp only [isFinal]; rw [hnxt]; rfl
        simp [isSlow_fill, hfinT] at hfast
    | some e =>
        have hfinF : isFinal = false := by dsimp only [isFinal]; rw [hnxt]; rfl
        simp only [isSlow_fill, hfinF, Bool.false_eq_true, ↓reduceIte] at hfast
        rw [core.hvHat_eq]
        refine augJoin_mem_augSubspace.mpr ⟨by have h := inp.K.neg_mem (core.hS_mod _ (inp.hcols_H j)); rwa [neg_sub] at h, fun a ha => ?_⟩
        rw [core.hisSlow_def β j, hnxt, decide_eq_false_iff_not, not_lt] at hfast
        have hlt_cut : (bandBin inp.q (core.data.nPre (core.data.blockOf a)) : ℤ) < e - 1200 := by
          simp [bandSuppF, hnxt, bandCutSupp] at ha; omega
        have hlt_nPre : core.data.nPre (core.data.blockOf a) < core.data.nPre (core.data.groupOf j) := by
          by_contra hge; push Not at hge
          have : bandBin inp.q (core.data.nPre (core.data.groupOf j)) ≤
              bandBin inp.q (core.data.nPre (core.data.blockOf a)) :=
            Nat.div_le_div_right (Nat.log_mono_right hge)
          omega
        have hlt_idx : (core.data.blockOf a).1 < (core.data.groupOf j).1 := by
          by_contra hge; push Not at hge
          have := core.data.nPre_mono (show core.data.groupOf j ≤ core.data.blockOf a from hge); omega
        exact core.data.Z_lower_tri a j hlt_idx
  have hje_ja : isFinal = false →
      (2 : ℝ) ^ (-(j_e : ℤ)) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(core.bandEntryEffExp β : ℤ)) ∨
        core.bandEntryEffExp β = 0 := fun hnotFin => by
    cases hnxt : (core.D.bands β).nextStart with
    | none => simp [isFinal, hnxt] at hnotFin
    | some e =>
        by_cases h0 : core.bandEntryEffExp β = 0
        · exact Or.inr h0
        · left
          have hraw_pos : 0 < core.bandEntryRawExp β :=
            lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (core.bandEntryEffExp_le_raw β)
          have ha_gt : 1000 < (core.D.bands β).winStart := by
            unfold NodeCore.bandEntryRawExp bandMeshExpH at hraw_pos
            have hL8 : (0 : ℤ) < (bandL inp.q : ℤ) ^ 8 := by have := bandL_ge_two_pow_30 inp.hq; positivity
            have hpos : 0 < ((core.D.bands β).winStart - 1000) * ((bandL inp.q : ℤ) ^ 8) := by omega
            nlinarith only [hpos, hL8]
          have hstep : (core.D.bands β).winStart + (bandW inp.q : ℤ) ≤ e := by
            rw [core.D.nextStart_eq β] at hnxt
            split_ifs at hnxt with hlt'
            injection hnxt with he; subst he; exact (core.D.winStart_step β hlt').1
          have hW_pos : (1 : ℤ) ≤ (bandW inp.q : ℤ) := by
            unfold bandW; have := bandL_ge_two_pow_30 inp.hq
            have h1 : 1 ≤ bandL inp.q := by omega
            exact_mod_cast one_le_pow₀ h1
          have hL8_ge2 : (2 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by
            have := bandL_ge_two_pow_30 inp.hq
            have h2 : 2 ≤ bandL inp.q := by omega
            exact_mod_cast (h2.trans (Nat.le_self_pow (by decide) _))
          have hje_ge : core.bandEntryRawExp β + 2 ≤ j_e := by
            have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
            rw [hje_eq]; unfold NodeCore.bandEntryRawExp bandMeshExpH
            have hnn1 : (0 : ℤ) ≤ ((core.D.bands β).winStart - 1000) * ((bandL inp.q : ℤ) ^ 8) :=
              mul_nonneg (by omega) (by linarith)
            have hnn2 : (0 : ℤ) ≤ (e - 1000) * ((bandL inp.q : ℤ) ^ 8) :=
              mul_nonneg (by omega) (by linarith)
            rw [max_eq_right hnn1, max_eq_right hnn2]
            have hdiff : ((core.D.bands β).winStart - 1000) * ((bandL inp.q : ℤ) ^ 8) + 2 ≤
                (e - 1000) * ((bandL inp.q : ℤ) ^ 8) := by
              have h1 : (e - (core.D.bands β).winStart) * ((bandL inp.q : ℤ) ^ 8) ≥ 1 * 2 :=
                mul_le_mul (by omega) hL8_ge2 (by omega) (by omega)
              linarith only [h1]
            omega
          have hle_eff : core.bandEntryEffExp β + 2 ≤ j_e :=
            (Nat.add_le_add_right (core.bandEntryEffExp_le_raw β) 2).trans hje_ge
          calc (2 : ℝ) ^ (-(j_e : ℤ))
              ≤ (2 : ℝ) ^ (-((core.bandEntryEffExp β + 2 : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(core.bandEntryEffExp β : ℤ)) := by
                rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(core.bandEntryEffExp β : ℤ)) := by
                gcongr; norm_num
  have hqBand_interp : isFinal = false → ∀ (c : Fin (2 ^ j_e)) (x : ℝ),
      dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ)) →
      let u_c := dyadicNode j_e c
      let v_c := u_c + (2 : ℝ) ^ (-(j_e : ℤ))
      let θ := (x - u_c) / (2 : ℝ) ^ (-(j_e : ℤ))
      ∑ j ∈ core.bandCols β, |(1 - θ) * bandProf hAsub q_in r j u_c + θ * bandProf hAsub q_in r j v_c -
          bandProf hAsub q_in r j x| ≤ (bandM inp.q) ^ (-80 : ℝ) := fun hnotFin c x hxl hxr => by
    cases hnxt : (core.D.bands β).nextStart with
    | none => simp [isFinal, hnxt] at hnotFin
    | some e =>
        have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
        let c' : Fin (2 ^ bandMeshExpH inp.q e) := ⟨c.1, hje_eq ▸ c.2⟩
        have hnode : dyadicNode j_e c = dyadicNode (bandMeshExpH inp.q e) c' := by
          unfold dyadicNode; dsimp only [c']
          congr 1; exact congrArg (fun k => (2 : ℝ) ^ k) hje_eq
        have hsp : (2 : ℝ) ^ (-(j_e : ℤ)) = (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ)) := by rw [hje_eq]
        dsimp only
        rw [hnode] at hxl hxr ⊢
        rw [hsp] at hxr ⊢
        exact bandProf_interp hAsub q_in r β hnxt c' x hxl hxr
  have ht0_slow' : isFinal = false → ∀ c : Fin (2 ^ j_e),
      (((core.bandCols β).filter fun j => isSlow_fill j = true ∧ dyadicNode j_e c < t0 j ∧
        t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell := fun hnotFin c => by
    have hs : isSlow_fill = core.isSlowBand β := by dsimp only [isSlow_fill]; rw [hnotFin]; rfl
    rw [hs]
    exact ht0_slow hnotFin c
  obtain ⟨tFinal, htF_grid, htF_end, htF_sep, htF_earl, htF_dens, htF_raw, htF_decomp, htF_var⟩ :=
    band_fill_and_perturb hd inp.hq inp.hqd core.hl_lo core.hl_hi core.Ehat hHgHf hPosG hcor.1 hcor.2
      core.data core.hk_le (core.bandCols β) (core.bandCols_card_pos β) isSlow_fill core.vHat hvHat_fast
      (bandProf hAsub q_in r)
      (fun j _ => bandProf_01 hAsub q_in r j)
      (fun j _ _ _ hx0 hxy hy1 => bandProf_lip hAsub q_in r j hx0 hxy hy1)
      isFinal j_e (core.bandEntryEffExp β) hje_ja hqBand_interp ν_eff hν_eff a_aux ha ha1
      t0 ht0_01 ht0_raw ht0_crowd ht0_slow' earlierMarks hearlier_dens
  have hRa_eq_fn : ∀ x,
      (if isFinal then (fun x b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) x - η0 x
       else (fun x b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) x - hatInterpDyadic j_e η0 x) =
      (fun b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) -
        hatInterp (core.bandLocalExitScale β) η0 x := fun x => by
    unfold NodeCore.bandLocalExitScale
    cases hnxt : (core.D.bands β).nextStart with
    | none =>
        have hfin : isFinal = true := by dsimp only [isFinal]; rw [hnxt]; rfl
        rw [hfin]; rfl
    | some e =>
        have hfin : isFinal = false := by dsimp only [isFinal]; rw [hnxt]; rfl
        have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
        rw [hfin, hje_eq]; rfl
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT inp.q := bandT_ge_two_pow_100 inp.hq
  have hT_gt1 : 1 < bandT inp.q := by linarith only [hT_big, show (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by norm_num]
  refine ⟨tFinal, htF_grid, htF_end, htF_sep, htF_earl, htF_dens, htF_raw, fun x hx0 hx1 => ?_, fun e hnxt => ?_⟩
  · -- `l2Norm (R_a x) ≤ 2 T^{14}`, `extSeminorm (augJoin 0 (R_a x)) ≤ T^{17}`, and single-prior decomp!
    have hη_l2 := (htF_raw x hx0 hx1).1
    have hIη0_l2 : l2Norm (hatInterp (core.bandLocalExitScale β) η0 x) ≤ (bandT inp.q) ^ (12 : ℝ) := by
      cases hsc : core.bandLocalExitScale β with
      | zero => exact (ht0_raw x hx0 hx1).1
      | dyadic j =>
          dsimp only [hatInterp, hatInterpDyadic]
          refine (l2Norm_sum_le_vec Finset.univ _).trans ?_
          have h1 : ∀ k : Fin (2 ^ j), l2Norm (hatWeight j x k • η0 (dyadicNode j k)) ≤
              hatWeight j x k * (bandT inp.q) ^ (12 : ℝ) := fun k => by
            have hk0 : 0 ≤ dyadicNode j k := by unfold dyadicNode; positivity
            have hk1 : dyadicNode j k ≤ 1 := by
              unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast k.2.le
            have hsm : l2Norm (hatWeight j x k • η0 (dyadicNode j k)) = hatWeight j x k * l2Norm (η0 (dyadicNode j k)) := by
              unfold l2Norm l2NormSq
              have hsq : ∑ b : Fin core.data.k, (hatWeight j x k * η0 (dyadicNode j k) b) ^ 2 =
                  (hatWeight j x k) ^ 2 * ∑ b : Fin core.data.k, (η0 (dyadicNode j k) b) ^ 2 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
              simpa only [Pi.smul_apply, smul_eq_mul] using
                (by rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hatWeight_nonneg _ _ _)] :
                  Real.sqrt (∑ b, (hatWeight j x k * η0 (dyadicNode j k) b) ^ 2) =
                    hatWeight j x k * Real.sqrt (∑ b, (η0 (dyadicNode j k) b) ^ 2))
            rw [hsm]; exact mul_le_mul_of_nonneg_left (ht0_raw _ hk0 hk1).1 (hatWeight_nonneg _ _ _)
          exact (Finset.sum_le_sum fun k _ => h1 k).trans (by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul])
    have hRa_l2 : l2Norm ((fun b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) -
        hatInterp (core.bandLocalExitScale β) η0 x) ≤ 2 * (bandT inp.q) ^ (14 : ℝ) := by
      have htri := l2Norm_add_le_vec (fun b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j)
        (-hatInterp (core.bandLocalExitScale β) η0 x)
      rw [← sub_eq_add_neg, show l2Norm (-hatInterp (core.bandLocalExitScale β) η0 x) = l2Norm (hatInterp (core.bandLocalExitScale β) η0 x) by unfold l2Norm l2NormSq; simp] at htri
      have h12_14 : (bandT inp.q) ^ (12 : ℝ) ≤ (bandT inp.q) ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
      linarith only [htri, hη_l2, hIη0_l2, h12_14]
    have hRa_sem : extSeminorm core.Ehat (augJoin 0 ((fun b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) -
        hatInterp (core.bandLocalExitScale β) η0 x)) ≤ (bandT inp.q) ^ (17 : ℕ) := by
      have h2T : 2 * (bandT inp.q) ^ (15 : ℝ) ≤ (bandT inp.q) ^ (17 : ℕ) := by
        rw [show (bandT inp.q) ^ (17 : ℕ) = (bandT inp.q) ^ (17 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        have h2 : (2 : ℝ) ≤ (bandT inp.q) ^ (2 : ℝ) :=
          (by linarith only [hT_big, show (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num] : (2 : ℝ) ≤ bandT inp.q).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
        calc 2 * (bandT inp.q) ^ (15 : ℝ) ≤ (bandT inp.q) ^ (2 : ℝ) * (bandT inp.q) ^ (15 : ℝ) := by gcongr
          _ = (bandT inp.q) ^ (17 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      calc extSeminorm core.Ehat _
          ≤ bandT inp.q * l2Norm _ := extSeminorm_augJoin_zero_le core _
        _ ≤ bandT inp.q * (2 * (bandT inp.q) ^ (14 : ℝ)) := by gcongr
        _ = 2 * ((bandT inp.q) ^ (1 : ℝ) * (bandT inp.q) ^ (14 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * (bandT inp.q) ^ (15 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ ≤ (bandT inp.q) ^ (17 : ℕ) := h2T
    refine ⟨hRa_l2, hRa_sem, ?_⟩
    obtain ⟨hRa_coeff, cInd, node, hc_supp, hc_l1, hwt, hmu⟩ := htF_decomp x hx0 hx1
    refine ⟨cInd, node, hc_supp, hc_l1, hwt, fun {μ} hμ => ?_⟩
    obtain ⟨e, he_Hf, he_mod, he_sem, he_pair⟩ := hmu hμ
    refine ⟨e, he_Hf, ?_, he_sem, he_pair⟩
    have hRa_eq_c : ((fun b => ∑ j ∈ core.bandCols β, ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j) -
        hatInterp (core.bandLocalExitScale β) η0 x) =
        fun b => ∑ j ∈ core.bandCols β,
          (if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
           else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
             hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x) *
          core.data.Z b j := by
      rw [← hRa_eq_fn x]; ext b; exact hRa_coeff b
    dsimp only
    rw [hRa_eq_c]
    have hdiff_Hg := augSubspace_mono (K₁ := inp.K) (K₂ := inp.K) le_rfl
      (bot_le : (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) ≤ coordSubspace (bandSuppG core.D β))
      (band_vHat_diff_mem_augK core (core.bandCols β) (fun j =>
        if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
        else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
          hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x))
    have hsub := H_g.sub_mem he_mod hdiff_Hg
    have halg : ((∑ j ∈ core.bandCols β,
          (if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
           else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
             hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x) • core.vHat j) -
          ((∑ j ∈ core.bandCols β, cInd j • core.vHat j) + e)) -
        ((∑ j ∈ core.bandCols β,
          (if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
           else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
             hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x) • core.vHat j) -
          augJoin 0 (fun b => ∑ j ∈ core.bandCols β,
            (if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
             else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
               hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x) * core.data.Z b j)) =
        augJoin 0 (fun b => ∑ j ∈ core.bandCols β,
            (if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
             else ((if tFinal j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) -
               hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - bandProf hAsub q_in r j t) x) * core.data.Z b j) -
          ((∑ j ∈ core.bandCols β, cInd j • core.vHat j) + e) := by abel
    rwa [halg] at hsub
  · -- Nonfinal `eq:variation`
    have hnotFin : isFinal = false := by dsimp only [isFinal]; rw [hnxt]; rfl
    have hje_eq : j_e = bandMeshExpH inp.q e := by dsimp only [j_e]; rw [hnxt]
    obtain ⟨h0, h1, contPart, hcp_eq, hcp_lip⟩ := htF_var hnotFin
    dsimp only at h0 h1 hcp_eq ⊢
    rw [hRa_eq_fn 0] at h0
    rw [hRa_eq_fn 1] at h1
    refine ⟨h0, h1, contPart, fun x hx0 hx1 b => ?_, fun x y hx0 hxy hy1 => ?_⟩
    · have := hcp_eq x hx0 hx1 b; rwa [hRa_eq_fn x] at this
    · rw [← hje_eq]; exact hcp_lip x y hx0 hxy hy1

end SharpSteinitz

