module

public import SharpSteinitz.TreeLists
public import SharpSteinitz.SubdivisionGame

@[expose] public section

/-!
# Section 13–14 Disjoint Comparison Lists, Projection Bill Accounting, and Primary/Class Bounds (`TreeBounds`)

Provides the first half of the final `SubdivisionEstimate` proof:
1. **Part 1**: Uniform prior, `finrank` orthogonal subtraction, `costCb` expansion,
   `IsLargeBandDim` constant absorption (`C_direct_abs`, `C_local`, `C_clip_l1`, `C_fill_l1 ≤ bandT q`),
   dyadic interpolation at coarser nodes, and positive-chain weight positivity.
2. **Part 2**: Universal `DisjointInterval` → `Comparisons d` builder and one-call
   `single_interval_bound` (reused identically for `primary` and `perClass l 0..3`).
3. **Part 3**: `nodeRemVec 0 = 0`, unified `table = dot nodeRemVec`, flat expansion of
   `nodeRemVec` into `terminalBands` + `nodesInClass l`, prefix-measurability under `NodeReply.mask`,
   and exact `nodeB` / `nodeJ` / `projectionBill` accounting.
4. **Part 4**: Complete bounds for root `nodeDv`, `bandY`, and `primary` (terminal bands).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

/-! ### Part 1: Uniform Prior, Rank/Cost Helpers, Constant Absorption, & Chain Helpers -/

noncomputable def uniformProbVec (d : ℕ) : Fin d × Bool → ℝ :=
  fun _ => (2 * (d : ℝ))⁻¹

lemma uniformProbVec_isProbVec {d : ℕ} (hd : 1 ≤ d) : IsProbVec (uniformProbVec d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨fun _ => by unfold uniformProbVec; positivity, ?_⟩
  unfold uniformProbVec
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  field_simp

lemma finrank_sub_eq_finrank_inf_orth {m : ℕ} {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) :
    (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) =
      (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) := by
  have h1 : Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) + Module.finrank ℝ K = Module.finrank ℝ H :=
    (subspace_orth_split hKH).2.2.2.2.2.2
  have h1r : (Module.finrank ℝ ↥(H ⊓ euclidOrthComp K) : ℝ) + (Module.finrank ℝ K : ℝ) =
      (Module.finrank ℝ H : ℝ) := by exact_mod_cast h1
  linarith only [h1r]

lemma costCb_le_of_le_one {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {ν μ : Fin d × Bool → ℝ} (hν : IsProbVec ν) (_hμ : IsProbVec μ) :
    costCb E b H K ν μ ≤
      2 * b ^ (-2 : ℤ) * ((Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ)) +
        b * ((extGamma E H (lawU ν) - extGamma E K (lawU ν)) + priceEntropy ν μ) := by
  have _ := hd
  have _ := hν
  unfold costCb extDelta extG
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ) := by
    have : Module.finrank ℝ K ≤ Module.finrank ℝ H := Submodule.finrank_mono hKH
    have : (Module.finrank ℝ K : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hble : b ≤ b ^ (-2 : ℤ) := by
    rw [zpow_neg, show b ^ (2 : ℤ) = b ^ (2 : ℕ) by rfl]
    have h1 : b ^ (2 : ℕ) ≤ 1 := by nlinarith only [hb0, hb1]
    have h2 : (1 : ℝ) ≤ (b ^ (2 : ℕ))⁻¹ := (one_le_inv₀ (by positivity)).mpr h1
    linarith only [hb1, h2]
  have hmul : b * ((Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ)) ≤
      b ^ (-2 : ℤ) * ((Module.finrank ℝ H : ℝ) - (Module.finrank ℝ K : ℝ)) :=
    mul_le_mul_of_nonneg_right hble hfr
  linarith only [hmul]

/-- Key constant dominance for every `IsLargeBandDim q`: `bandT q` dominates `C_direct_abs`,
`C_local`, `C_clip_l1`, `C_fill_l1`, `q^4`, and `100`! -/
lemma bandT_dominates_constants {q : ℕ} (hq : IsLargeBandDim q) :
    (1 : ℝ) ≤ bandT q ∧
    (100 : ℝ) ≤ bandT q ∧
    (q : ℝ) ^ (4 : ℕ) ≤ bandT q ∧
    C_direct_abs ≤ bandT q ∧
    C_local ≤ bandT q ∧
    C_clip_l1 ≤ bandT q ∧
    C_fill_l1 ≤ bandT q := by
  let tenK : ℕ := 10000
  let fortyK : ℕ := 40000
  have hlog : tenK ≤ Nat.log 2 (bandL q) := hq
  have hL_ge : 2 ^ tenK ≤ bandL q := by
    have hL30 := bandL_ge_two_pow_30 hq
    have hne : bandL q ≠ 0 := by
      have : 0 < 2 ^ 30 := by decide
      omega
    exact (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self 2 hne)
  have hL_r : (2 : ℝ) ^ tenK ≤ (bandL q : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hL_ge
  have hL4_ge : (2 : ℝ) ^ fortyK ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
    calc (2 : ℝ) ^ fortyK = ((2 : ℝ) ^ tenK) ^ (4 : ℕ) := by
          rw [← pow_mul, show tenK * 4 = fortyK by omega]
      _ ≤ (bandL q : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) hL_r 4
  have hT_ge : ∀ {x : ℝ}, x ≤ (2 : ℝ) ^ fortyK → (2 : ℝ) ^ x ≤ bandT q := fun hx => by
    unfold bandT
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hx.trans hL4_ge)
  have h2_40000_ge : ∀ {k : ℕ}, k ≤ fortyK → (2 : ℝ) ^ k ≤ (2 : ℝ) ^ fortyK := fun hk =>
    pow_le_pow_right₀ (by norm_num) hk
  have hT100 : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT1 : (1 : ℝ) ≤ bandT q := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT100
  have hT_100 : (100 : ℝ) ≤ bandT q := (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT100
  have hq4 : (q : ℝ) ^ (4 : ℕ) ≤ bandT q := by
    have h1 := (eq_hierarchy hq).1 4 (by norm_num) (by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  have hCdir : C_direct_abs ≤ bandT q := by
    unfold C_direct_abs C_direct_lift C_direct_row
    change 2 * (30004 * (2 ^ 12 : ℝ)) * (2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK)) ^ (15 : ℕ) ≤ bandT q
    have hA : (2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ tenK) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ tenK := one_le_pow₀ (by norm_num)
      exact (Real.rpow_one (2 : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
    have hbase : 2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ tenK + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      linarith only [hA]
    have hpow15 : (2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK)) ^ (15 : ℕ) ≤
        (2 : ℝ) ^ (15 * ((2 : ℝ) ^ tenK + 1)) := by
      calc (2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK)) ^ (15 : ℕ)
          ≤ ((2 : ℝ) ^ ((2 : ℝ) ^ tenK + 1)) ^ (15 : ℕ) := pow_le_pow_left₀ (by positivity) hbase 15
        _ = (2 : ℝ) ^ (15 * ((2 : ℝ) ^ tenK + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Nat.cast_ofNat]
    have hcoeff : 2 * (30004 * (2 ^ 12 : ℝ)) ≤ (2 : ℝ) ^ (30 : ℝ) := by norm_num
    have hexp : 30 + 15 * ((2 : ℝ) ^ tenK + 1) ≤ (2 : ℝ) ^ fortyK := by
      have h45 : (45 : ℝ) ≤ (2 : ℝ) ^ tenK :=
        (by norm_num : (45 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by omega : 6 ≤ tenK))
      have h16 : (16 : ℝ) * (2 : ℝ) ^ tenK = (2 : ℝ) ^ (tenK + 4) := by
        rw [pow_add, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, mul_comm]
      have h10004 : (2 : ℝ) ^ (tenK + 4) ≤ (2 : ℝ) ^ fortyK := h2_40000_ge (by omega)
      generalize (2 : ℝ) ^ tenK = X at h45 h16 ⊢
      generalize (2 : ℝ) ^ (tenK + 4) = Z at h16 h10004
      generalize (2 : ℝ) ^ fortyK = Y at h10004 ⊢
      linarith only [h45, h16, h10004]
    calc 2 * (30004 * (2 ^ 12 : ℝ)) * (2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK)) ^ (15 : ℕ)
        ≤ (2 : ℝ) ^ (30 : ℝ) * (2 : ℝ) ^ (15 * ((2 : ℝ) ^ tenK + 1)) :=
          mul_le_mul hcoeff hpow15 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (30 + 15 * ((2 : ℝ) ^ tenK + 1)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ bandT q := hT_ge hexp
  have hCloc : C_local ≤ bandT q := by
    unfold C_local
    let k5940 : ℕ := 5940
    have h1 : (2500003 : ℝ) ^ (270 : ℕ) ≤ (2 : ℝ) ^ k5940 := by
      calc (2500003 : ℝ) ^ (270 : ℕ)
          ≤ ((2 : ℝ) ^ (22 : ℕ)) ^ (270 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 270
        _ = (2 : ℝ) ^ k5940 := by rw [← pow_mul, show 22 * 270 = k5940 by omega]
    have h2 : (2000000 : ℝ) ≤ (2 : ℝ) ^ k5940 :=
      (by norm_num : (2000000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by omega : 21 ≤ k5940))
    have h3 : (2 : ℝ) ^ k5940 + (2 : ℝ) ^ k5940 = (2 : ℝ) ^ (k5940 + 1) := by
      calc (2 : ℝ) ^ k5940 + (2 : ℝ) ^ k5940 = (2 : ℝ) ^ k5940 * 2 := (mul_two _).symm
        _ = (2 : ℝ) ^ (k5940 + 1) := (pow_succ _ _).symm
    have h4 : (2 : ℝ) ^ (k5940 + 1) ≤ (2 : ℝ) ^ fortyK := h2_40000_ge (by omega)
    exact hT_ge ((add_le_add h1 h2).trans (h3.trans_le h4))
  have hCclip : C_clip_l1 ≤ bandT q := by
    refine le_trans ?_ hT100
    unfold C_clip_l1 C_direct_row; norm_num
  have hCfill : C_fill_l1 ≤ bandT q := by
    refine le_trans ?_ hT100
    unfold C_fill_l1 C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
  exact ⟨hT1, hT_100, hq4, hCdir, hCloc, hCclip, hCfill⟩

/-- At any dyadic node `dyadicNode e₁ k` of a coarser scale `e₁ ≤ e₂`,
`hatInterpDyadic e₂ f (dyadicNode e₁ k) = f (dyadicNode e₁ k)`! -/
lemma hatInterpDyadic_at_dyadicNode {m e₁ e₂ : ℕ} (hle : e₁ ≤ e₂)
    (f : ℝ → Fin m → ℝ) (k : Fin (2 ^ e₁)) :
    hatInterpDyadic e₂ f (dyadicNode e₁ k) = f (dyadicNode e₁ k) := by
  let k₂ : Fin (2 ^ e₂) := ⟨k.1 * 2 ^ (e₂ - e₁), by
    have h1 : k.1 * 2 ^ (e₂ - e₁) < 2 ^ e₁ * 2 ^ (e₂ - e₁) :=
      Nat.mul_lt_mul_of_pos_right k.2 (pow_pos (by decide : 0 < 2) _)
    rwa [← pow_add, Nat.add_sub_cancel' hle] at h1⟩
  have hnode : dyadicNode e₁ k = dyadicNode e₂ k₂ := by
    unfold dyadicNode; dsimp only [k₂]
    have hpow : (2 : ℝ) ^ e₂ = (2 : ℝ) ^ e₁ * (2 : ℝ) ^ (e₂ - e₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
    field_simp
  rw [hnode]
  have h1 : hatWeight e₂ (dyadicNode e₂ k₂) k₂ = 1 := by
    have hlt1 : dyadicNode e₂ k₂ < 1 := by
      unfold dyadicNode; rw [div_lt_one (by positivity)]; exact_mod_cast k₂.2
    have hnn : 0 ≤ dyadicNode e₂ k₂ := by unfold dyadicNode; positivity
    have hfr : Int.fract (dyadicNode e₂ k₂) = dyadicNode e₂ k₂ := Int.fract_eq_self.mpr ⟨hnn, hlt1⟩
    have hprod : Int.fract (dyadicNode e₂ k₂) * ((2 ^ e₂ : ℕ) : ℝ) = (k₂.1 : ℝ) := by
      rw [hfr]; unfold dyadicNode; push_cast; field_simp
    have hcf : cellFrac e₂ (dyadicNode e₂ k₂) = 0 := by
      unfold cellFrac; rw [hprod]; exact Int.fract_natCast k₂.1
    have hl : leftCellIdx e₂ (dyadicNode e₂ k₂) = k₂ := by
      apply Fin.ext; dsimp only [leftCellIdx]; rw [hprod, Int.floor_natCast]; exact Int.toNat_natCast k₂.1
    unfold hatWeight; rw [hl, hcf]; simp
  unfold hatInterpDyadic
  rw [Finset.sum_eq_single k₂]
  · rw [h1, one_smul]
  · intro u _ hu
    have h0 : hatWeight e₂ (dyadicNode e₂ k₂) u = 0 := by
      by_contra hne
      have hpos : 0 < hatWeight e₂ (dyadicNode e₂ k₂) u :=
        lt_of_le_of_ne (hatWeight_nonneg _ _ _) (Ne.symm hne)
      exact hu (hatWeight_pos_same_scale_eq hpos)
    rw [h0, zero_smul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Along any positive-probability chain `0 < hatChainProb τ e ω J` with monotone `e`,
EVERY stage `i` satisfies `0 < hatWeight (e i) (τ ω) (J i)`! -/
lemma hatWeight_pos_of_chain_pos {Ω₀ : Type*} {m_st : ℕ}
    {τ : Ω₀ → ℝ} {e : Fin m_st → ℕ}
    (he : ∀ r : Fin m_st, ∀ h : r.1 + 1 < m_st, e r ≤ e ⟨r.1 + 1, h⟩)
    {ω : Ω₀} {J : NodeTuple e} (hpos : 0 < hatChainProb τ e ω J) :
    ∀ i : Fin m_st, 0 < hatWeight (e i) (τ ω) (J i) := by
  have hstep : ∀ r : Fin m_st, 0 < hatWeight (e r) (stageTime τ e ω J r.succ) (J r) := fun r => by
    by_contra hle; push Not at hle
    have h0 : hatWeight (e r) (stageTime τ e ω J r.succ) (J r) = 0 :=
      le_antisymm hle (hatWeight_nonneg ..)
    have hp0 : hatChainProb τ e ω J = 0 :=
      Finset.prod_eq_zero (f := fun r' : Fin m_st => hatWeight (e r') (stageTime τ e ω J r'.succ) (J r'))
        (Finset.mem_univ r) h0
    linarith only [hpos, hp0]
  have hrec : ∀ (k : ℕ) (i : Fin m_st), m_st - 1 - i.1 = k → 0 < hatWeight (e i) (τ ω) (J i) := by
    intro k
    induction k with
    | zero =>
        intro i hi
        have hlast : ¬ i.1 + 1 < m_st := by have := i.2; omega
        have hs := hstep i
        unfold stageTime at hs
        simp only [Fin.val_succ, hlast, ↓reduceDIte] at hs
        exact hs
    | succ k ih =>
        intro i hi
        have hlt : i.1 + 1 < m_st := by have := i.2; omega
        have hs := hstep i
        unfold stageTime at hs
        simp only [Fin.val_succ, hlt, ↓reduceDIte] at hs
        have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp only; omega)
        exact hatWeight_pos_of_finer_pos (he i hlt) hnext hs
  intro i
  exact hrec (m_st - 1 - i.1) i rfl

/-! ### Part 2: Universal `DisjointInterval` → `Comparisons d` Builder & Single-Interval Bound -/

/-- One deterministic interval `[start, stop]` for building a disjoint `Comparisons d` list
(reused uniformly for `primary` and `perClass l 0..3`). -/
structure DisjointInterval (d : ℕ) where
  sStamp : ℕ
  sExp : ℕ
  sPrice : PriceFunc d
  sPrice_nn : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → 0 ≤ sPrice.val u
  eStamp : ℕ
  eScale : DyadicScale
  ePrice : PriceFunc d
  ePrice_nn : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → 0 ≤ ePrice.val u
  hstamp : sStamp ≤ eStamp
  hexp : match eScale with | .zero => True | .dyadic je => sExp ≤ je
  hprice : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → ePrice.val u ≤ sPrice.val u
  hzero : eScale = .zero → ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → ePrice.val u = 0

namespace DisjointInterval

/-- Structural stage list for `items : List (DisjointInterval d)` (no `flatten`, O(1) indexing!). -/
def toStagesList {d : ℕ} : List (DisjointInterval d) → List (DisclosureStage d)
  | [] => []
  | a :: xs =>
      let s1 : DisclosureStage d := ⟨a.sStamp, a.sExp, a.sPrice, a.sPrice_nn⟩
      match a.eScale with
      | .zero => [s1]
      | .dyadic je => s1 :: ⟨a.eStamp, je, a.ePrice, a.ePrice_nn⟩ :: toStagesList xs

lemma toStagesList_mono {d : ℕ} :
    ∀ (items : List (DisjointInterval d)),
      items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) →
      ∀ (i : ℕ) (h : i + 1 < (toStagesList items).length),
        ((toStagesList items)[i]'(by omega)).stamp ≤ ((toStagesList items)[i + 1]'h).stamp ∧
        ((toStagesList items)[i]'(by omega)).exp ≤ ((toStagesList items)[i + 1]'h).exp ∧
        (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
          ((toStagesList items)[i + 1]'h).price.val u ≤ ((toStagesList items)[i]'(by omega)).price.val u)
  | [], _, _, h => by simp [toStagesList] at h
  | x :: xs, hp, i, h => by
      rw [List.pairwise_cons] at hp
      cases hsc : x.eScale with
      | zero =>
          simp only [toStagesList, hsc, List.length_singleton] at h
          omega
      | dyadic je =>
          simp only [toStagesList, hsc] at h ⊢
          match i with
          | 0 =>
              have hexp : x.sExp ≤ je := by have := x.hexp; rwa [hsc] at this
              exact ⟨x.hstamp, hexp, x.hprice⟩
          | 1 =>
              cases xs with
              | nil => simp [toStagesList] at h
              | cons y ys =>
                  have hxy := hp.1 y (List.mem_cons_self ..)
                  have hexp : je ≤ y.sExp := by have := hxy.2.1; rwa [hsc] at this
                  cases hy : y.eScale <;>
                    · simp only [toStagesList, hy]
                      exact ⟨hxy.1, hexp, hxy.2.2⟩
          | j + 2 =>
              exact toStagesList_mono xs hp.2 j (by simp only [List.length_cons] at h; omega)

/-- Build a monotone `DisclosureList d` from any pairwise-ordered `List (DisjointInterval d)`! -/
def buildList {d : ℕ} (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice)) :
    DisclosureList d where
  stages := toStagesList items
  stamp_mono := fun i h => (toStagesList_mono items hpair i h).1
  exp_mono := fun i h => (toStagesList_mono items hpair i h).2.1
  price_anti := fun i h u hu => (toStagesList_mono items hpair i h).2.2 u hu

lemma buildList_len {d : ℕ} (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice)) :
    (buildList items hpair).len = (toStagesList items).length := rfl

lemma buildList_len_bound {d : ℕ} :
    ∀ (items : List (DisjointInterval d)),
      items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) →
      ∀ i : Fin items.length, 2 * i.1 < (toStagesList items).length ∧ 2 * i.1 + 1 ≤ (toStagesList items).length
  | [], _, i => Fin.elim0 i
  | x :: xs, hp, i => by
      rw [List.pairwise_cons] at hp
      cases hsc : x.eScale with
      | zero =>
          have hxs : xs = [] := by
            cases xs with
            | nil => rfl
            | cons y ys => have h1 := (hp.1 y (List.mem_cons_self ..)).2.1; rw [hsc] at h1; exact False.elim h1
          subst hxs
          have hi0 : i.1 = 0 := by have := i.2; simp only [List.length_singleton] at this; omega
          simp only [toStagesList, hsc, List.length_singleton, hi0]; omega
      | dyadic je =>
          simp only [toStagesList, hsc, List.length_cons]
          match i with
          | ⟨0, _⟩ => dsimp only; omega
          | ⟨k + 1, hk⟩ =>
              have h1 := buildList_len_bound xs hp.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              dsimp only at h1 ⊢
              omega

lemma buildList_get_start {d : ℕ} :
    ∀ (items : List (DisjointInterval d))
      (hp : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
      (i : Fin items.length),
      (toStagesList items)[2 * i.1]'(buildList_len_bound items hp i).1 =
        ⟨(items[i.1]'i.2).sStamp, (items[i.1]'i.2).sExp,
          (items[i.1]'i.2).sPrice, (items[i.1]'i.2).sPrice_nn⟩
  | [], _, i => Fin.elim0 i
  | x :: xs, hp, i => by
      rw [List.pairwise_cons] at hp
      cases hsc : x.eScale with
      | zero =>
          have hxs : xs = [] := by
            cases xs with
            | nil => rfl
            | cons y ys => have h1 := (hp.1 y (List.mem_cons_self ..)).2.1; rw [hsc] at h1; exact False.elim h1
          subst hxs
          simp [toStagesList, hsc]
      | dyadic je =>
          match i with
          | ⟨0, _⟩ => simp [toStagesList, hsc]
          | ⟨k + 1, hk⟩ =>
              have h1 := buildList_get_start xs hp.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              simp only [toStagesList, hsc, show 2 * (k + 1) = (2 * k) + 2 by omega,
                List.getElem_cons_succ]
              exact h1

lemma buildList_get_stop_dyadic {d : ℕ} :
    ∀ (items : List (DisjointInterval d)),
      items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) →
      ∀ (i : Fin items.length) (je : ℕ),
      (items[i.1]'i.2).eScale = .dyadic je →
      ∃ hlt : 2 * i.1 + 1 < (toStagesList items).length,
        (toStagesList items)[2 * i.1 + 1]'hlt =
          ⟨(items[i.1]'i.2).eStamp, je, (items[i.1]'i.2).ePrice, (items[i.1]'i.2).ePrice_nn⟩
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hp, i, je', hje' => by
      rw [List.pairwise_cons] at hp
      cases hsc : x.eScale with
      | zero =>
          have hxs : xs = [] := by
            cases xs with
            | nil => rfl
            | cons y ys => have h1 := (hp.1 y (List.mem_cons_self ..)).2.1; rw [hsc] at h1; exact False.elim h1
          subst hxs
          have hi0 : i.1 = 0 := by have := i.2; simp only [List.length_singleton] at this; omega
          simp only [hi0, List.getElem_cons_zero] at hje'
          rw [hsc] at hje'; cases hje'
      | dyadic je =>
          match i with
          | ⟨0, _⟩ =>
              simp only [List.getElem_cons_zero] at hje'
              rw [hsc] at hje'; injection hje' with hjeEq; subst hjeEq
              refine ⟨by simp [toStagesList, hsc], by simp [toStagesList, hsc]⟩
          | ⟨k + 1, hk⟩ =>
              obtain ⟨hlt, hget⟩ := buildList_get_stop_dyadic xs hp.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ je' hje'
              refine ⟨by simp only [toStagesList, hsc, List.length_cons]; dsimp only at hlt ⊢; omega, ?_⟩
              simp only [toStagesList, hsc, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
                List.getElem_cons_succ]
              exact hget

lemma buildList_stop_zero {d : ℕ} :
    ∀ (items : List (DisjointInterval d)),
      items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) →
      ∀ (i : Fin items.length),
      (items[i.1]'i.2).eScale = .zero →
      2 * i.1 + 1 = (toStagesList items).length
  | [], _, i, _ => Fin.elim0 i
  | x :: xs, hp, i, hz => by
      rw [List.pairwise_cons] at hp
      cases hsc : x.eScale with
      | zero =>
          have hxs : xs = [] := by
            cases xs with
            | nil => rfl
            | cons y ys => have h1 := (hp.1 y (List.mem_cons_self ..)).2.1; rw [hsc] at h1; exact False.elim h1
          subst hxs
          simp [toStagesList, hsc]
      | dyadic je =>
          match i with
          | ⟨0, _⟩ => simp only [List.getElem_cons_zero] at hz; rw [hsc] at hz; cases hz
          | ⟨k + 1, hk⟩ =>
              have h1 := buildList_stop_zero xs hp.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hz
              simp only [toStagesList, hsc, List.length_cons]; dsimp only at h1 ⊢; omega

/-- Construct `Comparisons d` from any pairwise-ordered `List (DisjointInterval d)`! -/
noncomputable def toComparisons {d : ℕ} {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice)) :
    Comparisons d :=
  let L := buildList items hpair
  L.toComparisons_disjoint mask hmask_ref τ z hν₀ hρ
    (m_int := items.length)
    (start := fun i => ⟨2 * i.1, by rw [buildList_len]; have := (buildList_len_bound items hpair i).1; omega⟩)
    (stop := fun i => ⟨2 * i.1 + 1, by rw [buildList_len]; have := (buildList_len_bound items hpair i).2; omega⟩)
    (hmono := fun i j hij => by change 2 * i.1 ≤ 2 * j.1; omega)
    (hle := fun i => by change 2 * i.1 ≤ 2 * i.1 + 1; omega)
    (hdisj := fun i j hij => by dsimp only; omega)

/-- Individual interval cost summand of `Comparisons d` (sums over `i` to `C.cost`). -/
noncomputable def intervalCost {d : ℕ} (C : Comparisons d) (i : Fin C.m) : ℝ :=
  let _ : Fintype C.Ω := C.finite
  ∑ x : C.Ω, C.F.p x *
    (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
      (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
      priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))

lemma sum_intervalCost_eq_cost {d : ℕ} (C : Comparisons d) :
    ∑ i : Fin C.m, intervalCost C i = C.cost := rfl

/-- Exact pairing identity at interval `i`'s stop index for BOTH `.dyadic` and `.zero`! -/
theorem pairing_eq_stop {d : ℕ} {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (i : Fin items.length)
    (vec : Ω → ℝ → Fin d → ℝ)
    (hvec_pfx : ∀ ω₁ ω₂, mask (items[i.1]'i.2).eStamp ω₁ = mask (items[i.1]'i.2).eStamp ω₂ → ∀ x, vec ω₁ x = vec ω₂ x) :
    let L := buildList items hpair
    let C := toComparisons mask hmask_ref τ z hν₀ hρ items hpair
    let stopI : Fin (L.len + 1) := ⟨2 * i.1 + 1, by
      rw [buildList_len]; have := (buildList_len_bound items hpair i).2; omega⟩
    (∑ ω : Ω, ρ ω * dotProduct (lawMean (Pi.single (z ω) (1 : ℝ)))
        (hatInterp (items[i.1]'i.2).eScale (vec ω) (τ ω))) =
      ∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
        dotProduct (lawMean (C.μ stopI x)) (vec x.1 (stageTime τ L.eFn x.1 x.2 stopI)) := by
  classical
  intro L C stopI
  cases hsc : (items[i.1]'i.2).eScale with
  | zero =>
      have heq : 2 * i.1 + 1 = L.len := buildList_stop_zero items hpair i hsc
      have hnotlt : ¬ stopI.1 < L.len := by dsimp only [stopI]; omega
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hconst : ∀ J : NodeTuple L.eFn,
          (ρ ω * hatChainProb τ L.eFn ω J) *
            dotProduct (lawMean (C.μ stopI (ω, J))) (vec ω (stageTime τ L.eFn ω J stopI)) =
          hatChainProb τ L.eFn ω J *
            (ρ ω * dotProduct (lawMean (Pi.single (z ω) (1 : ℝ))) (vec ω (τ ω))) := fun J => by
        have hμ : C.μ stopI (ω, J) = Pi.single (z ω) (1 : ℝ) := by
          change (if h : stopI.1 < L.len then _ else Pi.single (z ω) 1) = _; rw [dite_eq_right hnotlt]
        have hst : stageTime τ L.eFn ω J stopI = τ ω := by
          unfold stageTime; rw [dite_eq_right hnotlt]
        rw [hμ, hst]; ring
      simp_rw [hconst, ← Finset.sum_mul, hatChainProb_sum_one, one_mul]
      rfl
  | dyadic je =>
      obtain ⟨hlt, hget⟩ := buildList_get_stop_dyadic items hpair i je hsc
      let jFin : Fin L.len := ⟨2 * i.1 + 1, hlt⟩
      have hst_eq : L.stampFn jFin = (items[i.1]'i.2).eStamp := by
        unfold DisclosureList.stampFn; exact congrArg DisclosureStage.stamp hget
      have he_eq : L.eFn jFin = je := by
        unfold DisclosureList.eFn; exact congrArg DisclosureStage.exp hget
      have hpair_eq := extHat_pairing_eq_hatInterp ν₀ z hρ τ L.eFn L.eFn_mono
        (fun k ω => mask (L.stampFn k) ω)
        (fun k hk ω u hm => hmask_ref (L.stampFn_mono k hk) u ω hm)
        jFin vec (fun ω₁ ω₂ hm => hvec_pfx ω₁ ω₂ (by simpa only [hst_eq] using hm))
      have hcast_hat : ∀ (e1 e2 : ℕ) (h : e1 = e2) (f : ℝ → Fin d → ℝ) (t : ℝ),
          hatInterp (.dyadic e1) f t = hatInterp (.dyadic e2) f t := by rintro _ _ rfl _ _; rfl
      trans ∑ ω : Ω, ρ ω * dotProduct (lawMean (Pi.single (z ω) (1 : ℝ)))
          (hatInterp (.dyadic (L.eFn jFin)) (vec ω) (τ ω))
      · refine Finset.sum_congr rfl fun ω _ => by rw [hcast_hat _ _ he_eq]
      · rw [← hpair_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hlt' : stopI.1 < L.len := hlt
        have hμ : C.μ stopI x =
            Feedback.posterior ν₀ z ρ (Feedback.likelihood (fun ω => mask (L.stampFn jFin) ω)
              (mask (L.stampFn jFin) x.1) τ (L.eFn jFin) (x.2 jFin)) := by
          change (if h : stopI.1 < L.len then _ else _) = _; rw [dite_eq_left hlt']
        have hst : stageTime τ L.eFn x.1 x.2 stopI = dyadicNode (L.eFn jFin) (x.2 jFin) := by
          unfold stageTime; rw [dite_eq_left hlt']
        rw [hμ, hst]; rfl

/-- Exact start-stage sublinear expectation in `toComparisons` equals `scaleLawExp`! -/
theorem expect_start_sublinear {d : ℕ} {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (i : Fin items.length) (f : SublinearFunc d) :
    let L := buildList items hpair
    let C := toComparisons mask hmask_ref τ z hν₀ hρ items hpair
    let startI : Fin (L.len + 1) := ⟨2 * i.1, by
      rw [buildList_len]; have := (buildList_len_bound items hpair i).1; omega⟩
    (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
        f.toFun (lawMean (C.μ startI x))) =
      scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).sStamp) (.dyadic (items[i.1]'i.2).sExp) f := by
  classical
  intro L C startI
  have hlt : 2 * i.1 < L.len := (buildList_len_bound items hpair i).1
  have hget := buildList_get_start items hpair i
  let jFin : Fin L.len := ⟨2 * i.1, hlt⟩
  have hst_eq : L.stampFn jFin = (items[i.1]'i.2).sStamp := congrArg DisclosureStage.stamp hget
  have he_eq : L.eFn jFin = (items[i.1]'i.2).sExp := congrArg DisclosureStage.exp hget
  have heq := extHat_expect_sublinear_eq_scaleLawExp ν₀ z hρ τ L.eFn L.eFn_mono
    (fun k ω => mask (L.stampFn k) ω)
    (fun k hk ω u hm => hmask_ref (L.stampFn_mono k hk) u ω hm)
    f startI
  dsimp only at heq
  rw [dite_eq_left hlt] at heq
  change _ = _
  trans scaleLawExp ρ τ z ν₀ (fun ω => mask (L.stampFn jFin) ω) (.dyadic (L.eFn jFin)) f
  · exact heq
  · have hsc_cast : ∀ (s1 s2 e1 e2 : ℕ), s1 = s2 → e1 = e2 →
        scaleLawExp ρ τ z ν₀ (mask s1) (.dyadic e1) f = scaleLawExp ρ τ z ν₀ (mask s2) (.dyadic e2) f := by
      rintro _ _ _ _ rfl rfl; rfl
    exact hsc_cast _ _ _ _ hst_eq he_eq

/-- Exact stop-stage sublinear expectation in `toComparisons` equals `scaleLawExp`! -/
theorem expect_stop_sublinear {d : ℕ} {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (i : Fin items.length) (f : SublinearFunc d) :
    let L := buildList items hpair
    let C := toComparisons mask hmask_ref τ z hν₀ hρ items hpair
    let stopI : Fin (L.len + 1) := ⟨2 * i.1 + 1, by
      rw [buildList_len]; have := (buildList_len_bound items hpair i).2; omega⟩
    (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
        f.toFun (lawMean (C.μ stopI x))) =
      scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).eStamp) (items[i.1]'i.2).eScale f := by
  classical
  intro L C stopI
  have heq := extHat_expect_sublinear_eq_scaleLawExp ν₀ z hρ τ L.eFn L.eFn_mono
    (fun k ω => mask (L.stampFn k) ω)
    (fun k hk ω u hm => hmask_ref (L.stampFn_mono k hk) u ω hm)
    f stopI
  dsimp only at heq
  cases hsc : (items[i.1]'i.2).eScale with
  | zero =>
      have hlen : 2 * i.1 + 1 = L.len := buildList_stop_zero items hpair i hsc
      rw [dite_eq_right (by dsimp only [stopI]; omega)] at heq
      exact heq
  | dyadic je =>
      obtain ⟨hlt, hget⟩ := buildList_get_stop_dyadic items hpair i je hsc
      have hlt' : stopI.1 < L.len := hlt
      rw [dite_eq_left hlt'] at heq
      let jFin : Fin L.len := ⟨2 * i.1 + 1, hlt⟩
      have hst_eq : L.stampFn jFin = (items[i.1]'i.2).eStamp := congrArg DisclosureStage.stamp hget
      have he_eq : L.eFn jFin = je := congrArg DisclosureStage.exp hget
      refine heq.trans ?_
      have hsc_cast : ∀ (s1 s2 e1 e2 : ℕ), s1 = s2 → e1 = e2 →
          scaleLawExp ρ τ z ν₀ (mask s1) (.dyadic e1) f = scaleLawExp ρ τ z ν₀ (mask s2) (.dyadic e2) f := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hsc_cast _ _ _ _ hst_eq he_eq

/-- Exact evaluation of `C.Γ (start i)` and `C.Γ (stop i)` in `toComparisons`! -/
lemma gamma_start_stop_eq {d : ℕ} {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (i : Fin items.length) :
    let C := toComparisons mask hmask_ref τ z hν₀ hρ items hpair
    (∀ x u, (∀ j, 1 ≤ u j) → (C.Γ (C.start i) x).val u = (items[i.1]'i.2).sPrice.val u) ∧
    (∀ x u, (∀ j, 1 ≤ u j) → (C.Γ (C.stop i x) x).val u = (items[i.1]'i.2).ePrice.val u) := by
  intro C
  refine ⟨fun x u _ => ?_, fun x u hu => ?_⟩
  · have hlt : 2 * i.1 < (buildList items hpair).len := (buildList_len_bound items hpair i).1
    have hget := buildList_get_start items hpair i
    change (DisclosureList.gammaFn (buildList items hpair) ⟨2 * i.1, _⟩ x).val u = _
    unfold DisclosureList.gammaFn
    rw [dite_eq_left hlt]
    exact congrArg (fun st : DisclosureStage d => st.price.val u) hget
  · cases hsc : (items[i.1]'i.2).eScale with
    | zero =>
        have heq : 2 * i.1 + 1 = (buildList items hpair).len := buildList_stop_zero items hpair i hsc
        have hnotlt : ¬ (2 * i.1 + 1) < (buildList items hpair).len := by omega
        have h0 : (C.Γ (C.stop i x) x).val u = 0 := by
          change (DisclosureList.gammaFn _ ⟨2 * i.1 + 1, _⟩ x).val u = 0
          unfold DisclosureList.gammaFn; rw [dite_eq_right hnotlt]; rfl
        rw [h0, (items[i.1]'i.2).hzero hsc u hu]
    | dyadic je =>
        obtain ⟨hlt, hget⟩ := buildList_get_stop_dyadic items hpair i je hsc
        change (if h : 2 * i.1 + 1 < (toStagesList items).length then
          ((toStagesList items)[2 * i.1 + 1]'h).price else PriceFunc.zero d).val u = _
        rw [dite_eq_left hlt]
        exact congrArg (fun st : DisclosureStage d => st.price.val u) hget

/-- **One-Call Single-Vector Interval Bound (`single_interval_bound`)**:
bounds `|E_ρ[dotProduct (lawMean (Pi.single (z ω) 1)) (E.V *ᵥ hatInterp eScale (vec ω) (τ ω))]|`
directly via `eq_projection_single` + `toComparisons`! -/
theorem single_interval_bound {d m : ℕ} (hd : 1 ≤ d)
    {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (items : List (DisjointInterval d))
    (hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (i : Fin items.length)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) (hH_pd : PosDefOnΛ E H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hsP : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → (items[i.1]'i.2).sPrice.val u = extGamma E H u)
    (heP : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → (items[i.1]'i.2).ePrice.val u = extGamma E K u)
    (vec : Ω → ℝ → Fin m → ℝ)
    (hvec_pfx : ∀ ω₁ ω₂, mask (items[i.1]'i.2).eStamp ω₁ = mask (items[i.1]'i.2).eStamp ω₂ → ∀ x, vec ω₁ x = vec ω₂ x)
    {R_x : ℝ} (hRx : 0 ≤ R_x)
    (hvec_bd : ∀ (ω : Ω) (t : ℝ), 0 < ρ ω → 0 ≤ t → t ≤ 1 →
      vec ω t ∈ H ∧ extStarNorm E (vec ω t) ≤ R_x)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ τ ω ∧ τ ω ≤ 1) :
    let C := toComparisons mask hmask_ref τ z hν₀ hρ items hpair
    let hK_pd : PosDefOnΛ E K := posDefOnΛ_mono hKH hH_pd
    |∑ ω : Ω, ρ ω * dotProduct (lawMean (Pi.single (z ω) (1 : ℝ)))
        (E.V.mulVec (hatInterp (items[i.1]'i.2).eScale (vec ω) (τ ω)))| ≤
      ((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * (b ^ (-2 : ℤ) + b * intervalCost C i) +
      50 * R_x * scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).sStamp) (.dyadic (items[i.1]'i.2).sExp)
        (dualNormK_sublinear hH_pd) +
      51 * R_x * scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).eStamp) (items[i.1]'i.2).eScale
        (dualNormK_sublinear hK_pd) := by
  classical
  intro C hK_pd
  let _ : Fintype C.Ω := C.finite
  let L := buildList items hpair
  let startI : Fin (L.len + 1) := ⟨2 * i.1, by
    rw [buildList_len]; have := (buildList_len_bound items hpair i).1; omega⟩
  let stopI : Fin (L.len + 1) := ⟨2 * i.1 + 1, by
    rw [buildList_len]; have := (buildList_len_bound items hpair i).2; omega⟩
  have hlin : ∀ ω : Ω, E.V.mulVec (hatInterp (items[i.1]'i.2).eScale (vec ω) (τ ω)) =
      hatInterp (items[i.1]'i.2).eScale (fun t => E.V.mulVec (vec ω t)) (τ ω) := fun ω =>
    (hatInterp_linear_map E.V.mulVecLin (items[i.1]'i.2).eScale (vec ω) (τ ω)).symm
  simp_rw [hlin]
  rw [pairing_eq_stop mask hmask_ref τ z hν₀ hρ items hpair i
    (fun ω t => E.V.mulVec (vec ω t)) (fun ω₁ ω₂ hm t => by rw [hvec_pfx ω₁ ω₂ hm t])]
  have hF_nn : ∀ x : Ω × NodeTuple L.eFn, 0 ≤ ρ x.1 * hatChainProb τ L.eFn x.1 x.2 := fun x =>
    mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)
  have hF_sum1 : ∑ x : Ω × NodeTuple L.eFn, ρ x.1 * hatChainProb τ L.eFn x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hatChainProb_sum_one, mul_one]; exact hρ.2
  have hgs := gamma_start_stop_eq mask hmask_ref τ z hν₀ hρ items hpair i
  have hpt : ∀ x : Ω × NodeTuple L.eFn,
      (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
        |dotProduct (lawMean (C.μ stopI x)) (E.V.mulVec (vec x.1 (stageTime τ L.eFn x.1 x.2 stopI)))| ≤
      (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
        (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
            (b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
              (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
              priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))) +
          50 * R_x * dualNormK E H (lawMean (C.μ startI x)) +
          51 * R_x * dualNormK E K (lawMean (C.μ stopI x))) := fun x => by
    by_cases hp0 : ρ x.1 = 0
    · simp [hp0]
    · have hρ_pos : 0 < ρ x.1 := lt_of_le_of_ne (hρ.1 x.1) (Ne.symm hp0)
      have ht01 : 0 ≤ stageTime τ L.eFn x.1 x.2 stopI ∧ stageTime τ L.eFn x.1 x.2 stopI ≤ 1 := by
        unfold stageTime
        split_ifs with hlt
        · exact ⟨by unfold dyadicNode; positivity, by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le⟩
        · exact hτ01 x.1 hρ_pos
      obtain ⟨hvH, hvN⟩ := hvec_bd x.1 _ hρ_pos ht01.1 ht01.2
      have hlam : IsProbVec (C.μ startI x) := C.mart.prob startI x
      have hμ : IsProbVec (C.μ stopI x) := C.mart.prob stopI x
      have h1 := eq_projection_single hd E hKH hH_pd hb_lo hb1 hlam hμ hvH hRx hvN
      have hu : ∀ j, 1 ≤ lawU (C.μ startI x) j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam.1 (j, true)) (hlam.1 (j, false)))]
      have hcost : costIb E b H K (C.μ startI x) (C.μ stopI x) =
          b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
            (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
            priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x)) := by
        unfold costIb
        have h1s : (C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) = extGamma E H (lawU (C.μ startI x)) :=
          (hgs.1 x _ hu).trans (hsP _ hu)
        have h2s : (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x)) = extGamma E K (lawU (C.μ startI x)) :=
          (hgs.2 x _ hu).trans (heP _ hu)
        rw [h1s, h2s]; rfl
      rw [hcost] at h1
      refine mul_le_mul_of_nonneg_left ?_ (hF_nn x)
      have heq : (10 : ℝ) ^ (30 : ℕ) * R_x *
            (b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
              (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
              priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))) / Real.sqrt (d : ℝ) =
          ((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
            (b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
              (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
              priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))) := by ring
      linarith only [h1, heq]
  calc |∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
          dotProduct (lawMean (C.μ stopI x)) (E.V.mulVec (vec x.1 (stageTime τ L.eFn x.1 x.2 stopI)))|
      ≤ ∑ x : Ω × NodeTuple L.eFn, |(ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
          dotProduct (lawMean (C.μ stopI x)) (E.V.mulVec (vec x.1 (stageTime τ L.eFn x.1 x.2 stopI)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
          |dotProduct (lawMean (C.μ stopI x)) (E.V.mulVec (vec x.1 (stageTime τ L.eFn x.1 x.2 stopI)))| :=
        Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hF_nn x)]
    _ ≤ ∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
          (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
              (b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
                (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
                priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))) +
            50 * R_x * dualNormK E H (lawMean (C.μ startI x)) +
            51 * R_x * dualNormK E K (lawMean (C.μ stopI x))) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * (b ^ (-2 : ℤ) + b * intervalCost C i) +
        50 * R_x * scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).sStamp) (.dyadic (items[i.1]'i.2).sExp)
          (dualNormK_sublinear hH_pd) +
        51 * R_x * scaleLawExp ρ τ z ν₀ (mask (items[i.1]'i.2).eStamp) (items[i.1]'i.2).eScale
          (dualNormK_sublinear hK_pd) := by
        have hstart_eq := expect_start_sublinear mask hmask_ref τ z hν₀ hρ items hpair i (dualNormK_sublinear hH_pd)
        have hstop_eq := expect_stop_sublinear mask hmask_ref τ z hν₀ hρ items hpair i (dualNormK_sublinear hK_pd)
        have hcost_eq : intervalCost C i = ∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
            (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
              (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
              priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x)) := rfl
        rw [hcost_eq, ← hstart_eq, ← hstop_eq]
        have hsplit3 : ∀ f1 f2 f3 : Ω × NodeTuple L.eFn → ℝ,
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * (f1 x + f2 x + f3 x)) =
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * f1 x) +
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * f2 x) +
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * f3 x) := fun f1 f2 f3 => by
          simp_rw [mul_add, Finset.sum_add_distrib]
        have hsplit2 : ∀ f1 f2 : Ω × NodeTuple L.eFn → ℝ,
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * (f1 x + f2 x)) =
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * f1 x) +
            (∑ x, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) * f2 x) := fun f1 f2 => by
          simp_rw [mul_add, Finset.sum_add_distrib]
        conv_lhs => rw [hsplit3]
        congr 1
        · congr 1
          · have hsum_split : (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
                  (b ^ (-2 : ℤ) + b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
                    (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
                    priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))))) =
                (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                  (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * b ^ (-2 : ℤ))) +
                (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                  (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
                    (b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
                      (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
                      priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))))) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ => by ring
            have h1 : (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * b ^ (-2 : ℤ))) =
                ((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * b ^ (-2 : ℤ) := by
              rw [← Finset.sum_mul, hF_sum1, one_mul]
            have h2 : (∑ x : Ω × NodeTuple L.eFn, (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                (((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) *
                  (b * (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
                    (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
                    priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))))) =
                ((10 : ℝ) ^ (30 : ℕ) * R_x / Real.sqrt (d : ℝ)) * (b * ∑ x : Ω × NodeTuple L.eFn,
                  (ρ x.1 * hatChainProb τ L.eFn x.1 x.2) *
                    (((C.Γ (C.start i) x).val (lawU (C.μ (C.start i) x)) -
                      (C.Γ (C.stop i x) x).val (lawU (C.μ (C.start i) x))) +
                      priceEntropy (C.μ (C.start i) x) (C.μ (C.stop i x) x))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
            rw [hsum_split, h1, h2]; ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring

end DisjointInterval

/-! ### Part 3: Root Table Identity, Flat `nodeRemVec` Expansion, Prefix-Measurability, & `nodeB`/`nodeJ` -/

/-- At `root` (`inp = rootNodeInput`, `q_in = rootProfile`), `nodeRemVec ... r 0 = 0` for every
`r` with `r.validMarks`! -/
lemma root_nodeRemVec_zero {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {core : NodeCore d (rootNodeInput hd hn v hv)}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    (r : NodeReply A (.mk core children)) (hvalid : r.validMarks) :
    nodeRemVec hAsub (t := .mk core children) (rootProfile d n) (rootAux_abs_le_one n) r 0 = 0 := by
  have hid := tree_node_identity hAsub (.mk core children) (rootProfile d n) (rootAux_abs_le_one n) r 0
  have hact0 : NodeReply.treeActionVec r 0 = 0 := by
    ext i
    rw [← sum_ctrlSite_action_eq_treeActionVec r 0 i]
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun k _ => by simp
  have hcoeff0 : (fun j : Fin (rootNodeInput hd hn v hv).n_v =>
      (if r.marks j ≤ 0 then (1 : ℝ) else 0) - (rootProfile d n).eval j 0) = 0 := by
    funext j
    have hm_pos : 0 < r.marks j := (hvalid.2 j).1
    rw [ite_eq_right (not_le.mpr hm_pos), rootProfile_eval d n j 0, sub_zero]
    rfl
  have hLHS : (rootNodeInput hd hn v hv).E.V.mulVec (hatInterp (rootNodeInput hd hn v hv).h_star
      (fun s => (SteinitzNode.mk core children).liftedErrorAny
        (fun j => (if NodeReply.marksAny r j ≤ s then (1 : ℝ) else 0) - (rootProfile d n).eval j s)) 0) = 0 := by
    have h0 : hatInterp (rootNodeInput hd hn v hv).h_star
        (fun s => (SteinitzNode.mk core children).liftedErrorAny
          (fun j => (if NodeReply.marksAny r j ≤ s then (1 : ℝ) else 0) - (rootProfile d n).eval j s)) 0 = 0 := by
      change core.liftedError (fun j => (if r.marks j ≤ 0 then (1 : ℝ) else 0) - (rootProfile d n).eval j 0) = 0
      rw [hcoeff0]
      unfold NodeCore.liftedError
      simp
    rw [h0, Matrix.mulVec_zero]
  have hLHS' : (rootNodeInput hd hn v hv).E.V.mulVec (hatInterp (rootNodeInput hd hn v hv).h_star
      (fun s => (SteinitzNode.mk core children).liftedErrorAny
        (fun j => (if NodeReply.marksAny r j ≤ s then (1 : ℝ) else 0) - (rootProfile d n).eval j s)) 0) =
      NodeReply.treeActionVec r 0 + nodeRemVec hAsub (t := .mk core children) (rootProfile d n) (rootAux_abs_le_one n) r 0 := hid
  rw [hLHS, hact0, zero_add] at hLHS'
  exact hLHS'.symm

/-- Unified root `table` identity for EVERY positive-probability `ω` (both `none` and `some j`)! -/
lemma treeRule_table_eq_dot_nodeRemVec {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {core : NodeCore d (rootNodeInput hd hn v hv)}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Feedback.Test d n (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A → ℝ}
    (hs : (treeRule (core := core) (children := children)
      (by have := q_pos_of_largeBandDim hd; omega) A hA hAsub ν₀ hν₀).Consistent ρ)
    {ω : Feedback.Test d n (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A}
    (hω : 0 < ρ ω) :
    let hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
    let g := treeRule (core := core) (children := children) hd1 A hA hAsub ν₀ hν₀
    g.table v ω =
      dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
        (nodeRemVec hAsub (t := .mk core children) (rootProfile d n) (rootAux_abs_le_one n)
          ω.2.1 (treeTime ω.2.1 ω.2.2.1)) ∧
      0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1 := by
  have hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  let g := treeRule (core := core) (children := children) hd1 A hA hAsub ν₀ hν₀
  obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hω
  have hcert := treeRule_cert hd1 A hA hAsub ν₀ hν₀ hσ ω.1
  have hvalid : ω.2.1.validMarks := hplay ▸ hcert.validMarks
  rcases ω with ⟨a, r, u, i, s⟩
  dsimp only at hplay hvalid ⊢
  have htab := treeRule_table_eq hd hn v hv A hA hAsub ν₀ hν₀ hσ a u i s
  dsimp only at htab
  rw [hplay] at htab
  have hdot : ∀ w : Fin d → ℝ,
      dotProduct (lawMean (Pi.single (i, s) (1 : ℝ))) w = Feedback.Rule.sign s * w i := fun w =>
    dotProduct_lawMean_single (i, s) w
  rw [hdot]
  cases u with
  | none =>
      have hrem0 := root_nodeRemVec_zero hd hn v hv hAsub r hvalid
      refine ⟨?_, le_rfl, zero_le_one⟩
      refine htab.trans ?_
      dsimp only
      exact (mul_zero (Feedback.Rule.sign s)).symm.trans
        (congrArg (fun w : Fin d → ℝ => Feedback.Rule.sign s * w i) hrem0.symm)
  | some j =>
      have hrm : r.ruleMarks j = r.marks j := by
        unfold NodeReply.ruleMarks
        exact congrFun (ite_eq_left hvalid) j
      have h01 := hvalid.2 j
      have ht : treeTime r (some j) = r.marks j := hrm
      refine ⟨htab.trans ?_, ht.symm ▸ h01.1.le, ht.symm ▸ h01.2.le⟩
      dsimp only
      exact congrArg (fun t => Feedback.Rule.sign s *
        nodeRemVec hAsub (t := .mk core children) (rootProfile d n) (rootAux_abs_le_one n) r t i) ht.symm

/-- Root class index `core.l` of any `SteinitzNode`. -/
def SteinitzNode.rootClass {d : ℕ} : ∀ {inp : NodeInput d}, SteinitzNode d inp → ℕ
  | _, .mk core _ => core.l

/-- Local remainder vector at a single `PackedNode` `v` (excluding recursive children's `nodeRemVec`
and excluding terminal `bandTermW`!). -/
noncomputable def PackedNode.localRemVec {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (r_root : NodeReply A (.mk rootCore rootChildren)) (x : ℝ) : Fin d → ℝ :=
  v.inp.E.V.mulVec (hatInterp v.inp.h_star (nodeDv hAsub (v.fe.emb.q_in r_root) (v.fe.emb.extract r_root)) x) +
  ∑ β : Fin v.core.D.numBands,
    (v.core.Ehat.V.mulVec (hatInterp (v.core.bandExitScale β) (bandU0 hAsub (v.fe.emb.q_in r_root) v.fe.emb.ha_aux (v.fe.emb.extract r_root) β) x) +
     v.core.Ehat.V.mulVec (hatInterp (v.core.bandExitScale β) (bandY hAsub (v.fe.emb.q_in r_root) v.fe.emb.ha_aux (v.fe.emb.extract r_root) β) x) +
     v.core.Ehat.V.mulVec (hatInterp v.inp.h_star (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in r_root) v.fe.emb.ha_aux (v.fe.emb.extract r_root) β s)) x))

/-- Terminal remainder vector at a single `PackedTermBand` `tb`. -/
noncomputable def PackedTermBand.termRemVec {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (r_root : NodeReply A (.mk rootCore rootChildren)) (x : ℝ) : Fin d → ℝ :=
  tb.node.core.Ehat.V.mulVec (hatInterp (tb.node.core.bandExitScale tb.β)
    (bandTermW hAsub (tb.node.fe.emb.q_in r_root) tb.node.fe.emb.ha_aux (tb.node.fe.emb.extract r_root) tb.β) x)

/-- Exact flat expansion of `nodeRemVec` into `fe.terminalBands` + `∑_{l < L} fe.nodesInClass l`
for ANY `L > core.l`! -/
theorem FullNodeEmbed.nodeRemVec_flat_sum {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (r_root : NodeReply A (.mk rootCore rootChildren)) (x : ℝ) :
    ∀ {inp : NodeInput d} {core : NodeCore d inp}
      {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
        (.mk core children))
      (L : ℕ), core.l < L →
      nodeRemVec hAsub (t := .mk core children) (fe.emb.q_in r_root) fe.emb.ha_aux (fe.emb.extract r_root) x =
        (fe.terminalBands.map fun tb => tb.termRemVec r_root x).sum +
        ∑ l ∈ Finset.range L, ((fe.nodesInClass l).map fun v => v.localRemVec r_root x).sum := by
  classical
  intro inp core children fe L hL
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
                | mk cc2 _ =>
                    have := child_class_lt cc β' h1 h2 h3 cc2
                    change cc2.l < l; omega
              exact ih2 β' _ _ (fe''.child β' h1 h2 h3) hch_lt
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
  have hrec : ∀ {inp' : NodeInput d} (t' : SteinitzNode d inp')
      (fe' : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t')
      (L' : ℕ), t'.rootClass < L' →
      nodeRemVec hAsub (t := t') (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) x =
        (fe'.terminalBands.map fun tb => tb.termRemVec r_root x).sum +
        ∑ l ∈ Finset.range L', ((fe'.nodesInClass l).map fun v => v.localRemVec r_root x).sum := by
    intro inp' t'
    induction t' with
    | @mk inp' cCore cCh ih =>
        intro fe' L' hL'
        change cCore.l < L' at hL'
        have hself_mem : cCore.l ∈ Finset.range L' := Finset.mem_range.mpr hL'
        have hch_zero : ∀ β (hS : (cCore.D.bands β).isLarge = false)
            (hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i))
            (hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card) (l : ℕ),
            cCore.l ≤ l → (fe'.child β hS hB hR).nodesInClass l = [] := fun β hS hB hR l hl => by
          have hch_lt : (cCh β (cCore.mkChildInput β hS hB hR) (cCore.childInput_eq_some β hS hB hR)).rootClass < l := by
            cases hcc : cCh β (cCore.mkChildInput β hS hB hR) (cCore.childInput_eq_some β hS hB hR) with
            | mk cc2 _ =>
                have := child_class_lt cCore β hS hB hR cc2
                change cc2.l < l; omega
          exact hsub_empty l _ (fe'.child β hS hB hR) hch_lt
        have hcls_split : (∑ l ∈ Finset.range L', ((fe'.nodesInClass l).map fun v => v.localRemVec r_root x).sum) =
            (PackedNode.mk inp' cCore cCh fe').localRemVec r_root x +
            ∑ β : Fin cCore.D.numBands,
              if hS : (cCore.D.bands β).isLarge = false then
                if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                  if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                    ∑ l ∈ Finset.range L', (((fe'.child β hS hB hR).nodesInClass l).map fun v => v.localRemVec r_root x).sum
                  else 0
                else 0
              else 0 := by
          rw [← Finset.add_sum_erase _ _ hself_mem]
          have hself : ((fe'.nodesInClass cCore.l).map fun v => v.localRemVec r_root x).sum =
              (PackedNode.mk inp' cCore cCh fe').localRemVec r_root x := by
            unfold FullNodeEmbed.nodesInClass; simp
          rw [hself]
          congr 1
          have hother : ∀ l ∈ (Finset.range L').erase cCore.l,
              ((fe'.nodesInClass l).map fun v => v.localRemVec r_root x).sum =
              ∑ β : Fin cCore.D.numBands,
                if hS : (cCore.D.bands β).isLarge = false then
                  if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                    if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                      (((fe'.child β hS hB hR).nodesInClass l).map fun v => v.localRemVec r_root x).sum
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
            rw [hch_zero β hS hB hR cCore.l le_rfl]
            simp
          · simp
          · simp
          · simp
        have hterm_split : (fe'.terminalBands.map fun tb => tb.termRemVec r_root x).sum =
            ∑ β : Fin cCore.D.numBands,
              if hS : (cCore.D.bands β).isLarge = false then
                if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                  if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                    ((fe'.child β hS hB hR).terminalBands.map fun tb => tb.termRemVec r_root x).sum
                  else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
                else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
              else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x) := by
          conv_lhs => unfold FullNodeEmbed.terminalBands
          rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map, ← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun β _ => ?_
          dsimp only [Function.comp_apply]
          split_ifs <;> first | rfl | simp [PackedTermBand.termRemVec]
        rw [hcls_split, hterm_split, nodeRemVec_eq_add_sum_nodeRemBand]
        dsimp only [nodeRemBand]
        conv_rhs => arg 2; arg 1; unfold PackedNode.localRemVec
        have hrearr : ∀ (a b c : Fin d → ℝ), a + (b + c) = b + (a + c) := fun a b c => by
          rw [← add_assoc, add_comm a b, add_assoc]
        have hband_step : ∀ β : Fin cCore.D.numBands,
            cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandU0 hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x) +
            cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandY hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x) +
            cCore.Ehat.V.mulVec (hatInterp inp'.h_star (fun s => augJoin 0 (bandR hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β s)) x) +
            (if hSmall : (cCore.D.bands β).isLarge = false then
              if hBig : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                if hRet : 1 ≤ (cCore.smallSetup β hSmall hBig).retIdx.card then
                  nodeRemVec hAsub (t := cCh β (cCore.mkChildInput β hSmall hBig hRet) (cCore.childInput_eq_some β hSmall hBig hRet))
                    (smallClipQPrime hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β hSmall hBig)
                    (childAux_abs_le_one cCore fe'.emb.ha_aux β hSmall hBig hRet)
                    ((fe'.emb.extract r_root).childOf β (cCore.childInput_eq_some β hSmall hBig hRet)) x
                else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
              else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
            else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)) =
            (if hS : (cCore.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                  ((fe'.child β hS hB hR).terminalBands.map fun tb => tb.termRemVec r_root x).sum
                else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
              else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)
            else cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandTermW hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x)) +
            ((cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandU0 hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x) +
              cCore.Ehat.V.mulVec (hatInterp (cCore.bandExitScale β) (bandY hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β) x) +
              cCore.Ehat.V.mulVec (hatInterp inp'.h_star (fun s => augJoin 0 (bandR hAsub (fe'.emb.q_in r_root) fe'.emb.ha_aux (fe'.emb.extract r_root) β s)) x)) +
             (if hS : (cCore.D.bands β).isLarge = false then
              if hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i) then
                if hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card then
                  ∑ l ∈ Finset.range L', (((fe'.child β hS hB hR).nodesInClass l).map fun v => v.localRemVec r_root x).sum
                else 0
              else 0
            else 0)) := fun β => by
          by_cases hS : (cCore.D.bands β).isLarge = false
          · by_cases hB : IsLargeBandDim (∑ i ∈ (cCore.D.bands β).groups, cCore.data.r i)
            · by_cases hR : 1 ≤ (cCore.smallSetup β hS hB).retIdx.card
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
                have hSome := cCore.childInput_eq_some β hS hB hR
                have hch_lt : (cCh β (cCore.mkChildInput β hS hB hR) hSome).rootClass < L' := by
                  cases hcc : cCh β (cCore.mkChildInput β hS hB hR) hSome with
                  | mk cc2 _ => have := child_class_lt cCore β hS hB hR cc2; change cc2.l < L'; omega
                have hih := ih β _ hSome (fe'.child β hS hB hR) L' hch_lt
                change _ + nodeRemVec hAsub (t := cCh β (cCore.mkChildInput β hS hB hR) hSome)
                    ((fe'.child β hS hB hR).emb.q_in r_root) (fe'.child β hS hB hR).emb.ha_aux
                    ((fe'.child β hS hB hR).emb.extract r_root) x = _
                rw [hih, hrearr]
              · simp only [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR, add_zero]; rw [add_comm]
            · simp only [dite_eq_left hS, dite_eq_right hB, add_zero]; rw [add_comm]
          · simp only [dite_eq_right hS, add_zero]; rw [add_comm]
        simp_rw [hband_step, Finset.sum_add_distrib]
        rw [hrearr]
        congr 1
        exact (add_assoc _ _ _).symm
  exact hrec (.mk core children) fe L hL

/-- Prefix-measurability of band `β`'s reply components at `stamp ≥ bandAfterStamp β`! -/
lemma FullNodeEmbed.mask_ge_after_imp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children))
    (β : Fin core.D.numBands) {k : ℕ}
    (hk : SteinitzNode.bandAfterStamp core children fe.emb.off β ≤ k)
    {r₁ r₂ : NodeReply A (.mk rootCore rootChildren)}
    (hm : NodeReply.mask hA 0 k r₁ = NodeReply.mask hA 0 k r₂) :
    fe.emb.q_in r₁ = fe.emb.q_in r₂ ∧
    BandEntryEq β (fe.emb.extract r₁) (fe.emb.extract r₂) ∧
    ((fe.emb.extract r₁) β).2.2.1 = ((fe.emb.extract r₂) β).2.2.1 ∧
    ((fe.emb.extract r₁) β).2.2.2 = ((fe.emb.extract r₂) β).2.2.2 := by
  have hs0 : fe.emb.off ≤ SteinitzNode.bandStartStamp core children fe.emb.off β :=
    off_le_bandStartStamp core children fe.emb.off β
  have hrep_lt : SteinitzNode.bandRepStamp core children fe.emb.off β < k := by
    unfold SteinitzNode.bandAfterStamp at hk; omega
  have hst_lt : SteinitzNode.bandStartStamp core children fe.emb.off β < k := by
    unfold SteinitzNode.bandRepStamp at hrep_lt; omega
  have hq : fe.emb.q_in r₁ = fe.emb.q_in r₂ :=
    fe.emb.hq_in_prefix r₁ r₂ (NodeReply.mask_refine hA (by omega) hm)
  have hm_ex : NodeReply.mask hA fe.emb.off k (fe.emb.extract r₁) =
      NodeReply.mask hA fe.emb.off k (fe.emb.extract r₂) :=
    fe.emb.hmask_extract k r₁ r₂ hm
  have hentry : BandEntryEq β (fe.emb.extract r₁) (fe.emb.extract r₂) :=
    bandEntryEq_of_mask_eq hst_lt hm_ex
  have hβ_eq := congrFun hm_ex β
  dsimp only [NodeReply.mask] at hβ_eq
  simp only [hst_lt, hrep_lt, ↓reduceIte] at hβ_eq
  have hfin : ((fe.emb.extract r₁) β).2.2.2 = ((fe.emb.extract r₂) β).2.2.2 :=
    congrArg (fun p => p.2.2.2) hβ_eq
  have hbody_mapped := congrArg (fun p => p.2.2.1) hβ_eq
  dsimp only at hbody_mapped
  have hbody : ((fe.emb.extract r₁) β).2.2.1 = ((fe.emb.extract r₂) β).2.2.1 := by
    rcases Option.eq_none_or_eq_some (core.childInput β) with hN | ⟨cinp, hS⟩
    · have hid : ∀ o : OptCase (core.childInput β) (fun cinp h => NodeReply A (children β cinp h))
          (fun _ => TermBody (core.D.bands β).isLarge core β),
          OptCase.map
            (fun _cinp _h rc => NodeReply.mask hA (SteinitzNode.bandStartStamp core children fe.emb.off β + 1) k rc)
            (fun _ tb => tb) o = o := fun o =>
        OptCase.map_id _ _ o
          (fun _ h => absurd (hN.symm.trans h) (by simp))
          (fun _ _ => rfl)
      rwa [hid, hid] at hbody_mapped
    · have hcs := bandChildStamps_eq_some core children β hS
      have hend : (SteinitzNode.bandStartStamp core children fe.emb.off β + 1) + (children β cinp hS).numStamps ≤ k := by
        unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at hk; rw [hcs] at hk; omega
      have hid : ∀ o : OptCase (core.childInput β) (fun cinp h => NodeReply A (children β cinp h))
          (fun _ => TermBody (core.D.bands β).isLarge core β),
          OptCase.map
            (fun _cinp _h rc => NodeReply.mask hA (SteinitzNode.bandStartStamp core children fe.emb.off β + 1) k rc)
            (fun _ tb => tb) o = o := fun o =>
        OptCase.map_id _ _ o
          (fun cinp' h' rc => by
            have heq : cinp' = cinp := Option.some.inj (h'.symm.trans hS)
            subst heq; exact NodeReply.mask_of_end_le hA _ _ hend rc)
          (fun h' _ => absurd (hS.symm.trans h') (by simp))
      rwa [hid, hid] at hbody_mapped
  exact ⟨hq, hentry, hbody, hfin⟩

lemma FullNodeEmbed.mask_ge_out_imp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children))
    {k : ℕ} (hk : fe.outStamp ≤ k)
    {r₁ r₂ : NodeReply A (.mk rootCore rootChildren)}
    (hm : NodeReply.mask hA 0 k r₁ = NodeReply.mask hA 0 k r₂) :
    fe.emb.q_in r₁ = fe.emb.q_in r₂ ∧ fe.emb.extract r₁ = fe.emb.extract r₂ := by
  have hend : fe.emb.off + (SteinitzNode.mk core children).numStamps ≤ k := fe.hoff_le_out.trans hk
  have hq := fe.emb.hq_in_prefix r₁ r₂ (NodeReply.mask_refine hA (by omega) hm)
  have hm_ex := fe.emb.hmask_extract k r₁ r₂ hm
  rw [NodeReply.mask_of_end_le hA _ _ hend, NodeReply.mask_of_end_le hA _ _ hend] at hm_ex
  exact ⟨hq, hm_ex⟩

/-- Single control-site projection bill `E[L_{U_s}(m(μ_s))]` (WITHOUT the `T^{90}` radius!). -/
noncomputable def siteBill {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ)
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    (s : CtrlSite (.mk rootCore rootChildren)) : ℝ :=
  scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
    (fun ω => NodeReply.mask hA 0 (s.stamp 0) ω.2.1) (.dyadic s.exp)
    (bandProjNorm_sublinear s.cell.inp.E s.cell.core.S s.cell.core.Ymat s.cell.supp)

/-- Exact identity: `∑ s : CtrlSite root, s.cell.radius * siteBill s = b.projectionBill ν₀ ρ`! -/
lemma sum_siteBill_eq_projectionBill {A : Finset ℝ} (hA : A.Nonempty) {d : ℕ}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ)
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ) :
    let b := treeControls (core := rootCore) (children := rootChildren) A hA
    (∑ s : CtrlSite (.mk rootCore rootChildren), s.cell.radius * siteBill hA ν₀ ρ s) =
      b.projectionBill ν₀ ρ := by
  classical
  intro b
  unfold Feedback.Controls.projectionBill
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  unfold siteBill scaleLawExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hker : b.kernel (A := A) ⟨s, (h, u)⟩ =
      Feedback.likelihood (fun ω => NodeReply.mask hA 0 (s.stamp 0) ω.2.1) h
        (fun ω => treeTime ω.2.1 ω.2.2.1) s.exp u := by
    funext ω
    dsimp only [b, treeControls, Feedback.Controls.kernel, Feedback.likelihood]
    split_ifs <;> rfl
  rw [hker]
  dsimp only [b, treeControls, Feedback.Cell.projection, bandProjNorm_sublinear]

/-- Local projection bill `B_v` owned by node `v` (sum of `siteBill` over `.start β` and `.bdryPrev β hβ`). -/
noncomputable def nodeB {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) : ℝ :=
  ∑ β : Fin core.D.numBands,
    (siteBill hA ν₀ ρ (fe.emb.liftSite (.start β)) +
      if hβ : 0 < β.1 then siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev β hβ)) else 0)

lemma nodeB_nonneg {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) : 0 ≤ nodeB ρ fe :=
  Finset.sum_nonneg fun β _ => add_nonneg (scaleLawExp_nonneg hρ ..) (by
    split_ifs
    · exact scaleLawExp_nonneg hρ ..
    · exact le_rfl)

lemma siteBill_start_eq {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) (β : Fin core.D.numBands) :
    siteBill hA ν₀ ρ (fe.emb.liftSite (.start β)) =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 (SteinitzNode.bandStartStamp core children fe.emb.off β) ω.2.1)
        (.dyadic (core.bandEntryEffExp β))
        (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppA core.D β)) := by
  unfold siteBill
  have hc : (fe.emb.liftSite (.start β)).cell = ⟨inp, core, bandSuppA core.D β⟩ := fe.emb.hcell (.start β)
  have he : (fe.emb.liftSite (.start β)).exp = core.bandEntryEffExp β := fe.emb.hexp (.start β)
  have hs : (fe.emb.liftSite (.start β)).stamp 0 = SteinitzNode.bandStartStamp core children fe.emb.off β :=
    fe.emb.hstamp (.start β)
  have hfn : ∀ (c1 c2 : Feedback.Cell d), c1 = c2 →
      bandProjNorm_sublinear c1.inp.E c1.core.S c1.core.Ymat c1.supp =
      bandProjNorm_sublinear c2.inp.E c2.core.S c2.core.Ymat c2.supp := by
    rintro _ _ rfl; rfl
  have hsc_eq : ∀ (s1 s2 e1 e2 : ℕ) (f1 f2 : SublinearFunc d), s1 = s2 → e1 = e2 → f1 = f2 →
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s1 ω.2.1) (.dyadic e1) f1 =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s2 ω.2.1) (.dyadic e2) f2 := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hsc_eq _ _ _ _ _ _ hs he (hfn _ _ hc)

lemma siteBill_bdryPrev_eq {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))) =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 (SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩) ω.2.1)
        (.dyadic (core.bandBdryEffExp β))
        (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppG core.D β)) := by
  unfold siteBill
  have hprev : prevBandIdx (⟨β.1 + 1, hβ⟩ : Fin core.D.numBands) = β := Fin.ext (by simp [prevBandIdx])
  have hc : (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))).cell =
      ⟨inp, core, bandSuppG core.D β⟩ := by
    have h1 := fe.emb.hcell (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))
    have h2 : (CtrlSite.bdryPrev (core := core) (children := children) ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1)).cell =
        ⟨inp, core, bandSuppG core.D β⟩ := by
      change ({ inp := inp, core := core, supp := bandSuppG core.D (prevBandIdx ⟨β.1 + 1, hβ⟩) } : Feedback.Cell d) = _
      rw [hprev]
    exact h1.trans h2
  have he : (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))).exp = core.bandBdryEffExp β := by
    have h1 := fe.emb.hexp (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))
    have h2 : (CtrlSite.bdryPrev (core := core) (children := children) ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1)).exp =
        core.bandBdryEffExp β := by
      change core.bandBdryEffExp (prevBandIdx ⟨β.1 + 1, hβ⟩) = _
      rw [hprev]
    exact h1.trans h2
  have hs : (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))).stamp 0 =
      SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ :=
    fe.emb.hstamp (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))
  have hfn : ∀ (c1 c2 : Feedback.Cell d), c1 = c2 →
      bandProjNorm_sublinear c1.inp.E c1.core.S c1.core.Ymat c1.supp =
      bandProjNorm_sublinear c2.inp.E c2.core.S c2.core.Ymat c2.supp := by
    rintro _ _ rfl; rfl
  have hsc_eq : ∀ (s1 s2 e1 e2 : ℕ) (f1 f2 : SublinearFunc d), s1 = s2 → e1 = e2 → f1 = f2 →
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s1 ω.2.1) (.dyadic e1) f1 =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s2 ω.2.1) (.dyadic e2) f2 := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hsc_eq _ _ _ _ _ _ hs he (hfn _ _ hc)

/-- Inherited `K`-dual-norm charge `J_v := scaleLawExp (dualNormK E K) outStamp h_star`! -/
noncomputable def nodeJ {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ)
    {inp : NodeInput d} {t : SteinitzNode d inp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t) : ℝ :=
  scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
    (fun ω => NodeReply.mask hA 0 fe.outStamp ω.2.1) inp.h_star
    (dualNormK_sublinear inp.hPosDef)

lemma nodeJ_nonneg {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {t : SteinitzNode d inp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t) :
    0 ≤ nodeJ ρ fe :=
  scaleLawExp_nonneg hρ ..

/-- At the root (`K = ⊥`), `dualNormK E ⊥ z = 0` identically, so `nodeJ ρ feRoot = 0`! -/
lemma nodeJ_root_eq_zero {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {rootCore : NodeCore d (rootNodeInput hd hn v hv)}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (ρ : Feedback.Test d n (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ) :
    let hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
    nodeJ ρ (FullNodeEmbed.root (rootCore := rootCore) (rootChildren := rootChildren)
      hA hAsub hd1 (fun _ => rfl) ν₀ hν₀) = 0 := by
  have hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  unfold nodeJ scaleLawExp
  change ∑ ω, ρ ω * dualNormK (rootExtSpace d) ⊥ (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) = 0
  refine Finset.sum_eq_zero fun ω _ => ?_
  have h0 : dualNormK (rootExtSpace d) ⊥ (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) = 0 := by
    unfold dualNormK
    have hset : { t : ℝ | ∃ x : Fin d → ℝ, x ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) ∧
        extSeminorm (rootExtSpace d) x ≤ 1 ∧ t = |dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) ((rootExtSpace d).V.mulVec x)| } = {0} := by
      ext t; simp only [Set.mem_ofPred_eq, Submodule.mem_bot, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, _, rfl⟩; simp
      · rintro rfl; exact ⟨0, rfl, by rw [(extSeminorm_props _).2.1]; norm_num, by simp⟩
    rw [hset, csSup_singleton]
  rw [h0, mul_zero]

/-- Bound `scaleLawExp (dualNormK Ehat (augSubspace K (coordSubspace supp)))` at any `(stamp, sc)`
with `stamp ≤ fe.outStamp` and `sc ≤ inp.h_star` using `eq_suffix_band` + `scaleLawExp_mono_coarser`! -/
lemma dualNormK_aug_scaleExp_le {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children))
    (supp : Finset (Fin core.data.k))
    (hPd : PosDefOnΛ core.Ehat (augSubspace inp.K (coordSubspace supp)))
    (stamp : ℕ) (hst : stamp ≤ fe.outStamp) (sc : DyadicScale) (hsc : sc.le inp.h_star) :
    scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc (dualNormK_sublinear hPd) ≤
    (bandT inp.q) ^ (3 : ℕ) *
      (scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc
        (bandProjNorm_sublinear inp.E core.S core.Ymat supp) + nodeJ ρ fe) := by
  have hdom := bandT_dominates_constants inp.hq
  have hT_ge1 := hdom.1
  have hT_ge100 := hdom.2.1
  have hq4 := hdom.2.2.1
  have hq2 : (inp.q : ℝ) ^ (2 : ℕ) ≤ bandT inp.q := by
    have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
    exact (pow_le_pow_right₀ hq1 (by decide : 2 ≤ 4)).trans hq4
  have hc1 : (inp.q : ℝ) ^ (2 : ℕ) * bandT inp.q ≤ (bandT inp.q) ^ (3 : ℕ) := by
    have hT_nn : 0 ≤ bandT inp.q := by linarith only [hT_ge1]
    have h1 : (inp.q : ℝ) ^ (2 : ℕ) * bandT inp.q ≤ bandT inp.q * bandT inp.q :=
      mul_le_mul_of_nonneg_right hq2 hT_nn
    nlinarith only [h1, hT_ge1]
  have hc2 : 1 + 4 * (inp.q : ℝ) ^ (4 : ℕ) * bandT inp.q ≤ (bandT inp.q) ^ (3 : ℕ) := by
    have hT_nn : 0 ≤ bandT inp.q := by linarith only [hT_ge1]
    have h1 : (inp.q : ℝ) ^ (4 : ℕ) * bandT inp.q ≤ bandT inp.q * bandT inp.q :=
      mul_le_mul_of_nonneg_right hq4 hT_nn
    nlinarith only [h1, hT_ge100]
  have hpt : ∀ z : Fin d → ℝ,
      dualNormK core.Ehat (augSubspace inp.K (coordSubspace supp)) z ≤
        (bandT inp.q) ^ (3 : ℕ) * (bandProjNorm inp.E core.S core.Ymat supp z + dualNormK inp.E inp.K z) := fun z => by
    have hsuf := eq_suffix_band inp.hq inp.hPosDef core.S core.hS_norm core.Ymat core.hY_op supp z
    dsimp only at hsuf
    rw [← core.hEhat_eq] at hsuf
    have hL_nn := bandProjNorm_nonneg inp.E core.S core.Ymat supp z
    have hN_nn := dualNormK_nonneg inp.hPosDef z
    have ha := mul_le_mul_of_nonneg_right hc1 hL_nn
    have hb := mul_le_mul_of_nonneg_right hc2 hN_nn
    linarith only [hsuf, ha, hb]
  have hK_mono : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc (dualNormK_sublinear inp.hPosDef) ≤ nodeJ ρ fe :=
    scaleLawExp_mono_coarser hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (dualNormK_sublinear inp.hPosDef)
      (fun ω => NodeReply.mask hA 0 stamp ω.2.1)
      (fun ω => NodeReply.mask hA 0 fe.outStamp ω.2.1)
      (NodeReply.mask hA 0 stamp)
      (fun ω => by rw [NodeReply.mask_mask, Nat.min_eq_left hst]) hsc
  have hstep : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc (dualNormK_sublinear hPd) ≤
    (bandT inp.q) ^ (3 : ℕ) *
      (scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc
        (bandProjNorm_sublinear inp.E core.S core.Ymat supp) +
       scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 stamp ω.2.1) sc (dualNormK_sublinear inp.hPosDef)) := by
    cases sc with
    | dyadic e =>
        unfold scaleLawExp
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have hm_nn : 0 ≤ Feedback.mass ρ (Feedback.likelihood (fun ω => NodeReply.mask hA 0 stamp ω.2.1) h
            (fun ω => treeTime ω.2.1 ω.2.2.1) e u) :=
          Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (Feedback.likelihood_nn ..)
        let ν := Feedback.posterior ν₀ (fun ω => ω.2.2.2) ρ
          (Feedback.likelihood (fun ω => NodeReply.mask hA 0 stamp ω.2.1) h
            (fun ω => treeTime ω.2.1 ω.2.2.1) e u)
        have h1 := mul_le_mul_of_nonneg_left (hpt (lawMean ν)) hm_nn
        dsimp only [dualNormK_sublinear, bandProjNorm_sublinear, ν] at h1 ⊢
        linarith only [h1]
    | zero =>
        unfold scaleLawExp
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hpt (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))) (hρ.1 ω)
        dsimp only [dualNormK_sublinear, bandProjNorm_sublinear] at h1 ⊢
        linarith only [h1]
  refine hstep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hK_mono) (by positivity))

/-- Bound `scaleLawExp (bandProjNorm (bandSuppA β))` at `(bandStartStamp β, .dyadic (bandEntryEffExp β))`
by `nodeB ρ fe`! -/
lemma start_bandProjNorm_le_nodeB {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) (β : Fin core.D.numBands) :
    scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 (SteinitzNode.bandStartStamp core children fe.emb.off β) ω.2.1)
      (.dyadic (core.bandEntryEffExp β))
      (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppA core.D β)) ≤ nodeB ρ fe := by
  rw [← siteBill_start_eq ρ fe β]
  have h1 : siteBill hA ν₀ ρ (fe.emb.liftSite (.start β)) ≤
      siteBill hA ν₀ ρ (fe.emb.liftSite (.start β)) +
        (if h : 0 < β.1 then siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev β h)) else 0) :=
    le_add_of_nonneg_right (by split_ifs <;> [exact scaleLawExp_nonneg hρ ..; exact le_rfl])
  exact h1.trans (Finset.single_le_sum (f := fun β' : Fin core.D.numBands =>
    siteBill hA ν₀ ρ (fe.emb.liftSite (.start β')) +
      if h : 0 < β'.1 then siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev β' h)) else 0)
    (fun β' _ => add_nonneg (scaleLawExp_nonneg hρ ..) (by split_ifs <;> [exact scaleLawExp_nonneg hρ ..; exact le_rfl]))
    (Finset.mem_univ β))

/-- Bound `scaleLawExp (bandProjNorm (bandSuppG β))` at `(bandStartStamp (β+1), .dyadic (bandBdryEffExp β))`
(or `0` for final `β`) by `nodeB ρ fe`! -/
lemma bdry_bandProjNorm_le_nodeB {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) (β : Fin core.D.numBands) :
    let bdStamp := if hβ : β.1 + 1 < core.D.numBands then
      SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ else fe.outStamp
    scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 bdStamp ω.2.1) (core.bandBdryScale β)
      (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppG core.D β)) ≤ nodeB ρ fe := by
  intro bdStamp
  by_cases hβ : β.1 + 1 < core.D.numBands
  · have hst : bdStamp = SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ :=
      dite_eq_left hβ
    have hsc : core.bandBdryScale β = .dyadic (core.bandBdryEffExp β) := core.bandBdryScale_eq_dyadic β hβ
    rw [hst, hsc, ← siteBill_bdryPrev_eq ρ fe β hβ]
    have h1 : siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ (Nat.succ_pos β.1))) ≤
        siteBill hA ν₀ ρ (fe.emb.liftSite (.start ⟨β.1 + 1, hβ⟩)) +
          (if h : 0 < (⟨β.1 + 1, hβ⟩ : Fin core.D.numBands).1 then
            siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev ⟨β.1 + 1, hβ⟩ h)) else 0) := by
      rw [dite_eq_left (Nat.succ_pos β.1)]
      exact le_add_of_nonneg_left (scaleLawExp_nonneg hρ ..)
    exact h1.trans (Finset.single_le_sum (f := fun β' : Fin core.D.numBands =>
      siteBill hA ν₀ ρ (fe.emb.liftSite (.start β')) +
        if h : 0 < β'.1 then siteBill hA ν₀ ρ (fe.emb.liftSite (.bdryPrev β' h)) else 0)
      (fun β' _ => add_nonneg (scaleLawExp_nonneg hρ ..) (by split_ifs <;> [exact scaleLawExp_nonneg hρ ..; exact le_rfl]))
      (Finset.mem_univ (⟨β.1 + 1, hβ⟩ : Fin core.D.numBands)))
  · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
    have hG0 : bandSuppG core.D β = ∅ := by unfold bandSuppG; rw [hnxt]
    have hzero : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 bdStamp ω.2.1) (core.bandBdryScale β)
        (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppG core.D β)) = 0 := by
      rw [hG0]
      cases core.bandBdryScale β with
      | dyadic e =>
          unfold scaleLawExp
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [bandProjNorm_sublinear, bandProjNorm_empty]
      | zero =>
          unfold scaleLawExp
          exact Finset.sum_eq_zero fun _ _ => by simp [bandProjNorm_sublinear, bandProjNorm_empty]
    rw [hzero]
    exact nodeB_nonneg hρ fe

/-- Bound `scaleLawExp (bandProjNorm (bandSuppE β))` at `(exitStamp β, bandExitScale β)` by `nodeB ρ fe`! -/
lemma exit_bandProjNorm_le_nodeB {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) (β : Fin core.D.numBands) :
    let exStamp := if hβ : β.1 + 1 < core.D.numBands then
      SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ else fe.outStamp
    scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 exStamp ω.2.1) (core.bandExitScale β)
      (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppE core.D β)) ≤ nodeB ρ fe := by
  intro exStamp
  by_cases hβ : β.1 + 1 < core.D.numBands
  · have hst : exStamp = SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ :=
      dite_eq_left hβ
    have hsc : core.bandExitScale β = .dyadic (core.bandEntryEffExp ⟨β.1 + 1, hβ⟩) := by
      rw [core.bandExitScale_eq_dyadic β hβ, core.bandExitEffExp_eq_nextEntry β hβ]
    have hsupp : bandSuppE core.D β = bandSuppA core.D ⟨β.1 + 1, hβ⟩ :=
      core.bandSuppE_eq_next_bandSuppA β hβ
    rw [hst, hsc, hsupp]
    exact start_bandProjNorm_le_nodeB hρ fe ⟨β.1 + 1, hβ⟩
  · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
    have hE0 : bandSuppE core.D β = ∅ := by unfold bandSuppE; rw [hnxt]
    have hzero : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 exStamp ω.2.1) (core.bandExitScale β)
        (bandProjNorm_sublinear inp.E core.S core.Ymat (bandSuppE core.D β)) = 0 := by
      rw [hE0]
      cases core.bandExitScale β with
      | dyadic e =>
          unfold scaleLawExp
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [bandProjNorm_sublinear, bandProjNorm_empty]
      | zero =>
          unfold scaleLawExp
          exact Finset.sum_eq_zero fun _ _ => by simp [bandProjNorm_sublinear, bandProjNorm_empty]
    rw [hzero]
    exact nodeB_nonneg hρ fe

/-- **Exact child `J_w` inheritance bound (`ChargeTree.Valid`)**:
`nodeJ ρ (fe.child β hS hB hR) ≤ (bandT inp.q)^4 * (nodeB ρ fe + nodeJ ρ fe)`! -/
theorem nodeJ_child_le {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) :
    nodeJ ρ (fe.child β hSmall hBig hRet) ≤
      (bandT inp.q) ^ (4 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
  have hst : (fe.child β hSmall hBig hRet).outStamp ≤ fe.outStamp := by
    dsimp only [FullNodeEmbed.child]
    split_ifs with hβ
    · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
      exact (bandAfterStamp_le_end core children fe.emb.off β).trans fe.hoff_le_out
    · exact le_rfl
  have hsc : (core.bandExitScale β).le inp.h_star := by
    by_cases hβ : β.1 + 1 < core.D.numBands
    · rw [core.bandExitScale_eq_dyadic β hβ]
      cases hstar : inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          change effScaleExp inp.h_star _ ≤ jStar; rw [hstar]; exact effScaleExp_le_dyadic
    · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
      have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
      rw [hEq]; exact DyadicScale.le_refl _
  have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppE core.D β)
    (core.mkChildInput β hSmall hBig hRet).hPosDef _ hst (core.bandExitScale β) hsc
  have h2 := exit_bandProjNorm_le_nodeB hρ fe β
  have hT1 := (bandT_dominates_constants inp.hq).1
  have hpow : (bandT inp.q) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (4 : ℕ) :=
    pow_le_pow_right₀ hT1 (by decide)
  have hnn : 0 ≤ nodeB ρ fe + nodeJ ρ fe := add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)
  calc nodeJ ρ (fe.child β hSmall hBig hRet)
      ≤ (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity))
    _ ≤ (bandT inp.q) ^ (4 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
        mul_le_mul_of_nonneg_right hpow hnn

/-! ### Part 4: Bounds for Root `nodeDv`, `bandY`, and `primary` (Terminal Bands) -/

/-- Root residual expectation bound: `|E_ρ[dot (lawMean (Pi.single z 1)) (E.V *ᵥ nodeDv)]| ≤ 1`! -/
lemma root_dv_exp_le_one {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {rootCore : NodeCore d (rootNodeInput hd hn v hv)}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {ρ : Feedback.Test d n (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : IsProbVec ρ)
    (hs : (treeRule (core := rootCore) (children := rootChildren)
      (by have := q_pos_of_largeBandDim hd; omega) A hA hAsub ν₀ hν₀).Consistent ρ) :
    let hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
    let feRoot := FullNodeEmbed.root (rootCore := rootCore) (rootChildren := rootChildren)
      hA hAsub hd1 (fun _ => rfl) ν₀ hν₀
    |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
        ((rootNodeInput hd hn v hv).E.V.mulVec
          (hatInterp (rootNodeInput hd hn v hv).h_star
            (nodeDv hAsub (feRoot.emb.q_in ω.2.1) (feRoot.emb.extract ω.2.1))
            (treeTime ω.2.1 ω.2.2.1)))| ≤ 1 := by
  have hd1 : 1 ≤ d := by have := q_pos_of_largeBandDim hd; omega
  let feRoot := FullNodeEmbed.root (rootCore := rootCore) (rootChildren := rootChildren)
    hA hAsub hd1 (fun _ => rfl) ν₀ hν₀
  calc |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) _|
      ≤ ∑ ω, |ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, ρ ω * 1 := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (hρ.1 ω)]
        by_cases hp0 : ρ ω = 0
        · simp [hp0]
        · have hρ_pos : 0 < ρ ω := lt_of_le_of_ne (hρ.1 ω) (Ne.symm hp0)
          obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
          have hcert := treeRule_cert hd1 A hA hAsub ν₀ hν₀ hσ ω.1
          have htab := treeRule_table_eq_dot_nodeRemVec hd hn v hv hA hAsub hν₀ hs hρ_pos
          have hdv_bd := (hcert.2.2.1 (treeTime ω.2.1 ω.2.2.1) htab.2.1 htab.2.2).2.1
          rw [hplay] at hdv_bd
          have hsp : IsProbVec (Pi.single ω.2.2.2 (1 : ℝ)) :=
            ⟨fun x => by by_cases hx : x = ω.2.2.2 <;> simp [hx], by simp⟩
          have h1 := (rootNodeInput hd hn v hv).hisRoot_spec rfl _ hdv_bd _ hsp
          exact mul_le_mul_of_nonneg_left h1 (hρ.1 ω)
    _ = 1 := by simp [hρ.2]

/-- Direct bound on `bandY` across all bands `β` of a node `v` (NO comparison list needed!):
`∑ β, |E_ρ[dot (lawMean (Pi.single z 1)) (Ehat.V *ᵥ hatInterp exitScale (bandY β) τ)]| ≤ (bandT q)^22 * (B_v + J_v)`! -/
theorem node_bandY_sum_le {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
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
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk core children)) :
    ∑ β : Fin core.D.numBands,
      |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (core.Ehat.V.mulVec (hatInterp (core.bandExitScale β)
            (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β)
            (treeTime ω.2.1 ω.2.2.1)))| ≤
      (bandT inp.q) ^ (22 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
  classical
  have hband : ∀ β : Fin core.D.numBands,
      |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (core.Ehat.V.mulVec (hatInterp (core.bandExitScale β)
            (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β)
            (treeTime ω.2.1 ω.2.2.1)))| ≤
      (bandT inp.q) ^ (20 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := fun β => by
    let exStamp := if hβ : β.1 + 1 < core.D.numBands then
      SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ else fe.outStamp
    have hafter_le : SteinitzNode.bandAfterStamp core children fe.emb.off β ≤ exStamp := by
      dsimp only [exStamp]
      split_ifs with hβ
      · rw [bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
      · exact (bandAfterStamp_le_end core children fe.emb.off β).trans fe.hoff_le_out
    have hex_le_out : exStamp ≤ fe.outStamp := by
      dsimp only [exStamp]
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
        exact (bandAfterStamp_le_end core children fe.emb.off β).trans fe.hoff_le_out
      · exact le_rfl
    have hsc_le : (core.bandExitScale β).le inp.h_star := by
      by_cases hβ : β.1 + 1 < core.D.numBands
      · rw [core.bandExitScale_eq_dyadic β hβ]
        cases hstar : inp.h_star with
        | zero => trivial
        | dyadic jStar =>
            change effScaleExp inp.h_star _ ≤ jStar; rw [hstar]; exact effScaleExp_le_dyadic
      · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
        have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
        rw [hEq]; exact DyadicScale.le_refl _
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    have hPd_e : PosDefOnΛ core.Ehat H_e := by
      rw [core.hEhat_eq]
      exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
    have hY_mem_sem : ∀ ω t, 0 < ρ ω → 0 ≤ t → t ≤ 1 →
        bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t ∈ H_e ∧
        extSeminorm core.Ehat (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) ≤
          (bandT inp.q) ^ (17 : ℕ) := fun ω t hρ_pos ht0 ht1 => by
      obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
      have hcert := (fe.emb.hcert σ hσ ω.1).1 β
      by_cases hL : (core.D.bands β).isLarge = true
      · have hy0 := (hcert.hlarge_decomp hL t ht0 ht1).2.1
        rw [hplay] at hy0
        have hT_nn : 0 ≤ bandT inp.q := by linarith [(bandT_dominates_constants inp.hq).1]
        rw [hy0]; exact ⟨H_e.zero_mem, by rw [(extSeminorm_props _).2.1]; exact pow_nonneg hT_nn _⟩
      · have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
        by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
        · have hrc := hcert.hrec_small hSmall hBig t ht0 ht1
          rw [hplay] at hrc; exact ⟨hrc.2.2.1, hrc.2.2.2⟩
        · have hdc := hcert.hdirect_small hSmall hBig t ht0 ht1
          rw [hplay] at hdc; exact ⟨hdc.2.2.2.2.1, hdc.2.2.2.2.2⟩
    have hY_pfx : ∀ (ω₁ ω₂ : Feedback.Test d rootInp.n_v
        (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
        (NodeReply A (.mk rootCore rootChildren)) A),
        NodeReply.mask hA 0 exStamp ω₁.2.1 = NodeReply.mask hA 0 exStamp ω₂.2.1 →
        ∀ t, bandY hAsub (fe.emb.q_in ω₁.2.1) fe.emb.ha_aux (fe.emb.extract ω₁.2.1) β t =
          bandY hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux (fe.emb.extract ω₂.2.1) β t := fun ω₁ ω₂ hm t => by
      obtain ⟨hq, hentry, hbody, _⟩ := fe.mask_ge_after_imp β hafter_le hm
      rw [hq]
      exact congrFun (bandY_eq_of_band_eq hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux hentry hbody) t
    have hdual_bd : |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (core.Ehat.V.mulVec (hatInterp (core.bandExitScale β)
            (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β)
            (treeTime ω.2.1 ω.2.2.1)))| ≤
        (bandT inp.q) ^ (17 : ℕ) *
          scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
            (fun ω => NodeReply.mask hA 0 exStamp ω.2.1) (core.bandExitScale β)
            (dualNormK_sublinear hPd_e) := by
      cases hsc : core.bandExitScale β with
      | zero =>
          unfold scaleLawExp
          calc |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) _|
              ≤ ∑ ω, |ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) _| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ ω, ρ ω * ((bandT inp.q) ^ (17 : ℕ) * dualNormK core.Ehat H_e (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))) :=
                Finset.sum_le_sum fun ω _ => by
                  rw [abs_mul, abs_of_nonneg (hρ.1 ω)]
                  by_cases hp0 : ρ ω = 0
                  · simp [hp0]
                  · have hρ_pos : 0 < ρ ω := lt_of_le_of_ne (hρ.1 ω) (Ne.symm hp0)
                    have ht01 := hτ01 ω hρ_pos
                    obtain ⟨hm, hsem⟩ := hY_mem_sem ω _ hρ_pos ht01.1 ht01.2
                    have hd1 := (abs_dotProduct_le_dualNormK hPd_e (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) hm).trans
                      (mul_le_mul_of_nonneg_right hsem (dualNormK_nonneg hPd_e _))
                    exact mul_le_mul_of_nonneg_left hd1 (hρ.1 ω)
            _ = (bandT inp.q) ^ (17 : ℕ) * ∑ ω, ρ ω * dualNormK core.Ehat H_e (lawMean (Pi.single ω.2.2.2 (1 : ℝ))) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      | dyadic je =>
          let ΩT := Feedback.Test d rootInp.n_v
            (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
            (NodeReply A (.mk rootCore rootChildren)) A
          have hlin : ∀ ω : ΩT, core.Ehat.V.mulVec (hatInterp (.dyadic je)
              (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β) (treeTime ω.2.1 ω.2.2.1)) =
              hatInterp (.dyadic je) (fun t => core.Ehat.V.mulVec
                (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)) (treeTime ω.2.1 ω.2.2.1) :=
            fun ω => (hatInterp_linear_map core.Ehat.V.mulVecLin (.dyadic je) _ _).symm
          simp_rw [hlin]
          let e1 : Fin 1 → ℕ := fun _ => je
          have hpeq := extHat_pairing_eq_hatInterp ν₀ (fun ω : ΩT => ω.2.2.2) hρ
            (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) e1 (fun i hi => by omega)
            (fun _ (ω : ΩT) => NodeReply.mask hA 0 exStamp ω.2.1) (fun _ _ _ _ hm => hm)
            ⟨0, by decide⟩
            (fun (ω : ΩT) t => core.Ehat.V.mulVec (bandY hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t))
            (fun ω₁ ω₂ hm t => by rw [hY_pfx ω₁ ω₂ hm t])
          have hsub_eq := extHat_expect_sublinear_eq_scaleLawExp ν₀ (fun ω : ΩT => ω.2.2.2) hρ
            (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) e1 (fun i hi => by omega)
            (fun _ (ω : ΩT) => NodeReply.mask hA 0 exStamp ω.2.1) (fun _ _ _ _ hm => hm)
            (dualNormK_sublinear hPd_e) ⟨0, by decide⟩
          dsimp only at hsub_eq
          rw [dite_eq_left (by decide : (0 : ℕ) < 1)] at hsub_eq
          rw [← hpeq, ← hsub_eq, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          have hFnn : 0 ≤ ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) e1 x.1 x.2 :=
            mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)
          change |(ρ x.1 * hatChainProb _ e1 x.1 x.2) * dotProduct _ _| ≤
            (bandT inp.q) ^ (17 : ℕ) * ((ρ x.1 * hatChainProb _ e1 x.1 x.2) * _)
          rw [abs_mul, abs_of_nonneg hFnn]
          by_cases hp0 : ρ x.1 = 0
          · simp [hp0]
          · have hρ_pos : 0 < ρ x.1 := lt_of_le_of_ne (hρ.1 x.1) (Ne.symm hp0)
            have ht0 : 0 ≤ dyadicNode je (x.2 ⟨0, by decide⟩) := by unfold dyadicNode; positivity
            have ht1 : dyadicNode je (x.2 ⟨0, by decide⟩) ≤ 1 := by
              unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le
            obtain ⟨hm, hsem⟩ := hY_mem_sem x.1 _ hρ_pos ht0 ht1
            let z_x : Fin d → ℝ := lawMean (Feedback.posterior ν₀ (fun ω : ΩT => ω.2.2.2) ρ
              (Feedback.likelihood (fun ω : ΩT => NodeReply.mask hA 0 exStamp ω.2.1)
                (NodeReply.mask hA 0 exStamp x.1.2.1) (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1)
                (e1 ⟨0, by decide⟩) (x.2 ⟨0, by decide⟩)))
            have hd1 := (abs_dotProduct_le_dualNormK hPd_e z_x hm).trans
              (mul_le_mul_of_nonneg_right hsem (dualNormK_nonneg hPd_e z_x))
            have h2 := mul_le_mul_of_nonneg_left hd1 hFnn
            dsimp only [dualNormK_sublinear, z_x, e1] at h2 ⊢
            rw [dite_eq_left (by decide : (0 : ℕ) < 1)]
            linarith only [h2]
    have hT_nn : 0 ≤ bandT inp.q := by linarith [(bandT_dominates_constants inp.hq).1]
    have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppE core.D β) hPd_e exStamp hex_le_out (core.bandExitScale β) hsc_le
    have h2 := exit_bandProjNorm_le_nodeB hρ fe β
    calc _ ≤ (bandT inp.q) ^ (17 : ℕ) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) :=
          hdual_bd.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (pow_nonneg hT_nn _))) (pow_nonneg hT_nn _))
      _ = (bandT inp.q) ^ (20 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by ring
  have hnb : (core.D.numBands : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by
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
  calc ∑ β : Fin core.D.numBands, _
      ≤ ∑ _β : Fin core.D.numBands, (bandT inp.q) ^ (20 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) :=
        Finset.sum_le_sum fun β _ => hband β
    _ = (core.D.numBands : ℝ) * ((bandT inp.q) ^ (20 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bandT inp.q) ^ (2 : ℕ) * ((bandT inp.q) ^ (20 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) :=
        mul_le_mul_of_nonneg_right hnb (mul_nonneg (by positivity) (add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)))
    _ = (bandT inp.q) ^ (22 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by ring

/-- Build `DisjointInterval d` for a terminal band `tb ∈ feRoot.terminalBands` (`primary` list)! -/
noncomputable def PackedTermBand.toDisjointInterval {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DisjointInterval d where
  sStamp := tb.entryStamp
  sExp := tb.entryExp
  sPrice := PriceFunc.ofExtSpace hd tb.node.core.Ehat
    (augSubspace tb.node.inp.K (coordSubspace (bandSuppA tb.node.core.D tb.β)))
  sPrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  eStamp := tb.exitStamp
  eScale := tb.exitScale
  ePrice := PriceFunc.ofExtSpace hd tb.node.core.Ehat
    (augSubspace tb.node.inp.K (coordSubspace (bandSuppE tb.node.core.D tb.β)))
  ePrice_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu
  hstamp := by
    unfold PackedTermBand.entryStamp PackedTermBand.exitStamp
    split_ifs with hβ
    · exact bandStartStamp_mono _ _ _ (Nat.le_succ _)
    · exact (by
        have h1 := bandAfterStamp_le_end tb.node.core tb.node.children tb.node.fe.emb.off tb.β
        unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
        have := tb.node.fe.hoff_le_out; omega)
  hexp := by
    unfold PackedTermBand.entryExp PackedTermBand.exitScale
    by_cases hβ : tb.β.1 + 1 < tb.node.core.D.numBands
    · rw [tb.node.core.bandExitScale_eq_dyadic tb.β hβ]
      exact tb.node.core.bandEntryEffExp_le_exitEffExp tb.β hβ
    · have hnxt : (tb.node.core.D.bands tb.β).nextStart = none := by
        rw [tb.node.core.D.nextStart_eq tb.β, dite_eq_right hβ]
      have hEq : tb.node.core.bandExitScale tb.β = tb.node.inp.h_star := by
        unfold NodeCore.bandExitScale; rw [hnxt]
      rw [hEq]
      cases hst : tb.node.inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          change effScaleExp tb.node.inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
  hprice := fun u hu => PriceFunc.ofExtSpace_mono_subspace hd tb.node.core.Ehat
    (augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions tb.node.inp.hq tb.node.core.D tb.β
      exact h.2.1.trans h.2.2.1))) hu
  hzero := fun hz u hu => by
    have hfin : ¬ tb.β.1 + 1 < tb.node.core.D.numBands := by
      intro hβ
      have hdy := tb.node.core.bandExitScale_eq_dyadic tb.β hβ
      change tb.node.core.bandExitScale tb.β = .zero at hz
      rw [hdy] at hz; cases hz
    have hnxt : (tb.node.core.D.bands tb.β).nextStart = none := by
      rw [tb.node.core.D.nextStart_eq tb.β, dite_eq_right hfin]
    have hpar_zero : tb.node.inp.h_star = .zero := by
      change tb.node.core.bandExitScale tb.β = .zero at hz
      unfold NodeCore.bandExitScale at hz; rw [hnxt] at hz; exact hz
    have hK_bot : tb.node.inp.K = ⊥ := (tb.node.fe.hzero_right hpar_zero).2
    have hE0 : bandSuppE tb.node.core.D tb.β = ∅ := by unfold bandSuppE; rw [hnxt]
    have hbot : augSubspace tb.node.inp.K (coordSubspace (bandSuppE tb.node.core.D tb.β)) = ⊥ := by
      rw [hK_bot, hE0]
      ext x; simp only [augSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot, Finset.notMem_empty,
        not_false_eq_true, forall_const]
      constructor
      · rintro ⟨hL, hR⟩
        rw [← augJoin_augLeft_augRight x, hL, show augRight x = 0 from funext hR]
        ext i; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) i
      · rintro rfl; exact ⟨funext fun _ => rfl, fun _ => rfl⟩
    change extGamma tb.node.core.Ehat _ u = 0
    rw [hbot]; exact extGamma_bot_eq_zero hd tb.node.core.Ehat hu

lemma extStarNorm_sum_le {d m : ℕ} {ι : Type*} (E : ExtSpace d m) (s : Finset ι) (f : ι → Fin m → ℝ) :
    extStarNorm E (∑ i ∈ s, f i) ≤ ∑ i ∈ s, extStarNorm E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : extStarNorm E (0 : Fin m → ℝ) = 0 := by
        have := (extStarNorm_props E).2.1 0 0; simpa using this
      simp [h0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ((extStarNorm_props E).2.2.1 _ _).trans (add_le_add le_rfl ih)

private lemma primary_large_band_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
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
    (hpair : (feRoot.terminalBands.map PackedTermBand.toDisjointInterval).Pairwise
      (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice))
    (idx : Fin feRoot.terminalBands.length)
    (hLarge : ((feRoot.terminalBands[idx.1]'idx.2).node.core.D.bands
      (feRoot.terminalBands[idx.1]'idx.2).β).isLarge = true) :
    let tbs := feRoot.terminalBands
    let items := tbs.map PackedTermBand.toDisjointInterval
    let ΩT := Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A
    let C := DisjointInterval.toComparisons
      (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
      (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
      (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
    let tb := tbs[idx.1]'idx.2
    let iC : Fin items.length := ⟨idx.1, by simp [items]; exact idx.2⟩
    |∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
        (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))| ≤
      (10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)) *
        (((∑ i ∈ (tb.node.core.D.bands tb.β).groups, tb.node.core.data.r i : ℕ) : ℝ) +
          DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) +
      (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe) := by
  classical
  intro tbs items ΩT C tb iC
  let _ : Fintype C.Ω := C.finite
  let L := DisjointInterval.buildList items hpair
  let C_t : ℝ := 10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)
  let inp := tb.node.inp
  let core := tb.node.core
  let β := tb.β
  let fe := tb.node.fe
  let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
  let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
  let r_β : ℕ := ∑ i ∈ (core.D.bands β).groups, core.data.r i
  have hPosA : PosDefOnΛ core.Ehat H_a := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  have hPosE : PosDefOnΛ core.Ehat H_e := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  have hEa : H_e ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (by
    have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1))
  have hitem_eq : items[iC.1]'iC.2 = tb.toDisjointInterval := by simp [items, tb, iC]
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
  have hst_start_le : tb.entryStamp ≤ fe.outStamp := by
    have h1 := bandAfterStamp_le_end core tb.node.children fe.emb.off β
    unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
    have := fe.hoff_le_out
    dsimp only [PackedTermBand.entryStamp, core, β, fe] at h1 this ⊢; omega
  have hsc_start_le : (DyadicScale.dyadic tb.entryExp).le inp.h_star := by
    cases hst : inp.h_star with
    | zero => trivial
    | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
  have hst_exit_le : tb.exitStamp ≤ fe.outStamp := by
    unfold PackedTermBand.exitStamp
    split_ifs with hβ
    · rw [← bandAfterStamp_eq_nextStart core tb.node.children fe.emb.off β hβ]
      exact (bandAfterStamp_le_end core tb.node.children fe.emb.off β).trans fe.hoff_le_out
    · exact le_rfl
  have hsc_exit_le : tb.exitScale.le inp.h_star := by
    unfold PackedTermBand.exitScale
    by_cases hβ : β.1 + 1 < core.D.numBands
    · rw [core.bandExitScale_eq_dyadic β hβ]
      cases hst : inp.h_star with
      | zero => trivial
      | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
    · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
      have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
      rw [hEq]; exact DyadicScale.le_refl _
  have hHa_exp_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) ≤
      (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
    have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppA core.D β) hPosA tb.entryStamp hst_start_le
      (.dyadic tb.entryExp) hsc_start_le
    have h2 := start_bandProjNorm_le_nodeB hρ fe β
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (pow_nonneg hT_nn _))
  have hHe_exp_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) ≤
      (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
    have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppE core.D β) hPosE tb.exitStamp hst_exit_le
      tb.exitScale hsc_exit_le
    have h2 := exit_bandProjNorm_le_nodeB hρ fe β
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (pow_nonneg hT_nn _))
  have hafter_le : SteinitzNode.bandAfterStamp core tb.node.children fe.emb.off β ≤ tb.exitStamp := by
    unfold PackedTermBand.exitStamp
    split_ifs with hβ
    · rw [bandAfterStamp_eq_nextStart core tb.node.children fe.emb.off β hβ]
    · exact (bandAfterStamp_le_end core tb.node.children fe.emb.off β).trans fe.hoff_le_out
  have hW_pfx : ∀ (ω₁ ω₂ : ΩT),
      NodeReply.mask hA 0 tb.exitStamp ω₁.2.1 = NodeReply.mask hA 0 tb.exitStamp ω₂.2.1 →
      ∀ t, bandTermW hAsub (fe.emb.q_in ω₁.2.1) fe.emb.ha_aux (fe.emb.extract ω₁.2.1) β t =
        bandTermW hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux (fe.emb.extract ω₂.2.1) β t := fun ω₁ ω₂ hm t => by
    obtain ⟨hq, hentry, hbody, _⟩ := fe.mask_ge_after_imp β hafter_le hm
    rw [hq]
    exact congrFun (bandTermW_eq_of_band_eq hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux hentry hbody) t
  have hstart_lt : 2 * iC.1 < L.len := (DisjointInterval.buildList_len_bound items hpair iC).1
  let startI : Fin (L.len + 1) := ⟨2 * iC.1, by omega⟩
  let stopI : Fin (L.len + 1) := ⟨2 * iC.1 + 1, by
    rw [DisjointInterval.buildList_len]; have := (DisjointInterval.buildList_len_bound items hpair iC).2; omega⟩
  let startF : Fin L.len := ⟨2 * iC.1, hstart_lt⟩
  have hget_s := DisjointInterval.buildList_get_start items hpair iC
  have hstart_st : L.stampFn startF = tb.entryStamp := by
    have h1 : L.stampFn startF = (items[iC.1]'iC.2).sStamp := congrArg DisclosureStage.stamp hget_s
    rw [hitem_eq] at h1; exact h1
  have hstart_e : L.eFn startF = tb.entryExp := by
    have h1 : L.eFn startF = (items[iC.1]'iC.2).sExp := congrArg DisclosureStage.exp hget_s
    rw [hitem_eq] at h1; exact h1
  have hlin : ∀ ω : ΩT, tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1) =
      hatInterp tb.exitScale (fun t => core.Ehat.V.mulVec
        (bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t))
        (treeTime ω.2.1 ω.2.2.1) := fun ω =>
    (hatInterp_linear_map core.Ehat.V.mulVecLin tb.exitScale _ _).symm
  simp_rw [hlin]
  have hpair_stop := DisjointInterval.pairing_eq_stop (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
    (fun ω t => core.Ehat.V.mulVec (bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t))
    (fun ω₁ ω₂ hm t => by rw [hitem_eq] at hm; rw [hW_pfx ω₁ ω₂ hm t])
  rw [hitem_eq] at hpair_stop
  dsimp only [PackedTermBand.toDisjointInterval] at hpair_stop
  refine (congrArg abs hpair_stop).trans_le ?_
  have hr_pos : 1 ≤ r_β := by
    have h1 := core.D.rank_large β hLarge
    have hB1 : 1 ≤ bandB inp.q := by
      unfold bandB; have hL30 := bandL_ge_two_pow_30 inp.hq
      have : 1 ≤ bandL inp.q := by omega
      exact one_le_pow₀ this
    exact hB1.trans h1
  have hF_nn : ∀ x : ΩT × NodeTuple L.eFn, 0 ≤ ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 :=
    fun x => mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)
  have hF_sum1 : ∑ x : ΩT × NodeTuple L.eFn, ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hatChainProb_sum_one, mul_one]; exact hρ.2
  let bCtrl := treeControls (core := rootCore) (children := rootChildren) A hA
  let ν_ρ : ΩT → Fin (2 ^ tb.entryExp) → Fin d × Bool → ℝ := fun ω u =>
    Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
      (bCtrl.kernel (Sigma.mk (fe.emb.liftSite (.start β))
        (NodeReply.mask hA 0 tb.entryStamp ω.2.1, (fe.emb.hexp (.start β)).symm ▸ u)))
  have hν_eq_start : ∀ (x : ΩT × NodeTuple L.eFn) (u : Fin (2 ^ L.eFn startF)),
      Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
        (Feedback.likelihood (fun ω => NodeReply.mask hA 0 (L.stampFn startF) ω.2.1)
          (NodeReply.mask hA 0 (L.stampFn startF) x.1.2.1)
          (fun ω => treeTime ω.2.1 ω.2.2.1) (L.eFn startF) u) =
      ν_ρ x.1 (hstart_e ▸ u) := fun x u => by
    congr 1; funext ω'
    dsimp only [Feedback.likelihood, Feedback.Controls.kernel, bCtrl, treeControls]
    rw [fe.emb.hstamp (.start β), hstart_st]
    have hst_rfl : CtrlSite.stamp fe.emb.off (CtrlSite.start (core := core) (children := tb.node.children) β) =
        tb.entryStamp := rfl
    rw [hst_rfl]
    split_ifs
    · have hcast : ∀ (e1 e2 e3 : ℕ) (h12 : e1 = e2) (h32 : e3 = e2) (t : ℝ) (v : Fin (2 ^ e1)),
          hatWeight e1 t v = hatWeight e3 t (h32.symm ▸ (h12 ▸ v)) := by
        rintro _ _ _ rfl rfl _ _; rfl
      exact hcast _ _ _ hstart_e (fe.emb.hexp (.start β)) _ u
    · rfl
  have hex_dec : ∀ (ω : ΩT) (J : NodeTuple L.eFn),
      0 < ρ ω * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J →
      let t := stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn ω J stopI
      Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q tb.entryExp (ν_ρ ω)
        (core.bandCols β) core.vHat t
        (augJoin 0 (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t))) ∧
      bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t =
        augJoin 0 (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) ∧
      extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)) ≤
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
    have hx_scale : match core.bandExitScale β with
        | .zero => t = treeTime ω.2.1 ω.2.2.1
        | .dyadic j_exit => ∃ k : Fin (2 ^ j_exit), t = dyadicNode j_exit k ∧
            0 < hatWeight j_exit (treeTime ω.2.1 ω.2.2.1) k := by
      cases hsc : core.bandExitScale β with
      | zero =>
          have hsc' : (items[iC.1]'iC.2).eScale = .zero := by rw [hitem_eq]; exact hsc
          have heq : 2 * iC.1 + 1 = L.len := DisjointInterval.buildList_stop_zero items hpair iC hsc'
          dsimp only [t]; unfold stageTime; rw [dite_eq_right (by dsimp only [stopI]; omega)]
      | dyadic j_exit =>
          have hsc' : (items[iC.1]'iC.2).eScale = .dyadic j_exit := by rw [hitem_eq]; exact hsc
          obtain ⟨hlt, hget⟩ := DisjointInterval.buildList_get_stop_dyadic items hpair iC j_exit hsc'
          let jF : Fin L.len := ⟨2 * iC.1 + 1, hlt⟩
          have he_eq : L.eFn jF = j_exit := congrArg DisclosureStage.exp hget
          have hwp := hatWeight_pos_of_chain_pos L.eFn_mono hch_pos jF
          refine ⟨he_eq ▸ J jF, ?_, ?_⟩
          · have hlt' : stopI.1 < L.len := hlt
            dsimp only [t]; unfold stageTime; rw [dite_eq_left hlt']
            have hcast : ∀ (e1 e2 : ℕ) (h : e1 = e2) (k : Fin (2 ^ e1)),
                dyadicNode e1 k = dyadicNode e2 (h ▸ k) := by rintro _ _ rfl _; rfl
            exact hcast _ _ he_eq (J jF)
          · have hcast : ∀ (e1 e2 : ℕ) (h : e1 = e2) (y : ℝ) (k : Fin (2 ^ e1)),
                hatWeight e1 y k = hatWeight e2 y (h ▸ k) := by rintro _ _ rfl _ _; rfl
            rwa [← hcast _ _ he_eq]
    have hdec := consistent_largeBand_witness fe.emb β hLarge hρ hs hρ_pos ht01.1 ht01.2 hx_scale
    obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
    have hcert := (fe.emb.hcert σ hσ ω.1).1 β
    have hW_eq := (hcert.hlarge_decomp hLarge t ht01.1 ht01.2).2.2.1
    rw [hplay] at hW_eq
    have hIeta0 : hatInterp (core.bandLocalExitScale β)
        (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β) t =
        bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t := by
      unfold NodeCore.bandLocalExitScale
      cases hnxt : (core.D.bands β).nextStart with
      | none => rfl
      | some e =>
          have hβ_lt : β.1 + 1 < core.D.numBands := by
            by_contra hge; rw [core.D.nextStart_eq β, dite_eq_right hge] at hnxt; cases hnxt
          have hsc := core.bandExitScale_eq_dyadic β hβ_lt
          rw [hsc] at hx_scale
          obtain ⟨k, ht_eq, _⟩ := hx_scale
          rw [ht_eq]
          have hle : core.bandExitEffExp β ≤ bandMeshExpH inp.q e := by
            have hraw : core.bandExitRawExp β = bandMeshExpH inp.q e := by
              unfold NodeCore.bandExitRawExp; rw [hnxt]
            rw [← hraw]; exact effScaleExp_le_raw _ _
          exact hatInterpDyadic_at_dyadicNode hle _ k
    have heta_l2 := (hcert.hmarks_raw t ht01.1 ht01.2).1
    have hR_l2 := (hcert.hbandR_decomp t ht01.1 ht01.2).1
    rw [hplay] at heta_l2 hR_l2
    have heta0_eq : bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t =
        bandEta hAsub (fe.emb.q_in ω.2.1) (fe.emb.extract ω.2.1) β t -
        bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t := by
      unfold bandR; rw [hIeta0]; abel
    have heta0_l2 : l2Norm (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) ≤
        3 * (bandT inp.q) ^ (14 : ℝ) := by
      rw [heta0_eq, sub_eq_add_neg]
      have htri := l2Norm_add_le_vec (bandEta hAsub (fe.emb.q_in ω.2.1) (fe.emb.extract ω.2.1) β t)
        (-bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)
      rw [show l2Norm (-bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) =
          l2Norm (bandR hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t) by
        unfold l2Norm l2NormSq; simp] at htri
      linarith only [htri, heta_l2, hR_l2]
    have hsem : extSeminorm core.Ehat (augJoin 0 (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)) ≤
        (bandT inp.q) ^ (17 : ℕ) := by
      have hT_pos : 0 < bandT inp.q := bandT_pos
      have h3T : 3 * (bandT inp.q) ^ (15 : ℝ) ≤ (bandT inp.q) ^ (17 : ℕ) := by
        rw [show (bandT inp.q) ^ (17 : ℕ) = (bandT inp.q) ^ (17 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        have h3 : (3 : ℝ) ≤ (bandT inp.q) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith only [hT_ge100]
        calc 3 * (bandT inp.q) ^ (15 : ℝ) ≤ (bandT inp.q) ^ (2 : ℝ) * (bandT inp.q) ^ (15 : ℝ) := by gcongr
          _ = (bandT inp.q) ^ (17 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      calc extSeminorm core.Ehat _ ≤ bandT inp.q * l2Norm _ := extSeminorm_augJoin_zero_le core _
        _ ≤ bandT inp.q * (3 * (bandT inp.q) ^ (14 : ℝ)) := by gcongr
        _ = 3 * ((bandT inp.q) ^ (1 : ℝ) * (bandT inp.q) ^ (14 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 3 * (bandT inp.q) ^ (15 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ ≤ (bandT inp.q) ^ (17 : ℕ) := h3T
    exact ⟨hdec, hW_eq, hsem⟩
  let hasDec : ΩT → ℝ → Prop := fun ω t =>
    Nonempty (LargeBandDecomp core.Ehat H_a H_e inp.q tb.entryExp (ν_ρ ω)
      (core.bandCols β) core.vHat t
      (augJoin 0 (bandEta0 hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)))
  let getNode : Fin 8 → ΩT → ℝ → Fin (2 ^ L.eFn startF) := fun r ω t =>
    if h : hasDec ω t then hstart_e.symm ▸ ((Classical.choice h).terms r).node
    else ⟨0, pow_pos (by decide) _⟩
  let tailEval : ΩT → (∀ r : { r : Fin L.len // stopI.1 ≤ r.1 }, Fin (2 ^ L.eFn r.1)) → Fin d × Bool → ℝ :=
    fun ω tail =>
      if hlt : stopI.1 < L.len then
        Feedback.posterior ν₀ (fun u' => u'.2.2.2) ρ
          (Feedback.likelihood (fun u => NodeReply.mask hA 0 (L.stampFn ⟨stopI.1, hlt⟩) u.2.1)
            (NodeReply.mask hA 0 (L.stampFn ⟨stopI.1, hlt⟩) ω.2.1)
            (fun u => treeTime u.2.1 u.2.2.1) (L.eFn ⟨stopI.1, hlt⟩) (tail ⟨⟨stopI.1, hlt⟩, le_rfl⟩))
      else Pi.single ω.2.2.2 (1 : ℝ)
  have htail_eq_μ : ∀ x : ΩT × NodeTuple L.eFn,
      tailEval x.1 (fun r => x.2 r.1) = C.μ stopI x := fun _ => rfl
  let gTerm : ΩT → (∀ r : { r : Fin L.len // stopI.1 ≤ r.1 }, Fin (2 ^ L.eFn r.1)) → Fin (2 ^ L.eFn startF) → ℝ :=
    fun ω tail u =>
      let lam := ν_ρ ω (hstart_e ▸ u)
      let μ := tailEval ω tail
      (4 * C_local / Real.sqrt (d : ℝ)) *
        (2 * (r_β : ℝ) + ((extGamma core.Ehat H_a (lawU lam) - extGamma core.Ehat H_e (lawU lam)) + priceEntropy lam μ)) +
      4 * C_local * Real.sqrt (inp.q : ℝ) * dualNormK core.Ehat H_a (lawMean lam)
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
    have hG := (extGamma_mono_subspace hd core.Ehat hEa hu).1
    have hE := priceEntropy_nonneg hlam_p hμ_p
    have hCl : 0 ≤ C_local := by unfold C_local; positivity
    have hd_nn := dualNormK_nonneg hPosA (lawMean (ν_ρ ω (hstart_e ▸ u)))
    have h1 : 0 ≤ 2 * (r_β : ℝ) + ((extGamma core.Ehat H_a (lawU (ν_ρ ω (hstart_e ▸ u))) -
        extGamma core.Ehat H_e (lawU (ν_ρ ω (hstart_e ▸ u)))) + priceEntropy (ν_ρ ω (hstart_e ▸ u)) (tailEval ω tail)) := by
      linarith only [Nat.cast_nonneg (α := ℝ) r_β, hG, hE]
    exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) hd_nn)
  have hpt_large : ∀ x : ΩT × NodeTuple L.eFn,
      (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
          (bandTermW hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)))| ≤
      (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        ((∑ r : Fin 8, gTerm x.1 (fun k => x.2 k.1)
            (getNode r x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))) +
         ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
           (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
             (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
             priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) +
         (50 * 60) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) +
         (51 * 60 + (bandT inp.q) ^ (18 : ℕ)) * dualNormK core.Ehat H_e (lawMean (C.μ stopI x))) := fun x => by
    by_cases hp0 : ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 = 0
    · rw [hp0, zero_mul, zero_mul]
    · have hpos : 0 < ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 :=
        lt_of_le_of_ne (hF_nn x) (Ne.symm hp0)
      obtain ⟨hD_ne, hW_eq, hsem0⟩ := hex_dec x.1 x.2 hpos
      let t := stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI
      let D := Classical.choice hD_ne
      have hget : ∀ r : Fin 8, hstart_e ▸ getNode r x.1 t = (D.terms r).node := fun r => by
        dsimp only [getNode, D]; rw [dite_eq_left hD_ne]
        have hc : ∀ (e1 e2 : ℕ) (h : e1 = e2) (v : Fin (2 ^ e2)), h ▸ (h.symm ▸ v) = v := by
          rintro _ _ rfl _; rfl
        exact hc _ _ hstart_e _
      let w_ind : Fin (inp.m + core.data.k) → ℝ := ∑ j ∈ core.bandCols β, D.indCoeff j • core.vHat j
      let rem : Fin (inp.m + core.data.k) → ℝ :=
        augJoin 0 (bandEta0 hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t) -
        ((∑ r : Fin 8, (D.terms r).vec) + w_ind)
      have hrem_He : rem ∈ H_e := D.mod_He
      have hsplit : augJoin 0 (bandEta0 hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t) =
          (∑ r : Fin 8, (D.terms r).vec) + w_ind + rem := by dsimp only [rem]; abel
      have hμ_p : IsProbVec (C.μ stopI x) := C.mart.prob stopI x
      have hlam_p : IsProbVec (C.μ startI x) := C.mart.prob startI x
      have hterm8 : ∀ r : Fin 8,
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec (D.terms r).vec)| ≤
          gTerm x.1 (fun k => x.2 k.1) (getNode r x.1 t) := fun r => by
        let tr := D.terms r
        have hν_p : IsProbVec (ν_ρ x.1 tr.node) :=
          Feedback.posterior_prob hν₀ _ hρ (fun u' => bCtrl.nonneg u'.2.1 u'.2.2.1 _)
        have hsp : dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec tr.vec) =
            dotProduct (lawMean (C.μ stopI x) - lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec) +
            dotProduct (lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec) := by
          rw [sub_dotProduct]; ring
        have h1 := tr.pair_le hμ_p
        have h1a : 4 * C_local * costCb core.Ehat 1 H_a H_e (ν_ρ x.1 tr.node) (C.μ stopI x) / Real.sqrt (d : ℝ) =
            (4 * C_local / Real.sqrt (d : ℝ)) * costCb core.Ehat 1 H_a H_e (ν_ρ x.1 tr.node) (C.μ stopI x) := by ring
        rw [h1a] at h1
        have hfr_eq : (Module.finrank ℝ H_a : ℝ) - (Module.finrank ℝ H_e : ℝ) = (r_β : ℝ) := by
          rw [finrank_sub_eq_finrank_inf_orth hEa, band_rank_eq_finrank inp.hq inp.K core.D β]
        have hcb := costCb_le_of_le_one hd core.Ehat zero_lt_one le_rfl hEa hν_p hμ_p
        simp only [one_zpow, mul_one, one_mul] at hcb
        rw [hfr_eq] at hcb
        have h1' : |dotProduct (lawMean (C.μ stopI x) - lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec)| ≤
            (4 * C_local / Real.sqrt (d : ℝ)) *
              (2 * (r_β : ℝ) + ((extGamma core.Ehat H_a (lawU (ν_ρ x.1 tr.node)) -
                extGamma core.Ehat H_e (lawU (ν_ρ x.1 tr.node))) + priceEntropy (ν_ρ x.1 tr.node) (C.μ stopI x))) :=
          h1.trans (mul_le_mul_of_nonneg_left hcb
            (show (0 : ℝ) ≤ 4 * C_local / Real.sqrt (d : ℝ) by unfold C_local; positivity))
        have h2 : |dotProduct (lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec)| ≤
            4 * C_local * Real.sqrt (inp.q : ℝ) * dualNormK core.Ehat H_a (lawMean (ν_ρ x.1 tr.node)) :=
          (abs_dotProduct_le_dualNormK hPosA _ tr.mem_H).trans
            (mul_le_mul_of_nonneg_right tr.seminorm_le (dualNormK_nonneg hPosA _))
        rw [hsp]
        have htri := abs_add_le (dotProduct (lawMean (C.μ stopI x) - lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec))
          (dotProduct (lawMean (ν_ρ x.1 tr.node)) (core.Ehat.V.mulVec tr.vec))
        dsimp only [gTerm]; rw [hget r, htail_eq_μ]
        linarith only [htri, h1', h2]
      have hw_Ha : w_ind ∈ H_a := Submodule.sum_mem H_a fun j hj => H_a.smul_mem _ (core.vHat_mem_bandHa β hj)
      have hw_star : extStarNorm core.Ehat w_ind ≤ 60 := by
        have hsub := extStarNorm_sum_le core.Ehat (core.bandCols β) (fun j => D.indCoeff j • core.vHat j)
        have hsum1 : (∑ j ∈ core.bandCols β, extStarNorm core.Ehat (D.indCoeff j • core.vHat j)) ≤
            ∑ j ∈ core.bandCols β, |D.indCoeff j| * 2 :=
          Finset.sum_le_sum fun j _ => by
            rw [(extStarNorm_props core.Ehat).2.1]
            exact mul_le_mul_of_nonneg_left (core.vHat_norm_le_two j) (abs_nonneg _)
        rw [← Finset.sum_mul] at hsum1
        linarith only [hsub, hsum1, D.indCoeff_l1]
      have hwind_bd : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind)| ≤
          ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
            (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) +
          50 * 60 * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) +
          51 * 60 * dualNormK core.Ehat H_e (lawMean (C.μ stopI x)) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ 1 := by
          rw [show (-1 / 32 : ℝ) = -(1 / 32 : ℝ) by ring, Real.rpow_neg hd_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hd) (by norm_num))
        have h1 := eq_projection_single hd core.Ehat hEa hPosA hb_lo le_rfl hlam_p hμ_p hw_Ha (by norm_num) hw_star
        have hu : ∀ j, 1 ≤ lawU (C.μ startI x) j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
        have h1s : (C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_a (lawU (C.μ startI x)) := by
          have h := hgs.1 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
        have h2s : (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_e (lawU (C.μ startI x)) := by
          have h := hgs.2 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
        have hcost : costIb core.Ehat 1 H_a H_e (C.μ startI x) (C.μ stopI x) =
            1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)) := by
          unfold costIb; rw [h1s, h2s]; simp only [one_zpow, one_mul]; rfl
        rw [hcost] at h1
        have hrew : (10 : ℝ) ^ (30 : ℕ) * 60 *
            (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) / Real.sqrt (d : ℝ) =
          ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
            (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) := by ring
        linarith only [h1, hrew]
      have hrem_sem : extSeminorm core.Ehat rem ≤ (bandT inp.q) ^ (18 : ℕ) := by
        have hsem_sum8 : extSeminorm core.Ehat (∑ r : Fin 8, (D.terms r).vec) ≤ 32 * C_local * Real.sqrt (inp.q : ℝ) := by
          have htri : ∀ (S : Finset (Fin 8)) (f : Fin 8 → Fin (inp.m + core.data.k) → ℝ),
              extSeminorm core.Ehat (∑ r ∈ S, f r) ≤ ∑ r ∈ S, extSeminorm core.Ehat (f r) := by
            intro S f; induction S using Finset.induction_on with
            | empty => simp [(extSeminorm_props core.Ehat).2.1]
            | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact ((extSeminorm_props core.Ehat).2.2.2.2.1 _ _).trans (add_le_add le_rfl ihs)
          refine (htri Finset.univ _).trans ((Finset.sum_le_sum fun r _ => (D.terms r).seminorm_le).trans_eq ?_)
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hw_sem : extSeminorm core.Ehat w_ind ≤ 60 := (le_max_right _ _).trans hw_star
        have hsub1 : extSeminorm core.Ehat rem ≤ extSeminorm core.Ehat
            (augJoin 0 (bandEta0 hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t)) +
            extSeminorm core.Ehat (∑ r : Fin 8, (D.terms r).vec) + extSeminorm core.Ehat w_ind := by
          dsimp only [rem]
          rw [sub_eq_add_neg]
          have h1 := (extSeminorm_props core.Ehat).2.2.2.2.1
            (augJoin 0 (bandEta0 hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β t))
            (-((∑ r : Fin 8, (D.terms r).vec) + w_ind))
          rw [(extSeminorm_props core.Ehat).2.2.1] at h1
          have h2 := (extSeminorm_props core.Ehat).2.2.2.2.1 (∑ r : Fin 8, (D.terms r).vec) w_ind
          linarith only [h1, h2]
        have hsq_le : Real.sqrt (inp.q : ℝ) ≤ bandT inp.q := by
          have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
          have h1 : Real.sqrt (inp.q : ℝ) ≤ (inp.q : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hq1]
          exact h1.trans ((le_self_pow₀ hq1 (by omega : 4 ≠ 0)).trans hdom.2.2.1)
        have h32 : 32 * C_local * Real.sqrt (inp.q : ℝ) ≤ 32 * (bandT inp.q) ^ (2 : ℕ) := by
          have h1 : C_local * Real.sqrt (inp.q : ℝ) ≤ bandT inp.q * bandT inp.q :=
            mul_le_mul hdom.2.2.2.2.1 hsq_le (Real.sqrt_nonneg _) hT_nn
          linarith only [h1]
        have hT2 : (bandT inp.q) ^ (2 : ℕ) ≤ (bandT inp.q) ^ (17 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
        have h60 : (60 : ℝ) ≤ (bandT inp.q) ^ (17 : ℕ) :=
          (by linarith only [hT_ge100] : (60 : ℝ) ≤ bandT inp.q).trans (le_self_pow₀ hT_ge1 (by omega : 17 ≠ 0))
        have hpow18 : 34 * (bandT inp.q) ^ (17 : ℕ) ≤ (bandT inp.q) ^ (18 : ℕ) := by
          rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 17]
        linarith only [hsub1, hsem0, hsem_sum8, hw_sem, h32, hT2, h60, hpow18]
      have hrem_bd : |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| ≤
          (bandT inp.q) ^ (18 : ℕ) * dualNormK core.Ehat H_e (lawMean (C.μ stopI x)) :=
        (abs_dotProduct_le_dualNormK hPosE _ hrem_He).trans
          (mul_le_mul_of_nonneg_right hrem_sem (dualNormK_nonneg hPosE _))
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      rw [hW_eq, hsplit, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
        Matrix.mulVec_sum, dotProduct_sum]
      have htri1 : |(∑ r : Fin 8, dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec (D.terms r).vec)) +
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind) +
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| ≤
          |∑ r : Fin 8, dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec (D.terms r).vec)| +
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec w_ind)| +
          |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec rem)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have htri2 : |∑ r : Fin 8, dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec (D.terms r).vec)| ≤
          ∑ r : Fin 8, gTerm x.1 (fun k => x.2 k.1) (getNode r x.1 t) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hterm8 r)
      linarith only [htri1, htri2, hwind_bd, hrem_bd]
  have hfac3 : ∀ r : Fin 8,
      (∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1)
            (getNode r x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))) ≤
      3 * ∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1) (x.2 startF) := fun r => by
    refine hatChainProb_factor3_any hρ (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn L.eFn_mono
      startF stopI (by dsimp only [startF, stopI]; omega) (getNode r) ?_ gTerm hg_nn
    intro ω J hpos
    obtain ⟨hD_ne, _, _⟩ := hex_dec ω J hpos
    dsimp only [getNode]; rw [dite_eq_left hD_ne]
    have hcast : ∀ (e1 e2 : ℕ) (h : e1 = e2) (y : ℝ) (v : Fin (2 ^ e2)),
        hatWeight e1 y (h.symm ▸ v) = hatWeight e2 y v := by rintro _ _ rfl _ _; rfl
    rw [hcast _ _ hstart_e]
    exact ((Classical.choice hD_ne).terms r).weight_ge
  have hstart_eq := DisjointInterval.expect_start_sublinear (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC (dualNormK_sublinear hPosA)
  have hstop_eq := DisjointInterval.expect_stop_sublinear (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC (dualNormK_sublinear hPosE)
  rw [hitem_eq] at hstart_eq hstop_eq
  dsimp only [PackedTermBand.toDisjointInterval] at hstart_eq hstop_eq
  have hg_eval : (∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          gTerm x.1 (fun k => x.2 k.1) (x.2 startF)) =
      (4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC) +
      4 * C_local * Real.sqrt (inp.q : ℝ) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) := by
    have hpt_eq : ∀ x : ΩT × NodeTuple L.eFn,
        gTerm x.1 (fun k => x.2 k.1) (x.2 startF) =
        ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ)) +
         (4 * C_local / Real.sqrt (d : ℝ)) * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
           (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
           priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))) +
        4 * C_local * Real.sqrt (inp.q : ℝ) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)) := fun x => by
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
      have h2s : (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x)) = extGamma core.Ehat H_e (lawU (C.μ startI x)) := by
        have h := hgs.2 x (lawU (C.μ startI x)) hu; rw [hitem_eq] at h; exact h
      have hpe : priceEntropy (C.μ startI x) (C.μ stopI x) =
          priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x) := rfl
      dsimp only [gTerm]; rw [← hμs, htail_eq_μ, h1s, h2s, hpe]; ring
    have hsplit3 : (∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            gTerm x.1 (fun k => x.2 k.1) (x.2 startF)) =
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ)))) +
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((4 * C_local / Real.sqrt (d : ℝ)) * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
            (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
            priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)))) +
        (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (4 * C_local * Real.sqrt (inp.q : ℝ) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hpt_eq x]; ring
    have h1 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ)))) =
        (4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ)) := by
      rw [← Finset.sum_mul, hF_sum1, one_mul]
    have h2 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        ((4 * C_local / Real.sqrt (d : ℝ)) * (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
          (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
          priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)))) =
        (4 * C_local / Real.sqrt (d : ℝ)) * DisjointInterval.intervalCost C iC := by
      unfold DisjointInterval.intervalCost
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      have hFp : C.F.p x = ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 := rfl
      rw [hFp]; ring
    have h3 : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
        (4 * C_local * Real.sqrt (inp.q : ℝ) * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) =
        4 * C_local * Real.sqrt (inp.q : ℝ) *
          scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
            (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) := by
      rw [← hstart_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    rw [hsplit3, h1, h2, h3]; ring
  have hsum_all : |∑ x : ΩT × NodeTuple L.eFn,
        (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
            (bandTermW hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)))| ≤
      24 * ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC) +
        4 * C_local * Real.sqrt (inp.q : ℝ) *
          scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
            (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA)) +
      ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * (1 + DisjointInterval.intervalCost C iC) +
      (50 * 60) * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) +
      (51 * 60 + (bandT inp.q) ^ (18 : ℕ)) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) := by
    have h1 : |∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
              (bandTermW hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)))| ≤
        ∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            |dotProduct (lawMean (C.μ stopI x)) (core.Ehat.V.mulVec
              (bandTermW hAsub (fe.emb.q_in x.1.2.1) fe.emb.ha_aux (fe.emb.extract x.1.2.1) β
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI)))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hF_nn x)])
    have hsum4 : ∀ f1 f2 f3 f4 : ΩT × NodeTuple L.eFn → ℝ,
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * (f1 x + f2 x + f3 x + f4 x)) =
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f1 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f2 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f3 x) +
        (∑ x, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) * f4 x) := fun f1 f2 f3 f4 => by
      simp_rw [mul_add, Finset.sum_add_distrib]
    refine h1.trans ((Finset.sum_le_sum fun x _ => hpt_large x).trans ?_)
    rw [hsum4]
    have hsum8 : (∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            ∑ r : Fin 8, gTerm x.1 (fun k => x.2 k.1)
              (getNode r x.1 (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 stopI))) ≤
        24 * ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC) +
          4 * C_local * Real.sqrt (inp.q : ℝ) *
            scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
              (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun r _ => hfac3 r).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hg_eval]
      push_cast; linarith only []
    have hwind_sum : (∑ x : ΩT × NodeTuple L.eFn,
          (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
              (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
        ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * (1 + DisjointInterval.intervalCost C iC) := by
      have hs2 : (∑ x : ΩT × NodeTuple L.eFn,
            (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
              (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
                (1 + (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                  (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                  priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x))))) =
          (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * 1)) +
          (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
            (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
              (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
                (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
                priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have ha : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * 1)) =
          ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * 1 := by
        rw [← Finset.sum_mul, hF_sum1, one_mul]
      have hb : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) *
            (((C.Γ (C.start iC) x).val (lawU (C.μ (C.start iC) x)) -
              (C.Γ (C.stop iC x) x).val (lawU (C.μ (C.start iC) x))) +
              priceEntropy (C.μ (C.start iC) x) (C.μ (C.stop iC x) x)))) =
          ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * DisjointInterval.intervalCost C iC := by
        unfold DisjointInterval.intervalCost
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        have hFp : C.F.p x = ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2 := rfl
        rw [hFp]; ring
      rw [hs2, ha, hb]; ring
    have hHa_sum : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          (50 * 60 * dualNormK core.Ehat H_a (lawMean (C.μ startI x)))) =
        50 * 60 * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) := by
      rw [← hstart_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    have hHe_sum : (∑ x : ΩT × NodeTuple L.eFn, (ρ x.1 * hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) L.eFn x.1 x.2) *
          ((51 * 60 + (bandT inp.q) ^ (18 : ℕ)) * dualNormK core.Ehat H_e (lawMean (C.μ stopI x)))) =
        (51 * 60 + (bandT inp.q) ^ (18 : ℕ)) *
          scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
            (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) := by
      rw [← hstop_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [dualNormK_sublinear]; ring
    exact add_le_add (add_le_add (add_le_add hsum8 hwind_sum.le) hHa_sum.le) hHe_sum.le
  have hcost_part : 24 * ((4 * C_local / Real.sqrt (d : ℝ)) * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC)) +
      ((10 : ℝ) ^ (30 : ℕ) * 60 / Real.sqrt (d : ℝ)) * (1 + DisjointInterval.intervalCost C iC) ≤
      C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r_β : ℝ) := by exact_mod_cast hr_pos
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have hCl_nn : 0 ≤ C_local := by unfold C_local; positivity
    have hCdir_nn : 0 ≤ C_direct_abs := C_direct_abs_pos.le
    have hnum : 24 * (4 * C_local * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC)) +
        ((10 : ℝ) ^ (30 : ℕ) * 60) * (1 + DisjointInterval.intervalCost C iC) ≤
        C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) := by
      dsimp only [C_t]
      nlinarith only [hr1, hcost_nn, hCl_nn, hCdir_nn]
    calc _ = (24 * (4 * C_local * (2 * (r_β : ℝ) + DisjointInterval.intervalCost C iC)) +
          ((10 : ℝ) ^ (30 : ℕ) * 60) * (1 + DisjointInterval.intervalCost C iC)) / Real.sqrt (d : ℝ) := by ring
      _ ≤ C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) :=
          div_le_div_of_nonneg_right hnum hsd_pos.le
  have hproj_part : (24 * (4 * C_local * Real.sqrt (inp.q : ℝ)) + 50 * 60) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) +
      (51 * 60 + (bandT inp.q) ^ (18 : ℕ)) *
        scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
          (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) ≤
      (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
    have hsq_le : Real.sqrt (inp.q : ℝ) ≤ bandT inp.q := by
      have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
      exact ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hq1])).trans
        ((le_self_pow₀ hq1 (by omega : 4 ≠ 0)).trans hdom.2.2.1)
    have hcA : 24 * (4 * C_local * Real.sqrt (inp.q : ℝ)) + 50 * 60 ≤ (bandT inp.q) ^ (21 : ℕ) := by
      have h1 : C_local * Real.sqrt (inp.q : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by
        have := mul_le_mul hdom.2.2.2.2.1 hsq_le (Real.sqrt_nonneg _) hT_nn; nlinarith only [this]
      have h2 : (bandT inp.q) ^ (2 : ℕ) ≤ (bandT inp.q) ^ (20 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
      have h3 : (50 * 60 : ℝ) ≤ (bandT inp.q) ^ (20 : ℕ) := by
        have h3000 : (3000 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
        linarith only [h3000, h2]
      have h4 : 97 * (bandT inp.q) ^ (20 : ℕ) ≤ (bandT inp.q) ^ (21 : ℕ) := by
        rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 20]
      linarith only [h1, h2, h3, h4]
    have hcE : 51 * 60 + (bandT inp.q) ^ (18 : ℕ) ≤ (bandT inp.q) ^ (21 : ℕ) := by
      have h1 : (51 * 60 : ℝ) ≤ (bandT inp.q) ^ (18 : ℕ) := by
        have h3060 : (51 * 60 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
        exact h3060.trans (pow_le_pow_right₀ hT_ge1 (by decide : 2 ≤ 18))
      have h2 : 2 * (bandT inp.q) ^ (18 : ℕ) ≤ (bandT inp.q) ^ (21 : ℕ) := by
        have h18_20 : (bandT inp.q) ^ (18 : ℕ) ≤ (bandT inp.q) ^ (20 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
        rw [pow_succ']; nlinarith only [h18_20, hT_ge100, pow_nonneg hT_nn 20]
      linarith only [h1, h2]
    have hHa_nn := scaleLawExp_nonneg hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA)
    have hHe_nn := scaleLawExp_nonneg hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE)
    have ha1 := (mul_le_mul_of_nonneg_right hcA hHa_nn).trans (mul_le_mul_of_nonneg_left hHa_exp_le (pow_nonneg hT_nn _))
    have he1 := (mul_le_mul_of_nonneg_right hcE hHe_nn).trans (mul_le_mul_of_nonneg_left hHe_exp_le (pow_nonneg hT_nn _))
    have h24_25 : 2 * (bandT inp.q) ^ (24 : ℕ) ≤ (bandT inp.q) ^ (25 : ℕ) := by
      rw [pow_succ']; nlinarith only [hT_ge100, pow_nonneg hT_nn 24]
    have hsum_bj : (bandT inp.q) ^ (21 : ℕ) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) +
        (bandT inp.q) ^ (21 : ℕ) * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) =
        (2 * (bandT inp.q) ^ (24 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by ring
    calc _ ≤ (2 * (bandT inp.q) ^ (24 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by linarith only [ha1, he1, hsum_bj]
      _ ≤ (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := mul_le_mul_of_nonneg_right h24_25 hBJ_nn
  refine hsum_all.trans ?_
  dsimp only [C_t, inp, core, β, fe, r_β] at hcost_part hproj_part ⊢
  linarith only [hcost_part, hproj_part]

/-- **Master Bound 1 — Primary List (`primary_list_bound`)**:
builds `primary : Comparisons d` and bounds every terminal band `tb ∈ feRoot.terminalBands`!
Absolute constant `C_term = 10^33 * (C_direct_abs + C_local + 1)` and per-band projection charge
`(bandT tb.node.inp.q)^25 * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)`! -/
theorem primary_list_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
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
      (.mk rootCore rootChildren)) :
    ∃ primary : Comparisons d,
      |∑ tb ∈ (List.finRange feRoot.terminalBands.length).toFinset,
        ∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          ((feRoot.terminalBands[tb.1]'tb.2).termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))| ≤
      (10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)) *
        ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + primary.cost) / Real.sqrt (d : ℝ) +
      (feRoot.terminalBands.map fun tb =>
        (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum := by
  classical
  let tbs := feRoot.terminalBands
  let items : List (DisjointInterval d) := tbs.map PackedTermBand.toDisjointInterval
  have hpair : items.Pairwise (fun a b => IntervalPrecedes a.eStamp a.eScale a.ePrice b.sStamp b.sExp b.sPrice) := by
    rw [List.pairwise_map]
    exact (feRoot.terminalBands_spec).2
  let ΩT := Feedback.Test d rootInp.n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let L := DisjointInterval.buildList items hpair
  let C := DisjointInterval.toComparisons
    (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair
  let _ : Fintype C.Ω := C.finite
  refine ⟨C, ?_⟩
  let C_t : ℝ := 10 ^ (33 : ℕ) * (C_direct_abs + C_local + 1)
  have hCt_pos : 0 < C_t := by
    have := C_direct_abs_pos; have : 0 < C_local := by unfold C_local; positivity
    positivity
  -- Prove per-item bound for every `idx : Fin tbs.length`:
  have hitem : ∀ idx : Fin tbs.length,
      let tb := tbs[idx.1]'idx.2
      let iC : Fin items.length := ⟨idx.1, by simp [items]⟩
      |∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))| ≤
      C_t * (((∑ i ∈ (tb.node.core.D.bands tb.β).groups, tb.node.core.data.r i : ℕ) : ℝ) +
        DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) +
      (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe) := fun idx => by
    intro tb iC
    let inp := tb.node.inp
    let core := tb.node.core
    let β := tb.β
    let fe := tb.node.fe
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
    let r_β : ℕ := ∑ i ∈ (core.D.bands β).groups, core.data.r i
    have hPosA : PosDefOnΛ core.Ehat H_a := by
      rw [core.hEhat_eq]
      exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
    have hPosE : PosDefOnΛ core.Ehat H_e := by
      rw [core.hEhat_eq]
      exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
    have hEa : H_e ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1))
    have hcost_nn : 0 ≤ DisjointInterval.intervalCost C iC := by
      refine Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)) ?_
      have hlam := C.mart.prob (C.start iC) x
      have hμ := C.mart.prob (C.stop iC x) x
      have hu : ∀ j, 1 ≤ lawU (C.μ (C.start iC) x) j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam.1 (j, true)) (hlam.1 (j, false)))]
      have hgs := DisjointInterval.gamma_start_stop_eq
        (fun k (ω : Feedback.Test d rootInp.n_v
          (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
          (NodeReply A (.mk rootCore rootChildren)) A) => NodeReply.mask hA 0 k ω.2.1)
        (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
        (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
      rw [hgs.1 x _ hu, hgs.2 x _ hu]
      have hsub := (items[iC.1]'iC.2).hprice _ hu
      have hent := priceEntropy_nonneg hlam hμ
      linarith only [hsub, hent]
    have hdom := bandT_dominates_constants inp.hq
    have hT_ge1 := hdom.1
    have hT_ge100 := hdom.2.1
    have hBJ_nn : 0 ≤ nodeB ρ fe + nodeJ ρ fe := add_nonneg (nodeB_nonneg hρ fe) (nodeJ_nonneg hρ fe)
    have hst_start_le : tb.entryStamp ≤ fe.outStamp := by
      have h1 := bandAfterStamp_le_end core tb.node.children fe.emb.off β
      unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
      have := fe.hoff_le_out
      dsimp only [PackedTermBand.entryStamp, core, β, fe] at h1 this ⊢
      omega
    have hsc_start_le : (DyadicScale.dyadic tb.entryExp).le inp.h_star := by
      cases hst : inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
    have hst_exit_le : tb.exitStamp ≤ fe.outStamp := by
      unfold PackedTermBand.exitStamp
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core tb.node.children fe.emb.off β hβ]
        exact (bandAfterStamp_le_end core tb.node.children fe.emb.off β).trans fe.hoff_le_out
      · exact le_rfl
    have hsc_exit_le : tb.exitScale.le inp.h_star := by
      unfold PackedTermBand.exitScale
      by_cases hβ : β.1 + 1 < core.D.numBands
      · rw [core.bandExitScale_eq_dyadic β hβ]
        cases hst : inp.h_star with
        | zero => trivial
        | dyadic jStar =>
            change effScaleExp inp.h_star _ ≤ jStar; rw [hst]; exact effScaleExp_le_dyadic
      · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
        have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
        rw [hEq]; exact DyadicScale.le_refl _
    have hHa_exp_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
      have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppA core.D β) hPosA tb.entryStamp hst_start_le
        (.dyadic tb.entryExp) hsc_start_le
      have h2 := start_bandProjNorm_le_nodeB hρ fe β
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity))
    have hHe_exp_le : scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) ≤
        (bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
      have h1 := dualNormK_aug_scaleExp_le hρ fe (bandSuppE core.D β) hPosE tb.exitStamp hst_exit_le
        tb.exitScale hsc_exit_le
      have h2 := exit_bandProjNorm_le_nodeB hρ fe β
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity))
    have hafter_le : SteinitzNode.bandAfterStamp core tb.node.children fe.emb.off β ≤ tb.exitStamp := by
      unfold PackedTermBand.exitStamp
      split_ifs with hβ
      · rw [bandAfterStamp_eq_nextStart core tb.node.children fe.emb.off β hβ]
      · exact (bandAfterStamp_le_end core tb.node.children fe.emb.off β).trans fe.hoff_le_out
    have hW_pfx : ∀ (ω₁ ω₂ : Feedback.Test d rootInp.n_v
        (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
        (NodeReply A (.mk rootCore rootChildren)) A),
        NodeReply.mask hA 0 tb.exitStamp ω₁.2.1 = NodeReply.mask hA 0 tb.exitStamp ω₂.2.1 →
        ∀ t, bandTermW hAsub (fe.emb.q_in ω₁.2.1) fe.emb.ha_aux (fe.emb.extract ω₁.2.1) β t =
          bandTermW hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux (fe.emb.extract ω₂.2.1) β t := fun ω₁ ω₂ hm t => by
      obtain ⟨hq, hentry, hbody, _⟩ := fe.mask_ge_after_imp β hafter_le hm
      rw [hq]
      exact congrFun (bandTermW_eq_of_band_eq hAsub (fe.emb.q_in ω₂.2.1) fe.emb.ha_aux hentry hbody) t
    have hitem_eq : items[iC.1]'iC.2 = tb.toDisjointInterval := by simp [items, tb, iC]
    by_cases hLarge : (core.D.bands β).isLarge = true
    · exact primary_large_band_bound hρ hs hτ01 feRoot hpair idx hLarge
    · have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hLarge
      by_cases hBig : IsLargeBandDim r_β
      · -- **CASE 3: SMALL EMPTY (`retIdx.card = 0`)**: `bandTermW = 0` identically!
        have hnotRet : ¬ 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card := by
          intro hRet
          have hSome := core.childInput_eq_some β hSmall hBig hRet
          rw [tb.hTerm] at hSome; cases hSome
        have hW0 : ∀ (ω : ΩT) t, bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t = 0 := fun ω t => by
          unfold bandTermW
          rw [dite_eq_right hLarge, dite_eq_left hBig]
          dsimp only
          exact dite_eq_right hnotRet
        have hLHS0 : (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))) = 0 :=
          Finset.sum_eq_zero fun ω _ => by
            change ρ ω * dotProduct _ (core.Ehat.V.mulVec (hatInterp tb.exitScale
              (fun t => bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)
              (treeTime ω.2.1 ω.2.2.1))) = 0
            simp_rw [hW0 ω]
            rw [hatInterp_zero_fn, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
        rw [hLHS0, abs_zero]
        have h1 : 0 ≤ C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) :=
          div_nonneg (mul_nonneg hCt_pos.le (add_nonneg (Nat.cast_nonneg _) hcost_nn)) (Real.sqrt_nonneg _)
        have h2 : 0 ≤ (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := mul_nonneg (by positivity) hBJ_nn
        linarith only [h1, h2]
      · -- **CASE 2: DIRECT SMALL BAND (`¬ IsLargeBandDim r_β`)**!
        by_cases hr0 : r_β = 0
        · have hLHS0 : (∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))) = 0 :=
            Finset.sum_eq_zero fun ω _ => by
              by_cases hp0 : ρ ω = 0
              · rw [hp0, zero_mul]
              · have hρ_pos : 0 < ρ ω := lt_of_le_of_ne (hρ.1 ω) (Ne.symm hp0)
                obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
                have hcert := (fe.emb.hcert σ hσ ω.1).1 β
                have hW0_fn : ∀ t, 0 ≤ t → t ≤ 1 →
                    bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t = 0 := fun t ht0 ht1 => by
                  have h1 := (hcert.hdirect_small hSmall hBig t ht0 ht1).2.2.2.1 hr0
                  rwa [hplay] at h1
                have hI0 : hatInterp tb.exitScale
                    (bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β)
                    (treeTime ω.2.1 ω.2.2.1) = 0 := by
                  cases hsc : tb.exitScale with
                  | zero =>
                      have ht01 := hτ01 ω hρ_pos
                      exact hW0_fn _ ht01.1 ht01.2
                  | dyadic je =>
                      unfold hatInterp hatInterpDyadic
                      exact Finset.sum_eq_zero fun k _ => by
                        rw [hW0_fn (dyadicNode je k) (by unfold dyadicNode; positivity)
                          (by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast k.2.le), smul_zero]
                unfold PackedTermBand.termRemVec
                change ρ ω * dotProduct _ (core.Ehat.V.mulVec (hatInterp tb.exitScale _ _)) = 0
                rw [hI0, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
          rw [hLHS0, abs_zero]
          have h1 : 0 ≤ C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) :=
            div_nonneg (mul_nonneg hCt_pos.le (add_nonneg (Nat.cast_nonneg _) hcost_nn)) (Real.sqrt_nonneg _)
          have h2 : 0 ≤ (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := mul_nonneg (by positivity) hBJ_nn
          linarith only [h1, h2]
        · have hr1 : (1 : ℝ) ≤ (r_β : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ 1 := by
            rw [show (-1 / 32 : ℝ) = -(1 / 32 : ℝ) by ring, Real.rpow_neg hd_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hd) (by norm_num))
          have hsb := DisjointInterval.single_interval_bound hd (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
            (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
            (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀ hρ items hpair iC
            core.Ehat hEa hPosA hb_lo le_rfl
            (fun u _ => by rw [hitem_eq]; rfl)
            (fun u _ => by rw [hitem_eq]; rfl)
            (fun ω t => bandTermW hAsub (fe.emb.q_in ω.2.1) fe.emb.ha_aux (fe.emb.extract ω.2.1) β t)
            (fun ω₁ ω₂ hm t => by rw [hitem_eq] at hm; exact hW_pfx ω₁ ω₂ hm t)
            C_direct_abs_pos.le
            (fun ω t hρ_pos ht0 ht1 => by
              obtain ⟨σ, hσ, hplay⟩ := exists_consistent_sigma hs hρ_pos
              have hdc := ((fe.emb.hcert σ hσ ω.1).1 β).hdirect_small hSmall hBig t ht0 ht1
              rw [hplay] at hdc
              exact ⟨hdc.2.1, hdc.2.2.1.trans (direct_small_starNorm_le_abs hBig)⟩)
            hτ01
          rw [hitem_eq] at hsb
          simp only [one_zpow, one_mul] at hsb
          change |∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              (tb.termRemVec ω.2.1 (treeTime ω.2.1 ω.2.2.1))| ≤
            ((10 : ℝ) ^ (30 : ℕ) * C_direct_abs / Real.sqrt (d : ℝ)) * (1 + DisjointInterval.intervalCost C iC) +
            50 * C_direct_abs * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
              (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) +
            51 * C_direct_abs * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
              (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) at hsb
          have hcost_part : ((10 : ℝ) ^ (30 : ℕ) * C_direct_abs / Real.sqrt (d : ℝ)) * (1 + DisjointInterval.intervalCost C iC) ≤
              C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) := by
            have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            have hCl_nn : 0 ≤ C_local := by unfold C_local; positivity
            have hnum : (10 : ℝ) ^ (30 : ℕ) * C_direct_abs * (1 + DisjointInterval.intervalCost C iC) ≤
                C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) := by
              dsimp only [C_t]; nlinarith only [hr1, hcost_nn, C_direct_abs_pos, hCl_nn]
            calc _ = ((10 : ℝ) ^ (30 : ℕ) * C_direct_abs * (1 + DisjointInterval.intervalCost C iC)) / Real.sqrt (d : ℝ) := by ring
              _ ≤ C_t * ((r_β : ℝ) + DisjointInterval.intervalCost C iC) / Real.sqrt (d : ℝ) :=
                  div_le_div_of_nonneg_right hnum hsd_pos.le
          have hproj_part : 50 * C_direct_abs * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
                (fun ω => NodeReply.mask hA 0 tb.entryStamp ω.2.1) (.dyadic tb.entryExp) (dualNormK_sublinear hPosA) +
              51 * C_direct_abs * scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
                (fun ω => NodeReply.mask hA 0 tb.exitStamp ω.2.1) tb.exitScale (dualNormK_sublinear hPosE) ≤
              (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := by
            have h1 := mul_le_mul_of_nonneg_left hHa_exp_le (by have := C_direct_abs_pos; positivity : 0 ≤ 50 * C_direct_abs)
            have h2 := mul_le_mul_of_nonneg_left hHe_exp_le (by have := C_direct_abs_pos; positivity : 0 ≤ 51 * C_direct_abs)
            have hc101 : 101 * C_direct_abs * (bandT inp.q) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (25 : ℕ) := by
              have h101 : (101 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
              have hprod : 101 * C_direct_abs ≤ (bandT inp.q) ^ (3 : ℕ) := by
                have := mul_le_mul h101 hdom.2.2.2.1 C_direct_abs_pos.le (by positivity)
                linarith only [this, show (bandT inp.q) ^ (2 : ℕ) * bandT inp.q = (bandT inp.q) ^ (3 : ℕ) by ring]
              have h6 : (bandT inp.q) ^ (6 : ℕ) ≤ (bandT inp.q) ^ (25 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
              have := mul_le_mul_of_nonneg_right hprod (show (0 : ℝ) ≤ (bandT inp.q) ^ (3 : ℕ) by positivity)
              linarith only [this, h6, show (bandT inp.q) ^ (3 : ℕ) * (bandT inp.q) ^ (3 : ℕ) = (bandT inp.q) ^ (6 : ℕ) by ring]
            have hsum_eq : 50 * C_direct_abs * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) +
                51 * C_direct_abs * ((bandT inp.q) ^ (3 : ℕ) * (nodeB ρ fe + nodeJ ρ fe)) =
                (101 * C_direct_abs * (bandT inp.q) ^ (3 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by ring
            calc _ ≤ (101 * C_direct_abs * (bandT inp.q) ^ (3 : ℕ)) * (nodeB ρ fe + nodeJ ρ fe) := by
                  linarith only [h1, h2, hsum_eq]
              _ ≤ (bandT inp.q) ^ (25 : ℕ) * (nodeB ρ fe + nodeJ ρ fe) := mul_le_mul_of_nonneg_right hc101 hBJ_nn
          exact hsb.trans (by linarith only [hcost_part, hproj_part])
  have htoFinset : (List.finRange tbs.length).toFinset = Finset.univ := by ext i; simp
  rw [htoFinset]
  have hsum_rank : (∑ idx : Fin tbs.length,
      ((∑ i ∈ ((tbs[idx.1]'idx.2).node.core.D.bands (tbs[idx.1]'idx.2).β).groups,
        (tbs[idx.1]'idx.2).node.core.data.r i : ℕ) : ℝ)) =
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum := by
    rw [← feRoot.sum_terminalBands_eq_leafRankSum, Fin.sum_univ_def]
    have hfin : (List.finRange tbs.length).map (fun idx : Fin tbs.length => tbs[idx.1]'idx.2) = tbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    change _ = (tbs.map fun tb => ((∑ i ∈ (tb.node.core.D.bands tb.β).groups, tb.node.core.data.r i : ℕ) : ℝ)).sum
    conv_rhs => rw [← hfin, List.map_map]
    rfl
  let eLen : Fin tbs.length ≃ Fin C.m := finCongr (by change tbs.length = items.length; simp [items])
  have hsum_cost : (∑ idx : Fin tbs.length, DisjointInterval.intervalCost C (eLen idx)) = C.cost := by
    rw [← DisjointInterval.sum_intervalCost_eq_cost C, ← eLen.sum_comp]
  have hsum_proj : (∑ idx : Fin tbs.length,
      (bandT (tbs[idx.1]'idx.2).node.inp.q) ^ (25 : ℕ) * (nodeB ρ (tbs[idx.1]'idx.2).node.fe + nodeJ ρ (tbs[idx.1]'idx.2).node.fe)) =
      (tbs.map fun tb => (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum := by
    rw [Fin.sum_univ_def]
    have hfin : (List.finRange tbs.length).map (fun idx : Fin tbs.length => tbs[idx.1]'idx.2) = tbs :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    conv_rhs => rw [← hfin, List.map_map]
    rfl
  calc |∑ idx : Fin tbs.length, _|
      ≤ ∑ idx : Fin tbs.length, |∑ ω, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : Fin tbs.length,
          (C_t * (((∑ i ∈ ((tbs[idx.1]'idx.2).node.core.D.bands (tbs[idx.1]'idx.2).β).groups,
              (tbs[idx.1]'idx.2).node.core.data.r i : ℕ) : ℝ) +
            DisjointInterval.intervalCost C (eLen idx)) / Real.sqrt (d : ℝ) +
          (bandT (tbs[idx.1]'idx.2).node.inp.q) ^ (25 : ℕ) *
            (nodeB ρ (tbs[idx.1]'idx.2).node.fe + nodeJ ρ (tbs[idx.1]'idx.2).node.fe)) :=
        Finset.sum_le_sum fun idx _ => hitem idx
    _ = C_t * ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.leafRankSum + C.cost) / Real.sqrt (d : ℝ) +
        (tbs.map fun tb => (bandT tb.node.inp.q) ^ (25 : ℕ) * (nodeB ρ tb.node.fe + nodeJ ρ tb.node.fe)).sum := by
        rw [Finset.sum_add_distrib, hsum_proj]
        congr 1
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_rank, hsum_cost]

end SharpSteinitz
