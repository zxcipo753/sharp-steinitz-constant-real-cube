module

public import SharpSteinitz.TreeClassLists

@[expose] public section

/-!
# Section 13.4–13.5 Delayed Stopping-Time Lists & Post-Stop Sums (`TreeDelayedLists`)

Constructs the class-`l` disclosure filtration `L4`, the delayed stopping schedule `s4 : Delayed.Schedule`,
and proves the combined bound for `perClass l 4` (stopped `bandR` jumps `R_β(P_{σ_β}) - R_β(P_β)`)
and `perClass l 5` (summed post-stop residuals `∑_β (R_β(X_v) - R_β(P_{σ_β}))`):
1. **Part 1**: Analytic & geometric variation helpers (`circDist_eq_min_on_Icc`, `extStarNorm_augJoin_zero_le`,
   `bandR_mem_bandHa`, `band_vHat_K_part_sem_le`, `bandBdry_spacing_le_sep`, `bandR_diff_decomp`).
2. **Part 2**: Monotone class-`l` `DisclosureList` `buildClassDelayedList`, index arithmetic (`nodeStageOff`,
   `eIdx`, `pIdx`, `xIdx`), `DelayedItem`, and `ClassDelayedEnv` bundling `F4`, `μ4`, `s4`, `C_delay`, `C_post`.
3. **Part 3**: Factored bounds `classDelayed_jump_item_bound`, `classDelayed_post_node_bound`,
   `classDelayed_lhs_decomp`, and master theorem `class_bandR_tail_lists_bound`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

/-! ### Part 1: Analytic & Geometric Variation Helpers for `bandR` -/

private lemma augJoin_sub_eq {m k : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin k → ℝ) :
    augJoin (a₁ - a₂) (b₁ - b₂) = augJoin a₁ b₁ - augJoin a₂ b₂ := by
  ext i; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) i

lemma circDist_eq_min_on_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    circDist x y = min |x - y| (1 - |x - y|) := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → circDist b a = min (b - a) (1 - (b - a)) := by
    intro a b ha0 hab hb1
    unfold circDist
    by_cases h1 : b - a = 1
    · rw [h1, Int.fract_one]; norm_num
    · have hlt : b - a < 1 := lt_of_le_of_ne (by linarith only [ha0, hb1]) h1
      rw [Int.fract_eq_self.mpr ⟨by linarith only [hab], hlt⟩]
  rcases le_total y x with hyx | hxy
  · rw [hle y x hy0 hyx hx1, abs_of_nonneg (by linarith only [hyx])]
  · rw [circDist_symm, hle x y hx0 hxy hy1, abs_sub_comm, abs_of_nonneg (by linarith only [hxy])]

/-- Full `extStarNorm` bound for `augJoin 0 z` in `core.Ehat`: `≤ bandT inp.q * l2Norm z`! -/
lemma extStarNorm_augJoin_zero_le {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (z : Fin core.data.k → ℝ) :
    extStarNorm core.Ehat (augJoin 0 z) ≤ bandT inp.q * l2Norm z := by
  unfold extStarNorm
  refine max_le ?_ (extSeminorm_augJoin_zero_le core z)
  have hV : core.Ehat.V.mulVec (augJoin (0 : Fin inp.m → ℝ) z) =
      inp.E.V.mulVec (core.S (core.Ymat.mulVec z)) := by
    rw [core.output_preserved, augPhi_augJoin, zero_add]
  rw [hV]
  have h1 : extOutputInf (inp.E.V.mulVec (core.S (core.Ymat.mulVec z))) ≤
      extStarNorm inp.E (core.S (core.Ymat.mulVec z)) := le_max_left _ _
  have h2 := core.hS_norm (core.Ymat.mulVec z)
  have h3 := core.hY_op z
  have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by linarith only [hq_big]
  have hrt : Real.sqrt (inp.q : ℝ) ≤ (inp.q : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
  have h4q_T : 4 * (inp.q : ℝ) ^ (2 : ℕ) ≤ bandT inp.q := by
    have hq3 : 4 * (inp.q : ℝ) ^ (2 : ℕ) ≤ (inp.q : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith only [hq_big]
    exact hq3.trans ((eq_hierarchy inp.hq).1 3 (by norm_num) (by norm_num))
  have hz_nn := l2Norm_nonneg z
  have hY_nn := l2Norm_nonneg (core.Ymat.mulVec z)
  calc extOutputInf (inp.E.V.mulVec (core.S (core.Ymat.mulVec z)))
      ≤ 2 * Real.sqrt (inp.q : ℝ) * l2Norm (core.Ymat.mulVec z) := h1.trans h2
    _ ≤ 2 * (inp.q : ℝ) * (2 * (inp.q : ℝ) * l2Norm z) := by gcongr
    _ = 4 * (inp.q : ℝ) ^ (2 : ℕ) * l2Norm z := by ring
    _ ≤ bandT inp.q * l2Norm z := mul_le_mul_of_nonneg_right h4q_T hz_nn

/-- Every `augJoin 0 (bandR ... β x)` lies in `H_a(β)` (because `bandEta` and `bandEta0` are
linear combinations of `Z · j` over `j ∈ core.bandCols β`)! -/
lemma bandR_mem_bandHa {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) :
    augJoin (0 : Fin inp.m → ℝ) (bandR hAsub q_in ha r β x) ∈
      augSubspace inp.K (coordSubspace (bandSuppA core.D β)) := by
  refine augJoin_mem_augSubspace.mpr ⟨Submodule.zero_mem _, fun b hb => ?_⟩
  have hZ0 : ∀ j ∈ core.bandCols β, core.data.Z b j = 0 := fun j hj => by
    have hmem : augJoin (inp.cols j - core.S (core.coord (inp.cols j))) (fun a => core.data.Z a j) ∈
        augSubspace inp.K (coordSubspace (bandSuppA core.D β)) :=
      core.hvHat_eq j ▸ core.vHat_mem_bandHa β hj
    have hr : (fun a => core.data.Z a j) ∈ coordSubspace (bandSuppA core.D β) :=
      (augJoin_mem_augSubspace.mp hmem).2
    exact hr b hb
  unfold bandR
  simp only [Pi.sub_apply]
  have h1 : bandEta hAsub q_in r β x b = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hZ0 j hj, mul_zero]
  have h2 : ∀ t : ℝ, bandEta0 hAsub q_in ha r β t b = 0 := fun t =>
    Finset.sum_eq_zero fun j hj => by rw [hZ0 j hj, mul_zero]
  have h3 : hatInterp (core.bandLocalExitScale β) (bandEta0 hAsub q_in ha r β) x b = 0 := by
    cases core.bandLocalExitScale β with
    | zero => exact h2 x
    | dyadic j =>
        unfold hatInterp hatInterpDyadic
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun k _ => by rw [h2 (dyadicNode j k), mul_zero]
  rw [h1, h3, sub_self]

/-- The `K`-component `augJoin (cols j - S (coord (cols j))) 0` lies in `augSubspace inp.K ⊥`
with `extSeminorm core.Ehat ≤ bandT inp.q`! -/
lemma band_vHat_K_part_sem_le {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (j : Fin inp.n_v) :
    augJoin (inp.cols j - core.S (core.coord (inp.cols j))) (0 : Fin core.data.k → ℝ) ∈
      augSubspace inp.K (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) ∧
    extSeminorm core.Ehat (augJoin (inp.cols j - core.S (core.coord (inp.cols j))) (0 : Fin core.data.k → ℝ)) ≤
      bandT inp.q := by
  refine ⟨augJoin_mem_augSubspace.mpr ⟨?_, Submodule.zero_mem _⟩, ?_⟩
  · have h := inp.K.neg_mem (core.hS_mod _ (inp.hcols_H j))
    rwa [neg_sub] at h
  · have hquad : extSeminorm core.Ehat (augJoin (inp.cols j - core.S (core.coord (inp.cols j))) (0 : Fin core.data.k → ℝ)) =
        extSeminorm inp.E (inp.cols j - core.S (core.coord (inp.cols j))) := by
      unfold extSeminorm
      rw [core.hEhat_eq, augExtSpace_quad, augPhi_augJoin, augRight_augJoin,
        Matrix.mulVec_zero, map_zero, add_zero]
      simp [l2NormSq]
    rw [hquad]
    have htri : extSeminorm inp.E (inp.cols j - core.S (core.coord (inp.cols j))) ≤
        extSeminorm inp.E (inp.cols j) + extSeminorm inp.E (core.S (core.coord (inp.cols j))) := by
      rw [sub_eq_add_neg]
      have h1 := (extSeminorm_props inp.E).2.2.2.2.1 (inp.cols j) (-(core.S (core.coord (inp.cols j))))
      rwa [(extSeminorm_props inp.E).2.2.1] at h1
    have hcol_sem : extSeminorm inp.E (inp.cols j) ≤ 3 := by
      have h1 : extSeminorm inp.E (inp.cols j) ≤ inp.R_in := (le_max_right _ _).trans (inp.hcols_norm j)
      have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
      have hdiv : 2 / (inp.q : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hq_big])]; linarith only [hq_big]
      linarith only [h1, inp.hRin_le, hdiv]
    have hS_sem : extSeminorm inp.E (core.S (core.coord (inp.cols j))) ≤ 2 * (inp.q : ℝ) := by
      have h1 : extSeminorm inp.E (core.S (core.coord (inp.cols j))) ≤
          2 * Real.sqrt (inp.q : ℝ) * l2Norm (core.coord (inp.cols j)) :=
        (le_max_right _ _).trans (core.hS_norm _)
      have h2 : l2Norm (core.coord (inp.cols j)) ≤ Real.sqrt (inp.q : ℝ) :=
        Real.sqrt_le_sqrt (core.hcoord_bd j)
      have hq_nn : (0 : ℝ) ≤ (inp.q : ℝ) := Nat.cast_nonneg _
      calc extSeminorm inp.E (core.S (core.coord (inp.cols j)))
          ≤ 2 * Real.sqrt (inp.q : ℝ) * Real.sqrt (inp.q : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 2 * (inp.q : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hq_nn]
    have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := q_ge_1000_of_large inp.hq
    have h3q : 3 + 2 * (inp.q : ℝ) ≤ bandT inp.q := by
      have h1 : 3 + 2 * (inp.q : ℝ) ≤ (inp.q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
      have h2 : (inp.q : ℝ) ^ (2 : ℕ) = (inp.q : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast]; norm_num
      exact (h1.trans_eq h2).trans ((eq_hierarchy inp.hq).1 2 (by norm_num) (by norm_num))
    linarith only [htri, hcol_sem, hS_sem, h3q]

/-- Quantitative spacing dominance at any nonfinal stage `k ≥ β`:
1. `4 * 2^{-bandBdryRawExp k} < T^{-25} / |bandCols β|`;
2. `T * T^{15} * (|bandCols β| + 2^{bandMeshExpH q e_β}) * (2 * 2^{-bandBdryRawExp k}) ≤ 1 / (4 * T^2)`. -/
lemma bandBdry_spacing_le_sep {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β k : Fin core.D.numBands} (hβk : β.1 ≤ k.1) (hk : k.1 + 1 < core.D.numBands) :
    let hβ : β.1 + 1 < core.D.numBands := by omega
    let e_β : ℤ := (core.D.bands ⟨β.1 + 1, hβ⟩).winStart
    4 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) <
      (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) ∧
    bandT inp.q * ((bandT inp.q) ^ (15 : ℝ) *
      (((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ))) *
      (2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)))) ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) := by
  intro hβ e_β
  let e_k : ℤ := (core.D.bands ⟨k.1 + 1, hk⟩).winStart
  have he_β_nn : (0 : ℤ) ≤ e_β := (core.D.winStart_step β hβ).2
  have he_le : e_β ≤ e_k :=
    core.D.winStart_mono (β₁ := ⟨β.1 + 1, hβ⟩) (β₂ := ⟨k.1 + 1, hk⟩) (by dsimp only; omega)
  have he_k_nn : (0 : ℤ) ≤ e_k := he_β_nn.trans he_le
  have hM_gt1 : 1 < bandM inp.q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
  have hM_pos : 0 < bandM inp.q := by linarith only [hM_gt1]
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_ge100 : (100 : ℝ) ≤ bandT inp.q := (bandT_dominates_constants inp.hq).2.1
  have hT_ge1 : (1 : ℝ) ≤ bandT inp.q := by linarith only [hT_ge100]
  have hcard : ((core.bandCols β).card : ℝ) ≤ 4 * (bandM inp.q) ^ (e_k : ℝ) := by
    refine card_bin_lt_subset_le inp.hq core.data e_k (core.bandCols β) fun j hj => ?_
    have hnxt : (core.D.bands β).nextStart = some e_β := by
      rw [core.D.nextStart_eq β, dite_eq_left hβ]
    have hbin := core.D.bin_lt_next β e_β hnxt _ (Finset.mem_filter.mp hj).2
    omega
  have hnb_pos : (0 : ℝ) < ((core.bandCols β).card : ℝ) := by exact_mod_cast core.bandCols_card_pos β
  have hraw_eq : (core.bandBdryRawExp k : ℤ) = (e_k + 100) * (bandL inp.q : ℤ) ^ 8 := by
    unfold NodeCore.bandBdryRawExp
    rw [core.D.nextStart_eq k, dite_eq_left hk]
    dsimp only [bandMeshExpS]
    have hnn : (0 : ℤ) ≤ (e_k + 100) * (bandL inp.q : ℤ) ^ 8 := by positivity
    exact Int.toNat_of_nonneg hnn
  have h2raw : (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) = (bandM inp.q) ^ (-(e_k + 100 : ℤ) : ℝ) := by
    unfold bandM
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_intCast (2 : ℝ)]
    congr 1; rw [Int.cast_neg, hraw_eq]; push_cast; ring
  have hT100_M : (bandT inp.q) ^ (100 : ℝ) ≤ bandM inp.q :=
    (eq_hierarchy inp.hq).2.1 100 (by norm_num) (by norm_num)
  have hM_le_M100 : bandM inp.q ≤ (bandM inp.q) ^ (100 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (1 : ℝ) ≤ 100)
  have hT100_M100 : (bandT inp.q) ^ (100 : ℝ) ≤ (bandM inp.q) ^ (100 : ℝ) := hT100_M.trans hM_le_M100
  have hM_inv : (bandM inp.q) ^ (-100 : ℝ) = ((bandM inp.q) ^ (100 : ℝ))⁻¹ := Real.rpow_neg hM_pos.le 100
  have hM100_pos : 0 < (bandM inp.q) ^ (100 : ℝ) := Real.rpow_pos_of_pos hM_pos 100
  have hprod_M : (bandM inp.q) ^ (e_k : ℝ) * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) = (bandM inp.q) ^ (-100 : ℝ) := by
    rw [h2raw, ← Real.rpow_add hM_pos]; congr 1; push_cast; ring
  constructor
  · rw [lt_div_iff₀ hnb_pos]
    have h1 : 4 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) * ((core.bandCols β).card : ℝ) ≤
        16 * (bandM inp.q) ^ (-100 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 4 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)))
      calc _ ≤ 4 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) * (4 * (bandM inp.q) ^ (e_k : ℝ)) := hmul
        _ = 16 * ((bandM inp.q) ^ (e_k : ℝ) * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))) := by ring
        _ = 16 * (bandM inp.q) ^ (-100 : ℝ) := by rw [hprod_M]
    have h2 : 16 * (bandM inp.q) ^ (-100 : ℝ) < (bandT inp.q) ^ (-25 : ℝ) := by
      rw [hM_inv, Real.rpow_neg hT_pos.le 25, mul_inv_lt_iff₀ hM100_pos]
      have hT25_pos : 0 < (bandT inp.q) ^ (25 : ℝ) := Real.rpow_pos_of_pos hT_pos 25
      rw [inv_mul_eq_div, lt_div_iff₀ hT25_pos]
      have h16 : (16 : ℝ) < bandT inp.q := by linarith only [hT_ge100]
      have h16_25 : 16 * (bandT inp.q) ^ (25 : ℝ) < (bandT inp.q) ^ (26 : ℝ) := by
        have h := mul_lt_mul_of_pos_right h16 hT25_pos
        rwa [show bandT inp.q * (bandT inp.q) ^ (25 : ℝ) = (bandT inp.q) ^ (26 : ℝ) by
          rw [← Real.rpow_one_add' hT_pos.le (by norm_num)]; norm_num] at h
      have h26_100 : (bandT inp.q) ^ (26 : ℝ) ≤ (bandT inp.q) ^ (100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      linarith only [h16_25, h26_100, hT100_M100]
    exact lt_of_le_of_lt h1 h2
  · have hmesh_le : 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ)) ≤ (bandM inp.q) ^ (e_k : ℝ) := by
      rw [one_div, zpow_neg, inv_inv, zpow_natCast]
      have hexp_le : (bandMeshExpH inp.q e_β : ℤ) ≤ e_β * (bandL inp.q : ℤ) ^ 8 := by
        unfold bandMeshExpH
        have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
        have hm : (e_β - 1000) * (bandL inp.q : ℤ) ^ 8 ≤ e_β * (bandL inp.q : ℤ) ^ 8 :=
          mul_le_mul_of_nonneg_right (by omega) hL8
        have hmx : max 0 ((e_β - 1000) * (bandL inp.q : ℤ) ^ 8) ≤ e_β * (bandL inp.q : ℤ) ^ 8 :=
          max_le (mul_nonneg he_β_nn hL8) hm
        omega
      have h2_le : (2 : ℝ) ^ (bandMeshExpH inp.q e_β : ℕ) ≤ (bandM inp.q) ^ (e_β : ℝ) := by
        unfold bandM
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hcast : ((bandMeshExpH inp.q e_β : ℤ) : ℝ) ≤ ((e_β * (bandL inp.q : ℤ) ^ 8 : ℤ) : ℝ) := by
          exact_mod_cast hexp_le
        push_cast at hcast; linarith only [hcast]
      exact h2_le.trans (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast he_le))
    have hsum_le : ((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ)) ≤
        5 * (bandM inp.q) ^ (e_k : ℝ) := by linarith only [hcard, hmesh_le]
    have hprod_le : (((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ))) *
        (2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))) ≤ 10 * (bandM inp.q) ^ (-100 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)))
      calc _ ≤ 5 * (bandM inp.q) ^ (e_k : ℝ) * (2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))) := h1
        _ = 10 * ((bandM inp.q) ^ (e_k : ℝ) * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))) := by ring
        _ = 10 * (bandM inp.q) ^ (-100 : ℝ) := by rw [hprod_M]
    have hT16 : bandT inp.q * (bandT inp.q) ^ (15 : ℝ) = (bandT inp.q) ^ (16 : ℝ) := by
      rw [← Real.rpow_one_add' hT_pos.le (by norm_num)]; norm_num
    calc bandT inp.q * ((bandT inp.q) ^ (15 : ℝ) *
          (((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ))) *
          (2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))))
        = (bandT inp.q * (bandT inp.q) ^ (15 : ℝ)) *
          ((((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ))) *
          (2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)))) := by ring
      _ ≤ (bandT inp.q) ^ (16 : ℝ) * (10 * (bandM inp.q) ^ (-100 : ℝ)) := by
          rw [hT16]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) := by
          rw [hM_inv, le_div_iff₀ (by positivity)]
          rw [show (bandT inp.q) ^ (16 : ℝ) * (10 * ((bandM inp.q) ^ (100 : ℝ))⁻¹) * (4 * (bandT inp.q) ^ (2 : ℕ)) =
            (40 * (bandT inp.q) ^ (18 : ℝ)) * ((bandM inp.q) ^ (100 : ℝ))⁻¹ by
              rw [← Real.rpow_natCast (bandT inp.q) 2, show (bandT inp.q) ^ (16 : ℝ) * (10 * ((bandM inp.q) ^ (100 : ℝ))⁻¹) *
                (4 * (bandT inp.q) ^ ((2 : ℕ) : ℝ)) = 40 * ((bandT inp.q) ^ (16 : ℝ) * (bandT inp.q) ^ (2 : ℝ)) *
                ((bandM inp.q) ^ (100 : ℝ))⁻¹ by push_cast; ring, ← Real.rpow_add hT_pos]; norm_num]
          rw [mul_inv_le_iff₀ hM100_pos, one_mul]
          have h40 : (40 : ℝ) ≤ bandT inp.q := by linarith only [hT_ge100]
          have h40_18 : 40 * (bandT inp.q) ^ (18 : ℝ) ≤ (bandT inp.q) ^ (19 : ℝ) := by
            have h := mul_le_mul_of_nonneg_right h40 (by positivity : 0 ≤ (bandT inp.q) ^ (18 : ℝ))
            rwa [show bandT inp.q * (bandT inp.q) ^ (18 : ℝ) = (bandT inp.q) ^ (19 : ℝ) by
              rw [← Real.rpow_one_add' hT_pos.le (by norm_num)]; norm_num] at h
          exact h40_18.trans ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)).trans hT100_M100)

/-- Unified variation & jump decomposition of `bandR β y - bandR β x` for `x, y ∈ [0, 1]` with
`circDist x y ≤ 2 * 2^{-bandBdryRawExp k}` (`β ≤ k < numBands - 1`). -/
lemma bandR_diff_decomp {A : Finset ℝ} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ))}
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} {ha : ∀ p j, |a_aux p j| ≤ 1}
    {off : ℕ} {R_amb : Type} {r_amb : R_amb} {maskAmb : ℕ → R_amb → R_amb}
    {readAct : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → ↥s.cell.supp → ↥A}
    {ν_at : (s : CtrlSite (.mk core children)) → R_amb → Fin (2 ^ s.exp) → Fin d × Bool → ℝ}
    {ν₀ : Fin d × Bool → ℝ} {r : NodeReply A (.mk core children)}
    {β k : Fin core.D.numBands} (hβk : β.1 ≤ k.1) (hk : k.1 + 1 < core.D.numBands)
    (hcert : BandPlayCert hAsub q_in ha off r_amb maskAmb readAct ν_at ν₀ r β)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcd : circDist x y ≤ 2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))) :
    ((∀ j ∈ core.bandCols β, 2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) < circDist (r.marks j) x) →
      extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
        1 / (2 * (bandT inp.q) ^ (2 : ℕ))) ∧
    (∃ (u_good u_K : Fin (inp.m + core.data.k) → ℝ),
      augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) = u_good + u_K ∧
      u_good ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) ∧
      extStarNorm core.Ehat u_good ≤ 3 ∧
      u_K ∈ augSubspace inp.K (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) ∧
      extSeminorm core.Ehat u_K ≤ bandT inp.q) := by
  classical
  have hβ : β.1 + 1 < core.D.numBands := by omega
  let e_β : ℤ := (core.D.bands ⟨β.1 + 1, hβ⟩).winStart
  have hnxt : (core.D.bands β).nextStart = some e_β := by
    rw [core.D.nextStart_eq β, dite_eq_left hβ]
  obtain ⟨hR0, hR1, contPart, hR_eq, hcont⟩ := hcert.hbandR_var e_β hnxt
  obtain ⟨hsep_lt, hcont_bd⟩ := bandBdry_spacing_le_sep core hβk hk
  let δ : ℝ := 2 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hT_ge100 : (100 : ℝ) ≤ bandT inp.q := (bandT_dominates_constants inp.hq).2.1
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT2_ge1 : (1 : ℝ) ≤ (bandT inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
  have h2δ_lt_sep : 2 * δ < (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) := by
    have : 2 * δ = 4 * (2 : ℝ) ^ (-(core.bandBdryRawExp k : ℤ)) := by dsimp only [δ]; ring
    rw [this]; exact hsep_lt
  have hsep_le_quarter : (bandT inp.q) ^ (-25 : ℝ) / ((core.bandCols β).card : ℝ) ≤ 1 / 4 := by
    have hnb1 : (1 : ℝ) ≤ ((core.bandCols β).card : ℝ) := by exact_mod_cast core.bandCols_card_pos β
    have hT25 : (bandT inp.q) ^ (-25 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hT_pos.le 25, one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hT_pos 25) (by norm_num)]
      have h4 : (4 : ℝ) ≤ bandT inp.q := by linarith only [hT_ge100]
      exact h4.trans ((Real.rpow_one (bandT inp.q)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge100]) (by norm_num : (1 : ℝ) ≤ 25)))
    exact (div_le_self (by positivity) hnb1).trans hT25
  have hδ_lt_eighth : δ < 1 / 8 := by linarith only [h2δ_lt_sep, hsep_le_quarter]
  have hcont_star : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |b - a| ≤ δ →
      extStarNorm core.Ehat (augJoin 0 (contPart b - contPart a)) ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) := by
    intro a b ha0 ha1 hb0 hb1 hab
    have hnorm : l2Norm (contPart b - contPart a) ≤
        (bandT inp.q) ^ (15 : ℝ) * (((core.bandCols β).card : ℝ) + 1 / (2 : ℝ) ^ (-(bandMeshExpH inp.q e_β : ℤ))) * δ := by
      rcases le_total a b with hle | hle
      · exact (hcont a b ha0 hle hb1).trans (mul_le_mul_of_nonneg_left
          (by rwa [abs_of_nonneg (by linarith only [hle])] at hab) (by positivity))
      · have hneg : l2Norm (contPart b - contPart a) = l2Norm (contPart a - contPart b) := by
          unfold l2Norm l2NormSq; congr 1
          exact Finset.sum_congr rfl fun c _ => by simp only [Pi.sub_apply]; ring
        rw [hneg]
        exact (hcont b a hb0 hle ha1).trans (mul_le_mul_of_nonneg_left
          (by rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])] at hab; exact hab) (by positivity))
    exact (extStarNorm_augJoin_zero_le core _).trans
      ((mul_le_mul_of_nonneg_left hnorm hT_pos.le).trans hcont_bd)
  have hsmall_both : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
      1 / (2 * (bandT inp.q) ^ (2 : ℕ)) →
      ((∀ j ∈ core.bandCols β, δ < circDist (r.marks j) x) →
        extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
          1 / (2 * (bandT inp.q) ^ (2 : ℕ))) ∧
      (∃ (u_good u_K : Fin (inp.m + core.data.k) → ℝ),
        augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) = u_good + u_K ∧
        u_good ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) ∧
        extStarNorm core.Ehat u_good ≤ 3 ∧
        u_K ∈ augSubspace inp.K (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) ∧
        extSeminorm core.Ehat u_K ≤ bandT inp.q) := fun hsm => by
    refine ⟨fun _ => hsm, augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x), 0,
      (add_zero _).symm, ?_, ?_, Submodule.zero_mem _, ?_⟩
    · have hsub : augJoin (0 : Fin inp.m → ℝ) (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) =
          augJoin 0 (bandR hAsub q_in ha r β y) - augJoin 0 (bandR hAsub q_in ha r β x) := by
        rw [← augJoin_sub_eq, sub_self]
      rw [hsub]
      exact Submodule.sub_mem _ (bandR_mem_bandHa hAsub q_in ha r β y) (bandR_mem_bandHa hAsub q_in ha r β x)
    · have hle3 : 1 / (2 * (bandT inp.q) ^ (2 : ℕ)) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hT2_ge1]
      exact hsm.trans hle3
    · rw [(extSeminorm_props core.Ehat).2.1]; exact hT_pos.le
  rw [circDist_eq_min_on_Icc hx0 hx1 hy0 hy1] at hcd
  by_cases hwrap : |x - y| ≤ δ
  · let coeff : Fin inp.n_v → ℝ := fun j =>
      (if r.marks j ≤ y then (1 : ℝ) else 0) - (if r.marks j ≤ x then (1 : ℝ) else 0)
    have hdiff_eq : bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x =
        (fun b => ∑ j ∈ core.bandCols β, coeff j * core.data.Z b j) + (contPart y - contPart x) := by
      ext b
      simp only [Pi.sub_apply, Pi.add_apply, hR_eq y hy0 hy1 b, hR_eq x hx0 hx1 b, coeff]
      have hsum : (∑ j ∈ core.bandCols β, (if r.marks j ≤ y then (1 : ℝ) else 0) * core.data.Z b j) -
          (∑ j ∈ core.bandCols β, (if r.marks j ≤ x then (1 : ℝ) else 0) * core.data.Z b j) =
          ∑ j ∈ core.bandCols β, ((if r.marks j ≤ y then (1 : ℝ) else 0) - (if r.marks j ≤ x then (1 : ℝ) else 0)) *
            core.data.Z b j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith only [hsum]
    have hcoeff_nz : ∀ j ∈ core.bandCols β, coeff j ≠ 0 →
        |r.marks j - x| ≤ δ ∧ circDist (r.marks j) x ≤ δ ∧ |coeff j| = 1 := fun j _ hne => by
      dsimp only [coeff] at hne ⊢
      have h1 : |r.marks j - x| ≤ |x - y| := by
        by_cases hmy : r.marks j ≤ y <;> by_cases hmx : r.marks j ≤ x
        · simp [hmy, hmx] at hne
        · rw [abs_le]; constructor <;> linarith only [hmx, hmy, le_abs_self (x - y), neg_le_abs (x - y)]
        · rw [abs_le]; constructor <;> linarith only [hmx, hmy, le_abs_self (x - y), neg_le_abs (x - y)]
        · simp [hmy, hmx] at hne
      have habs : |r.marks j - x| ≤ δ := h1.trans hwrap
      refine ⟨habs, (circDist_le_abs _ _).trans habs, ?_⟩
      by_cases hmy : r.marks j ≤ y <;> by_cases hmx : r.marks j ≤ x
      · simp [hmy, hmx] at hne
      · rw [ite_eq_left hmy, ite_eq_right hmx]; norm_num
      · rw [ite_eq_right hmy, ite_eq_left hmx]; norm_num
      · simp [hmy, hmx] at hne
    let hitSet := (core.bandCols β).filter fun j => coeff j ≠ 0
    have hhit_card : hitSet.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      by_contra hne
      obtain ⟨h1m, h1nz⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨h2m, h2nz⟩ := Finset.mem_filter.mp hj₂
      have hd1 := (hcoeff_nz j₁ h1m h1nz).1
      have hd2 := (hcoeff_nz j₂ h2m h2nz).1
      have htri : |r.marks j₁ - r.marks j₂| ≤ 2 * δ := by
        have h := abs_sub_le (r.marks j₁) x (r.marks j₂)
        rw [abs_sub_comm x (r.marks j₂)] at h
        linarith only [h, hd1, hd2]
      have hsep := hcert.hmarks_sep j₁ h1m j₂ h2m hne
      linarith only [htri, hsep, h2δ_lt_sep]
    have hcont_bd1 : extStarNorm core.Ehat (augJoin 0 (contPart y - contPart x)) ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) :=
      hcont_star x y hx0 hx1 hy0 hy1 (by rwa [abs_sub_comm])
    constructor
    · intro hno_mark
      have hzero_sum : (fun b : Fin core.data.k => ∑ j ∈ core.bandCols β, coeff j * core.data.Z b j) = 0 := by
        ext b; refine Finset.sum_eq_zero fun j hj => ?_
        by_contra hne
        have hcnz : coeff j ≠ 0 := left_ne_zero_of_mul hne
        linarith only [hno_mark j hj, (hcoeff_nz j hj hcnz).2.1]
      rw [hdiff_eq, hzero_sum, zero_add]
      refine hcont_bd1.trans ?_
      have hpos : (0 : ℝ) < (bandT inp.q) ^ (2 : ℕ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hpos]
    · by_cases hemp : hitSet = ∅
      · have hzero_sum : (fun b : Fin core.data.k => ∑ j ∈ core.bandCols β, coeff j * core.data.Z b j) = 0 := by
          ext b; refine Finset.sum_eq_zero fun j hj => ?_
          have h0 : coeff j = 0 := by
            by_contra hne
            have : j ∈ hitSet := Finset.mem_filter.mpr ⟨hj, hne⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          rw [h0, zero_mul]
        have hsm : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
            1 / (2 * (bandT inp.q) ^ (2 : ℕ)) := by
          rw [hdiff_eq, hzero_sum, zero_add]
          refine hcont_bd1.trans ?_
          have hpos : (0 : ℝ) < (bandT inp.q) ^ (2 : ℕ) := by positivity
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hpos]
        exact (hsmall_both hsm).2
      · obtain ⟨jStar, hjStar⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hhit_eq : hitSet = {jStar} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hjStar, fun j hj => (Finset.card_le_one.mp hhit_card) j hj jStar hjStar⟩
        obtain ⟨hj_mem, hj_nz⟩ := Finset.mem_filter.mp hjStar
        have hcj_abs : |coeff jStar| = 1 := (hcoeff_nz jStar hj_mem hj_nz).2.2
        have hsum_single : (fun b : Fin core.data.k => ∑ j ∈ core.bandCols β, coeff j * core.data.Z b j) =
            fun b => coeff jStar * core.data.Z b jStar := by
          ext b
          rw [Finset.sum_eq_single jStar]
          · intro j hj hne
            by_contra hmul
            have hmem : j ∈ hitSet := Finset.mem_filter.mpr ⟨hj, left_ne_zero_of_mul hmul⟩
            rw [hhit_eq, Finset.mem_singleton] at hmem; exact hne hmem
          · intro hnm; exact (hnm hj_mem).elim
        let u_good : Fin (inp.m + core.data.k) → ℝ :=
          coeff jStar • core.vHat jStar + augJoin 0 (contPart y - contPart x)
        let u_K : Fin (inp.m + core.data.k) → ℝ :=
          (-coeff jStar) • augJoin (inp.cols jStar - core.S (core.coord (inp.cols jStar))) 0
        have hsplit : augJoin (0 : Fin inp.m → ℝ) (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) =
            u_good + u_K := by
          rw [hdiff_eq, hsum_single]
          ext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · dsimp only [u_good, u_K]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, core.hvHat_eq, augJoin, Fin.addCases_left, Pi.zero_apply]
            ring
          · dsimp only [u_good, u_K]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, core.hvHat_eq, augJoin, Fin.addCases_right, Pi.zero_apply]
            ring
        have hcont_mem : augJoin (0 : Fin inp.m → ℝ) (contPart y - contPart x) ∈
            augSubspace inp.K (coordSubspace (bandSuppA core.D β)) := by
          have h1 : augJoin (0 : Fin inp.m → ℝ) (contPart y - contPart x) =
              augJoin 0 (bandR hAsub q_in ha r β y) - augJoin 0 (bandR hAsub q_in ha r β x) -
              augJoin 0 (fun b => coeff jStar * core.data.Z b jStar) := by
            rw [← augJoin_sub_eq, ← augJoin_sub_eq, sub_self, sub_self, hdiff_eq, hsum_single]; congr 1; abel
          rw [h1]
          refine Submodule.sub_mem _ (Submodule.sub_mem _ (bandR_mem_bandHa hAsub q_in ha r β y)
            (bandR_mem_bandHa hAsub q_in ha r β x)) (augJoin_mem_augSubspace.mpr ⟨Submodule.zero_mem _, fun b hb => ?_⟩)
          have hmem : augJoin (inp.cols jStar - core.S (core.coord (inp.cols jStar))) (fun a => core.data.Z a jStar) ∈
              augSubspace inp.K (coordSubspace (bandSuppA core.D β)) :=
            core.hvHat_eq jStar ▸ core.vHat_mem_bandHa β hj_mem
          have hr : (fun a => core.data.Z a jStar) ∈ coordSubspace (bandSuppA core.D β) :=
            (augJoin_mem_augSubspace.mp hmem).2
          have hZ0 : core.data.Z b jStar = 0 := hr b hb
          dsimp only; rw [hZ0, mul_zero]
        have hu_good_mem : u_good ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ (core.vHat_mem_bandHa β hj_mem)) hcont_mem
        have hu_good_norm : extStarNorm core.Ehat u_good ≤ 3 := by
          have htri := (extStarNorm_props core.Ehat).2.2.1 (coeff jStar • core.vHat jStar)
            (augJoin 0 (contPart y - contPart x))
          rw [(extStarNorm_props core.Ehat).2.1, hcj_abs, one_mul] at htri
          have hv2 := core.vHat_norm_le_two jStar
          have hle1 : 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [hT2_ge1]
          linarith only [htri, hv2, hcont_bd1, hle1]
        have hK_p := band_vHat_K_part_sem_le core jStar
        have hu_K_mem : u_K ∈ augSubspace inp.K (⊥ : Submodule ℝ (Fin core.data.k → ℝ)) :=
          Submodule.smul_mem _ _ hK_p.1
        have hu_K_sem : extSeminorm core.Ehat u_K ≤ bandT inp.q := by
          dsimp only [u_K]
          rw [(extSeminorm_props core.Ehat).2.2.2.1, abs_neg, hcj_abs, one_mul]
          exact hK_p.2
        exact ⟨u_good, u_K, hsplit, hu_good_mem, hu_good_norm, hu_K_mem, hu_K_sem⟩
  · push Not at hwrap
    have h1sub : 1 - |x - y| ≤ δ := by
      rcases min_cases |x - y| (1 - |x - y|) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hcd; linarith only [hcd, hwrap]
      · rwa [heq] at hcd
    let lo := min x y
    let hi := max x y
    have hlo_le : lo ≤ δ := by
      dsimp only [lo]; rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]
        rw [abs_of_nonpos (by linarith only [hxy])] at h1sub
        linarith only [h1sub, hy1]
      · rw [min_eq_right hyx]
        rw [abs_of_nonneg (by linarith only [hyx])] at h1sub
        linarith only [h1sub, hx1]
    have hhi_ge : 1 - δ ≤ hi := by
      dsimp only [hi]; rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]
        rw [abs_of_nonpos (by linarith only [hxy])] at h1sub
        linarith only [h1sub, hx0]
      · rw [max_eq_left hyx]
        rw [abs_of_nonneg (by linarith only [hyx])] at h1sub
        linarith only [h1sub, hy0]
    have hlo0 : 0 ≤ lo := le_min hx0 hy0
    have hlo1 : lo ≤ 1 := (min_le_left x y).trans hx1
    have hhi0 : 0 ≤ hi := hx0.trans (le_max_left x y)
    have hhi1 : hi ≤ 1 := max_le hx1 hy1
    have hR_lo : bandR hAsub q_in ha r β lo = contPart lo - contPart 0 := by
      ext b
      have h0b := congrFun hR0 b
      rw [hR_eq 0 le_rfl zero_le_one b, Pi.zero_apply] at h0b
      rw [hR_eq lo hlo0 hlo1 b]
      have hno0 : ∀ j ∈ core.bandCols β, ¬ r.marks j ≤ 0 := fun j hj => by
        have h1 := (hcert.hmarks_end j hj).1; linarith only [h1, h2δ_lt_sep, hδ_pos]
      have hnolo : ∀ j ∈ core.bandCols β, ¬ r.marks j ≤ lo := fun j hj => by
        have h1 := (hcert.hmarks_end j hj).1; linarith only [h1, h2δ_lt_sep, hlo_le, hδ_pos]
      have hs0 : ∑ j ∈ core.bandCols β, (if r.marks j ≤ 0 then (1 : ℝ) else 0) * core.data.Z b j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (hno0 j hj), zero_mul]
      have hslo : ∑ j ∈ core.bandCols β, (if r.marks j ≤ lo then (1 : ℝ) else 0) * core.data.Z b j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (hnolo j hj), zero_mul]
      rw [hs0, zero_add] at h0b
      rw [hslo, zero_add, Pi.sub_apply]; linarith only [h0b]
    have hR_hi : bandR hAsub q_in ha r β hi = contPart hi - contPart 1 := by
      ext b
      have h1b := congrFun hR1 b
      rw [hR_eq 1 zero_le_one le_rfl b, Pi.zero_apply] at h1b
      rw [hR_eq hi hhi0 hhi1 b]
      have hall1 : ∀ j ∈ core.bandCols β, r.marks j ≤ 1 := fun j hj => by
        have h1 := (hcert.hmarks_end j hj).2; linarith only [h1, h2δ_lt_sep, hδ_pos]
      have hallhi : ∀ j ∈ core.bandCols β, r.marks j ≤ hi := fun j hj => by
        have h1 := (hcert.hmarks_end j hj).2; linarith only [h1, h2δ_lt_sep, hhi_ge, hδ_pos]
      have hs1 : ∑ j ∈ core.bandCols β, (if r.marks j ≤ 1 then (1 : ℝ) else 0) * core.data.Z b j =
          ∑ j ∈ core.bandCols β, core.data.Z b j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hall1 j hj), one_mul]
      have hshi : ∑ j ∈ core.bandCols β, (if r.marks j ≤ hi then (1 : ℝ) else 0) * core.data.Z b j =
          ∑ j ∈ core.bandCols β, core.data.Z b j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hallhi j hj), one_mul]
      rw [hs1] at h1b
      rw [hshi, Pi.sub_apply]; linarith only [h1b]
    have hsm_lo : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β lo)) ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) := by
      rw [hR_lo]; exact hcont_star 0 lo le_rfl zero_le_one hlo0 hlo1 (by rw [sub_zero, abs_of_nonneg hlo0]; exact hlo_le)
    have hsm_hi : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β hi)) ≤ 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) := by
      rw [hR_hi]; exact hcont_star 1 hi zero_le_one le_rfl hhi0 hhi1
        (by rw [abs_of_nonpos (by linarith only [hhi1])]; linarith only [hhi_ge])
    have hsm : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
        1 / (2 * (bandT inp.q) ^ (2 : ℕ)) := by
      have hsub_tri : extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x)) ≤
          extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β hi)) +
          extStarNorm core.Ehat (augJoin 0 (bandR hAsub q_in ha r β lo)) := by
        rcases le_total x y with hxy | hyx
        · have h1 : hi = y := max_eq_right hxy
          have h2 : lo = x := min_eq_left hxy
          rw [h1, h2]
          have hrew : augJoin (0 : Fin inp.m → ℝ) (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) =
              augJoin 0 (bandR hAsub q_in ha r β y) + (-1 : ℝ) • augJoin 0 (bandR hAsub q_in ha r β x) := by
            rw [← augJoin_smul, smul_zero, ← augJoin_add, add_zero, neg_one_smul, sub_eq_add_neg]
          rw [hrew]
          have ht := (extStarNorm_props core.Ehat).2.2.1 (augJoin 0 (bandR hAsub q_in ha r β y))
            ((-1 : ℝ) • augJoin 0 (bandR hAsub q_in ha r β x))
          rw [(extStarNorm_props core.Ehat).2.1, show |(-1 : ℝ)| = 1 by norm_num, one_mul] at ht
          exact ht
        · have h1 : hi = x := max_eq_left hyx
          have h2 : lo = y := min_eq_right hyx
          rw [h1, h2]
          have hrew : augJoin (0 : Fin inp.m → ℝ) (bandR hAsub q_in ha r β y - bandR hAsub q_in ha r β x) =
              (-1 : ℝ) • augJoin 0 (bandR hAsub q_in ha r β x) + augJoin 0 (bandR hAsub q_in ha r β y) := by
            rw [← augJoin_smul, smul_zero, ← augJoin_add, add_zero, neg_one_smul]; congr 1; abel
          rw [hrew]
          have ht := (extStarNorm_props core.Ehat).2.2.1 ((-1 : ℝ) • augJoin 0 (bandR hAsub q_in ha r β x))
            (augJoin 0 (bandR hAsub q_in ha r β y))
          rw [(extStarNorm_props core.Ehat).2.1, show |(-1 : ℝ)| = 1 by norm_num, one_mul] at ht
          exact ht
      have heq : 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) + 1 / (4 * (bandT inp.q) ^ (2 : ℕ)) =
          1 / (2 * (bandT inp.q) ^ (2 : ℕ)) := by ring
      linarith only [hsub_tri, hsm_hi, hsm_lo, heq]
    exact hsmall_both hsm

/-! ### Part 2: Class-`l` Monotone `DisclosureList` `L4` & `ClassDelayedEnv` -/

section ClassDelayed

variable {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
variable {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
variable {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
  rootCore.childInput β = some cinp → SteinitzNode d cinp}
variable {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}

noncomputable def PackedNode.entryStage
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DisclosureStage d where
  stamp := SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩
  exp := v.core.bandEntryEffExp ⟨0, v.core.hnumBands_pos⟩
  price := PriceFunc.ofExtSpace hd v.core.Ehat
    (augSubspace v.inp.K (coordSubspace (bandSuppA v.core.D ⟨0, v.core.hnumBands_pos⟩)))
  price_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu

noncomputable def PackedNode.bdryStage
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (k : Fin (v.core.D.numBands - 1)) : DisclosureStage d where
  stamp := SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨k.1 + 1, by have := v.core.hnumBands_pos; omega⟩
  exp := v.core.bandBdryEffExp ⟨k.1, by have := v.core.hnumBands_pos; omega⟩
  price := PriceFunc.ofExtSpace hd v.core.Ehat
    (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
  price_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu

noncomputable def PackedNode.exitStageDyadic
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
    (jStar : ℕ) : DisclosureStage d where
  stamp := v.fe.outStamp
  exp := jStar
  price := PriceFunc.ofExtSpace hd v.inp.E v.inp.K
  price_nn := fun _ hu => PriceFunc.ofExtSpace_nonneg hd _ _ hu

noncomputable def PackedNode.delayedStages
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    List (DisclosureStage d) :=
  v.entryStage ::
    ((List.finRange (v.core.D.numBands - 1)).map v.bdryStage ++
      match v.inp.h_star with
      | .zero => []
      | .dyadic jStar => [v.exitStageDyadic jStar])

lemma PackedNode.delayedStages_length
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    v.delayedStages.length =
      match v.inp.h_star with
      | .zero => v.core.D.numBands
      | .dyadic _ => v.core.D.numBands + 1 := by
  have hp := v.core.hnumBands_pos
  unfold PackedNode.delayedStages
  cases v.inp.h_star <;> simp <;> omega

lemma PackedNode.delayedStages_pairwise
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    v.delayedStages.Pairwise
      (fun a b => a.stamp ≤ b.stamp ∧ a.exp ≤ b.exp ∧ ∀ u, (∀ j, 1 ≤ u j) → b.price.val u ≤ a.price.val u) := by
  have hp := v.core.hnumBands_pos
  unfold PackedNode.delayedStages
  rw [List.pairwise_cons]
  have hbdry_pair : ((List.finRange (v.core.D.numBands - 1)).map v.bdryStage).Pairwise
      (fun a b => a.stamp ≤ b.stamp ∧ a.exp ≤ b.exp ∧ ∀ u, (∀ j, 1 ≤ u j) → b.price.val u ≤ a.price.val u) := by
    rw [List.pairwise_map]
    have hfr : (List.finRange (v.core.D.numBands - 1)).Pairwise
        (fun k₁ k₂ : Fin (v.core.D.numBands - 1) => k₁.1 < k₂.1) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
    refine hfr.imp fun {k₁ k₂} hlt => ⟨?_, ?_, fun u hu => ?_⟩
    · exact bandStartStamp_mono v.core v.children v.fe.emb.off (show k₁.1 + 1 ≤ k₂.1 + 1 by omega)
    · exact v.core.bandBdryEffExp_mono (show k₁.1 ≤ k₂.1 by omega) (by dsimp only; omega)
    · exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat
        (augSubspace_mono le_rfl (coordSubspace_mono (v.core.bandSuppG_anti (show k₁.1 ≤ k₂.1 by omega)))) hu
  have hexit_all : ∀ s ∈ (List.finRange (v.core.D.numBands - 1)).map v.bdryStage,
      ∀ jStar, v.inp.h_star = .dyadic jStar →
        s.stamp ≤ (v.exitStageDyadic jStar).stamp ∧ s.exp ≤ (v.exitStageDyadic jStar).exp ∧
        ∀ u, (∀ j, 1 ≤ u j) → (v.exitStageDyadic jStar).price.val u ≤ s.price.val u := by
    intro s hs jStar hst
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    refine ⟨?_, ?_, fun u hu => ?_⟩
    · dsimp only [PackedNode.bdryStage, PackedNode.exitStageDyadic]
      have hk1 : k.1 + 1 < v.core.D.numBands := by omega
      rw [← bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off ⟨k.1, by omega⟩ hk1]
      exact (bandAfterStamp_le_end v.core v.children v.fe.emb.off ⟨k.1, by omega⟩).trans v.fe.hoff_le_out
    · dsimp only [PackedNode.bdryStage, PackedNode.exitStageDyadic, NodeCore.bandBdryEffExp]
      rw [hst]; exact effScaleExp_le_dyadic
    · dsimp only [PackedNode.bdryStage, PackedNode.exitStageDyadic]
      rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v.core hu]
      exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat (augSubspace_mono le_rfl bot_le) hu
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb1
      have hk2 := k.2
      have h0_lt : (⟨0, hp⟩ : Fin v.core.D.numBands).1 + 1 < v.core.D.numBands := by dsimp only; omega
      refine ⟨bandStartStamp_mono v.core v.children v.fe.emb.off (Nat.zero_le _), ?_, fun u hu => ?_⟩
      · exact (v.core.bandEntryEffExp_le_bdryEffExp ⟨0, hp⟩ h0_lt).trans
          (v.core.bandBdryEffExp_mono (Nat.zero_le k.1) (by dsimp only; omega))
      · have hsub1 : bandSuppG v.core.D ⟨k.1, by omega⟩ ⊆ bandSuppA v.core.D ⟨k.1, by omega⟩ := by
          have h := bandSupp_inclusions v.inp.hq v.core.D ⟨k.1, by omega⟩
          exact h.1.trans (h.2.1.trans h.2.2.1)
        have hsub2 : bandSuppA v.core.D ⟨k.1, by omega⟩ ⊆ bandSuppA v.core.D ⟨0, hp⟩ := by
          unfold bandSuppA bandCutSupp
          have hws := v.core.D.winStart_mono (β₁ := ⟨0, hp⟩) (β₂ := ⟨k.1, by omega⟩) (Nat.zero_le _)
          intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
        exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat
          (augSubspace_mono le_rfl (coordSubspace_mono (hsub1.trans hsub2))) hu
    · cases hst : v.inp.h_star with
      | zero => rw [hst] at hb2; cases hb2
      | dyadic jStar =>
          rw [hst] at hb2
          have hbe : b = v.exitStageDyadic jStar := List.mem_singleton.mp hb2
          subst hbe
          refine ⟨?_, ?_, fun u hu => ?_⟩
          · dsimp only [PackedNode.entryStage, PackedNode.exitStageDyadic]
            have h1 := bandAfterStamp_le_end v.core v.children v.fe.emb.off ⟨0, hp⟩
            unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
            have := v.fe.hoff_le_out; omega
          · dsimp only [PackedNode.entryStage, PackedNode.exitStageDyadic, NodeCore.bandEntryEffExp]
            rw [hst]; exact effScaleExp_le_dyadic
          · dsimp only [PackedNode.entryStage, PackedNode.exitStageDyadic]
            rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v.core hu]
            exact PriceFunc.ofExtSpace_mono_subspace hd v.core.Ehat (augSubspace_mono le_rfl bot_le) hu
  · rw [List.pairwise_append]
    refine ⟨hbdry_pair, ?_, ?_⟩
    · cases v.inp.h_star <;> simp
    · intro a ha b hb
      cases hst : v.inp.h_star with
      | zero => rw [hst] at hb; cases hb
      | dyadic jStar =>
          rw [hst] at hb
          have hbe : b = v.exitStageDyadic jStar := List.mem_singleton.mp hb
          subst hbe; exact hexit_all a ha jStar hst

noncomputable def buildClassDelayedList
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (hnodes_pair : nodes.Pairwise fun v₁ v₂ =>
      IntervalPrecedes v₁.fe.outStamp v₁.outScale (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K)
        v₂.fe.inStamp v₂.fe.inExp (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H)) :
    DisclosureList d :=
  let allSt := nodes.flatMap PackedNode.delayedStages
  have hall_pair : allSt.Pairwise
      (fun a b => a.stamp ≤ b.stamp ∧ a.exp ≤ b.exp ∧ ∀ u, (∀ j, 1 ≤ u j) → b.price.val u ≤ a.price.val u) := by
    refine pairwise_flatMap (fun v _ => v.delayedStages_pairwise) (hnodes_pair.imp ?_)
    intro v₁ v₂ h12 a ha b hb
    cases hst1 : v₁.inp.h_star with
    | zero =>
        have hbad := h12.2.1
        dsimp only [PackedNode.outScale] at hbad; rw [hst1] at hbad; exact hbad.elim
    | dyadic jStar₁ =>
        have ha_le : a.stamp ≤ v₁.fe.outStamp ∧ a.exp ≤ jStar₁ ∧
            ∀ u, (∀ j, 1 ≤ u j) → (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K).val u ≤ a.price.val u := by
          have hp1 := v₁.core.hnumBands_pos
          unfold PackedNode.delayedStages at ha
          rw [hst1] at ha
          rcases List.mem_cons.mp ha with rfl | ha1
          · refine ⟨?_, ?_, fun u hu => ?_⟩
            · dsimp only [PackedNode.entryStage]
              have h1 := bandAfterStamp_le_end v₁.core v₁.children v₁.fe.emb.off ⟨0, hp1⟩
              unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
              have := v₁.fe.hoff_le_out; omega
            · dsimp only [PackedNode.entryStage, NodeCore.bandEntryEffExp]; rw [hst1]; exact effScaleExp_le_dyadic
            · dsimp only [PackedNode.entryStage]
              rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v₁.core hu]
              exact PriceFunc.ofExtSpace_mono_subspace hd v₁.core.Ehat (augSubspace_mono le_rfl bot_le) hu
          · rcases List.mem_append.mp ha1 with ha2 | ha3
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha2
              have hk1 : k.1 + 1 < v₁.core.D.numBands := by omega
              refine ⟨?_, ?_, fun u hu => ?_⟩
              · dsimp only [PackedNode.bdryStage]
                rw [← bandAfterStamp_eq_nextStart v₁.core v₁.children v₁.fe.emb.off ⟨k.1, by omega⟩ hk1]
                exact (bandAfterStamp_le_end v₁.core v₁.children v₁.fe.emb.off ⟨k.1, by omega⟩).trans v₁.fe.hoff_le_out
              · dsimp only [PackedNode.bdryStage, NodeCore.bandBdryEffExp]; rw [hst1]; exact effScaleExp_le_dyadic
              · dsimp only [PackedNode.bdryStage]
                rw [← PriceFunc.ofExtSpace_aug_bot_eq hd v₁.core hu]
                exact PriceFunc.ofExtSpace_mono_subspace hd v₁.core.Ehat (augSubspace_mono le_rfl bot_le) hu
            · rw [List.mem_singleton.mp ha3]; exact ⟨le_rfl, le_rfl, fun _ _ => le_rfl⟩
        have hb_ge : v₂.fe.inStamp ≤ b.stamp ∧ v₂.fe.inExp ≤ b.exp ∧
            ∀ u, (∀ j, 1 ≤ u j) → b.price.val u ≤ (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H).val u := by
          have hp2 := v₂.core.hnumBands_pos
          have hin2 : v₂.fe.inExp ≤ v₂.core.bandEntryEffExp ⟨0, hp2⟩ :=
            v₂.fe.hnonroot_in v₂.core v₂.children rfl
          unfold PackedNode.delayedStages at hb
          rcases List.mem_cons.mp hb with rfl | hb1
          · exact ⟨v₂.fe.hin_le_off.trans (off_le_bandStartStamp v₂.core v₂.children v₂.fe.emb.off ⟨0, hp2⟩),
              hin2, fun u hu => PriceFunc.ofExtSpace_aug_le hd v₂.core _ hu⟩
          · rcases List.mem_append.mp hb1 with hb2 | hb3
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb2
              have hk2 := k.2
              have h0_lt : (⟨0, hp2⟩ : Fin v₂.core.D.numBands).1 + 1 < v₂.core.D.numBands := by dsimp only; omega
              refine ⟨v₂.fe.hin_le_off.trans (off_le_bandStartStamp v₂.core v₂.children v₂.fe.emb.off _),
                hin2.trans ((v₂.core.bandEntryEffExp_le_bdryEffExp ⟨0, hp2⟩ h0_lt).trans
                  (v₂.core.bandBdryEffExp_mono (Nat.zero_le k.1) (by dsimp only; omega))),
                fun u hu => PriceFunc.ofExtSpace_aug_le hd v₂.core _ hu⟩
            · cases hst2 : v₂.inp.h_star with
              | zero => rw [hst2] at hb3; cases hb3
              | dyadic jStar₂ =>
                  rw [hst2] at hb3; rw [List.mem_singleton.mp hb3]
                  have hsc := v₂.fe.hscale_in_le_star; rw [hst2] at hsc
                  exact ⟨v₂.fe.hin_le_off.trans ((Nat.le_add_right _ _).trans v₂.fe.hoff_le_out), hsc,
                    fun u hu => PriceFunc.ofExtSpace_mono_subspace hd v₂.inp.E v₂.inp.hKH hu⟩
        have hj12 : jStar₁ ≤ v₂.fe.inExp := by
          have h := h12.2.1; dsimp only [PackedNode.outScale] at h; rw [hst1] at h; exact h
        exact ⟨ha_le.1.trans (h12.1.trans hb_ge.1), ha_le.2.1.trans (hj12.trans hb_ge.2.1),
          fun u hu => (hb_ge.2.2 u hu).trans ((h12.2.2 u hu).trans (ha_le.2.2 u hu))⟩
  { stages := allSt
    stamp_mono := fun i hi => (List.pairwise_iff_getElem.mp hall_pair i (i + 1) (by omega) hi (by omega)).1
    exp_mono := fun i hi => (List.pairwise_iff_getElem.mp hall_pair i (i + 1) (by omega) hi (by omega)).2.1
    price_anti := fun i hi u hu => (List.pairwise_iff_getElem.mp hall_pair i (i + 1) (by omega) hi (by omega)).2.2 u hu }

noncomputable def nodeStageOff
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (ni : Fin nodes.length) : ℕ :=
  ((nodes.take ni.1).map fun v => v.delayedStages.length).sum

lemma nodeStageOff_bounds
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (ni : Fin nodes.length) :
    nodeStageOff nodes ni + (nodes[ni.1]'ni.2).delayedStages.length ≤
      (nodes.flatMap PackedNode.delayedStages).length := by
  have hsplit : nodes = nodes.take ni.1 ++ (nodes[ni.1]'ni.2) :: nodes.drop (ni.1 + 1) := by
    have h1 := List.take_append_drop ni.1 nodes
    have h2 : nodes.drop ni.1 = (nodes[ni.1]'ni.2) :: nodes.drop (ni.1 + 1) :=
      List.drop_eq_getElem_cons ni.2
    rw [← h2]; exact h1.symm
  conv_rhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append, List.length_flatMap]
  unfold nodeStageOff; omega

lemma nodeStageOff_getElem
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (ni : Fin nodes.length) (k : ℕ) (hk : k < (nodes[ni.1]'ni.2).delayedStages.length) :
    (nodes.flatMap PackedNode.delayedStages)[nodeStageOff nodes ni + k]'(by
      have := nodeStageOff_bounds nodes ni; omega) =
      (nodes[ni.1]'ni.2).delayedStages[k]'hk := by
  have hsplit : nodes = nodes.take ni.1 ++ (nodes[ni.1]'ni.2) :: nodes.drop (ni.1 + 1) := by
    have h1 := List.take_append_drop ni.1 nodes
    have h2 : nodes.drop ni.1 = (nodes[ni.1]'ni.2) :: nodes.drop (ni.1 + 1) := List.drop_eq_getElem_cons ni.2
    rw [← h2]; exact h1.symm
  have hlen_pre : ((nodes.take ni.1).flatMap PackedNode.delayedStages).length = nodeStageOff nodes ni := by
    rw [List.length_flatMap]; rfl
  have hcat : nodes.flatMap PackedNode.delayedStages =
      (nodes.take ni.1).flatMap PackedNode.delayedStages ++
        ((nodes[ni.1]'ni.2).delayedStages ++ (nodes.drop (ni.1 + 1)).flatMap PackedNode.delayedStages) := by
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  have h1 : ∀ (L₁ L₂ : List (DisclosureStage d)) (hEq : L₁ = L₂) (idx : ℕ) (h1 : idx < L₁.length) (h2 : idx < L₂.length),
      L₁[idx]'h1 = L₂[idx]'h2 := by rintro L _ rfl _ _ _; rfl
  rw [h1 _ _ hcat _ _ (by rw [← hcat]; have := nodeStageOff_bounds nodes ni; omega)]
  rw [List.getElem_append_right (by omega)]
  have hsub : nodeStageOff nodes ni + k - ((nodes.take ni.1).flatMap PackedNode.delayedStages).length = k := by omega
  simp_rw [hsub]
  exact List.getElem_append_left hk

lemma nodeStageOff_step_le
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    {ni₁ ni₂ : Fin nodes.length} (hlt : ni₁.1 < ni₂.1) :
    nodeStageOff nodes ni₁ + (nodes[ni₁.1]'ni₁.2).delayedStages.length ≤ nodeStageOff nodes ni₂ := by
  have htake : nodes.take ni₂.1 =
      nodes.take ni₁.1 ++ (nodes[ni₁.1]'ni₁.2) :: (nodes.take ni₂.1).drop (ni₁.1 + 1) := by
    have h1 : (nodes.take ni₂.1).take ni₁.1 = nodes.take ni₁.1 := by
      rw [List.take_take, Nat.min_eq_left hlt.le]
    have hlt2 : ni₁.1 < (nodes.take ni₂.1).length := by simp [List.length_take]; omega
    have h2 : (nodes.take ni₂.1).drop ni₁.1 = ((nodes.take ni₂.1)[ni₁.1]'hlt2) :: (nodes.take ni₂.1).drop (ni₁.1 + 1) :=
      List.drop_eq_getElem_cons hlt2
    have hget : (nodes.take ni₂.1)[ni₁.1]'hlt2 = nodes[ni₁.1]'ni₁.2 := List.getElem_take
    rw [hget] at h2
    have h3 := List.take_append_drop ni₁.1 (nodes.take ni₂.1)
    rw [h1, h2] at h3; exact h3.symm
  unfold nodeStageOff
  conv_rhs => rw [htake]
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

lemma nodeStageOff_zero_is_last
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (hnodes_pair : nodes.Pairwise fun v₁ v₂ =>
      IntervalPrecedes v₁.fe.outStamp v₁.outScale (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K)
        v₂.fe.inStamp v₂.fe.inExp (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H))
    (ni : Fin nodes.length) (hz : (nodes[ni.1]'ni.2).inp.h_star = .zero) :
    ni.1 + 1 = nodes.length ∧
    nodeStageOff nodes ni + (nodes[ni.1]'ni.2).core.D.numBands = (nodes.flatMap PackedNode.delayedStages).length := by
  have hlast : ni.1 + 1 = nodes.length := by
    by_contra hne
    have hlt : ni.1 + 1 < nodes.length := by omega
    have h12 := List.pairwise_iff_getElem.mp hnodes_pair ni.1 (ni.1 + 1) ni.2 hlt (by omega)
    have hbad := h12.2.1
    dsimp only [PackedNode.outScale] at hbad; rw [hz] at hbad; exact hbad.elim
  refine ⟨hlast, ?_⟩
  have hsplit : nodes = nodes.take ni.1 ++ [nodes[ni.1]'ni.2] := by
    have h1 := List.take_append_drop ni.1 nodes
    have h2 : nodes.drop ni.1 = (nodes[ni.1]'ni.2) :: nodes.drop (ni.1 + 1) := List.drop_eq_getElem_cons ni.2
    have h3 : nodes.drop (ni.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h3] at h2; rw [← h2]; exact h1.symm
  conv_rhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_flatMap, PackedNode.delayedStages_length, hz]
  rfl

structure DelayedItem (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)) where
  ni : Fin nodes.length
  β : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)

def allDelayedItems
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)) :
    List (DelayedItem nodes) :=
  (List.finRange nodes.length).flatMap fun ni =>
    (List.finRange ((nodes[ni.1]'ni.2).core.D.numBands - 1)).map fun β => ⟨ni, β⟩

lemma allDelayedItems_pairwise
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)) :
    (allDelayedItems nodes).Pairwise (fun a b => a.ni.1 < b.ni.1 ∨ (a.ni = b.ni ∧ a.β.1 < b.β.1)) := by
  unfold allDelayedItems
  have hfrN : (List.finRange nodes.length).Pairwise (fun ni₁ ni₂ : Fin nodes.length => ni₁.1 < ni₂.1) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
  refine pairwise_flatMap (fun ni _ => ?_) (hfrN.imp fun hlt a ha b hb => ?_)
  · rw [List.pairwise_map]
    have hfrB : (List.finRange ((nodes[ni.1]'ni.2).core.D.numBands - 1)).Pairwise
        (fun β₁ β₂ : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1) => β₁.1 < β₂.1) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij
    exact hfrB.imp fun hlt => Or.inr ⟨rfl, hlt⟩
  · obtain ⟨β₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨β₂, _, rfl⟩ := List.mem_map.mp hb
    exact Or.inl hlt

lemma allDelayedItems_lag
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    {i j : Fin (allDelayedItems nodes).length} (h2 : i.1 + 2 ≤ j.1) :
    let a := (allDelayedItems nodes)[i.1]'i.2
    let b := (allDelayedItems nodes)[j.1]'j.2
    a.ni.1 < b.ni.1 ∨ (a.ni = b.ni ∧ a.β.1 + 2 ≤ b.β.1) := by
  have hp := allDelayedItems_pairwise nodes
  have hm : i.1 + 1 < (allDelayedItems nodes).length := by omega
  have h1 := List.pairwise_iff_getElem.mp hp i.1 (i.1 + 1) i.2 hm (by omega)
  have h2' := List.pairwise_iff_getElem.mp hp (i.1 + 1) j.1 hm j.2 (by omega)
  rcases h1 with hlt1 | ⟨heq1, hblt1⟩
  · rcases h2' with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (hlt1.trans hlt2)
    · exact Or.inl (by rw [← heq2]; exact hlt1)
  · rcases h2' with hlt2 | ⟨heq2, hblt2⟩
    · exact Or.inl (by rw [heq1]; exact hlt2)
    · exact Or.inr ⟨heq1.trans heq2, by omega⟩

/-! ### Part 3: Bundled Environment `ClassDelayedEnv` & Factored Proofs -/

private lemma extHatFiltration_mem_atom {Ω : Type} [Fintype Ω] {T : ℕ}
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω) (τ : Ω → ℝ) (eFn : Fin T → ℕ)
    {R : Type} [Fintype R] (obs : Fin T → Ω → R)
    (href : ∀ (i : Fin T) (h : i.1 + 1 < T) (ω u : Ω),
      obs ⟨i.1 + 1, h⟩ u = obs ⟨i.1 + 1, h⟩ ω → obs i u = obs i ω)
    {t : Fin (T + 1)} (hlt : t.1 < T) {a b : Ω × NodeTuple eFn}
    (hab : b ∈ (extHatFiltration ρ hρ τ eFn obs href).atom t a) :
    obs ⟨t.1, hlt⟩ b.1 = obs ⟨t.1, hlt⟩ a.1 ∧ ∀ j : Fin T, j.1 ≤ t.1 → b.2 j = a.2 j := by
  unfold extHatFiltration at hab
  simp only [hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  exact ⟨hab.1, fun j hj => hab.2 ⟨j.1, by omega⟩⟩

private lemma extHatFiltration_mem_atom_last {Ω : Type} [Fintype Ω] {T : ℕ}
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω) (τ : Ω → ℝ) (eFn : Fin T → ℕ)
    {R : Type} [Fintype R] (obs : Fin T → Ω → R)
    (href : ∀ (i : Fin T) (h : i.1 + 1 < T) (ω u : Ω),
      obs ⟨i.1 + 1, h⟩ u = obs ⟨i.1 + 1, h⟩ ω → obs i u = obs i ω)
    {t : Fin (T + 1)} (hge : ¬ t.1 < T) {a b : Ω × NodeTuple eFn}
    (hab : b ∈ (extHatFiltration ρ hρ τ eFn obs href).atom t a) : b = a := by
  unfold extHatFiltration at hab
  simp only [hge, ↓reduceDIte, Finset.mem_singleton] at hab
  exact hab

private lemma fin_le_rec {T : ℕ} (f : Fin T → ℕ)
    (hstep : ∀ (i : Fin T) (h : i.1 + 1 < T), f i ≤ f ⟨i.1 + 1, h⟩)
    {a b : Fin T} (hab : a.1 ≤ b.1) : f a ≤ f b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  dsimp only at hab
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact (ih (by omega)).trans (hstep ⟨m, by omega⟩ hb)

private lemma gammaFn_le_of_le {d : ℕ} (L : DisclosureList d) {Ω : Type}
    {a b : Fin (L.len + 1)} (hab : a ≤ b) (x : Ω) (u : Fin d → ℝ) (hu : ∀ j, 1 ≤ u j) :
    (L.gammaFn b x).val u ≤ (L.gammaFn a x).val u := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  change a ≤ b at hab
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : m < L.len := by omega
    exact (L.gammaFn_dec ⟨m, hm'⟩ x u hu).trans (ih (by omega))

private noncomputable def mkDelayedF {Ω R : Type} [Fintype Ω]
    {d : ℕ} {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω) (L : DisclosureList d) (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) :
    FiniteFiltration (Ω × NodeTuple L.eFn) L.len :=
  extHatFiltration ρ hρ τ L.eFn (fun i ω => mask (L.stampFn i) ω)
    (fun i h ω u hm => hmask_ref (L.stampFn_mono i h) u ω hm)

private noncomputable def mkDelayedMu {Ω R : Type} [Fintype Ω]
    {d : ℕ} (ρ : Ω → ℝ) (L : DisclosureList d) (mask : ℕ → Ω → R)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) (ν₀ : Fin d × Bool → ℝ) :
    Fin (L.len + 1) → Ω × NodeTuple L.eFn → Fin d × Bool → ℝ := fun t x =>
  if h : t.1 < L.len then
    let i : Fin L.len := ⟨t.1, h⟩
    Feedback.posterior ν₀ z ρ
      (Feedback.likelihood (fun ω => mask (L.stampFn i) ω) (mask (L.stampFn i) x.1) τ (L.eFn i) (x.2 i))
  else Pi.single (z x.1) (1 : ℝ)

private lemma mkDelayedMart {Ω R : Type} [Fintype Ω]
    {d : ℕ} {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω) (L : DisclosureList d) (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) :
    IsLawMartingale (mkDelayedF hρ L mask hmask_ref τ) (mkDelayedMu ρ L mask τ z ν₀) :=
  Feedback.posterior_martingale hν₀ z hρ τ L.eFn L.eFn_mono
    (fun i ω => mask (L.stampFn i) ω)
    (fun i h ω u hm => hmask_ref (L.stampFn_mono i h) u ω hm)

private noncomputable def mkDisjointComparisons {Ω R : Type} [Fintype Ω]
    {d : ℕ} {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω) (L : DisclosureList d) (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {m_int : ℕ} (start stop : Fin m_int → Fin (L.len + 1))
    (hmono : Monotone start)
    (hle : ∀ i, start i ≤ stop i)
    (hdisj : ∀ i₁ i₂ : Fin m_int, i₁.1 < i₂.1 → (stop i₁).1 ≤ (start i₂).1) :
    Comparisons d where
  Ω := Ω × NodeTuple L.eFn
  finite := inferInstance
  T := L.len
  m := m_int
  F := mkDelayedF hρ L mask hmask_ref τ
  μ := mkDelayedMu ρ L mask τ z ν₀
  mart := mkDelayedMart hρ L mask hmask_ref τ z hν₀
  Γ := L.gammaFn
  known := fun _ _ _ _ => rfl
  decreasing := L.gammaFn_dec
  start := start
  mono := hmono
  stop := fun i _ => stop i
  stopping := fun _ _ _ _ _ => Iff.rfl
  ordered := fun i _ => hle i
  overlap := fun _ j => by
    have hemp : (Finset.univ.filter fun i : Fin m_int => i.1 < j.1 ∧ (start j).1 < (stop i).1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hgt⟩
      exact absurd (hdisj i j hlt) (not_le.mpr hgt)
    rw [hemp, Finset.card_empty]; decide

/-- Bundled filtration, index maps, `Delayed.Schedule`, and `C_delay` / `C_post` for a class-`l` list `nodes`. -/
private structure ClassDelayedEnv
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)) where
  L4 : DisclosureList d
  hL4_stages : L4.stages = nodes.flatMap PackedNode.delayedStages
  eIdxF : Fin nodes.length → Fin L4.len
  heIdxF_val : ∀ ni, (eIdxF ni).1 = nodeStageOff nodes ni
  pIdxF : (ni : Fin nodes.length) → Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1) → Fin L4.len
  hpIdxF_val : ∀ ni k, (pIdxF ni k).1 = nodeStageOff nodes ni + 1 + k.1
  xIdx : Fin nodes.length → Fin (L4.len + 1)
  hxIdx_val : ∀ ni, (xIdx ni).1 = nodeStageOff nodes ni + (nodes[ni.1]'ni.2).core.D.numBands
  heStage_get : ∀ ni, L4.stages[(eIdxF ni).1]'(eIdxF ni).2 = (nodes[ni.1]'ni.2).entryStage
  hpStage_get : ∀ ni k, L4.stages[(pIdxF ni k).1]'(pIdxF ni k).2 = (nodes[ni.1]'ni.2).bdryStage k
  hxStage_dyadic : ∀ ni jStar, (nodes[ni.1]'ni.2).inp.h_star = .dyadic jStar →
    ∃ hlt : (xIdx ni).1 < L4.len, L4.stages[(xIdx ni).1]'hlt = (nodes[ni.1]'ni.2).exitStageDyadic jStar
  hxStage_zero : ∀ ni, (nodes[ni.1]'ni.2).inp.h_star = .zero → xIdx ni = Fin.last L4.len
  hx_lt_next_e : ∀ ni₁ ni₂ : Fin nodes.length, ni₁.1 < ni₂.1 → (xIdx ni₁).1 < (eIdxF ni₂).1
  s4 : Delayed.Schedule (mkDelayedF hρ L4
    (fun k ω => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1)) (allDelayedItems nodes).length
  hstart4 : ∀ i : Fin (allDelayedItems nodes).length,
    s4.start i =
      let it := (allDelayedItems nodes)[i.1]'i.2
      if h2 : 2 ≤ it.β.1 then (pIdxF it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩).castSucc else (eIdxF it.ni).castSucc
  htest4 : ∀ i : Fin (allDelayedItems nodes).length,
    s4.test i = (pIdxF ((allDelayedItems nodes)[i.1]'i.2).ni ((allDelayedItems nodes)[i.1]'i.2).β).castSucc
  hlive4 : ∀ i t x, s4.live i t x ↔
    let it := (allDelayedItems nodes)[i.1]'i.2
    let v := nodes[it.ni.1]'it.ni.2
    ∃ k : Fin (v.core.D.numBands - 1),
      t = (pIdxF it.ni k).castSucc ∧ it.β.1 ≤ k.1 ∧
      v.core.bandBdryEffExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ =
        v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ ∧
      (∃ j ∈ v.core.bandCols ⟨it.β.1, by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega⟩,
        circDist ((v.fe.emb.extract x.1.2.1).marks j) (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn x.1 x.2 t) ≤
          2 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ : ℤ))) ∧
      (∀ (b₁ b₂ : Fin v.core.D.numBands), b₁.1 ≤ k.1 → b₂.1 ≤ k.1 → b₁ ≠ b₂ →
        ∀ j₁ ∈ v.core.bandCols b₁, ∀ j₂ ∈ v.core.bandCols b₂,
          4 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ : ℤ)) <
            circDist ((v.fe.emb.extract x.1.2.1).marks j₁) ((v.fe.emb.extract x.1.2.1).marks j₂))
  hstop_le_x : ∀ i x, s4.stop i x ≤ xIdx ((allDelayedItems nodes)[i.1]'i.2).ni

private noncomputable def mkClassDelayedEnv
    {ρ : Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀))
    (hnodes_pair : nodes.Pairwise fun v₁ v₂ =>
      IntervalPrecedes v₁.fe.outStamp v₁.outScale (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K)
        v₂.fe.inStamp v₂.fe.inExp (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H)) :
    ClassDelayedEnv hρ nodes := by
  let ΩT := Feedback.Test d rootInp.n_v
    (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
    (NodeReply A (.mk rootCore rootChildren)) A
  let L4 := buildClassDelayedList nodes hnodes_pair
  have hL4_len : L4.len = (nodes.flatMap PackedNode.delayedStages).length := rfl
  let F4 := mkDelayedF hρ L4
    (fun k (ω : ΩT) => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1)
  let eIdxF : Fin nodes.length → Fin L4.len := fun ni =>
    ⟨nodeStageOff nodes ni, by
      have hb := nodeStageOff_bounds nodes ni
      have hlen := (nodes[ni.1]'ni.2).delayedStages_length
      have hp := (nodes[ni.1]'ni.2).core.hnumBands_pos
      cases hst : (nodes[ni.1]'ni.2).inp.h_star <;> simp only [hst] at hlen <;> rw [hL4_len] <;> omega⟩
  let pIdxF : (ni : Fin nodes.length) → Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1) → Fin L4.len := fun ni k =>
    ⟨nodeStageOff nodes ni + 1 + k.1, by
      have hb := nodeStageOff_bounds nodes ni
      have hlen := (nodes[ni.1]'ni.2).delayedStages_length
      have hp := (nodes[ni.1]'ni.2).core.hnumBands_pos
      have hk2 := k.2
      cases hst : (nodes[ni.1]'ni.2).inp.h_star <;> simp only [hst] at hlen <;> rw [hL4_len] <;> omega⟩
  let xIdx : Fin nodes.length → Fin (L4.len + 1) := fun ni =>
    ⟨nodeStageOff nodes ni + (nodes[ni.1]'ni.2).core.D.numBands, by
      have hb := nodeStageOff_bounds nodes ni
      have hlen := (nodes[ni.1]'ni.2).delayedStages_length
      cases hst : (nodes[ni.1]'ni.2).inp.h_star <;> simp only [hst] at hlen <;> rw [hL4_len] <;> omega⟩
  have heStage_get : ∀ ni : Fin nodes.length, L4.stages[(eIdxF ni).1]'(eIdxF ni).2 = (nodes[ni.1]'ni.2).entryStage := fun ni => by
    have h0 : 0 < (nodes[ni.1]'ni.2).delayedStages.length := by
      have hlen := (nodes[ni.1]'ni.2).delayedStages_length
      have hp := (nodes[ni.1]'ni.2).core.hnumBands_pos
      cases hst : (nodes[ni.1]'ni.2).inp.h_star <;> simp only [hst] at hlen <;> omega
    have h1 := nodeStageOff_getElem nodes ni 0 h0
    have h2 : (nodes[ni.1]'ni.2).delayedStages[0]'h0 = (nodes[ni.1]'ni.2).entryStage := rfl
    have h1' : (nodes.flatMap PackedNode.delayedStages)[nodeStageOff nodes ni]'(by rw [← hL4_len]; exact (eIdxF ni).2) =
        (nodes[ni.1]'ni.2).delayedStages[0]'h0 := by simpa only [add_zero] using h1
    exact h1'.trans h2
  have hpStage_get : ∀ (ni : Fin nodes.length) (k : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)),
      L4.stages[(pIdxF ni k).1]'(pIdxF ni k).2 = (nodes[ni.1]'ni.2).bdryStage k := fun ni k => by
    have hk : k.1 + 1 < (nodes[ni.1]'ni.2).delayedStages.length := by
      have hlen := (nodes[ni.1]'ni.2).delayedStages_length
      have hp := (nodes[ni.1]'ni.2).core.hnumBands_pos
      have hk2 := k.2
      cases hst : (nodes[ni.1]'ni.2).inp.h_star <;> simp only [hst] at hlen <;> omega
    have h1 := nodeStageOff_getElem nodes ni (k.1 + 1) hk
    have hidx : nodeStageOff nodes ni + 1 + k.1 = nodeStageOff nodes ni + (k.1 + 1) := by omega
    have h2 : (nodes[ni.1]'ni.2).delayedStages[k.1 + 1]'hk = (nodes[ni.1]'ni.2).bdryStage k := by
      simp only [PackedNode.delayedStages, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp)]; simp
    have hcast : ∀ (a b : ℕ) (h : a = b) (ha : a < L4.stages.length) (hb : b < L4.stages.length),
        L4.stages[a]'ha = L4.stages[b]'hb := by rintro _ _ rfl _ _; rfl
    exact (hcast _ _ hidx _ _).trans (h1.trans h2)
  have hxStage_dyadic : ∀ (ni : Fin nodes.length) (jStar : ℕ),
      (nodes[ni.1]'ni.2).inp.h_star = .dyadic jStar →
      ∃ hlt : (xIdx ni).1 < L4.len, L4.stages[(xIdx ni).1]'hlt = (nodes[ni.1]'ni.2).exitStageDyadic jStar := fun ni jStar hst => by
    have hlen := (nodes[ni.1]'ni.2).delayedStages_length
    simp only [hst] at hlen
    have hb := nodeStageOff_bounds nodes ni
    have hlt : (xIdx ni).1 < L4.len := by dsimp only [xIdx]; rw [hL4_len]; omega
    refine ⟨hlt, ?_⟩
    have hnb : (nodes[ni.1]'ni.2).core.D.numBands < (nodes[ni.1]'ni.2).delayedStages.length := by omega
    have h1 := nodeStageOff_getElem nodes ni (nodes[ni.1]'ni.2).core.D.numBands hnb
    have h2 : (nodes[ni.1]'ni.2).delayedStages[(nodes[ni.1]'ni.2).core.D.numBands]'hnb =
        (nodes[ni.1]'ni.2).exitStageDyadic jStar := by
      have hp := (nodes[ni.1]'ni.2).core.hnumBands_pos
      unfold PackedNode.delayedStages
      have hnb' : (nodes[ni.1]'ni.2).core.D.numBands = ((nodes[ni.1]'ni.2).core.D.numBands - 1) + 1 := by omega
      have hcast : ∀ (a b : ℕ) (h : a = b) (ha : a < _) (hb : b < _),
          ((nodes[ni.1]'ni.2).entryStage :: ((List.finRange ((nodes[ni.1]'ni.2).core.D.numBands - 1)).map (nodes[ni.1]'ni.2).bdryStage ++
            match (nodes[ni.1]'ni.2).inp.h_star with | .zero => [] | .dyadic jStar => [(nodes[ni.1]'ni.2).exitStageDyadic jStar]))[a]'ha =
          ((nodes[ni.1]'ni.2).entryStage :: ((List.finRange ((nodes[ni.1]'ni.2).core.D.numBands - 1)).map (nodes[ni.1]'ni.2).bdryStage ++
            match (nodes[ni.1]'ni.2).inp.h_star with | .zero => [] | .dyadic jStar => [(nodes[ni.1]'ni.2).exitStageDyadic jStar]))[b]'hb := by
        rintro _ _ rfl _ _; rfl
      rw [hcast _ _ hnb' hnb (by simp [hst]), List.getElem_cons_succ, List.getElem_append_right (by simp)]
      simp [hst]
    exact h1.trans h2
  have hxStage_zero : ∀ ni : Fin nodes.length,
      (nodes[ni.1]'ni.2).inp.h_star = .zero → xIdx ni = Fin.last L4.len := fun ni hz =>
    Fin.ext (by dsimp only [xIdx, Fin.last]; rw [hL4_len]; exact (nodeStageOff_zero_is_last nodes hnodes_pair ni hz).2)
  have hx_lt_next_e : ∀ ni₁ ni₂ : Fin nodes.length, ni₁.1 < ni₂.1 → (xIdx ni₁).1 < (eIdxF ni₂).1 := fun ni₁ ni₂ hlt => by
    have hnotz : (nodes[ni₁.1]'ni₁.2).inp.h_star ≠ .zero := fun hz => by
      have := (nodeStageOff_zero_is_last nodes hnodes_pair ni₁ hz).1; omega
    have hlen := (nodes[ni₁.1]'ni₁.2).delayedStages_length
    have hlen_eq : (nodes[ni₁.1]'ni₁.2).delayedStages.length = (nodes[ni₁.1]'ni₁.2).core.D.numBands + 1 := by
      cases hst : (nodes[ni₁.1]'ni₁.2).inp.h_star with
      | zero => exact (hnotz hst).elim
      | dyadic _ => simpa only [hst] using hlen
    have hstep := nodeStageOff_step_le nodes hlt
    dsimp only [xIdx, eIdxF]; omega
  let items4 := allDelayedItems nodes
  let start4 : Fin items4.length → Fin (L4.len + 1) := fun i =>
    let it := items4[i.1]'i.2
    if h2 : 2 ≤ it.β.1 then (pIdxF it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩).castSucc else (eIdxF it.ni).castSucc
  let test4 : Fin items4.length → Fin (L4.len + 1) := fun i =>
    (pIdxF (items4[i.1]'i.2).ni (items4[i.1]'i.2).β).castSucc
  let live4 : Fin items4.length → Fin (L4.len + 1) → ΩT × NodeTuple L4.eFn → Prop := fun i t x =>
    let it := items4[i.1]'i.2
    let v := nodes[it.ni.1]'it.ni.2
    ∃ k : Fin (v.core.D.numBands - 1),
      t = (pIdxF it.ni k).castSucc ∧ it.β.1 ≤ k.1 ∧
      v.core.bandBdryEffExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ =
        v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ ∧
      (∃ j ∈ v.core.bandCols ⟨it.β.1, by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega⟩,
        circDist ((v.fe.emb.extract x.1.2.1).marks j) (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn x.1 x.2 t) ≤
          2 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ : ℤ))) ∧
      (∀ (b₁ b₂ : Fin v.core.D.numBands), b₁.1 ≤ k.1 → b₂.1 ≤ k.1 → b₁ ≠ b₂ →
        ∀ j₁ ∈ v.core.bandCols b₁, ∀ j₂ ∈ v.core.bandCols b₂,
          4 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v.core.hnumBands_pos; omega⟩ : ℤ)) <
            circDist ((v.fe.emb.extract x.1.2.1).marks j₁) ((v.fe.emb.extract x.1.2.1).marks j₂))
  let s4 : Delayed.Schedule F4 items4.length :=
    { start := start4
      test := test4
      mono := by
        intro i j hij
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have hpair := List.pairwise_iff_getElem.mp (allDelayedItems_pairwise nodes) i.1 j.1 i.2 j.2 hlt
          rcases hpair with hni | ⟨hni, hβ⟩
          · have h1 : (start4 i).1 ≤ (xIdx (items4[i.1]'i.2).ni).1 := by
              dsimp only [start4]
              split_ifs <;> simp only [Fin.val_castSucc] <;> dsimp only [pIdxF, eIdxF, xIdx] <;>
                have := (items4[i.1]'i.2).β.2 <;> omega
            have h2 : (eIdxF (items4[j.1]'j.2).ni).1 ≤ (start4 j).1 := by
              dsimp only [start4]
              split_ifs <;> simp only [Fin.val_castSucc] <;> dsimp only [pIdxF, eIdxF] <;> omega
            have h3 := hx_lt_next_e (items4[i.1]'i.2).ni (items4[j.1]'j.2).ni hni
            exact Fin.le_iff_val_le_val.mpr (by omega)
          · have hoff_eq : nodeStageOff nodes (items4[i.1]'i.2).ni = nodeStageOff nodes (items4[j.1]'j.2).ni :=
              congrArg (nodeStageOff nodes) hni
            have hβ' : (items4[i.1]'i.2).β.1 < (items4[j.1]'j.2).β.1 := hβ
            dsimp only [start4]; rw [Fin.le_iff_val_le_val]
            split_ifs <;> simp only [Fin.val_castSucc] <;> dsimp only [pIdxF, eIdxF] <;> omega
      le_test := fun i => by
        dsimp only [start4, test4]; rw [Fin.le_iff_val_le_val]
        split_ifs <;> simp only [Fin.val_castSucc] <;> dsimp only [pIdxF, eIdxF] <;> omega
      lag := fun i j h2 => by
        have hlag := allDelayedItems_lag nodes h2
        rcases hlag with hni | ⟨hni, hβ⟩
        · have h1 : (test4 i).1 ≤ (xIdx (items4[i.1]'i.2).ni).1 := by
            dsimp only [test4]; simp only [Fin.val_castSucc]
            dsimp only [pIdxF, xIdx]; have := (items4[i.1]'i.2).β.2; omega
          have h2' : (eIdxF (items4[j.1]'j.2).ni).1 ≤ (start4 j).1 := by
            dsimp only [start4]
            split_ifs <;> simp only [Fin.val_castSucc] <;> dsimp only [pIdxF, eIdxF] <;> omega
          have h3 := hx_lt_next_e (items4[i.1]'i.2).ni (items4[j.1]'j.2).ni hni
          exact Fin.le_iff_val_le_val.mpr (by omega)
        · have hoff_eq : nodeStageOff nodes (items4[i.1]'i.2).ni = nodeStageOff nodes (items4[j.1]'j.2).ni :=
            congrArg (nodeStageOff nodes) hni
          have hβ' : (items4[i.1]'i.2).β.1 + 2 ≤ (items4[j.1]'j.2).β.1 := hβ
          have hj2 : 2 ≤ (items4[j.1]'j.2).β.1 := by omega
          dsimp only [test4, start4]
          rw [dite_eq_left hj2, Fin.le_iff_val_le_val]
          simp only [Fin.val_castSucc]; dsimp only [pIdxF]; omega
      live := live4
      adapted := fun i t _ x₁ x₂ hm => by
        have htransfer : ∀ a b : ΩT × NodeTuple L4.eFn, b ∈ F4.atom t a → live4 i t a → live4 i t b := by
          intro a b hab ⟨k, ht_eq, hβk, heff, ⟨j, hj, hcd⟩, hsep⟩
          have hlt : t.1 < L4.len := by rw [ht_eq]; exact (pIdxF _ k).2
          have hmem_at_full := extHatFiltration_mem_atom hρ (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) L4.eFn
            (fun idx ω => NodeReply.mask hA 0 (L4.stampFn idx) ω.2.1)
            (fun idx h _ _ hm' => NodeReply.mask_refine hA (L4.stampFn_mono idx h) hm') hlt (by exact hab)
          have hmem_at : NodeReply.mask hA 0 (L4.stampFn ⟨t.1, hlt⟩) b.1.2.1 =
              NodeReply.mask hA 0 (L4.stampFn ⟨t.1, hlt⟩) a.1.2.1 ∧ b.2 ⟨t.1, hlt⟩ = a.2 ⟨t.1, hlt⟩ :=
            ⟨hmem_at_full.1, hmem_at_full.2 ⟨t.1, hlt⟩ le_rfl⟩
          let ni := (items4[i.1]'i.2).ni
          let v := nodes[ni.1]'ni.2
          have hk2 : k.1 < v.core.D.numBands - 1 := k.2
          have hpv : 0 < v.core.D.numBands := v.core.hnumBands_pos
          have hβi2 : (items4[i.1]'i.2).β.1 < v.core.D.numBands - 1 := (items4[i.1]'i.2).β.2
          have hst_eq : L4.stampFn ⟨t.1, hlt⟩ =
              SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨k.1 + 1, by omega⟩ := by
            have hfin : (⟨t.1, hlt⟩ : Fin L4.len) = pIdxF ni k :=
              Fin.ext (by have hv := congrArg Fin.val ht_eq; simpa only [Fin.val_castSucc] using hv)
            rw [hfin]; exact congrArg DisclosureStage.stamp (hpStage_get ni k)
          have hmarks_le : ∀ (b' : Fin v.core.D.numBands), b'.1 ≤ k.1 → ∀ j' ∈ v.core.bandCols b',
              (v.fe.emb.extract b.1.2.1).marks j' = (v.fe.emb.extract a.1.2.1).marks j' := fun b' hb' j' hj' => by
            have hafter_le : SteinitzNode.bandAfterStamp v.core v.children v.fe.emb.off b' ≤ L4.stampFn ⟨t.1, hlt⟩ := by
              rw [hst_eq, bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off b' (by omega)]
              exact bandStartStamp_mono v.core v.children v.fe.emb.off (show b'.1 + 1 ≤ k.1 + 1 by omega)
            exact marks_eq_on_band ((v.fe.mask_ge_after_imp b' hafter_le hmem_at.1).2.2.2) hj'
          have htime_eq : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn b.1 b.2 t =
              stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn a.1 a.2 t := by
            unfold stageTime; rw [dite_eq_left hlt, dite_eq_left hlt, hmem_at.2]
          refine ⟨k, ht_eq, hβk, heff,
            ⟨j, hj, by rw [hmarks_le ⟨(items4[i.1]'i.2).β.1, by omega⟩ hβk j hj, htime_eq]; exact hcd⟩, ?_⟩
          intro b₁ b₂ hb₁ hb₂ hne j₁ hj₁ j₂ hj₂
          rw [hmarks_le b₁ hb₁ j₁ hj₁, hmarks_le b₂ hb₂ j₂ hj₂]
          exact hsep b₁ b₂ hb₁ hb₂ hne j₁ hj₁ j₂ hj₂
        exact propext ⟨htransfer x₂ x₁ (by rw [F4.atom_eq t x₁ x₂ hm]; exact F4.atom_mem t x₁), htransfer x₁ x₂ hm⟩
      clear := fun i x ⟨k, ht, _⟩ => by
        have hv := congrArg Fin.val ht
        have hlt := (pIdxF (items4[i.1]'i.2).ni k).2
        simp only [Fin.val_last, Fin.val_castSucc] at hv; omega
      unique := fun i j t x _ _ ⟨k₁, ht₁, hβ₁, _, ⟨m₁, hm₁, hcd₁⟩, hsep₁⟩ ⟨k₂, ht₂, hβ₂, _, ⟨m₂, hm₂, hcd₂⟩, _⟩ => by
        have hni_eq : (items4[i.1]'i.2).ni = (items4[j.1]'j.2).ni := by
          by_contra hne
          have h12 : (items4[i.1]'i.2).ni.1 < (items4[j.1]'j.2).ni.1 ∨ (items4[j.1]'j.2).ni.1 < (items4[i.1]'i.2).ni.1 := by
            have : (items4[i.1]'i.2).ni.1 ≠ (items4[j.1]'j.2).ni.1 := fun h => hne (Fin.ext h); omega
          rcases h12 with hlt | hlt
          · have hx := hx_lt_next_e _ _ hlt
            have ht_eq := congrArg Fin.val (ht₁.symm.trans ht₂)
            simp only [Fin.val_castSucc] at ht_eq
            dsimp only [pIdxF, xIdx, eIdxF] at ht_eq hx; have := k₁.2; omega
          · have hx := hx_lt_next_e _ _ hlt
            have ht_eq := congrArg Fin.val (ht₂.symm.trans ht₁)
            simp only [Fin.val_castSucc] at ht_eq
            dsimp only [pIdxF, xIdx, eIdxF] at ht_eq hx; have := k₂.2; omega
        have hk_eq : k₁.1 = k₂.1 := by
          have ht_eq := congrArg Fin.val (ht₁.symm.trans ht₂)
          have hoff_eq := congrArg (nodeStageOff nodes) hni_eq
          simp only [Fin.val_castSucc] at ht_eq
          dsimp only [pIdxF] at ht_eq; omega
        have hβ_eq : (items4[i.1]'i.2).β.1 = (items4[j.1]'j.2).β.1 := by
          let ni := (items4[i.1]'i.2).ni
          let v := nodes[ni.1]'ni.2
          have hhelper : ∀ (nj : Fin nodes.length) (h : ni = nj)
              (βj : Fin ((nodes[nj.1]'nj.2).core.D.numBands - 1))
              (kj : Fin ((nodes[nj.1]'nj.2).core.D.numBands - 1)),
              βj.1 ≤ kj.1 → k₁.1 = kj.1 →
              (∃ mj : Fin (nodes[nj.1]'nj.2).inp.n_v,
                mj ∈ (nodes[nj.1]'nj.2).core.bandCols ⟨βj.1, by have := βj.2; have := (nodes[nj.1]'nj.2).core.hnumBands_pos; omega⟩ ∧
                circDist (((nodes[nj.1]'nj.2).fe.emb.extract x.1.2.1).marks mj)
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn x.1 x.2 t) ≤
                  2 * (2 : ℝ) ^ (-((nodes[nj.1]'nj.2).core.bandBdryRawExp ⟨kj.1, by have := kj.2; have := (nodes[nj.1]'nj.2).core.hnumBands_pos; omega⟩ : ℤ))) →
              (items4[i.1]'i.2).β.1 = βj.1 := by
            rintro _ rfl βj kj hβj hkj ⟨mj, hmj, hcdj⟩
            have hkj2 : kj.1 < v.core.D.numBands - 1 := kj.2
            have hk12 : k₁.1 < v.core.D.numBands - 1 := k₁.2
            have hβi2 : (items4[i.1]'i.2).β.1 < v.core.D.numBands - 1 := (items4[i.1]'i.2).β.2
            have hβj2 : βj.1 < v.core.D.numBands - 1 := βj.2
            have hpv : 0 < v.core.D.numBands := v.core.hnumBands_pos
            have hkfin : (⟨kj.1, by omega⟩ : Fin v.core.D.numBands) = ⟨k₁.1, by omega⟩ := Fin.ext hkj.symm
            rw [hkfin] at hcdj
            by_contra hne_β
            have hsep := hsep₁ ⟨(items4[i.1]'i.2).β.1, by omega⟩ ⟨βj.1, by omega⟩
              hβ₁ (show βj.1 ≤ k₁.1 by omega) (fun h => hne_β (by simpa using congrArg Fin.val h)) m₁ hm₁ mj hmj
            have htri := circDist_triangle
              ((v.fe.emb.extract x.1.2.1).marks m₁)
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn x.1 x.2 t)
              ((v.fe.emb.extract x.1.2.1).marks mj)
            rw [circDist_symm (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) L4.eFn x.1 x.2 t)] at htri
            linarith only [hsep, htri, hcd₁, hcdj]
          exact hhelper (items4[j.1]'j.2).ni hni_eq (items4[j.1]'j.2).β k₂ hβ₂ hk_eq ⟨m₂, hm₂, hcd₂⟩
        by_contra hne_ij
        have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by have : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h); omega
        rcases hlt_or with hlt | hlt
        · rcases List.pairwise_iff_getElem.mp (allDelayedItems_pairwise nodes) i.1 j.1 i.2 j.2 hlt with h1 | ⟨_, h2⟩
          · rw [hni_eq] at h1; exact lt_irrefl _ h1
          · change (items4[i.1]'i.2).β.1 < (items4[j.1]'j.2).β.1 at h2; omega
        · rcases List.pairwise_iff_getElem.mp (allDelayedItems_pairwise nodes) j.1 i.1 j.2 i.2 hlt with h1 | ⟨_, h2⟩
          · rw [hni_eq] at h1; exact lt_irrefl _ h1
          · change (items4[j.1]'j.2).β.1 < (items4[i.1]'i.2).β.1 at h2; omega }
  have hstop_le_x : ∀ i x, s4.stop i x ≤ xIdx (items4[i.1]'i.2).ni := fun i x => by
    refine (s4.stop_le_iff i x (xIdx (items4[i.1]'i.2).ni)).mpr ⟨xIdx (items4[i.1]'i.2).ni, le_rfl,
      Fin.le_iff_val_le_val.mpr (by dsimp only [s4, test4]; simp only [Fin.val_castSucc]; dsimp only [pIdxF, xIdx]; have := (items4[i.1]'i.2).β.2; omega), ?_⟩
    rintro ⟨k, ht, _⟩
    have hv := congrArg Fin.val ht
    simp only [Fin.val_castSucc] at hv
    dsimp only [xIdx, pIdxF] at hv; have := k.2; omega
  exact
    { L4 := L4
      hL4_stages := rfl
      eIdxF := eIdxF
      heIdxF_val := fun _ => rfl
      pIdxF := pIdxF
      hpIdxF_val := fun _ _ => rfl
      xIdx := xIdx
      hxIdx_val := fun _ => rfl
      heStage_get := heStage_get
      hpStage_get := hpStage_get
      hxStage_dyadic := hxStage_dyadic
      hxStage_zero := hxStage_zero
      hx_lt_next_e := hx_lt_next_e
      s4 := s4
      hstart4 := fun _ => rfl
      htest4 := fun _ => rfl
      hlive4 := fun _ _ _ => Iff.rfl
      hstop_le_x := hstop_le_x }

namespace ClassDelayedEnv

variable {ρ : Feedback.Test d rootInp.n_v
  (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
  (NodeReply A (.mk rootCore rootChildren)) A → ℝ}
variable {hρ : ρ ∈ ProbSimplex _}
variable {nodes : List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)}

private noncomputable abbrev F4 (env : ClassDelayedEnv hρ nodes) :=
  mkDelayedF hρ env.L4
    (fun k ω => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1)

private noncomputable abbrev μ4 (env : ClassDelayedEnv hρ nodes) :=
  mkDelayedMu ρ env.L4
    (fun k ω => NodeReply.mask hA 0 k ω.2.1)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀

private lemma hM4 (env : ClassDelayedEnv hρ nodes) : IsLawMartingale env.F4 env.μ4 :=
  mkDelayedMart hρ env.L4
    (fun k ω => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀

private noncomputable abbrev C_delay (env : ClassDelayedEnv hρ nodes) : Comparisons d :=
  Comparisons.delayed env.s4 env.hM4 env.L4.gammaFn (fun _ _ _ _ => rfl) env.L4.gammaFn_dec

private noncomputable abbrev C_post (env : ClassDelayedEnv hρ nodes) : Comparisons d :=
  mkDisjointComparisons hρ env.L4
    (fun k ω => NodeReply.mask hA 0 k ω.2.1)
    (fun hk _ _ hm => NodeReply.mask_refine hA hk hm)
    (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) hν₀
    (fun ni => (env.eIdxF ni).castSucc) env.xIdx
    (fun ni₁ ni₂ hle => by
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have h1 := env.hx_lt_next_e ni₁ ni₂ hlt
        have h2 : (env.eIdxF ni₁).1 ≤ (env.xIdx ni₁).1 := by rw [env.heIdxF_val, env.hxIdx_val]; omega
        exact Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; omega))
    (fun ni => Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; rw [env.heIdxF_val, env.hxIdx_val]; omega))
    (fun ni₁ ni₂ hlt => (env.hx_lt_next_e ni₁ ni₂ hlt).le)

private lemma exp_eIdx (env : ClassDelayedEnv hρ nodes) (ni : Fin nodes.length) :
    let v := nodes[ni.1]'ni.2
    let H0 := augSubspace v.inp.K (coordSubspace (bandSuppA v.core.D ⟨0, v.core.hnumBands_pos⟩))
    (∑ x, env.F4.p x * dualNormK v.core.Ehat H0 (lawMean (env.μ4 (env.eIdxF ni).castSucc x))) ≤
      (bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
  intro v H0
  have hPos0 : PosDefOnΛ v.core.Ehat H0 := by
    rw [v.core.hEhat_eq]
    exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)
  have hsub := extHat_expect_sublinear_eq_scaleLawExp ν₀ (fun ω => ω.2.2.2) hρ
    (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn env.L4.eFn_mono
    (fun i ω => NodeReply.mask hA 0 (env.L4.stampFn i) ω.2.1)
    (fun i h _ _ hm => NodeReply.mask_refine hA (env.L4.stampFn_mono i h) hm)
    (dualNormK_sublinear hPos0) (env.eIdxF ni).castSucc
  dsimp only at hsub
  dsimp only [F4, μ4, mkDelayedF, mkDelayedMu]
  change (∑ x, _ * (dualNormK_sublinear hPos0).toFun _) ≤ _
  rw [hsub]; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.eIdxF ni).2]
  have hst : env.L4.stampFn (env.eIdxF ni) = SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩ :=
    congrArg DisclosureStage.stamp (env.heStage_get ni)
  have hex : env.L4.eFn (env.eIdxF ni) = v.core.bandEntryEffExp ⟨0, v.core.hnumBands_pos⟩ :=
    congrArg DisclosureStage.exp (env.heStage_get ni)
  have hcast : ∀ (s1 s2 e1 e2 : ℕ), s1 = s2 → e1 = e2 →
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s1 ω.2.1) (.dyadic e1) (dualNormK_sublinear hPos0) =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s2 ω.2.1) (.dyadic e2) (dualNormK_sublinear hPos0) := by
    rintro _ _ _ _ rfl rfl; rfl
  rw [hcast _ _ _ _ hst hex]
  have hst_le : SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩ ≤ v.fe.outStamp := by
    have h1 := bandAfterStamp_le_end v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩
    unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
    have := v.fe.hoff_le_out; omega
  have hsc_le : (DyadicScale.dyadic (v.core.bandEntryEffExp ⟨0, v.core.hnumBands_pos⟩)).le v.inp.h_star := by
    cases hst' : v.inp.h_star with
    | zero => trivial
    | dyadic jStar => change effScaleExp v.inp.h_star _ ≤ jStar; rw [hst']; exact effScaleExp_le_dyadic
  have hT_nn : 0 ≤ bandT v.inp.q := by linarith [(bandT_dominates_constants v.inp.hq).1]
  exact (dualNormK_aug_scaleExp_le hρ v.fe (bandSuppA v.core.D ⟨0, v.core.hnumBands_pos⟩) hPos0 _ hst_le _ hsc_le).trans
    (mul_le_mul_of_nonneg_left (add_le_add (start_bandProjNorm_le_nodeB hρ v.fe ⟨0, v.core.hnumBands_pos⟩) le_rfl) (pow_nonneg hT_nn _))

private lemma exp_pIdx (env : ClassDelayedEnv hρ nodes) (ni : Fin nodes.length)
    (k : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)) :
    let v := nodes[ni.1]'ni.2
    let βk : Fin v.core.D.numBands := ⟨k.1, by have hk2 : k.1 < v.core.D.numBands - 1 := k.2; have := v.core.hnumBands_pos; omega⟩
    let Hgk := augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D βk))
    (∑ x, env.F4.p x * dualNormK v.core.Ehat Hgk (lawMean (env.μ4 (env.pIdxF ni k).castSucc x))) ≤
      (bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
  intro v βk Hgk
  have hPosGk : PosDefOnΛ v.core.Ehat Hgk := by
    rw [v.core.hEhat_eq]
    exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)
  have hsub := extHat_expect_sublinear_eq_scaleLawExp ν₀ (fun ω => ω.2.2.2) hρ
    (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn env.L4.eFn_mono
    (fun i ω => NodeReply.mask hA 0 (env.L4.stampFn i) ω.2.1)
    (fun i h _ _ hm => NodeReply.mask_refine hA (env.L4.stampFn_mono i h) hm)
    (dualNormK_sublinear hPosGk) (env.pIdxF ni k).castSucc
  dsimp only at hsub
  dsimp only [F4, μ4, mkDelayedF, mkDelayedMu]
  change (∑ x, _ * (dualNormK_sublinear hPosGk).toFun _) ≤ _
  rw [hsub]; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF ni k).2]
  have hk1 : βk.1 + 1 < v.core.D.numBands := by dsimp only [βk]; have hk2 : k.1 < v.core.D.numBands - 1 := k.2; have := v.core.hnumBands_pos; omega
  have hst : env.L4.stampFn (env.pIdxF ni k) = SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨βk.1 + 1, hk1⟩ :=
    congrArg DisclosureStage.stamp (env.hpStage_get ni k)
  have hex : env.L4.eFn (env.pIdxF ni k) = v.core.bandBdryEffExp βk :=
    congrArg DisclosureStage.exp (env.hpStage_get ni k)
  have hcast : ∀ (s1 s2 e1 e2 : ℕ), s1 = s2 → e1 = e2 →
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s1 ω.2.1) (.dyadic e1) (dualNormK_sublinear hPosGk) =
      scaleLawExp ρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
        (fun ω => NodeReply.mask hA 0 s2 ω.2.1) (.dyadic e2) (dualNormK_sublinear hPosGk) := by
    rintro _ _ _ _ rfl rfl; rfl
  rw [hcast _ _ _ _ hst hex]
  have hst_le : SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨βk.1 + 1, hk1⟩ ≤ v.fe.outStamp := by
    rw [← bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off βk hk1]
    exact (bandAfterStamp_le_end v.core v.children v.fe.emb.off βk).trans v.fe.hoff_le_out
  have hsc_le : (DyadicScale.dyadic (v.core.bandBdryEffExp βk)).le v.inp.h_star := by
    cases hst' : v.inp.h_star with
    | zero => trivial
    | dyadic jStar => change effScaleExp v.inp.h_star _ ≤ jStar; rw [hst']; exact effScaleExp_le_dyadic
  have hbdry := bdry_bandProjNorm_le_nodeB hρ v.fe βk
  dsimp only at hbdry; rw [dite_eq_left hk1, v.core.bandBdryScale_eq_dyadic βk hk1] at hbdry
  have hT_nn : 0 ≤ bandT v.inp.q := by linarith [(bandT_dominates_constants v.inp.hq).1]
  exact (dualNormK_aug_scaleExp_le hρ v.fe (bandSuppG v.core.D βk) hPosGk _ hst_le _ hsc_le).trans
    (mul_le_mul_of_nonneg_left (add_le_add hbdry le_rfl) (pow_nonneg hT_nn _))

private lemma exp_K_le_J (env : ClassDelayedEnv hρ nodes)
    (ni : Fin nodes.length) (t : Fin (env.L4.len + 1)) (ht : t ≤ env.xIdx ni) :
    let v := nodes[ni.1]'ni.2
    (∑ x, env.F4.p x *
      dualNormK v.core.Ehat (augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ))) (lawMean (env.μ4 t x))) ≤
      nodeJ ρ v.fe := by
  intro v
  have hbot_eq : ∀ z : Fin d → ℝ,
      dualNormK v.core.Ehat (augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ))) z =
      dualNormK v.inp.E v.inp.K z := fun z => by
    unfold dualNormK
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hsem, rfl⟩
      have hright0 : augRight w = 0 := (Submodule.mem_bot ℝ).mp hw.2
      have hw_eq : w = augJoin (augLeft w) 0 := by rw [← hright0, augJoin_augLeft_augRight]
      refine ⟨augLeft w, hw.1, ?_, ?_⟩
      · rw [hw_eq] at hsem
        have hq : extSeminorm v.core.Ehat (augJoin (augLeft w) 0) = extSeminorm v.inp.E (augLeft w) := by
          unfold extSeminorm; rw [v.core.hEhat_eq, augExtSpace_quad, augPhi_augJoin, augRight_augJoin,
            Matrix.mulVec_zero, map_zero, add_zero]; simp [l2NormSq]
        rwa [hq] at hsem
      · rw [hw_eq, v.core.output_preserved, augPhi_augJoin, Matrix.mulVec_zero, map_zero, add_zero, augLeft_augJoin]
    · rintro ⟨u, hu, hsem, rfl⟩
      refine ⟨augJoin u 0, augJoin_mem_augSubspace.mpr ⟨hu, Submodule.zero_mem _⟩, ?_, ?_⟩
      · have hq : extSeminorm v.core.Ehat (augJoin u 0) = extSeminorm v.inp.E u := by
          unfold extSeminorm; rw [v.core.hEhat_eq, augExtSpace_quad, augPhi_augJoin, augRight_augJoin,
            Matrix.mulVec_zero, map_zero, add_zero]; simp [l2NormSq]
        rwa [hq]
      · rw [v.core.output_preserved, augPhi_augJoin, Matrix.mulVec_zero, map_zero, add_zero]
  simp_rw [hbot_eq]
  have hsub := extHat_expect_sublinear_eq_scaleLawExp ν₀ (fun ω => ω.2.2.2) hρ
    (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn env.L4.eFn_mono
    (fun i ω => NodeReply.mask hA 0 (env.L4.stampFn i) ω.2.1)
    (fun i h _ _ hm => NodeReply.mask_refine hA (env.L4.stampFn_mono i h) hm)
    (dualNormK_sublinear v.inp.hPosDef) t
  dsimp only at hsub
  dsimp only [F4, μ4, mkDelayedF, mkDelayedMu]
  change (∑ x, _ * (dualNormK_sublinear v.inp.hPosDef).toFun _) ≤ _
  rw [hsub]
  split_ifs with hlt
  · have hst_le : env.L4.stampFn ⟨t.1, hlt⟩ ≤ v.fe.outStamp := by
      cases hst : v.inp.h_star with
      | zero =>
          have hxlast := env.hxStage_zero ni hst
          have hlen_eq : nodeStageOff nodes ni + v.core.D.numBands = env.L4.len := by
            have := congrArg Fin.val hxlast; rw [env.hxIdx_val] at this; exact this
          have hle_last := fin_le_rec env.L4.stampFn env.L4.stampFn_mono
            (a := ⟨t.1, hlt⟩) (b := ⟨env.L4.len - 1, by omega⟩) (by dsimp only; omega)
          have hlast_st : env.L4.stampFn ⟨env.L4.len - 1, by omega⟩ ≤ v.fe.outStamp := by
            by_cases hnb1 : v.core.D.numBands = 1
            · have hEq : (⟨env.L4.len - 1, by omega⟩ : Fin env.L4.len) = env.eIdxF ni :=
                Fin.ext (by dsimp only; rw [env.heIdxF_val]; omega)
              rw [hEq]; unfold DisclosureList.stampFn
              rw [congrArg DisclosureStage.stamp (env.heStage_get ni)]
              change SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩ ≤ v.fe.outStamp
              have h1 := bandAfterStamp_le_end v.core v.children v.fe.emb.off ⟨0, v.core.hnumBands_pos⟩
              unfold SteinitzNode.bandAfterStamp SteinitzNode.bandRepStamp at h1
              have := v.fe.hoff_le_out; omega
            · have hp := v.core.hnumBands_pos
              let kLast : Fin (v.core.D.numBands - 1) := ⟨v.core.D.numBands - 2, by omega⟩
              have hEq : (⟨env.L4.len - 1, by omega⟩ : Fin env.L4.len) = env.pIdxF ni kLast :=
                Fin.ext (by dsimp only; rw [env.hpIdxF_val]; dsimp only [kLast]; omega)
              rw [hEq]; unfold DisclosureList.stampFn
              rw [congrArg DisclosureStage.stamp (env.hpStage_get ni kLast)]
              change SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨v.core.D.numBands - 2 + 1, by omega⟩ ≤ v.fe.outStamp
              rw [← bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off ⟨v.core.D.numBands - 2, by omega⟩ (by dsimp only; omega)]
              exact (bandAfterStamp_le_end v.core v.children v.fe.emb.off ⟨v.core.D.numBands - 2, by omega⟩).trans v.fe.hoff_le_out
          exact hle_last.trans hlast_st
      | dyadic jStar =>
          obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic ni jStar hst
          exact (fin_le_rec env.L4.stampFn env.L4.stampFn_mono (a := ⟨t.1, hlt⟩) (b := ⟨(env.xIdx ni).1, hxlt⟩) ht).trans_eq
            (congrArg DisclosureStage.stamp hxget)
    have hsc_le : match DyadicScale.dyadic (env.L4.eFn ⟨t.1, hlt⟩), v.inp.h_star with
        | .dyadic e₁, .dyadic e₂ => e₁ ≤ e₂
        | .dyadic _, .zero => True
        | .zero, .zero => True
        | .zero, .dyadic _ => False := by
      cases hst : v.inp.h_star with
      | zero => trivial
      | dyadic jStar =>
          obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic ni jStar hst
          exact (fin_le_rec env.L4.eFn env.L4.eFn_mono (a := ⟨t.1, hlt⟩) (b := ⟨(env.xIdx ni).1, hxlt⟩) ht).trans_eq
            (congrArg DisclosureStage.exp hxget)
    exact scaleLawExp_mono_coarser hρ (fun ω => treeTime ω.2.1 ω.2.2.1) (fun ω => ω.2.2.2) ν₀
      (dualNormK_sublinear v.inp.hPosDef)
      (fun ω => NodeReply.mask hA 0 (env.L4.stampFn ⟨t.1, hlt⟩) ω.2.1)
      (fun ω => NodeReply.mask hA 0 v.fe.outStamp ω.2.1)
      (NodeReply.mask hA 0 (env.L4.stampFn ⟨t.1, hlt⟩))
      (fun ω => by rw [NodeReply.mask_mask, Nat.min_eq_left hst_le]) hsc_le
  · have hst0 : v.inp.h_star = .zero := by
      by_contra hne
      cases hst : v.inp.h_star with
      | zero => exact hne hst
      | dyadic jStar =>
          obtain ⟨hxlt, _⟩ := env.hxStage_dyadic ni jStar hst
          have : t.1 ≤ (env.xIdx ni).1 := ht; omega
    unfold nodeJ; rw [hst0]; exact le_rfl

private noncomputable def jumpVal (env : ClassDelayedEnv hρ nodes)
    (i : Fin (allDelayedItems nodes).length) : ℝ :=
  let it := (allDelayedItems nodes)[i.1]'i.2
  let v := nodes[it.ni.1]'it.ni.2
  let βF : Fin v.core.D.numBands := ⟨it.β.1, by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega⟩
  ∑ x, env.F4.p x *
    dotProduct (lawMean (env.μ4 (env.s4.stop i x) x))
      (v.core.Ehat.V.mulVec (augJoin 0
        (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i x)) -
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it.ni it.β).castSucc))))

private noncomputable def itemOf (ni : Fin nodes.length)
    (β : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)) : Fin (allDelayedItems nodes).length :=
  have hmem : (⟨ni, β⟩ : DelayedItem nodes) ∈ allDelayedItems nodes :=
    List.mem_flatMap.mpr ⟨ni, List.mem_finRange ni, List.mem_map.mpr ⟨β, List.mem_finRange β, rfl⟩⟩
  let h := List.mem_iff_getElem.mp hmem
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma itemOf_spec (ni : Fin nodes.length)
    (β : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)) :
    (allDelayedItems nodes)[(itemOf ni β).1]'(itemOf ni β).2 = ⟨ni, β⟩ := by
  unfold itemOf
  exact (Classical.choose_spec (List.mem_iff_getElem.mp
    (List.mem_flatMap.mpr ⟨ni, List.mem_finRange ni, List.mem_map.mpr ⟨β, List.mem_finRange β, rfl⟩⟩))).2

private noncomputable def postVal (env : ClassDelayedEnv hρ nodes) (ni : Fin nodes.length) : ℝ :=
  let v := nodes[ni.1]'ni.2
  ∑ x, env.F4.p x *
    dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
      (v.core.Ehat.V.mulVec (augJoin 0 (∑ β : Fin (v.core.D.numBands - 1),
        let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
        bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x)))))

/-- Per-item bound for `perClass l 4` (stopped `bandR` jump). -/
private lemma jump_item_bound (env : ClassDelayedEnv hρ nodes)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (l : ℕ) (hnodes_l : ∀ v ∈ nodes, v.core.l = l)
    (i : Fin (allDelayedItems nodes).length) :
    let it := (allDelayedItems nodes)[i.1]'i.2
    let v := nodes[it.ni.1]'it.ni.2
    |env.jumpVal i| ≤
      (3 * 10 ^ (30 : ℕ)) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (∑ x, env.F4.p x *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x)))) /
        Real.sqrt (d : ℝ) +
      (bandT v.inp.q) ^ (8 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
  classical
  intro it v
  let βF : Fin v.core.D.numBands := ⟨it.β.1, by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega⟩
  have hβ1 : βF.1 + 1 < v.core.D.numBands := by dsimp only [βF, v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega
  have hvl : v.core.l = l := hnodes_l v (List.getElem_mem it.ni.2)
  have hbudget := eq_classes_budget v.inp.hq v.inp.hqd v.core.hl_lo v.core.hl_hi
  rw [hvl] at hbudget
  let suppS : Finset (Fin v.core.data.k) :=
    if h2 : 2 ≤ it.β.1 then bandSuppG v.core.D ⟨it.β.1 - 2, by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega⟩
    else bandSuppA v.core.D ⟨0, v.core.hnumBands_pos⟩
  let H_s := augSubspace v.inp.K (coordSubspace suppS)
  have hPosS : PosDefOnΛ v.core.Ehat H_s := by
    rw [v.core.hEhat_eq]
    exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)
  have hPosBot : PosDefOnΛ v.core.Ehat (augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ))) := by
    rw [v.core.hEhat_eq]
    exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)
  have hHa_le_Hs : augSubspace v.inp.K (coordSubspace (bandSuppA v.core.D βF)) ≤ H_s := by
    refine augSubspace_mono le_rfl (coordSubspace_mono ?_)
    dsimp only [suppS]; split_ifs with h2
    · have hβ2 : (it.β.1 - 2) + 2 < v.core.D.numBands := by dsimp only [v]; have := it.β.2; have := (nodes[it.ni.1]'it.ni.2).core.hnumBands_pos; omega
      have hEq : (⟨(it.β.1 - 2) + 2, hβ2⟩ : Fin v.core.D.numBands) = βF := Fin.ext (by dsimp only [βF]; omega)
      rw [← hEq]; exact v.core.bandSuppA_add_two_subset_bandSuppG ⟨it.β.1 - 2, by omega⟩ hβ2
    · unfold bandSuppA bandCutSupp
      have hws := v.core.D.winStart_mono (β₁ := ⟨0, v.core.hnumBands_pos⟩) (β₂ := βF) (Nat.zero_le _)
      intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
  have hΓ_start : ∀ (x : _ × NodeTuple env.L4.eFn) (u : Fin d → ℝ), (∀ j, 1 ≤ u j) →
      (env.C_delay.Γ (env.C_delay.start i) x).val u = extGamma v.core.Ehat H_s u := fun x u _ => by
    change (env.L4.gammaFn (env.s4.start i) x).val u = extGamma v.core.Ehat H_s u
    rw [env.hstart4 i]
    dsimp only [H_s, suppS]
    split_ifs with h2
    · dsimp only [DisclosureList.gammaFn]; simp only [Fin.val_castSucc]
      rw [dite_eq_left (env.pIdxF it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩).2]
      change (env.L4.stages[(env.pIdxF it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩).1]'(env.pIdxF it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩).2).price.val u = _
      rw [env.hpStage_get it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩]; rfl
    · dsimp only [DisclosureList.gammaFn]; simp only [Fin.val_castSucc]
      rw [dite_eq_left (env.eIdxF it.ni).2]
      change (env.L4.stages[(env.eIdxF it.ni).1]'(env.eIdxF it.ni).2).price.val u = _
      rw [env.heStage_get it.ni]; rfl
  have hdom := bandT_dominates_constants v.inp.hq
  have hT_ge1 := hdom.1
  have hT_ge100 := hdom.2.1
  have hT_nn : 0 ≤ bandT v.inp.q := by linarith only [hT_ge1]
  have hBJ_nn := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
  have hpt : ∀ x,
      env.F4.p x * |dotProduct (lawMean (env.μ4 (env.s4.stop i x) x))
        (v.core.Ehat.V.mulVec (augJoin 0
          (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i x)) -
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it.ni it.β).castSucc))))| ≤
      env.F4.p x * (
        (3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) +
        150 * dualNormK v.core.Ehat H_s (lawMean (env.μ4 (env.s4.start i) x)) +
        153 * ((∑ k : Fin (v.core.D.numBands - 1),
            dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
              (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
          dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x))) +
        bandT v.inp.q * ((∑ k : Fin (v.core.D.numBands - 1),
            dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
          dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)))) := fun x => by
    by_cases hp0 : env.F4.p x = 0
    · rw [hp0, zero_mul, zero_mul]
    · have hpos : 0 < env.F4.p x := lt_of_le_of_ne (env.F4.hp_nn x) (Ne.symm hp0)
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have hρ_pos : 0 < ρ x.1 := by
        by_contra hle; push Not at hle
        have h0 : ρ x.1 = 0 := le_antisymm hle (hρ.1 x.1)
        have : env.F4.p x = 0 := by change ρ x.1 * hatChainProb _ _ _ _ = 0; rw [h0, zero_mul]
        exact hp0 this
      have hch_pos : 0 < hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (hatChainProb_nonneg ..)
        have : env.F4.p x = 0 := by change ρ x.1 * hatChainProb _ _ _ _ = 0; rw [h0, mul_zero]
        exact hp0 this
      have hge := (env.s4.at_stop i x).1
      rw [env.htest4 i] at hge
      rcases hge.eq_or_lt with heq | hlt
      · rw [← heq, sub_self, show augJoin (0 : Fin v.inp.m → ℝ) (0 : Fin v.core.data.k → ℝ) = 0 from by
          ext a; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) a,
          Matrix.mulVec_zero, dotProduct_zero, abs_zero]
        have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
        have hb_pos : 0 < classB l := by unfold classB; positivity
        have hΓ_ge : (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) ≤
            (env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) := by
          have hord := env.C_delay.ordered i x
          have hlam_p : IsProbVec (env.C_delay.μ (env.C_delay.start i) x) := env.hM4.prob (env.s4.start i) x
          have hu : ∀ j, 1 ≤ lawU (env.C_delay.μ (env.C_delay.start i) x) j := fun j => by
            unfold lawU lawUnsigned
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
          exact gammaFn_le_of_le env.L4 hord x _ hu
        have hent_nn : 0 ≤ priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x) :=
          priceEntropy_nonneg (env.hM4.prob (env.s4.start i) x) (env.hM4.prob (env.s4.stop i x) x)
        have h1 : 0 ≤ (3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
            ((classB l) ^ (-2 : ℤ) + classB l *
              (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
                (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
               priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) :=
          mul_nonneg (by positivity) (add_nonneg hcb_nn (mul_nonneg hb_pos.le (by linarith only [hΓ_ge, hent_nn])))
        have h2 := dualNormK_nonneg hPosS (lawMean (env.μ4 (env.s4.start i) x))
        have h3 : 0 ≤ (∑ k : Fin (v.core.D.numBands - 1),
            dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
              (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
          dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)) :=
          add_nonneg (Finset.sum_nonneg fun k _ => dualNormK_nonneg (by
            rw [v.core.hEhat_eq]
            exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)) _)
            (dualNormK_nonneg hPosBot _)
        have h4 : 0 ≤ (∑ k : Fin (v.core.D.numBands - 1),
            dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
          dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => dualNormK_nonneg hPosBot _) (dualNormK_nonneg hPosBot _)
        nlinarith only [h1, h2, h3, h4, hT_nn]
      · have hlive_β := (env.hlive4 i _ x).mp (env.s4.before_stop le_rfl (by rw [env.htest4 i]; exact hlt))
        obtain ⟨k0, hk0_eq, _, heff0, _, _⟩ := hlive_β
        have hk0_val : k0.1 = it.β.1 := by
          have hv := congrArg Fin.val hk0_eq
          rw [env.htest4 i] at hv
          simp only [Fin.val_castSucc, env.hpIdxF_val] at hv
          change nodeStageOff nodes it.ni + 1 + it.β.1 = nodeStageOff nodes it.ni + 1 + k0.1 at hv
          omega
        have heff_β : v.core.bandBdryEffExp βF = v.core.bandBdryRawExp βF := by
          have hk02 : k0.1 < v.core.D.numBands - 1 := k0.2
          have hf : (⟨k0.1, by have := v.core.hnumBands_pos; omega⟩ : Fin v.core.D.numBands) = βF :=
            Fin.ext hk0_val
          rwa [hf] at heff0
        have hchain := (hatChainProb_pos_circDist_le env.L4.eFn_mono hch_pos).1 (env.pIdxF it.ni it.β) (env.s4.stop i x)
          (Fin.lt_def.mp hlt)
        have he_p : env.L4.eFn (env.pIdxF it.ni it.β) = v.core.bandBdryRawExp βF := by
          unfold DisclosureList.eFn
          rw [congrArg DisclosureStage.exp (env.hpStage_get it.ni it.β)]; exact heff_β
        rw [he_p] at hchain
        have ht_p01 : 0 ≤ stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it.ni it.β).castSucc ∧
            stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it.ni it.β).castSucc ≤ 1 := by
          unfold stageTime; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF it.ni it.β).2]
          exact ⟨by unfold dyadicNode; positivity,
            by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le⟩
        have ht_s01 : 0 ≤ stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i x) ∧
            stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i x) ≤ 1 := by
          unfold stageTime; split_ifs with hlt'
          · exact ⟨by unfold dyadicNode; positivity,
              by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le⟩
          · exact hτ01 x.1 hρ_pos
        obtain ⟨σ_pl, hσ_pl, hplay⟩ := exists_consistent_sigma hs hρ_pos
        have hcert := (v.fe.emb.hcert σ_pl hσ_pl x.1.1).1 βF
        rw [hplay] at hcert
        obtain ⟨u_good, u_K, hsplit, hug_mem, hug_norm, huK_mem, huK_sem⟩ :=
          (bandR_diff_decomp le_rfl hβ1 hcert ht_p01.1 ht_p01.2 ht_s01.1 ht_s01.2 hchain).2
        have hσ_le_x := env.hstop_le_x i x
        have hH_end : ∃ (H_end : Submodule ℝ (Fin (v.inp.m + v.core.data.k) → ℝ)),
            H_end ≤ H_s ∧
            (∀ u, (∀ j, 1 ≤ u j) → (env.C_delay.Γ (env.C_delay.stop i x) x).val u = extGamma v.core.Ehat H_end u) ∧
            dualNormK v.core.Ehat H_end (lawMean (env.μ4 (env.s4.stop i x) x)) ≤
              (∑ k : Fin (v.core.D.numBands - 1),
                dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
                  (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
              dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)) ∧
            dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.s4.stop i x) x)) ≤
              (∑ k : Fin (v.core.D.numBands - 1),
                dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
              dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)) := by
          rcases hσ_le_x.eq_or_lt with hEqX | hLtX
          · refine ⟨augSubspace v.inp.K ⊥, (augSubspace_mono le_rfl bot_le).trans hHa_le_Hs, ?_, ?_, ?_⟩
            · intro u hu
              change (env.L4.gammaFn (env.s4.stop i x) x).val u = _
              rw [hEqX]
              cases hst : v.inp.h_star with
              | zero =>
                  rw [env.hxStage_zero it.ni hst]
                  dsimp only [DisclosureList.gammaFn]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
                  have hKbot := (v.fe.hzero_right hst).2
                  have hbot : augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ)) = ⊥ := by
                    rw [hKbot]; ext w; simp only [augSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
                      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot]
                    exact ⟨fun ⟨hL, hR⟩ => by rw [← augJoin_augLeft_augRight w, hL, hR]; ext a; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) a,
                      fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
                  rw [hbot, extGamma_bot_eq_zero hd v.core.Ehat hu]; rfl
              | dyadic jStar =>
                  obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic it.ni jStar hst
                  dsimp only [DisclosureList.gammaFn]; rw [dite_eq_left hxlt, hxget]
                  exact (PriceFunc.ofExtSpace_aug_bot_eq hd v.core hu).symm
            · rw [hEqX]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => dualNormK_nonneg (by
                rw [v.core.hEhat_eq]
                exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)) _)
            · rw [hEqX]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => dualNormK_nonneg hPosBot _)
          · let kStop : Fin (v.core.D.numBands - 1) :=
              ⟨(env.s4.stop i x).1 - nodeStageOff nodes it.ni - 1, by
                have h1 : (env.pIdxF it.ni it.β).1 < (env.s4.stop i x).1 := hlt
                have h2 : (env.s4.stop i x).1 < (env.xIdx it.ni).1 := hLtX
                rw [env.hpIdxF_val] at h1; rw [env.hxIdx_val] at h2
                change (env.s4.stop i x).1 < nodeStageOff nodes it.ni + v.core.D.numBands at h2
                have := v.core.hnumBands_pos; omega⟩
            have hEqP : env.s4.stop i x = (env.pIdxF it.ni kStop).castSucc := Fin.ext (by
              simp only [Fin.val_castSucc, env.hpIdxF_val, kStop]
              have h1 : (env.pIdxF it.ni it.β).1 < (env.s4.stop i x).1 := hlt
              rw [env.hpIdxF_val] at h1; omega)
            have hkStop_ge : it.β.1 ≤ kStop.1 := by
              have h1 : (env.pIdxF it.ni it.β).1 < (env.s4.stop i x).1 := hlt
              rw [env.hpIdxF_val] at h1; dsimp only [kStop]; omega
            let Hgk := augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨kStop.1, by have := v.core.hnumBands_pos; omega⟩))
            have hHgk_le_Hs : Hgk ≤ H_s :=
              (augSubspace_mono le_rfl (coordSubspace_mono (by
                have h1 := v.core.bandSuppG_anti (β₁ := βF) (β₂ := ⟨kStop.1, by have := v.core.hnumBands_pos; omega⟩) hkStop_ge
                have h2 := bandSupp_inclusions v.inp.hq v.core.D βF
                exact h1.trans (h2.1.trans (h2.2.1.trans h2.2.2.1))))).trans hHa_le_Hs
            refine ⟨Hgk, hHgk_le_Hs, ?_, ?_, ?_⟩
            · intro u _
              change (env.L4.gammaFn (env.s4.stop i x) x).val u = _
              rw [hEqP]; dsimp only [DisclosureList.gammaFn]
              simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF it.ni kStop).2]
              change (env.L4.stages[(env.pIdxF it.ni kStop).1]'(env.pIdxF it.ni kStop).2).price.val u = _
              rw [env.hpStage_get it.ni kStop]; rfl
            · rw [hEqP]
              exact (Finset.single_le_sum (f := fun k : Fin (v.core.D.numBands - 1) =>
                dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
                  (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x)))
                (fun k _ => dualNormK_nonneg (by
                  rw [v.core.hEhat_eq]
                  exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)) _)
                (Finset.mem_univ kStop)).trans (le_add_of_nonneg_right (dualNormK_nonneg hPosBot _))
            · rw [hEqP]
              exact (Finset.single_le_sum (f := fun k : Fin (v.core.D.numBands - 1) =>
                dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x)))
                (fun _ _ => dualNormK_nonneg hPosBot _) (Finset.mem_univ kStop)).trans
                (le_add_of_nonneg_right (dualNormK_nonneg hPosBot _))
        obtain ⟨H_end, hHend_le, hΓ_end, hdEnd_le, hdBot_le⟩ := hH_end
        have hlam_p := env.hM4.prob (env.s4.start i) x
        have hμ_p := env.hM4.prob (env.s4.stop i x) x
        have hproj := eq_projection_single hd v.core.Ehat hHend_le hPosS hbudget.2.1.1 hbudget.2.1.2
          hlam_p hμ_p (hHa_le_Hs hug_mem) (by norm_num : (0 : ℝ) ≤ 3) hug_norm
        have hu : ∀ j, 1 ≤ lawU (env.μ4 (env.s4.start i) x) j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
        have hcost : costIb v.core.Ehat (classB l) H_s H_end (env.μ4 (env.s4.start i) x) (env.μ4 (env.s4.stop i x) x) =
            (classB l) ^ (-2 : ℤ) + classB l *
              (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
                (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
               priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x)) := by
          unfold costIb; rw [← hΓ_start x _ hu, ← hΓ_end _ hu]; rfl
        rw [hcost] at hproj
        have hK_bd : |dotProduct (lawMean (env.μ4 (env.s4.stop i x) x)) (v.core.Ehat.V.mulVec u_K)| ≤
            bandT v.inp.q * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.s4.stop i x) x)) :=
          (abs_dotProduct_le_dualNormK hPosBot _ huK_mem).trans
            (mul_le_mul_of_nonneg_right huK_sem (dualNormK_nonneg hPosBot _))
        rw [hsplit, Matrix.mulVec_add, dotProduct_add]
        have htri := abs_add_le (dotProduct (lawMean (env.μ4 (env.s4.stop i x) x)) (v.core.Ehat.V.mulVec u_good))
          (dotProduct (lawMean (env.μ4 (env.s4.stop i x) x)) (v.core.Ehat.V.mulVec u_K))
        have h1 := mul_le_mul_of_nonneg_left hdEnd_le (by norm_num : (0 : ℝ) ≤ 153)
        have h2 := mul_le_mul_of_nonneg_left hdBot_le hT_nn
        have hrew : (10 : ℝ) ^ (30 : ℕ) * 3 * ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) / Real.sqrt (d : ℝ) =
          (3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) := by ring
        have hproj' : |dotProduct (lawMean (env.μ4 (env.s4.stop i x) x)) (v.core.Ehat.V.mulVec u_good)| ≤
            (3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * ((classB l) ^ (-2 : ℤ) + classB l *
              (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
                (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
               priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) +
            150 * dualNormK v.core.Ehat H_s (lawMean (env.μ4 (env.s4.start i) x)) +
            153 * dualNormK v.core.Ehat H_end (lawMean (env.μ4 (env.s4.stop i x) x)) := by
          linarith only [hproj, hrew]
        linarith only [htri, hproj', hK_bd, h1, h2]
  have hE_start : (∑ x, env.F4.p x * dualNormK v.core.Ehat H_s (lawMean (env.μ4 (env.s4.start i) x))) ≤
      (bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    rw [env.hstart4 i]; dsimp only [H_s, suppS]; split_ifs with h2
    · exact env.exp_pIdx it.ni ⟨it.β.1 - 2, by have := it.β.2; omega⟩
    · exact env.exp_eIdx it.ni
  have hE_sumG : (∑ x, env.F4.p x *
      ((∑ k : Fin (v.core.D.numBands - 1),
          dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
            (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)))) ≤
      ((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin (v.core.D.numBands - 1), ∑ x, env.F4.p x *
        dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
          (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) ≤
        ((v.core.D.numBands - 1 : ℕ) : ℝ) * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) := by
      calc _ ≤ ∑ _k : Fin (v.core.D.numBands - 1), (bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) :=
            Finset.sum_le_sum fun k _ => env.exp_pIdx it.ni k
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ x, env.F4.p x * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x))) ≤
        nodeB ρ v.fe + nodeJ ρ v.fe :=
      (env.exp_K_le_J it.ni (env.xIdx it.ni) le_rfl).trans (le_add_of_nonneg_left (nodeB_nonneg hρ v.fe))
    have hnb_le : ((v.core.D.numBands - 1 : ℕ) : ℝ) ≤ (v.core.D.numBands : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    have h1' := h1.trans (mul_le_mul_of_nonneg_right hnb_le (mul_nonneg (pow_nonneg hT_nn 3) hBJ_nn))
    linarith only [h1', h2]
  have hE_sumK : (∑ x, env.F4.p x *
      ((∑ k : Fin (v.core.D.numBands - 1),
          dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x)))) ≤
      (v.core.D.numBands : ℝ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin (v.core.D.numBands - 1), ∑ x, env.F4.p x *
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) ≤
        ((v.core.D.numBands - 1 : ℕ) : ℝ) * nodeJ ρ v.fe := by
      calc _ ≤ ∑ _k : Fin (v.core.D.numBands - 1), nodeJ ρ v.fe :=
            Finset.sum_le_sum fun k _ => env.exp_K_le_J it.ni (env.pIdxF it.ni k).castSucc
              (Fin.le_iff_val_le_val.mpr (by
                simp only [Fin.val_castSucc, env.hpIdxF_val, env.hxIdx_val]
                have hk2 : k.1 < (nodes[it.ni.1]'it.ni.2).core.D.numBands - 1 := k.2; omega))
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 := env.exp_K_le_J it.ni (env.xIdx it.ni) le_rfl
    have hsum_nb : ((v.core.D.numBands - 1 : ℕ) : ℝ) + 1 = (v.core.D.numBands : ℝ) := by
      have hp := v.core.hnumBands_pos; exact_mod_cast (by omega : v.core.D.numBands - 1 + 1 = v.core.D.numBands)
    have hsum_j : ((v.core.D.numBands - 1 : ℕ) : ℝ) * nodeJ ρ v.fe + nodeJ ρ v.fe =
        (v.core.D.numBands : ℝ) * nodeJ ρ v.fe := by rw [← hsum_nb]; ring
    have hJ_le : nodeJ ρ v.fe ≤ nodeB ρ v.fe + nodeJ ρ v.fe := le_add_of_nonneg_left (nodeB_nonneg hρ v.fe)
    have hmul := mul_le_mul_of_nonneg_left hJ_le (Nat.cast_nonneg (α := ℝ) v.core.D.numBands)
    linarith only [h1, h2, hsum_j, hmul]
  have hnb_le := v.core.numBands_le_bandT_sq
  have hproj_tot : 150 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
      153 * (((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
      bandT v.inp.q * ((v.core.D.numBands : ℝ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) ≤
      (bandT v.inp.q) ^ (8 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    have hc : 150 * (bandT v.inp.q) ^ (3 : ℕ) + 153 * ((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) +
        bandT v.inp.q * (v.core.D.numBands : ℝ) ≤ (bandT v.inp.q) ^ (8 : ℕ) := by
      have h1 : (v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) ≤ (bandT v.inp.q) ^ (5 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hnb_le (pow_nonneg hT_nn 3)
        linarith only [this, show (bandT v.inp.q) ^ (2 : ℕ) * (bandT v.inp.q) ^ (3 : ℕ) = (bandT v.inp.q) ^ (5 : ℕ) by ring]
      have h2 : bandT v.inp.q * (v.core.D.numBands : ℝ) ≤ (bandT v.inp.q) ^ (3 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hnb_le hT_nn
        linarith only [this, show bandT v.inp.q * (bandT v.inp.q) ^ (2 : ℕ) = (bandT v.inp.q) ^ (3 : ℕ) by ring]
      have h35 : (bandT v.inp.q) ^ (3 : ℕ) ≤ (bandT v.inp.q) ^ (5 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
      have h15 : (1 : ℝ) ≤ (bandT v.inp.q) ^ (5 : ℕ) := one_le_pow₀ hT_ge1
      have h457_le : (457 : ℝ) ≤ (bandT v.inp.q) ^ (3 : ℕ) := by
        have hsq : (10000 : ℝ) ≤ (bandT v.inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
        rw [pow_succ']; nlinarith only [hsq, hT_ge100]
      have h457 : 457 * (bandT v.inp.q) ^ (5 : ℕ) ≤ (bandT v.inp.q) ^ (8 : ℕ) := by
        have := mul_le_mul_of_nonneg_right h457_le (pow_nonneg hT_nn 5)
        linarith only [this, show (bandT v.inp.q) ^ (3 : ℕ) * (bandT v.inp.q) ^ (5 : ℕ) = (bandT v.inp.q) ^ (8 : ℕ) by ring]
      linarith only [h1, h2, h35, h15, h457]
    have hrew : 150 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
        153 * (((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
        bandT v.inp.q * ((v.core.D.numBands : ℝ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) =
        (150 * (bandT v.inp.q) ^ (3 : ℕ) + 153 * ((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) +
          bandT v.inp.q * (v.core.D.numBands : ℝ)) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hc hBJ_nn
  have habs_le : |env.jumpVal i| ≤
      ∑ x, env.F4.p x * |dotProduct (lawMean (env.μ4 (env.s4.stop i x) x))
        (v.core.Ehat.V.mulVec (augJoin 0
          (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i x)) -
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it.ni it.β).castSucc))))| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (env.F4.hp_nn x)])
  refine habs_le.trans ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
  have hsum4 : ∀ f1 f2 f3 f4 : _ → ℝ,
      (∑ x, env.F4.p x * (f1 x + f2 x + f3 x + f4 x)) =
      (∑ x, env.F4.p x * f1 x) + (∑ x, env.F4.p x * f2 x) + (∑ x, env.F4.p x * f3 x) + (∑ x, env.F4.p x * f4 x) :=
    fun f1 f2 f3 f4 => by simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum4]
  have hcost_sum : (∑ x, env.F4.p x *
      ((3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
            (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
           priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))))) =
      (3 * 10 ^ (30 : ℕ)) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (∑ x, env.F4.p x *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x)))) / Real.sqrt (d : ℝ) := by
    have hs1 : (∑ x, env.F4.p x *
        ((3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
              (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
             priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))))) =
        (∑ x, env.F4.p x * ((3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * (classB l) ^ (-2 : ℤ))) +
        (∑ x, env.F4.p x * ((3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          (classB l * (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
            (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
           priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hs1, ← Finset.sum_mul, env.F4.hp_sum, one_mul]
    have h2 : (∑ x, env.F4.p x * ((3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
        (classB l * (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
          (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
         priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))))) =
        (3 * 10 ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * (classB l * ∑ x, env.F4.p x *
          (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
            (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
           priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2]; ring
  have hmul_pull : ∀ (c : ℝ) (f : _ → ℝ),
      (∑ x, env.F4.p x * (c * f x)) = c * ∑ x, env.F4.p x * f x := fun c f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have ha : (∑ x, env.F4.p x * (150 * dualNormK v.core.Ehat H_s (lawMean (env.μ4 (env.s4.start i) x)))) ≤
      150 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) := by
    rw [hmul_pull]; exact mul_le_mul_of_nonneg_left hE_start (by norm_num)
  have hb : (∑ x, env.F4.p x * (153 * ((∑ k : Fin (v.core.D.numBands - 1),
        dualNormK v.core.Ehat (augSubspace v.inp.K (coordSubspace (bandSuppG v.core.D ⟨k.1, by have := v.core.hnumBands_pos; omega⟩)))
          (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x))))) ≤
      153 * (((v.core.D.numBands : ℝ) * (bandT v.inp.q) ^ (3 : ℕ) + 1) * (nodeB ρ v.fe + nodeJ ρ v.fe)) := by
    rw [hmul_pull]; exact mul_le_mul_of_nonneg_left hE_sumG (by norm_num)
  have hc : (∑ x, env.F4.p x * (bandT v.inp.q * ((∑ k : Fin (v.core.D.numBands - 1),
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.pIdxF it.ni k).castSucc x))) +
        dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx it.ni) x))))) ≤
      bandT v.inp.q * ((v.core.D.numBands : ℝ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) := by
    rw [hmul_pull]; exact mul_le_mul_of_nonneg_left hE_sumK hT_nn
  rw [hcost_sum]; linarith only [ha, hb, hc, hproj_tot]

/-- Per-node bound for `perClass l 5` (summed post-stop residuals). -/
private lemma post_node_bound (env : ClassDelayedEnv hρ nodes)
    (hs : (treeRule (core := rootCore) (children := rootChildren) hd A hA hAsub ν₀ hν₀).Consistent ρ)
    (hτ01 : ∀ ω, 0 < ρ ω → 0 ≤ treeTime ω.2.1 ω.2.2.1 ∧ treeTime ω.2.1 ω.2.2.1 ≤ 1)
    (l : ℕ) (hnodes_l : ∀ v ∈ nodes, v.core.l = l)
    (ni : Fin nodes.length) :
    let v := nodes[ni.1]'ni.2
    |env.postVal ni| ≤
      (10 : ℝ) ^ (30 : ℕ) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (∑ x, env.F4.p x *
            (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
              (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
             priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x)))) /
        Real.sqrt (d : ℝ) +
      (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
  classical
  intro v
  have hvl : v.core.l = l := hnodes_l v (List.getElem_mem ni.2)
  have hbudget := eq_classes_budget v.inp.hq v.inp.hqd v.core.hl_lo v.core.hl_hi
  rw [hvl] at hbudget
  let H0 := augSubspace v.inp.K (coordSubspace (bandSuppA v.core.D ⟨0, v.core.hnumBands_pos⟩))
  have hPos0 : PosDefOnΛ v.core.Ehat H0 := by
    rw [v.core.hEhat_eq]
    exact posDefOnΛ_aug v.inp.E v.inp.hPosDef _ v.core.S v.core.Ymat (bandAugWPen v.inp.q) (bandAugWPen_pos v.inp.hq)
  have hBot_le_H0 : augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ)) ≤ H0 :=
    augSubspace_mono le_rfl bot_le
  have hpt : ∀ x,
      env.F4.p x * |dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
        (v.core.Ehat.V.mulVec (augJoin 0 (∑ β : Fin (v.core.D.numBands - 1),
          let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x)))))| ≤
      env.F4.p x * (
        ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
              (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
             priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))) +
        50 * dualNormK v.core.Ehat H0 (lawMean (env.μ4 (env.eIdxF ni).castSucc x)) +
        51 * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx ni) x))) := fun x => by
    by_cases hp0 : env.F4.p x = 0
    · rw [hp0, zero_mul, zero_mul]
    · have hpos : 0 < env.F4.p x := lt_of_le_of_ne (env.F4.hp_nn x) (Ne.symm hp0)
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have hρ_pos : 0 < ρ x.1 := by
        by_contra hle; push Not at hle
        have h0 : ρ x.1 = 0 := le_antisymm hle (hρ.1 x.1)
        have : env.F4.p x = 0 := by change ρ x.1 * hatChainProb _ _ _ _ = 0; rw [h0, zero_mul]
        exact hp0 this
      have hch_pos : 0 < hatChainProb (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 := by
        by_contra hle; push Not at hle
        have h0 := le_antisymm hle (hatChainProb_nonneg ..)
        have : env.F4.p x = 0 := by change ρ x.1 * hatChainProb _ _ _ _ = 0; rw [h0, mul_zero]
        exact hp0 this
      let Svec : Fin (v.inp.m + v.core.data.k) → ℝ := augJoin 0 (∑ β : Fin (v.core.D.numBands - 1),
        let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
        bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x)))
      have hS_eq_sum : Svec = ∑ β : Fin (v.core.D.numBands - 1),
          let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
          augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))) := by
        ext a; refine Fin.addCases (fun _ => by simp [Svec, augJoin]) (fun _ => by simp [Svec, augJoin, Finset.sum_apply]) a
      have hS_mem : Svec ∈ H0 := by
        rw [hS_eq_sum]
        refine Submodule.sum_mem H0 fun β _ => ?_
        let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
        have hsubA : augSubspace v.inp.K (coordSubspace (bandSuppA v.core.D βF)) ≤ H0 := by
          refine augSubspace_mono le_rfl (coordSubspace_mono ?_)
          unfold bandSuppA bandCutSupp
          have hws := v.core.D.winStart_mono (β₁ := ⟨0, v.core.hnumBands_pos⟩) (β₂ := βF) (Nat.zero_le _)
          intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
        have hsub_eq : augJoin (0 : Fin v.inp.m → ℝ) (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))) =
          augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni))) -
          augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))) := by
          rw [← augJoin_sub_eq, sub_self]
        rw [hsub_eq]
        exact hsubA (Submodule.sub_mem _ (bandR_mem_bandHa hAsub _ _ _ βF _) (bandR_mem_bandHa hAsub _ _ _ βF _))
      have hS_norm : extStarNorm v.core.Ehat Svec ≤ 1 := by
        rw [hS_eq_sum]
        refine (extStarNorm_sum_le v.core.Ehat Finset.univ _).trans ?_
        have hterm : ∀ β : Fin (v.core.D.numBands - 1),
            let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
            extStarNorm v.core.Ehat (augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
              bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x)))) ≤
            1 / (2 * (bandT v.inp.q) ^ (2 : ℕ)) := fun β => by
          intro βF
          let i4 := itemOf ni β
          have hit_eq := itemOf_spec ni β
          have hσ_le : env.s4.stop i4 x ≤ env.xIdx ni := by
            have h := env.hstop_le_x i4 x; rwa [hit_eq] at h
          have hσ_ge : (env.pIdxF ni β).castSucc ≤ env.s4.stop i4 x := by
            have h := (env.s4.at_stop i4 x).1; rw [env.htest4 i4, hit_eq] at h; exact h
          rcases hσ_le.eq_or_lt with hEqX | hLtX
          · rw [hEqX, sub_self, show augJoin (0 : Fin v.inp.m → ℝ) (0 : Fin v.core.data.k → ℝ) = 0 from by
              ext a; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) a,
              show extStarNorm v.core.Ehat 0 = 0 from by simpa using (extStarNorm_props v.core.Ehat).2.1 (0 : ℝ) 0]
            have := (bandT_dominates_constants v.inp.hq).1; positivity
          · let kStop : Fin (v.core.D.numBands - 1) :=
              ⟨(env.s4.stop i4 x).1 - nodeStageOff nodes ni - 1, by
                have h1 : (env.pIdxF ni β).1 ≤ (env.s4.stop i4 x).1 := hσ_ge
                have h2 : (env.s4.stop i4 x).1 < (env.xIdx ni).1 := hLtX
                rw [env.hpIdxF_val] at h1; rw [env.hxIdx_val] at h2
                dsimp only [v]; have := (nodes[ni.1]'ni.2).core.hnumBands_pos; omega⟩
            have hEqP : env.s4.stop i4 x = (env.pIdxF ni kStop).castSucc := Fin.ext (by
              simp only [Fin.val_castSucc, env.hpIdxF_val, kStop]
              have h1 : (env.pIdxF ni β).1 ≤ (env.s4.stop i4 x).1 := hσ_ge
              rw [env.hpIdxF_val] at h1; omega)
            have hk_ge : β.1 ≤ kStop.1 := by
              have h1 : (env.pIdxF ni β).1 ≤ (env.s4.stop i4 x).1 := hσ_ge
              rw [env.hpIdxF_val] at h1; dsimp only [kStop]; omega
            let kF : Fin v.core.D.numBands := ⟨kStop.1, by have := v.core.hnumBands_pos; omega⟩
            have hk1 : kF.1 + 1 < v.core.D.numBands := by dsimp only [kF]; have := v.core.hnumBands_pos; omega
            by_cases heff : v.core.bandBdryEffExp kF = v.core.bandBdryRawExp kF
            · have hnotlive := (env.s4.at_stop i4 x).2
              rw [hEqP] at hnotlive
              obtain ⟨σ_pl, hσ_pl, hplay⟩ := exists_consistent_sigma hs hρ_pos
              have hcert_all := (v.fe.emb.hcert σ_pl hσ_pl x.1.1).1
              have hsep_guard : ∀ (b₁ b₂ : Fin v.core.D.numBands), b₁.1 ≤ kStop.1 → b₂.1 ≤ kStop.1 → b₁ ≠ b₂ →
                  ∀ j₁ ∈ v.core.bandCols b₁, ∀ j₂ ∈ v.core.bandCols b₂,
                    4 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp kF : ℤ)) <
                      circDist ((v.fe.emb.extract x.1.2.1).marks j₁) ((v.fe.emb.extract x.1.2.1).marks j₂) := by
                intro b₁ b₂ hb₁ hb₂ hne j₁ hj₁ j₂ hj₂
                have hc1 := hcert_all b₁; rw [hplay] at hc1
                have hc2 := hcert_all b₂; rw [hplay] at hc2
                have hsp1 := (bandBdry_spacing_le_sep v.core hb₁ hk1).1
                have hsp2 := (bandBdry_spacing_le_sep v.core hb₂ hk1).1
                have h1_end := hc1.hmarks_end j₁ hj₁
                have h2_end := hc2.hmarks_end j₂ hj₂
                have hT_pos : 0 < bandT v.inp.q := by linarith [(bandT_dominates_constants v.inp.hq).1]
                have hpos1 : (0 : ℝ) < (bandT v.inp.q) ^ (-25 : ℝ) / ((v.core.bandCols b₁).card : ℝ) :=
                  div_pos (Real.rpow_pos_of_pos hT_pos _) (by exact_mod_cast v.core.bandCols_card_pos b₁)
                have hpos2 : (0 : ℝ) < (bandT v.inp.q) ^ (-25 : ℝ) / ((v.core.bandCols b₂).card : ℝ) :=
                  div_pos (Real.rpow_pos_of_pos hT_pos _) (by exact_mod_cast v.core.bandCols_card_pos b₂)
                have hm1_01 : 0 ≤ (v.fe.emb.extract x.1.2.1).marks j₁ ∧ (v.fe.emb.extract x.1.2.1).marks j₁ ≤ 1 :=
                  ⟨by linarith only [h1_end.1, hpos1], by linarith only [h1_end.2, hpos1]⟩
                have hm2_01 : 0 ≤ (v.fe.emb.extract x.1.2.1).marks j₂ ∧ (v.fe.emb.extract x.1.2.1).marks j₂ ≤ 1 :=
                  ⟨by linarith only [h2_end.1, hpos2], by linarith only [h2_end.2, hpos2]⟩
                rw [circDist_eq_min_on_Icc hm1_01.1 hm1_01.2 hm2_01.1 hm2_01.2]
                refine lt_min ?_ ?_
                · have hlt_or : b₁.1 < b₂.1 ∨ b₂.1 < b₁.1 := by have : b₁.1 ≠ b₂.1 := fun h => hne (Fin.ext h); omega
                  rcases hlt_or with hlt | hlt
                  · have hcr := hc2.hmarks_cross b₁ hlt j₂ hj₂ j₁ hj₁
                    rw [abs_sub_comm] at hcr; exact hsp2.trans_le hcr
                  · exact hsp1.trans_le (hc1.hmarks_cross b₂ hlt j₁ hj₁ j₂ hj₂)
                · have habs : |(v.fe.emb.extract x.1.2.1).marks j₁ - (v.fe.emb.extract x.1.2.1).marks j₂| ≤
                      1 - (bandT v.inp.q) ^ (-25 : ℝ) / ((v.core.bandCols b₁).card : ℝ) -
                        (bandT v.inp.q) ^ (-25 : ℝ) / ((v.core.bandCols b₂).card : ℝ) :=
                    abs_le.mpr ⟨by linarith only [h2_end.2, h1_end.1], by linarith only [h1_end.2, h2_end.1]⟩
                  linarith only [habs, hsp1, hpos2]
              have hno_mark : ∀ j ∈ v.core.bandCols βF,
                  2 * (2 : ℝ) ^ (-(v.core.bandBdryRawExp kF : ℤ)) <
                    circDist ((v.fe.emb.extract x.1.2.1).marks j)
                      (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni kStop).castSucc) := by
                intro j hj
                by_contra hle; push Not at hle
                apply hnotlive
                rw [env.hlive4 i4 _ x]
                have hmk : ∀ (it0 : DelayedItem nodes), it0 = ⟨ni, β⟩ →
                    let v0 := nodes[it0.ni.1]'it0.ni.2
                    ∃ k : Fin (v0.core.D.numBands - 1),
                      (env.pIdxF ni kStop).castSucc = (env.pIdxF it0.ni k).castSucc ∧ it0.β.1 ≤ k.1 ∧
                      v0.core.bandBdryEffExp ⟨k.1, by have := k.2; have := v0.core.hnumBands_pos; omega⟩ =
                        v0.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v0.core.hnumBands_pos; omega⟩ ∧
                      (∃ j' ∈ v0.core.bandCols ⟨it0.β.1, by have hβ0 : it0.β.1 < v0.core.D.numBands - 1 := it0.β.2; have := v0.core.hnumBands_pos; omega⟩,
                        circDist ((v0.fe.emb.extract x.1.2.1).marks j')
                          (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni kStop).castSucc) ≤
                          2 * (2 : ℝ) ^ (-(v0.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v0.core.hnumBands_pos; omega⟩ : ℤ))) ∧
                      (∀ (b₁ b₂ : Fin v0.core.D.numBands), b₁.1 ≤ k.1 → b₂.1 ≤ k.1 → b₁ ≠ b₂ →
                        ∀ j₁ ∈ v0.core.bandCols b₁, ∀ j₂ ∈ v0.core.bandCols b₂,
                          4 * (2 : ℝ) ^ (-(v0.core.bandBdryRawExp ⟨k.1, by have := k.2; have := v0.core.hnumBands_pos; omega⟩ : ℤ)) <
                            circDist ((v0.fe.emb.extract x.1.2.1).marks j₁) ((v0.fe.emb.extract x.1.2.1).marks j₂)) := by
                  rintro _ rfl; exact ⟨kStop, rfl, hk_ge, heff, ⟨j, hj, hle⟩, hsep_guard⟩
                exact hmk _ hit_eq
              have hchain := (hatChainProb_pos_circDist_le env.L4.eFn_mono hch_pos).1 (env.pIdxF ni kStop) (env.xIdx ni)
                (by rw [hEqP] at hLtX; exact Fin.lt_def.mp hLtX)
              have he_k : env.L4.eFn (env.pIdxF ni kStop) = v.core.bandBdryRawExp kF := by
                unfold DisclosureList.eFn
                rw [congrArg DisclosureStage.exp (env.hpStage_get ni kStop)]; exact heff
              rw [he_k] at hchain
              have ht_p01 : 0 ≤ stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni kStop).castSucc ∧
                  stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni kStop).castSucc ≤ 1 := by
                unfold stageTime; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF ni kStop).2]
                exact ⟨by unfold dyadicNode; positivity,
                  by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le⟩
              have ht_x01 : 0 ≤ stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni) ∧
                  stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni) ≤ 1 := by
                unfold stageTime; split_ifs with hlt'
                · exact ⟨by unfold dyadicNode; positivity,
                    by unfold dyadicNode; rw [div_le_one (by positivity)]; exact_mod_cast (x.2 _).2.le⟩
                · exact hτ01 x.1 hρ_pos
              have hcert_β := hcert_all βF; rw [hplay] at hcert_β
              rw [hEqP]
              exact (bandR_diff_decomp hk_ge hk1 hcert_β ht_p01.1 ht_p01.2 ht_x01.1 ht_x01.2 hchain).1 hno_mark
            · cases hst : v.inp.h_star with
              | zero => exfalso; apply heff; unfold NodeCore.bandBdryEffExp effScaleExp; rw [hst]
              | dyadic jStar =>
                  have heff_eq_jStar : v.core.bandBdryEffExp kF = jStar := by
                    unfold NodeCore.bandBdryEffExp effScaleExp at heff ⊢; rw [hst] at heff ⊢
                    rcases min_cases jStar (v.core.bandBdryRawExp kF) with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact h1
                    · exact (heff h1).elim
                  obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic ni jStar hst
                  have hsame := (hatChainProb_pos_circDist_le env.L4.eFn_mono hch_pos).2 (env.pIdxF ni kStop)
                    ⟨(env.xIdx ni).1, hxlt⟩ (by rw [env.hpIdxF_val, env.hxIdx_val]; have hk2 : kStop.1 < (nodes[ni.1]'ni.2).core.D.numBands - 1 := kStop.2; omega)
                    (by
                      have he1 : env.L4.eFn (env.pIdxF ni kStop) = v.core.bandBdryEffExp kF :=
                        congrArg DisclosureStage.exp (env.hpStage_get ni kStop)
                      have he2 : env.L4.eFn ⟨(env.xIdx ni).1, hxlt⟩ = jStar := congrArg DisclosureStage.exp hxget
                      rw [he1, he2]; exact heff_eq_jStar)
                  have hEqT : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i4 x) =
                      stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni) := by
                    rw [hEqP]; exact hsame
                  rw [hEqT, sub_self, show augJoin (0 : Fin v.inp.m → ℝ) (0 : Fin v.core.data.k → ℝ) = 0 from by
                    ext a; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) a,
                    show extStarNorm v.core.Ehat 0 = 0 from by simpa using (extStarNorm_props v.core.Ehat).2.1 (0 : ℝ) 0]
                  have := (bandT_dominates_constants v.inp.hq).1; positivity
        calc ∑ β : Fin (v.core.D.numBands - 1), _
            ≤ ∑ _β : Fin (v.core.D.numBands - 1), 1 / (2 * (bandT v.inp.q) ^ (2 : ℕ)) :=
              Finset.sum_le_sum fun β _ => hterm β
          _ = ((v.core.D.numBands - 1 : ℕ) : ℝ) / (2 * (bandT v.inp.q) ^ (2 : ℕ)) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ (v.core.D.numBands : ℝ) / (2 * (bandT v.inp.q) ^ (2 : ℕ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) (by have := (bandT_dominates_constants v.inp.hq).1; positivity)
          _ ≤ 1 := by
              have hT_ge1 := (bandT_dominates_constants v.inp.hq).1
              rw [div_le_one (by positivity)]
              linarith only [v.core.numBands_le_bandT_sq, show (0 : ℝ) ≤ (bandT v.inp.q) ^ (2 : ℕ) by positivity]
      have hlam_p := env.hM4.prob (env.eIdxF ni).castSucc x
      have hμ_p := env.hM4.prob (env.xIdx ni) x
      have hproj := eq_projection_single hd v.core.Ehat hBot_le_H0 hPos0 hbudget.2.1.1 hbudget.2.1.2
        hlam_p hμ_p hS_mem zero_le_one hS_norm
      have hu : ∀ j, 1 ≤ lawU (env.μ4 (env.eIdxF ni).castSucc x) j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
      have hΓ_s : ∀ u : Fin d → ℝ, (env.C_post.Γ (env.C_post.start ni) x).val u = extGamma v.core.Ehat H0 u := fun u => by
        change (env.L4.gammaFn (env.eIdxF ni).castSucc x).val u = _
        dsimp only [DisclosureList.gammaFn]; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.eIdxF ni).2]
        change (env.L4.stages[(env.eIdxF ni).1]'(env.eIdxF ni).2).price.val u = _
        rw [env.heStage_get ni]; rfl
      have hΓ_e : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
          (env.C_post.Γ (env.C_post.stop ni x) x).val u = extGamma v.core.Ehat (augSubspace v.inp.K ⊥) u := fun u hu' => by
        change (env.L4.gammaFn (env.xIdx ni) x).val u = _
        cases hst : v.inp.h_star with
        | zero =>
            rw [env.hxStage_zero ni hst]
            dsimp only [DisclosureList.gammaFn]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
            have hKbot := (v.fe.hzero_right hst).2
            have hbot : augSubspace v.inp.K (⊥ : Submodule ℝ (Fin v.core.data.k → ℝ)) = ⊥ := by
              rw [hKbot]; ext w; simp only [augSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
                AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot]
              exact ⟨fun ⟨hL, hR⟩ => by rw [← augJoin_augLeft_augRight w, hL, hR]; ext a; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) a,
                fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
            rw [hbot, extGamma_bot_eq_zero hd v.core.Ehat hu']; rfl
        | dyadic jStar =>
            obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic ni jStar hst
            dsimp only [DisclosureList.gammaFn]; rw [dite_eq_left hxlt, hxget]
            exact (PriceFunc.ofExtSpace_aug_bot_eq hd v.core hu').symm
      have hcost : costIb v.core.Ehat (classB l) H0 (augSubspace v.inp.K ⊥)
            (env.μ4 (env.eIdxF ni).castSucc x) (env.μ4 (env.xIdx ni) x) =
          (classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
              (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
             priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x)) := by
        unfold costIb; rw [← hΓ_s _, ← hΓ_e _ hu]; rfl
      rw [hcost] at hproj
      have hrew : (10 : ℝ) ^ (30 : ℕ) * 1 * ((classB l) ^ (-2 : ℤ) + classB l *
          (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))) / Real.sqrt (d : ℝ) =
        ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * ((classB l) ^ (-2 : ℤ) + classB l *
          (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))) := by ring
      linarith only [hproj, hrew]
  have habs_le : |env.postVal ni| ≤
      ∑ x, env.F4.p x * |dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
        (v.core.Ehat.V.mulVec (augJoin 0 (∑ β : Fin (v.core.D.numBands - 1),
          let βF : Fin v.core.D.numBands := ⟨β.1, by have := v.core.hnumBands_pos; omega⟩
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
              (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x)))))| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (env.F4.hp_nn x)])
  refine habs_le.trans ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
  have hsum3 : ∀ f1 f2 f3 : _ → ℝ,
      (∑ x, env.F4.p x * (f1 x + f2 x + f3 x)) =
      (∑ x, env.F4.p x * f1 x) + (∑ x, env.F4.p x * f2 x) + (∑ x, env.F4.p x * f3 x) :=
    fun f1 f2 f3 => by simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum3]
  have hcost_sum : (∑ x, env.F4.p x *
      (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))))) =
      (10 : ℝ) ^ (30 : ℕ) *
        ((classB l) ^ (-2 : ℤ) + classB l *
          (∑ x, env.F4.p x *
            (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
              (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
             priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x)))) / Real.sqrt (d : ℝ) := by
    have hs1 : (∑ x, env.F4.p x *
        (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          ((classB l) ^ (-2 : ℤ) + classB l *
            (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
              (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
             priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))))) =
        (∑ x, env.F4.p x * (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * (classB l) ^ (-2 : ℤ))) +
        (∑ x, env.F4.p x * (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
          (classB l * (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hs1, ← Finset.sum_mul, env.F4.hp_sum, one_mul]
    have h2 : (∑ x, env.F4.p x * (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) *
        (classB l * (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
          (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
         priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))))) =
        ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * (classB l * ∑ x, env.F4.p x *
          (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2]; ring
  have ha : (∑ x, env.F4.p x * (50 * dualNormK v.core.Ehat H0 (lawMean (env.μ4 (env.eIdxF ni).castSucc x)))) ≤
      50 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) := by
    have hrew : (∑ x, env.F4.p x * (50 * dualNormK v.core.Ehat H0 (lawMean (env.μ4 (env.eIdxF ni).castSucc x)))) =
        50 * ∑ x, env.F4.p x * dualNormK v.core.Ehat H0 (lawMean (env.μ4 (env.eIdxF ni).castSucc x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (env.exp_eIdx ni) (by norm_num)
  have hb : (∑ x, env.F4.p x * (51 * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx ni) x)))) ≤
      51 * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    have hrew : (∑ x, env.F4.p x * (51 * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx ni) x)))) =
        51 * ∑ x, env.F4.p x * dualNormK v.core.Ehat (augSubspace v.inp.K ⊥) (lawMean (env.μ4 (env.xIdx ni) x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left ((env.exp_K_le_J ni (env.xIdx ni) le_rfl).trans (le_add_of_nonneg_left (nodeB_nonneg hρ v.fe))) (by norm_num)
  have hdom := bandT_dominates_constants v.inp.hq
  have hT_ge1 := hdom.1
  have hT_ge100 := hdom.2.1
  have hT_nn : 0 ≤ bandT v.inp.q := by linarith only [hT_ge1]
  have hBJ_nn := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
  have hproj : 50 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
      51 * (nodeB ρ v.fe + nodeJ ρ v.fe) ≤ (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by
    have hc : 50 * (bandT v.inp.q) ^ (3 : ℕ) + 51 ≤ (bandT v.inp.q) ^ (6 : ℕ) := by
      have h1 : (51 : ℝ) ≤ 51 * (bandT v.inp.q) ^ (3 : ℕ) :=
        le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hT_ge1)
      have h101 : (101 : ℝ) ≤ (bandT v.inp.q) ^ (3 : ℕ) := by
        have hsq : (10000 : ℝ) ≤ (bandT v.inp.q) ^ (2 : ℕ) := by nlinarith only [hT_ge100]
        rw [pow_succ']; nlinarith only [hsq, hT_ge100]
      have hmul := mul_le_mul_of_nonneg_right h101 (pow_nonneg hT_nn 3)
      linarith only [h1, hmul, show (bandT v.inp.q) ^ (3 : ℕ) * (bandT v.inp.q) ^ (3 : ℕ) = (bandT v.inp.q) ^ (6 : ℕ) by ring]
    have hrew : 50 * ((bandT v.inp.q) ^ (3 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) +
        51 * (nodeB ρ v.fe + nodeJ ρ v.fe) = (50 * (bandT v.inp.q) ^ (3 : ℕ) + 51) * (nodeB ρ v.fe + nodeJ ρ v.fe) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hc hBJ_nn
  rw [hcost_sum]; linarith only [ha, hb, hproj]

/-- Exact martingale tower decomposition `LHS = ∑ i, jumpVal i + ∑ ni, postVal ni`. -/
private lemma lhs_decomp (env : ClassDelayedEnv hρ nodes) :
    (nodes.map fun v =>
      ∑ β : Fin v.core.D.numBands,
        ((∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
              (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β s))
              (treeTime ω.2.1 ω.2.2.1)))) -
         bandRPExp ρ v β)).sum =
      (∑ i : Fin (allDelayedItems nodes).length, env.jumpVal i) + (∑ ni : Fin nodes.length, env.postVal ni) := by
  classical
  have hnode_eq : ∀ ni : Fin nodes.length,
      let v := nodes[ni.1]'ni.2
      (∑ β : Fin v.core.D.numBands,
        ((∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
              (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β s))
              (treeTime ω.2.1 ω.2.2.1)))) -
         bandRPExp ρ v β)) =
      (∑ β : Fin (v.core.D.numBands - 1), env.jumpVal (itemOf ni β)) + env.postVal ni := fun ni => by
    intro v
    have hp := v.core.hnumBands_pos
    have hsplit_fin : ∀ (f : Fin v.core.D.numBands → ℝ),
        (∑ β : Fin v.core.D.numBands, f β) =
          (∑ β : Fin (v.core.D.numBands - 1), f ⟨β.1, by omega⟩) + f ⟨v.core.D.numBands - 1, by omega⟩ := fun f => by
      let e : Fin ((v.core.D.numBands - 1) + 1) ≃ Fin v.core.D.numBands := finCongr (by omega)
      rw [← e.sum_comp, Fin.sum_univ_castSucc]; rfl
    rw [hsplit_fin]
    have hlast0 : (∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
            (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1)
              ⟨v.core.D.numBands - 1, by omega⟩ s))
            (treeTime ω.2.1 ω.2.2.1)))) -
        bandRPExp ρ v ⟨v.core.D.numBands - 1, by omega⟩ = 0 := by
      unfold bandRPExp
      have hnxt : (v.core.D.bands ⟨v.core.D.numBands - 1, by omega⟩).nextStart = none := by
        rw [v.core.D.nextStart_eq, dite_eq_right (by dsimp only; omega)]
      have hsc : v.core.bandBdryScale ⟨v.core.D.numBands - 1, by omega⟩ = v.inp.h_star := by
        unfold NodeCore.bandBdryScale; rw [hnxt]
      rw [hsc, sub_self]
    rw [hlast0, add_zero]
    have hpost_sum : env.postVal ni = ∑ β : Fin (v.core.D.numBands - 1),
        let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
        ∑ x, env.F4.p x *
          dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
            (v.core.Ehat.V.mulVec (augJoin 0
              (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
                bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))))) := by
      unfold postVal
      have hpt_add : ∀ x,
          env.F4.p x * dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
            (v.core.Ehat.V.mulVec (augJoin 0 (∑ β : Fin (v.core.D.numBands - 1),
              let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
              bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
                bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))))) =
          ∑ β : Fin (v.core.D.numBands - 1),
            let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
            env.F4.p x * dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
              (v.core.Ehat.V.mulVec (augJoin 0
                (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                    (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
                  bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                    (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))))) := fun x => by
        have haug_sum : augJoin (0 : Fin v.inp.m → ℝ) (∑ β : Fin (v.core.D.numBands - 1),
            let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
            bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
              bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))) =
            ∑ β : Fin (v.core.D.numBands - 1),
              let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
              augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni)) -
                bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop (itemOf ni β) x))) := by
          ext a
          refine Fin.addCases (fun i => ?_) (fun j => ?_) a
          · rw [Finset.sum_apply]; simp only [augJoin, Fin.addCases_left, Pi.zero_apply, Finset.sum_const_zero]
          · rw [Finset.sum_apply]; simp only [augJoin, Fin.addCases_right, Finset.sum_apply]
        rw [haug_sum, Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ => hpt_add x]; exact Finset.sum_comm
    rw [hpost_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    let ΩT := Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A
    let βF : Fin v.core.D.numBands := ⟨β.1, by omega⟩
    have hβ1 : βF.1 + 1 < v.core.D.numBands := by dsimp only [βF]; omega
    let i4 := itemOf ni β
    have hit_eq := itemOf_spec ni β
    have hX_eq : (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
          (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
            (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF s))
            (treeTime ω.2.1 ω.2.2.1)))) =
        ∑ x : ΩT × NodeTuple env.L4.eFn, env.F4.p x * dotProduct (lawMean (env.μ4 (env.xIdx ni) x))
          (v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni))))) := by
      cases hst : v.inp.h_star with
      | zero =>
          rw [env.hxStage_zero ni hst]
          have hmu : ∀ x : ΩT × NodeTuple env.L4.eFn, env.μ4 (Fin.last env.L4.len) x = Pi.single x.1.2.2.2 (1 : ℝ) := fun x => by
            dsimp only [μ4, mkDelayedMu]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
          have hstT : ∀ x : ΩT × NodeTuple env.L4.eFn,
              stageTime (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (Fin.last env.L4.len) =
              treeTime x.1.2.1 x.1.2.2.1 := fun x => by
            unfold stageTime; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
          simp_rw [hmu, hstT]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ω _ => ?_
          symm
          change ∑ J : NodeTuple env.L4.eFn, (ρ ω * hatChainProb _ env.L4.eFn ω J) * _ = _
          dsimp only
          rw [← Finset.sum_mul, ← Finset.mul_sum, hatChainProb_sum_one, mul_one]; rfl
      | dyadic jStar =>
          obtain ⟨hxlt, hxget⟩ := env.hxStage_dyadic ni jStar hst
          have hlin : ∀ ω : ΩT, v.core.Ehat.V.mulVec (hatInterp (.dyadic jStar)
              (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF s))
              (treeTime ω.2.1 ω.2.2.1)) =
              hatInterp (.dyadic jStar) (fun t => v.core.Ehat.V.mulVec
                (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
                (treeTime ω.2.1 ω.2.2.1) := fun ω =>
            (hatInterp_linear_map v.core.Ehat.V.mulVecLin (.dyadic jStar) _ _).symm
          have hpeq := extHat_pairing_eq_hatInterp ν₀ (fun ω : ΩT => ω.2.2.2) hρ
            (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn env.L4.eFn_mono
            (fun i (ω : ΩT) => NodeReply.mask hA 0 (env.L4.stampFn i) ω.2.1)
            (fun i h _ _ hm => NodeReply.mask_refine hA (env.L4.stampFn_mono i h) hm)
            ⟨(env.xIdx ni).1, hxlt⟩
            (fun (ω : ΩT) t => v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
            (fun ω₁ ω₂ hm t => by
              have hst_x : env.L4.stampFn ⟨(env.xIdx ni).1, hxlt⟩ = v.fe.outStamp := congrArg DisclosureStage.stamp hxget
              rw [hst_x] at hm
              obtain ⟨hq, hex⟩ := v.fe.mask_ge_out_imp le_rfl hm
              rw [hq, hex])
          have hex_x : env.L4.eFn ⟨(env.xIdx ni).1, hxlt⟩ = jStar := congrArg DisclosureStage.exp hxget
          trans (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (hatInterp (.dyadic (env.L4.eFn ⟨(env.xIdx ni).1, hxlt⟩))
              (fun t => v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
              (treeTime ω.2.1 ω.2.2.1)))
          · refine Finset.sum_congr rfl fun ω _ => by rw [hex_x, hlin ω]
          · rw [← hpeq]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hmu : env.μ4 (env.xIdx ni) x = Feedback.posterior ν₀ (fun u => u.2.2.2) ρ
                (Feedback.likelihood (fun ω => NodeReply.mask hA 0 (env.L4.stampFn ⟨(env.xIdx ni).1, hxlt⟩) ω.2.1)
                  (NodeReply.mask hA 0 (env.L4.stampFn ⟨(env.xIdx ni).1, hxlt⟩) x.1.2.1)
                  (fun ω => treeTime ω.2.1 ω.2.2.1) (env.L4.eFn ⟨(env.xIdx ni).1, hxlt⟩) (x.2 ⟨(env.xIdx ni).1, hxlt⟩)) := by
              dsimp only [μ4, mkDelayedMu]; rw [dite_eq_left hxlt]
            have hstT : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.xIdx ni) =
                dyadicNode (env.L4.eFn ⟨(env.xIdx ni).1, hxlt⟩) (x.2 ⟨(env.xIdx ni).1, hxlt⟩) := by
              unfold stageTime; rw [dite_eq_left hxlt]
            dsimp only [F4, mkDelayedF]
            rw [hmu, hstT]
    have hP_eq : bandRPExp ρ v βF =
        ∑ x : ΩT × NodeTuple env.L4.eFn, env.F4.p x * dotProduct (lawMean (env.μ4 (env.pIdxF ni β).castSucc x))
          (v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc)))) := by
      unfold bandRPExp
      rw [v.core.bandBdryScale_eq_dyadic βF hβ1]
      have hlin : ∀ ω : ΩT, v.core.Ehat.V.mulVec (hatInterp (.dyadic (v.core.bandBdryEffExp βF))
          (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF s))
          (treeTime ω.2.1 ω.2.2.1)) =
          hatInterp (.dyadic (v.core.bandBdryEffExp βF)) (fun t => v.core.Ehat.V.mulVec
            (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
            (treeTime ω.2.1 ω.2.2.1) := fun ω =>
        (hatInterp_linear_map v.core.Ehat.V.mulVecLin (.dyadic (v.core.bandBdryEffExp βF)) _ _).symm
      have hpeq := extHat_pairing_eq_hatInterp ν₀ (fun ω : ΩT => ω.2.2.2) hρ
        (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn env.L4.eFn_mono
        (fun i (ω : ΩT) => NodeReply.mask hA 0 (env.L4.stampFn i) ω.2.1)
        (fun i h _ _ hm => NodeReply.mask_refine hA (env.L4.stampFn_mono i h) hm)
        (env.pIdxF ni β)
        (fun (ω : ΩT) t => v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
        (fun ω₁ ω₂ hm t => by
          have hst_p : env.L4.stampFn (env.pIdxF ni β) =
              SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨βF.1 + 1, hβ1⟩ :=
            congrArg DisclosureStage.stamp (env.hpStage_get ni β)
          rw [hst_p, ← bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off βF hβ1] at hm
          obtain ⟨hq, hentry, hbody, hfin⟩ := v.fe.mask_ge_after_imp βF le_rfl hm
          rw [hq, bandR_eq_of_band_eq hAsub (v.fe.emb.q_in ω₂.2.1) v.fe.emb.ha_aux hentry hbody hfin])
      have hex_p : env.L4.eFn (env.pIdxF ni β) = v.core.bandBdryEffExp βF := congrArg DisclosureStage.exp (env.hpStage_get ni β)
      trans (∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
        (hatInterp (.dyadic (env.L4.eFn (env.pIdxF ni β)))
          (fun t => v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) βF t)))
          (treeTime ω.2.1 ω.2.2.1)))
      · refine Finset.sum_congr rfl fun ω _ => by rw [hex_p, hlin ω]
      · rw [← hpeq]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmu : env.μ4 (env.pIdxF ni β).castSucc x = Feedback.posterior ν₀ (fun u => u.2.2.2) ρ
            (Feedback.likelihood (fun ω => NodeReply.mask hA 0 (env.L4.stampFn (env.pIdxF ni β)) ω.2.1)
              (NodeReply.mask hA 0 (env.L4.stampFn (env.pIdxF ni β)) x.1.2.1)
              (fun ω => treeTime ω.2.1 ω.2.2.1) (env.L4.eFn (env.pIdxF ni β)) (x.2 (env.pIdxF ni β))) := by
          dsimp only [μ4, mkDelayedMu]; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF ni β).2]
        have hstT : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc =
            dyadicNode (env.L4.eFn (env.pIdxF ni β)) (x.2 (env.pIdxF ni β)) := by
          unfold stageTime; simp only [Fin.val_castSucc]; rw [dite_eq_left (env.pIdxF ni β).2]
        dsimp only [F4, mkDelayedF]
        rw [hmu, hstT]
    have htower_P := martingale_tower_dot env.hM4 (env.xIdx ni) (fun _ => (env.pIdxF ni β).castSucc)
      (fun _ _ _ _ => Iff.rfl)
      (fun _ => Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc, env.hpIdxF_val, env.hxIdx_val]; omega))
      (fun x => v.core.Ehat.V.mulVec (augJoin 0 (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
        (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc))))
      (fun t x₁ x₂ hteq hmem => by
        subst hteq
        have hlt := (env.pIdxF ni β).2
        dsimp only [F4, mkDelayedF] at hmem
        have hmem_at := extHatFiltration_mem_atom hρ (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn
          (fun idx ω => NodeReply.mask hA 0 (env.L4.stampFn idx) ω.2.1)
          (fun idx h _ _ hm' => NodeReply.mask_refine hA (env.L4.stampFn_mono idx h) hm')
          (by simpa only [Fin.val_castSucc] using hlt) hmem
        have hst_p : env.L4.stampFn (env.pIdxF ni β) =
            SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨βF.1 + 1, hβ1⟩ :=
          congrArg DisclosureStage.stamp (env.hpStage_get ni β)
        have hm1 : NodeReply.mask hA 0 (env.L4.stampFn (env.pIdxF ni β)) x₂.1.2.1 =
            NodeReply.mask hA 0 (env.L4.stampFn (env.pIdxF ni β)) x₁.1.2.1 := hmem_at.1
        rw [hst_p, ← bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off βF hβ1] at hm1
        obtain ⟨hq, hentry, hbody, hfin⟩ := v.fe.mask_ge_after_imp βF le_rfl hm1
        have ht_eq : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₂.1 x₂.2 (env.pIdxF ni β).castSucc =
            stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₁.1 x₁.2 (env.pIdxF ni β).castSucc := by
          unfold stageTime; simp only [Fin.val_castSucc]; rw [dite_eq_left hlt, dite_eq_left hlt, hmem_at.2 (env.pIdxF ni β) le_rfl]
        rw [hq, ht_eq, bandR_eq_of_band_eq hAsub (v.fe.emb.q_in x₁.1.2.1) v.fe.emb.ha_aux hentry hbody hfin])
    have hσ_le : ∀ x, env.s4.stop i4 x ≤ env.xIdx ni := fun x => by
      have h := env.hstop_le_x i4 x; rwa [hit_eq] at h
    have htower_σ := martingale_tower_dot env.hM4 (env.xIdx ni) (env.s4.stop i4) (env.s4.stopping i4) hσ_le
      (fun x => v.core.Ehat.V.mulVec (augJoin 0
        (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i4 x)) -
          bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
            (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc))))
      (fun t x₁ x₂ hteq hmem => by
        have hσ2 : env.s4.stop i4 x₂ = t := (env.s4.stopping i4 t x₁ x₂ hmem).mp hteq
        rw [hteq, hσ2]
        dsimp only [F4, mkDelayedF] at hmem
        by_cases hlt : t.1 < env.L4.len
        · have hmem_at := extHatFiltration_mem_atom hρ (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn
            (fun idx ω => NodeReply.mask hA 0 (env.L4.stampFn idx) ω.2.1)
            (fun idx h _ _ hm' => NodeReply.mask_refine hA (env.L4.stampFn_mono idx h) hm') hlt hmem
          have hp_le_t : (env.pIdxF ni β).1 ≤ t.1 := by
            have h := (env.s4.at_stop i4 x₁).1; rw [env.htest4 i4, hit_eq, hteq] at h; exact h
          have hst_mono : env.L4.stampFn (env.pIdxF ni β) ≤ env.L4.stampFn ⟨t.1, hlt⟩ :=
            fin_le_rec env.L4.stampFn env.L4.stampFn_mono (a := env.pIdxF ni β) (b := ⟨t.1, hlt⟩) hp_le_t
          have hst_p : env.L4.stampFn (env.pIdxF ni β) =
              SteinitzNode.bandStartStamp v.core v.children v.fe.emb.off ⟨βF.1 + 1, hβ1⟩ :=
            congrArg DisclosureStage.stamp (env.hpStage_get ni β)
          have hafter_le : SteinitzNode.bandAfterStamp v.core v.children v.fe.emb.off βF ≤ env.L4.stampFn ⟨t.1, hlt⟩ := by
            rw [bandAfterStamp_eq_nextStart v.core v.children v.fe.emb.off βF hβ1, ← hst_p]; exact hst_mono
          obtain ⟨hq, hentry, hbody, hfin⟩ := v.fe.mask_ge_after_imp βF hafter_le hmem_at.1
          have ht1_eq : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₂.1 x₂.2 t =
              stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₁.1 x₁.2 t := by
            unfold stageTime; rw [dite_eq_left hlt, dite_eq_left hlt, hmem_at.2 ⟨t.1, hlt⟩ le_rfl]
          have ht2_eq : stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₂.1 x₂.2 (env.pIdxF ni β).castSucc =
              stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x₁.1 x₁.2 (env.pIdxF ni β).castSucc := by
            unfold stageTime; simp only [Fin.val_castSucc]
            rw [dite_eq_left (env.pIdxF ni β).2, dite_eq_left (env.pIdxF ni β).2, hmem_at.2 (env.pIdxF ni β) hp_le_t]
          rw [hq, ht1_eq, ht2_eq, bandR_eq_of_band_eq hAsub (v.fe.emb.q_in x₁.1.2.1) v.fe.emb.ha_aux hentry hbody hfin]
        · have heq_x := extHatFiltration_mem_atom_last hρ (fun ω : ΩT => treeTime ω.2.1 ω.2.2.1) env.L4.eFn
            (fun idx ω => NodeReply.mask hA 0 (env.L4.stampFn idx) ω.2.1)
            (fun idx h _ _ hm' => NodeReply.mask_refine hA (env.L4.stampFn_mono idx h) hm') hlt hmem
          rw [heq_x])
    have hjump_eq : env.jumpVal i4 =
        ∑ x, env.F4.p x * dotProduct (lawMean (env.μ4 (env.s4.stop i4 x) x))
          (v.core.Ehat.V.mulVec (augJoin 0
            (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i4 x)) -
              bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc)))) := by
      unfold jumpVal
      have hcast : ∀ (it0 : DelayedItem nodes) (h : it0 = ⟨ni, β⟩),
          (∑ x, env.F4.p x * dotProduct (lawMean (env.μ4 (env.s4.stop i4 x) x))
            ((nodes[it0.ni.1]'it0.ni.2).core.Ehat.V.mulVec (augJoin 0
              (bandR hAsub ((nodes[it0.ni.1]'it0.ni.2).fe.emb.q_in x.1.2.1) (nodes[it0.ni.1]'it0.ni.2).fe.emb.ha_aux
                  ((nodes[it0.ni.1]'it0.ni.2).fe.emb.extract x.1.2.1)
                  ⟨it0.β.1, by have := it0.β.2; have := (nodes[it0.ni.1]'it0.ni.2).core.hnumBands_pos; omega⟩
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i4 x)) -
                bandR hAsub ((nodes[it0.ni.1]'it0.ni.2).fe.emb.q_in x.1.2.1) (nodes[it0.ni.1]'it0.ni.2).fe.emb.ha_aux
                  ((nodes[it0.ni.1]'it0.ni.2).fe.emb.extract x.1.2.1)
                  ⟨it0.β.1, by have := it0.β.2; have := (nodes[it0.ni.1]'it0.ni.2).core.hnumBands_pos; omega⟩
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF it0.ni it0.β).castSucc))))) =
          ∑ x, env.F4.p x * dotProduct (lawMean (env.μ4 (env.s4.stop i4 x) x))
            (v.core.Ehat.V.mulVec (augJoin 0
              (bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.s4.stop i4 x)) -
                bandR hAsub (v.fe.emb.q_in x.1.2.1) v.fe.emb.ha_aux (v.fe.emb.extract x.1.2.1) βF
                  (stageTime (fun ω => treeTime ω.2.1 ω.2.2.1) env.L4.eFn x.1 x.2 (env.pIdxF ni β).castSucc)))) := by
        rintro _ rfl; rfl
      exact hcast _ hit_eq
    rw [hX_eq, hP_eq, ← htower_P, hjump_eq, ← htower_σ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, ← mul_add, ← dotProduct_sub, ← dotProduct_add, ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
    congr 3
    rw [← augJoin_sub_eq, ← augJoin_add, sub_self, add_zero]; congr 1; abel
  have hfinN : (List.finRange nodes.length).map (fun ni : Fin nodes.length => nodes[ni.1]'ni.2) = nodes :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  have hlhs_fin : (nodes.map fun v =>
      ∑ β : Fin v.core.D.numBands,
        ((∑ ω, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
            (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
              (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β s))
              (treeTime ω.2.1 ω.2.2.1)))) -
         bandRPExp ρ v β)).sum =
      ∑ ni : Fin nodes.length,
        ((∑ β : Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1), env.jumpVal (itemOf ni β)) + env.postVal ni) := by
    rw [Fin.sum_univ_def]
    conv_lhs => rw [← hfinN, List.map_map]
    congr 1; refine List.map_congr_left fun ni _ => hnode_eq ni
  rw [hlhs_fin, Finset.sum_add_distrib]
  congr 1
  have hnodup_items : (allDelayedItems nodes).Nodup := by
    refine List.Pairwise.imp (fun {a b} h => ?_) (allDelayedItems_pairwise nodes)
    intro heq; subst heq; rcases h with h1 | ⟨_, h2⟩ <;> omega
  have hinj : ∀ (p₁ p₂ : Σ ni : Fin nodes.length, Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1)),
      itemOf p₁.1 p₁.2 = itemOf p₂.1 p₂.2 → p₁ = p₂ := fun p₁ p₂ h => by
    have h1 := itemOf_spec p₁.1 p₁.2
    have h2 := itemOf_spec p₂.1 p₂.2
    rw [h] at h1
    have heq := h1.symm.trans h2
    rcases p₁ with ⟨n₁, b₁⟩; rcases p₂ with ⟨n₂, b₂⟩; cases heq; rfl
  have hsurj : ∀ i : Fin (allDelayedItems nodes).length,
      ∃ p : Σ ni : Fin nodes.length, Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1), itemOf p.1 p.2 = i := fun i => by
    let it := (allDelayedItems nodes)[i.1]'i.2
    refine ⟨⟨it.ni, it.β⟩, ?_⟩
    have hget : (allDelayedItems nodes)[(itemOf it.ni it.β).1]'(itemOf it.ni it.β).2 = (allDelayedItems nodes)[i.1]'i.2 :=
      itemOf_spec it.ni it.β
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_items).mp hget)
  trans ∑ p : Σ ni : Fin nodes.length, Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1), env.jumpVal (itemOf p.1 p.2)
  · exact (Fintype.sum_sigma fun p : Σ ni : Fin nodes.length, Fin ((nodes[ni.1]'ni.2).core.D.numBands - 1) =>
      env.jumpVal (itemOf p.1 p.2)).symm
  · exact Finset.sum_bij (fun p _ => itemOf p.1 p.2) (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => hinj p₁ p₂ h) (fun i _ => let ⟨p, hp⟩ := hsurj i; ⟨p, Finset.mem_univ _, hp⟩)
      (fun _ _ => rfl)

end ClassDelayedEnv

end ClassDelayed

/-- **Master Bound 5 & 6 — Delayed Stopped Jumps (`perClass l 4`) & Summed Post-Stop Errors (`perClass l 5`)**:
bounds the full tail difference `∑_{v ∈ class l} ∑_β (E[⟨m(δ_z), Vhat I_{h_*}(0 ⊕ R_β)(τ)⟩] - bandRPExp ρ v β)`! -/
theorem class_bandR_tail_lists_bound {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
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
    let ΩT := Feedback.Test d rootInp.n_v
      (treeControls (core := rootCore) (children := rootChildren) A hA).Slots
      (NodeReply A (.mk rootCore rootChildren)) A
    ∃ C_delay C_post : Comparisons d,
      |((feRoot.nodesInClass l).map fun v =>
        ∑ β : Fin v.core.D.numBands,
          ((∑ ω : ΩT, ρ ω * dotProduct (lawMean (Pi.single ω.2.2.2 (1 : ℝ)))
              (v.core.Ehat.V.mulVec (hatInterp v.inp.h_star
                (fun s => augJoin 0 (bandR hAsub (v.fe.emb.q_in ω.2.1) v.fe.emb.ha_aux (v.fe.emb.extract ω.2.1) β s))
                (treeTime ω.2.1 ω.2.2.1)))) -
           bandRPExp ρ v β)).sum| ≤
      (3 * 10 ^ (30 : ℕ)) *
        ((classB l) ^ (-2 : ℤ) *
          ((SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) +
           (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ))) +
         classB l * (C_delay.cost + C_post.cost)) / Real.sqrt (d : ℝ) +
      ((feRoot.nodesInClass l).map fun v =>
        (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
  classical
  intro ΩT
  let nodes := feRoot.nodesInClass l
  have hρ' : ρ ∈ ProbSimplex ΩT := hρ
  let env := mkClassDelayedEnv hρ' nodes (feRoot.nodesInClass_spec l).2
  let items4 := allDelayedItems nodes
  refine ⟨env.C_delay, env.C_post, ?_⟩
  have hnodes_l : ∀ v ∈ nodes, v.core.l = l := fun v hv => feRoot.mem_nodesInClass_l_eq l hv
  have hjump_sum_bd : |∑ i : Fin items4.length, env.jumpVal i| ≤
      (3 * 10 ^ (30 : ℕ)) *
        ((classB l) ^ (-2 : ℤ) * (nodes.map fun v => (v.core.D.numBands : ℝ)).sum + classB l * env.C_delay.cost) /
        Real.sqrt (d : ℝ) +
      (nodes.map fun v => (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) -
        (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    have h1 := (Finset.abs_sum_le_sum_abs env.jumpVal Finset.univ).trans
      (Finset.sum_le_sum fun i _ => env.jump_item_bound hs hτ01 l hnodes_l i)
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hcost_eq : (∑ i : Fin items4.length, ∑ x, env.F4.p x *
          (((env.C_delay.Γ (env.C_delay.start i) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x)) -
            (env.C_delay.Γ (env.C_delay.stop i x) x).val (lawU (env.C_delay.μ (env.C_delay.start i) x))) +
           priceEntropy (env.C_delay.μ (env.C_delay.start i) x) (env.C_delay.μ (env.C_delay.stop i x) x))) =
          env.C_delay.cost := rfl
      rw [hcost_eq]
      have hlen_le : (items4.length : ℝ) ≤ (nodes.map fun v => (v.core.D.numBands : ℝ)).sum := by
        unfold items4 allDelayedItems
        rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
        have hfinN : (List.finRange nodes.length).map (fun ni : Fin nodes.length => nodes[ni.1]'ni.2) = nodes :=
          List.ext_getElem (by simp) (fun i h1 h2 => by simp)
        conv_rhs => rw [← hfinN, List.map_map]
        have hlist_le : ∀ (xs : List (Fin nodes.length)) (f g : Fin nodes.length → ℝ),
            (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
          intro xs f g hfg; induction xs with | nil => simp | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
        refine hlist_le _ _ _ fun ni _ => ?_
        simp only [Function.comp_apply, List.length_map, List.length_finRange]
        exact_mod_cast Nat.sub_le _ 1
      have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)) (Real.sqrt_nonneg _)
      rw [mul_comm ((classB l) ^ (-2 : ℤ))]
      exact mul_le_mul_of_nonneg_right hlen_le hcb_nn
    · have hfinI : (List.finRange items4.length).map (fun i : Fin items4.length => items4[i.1]'i.2) = items4 :=
        List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      rw [Fin.sum_univ_def]
      have hmap : ((List.finRange items4.length).map fun i : Fin items4.length =>
          (bandT (nodes[(items4[i.1]'i.2).ni.1]'(items4[i.1]'i.2).ni.2).inp.q) ^ (8 : ℕ) *
            (nodeB ρ (nodes[(items4[i.1]'i.2).ni.1]'(items4[i.1]'i.2).ni.2).fe +
             nodeJ ρ (nodes[(items4[i.1]'i.2).ni.1]'(items4[i.1]'i.2).ni.2).fe)) =
          items4.map fun it => (bandT (nodes[it.ni.1]'it.ni.2).inp.q) ^ (8 : ℕ) *
            (nodeB ρ (nodes[it.ni.1]'it.ni.2).fe + nodeJ ρ (nodes[it.ni.1]'it.ni.2).fe) := by
        conv_rhs => rw [← hfinI, List.map_map]
        rfl
      rw [hmap]
      dsimp only [items4, allDelayedItems]
      have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List ℝ),
          (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
        intro α xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
      rw [List.map_flatMap, hsum_flatMap]
      have hfinN : (List.finRange nodes.length).map (fun ni : Fin nodes.length => nodes[ni.1]'ni.2) = nodes :=
        List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      conv_rhs => rw [← hfinN, List.map_map]
      have hlist_le : ∀ (xs : List (Fin nodes.length)) (f g : Fin nodes.length → ℝ),
          (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
        intro xs f g hfg; induction xs with | nil => simp | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      refine hlist_le _ _ _ fun ni _ => ?_
      rw [List.map_map, ← Fin.sum_univ_def]
      let v := nodes[ni.1]'ni.2
      change (∑ _i : Fin (v.core.D.numBands - 1), (bandT v.inp.q) ^ (8 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) ≤
        (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) -
          (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hT_ge1 := (bandT_dominates_constants v.inp.hq).1
      have hT_nn : 0 ≤ bandT v.inp.q := by linarith only [hT_ge1]
      have hBJ_nn := add_nonneg (nodeB_nonneg hρ v.fe) (nodeJ_nonneg hρ v.fe)
      have hnb1 : ((v.core.D.numBands - 1 : ℕ) : ℝ) ≤ (bandT v.inp.q) ^ (2 : ℕ) - 1 := by
        have hp := v.core.hnumBands_pos
        have hsub : ((v.core.D.numBands - 1 : ℕ) : ℝ) = (v.core.D.numBands : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hp
        linarith only [hsub, v.core.numBands_le_bandT_sq]
      have hc : ((v.core.D.numBands - 1 : ℕ) : ℝ) * (bandT v.inp.q) ^ (8 : ℕ) ≤
          (bandT v.inp.q) ^ (10 : ℕ) - (bandT v.inp.q) ^ (6 : ℕ) := by
        have h1 := mul_le_mul_of_nonneg_right hnb1 (pow_nonneg hT_nn 8)
        have h68 : (bandT v.inp.q) ^ (6 : ℕ) ≤ (bandT v.inp.q) ^ (8 : ℕ) := pow_le_pow_right₀ hT_ge1 (by decide)
        linarith only [h1, h68, show ((bandT v.inp.q) ^ (2 : ℕ) - 1) * (bandT v.inp.q) ^ (8 : ℕ) =
          (bandT v.inp.q) ^ (10 : ℕ) - (bandT v.inp.q) ^ (8 : ℕ) by ring]
      have hmul := mul_le_mul_of_nonneg_right hc hBJ_nn
      linarith only [hmul, show ((v.core.D.numBands - 1 : ℕ) : ℝ) * ((bandT v.inp.q) ^ (8 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)) =
        (((v.core.D.numBands - 1 : ℕ) : ℝ) * (bandT v.inp.q) ^ (8 : ℕ)) * (nodeB ρ v.fe + nodeJ ρ v.fe) by ring,
        show ((bandT v.inp.q) ^ (10 : ℕ) - (bandT v.inp.q) ^ (6 : ℕ)) * (nodeB ρ v.fe + nodeJ ρ v.fe) =
          (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) - (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) by ring]
  have hpost_sum_bd : |∑ ni : Fin nodes.length, env.postVal ni| ≤
      (3 * 10 ^ (30 : ℕ)) * ((classB l) ^ (-2 : ℤ) * (nodes.length : ℝ) + classB l * env.C_post.cost) / Real.sqrt (d : ℝ) +
      (nodes.map fun v => (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    have h1 := (Finset.abs_sum_le_sum_abs env.postVal Finset.univ).trans
      (Finset.sum_le_sum fun ni _ => env.post_node_bound hs hτ01 l hnodes_l ni)
    rw [Finset.sum_add_distrib] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hcost_eq : (∑ ni : Fin nodes.length, ∑ x, env.F4.p x *
          (((env.C_post.Γ (env.C_post.start ni) x).val (lawU (env.C_post.μ (env.C_post.start ni) x)) -
            (env.C_post.Γ (env.C_post.stop ni x) x).val (lawU (env.C_post.μ (env.C_post.start ni) x))) +
           priceEntropy (env.C_post.μ (env.C_post.start ni) x) (env.C_post.μ (env.C_post.stop ni x) x))) =
          env.C_post.cost := rfl
      rw [hcost_eq]
      have hcost_nn : 0 ≤ env.C_post.cost := by
        unfold Comparisons.cost
        let _ : Fintype env.C_post.Ω := env.C_post.finite
        refine Finset.sum_nonneg fun ni _ => Finset.sum_nonneg fun x _ =>
          mul_nonneg (env.F4.hp_nn x)
            (add_nonneg ?_ (priceEntropy_nonneg (env.hM4.prob (env.eIdxF ni).castSucc x) (env.hM4.prob (env.xIdx ni) x)))
        have hlam_p := env.hM4.prob (env.eIdxF ni).castSucc x
        have hu : ∀ j, 1 ≤ lawU (env.μ4 (env.eIdxF ni).castSucc x) j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hlam_p.1 (j, true)) (hlam_p.1 (j, false)))]
        exact sub_nonneg.mpr (gammaFn_le_of_le env.L4 (env.C_post.ordered ni x) x _ hu)
      have hcb_nn : 0 ≤ (classB l) ^ (-2 : ℤ) := by unfold classB; positivity
      have hb_nn : 0 ≤ classB l := by unfold classB; positivity
      have hinner_nn : 0 ≤ (nodes.length : ℝ) * (classB l) ^ (-2 : ℤ) + classB l * env.C_post.cost :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) hcb_nn) (mul_nonneg hb_nn hcost_nn)
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [mul_comm ((classB l) ^ (-2 : ℤ))]; nlinarith only [hinner_nn]
    · rw [Fin.sum_univ_def]
      have hfinN : (List.finRange nodes.length).map (fun ni : Fin nodes.length => nodes[ni.1]'ni.2) = nodes :=
        List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      conv_rhs => rw [← hfinN, List.map_map]
      exact le_rfl
  have hproj_add : (nodes.map fun v => (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe) -
        (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum +
      (nodes.map fun v => (bandT v.inp.q) ^ (6 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum =
      (nodes.map fun v => (bandT v.inp.q) ^ (10 : ℕ) * (nodeB ρ v.fe + nodeJ ρ v.fe)).sum := by
    clear * -; induction nodes with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
  have h1 : (nodes.map fun v => (v.core.D.numBands : ℝ)).sum =
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ b _ => (b : ℝ)) :=
    feRoot.sum_nodesInClass_eq_classSum l (fun _ b _ => (b : ℝ))
  have h2 : (nodes.length : ℝ) =
      (SteinitzNode.mk rootCore rootChildren).toSubdivTree.classSum l (fun _ _ _ => (1 : ℝ)) := by
    have hlen : (nodes.length : ℝ) = (nodes.map fun _ => (1 : ℝ)).sum := by simp
    exact hlen.trans (feRoot.sum_nodesInClass_eq_classSum l (fun _ _ _ => (1 : ℝ)))
  rw [← h1, ← h2]
  change |(nodes.map _).sum| ≤ _
  rw [env.lhs_decomp]
  have htri := abs_add_le (∑ i : Fin items4.length, env.jumpVal i) (∑ ni : Fin nodes.length, env.postVal ni)
  have hadd_cost : (3 * 10 ^ (30 : ℕ)) * ((classB l) ^ (-2 : ℤ) * (nodes.map fun v => (v.core.D.numBands : ℝ)).sum + classB l * env.C_delay.cost) / Real.sqrt (d : ℝ) +
      (3 * 10 ^ (30 : ℕ)) * ((classB l) ^ (-2 : ℤ) * (nodes.length : ℝ) + classB l * env.C_post.cost) / Real.sqrt (d : ℝ) =
      (3 * 10 ^ (30 : ℕ)) * ((classB l) ^ (-2 : ℤ) * ((nodes.map fun v => (v.core.D.numBands : ℝ)).sum + (nodes.length : ℝ)) +
        classB l * (env.C_delay.cost + env.C_post.cost)) / Real.sqrt (d : ℝ) := by ring
  linarith only [htri, hjump_sum_bd, hpost_sum_bd, hproj_add, hadd_cost]

end SharpSteinitz
