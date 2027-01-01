module

public import SharpSteinitz.TreeWitness

@[expose] public section

/-!
# Section 13–14 Cross-Space Lists, Conditional Jensen, Factor-3 Comparison, and Tree Embeddings (`TreeLists`)

Provides the complete analytic and structural backbone for constructing the 7 `Comparisons d`
lists (`CostLists d`) and recursive `ChargeTree` in `TreeEstimates.lean`:
1. **Part 1**: Cross-space `PriceFunc` monotonicity (`extGamma_bot_eq_zero`,
   `PriceFunc.ofExtSpace_aug_le`, `PriceFunc.ofExtSpace_aug_bot_eq`), absolute direct-small-band
   norm bound `C_direct_abs`, and `classB_ge_d_neg_inv32`.
2. **Part 2**: Sublinear functionals (`bandProjNorm_sublinear`, `dualNormK_sublinear`),
   expectation `scaleLawExp`, elementary conditional Jensen (`scaleLawExp_mono_coarser`),
   `extHat` pairing / martingale tower (`extHat_pairing_eq_hatInterp`, `extHat_martingale_tower_dot`),
   generalized factor-3 comparison (`hatChainProb_factor3_any`), and chain circular-distance bounds.
3. **Part 3**: Universal monotone `DisclosureList` → `Comparisons d` builder (both disjoint and
   `Delayed.Schedule`).
4. **Part 4**: `FullNodeEmbed` extending `SubtreeEmbed` with exact entry/exit stamps, scale
   invariants, band monotonicity lemmas, DFS-ordered class lists `nodesInClass l`, and terminal
   band list `terminalBands`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply instFintypeCtrlSite instDecidableEqCtrlSite

/-! ### Part 1: Cross-Space `PriceFunc` Monotonicity & Basic Parameter Bounds -/

/-- Bottom subspace `⊥` has zero price `extGamma E ⊥ u = 0` for all `u ≥ 1`. -/
lemma extGamma_bot_eq_zero {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    extGamma E ⊥ u = 0 := by
  apply le_antisymm _ (extGamma_nonneg_le hd E ⊥ hu).1
  unfold extGamma
  have hbdd : BddBelow (extObj E ⊥ u '' { t : Fin d → ℝ | ∀ j, 0 ≤ t j }) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    unfold extObj
    have hB := posDefOn_of_posDef (⊥ : Submodule ℝ (Fin m → ℝ)) (extB_posDef hd E hu ht)
    have hVPV : (E.V * restrictedInv ⊥ (extB E u t) * E.Vᵀ).PosSemidef := by
      have hP := (restrictedInv_props hB).2.1
      have : E.V * restrictedInv ⊥ (extB E u t) * E.Vᵀ =
          (E.Vᵀ)ᴴ * restrictedInv ⊥ (extB E u t) * E.Vᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [this]; exact hP.conjTranspose_mul_mul_same E.Vᵀ
    exact add_nonneg (Finset.sum_nonneg fun j _ => ht j)
      (trace_diag_mul_nonneg (fun j => (priceW_pos (hu j)).le) hVPV)
  refine (csInf_le hbdd ⟨0, fun _ => le_rfl, rfl⟩).trans_eq ?_
  unfold extObj
  have hB := posDefOn_of_posDef (⊥ : Submodule ℝ (Fin m → ℝ)) (extB_posDef hd E hu (fun _ => le_rfl))
  have hP0 : restrictedInv (⊥ : Submodule ℝ (Fin m → ℝ)) (extB E u 0) = 0 := by
    ext i j
    have hmem := (restrictedInv_props hB).2.2.1 (Pi.single j (1 : ℝ))
    have hzero : (restrictedInv ⊥ (extB E u 0)).mulVec (Pi.single j (1 : ℝ)) = 0 :=
      (Submodule.mem_bot ℝ).mp hmem
    have hi := congrFun hzero i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  simp [hP0]

lemma PriceFunc.ofExtSpace_nonneg {d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) (H : Submodule ℝ (Fin m → ℝ))
    {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    0 ≤ (PriceFunc.ofExtSpace hd E H).val u :=
  (extGamma_nonneg_le hd E H hu).1

lemma PriceFunc.ofExtSpace_mono_subspace {d m : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    (PriceFunc.ofExtSpace hd E K).val u ≤ (PriceFunc.ofExtSpace hd E H).val u :=
  (extGamma_mono_subspace hd E hKH hu).1

lemma PriceFunc.ofExtSpace_aug_le {d : ℕ} (hd : 1 ≤ d)
    {inp : NodeInput d} (core : NodeCore d inp)
    (supp : Finset (Fin core.data.k)) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    (PriceFunc.ofExtSpace hd core.Ehat (augSubspace inp.K (coordSubspace supp))).val u ≤
      (PriceFunc.ofExtSpace hd inp.E inp.H).val u := by
  change extGamma core.Ehat (augSubspace inp.K (coordSubspace supp)) u ≤ extGamma inp.E inp.H u
  rw [core.hEhat_eq]
  exact (extGamma_mono_subspace hd _ (augSubspace_mono le_rfl le_top) hu).1.trans
    (extGamma_aug_le_top hd inp.E inp.hKH core.S core.hS_mem core.Ymat
      (bandAugWPen inp.q) (bandAugWPen_pos inp.hq) hu)

lemma PriceFunc.ofExtSpace_aug_bot_eq {d : ℕ} (hd : 1 ≤ d)
    {inp : NodeInput d} (core : NodeCore d inp) {u : Fin d → ℝ} (hu : ∀ j, 1 ≤ u j) :
    (PriceFunc.ofExtSpace hd core.Ehat (augSubspace inp.K ⊥)).val u =
      (PriceFunc.ofExtSpace hd inp.E inp.K).val u := by
  change extGamma core.Ehat (augSubspace inp.K ⊥) u = extGamma inp.E inp.K u
  rw [core.hEhat_eq]
  exact extGamma_aug_eq_bot hd inp.E inp.K core.S core.Ymat
    (bandAugWPen inp.q) (bandAugWPen_pos inp.hq) hu

/-- Absolute constant upper-bounding `C_direct_lift * (2 + r)^15` on every direct small band
(`¬ IsLargeBandDim r`, so `bandL r < 2^10000` and `r ≤ 2^{2^10000}`). -/
noncomputable def C_direct_abs : ℝ :=
  C_direct_lift * ((2 + (2 : ℝ) ^ ((2 : ℝ) ^ (10000 : ℕ))) ^ (15 : ℕ))

lemma C_direct_abs_pos : 0 < C_direct_abs := by
  unfold C_direct_abs C_direct_lift C_direct_row
  positivity

lemma direct_small_starNorm_le_abs {r : ℕ} (hnot : ¬ IsLargeBandDim r) :
    C_direct_lift * ((2 + r : ℕ) : ℝ) ^ (15 : ℕ) ≤ C_direct_abs := by
  unfold C_direct_abs
  let tenK : ℕ := 10000
  have hlog : Nat.log 2 (bandL r) < tenK := lt_of_not_ge hnot
  have hL_lt : bandL r < 2 ^ tenK := by
    by_cases h0 : bandL r = 0
    · rw [h0]; exact pow_pos (by decide : 0 < 2) _
    · exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (bandL r)).trans_le
        (Nat.pow_le_pow_right (by decide) hlog)
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ tenK) := by
    have h2r : r ≤ 2 ^ (bandL r) := by
      have h1 : 2 * r ≤ 2 ^ (bandL r) := Nat.le_pow_clog Nat.one_lt_two (2 * r)
      omega
    calc (r : ℝ) ≤ ((2 ^ (bandL r) : ℕ) : ℝ) := by exact_mod_cast h2r
      _ = (2 : ℝ) ^ (bandL r : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((2 ^ tenK : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hL_lt.le)
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ tenK) := by
          congr 1; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hbase : ((2 + r : ℕ) : ℝ) ≤ 2 + (2 : ℝ) ^ ((2 : ℝ) ^ tenK) := by
    push_cast; linarith only [hr_le]
  have hC_nn : 0 ≤ C_direct_lift := by unfold C_direct_lift C_direct_row; norm_num
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 15) hC_nn

/-- For every large dimension `d` (`IsLargeBandDim d`) and every class `l` with `2^l ≤ d`,
`classB l = (1 + l)^{-4}` lies in `[d^{-1/32}, 1]`, meeting the exact hypothesis of `prop_local_single`
and `eq_projection_single`! -/
theorem classB_bounds {d l : ℕ} (hd : IsLargeBandDim d) (hl : 2 ^ l ≤ d) :
    (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l ∧ classB l ≤ 1 := by
  have hd2 : 2 ≤ d := q_pos_of_largeBandDim hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl1 : (1 : ℝ) ≤ ((1 + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + l)
  refine ⟨?_, ?_⟩
  · -- Show `((1 + l) : ℝ) ^ 128 ≤ d`, hence `d^{-1/32} ≤ (1 + l)^{-4}`!
    have h1l_le_L : 1 + l ≤ bandL d := by
      unfold bandL
      have hlt : 2 ^ l < 2 * d := by
        have hpos : 0 < 2 ^ l := Nat.one_le_pow l 2 (by decide)
        omega
      have hsucc := Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hlt)
      omega
    set k := Nat.log 2 (bandL d)
    have hk_ge : 10000 ≤ k := hd
    have hL_lt : bandL d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (bandL d)
    have h2k_le_L : 2 ^ k ≤ bandL d := by
      have hne : bandL d ≠ 0 := by
        have hL30 := bandL_ge_two_pow_30 hd; omega
      exact Nat.pow_log_le_self 2 hne
    have hdom : ∀ m : ℕ, 10000 ≤ m → 128 * (m + 1) + 2 ≤ 2 ^ m := by
      intro m hm
      let tenK : ℕ := 10000
      have hm' : tenK ≤ m := hm
      induction m, hm' using Nat.le_induction with
      | base =>
          have h1 : 128 * (tenK + 1) + 2 ≤ 2 ^ 21 := by decide
          exact h1.trans (Nat.pow_le_pow_right (by decide) (by decide : 21 ≤ tenK))
      | succ n hn ihn =>
          rw [pow_succ']
          have h2 : 128 ≤ 2 ^ n := (by decide : 128 ≤ 2 ^ 7).trans
            (Nat.pow_le_pow_right (by decide) (by dsimp only [tenK] at hn; omega))
          omega
    have hexp : 128 * (k + 1) ≤ bandL d - 2 := by
      have := hdom k hk_ge; omega
    have hL2 : 2 ≤ bandL d := by
      have hL30 := bandL_ge_two_pow_30 hd
      have h230 : 2 ≤ 2 ^ 30 := by decide
      omega
    have hpow_le_d : ((1 + l : ℕ) : ℝ) ^ (128 : ℕ) ≤ (d : ℝ) := by
      calc ((1 + l : ℕ) : ℝ) ^ (128 : ℕ)
          ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ (128 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (h1l_le_L.trans hL_lt.le)) 128
        _ = (2 : ℝ) ^ ((128 * (k + 1) : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast ((2 ^ (k + 1) : ℕ) : ℝ), Nat.cast_pow, Nat.cast_ofNat,
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ ((bandL d - 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexp)
        _ = (2 : ℝ) ^ (bandL d - 2 : ℝ) := by rw [Nat.cast_sub hL2]; norm_num
        _ ≤ (d : ℝ) := (two_pow_bandL_bounds hd2).1
    have h32 : ((1 + l : ℕ) : ℝ) ^ (4 : ℝ) ≤ (d : ℝ) ^ (1 / 32 : ℝ) := by
      have h1 : (((1 + l : ℕ) : ℝ) ^ (128 : ℝ)) ^ (1 / 32 : ℝ) ≤ (d : ℝ) ^ (1 / 32 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by simpa only [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hpow_le_d)
          (by norm_num)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show (128 : ℝ) * (1 / 32 : ℝ) = 4 by norm_num] at h1
      exact h1
    unfold classB
    rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℝ) by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, ← Real.rpow_natCast]; norm_num,
      show (-1 / 32 : ℝ) = -(1 / 32 : ℝ) by ring, Real.rpow_neg hd_pos.le]
    exact inv_anti₀ (by positivity) h32
  · unfold classB
    rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) by rfl]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hl1)

/-! ### Part 2: Sublinear Functionals, Conditional Jensen, Martingale Tower, & Factor-3 Comparison -/

/-- A nonnegative sublinear functional `f : (Fin d → ℝ) → ℝ` (satisfied by both `bandProjNorm`
and `dualNormK`). -/
structure SublinearFunc (d : ℕ) where
  toFun : (Fin d → ℝ) → ℝ
  nonneg : ∀ z, 0 ≤ toFun z
  zero : toFun 0 = 0
  add_le : ∀ z₁ z₂, toFun (z₁ + z₂) ≤ toFun z₁ + toFun z₂
  smul_nonneg : ∀ {c : ℝ}, 0 ≤ c → ∀ z, toFun (c • z) = c * toFun z

lemma SublinearFunc.sum_le {d : ℕ} {ι : Type*} (f : SublinearFunc d) (S : Finset ι)
    (v : ι → Fin d → ℝ) :
    f.toFun (∑ i ∈ S, v i) ≤ ∑ i ∈ S, f.toFun (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [f.zero]
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (f.add_le _ _).trans (add_le_add le_rfl ih)

noncomputable def bandProjNorm_sublinear {d m q k : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (supp : Finset (Fin k)) : SublinearFunc d where
  toFun := bandProjNorm E S Ymat supp
  nonneg := bandProjNorm_nonneg E S Ymat supp
  zero := by unfold bandProjNorm; simp
  add_le := fun z₁ z₂ => by
    let eS := supp.equivFin
    let g : (Fin d → ℝ) → Fin supp.card → ℝ := fun z idx =>
      dotProduct z (E.V.mulVec (S (fun c => Ymat c (eS.symm idx).1)))
    have hnorm : ∀ z, bandProjNorm E S Ymat supp z = l2Norm (g z) := fun z => by
      unfold bandProjNorm l2Norm l2NormSq g
      congr 1
      rw [← Finset.sum_coe_sort supp, ← Equiv.sum_comp eS.symm]
    rw [hnorm, hnorm, hnorm]
    have hadd : g (z₁ + z₂) = g z₁ + g z₂ := funext fun idx => add_dotProduct z₁ z₂ _
    rw [hadd]
    exact l2Norm_add_le_vec (g z₁) (g z₂)
  smul_nonneg := fun {c} hc z => by
    unfold bandProjNorm
    have hrew : (∑ a ∈ supp, (dotProduct (c • z) (E.V.mulVec (S (fun r => Ymat r a)))) ^ 2) =
        c ^ 2 * ∑ a ∈ supp, (dotProduct z (E.V.mulVec (S (fun r => Ymat r a)))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [smul_dotProduct, smul_eq_mul, mul_pow]
    rw [hrew, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

noncomputable def dualNormK_sublinear {d m : ℕ} {E : ExtSpace d m}
    {K : Submodule ℝ (Fin m → ℝ)} (hK : PosDefOnΛ E K) : SublinearFunc d where
  toFun := dualNormK E K
  nonneg := dualNormK_nonneg hK
  zero := dualNormK_zero hK
  add_le := dualNormK_add_le hK
  smul_nonneg := fun {c} hc z => by rw [dualNormK_smul hK, abs_of_nonneg hc]

/-- Exact law-mean of a single signed-coordinate point mass `Pi.single (i, s) 1`. -/
lemma dotProduct_lawMean_single {d : ℕ} (z : Fin d × Bool) (w : Fin d → ℝ) :
    dotProduct (lawMean (Pi.single z (1 : ℝ))) w = Feedback.Rule.sign z.2 * w z.1 := by
  rcases z with ⟨i, s⟩
  unfold dotProduct lawMean Feedback.Rule.sign
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Key identity: `mass ρ L * f(lawMean (posterior ν₀ z ρ L)) = f(∑ ω, (ρ ω * L ω) • lawMean (Pi.single (z ω) 1))`
for EVERY sublinear functional `f` and EVERY nonnegative likelihood `L`! -/
lemma mass_mul_sublinear_posterior {Ω : Type} [Fintype Ω] {d : ℕ}
    (ν₀ : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) {L : Ω → ℝ} (hL : ∀ ω, 0 ≤ L ω)
    (f : SublinearFunc d) :
    Feedback.mass ρ L * f.toFun (lawMean (Feedback.posterior ν₀ z ρ L)) =
      f.toFun (∑ ω : Ω, (ρ ω * L ω) • lawMean (Pi.single (z ω) (1 : ℝ))) := by
  have hm_nn : 0 ≤ Feedback.mass ρ L :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (hL ω)
  by_cases hm0 : Feedback.mass ρ L = 0
  · rw [hm0, zero_mul]
    have hzero : ∀ ω : Ω, ρ ω * L ω = 0 := fun ω =>
      le_antisymm
        ((Finset.single_le_sum (f := fun u => ρ u * L u)
          (fun u _ => mul_nonneg (hρ.1 u) (hL u)) (Finset.mem_univ ω)).trans_eq hm0)
        (mul_nonneg (hρ.1 ω) (hL ω))
    simp only [hzero, zero_smul, Finset.sum_const_zero, f.zero]
  · have hm_pos : 0 < Feedback.mass ρ L := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have hmean : lawMean (Feedback.posterior ν₀ z ρ L) =
        (Feedback.mass ρ L)⁻¹ • ∑ ω : Ω, (ρ ω * L ω) • lawMean (Pi.single (z ω) (1 : ℝ)) := by
      ext i
      unfold lawMean Feedback.posterior Feedback.flow
      simp only [hm0, ↓reduceIte, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
      rw [← sub_div, div_eq_inv_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rcases z ω with ⟨j, s⟩
      cases s <;> by_cases hji : j = i <;> simp_all [eq_comm]
    rw [hmean, f.smul_nonneg (inv_nonneg.mpr hm_pos.le), ← mul_assoc,
      mul_inv_cancel₀ hm_pos.ne', one_mul]

/-- Expected value of a sublinear functional `f(lawMean (posterior))` at `(hist, sc)` (either a
dyadic posterior or the terminal point mass `sc = .zero`). -/
noncomputable def scaleLawExp {Ω α : Type} [Fintype Ω] [Fintype α] {d : ℕ}
    (ρ τ : Ω → ℝ) (z : Ω → Fin d × Bool) (ν₀ : Fin d × Bool → ℝ)
    (hist : Ω → α) (sc : DyadicScale) (f : SublinearFunc d) : ℝ :=
  match sc with
  | .dyadic e =>
      ∑ h : α, ∑ s : Fin (2 ^ e),
        Feedback.mass ρ (Feedback.likelihood hist h τ e s) *
          f.toFun (lawMean (Feedback.posterior ν₀ z ρ (Feedback.likelihood hist h τ e s)))
  | .zero =>
      ∑ ω : Ω, ρ ω * f.toFun (lawMean (Pi.single (z ω) (1 : ℝ)))

lemma scaleLawExp_nonneg {Ω α : Type} [Fintype Ω] [Fintype α] {d : ℕ}
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) (τ : Ω → ℝ) (z : Ω → Fin d × Bool)
    (ν₀ : Fin d × Bool → ℝ) (hist : Ω → α) (sc : DyadicScale) (f : SublinearFunc d) :
    0 ≤ scaleLawExp ρ τ z ν₀ hist sc f := by
  cases sc with
  | zero => exact Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (f.nonneg _)
  | dyadic e =>
      exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun s _ =>
        mul_nonneg (Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (Feedback.likelihood_nn hist h τ e s ω))
          (f.nonneg _)

/-- **Elementary Conditional Jensen (`scaleLawExp_mono_coarser`)**:
if `hist₁` is coarser than `hist₂` (meaning `hist₁ = proj ∘ hist₂`) and `sc₁ ≤ sc₂` (either
`.dyadic e₁ ≤ .dyadic e₂` with `e₁ ≤ e₂`, or `sc₂ = .zero`), then
`scaleLawExp ... hist₁ sc₁ f ≤ scaleLawExp ... hist₂ sc₂ f` for EVERY sublinear functional `f`! -/
theorem scaleLawExp_mono_coarser {Ω α₁ α₂ : Type} [Fintype Ω] [Fintype α₁] [Fintype α₂] {d : ℕ}
    {ρ : Ω → ℝ} (hρ : IsProbVec ρ) (τ : Ω → ℝ) (z : Ω → Fin d × Bool)
    (ν₀ : Fin d × Bool → ℝ) (f : SublinearFunc d)
    (hist₁ : Ω → α₁) (hist₂ : Ω → α₂) (proj : α₂ → α₁) (hproj : ∀ ω, proj (hist₂ ω) = hist₁ ω)
    {sc₁ sc₂ : DyadicScale}
    (hsc : match sc₁, sc₂ with
      | .dyadic e₁, .dyadic e₂ => e₁ ≤ e₂
      | .dyadic _, .zero => True
      | .zero, .zero => True
      | .zero, .dyadic _ => False) :
    scaleLawExp ρ τ z ν₀ hist₁ sc₁ f ≤ scaleLawExp ρ τ z ν₀ hist₂ sc₂ f := by
  classical
  cases sc₁ with
  | zero =>
      cases sc₂ with
      | zero => exact le_rfl
      | dyadic _ => exact hsc.elim
  | dyadic e₁ =>
      cases sc₂ with
      | zero =>
          unfold scaleLawExp
          simp_rw [mass_mul_sublinear_posterior ν₀ z hρ (Feedback.likelihood_nn _ _ _ _ _) f]
          calc ∑ h : α₁, ∑ s : Fin (2 ^ e₁),
                f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₁ h τ e₁ s ω) •
                  lawMean (Pi.single (z ω) (1 : ℝ)))
              ≤ ∑ h : α₁, ∑ s : Fin (2 ^ e₁), ∑ ω : Ω,
                  f.toFun ((ρ ω * Feedback.likelihood hist₁ h τ e₁ s ω) •
                    lawMean (Pi.single (z ω) (1 : ℝ))) :=
                Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => f.sum_le Finset.univ _
            _ = ∑ ω : Ω, ∑ h : α₁, ∑ s : Fin (2 ^ e₁),
                  (ρ ω * Feedback.likelihood hist₁ h τ e₁ s ω) *
                    f.toFun (lawMean (Pi.single (z ω) (1 : ℝ))) := by
                simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 ^ e₁))))]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun h _ =>
                  Finset.sum_congr rfl fun s _ =>
                    f.smul_nonneg (mul_nonneg (hρ.1 ω) (Feedback.likelihood_nn hist₁ h τ e₁ s ω)) _
            _ = ∑ ω : Ω, ρ ω * f.toFun (lawMean (Pi.single (z ω) (1 : ℝ))) := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [Finset.sum_eq_single (hist₁ ω)]
                · simp only [Feedback.likelihood, ↓reduceIte, mul_assoc, ← Finset.mul_sum,
                    ← Finset.sum_mul, hatWeight_sum_one, one_mul]
                · intro h _ hne
                  exact Finset.sum_eq_zero fun s _ => by
                    simp [Feedback.likelihood, Ne.symm hne]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
      | dyadic e₂ =>
          have hle : e₁ ≤ e₂ := hsc
          unfold scaleLawExp
          simp_rw [mass_mul_sublinear_posterior ν₀ z hρ (Feedback.likelihood_nn _ _ _ _ _) f]
          -- Express each coarse vector `S₁(h₁, u₁)` as a nonnegative weighted sum of fine vectors `S₂(h₂, u₂)`:
          have hdecomp : ∀ (h₁ : α₁) (u₁ : Fin (2 ^ e₁)),
              (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₁ h₁ τ e₁ u₁ ω) •
                lawMean (Pi.single (z ω) (1 : ℝ))) =
              ∑ h₂ ∈ Finset.univ.filter (fun h₂ : α₂ => proj h₂ = h₁), ∑ u₂ : Fin (2 ^ e₂),
                hatWeight e₁ (dyadicNode e₂ u₂) u₁ •
                  ∑ ω : Ω, (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω) •
                    lawMean (Pi.single (z ω) (1 : ℝ)) := fun h₁ u₁ => by
            simp_rw [Finset.smul_sum, smul_smul]
            trans ∑ ω : Ω, ∑ h₂ ∈ Finset.univ.filter (fun h₂ : α₂ => proj h₂ = h₁),
                ∑ u₂ : Fin (2 ^ e₂),
                  (hatWeight e₁ (dyadicNode e₂ u₂) u₁ * (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω)) •
                    lawMean (Pi.single (z ω) (1 : ℝ))
            · refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hh : hist₁ ω = h₁
              · have hmem : hist₂ ω ∈ Finset.univ.filter (fun h₂ : α₂ => proj h₂ = h₁) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj ω).trans hh⟩
                rw [Finset.sum_eq_single (hist₂ ω)
                  (fun h₂ _ hne => Finset.sum_eq_zero fun u₂ _ => by
                    simp [Feedback.likelihood, Ne.symm hne])
                  (fun hm => (hm hmem).elim)]
                simp only [Feedback.likelihood, hh, ↓reduceIte, ← Finset.sum_smul]
                congr 1
                have hck := hatWeight_chapman_kolmogorov hle (τ ω) u₁
                calc ρ ω * hatWeight e₁ (τ ω) u₁
                    = ρ ω * ∑ u₂ : Fin (2 ^ e₂), hatWeight e₂ (τ ω) u₂ * hatWeight e₁ (dyadicNode e₂ u₂) u₁ := by rw [hck]
                  _ = ∑ u₂ : Fin (2 ^ e₂), hatWeight e₁ (dyadicNode e₂ u₂) u₁ * (ρ ω * hatWeight e₂ (τ ω) u₂) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₂ _ => by ring
              · rw [show Feedback.likelihood hist₁ h₁ τ e₁ u₁ ω = 0 by simp [Feedback.likelihood, hh],
                  mul_zero, zero_smul]
                symm
                refine Finset.sum_eq_zero fun h₂ hh₂ => Finset.sum_eq_zero fun u₂ _ => ?_
                have hne : hist₂ ω ≠ h₂ := fun heq => hh (by rw [← hproj ω, heq, (Finset.mem_filter.mp hh₂).2])
                simp [Feedback.likelihood, hne]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_comm
          calc ∑ h₁ : α₁, ∑ u₁ : Fin (2 ^ e₁),
                f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₁ h₁ τ e₁ u₁ ω) •
                  lawMean (Pi.single (z ω) (1 : ℝ)))
              ≤ ∑ h₁ : α₁, ∑ u₁ : Fin (2 ^ e₁),
                  ∑ h₂ ∈ Finset.univ.filter (fun h₂ : α₂ => proj h₂ = h₁), ∑ u₂ : Fin (2 ^ e₂),
                    hatWeight e₁ (dyadicNode e₂ u₂) u₁ *
                      f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω) •
                        lawMean (Pi.single (z ω) (1 : ℝ))) := by
                refine Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun u₁ _ => ?_
                rw [hdecomp h₁ u₁]
                refine (f.sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_)
                refine (f.sum_le _ _).trans (Finset.sum_le_sum fun u₂ _ => ?_)
                rw [f.smul_nonneg (hatWeight_nonneg _ _ _)]
            _ = ∑ h₁ : α₁, ∑ h₂ ∈ Finset.univ.filter (fun h₂ : α₂ => proj h₂ = h₁), ∑ u₂ : Fin (2 ^ e₂),
                  (∑ u₁ : Fin (2 ^ e₁), hatWeight e₁ (dyadicNode e₂ u₂) u₁) *
                    f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω) •
                      lawMean (Pi.single (z ω) (1 : ℝ))) := by
                refine Finset.sum_congr rfl fun h₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h₂ _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u₂ _ => (Finset.sum_mul ..).symm
            _ = ∑ h₂ : α₂, ∑ u₂ : Fin (2 ^ e₂),
                  f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω) •
                    lawMean (Pi.single (z ω) (1 : ℝ))) := by
                simp_rw [hatWeight_sum_one, one_mul]
                exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                  (g := proj) (fun _ _ => Finset.mem_univ _)
                  (fun h₂ => ∑ u₂ : Fin (2 ^ e₂),
                    f.toFun (∑ ω : Ω, (ρ ω * Feedback.likelihood hist₂ h₂ τ e₂ u₂ ω) •
                      lawMean (Pi.single (z ω) (1 : ℝ))))

/-- Connecting `extHatFiltration` expectation of `f (lawMean (μ t x))` to `scaleLawExp`! -/
theorem extHat_expect_sublinear_eq_scaleLawExp {Ω : Type} [Fintype Ω] {d T : ℕ}
    {P : Fin T → Type} [∀ i, Fintype (P i)]
    (ν₀ : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (τ : Ω → ℝ) (e : Fin T → ℕ)
    (he : ∀ i : Fin T, ∀ h : i.val + 1 < T, e i ≤ e ⟨i.val + 1, h⟩)
    (pfx : ∀ i, Ω → P i)
    (href : ∀ (i : Fin T) (h : i.val + 1 < T) (ω u : Ω),
      pfx ⟨i.val + 1, h⟩ u = pfx ⟨i.val + 1, h⟩ ω → pfx i u = pfx i ω)
    (f : SublinearFunc d) (t : Fin (T + 1)) :
    let F := extHatFiltration ρ hρ τ e pfx href
    let μ : Fin (T + 1) → Ω × NodeTuple e → Fin d × Bool → ℝ := fun k x =>
      if h : k.val < T then
        let i : Fin T := ⟨k.val, h⟩
        Feedback.posterior ν₀ z ρ (Feedback.likelihood (pfx i) (pfx i x.1) τ (e i) (x.2 i))
      else Pi.single (z x.1) 1
    (∑ x : Ω × NodeTuple e, F.p x * f.toFun (lawMean (μ t x))) =
      if h : t.val < T then
        let i : Fin T := ⟨t.val, h⟩
        scaleLawExp ρ τ z ν₀ (pfx i) (.dyadic (e i)) f
      else
        scaleLawExp ρ τ z ν₀ id .zero f := by
  classical
  intro F μ
  by_cases ht : t.val < T
  · rw [dite_eq_left ht]
    let i : Fin T := ⟨t.val, ht⟩
    unfold scaleLawExp
    have hpart : (Finset.univ : Finset (Ω × NodeTuple e)) =
        (Finset.univ : Finset (P i × Fin (2 ^ e i))).biUnion
          (fun ps => Finset.univ.filter fun x : Ω × NodeTuple e => pfx i x.1 = ps.1 ∧ x.2 i = ps.2) := by
      ext x; simp
    have hdisj : ((Finset.univ : Finset (P i × Fin (2 ^ e i))) : Set (P i × Fin (2 ^ e i))).PairwiseDisjoint
        (fun ps : P i × Fin (2 ^ e i) => Finset.univ.filter fun x : Ω × NodeTuple e => pfx i x.1 = ps.1 ∧ x.2 i = ps.2) := by
      intro ps₁ _ ps₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (a1.1.symm.trans a2.1) (a1.2.symm.trans a2.2))
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Ω × NodeTuple e => pfx i x.1 = p ∧ x.2 i = s),
        F.p x * f.toFun (lawMean (μ t x)) =
          (ρ x.1 * hatChainProb τ e x.1 x.2) *
            f.toFun (lawMean (Feedback.posterior ν₀ z ρ (Feedback.likelihood (pfx i) p τ (e i) s))) := fun x hx => by
      obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp hx).2
      dsimp only [μ]; rw [dite_eq_left ht]
      change (ρ x.1 * hatChainProb τ e x.1 x.2) *
        f.toFun (lawMean (Feedback.posterior ν₀ z ρ (Feedback.likelihood (pfx i) (pfx i x.1) τ (e i) (x.2 i)))) = _
      rw [hp, hs]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    unfold Feedback.mass
    simpa only [mul_one] using Feedback.cell_average ρ τ e he pfx i p s (fun _ => 1)
  · rw [dite_eq_right ht]
    unfold scaleLawExp
    have hmu : ∀ x, μ t x = Pi.single (z x.1) 1 := fun x => by dsimp only [μ]; rw [dite_eq_right ht]
    simp_rw [hmu]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change ∑ J : NodeTuple e, (ρ ω * hatChainProb τ e ω J) * f.toFun (lawMean (Pi.single (z ω) 1)) = _
    rw [← Finset.sum_mul, ← Finset.mul_sum, hatChainProb_sum_one, mul_one]

/-- Exact pairing identity between `extHatFiltration` at stage `i` and `hatInterp (.dyadic (e i))`:
if `vec : Ω → ℝ → Fin d → ℝ` depends on `ω` ONLY through `pfx i ω`, then
`E_{extHat}[dotProduct (lawMean (μ i)) (vec ω (dyadicNode (e i) (J i)))] =
 E_ρ[dotProduct (lawMean (Pi.single (z ω) 1)) (hatInterp (.dyadic (e i)) (vec ω) (τ ω))]`! -/
theorem extHat_pairing_eq_hatInterp {Ω : Type} [Fintype Ω] {d T : ℕ}
    {P : Fin T → Type} [∀ i, Fintype (P i)]
    (ν₀ : Fin d × Bool → ℝ) (z : Ω → Fin d × Bool)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    (τ : Ω → ℝ) (e : Fin T → ℕ)
    (he : ∀ i : Fin T, ∀ h : i.val + 1 < T, e i ≤ e ⟨i.val + 1, h⟩)
    (pfx : ∀ i, Ω → P i)
    (href : ∀ (i : Fin T) (h : i.val + 1 < T) (ω u : Ω),
      pfx ⟨i.val + 1, h⟩ u = pfx ⟨i.val + 1, h⟩ ω → pfx i u = pfx i ω)
    (i : Fin T)
    (vec : Ω → ℝ → Fin d → ℝ)
    (hvec_pfx : ∀ ω₁ ω₂, pfx i ω₁ = pfx i ω₂ → ∀ x, vec ω₁ x = vec ω₂ x) :
    let F := extHatFiltration ρ hρ τ e pfx href
    let μ_i : Ω × NodeTuple e → Fin d × Bool → ℝ := fun x =>
      Feedback.posterior ν₀ z ρ (Feedback.likelihood (pfx i) (pfx i x.1) τ (e i) (x.2 i))
    (∑ x : Ω × NodeTuple e, F.p x * dotProduct (lawMean (μ_i x)) (vec x.1 (dyadicNode (e i) (x.2 i)))) =
      ∑ ω : Ω, ρ ω * dotProduct (lawMean (Pi.single (z ω) (1 : ℝ)))
        (hatInterp (.dyadic (e i)) (vec ω) (τ ω)) := by
  classical
  intro F μ_i
  have hpart : (Finset.univ : Finset (Ω × NodeTuple e)) =
      (Finset.univ : Finset (P i × Fin (2 ^ e i))).biUnion
        (fun ps => Finset.univ.filter fun x : Ω × NodeTuple e => pfx i x.1 = ps.1 ∧ x.2 i = ps.2) := by
    ext x; simp
  have hdisj : ((Finset.univ : Finset (P i × Fin (2 ^ e i))) : Set (P i × Fin (2 ^ e i))).PairwiseDisjoint
      (fun ps : P i × Fin (2 ^ e i) => Finset.univ.filter fun x : Ω × NodeTuple e => pfx i x.1 = ps.1 ∧ x.2 i = ps.2) := by
    intro ps₁ _ ps₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    exact hne (Prod.ext (a1.1.symm.trans a2.1) (a1.2.symm.trans a2.2))
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type]
  -- Evaluate each `(p, s)` cell using `cell_average` + exact formula for `mass * lawMean (posterior)`!
  have hcell : ∀ (p : P i) (s : Fin (2 ^ e i)),
      (∑ x ∈ Finset.univ.filter (fun x : Ω × NodeTuple e => pfx i x.1 = p ∧ x.2 i = s),
        F.p x * dotProduct (lawMean (μ_i x)) (vec x.1 (dyadicNode (e i) (x.2 i)))) =
      ∑ ω : Ω, ρ ω * Feedback.likelihood (pfx i) p τ (e i) s ω *
        dotProduct (lawMean (Pi.single (z ω) (1 : ℝ))) (vec ω (dyadicNode (e i) s)) := fun p s => by
    by_cases hne : ∃ ω₀ : Ω, pfx i ω₀ = p
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : Ω × NodeTuple e => pfx i x.1 = p ∧ x.2 i = s),
          F.p x * dotProduct (lawMean (μ_i x)) (vec x.1 (dyadicNode (e i) (x.2 i))) =
            (ρ x.1 * hatChainProb τ e x.1 x.2) *
              dotProduct (lawMean (Feedback.posterior ν₀ z ρ (Feedback.likelihood (pfx i) p τ (e i) s)))
                (vec ω₀ (dyadicNode (e i) s)) := fun x hx => by
        obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp hx).2
        dsimp only [μ_i]
        rw [hp, hs, hvec_pfx x.1 ω₀ (hp.trans hω₀.symm)]
        rfl
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      have hmass := Feedback.cell_average ρ τ e he pfx i p s (fun _ => 1)
      simp only [mul_one] at hmass
      rw [hmass]
      let L := Feedback.likelihood (pfx i) p τ (e i) s
      have hm_nn : 0 ≤ Feedback.mass ρ L :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (hρ.1 ω) (Feedback.likelihood_nn _ _ _ _ _ ω)
      by_cases hm0 : Feedback.mass ρ L = 0
      · have hzero : ∀ ω : Ω, ρ ω * L ω = 0 := fun ω =>
          le_antisymm
            ((Finset.single_le_sum (f := fun u => ρ u * L u)
              (fun u _ => mul_nonneg (hρ.1 u) (Feedback.likelihood_nn _ _ _ _ _ u))
              (Finset.mem_univ ω)).trans_eq hm0)
            (mul_nonneg (hρ.1 ω) (Feedback.likelihood_nn _ _ _ _ _ ω))
        change Feedback.mass ρ L * _ = ∑ ω : Ω, ρ ω * L ω * _
        rw [hm0, zero_mul]
        exact (Finset.sum_eq_zero fun ω _ => by rw [hzero ω, zero_mul]).symm
      · have hmean : Feedback.mass ρ L • lawMean (Feedback.posterior ν₀ z ρ L) =
            ∑ ω : Ω, (ρ ω * L ω) • lawMean (Pi.single (z ω) (1 : ℝ)) := by
          ext j
          unfold lawMean Feedback.posterior Feedback.flow
          simp only [hm0, ↓reduceIte, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
          rw [← sub_div, mul_div_cancel₀ _ hm0, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rcases z ω with ⟨r, b⟩
          cases b
          · by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, Ne.symm hrj]
          · by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, Ne.symm hrj]
        change Feedback.mass ρ L * dotProduct (lawMean (Feedback.posterior ν₀ z ρ L)) (vec ω₀ (dyadicNode (e i) s)) = _
        rw [← smul_eq_mul, ← smul_dotProduct, hmean, sum_dotProduct]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        by_cases hωp : pfx i ω = p
        · rw [hvec_pfx ω ω₀ (hωp.trans hω₀.symm)]
        · have hL0 : L ω = 0 := by simp [L, Feedback.likelihood, hωp]
          simp [L, hL0]
    · push Not at hne
      have hemp : Finset.univ.filter (fun x : Ω × NodeTuple e => pfx i x.1 = p ∧ x.2 i = s) = ∅ := by
        ext x; simp [hne x.1]
      rw [hemp, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun ω _ => by simp [Feedback.likelihood, hne ω]).symm
  simp_rw [hcell]
  trans ∑ ω : Ω, ∑ p : P i, ∑ s : Fin (2 ^ e i),
      ρ ω * Feedback.likelihood (pfx i) p τ (e i) s ω *
        dotProduct (lawMean (Pi.single (z ω) (1 : ℝ))) (vec ω (dyadicNode (e i) s))
  · have hswap1 : ∀ p : P i,
        (∑ s : Fin (2 ^ e i), ∑ ω : Ω,
          ρ ω * Feedback.likelihood (pfx i) p τ (e i) s ω *
            dotProduct (lawMean (Pi.single (z ω) (1 : ℝ))) (vec ω (dyadicNode (e i) s))) =
        ∑ ω : Ω, ∑ s : Fin (2 ^ e i),
          ρ ω * Feedback.likelihood (pfx i) p τ (e i) s ω *
            dotProduct (lawMean (Pi.single (z ω) (1 : ℝ))) (vec ω (dyadicNode (e i) s)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (pfx i ω)]
    · simp only [Feedback.likelihood, ↓reduceIte, hatInterp, hatInterpDyadic, dotProduct_sum,
        dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    · intro p _ hne
      exact Finset.sum_eq_zero fun s _ => by simp [Feedback.likelihood, Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Martingale tower identity at ANY stopping time `σ ≤ endIdx`:
if `v : Ω → Fin d → ℝ` is `ℱ_σ`-adapted (`∀ t, ∀ x y, σ x = t → y ∈ F.atom t x → v y = v x`),
then `E[dotProduct (lawMean (μ endIdx)) v] = E[dotProduct (lawMean (μ σ)) v]`! -/
theorem martingale_tower_dot {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → Fin d × Bool → ℝ}
    (hM : IsLawMartingale F μ)
    (endIdx : Fin (T + 1)) (σ : Ω → Fin (T + 1))
    (hσ_stop : IsStoppingTime F σ) (hσ_le : ∀ ω, σ ω ≤ endIdx)
    (v : Ω → Fin d → ℝ)
    (hv_ad : ∀ (t : Fin (T + 1)) (ω₁ ω₂ : Ω), σ ω₁ = t → ω₂ ∈ F.atom t ω₁ → v ω₂ = v ω₁) :
    ∑ ω : Ω, F.p ω * dotProduct (lawMean (μ endIdx ω)) (v ω) =
      ∑ ω : Ω, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (v ω) := by
  classical
  -- Multi-step martingale identity on any atom `F.atom t ω₀` for `t ≤ endIdx`:
  have hmart_le : ∀ (t : Fin (T + 1)), t ≤ endIdx → ∀ (ω₀ : Ω) (a : Fin d × Bool),
      ∑ ω ∈ F.atom t ω₀, F.p ω * μ endIdx ω a =
        ∑ ω ∈ F.atom t ω₀, F.p ω * μ t ω a := by
    have hstep_rev : ∀ (k : ℕ) (hk : k ≤ endIdx.1) (ω₀ : Ω) (a : Fin d × Bool),
        ∑ ω ∈ F.atom ⟨endIdx.1 - k, by omega⟩ ω₀, F.p ω * μ endIdx ω a =
          ∑ ω ∈ F.atom ⟨endIdx.1 - k, by omega⟩ ω₀, F.p ω * μ ⟨endIdx.1 - k, by omega⟩ ω a := by
      intro k
      induction k with
      | zero =>
          intro _ ω₀ a
          have heq : (⟨endIdx.1 - 0, by omega⟩ : Fin (T + 1)) = endIdx := Fin.ext (by simp)
          rw [heq]
      | succ k ih =>
          intro hk ω₀ a
          let t : Fin T := ⟨endIdx.1 - (k + 1), by have := endIdx.2; omega⟩
          have ht_eq : (⟨endIdx.1 - (k + 1), by omega⟩ : Fin (T + 1)) = t.castSucc := rfl
          have ht1_eq : (⟨endIdx.1 - k, by omega⟩ : Fin (T + 1)) = t.succ := Fin.ext (by simp only [Fin.val_succ, t]; omega)
          rw [ht_eq]
          let A := F.atom t.castSucc ω₀
          let subAtoms : Finset (Finset Ω) := A.image (F.atom t.succ)
          have hsub_le : ∀ x ∈ A, F.atom t.succ x ⊆ A := fun x hx => by
            have h1 := F.atom_refine t x
            rwa [F.atom_eq t.castSucc ω₀ x hx] at h1
          have hpart : A = subAtoms.biUnion id := by
            ext x; simp only [Finset.mem_biUnion, id_eq, subAtoms, Finset.mem_image]
            exact ⟨fun hx => ⟨F.atom t.succ x, ⟨x, hx, rfl⟩, F.atom_mem t.succ x⟩,
              fun ⟨_, ⟨x₁, hx₁, rfl⟩, hx⟩ => hsub_le x₁ hx₁ hx⟩
          have hdisj : (subAtoms : Set (Finset Ω)).PairwiseDisjoint id := by
            intro B₁ hB₁ B₂ hB₂ hne
            rcases Finset.mem_image.mp hB₁ with ⟨x₁, _, rfl⟩
            rcases Finset.mem_image.mp hB₂ with ⟨x₂, _, rfl⟩
            change Disjoint (F.atom t.succ x₁) (F.atom t.succ x₂)
            rw [Finset.disjoint_left]; intro x h1 h2
            exact hne ((F.atom_eq t.succ x₁ x h1).symm.trans (F.atom_eq t.succ x₂ x h2))
          have hmid : ∑ ω ∈ A, F.p ω * μ endIdx ω a = ∑ ω ∈ A, F.p ω * μ t.succ ω a := by
            rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun B hB => ?_
            rcases Finset.mem_image.mp hB with ⟨x₁, _, rfl⟩
            simp only [id_eq]
            simpa only [ht1_eq] using ih (by omega) x₁ a
          rw [hmid]
          -- One-step martingale identity from `hM.mart`:
          have hconst_t : ∀ ω ∈ A, μ t.castSucc ω a = μ t.castSucc ω₀ a := fun ω hω =>
            congrFun (hM.adapted t.castSucc ω₀ ω hω) a
          have h1 := hM.mart t ω₀ a
          calc ∑ ω ∈ A, F.p ω * μ t.succ ω a
              = (∑ ω ∈ A, F.p ω) * μ t.castSucc ω₀ a := h1.symm
            _ = ∑ ω ∈ A, F.p ω * μ t.castSucc ω₀ a := Finset.sum_mul ..
            _ = ∑ ω ∈ A, F.p ω * μ t.castSucc ω a :=
                Finset.sum_congr rfl fun ω hω => by rw [hconst_t ω hω]
    intro t ht ω₀ a
    have hEq : (⟨endIdx.1 - (endIdx.1 - t.1), by omega⟩ : Fin (T + 1)) = t :=
      Fin.ext (by dsimp only; have : t.1 ≤ endIdx.1 := ht; omega)
    simpa only [hEq] using hstep_rev (endIdx.1 - t.1) (Nat.sub_le _ _) ω₀ a
  -- Partition `Finset.univ` by `t = σ ω`:
  have hpartT : (Finset.univ : Finset Ω) =
      (Finset.univ : Finset (Fin (T + 1))).biUnion (fun t => Finset.univ.filter fun ω => σ ω = t) := by
    ext ω; simp
  have hdisjT : ((Finset.univ : Finset (Fin (T + 1))) : Set (Fin (T + 1))).PairwiseDisjoint
      (fun t => Finset.univ.filter fun ω => σ ω = t) := by
    intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpartT, Finset.sum_biUnion hdisjT, Finset.sum_biUnion hdisjT]
  refine Finset.sum_congr rfl fun t _ => ?_
  let S := Finset.univ.filter fun ω : Ω => σ ω = t
  let atoms : Finset (Finset Ω) := S.image (F.atom t)
  have hsub_S : ∀ x ∈ S, F.atom t x ⊆ S := fun x hx y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hσ_stop t x y hy).mp (Finset.mem_filter.mp hx).2⟩
  have hpartS : S = atoms.biUnion id := by
    ext x; simp only [Finset.mem_biUnion, id_eq, atoms, Finset.mem_image]
    exact ⟨fun hx => ⟨F.atom t x, ⟨x, hx, rfl⟩, F.atom_mem t x⟩,
      fun ⟨_, ⟨x₁, hx₁, rfl⟩, hx⟩ => hsub_S x₁ hx₁ hx⟩
  have hdisjS : (atoms : Set (Finset Ω)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨x₂, _, rfl⟩
    change Disjoint (F.atom t x₁) (F.atom t x₂)
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((F.atom_eq t x₁ x h1).symm.trans (F.atom_eq t x₂ x h2))
  change ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ endIdx ω)) (v ω) =
    ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (v ω)
  rw [hpartS, Finset.sum_biUnion hdisjS, Finset.sum_biUnion hdisjS]
  refine Finset.sum_congr rfl fun B hB => ?_
  rcases Finset.mem_image.mp hB with ⟨x₁, hx₁, rfl⟩
  have hx₁_eq : σ x₁ = t := (Finset.mem_filter.mp hx₁).2
  have ht_le : t ≤ endIdx := hx₁_eq ▸ hσ_le x₁
  have hconst_v : ∀ ω ∈ F.atom t x₁, v ω = v x₁ := fun ω hω => hv_ad t x₁ ω hx₁_eq hω
  have hconst_σ : ∀ ω ∈ F.atom t x₁, σ ω = t := fun ω hω => (hσ_stop t x₁ ω hω).mp hx₁_eq
  simp only [id_eq]
  calc ∑ ω ∈ F.atom t x₁, F.p ω * dotProduct (lawMean (μ endIdx ω)) (v ω)
      = ∑ ω ∈ F.atom t x₁, F.p ω * dotProduct (lawMean (μ endIdx ω)) (v x₁) :=
        Finset.sum_congr rfl fun ω hω => by rw [hconst_v ω hω]
    _ = ∑ i : Fin d, (∑ ω ∈ F.atom t x₁, F.p ω * (μ endIdx ω (i, true) - μ endIdx ω (i, false))) * v x₁ i := by
        simp only [dotProduct, lawMean, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ i : Fin d, (∑ ω ∈ F.atom t x₁, F.p ω * (μ t ω (i, true) - μ t ω (i, false))) * v x₁ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hmart_le t ht_le x₁ (i, true), hmart_le t ht_le x₁ (i, false)]
    _ = ∑ ω ∈ F.atom t x₁, F.p ω * dotProduct (lawMean (μ t ω)) (v x₁) := by
        simp only [dotProduct, lawMean, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ ω ∈ F.atom t x₁, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (v ω) :=
        Finset.sum_congr rfl fun ω hω => by rw [hconst_σ ω hω, hconst_v ω hω]

/-- **Generalized Factor-3 Comparison (`hatChainProb_factor3_any`)**:
for ANY `i : Fin m_st` and `k : Fin (m_st + 1)` with `i.1 < k.1` (including non-adjacent stages
AND `k = Fin.last m_st`!), ANY node choice `uStar : Ω₀ → ℝ → Fin (2 ^ hExp i)` satisfying
`(1 / 3 : ℝ) ≤ hatWeight (hExp i) (stageTime k) (uStar ω (stageTime k))` whenever `0 < ρ ω * hatChainProb`,
and ANY nonnegative function `g` depending only on `(ω, stageTime k, u)` (or even `(ω, J_{≥ k}, u)`):
`E[g ω J_{≥ k} (uStar ω (stageTime k))] ≤ 3 * E[g ω J_{≥ k} (J i)]`! -/
theorem hatChainProb_factor3_any {Ω₀ : Type*} [Fintype Ω₀] {m_st : ℕ}
    {ρ : Ω₀ → ℝ} (hρ : ρ ∈ ProbSimplex Ω₀)
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (he : ∀ r : Fin m_st, ∀ h : r.1 + 1 < m_st, hExp r ≤ hExp ⟨r.1 + 1, h⟩)
    (i : Fin m_st) (k : Fin (m_st + 1)) (hik : i.1 < k.1)
    (uStar : Ω₀ → ℝ → Fin (2 ^ hExp i))
    (huStar_ge : ∀ (ω : Ω₀) (J : NodeTuple hExp),
      0 < ρ ω * hatChainProb τVal hExp ω J →
      (1 / 3 : ℝ) ≤ hatWeight (hExp i) (stageTime τVal hExp ω J k)
        (uStar ω (stageTime τVal hExp ω J k)))
    (g : Ω₀ → (∀ r : { r : Fin m_st // k.1 ≤ r.1 }, Fin (2 ^ hExp r.1)) → Fin (2 ^ hExp i) → ℝ)
    (hg_nn : ∀ ω tail u, 0 ≤ g ω tail u) :
    (∑ x : Ω₀ × NodeTuple hExp,
        ρ x.1 * hatChainProb τVal hExp x.1 x.2 *
          g x.1 (fun r => x.2 r.1) (uStar x.1 (stageTime τVal hExp x.1 x.2 k))) ≤
      3 * ∑ x : Ω₀ × NodeTuple hExp,
        ρ x.1 * hatChainProb τVal hExp x.1 x.2 *
          g x.1 (fun r => x.2 r.1) (x.2 i) := by
  classical
  -- Helper: Chapman–Kolmogorov collapse of a prefix chain from `a` to `b` (`a < b ≤ m_st`)!
  -- Specifically, for fixed `ω` and `tail : ∀ r : {r // k.1 ≤ r.1}, Fin (2 ^ hExp r.1)`,
  -- let `tK` be the fixed value of `stageTime k`:
  let TailType := ∀ r : { r : Fin m_st // k.1 ≤ r.1 }, Fin (2 ^ hExp r.1)
  let HeadType := ∀ r : Fin k.1, Fin (2 ^ hExp ⟨r.1, by have := k.2; omega⟩)
  let splitK : NodeTuple hExp ≃ HeadType × TailType :=
    { toFun := fun J => (fun r => J ⟨r.1, by have := k.2; omega⟩, fun r => J r.1)
      invFun := fun ht r =>
        if h : r.1 < k.1 then ht.1 ⟨r.1, h⟩ else ht.2 ⟨r, Nat.le_of_not_lt h⟩
      left_inv := fun J => funext fun r => by dsimp only; split_ifs <;> rfl
      right_inv := fun ht => Prod.ext
        (funext fun r => by dsimp only; rw [dite_eq_left r.2])
        (funext fun r => by dsimp only; rw [dite_eq_right (not_lt.mpr r.2)]) }
  have he_le : ∀ {a b : Fin m_st}, a.1 ≤ b.1 → hExp a ≤ hExp b := by
    intro a b hab
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    have hle : av ≤ bv := hab
    induction hle with
    | refl => exact le_rfl
    | @step m hlm ih => exact (ih (by omega) hlm).trans (he ⟨m, by omega⟩ hb)
  -- Marginal of `J i` inside `HeadType` (for fixed `ω` and `tail`) is `hatWeight (hExp i) tK u`!
  have hhead_marg : ∀ (ω : Ω₀) (tail : TailType) (u : Fin (2 ^ hExp i)),
      let tK : ℝ := if hk : k.1 < m_st then dyadicNode (hExp ⟨k.1, hk⟩) (tail ⟨⟨k.1, hk⟩, le_rfl⟩) else τVal ω
      (∑ head ∈ Finset.univ.filter (fun head : HeadType => head ⟨i.1, hik⟩ = u),
        ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
          (head r)) =
        hatWeight (hExp i) tK u := by
    intro ω tail u tK
    -- Induct on `n : ℕ` (`i.1 + 1 ≤ n ≤ k.1`) for the suffix product from `0` to `n - 1` given target `tEnd`:
    have hrec : ∀ (n : ℕ) (hn : n ≤ k.1) (hi : i.1 < n) (tEnd : ℝ),
        (∑ head ∈ Finset.univ.filter (fun head : (∀ r : Fin n, Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)) =>
            head ⟨i.1, hi⟩ = u),
          ∏ r : Fin n, hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
            (if h : r.1 + 1 < n then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tEnd)
            (head r)) =
          hatWeight (hExp i) tEnd u := by
      intro n
      induction n with
      | zero => intro _ hi; omega
      | succ m ihm =>
          intro hm hi tEnd
          let HeadM := ∀ r : Fin m, Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
          let LastT := Fin (2 ^ hExp ⟨m, by have := k.2; omega⟩)
          let eSplit : (∀ r : Fin (m + 1), Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)) ≃ HeadM × LastT :=
            { toFun := fun h => (fun r => h r.castSucc, h (Fin.last m))
              invFun := fun p r => if h : r.1 < m then p.1 ⟨r.1, h⟩
                else
                  have hrm : (⟨m, by have := k.2; omega⟩ : Fin m_st) = ⟨r.1, by have := r.2; have := k.2; omega⟩ :=
                    Fin.ext (by dsimp only; have := r.2; omega)
                  cast (by dsimp only [LastT]; rw [hrm]) p.2
              left_inv := fun h => funext fun r => by
                dsimp only; split_ifs with hr
                · rfl
                · have hrm : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := r.2; omega)
                  subst hrm; rfl
              right_inv := fun p => Prod.ext (funext fun r => by simp [r.2])
                (by simp [Fin.val_last]) }
          have hprod_split : ∀ (p : HeadM × LastT),
              (∏ r : Fin (m + 1), hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                (if h : r.1 + 1 < m + 1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (eSplit.symm p ⟨r.1 + 1, h⟩) else tEnd)
                (eSplit.symm p r)) =
              hatWeight (hExp ⟨m, by have := k.2; omega⟩) tEnd p.2 *
                ∏ r : Fin m, hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                  (if h : r.1 + 1 < m then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (p.1 ⟨r.1 + 1, h⟩)
                    else dyadicNode (hExp ⟨m, by have := k.2; omega⟩) p.2)
                  (p.1 r) := fun p => by
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, eSplit, Equiv.coe_fn_symm_mk, cast_eq]
            · refine Finset.prod_congr rfl fun r _ => ?_
              simp only [Fin.val_castSucc, eSplit, Equiv.coe_fn_symm_mk, r.2, ↓reduceDIte]
              congr 1
              rw [dite_eq_left (by have := r.2; omega)]
              by_cases h1 : r.1 + 1 < m
              · rw [dite_eq_left h1, dite_eq_left h1]
              · have heq : r.1 + 1 = m := by have := r.2; omega
                rw [dite_eq_right h1, dite_eq_right h1]
                have hcast : ∀ (a b : Fin m_st) (he : a = b) (x : Fin (2 ^ hExp b)),
                    dyadicNode (hExp a) (cast (by rw [he]) x) = dyadicNode (hExp b) x := by
                  rintro a _ rfl x; rfl
                exact hcast ⟨r.1 + 1, by have := k.2; omega⟩ ⟨m, by have := k.2; omega⟩ (Fin.ext heq) p.2
          by_cases him : i.1 = m
          · -- Base `m = i.1`: sum over `HeadM` equals `1` (by `hatWeight_sum_one` inductively!), leaving `hatWeight (hExp i) tEnd u`!
            have hsum_one : ∀ (n' : ℕ) (hn' : n' ≤ m) (t0 : ℝ),
                (∑ h : (∀ r : Fin n', Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)),
                  ∏ r : Fin n', hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                    (if h1 : r.1 + 1 < n' then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (h ⟨r.1 + 1, h1⟩) else t0)
                    (h r)) = 1 := by
              intro n'
              induction n' with
              | zero => intro _ _; simp
              | succ q ihq =>
                  intro hq t0
                  let eQ : (∀ r : Fin (q + 1), Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)) ≃
                      (∀ r : Fin q, Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)) × Fin (2 ^ hExp ⟨q, by have := k.2; omega⟩) :=
                    { toFun := fun h => (fun r => h r.castSucc, h (Fin.last q))
                      invFun := fun p r => if hr : r.1 < q then p.1 ⟨r.1, hr⟩
                        else
                          have hrq : (⟨q, by have := k.2; omega⟩ : Fin m_st) = ⟨r.1, by have := r.2; have := k.2; omega⟩ :=
                            Fin.ext (by dsimp only; have := r.2; omega)
                          cast (by rw [hrq]) p.2
                      left_inv := fun h => funext fun r => by
                        dsimp only; split_ifs with hr
                        · rfl
                        · have : r = Fin.last q := Fin.ext (by simp only [Fin.val_last]; have := r.2; omega); subst this; rfl
                      right_inv := fun p => Prod.ext (funext fun r => by simp [r.2])
                        (by simp [Fin.val_last]) }
                  rw [← Equiv.sum_comp eQ.symm, Fintype.sum_prod_type, Finset.sum_comm]
                  have hsplitQ : ∀ p1 p2,
                      (∏ r : Fin (q + 1), hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                        (if h1 : r.1 + 1 < q + 1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (eQ.symm (p1, p2) ⟨r.1 + 1, h1⟩) else t0)
                        (eQ.symm (p1, p2) r)) =
                      hatWeight (hExp ⟨q, by have := k.2; omega⟩) t0 p2 *
                        ∏ r : Fin q, hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                          (if h1 : r.1 + 1 < q then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (p1 ⟨r.1 + 1, h1⟩)
                            else dyadicNode (hExp ⟨q, by have := k.2; omega⟩) p2)
                          (p1 r) := fun p1 p2 => by
                    rw [Fin.prod_univ_castSucc, mul_comm]
                    congr 1
                    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, eQ, Equiv.coe_fn_symm_mk, cast_eq]
                    · refine Finset.prod_congr rfl fun r _ => ?_
                      simp only [Fin.val_castSucc, eQ, Equiv.coe_fn_symm_mk, r.2, ↓reduceDIte]
                      congr 1
                      rw [dite_eq_left (by have := r.2; omega)]
                      by_cases h1 : r.1 + 1 < q
                      · rw [dite_eq_left h1, dite_eq_left h1]
                      · have heq : r.1 + 1 = q := by have := r.2; omega
                        rw [dite_eq_right h1, dite_eq_right h1]
                        have hcast : ∀ (a b : Fin m_st) (he : a = b) (x : Fin (2 ^ hExp b)),
                            dyadicNode (hExp a) (cast (by rw [he]) x) = dyadicNode (hExp b) x := by
                          rintro a _ rfl x; rfl
                        exact hcast ⟨r.1 + 1, by have := k.2; omega⟩ ⟨q, by have := k.2; omega⟩ (Fin.ext heq) p2
                  have hstepQ : ∀ p2 : Fin (2 ^ hExp ⟨q, by have := k.2; omega⟩),
                      (∑ p1 : (∀ r : Fin q, Fin (2 ^ hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)),
                        ∏ r : Fin (q + 1), hatWeight (hExp ⟨r.1, by have := r.2; have := k.2; omega⟩)
                          (if h1 : r.1 + 1 < q + 1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (eQ.symm (p1, p2) ⟨r.1 + 1, h1⟩) else t0)
                          (eQ.symm (p1, p2) r)) =
                      hatWeight (hExp ⟨q, by have := k.2; omega⟩) t0 p2 := fun p2 => by
                    simp_rw [hsplitQ _ p2, ← Finset.mul_sum]
                    rw [ihq (by omega) (dyadicNode (hExp ⟨q, by have := k.2; omega⟩) p2), mul_one]
                  simp_rw [hstepQ, hatWeight_sum_one]
            rw [Finset.sum_filter, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
            have hfin_im : i = ⟨m, by have := k.2; omega⟩ := Fin.ext him
            let u_m : LastT := cast (by rw [hfin_im]) u
            have hu_eq : ∀ p : HeadM × LastT, (eSplit.symm p ⟨i.1, hi⟩ = u) ↔ p.2 = u_m := fun p => by
              dsimp only [eSplit, Equiv.coe_fn_symm_mk, u_m]
              rw [dite_eq_right (by omega)]
              have hhelper : ∀ (a b : Fin m_st) (he : a = b) (x : Fin (2 ^ hExp b)) (y : Fin (2 ^ hExp a)),
                  cast (by rw [he]) x = y ↔ x = cast (by rw [he]) y := by
                rintro a _ rfl x y; rfl
              exact hhelper i ⟨m, by have := k.2; omega⟩ hfin_im p.2 u
            simp_rw [hu_eq, hprod_split]
            rw [Finset.sum_eq_single u_m]
            · simp only [↓reduceIte, ← Finset.mul_sum]
              rw [hsum_one m le_rfl (dyadicNode (hExp ⟨m, by have := k.2; omega⟩) u_m), mul_one]
              have hhw_eq : ∀ (a b : Fin m_st) (he : a = b) (x : Fin (2 ^ hExp a)),
                  hatWeight (hExp b) tEnd (cast (by rw [he]) x) = hatWeight (hExp a) tEnd x := by
                rintro a _ rfl x; rfl
              exact hhw_eq i ⟨m, by have := k.2; omega⟩ hfin_im u
            · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [hb]
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · -- Step `i.1 < m`: sum over `HeadM` by IH gives `hatWeight (hExp i) (dyadicNode (hExp m) p.2) u`,
            -- then sum over `p.2` by `hatWeight_chapman_kolmogorov`!
            have hi_lt : i.1 < m := by omega
            rw [Finset.sum_filter, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
            have hcond : ∀ p : HeadM × LastT, (eSplit.symm p ⟨i.1, hi⟩ = u) ↔ p.1 ⟨i.1, hi_lt⟩ = u := fun p => by
              dsimp only [eSplit, Equiv.coe_fn_symm_mk]; rw [dite_eq_left hi_lt]
            simp_rw [hcond, hprod_split]
            have hinner : ∀ p2 : LastT,
                (∑ p1 : HeadM, if p1 ⟨i.1, hi_lt⟩ = u then
                    hatWeight (hExp ⟨m, by have := k.2; omega⟩) tEnd p2 *
                      ∏ r : Fin m, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
                        (if h : r.1 + 1 < m then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (p1 ⟨r.1 + 1, h⟩)
                          else dyadicNode (hExp ⟨m, by have := k.2; omega⟩) p2)
                        (p1 r)
                  else 0) =
                hatWeight (hExp ⟨m, by have := k.2; omega⟩) tEnd p2 *
                  hatWeight (hExp i) (dyadicNode (hExp ⟨m, by have := k.2; omega⟩) p2) u := fun p2 => by
              rw [← Finset.sum_filter, ← Finset.mul_sum]
              congr 1
              exact ihm (by omega) hi_lt (dyadicNode (hExp ⟨m, by have := k.2; omega⟩) p2)
            simp_rw [hinner]
            exact hatWeight_chapman_kolmogorov (he_le hi_lt.le) tEnd u
    exact hrec k.1 le_rfl hik tK
  -- Now compare LHS and RHS fiberwise over `(ω, tail)`!
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  conv_lhs => rw [← Equiv.sum_comp splitK.symm, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => arg 2; rw [← Equiv.sum_comp splitK.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun tail _ => ?_
  let tK : ℝ := if hk : k.1 < m_st then dyadicNode (hExp ⟨k.1, hk⟩) (tail ⟨⟨k.1, hk⟩, le_rfl⟩) else τVal ω
  let wTail : ℝ := ρ ω * ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => k.1 ≤ r.1),
    if hr : k.1 ≤ r.1 then
      hatWeight (hExp r)
        (if hr1 : r.1 + 1 < m_st then dyadicNode (hExp ⟨r.1 + 1, hr1⟩) (tail ⟨⟨r.1 + 1, hr1⟩, by dsimp only; omega⟩) else τVal ω)
        (tail ⟨r, hr⟩)
    else 1
  have hstK : ∀ head : HeadType, stageTime τVal hExp ω (splitK.symm (head, tail)) k = tK := fun head => by
    unfold stageTime tK; split_ifs with hk
    · dsimp only [splitK, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (lt_irrefl _)]
    · rfl
  have htail_eq : ∀ head : HeadType, (fun r : { r : Fin m_st // k.1 ≤ r.1 } => splitK.symm (head, tail) r.1) = tail := fun head =>
    funext fun r => by dsimp only [splitK, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (not_lt.mpr r.2)]
  have hprodK : ∀ head : HeadType,
      ρ ω * hatChainProb τVal hExp ω (splitK.symm (head, tail)) =
        (∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
          (head r)) * wTail := fun head => by
    dsimp only [hatChainProb, wTail]
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin m_st => r.1 < k.1)
        (Finset.univ.filter fun r : Fin m_st => k.1 ≤ r.1) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (Finset.univ.filter fun r : Fin m_st => r.1 < k.1) ∪
        (Finset.univ.filter fun r : Fin m_st => k.1 ≤ r.1) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    conv_lhs => rw [← hunion, Finset.prod_union hdisj]
    have hL : ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => r.1 < k.1),
        hatWeight (hExp r) (stageTime τVal hExp ω (splitK.symm (head, tail)) ⟨r.1 + 1, by omega⟩)
          (splitK.symm (head, tail) r) =
        ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
          (head r) := by
      refine Finset.prod_bij (fun (r : Fin m_st) hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin k.1))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.1, by have := r.2; have := k.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
        (fun r hr => ?_)
      have hlt : r.1 < k.1 := (Finset.mem_filter.mp hr).2
      dsimp only [splitK, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hlt]
      congr 1
      by_cases h1 : r.1 + 1 < k.1
      · rw [dite_eq_left h1]
        have hr1_lt : r.1 + 1 < m_st := by have := k.2; omega
        simp only [stageTime, hr1_lt, ↓reduceDIte, h1]
      · have heq : (⟨r.1 + 1, by have := r.2; omega⟩ : Fin (m_st + 1)) = k := Fin.ext (by dsimp only; omega)
        rw [dite_eq_right h1, heq]
        exact hstK head
    have hR : ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => k.1 ≤ r.1),
        hatWeight (hExp r) (stageTime τVal hExp ω (splitK.symm (head, tail)) ⟨r.1 + 1, by omega⟩)
          (splitK.symm (head, tail) r) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => k.1 ≤ r.1),
          if hr : k.1 ≤ r.1 then
            hatWeight (hExp r)
              (if hr1 : r.1 + 1 < m_st then dyadicNode (hExp ⟨r.1 + 1, hr1⟩) (tail ⟨⟨r.1 + 1, hr1⟩, by dsimp only; omega⟩) else τVal ω)
              (tail ⟨r, hr⟩)
          else 1 := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hge : k.1 ≤ r.1 := (Finset.mem_filter.mp hr).2
      dsimp only [splitK, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (not_lt.mpr hge), dite_eq_left hge]
      congr 1; unfold stageTime; split_ifs with hr1
      · dsimp only; rw [dite_eq_right (by omega)]
      · rfl
    rw [hL, hR]; ring
  -- Partition `HeadType` by `u = head ⟨i.1, hik⟩`:
  have hpartH : ∀ (F_head : HeadType → ℝ),
      ∑ head : HeadType, F_head head =
        ∑ u : Fin (2 ^ hExp i), ∑ head ∈ Finset.univ.filter (fun head : HeadType => head ⟨i.1, hik⟩ = u),
          F_head head := fun F_head => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun head : HeadType => head ⟨i.1, hik⟩)
      (fun _ _ => Finset.mem_univ _) F_head]
  have hmarg : ∀ u : Fin (2 ^ hExp i),
      (∑ head ∈ Finset.univ.filter (fun head : HeadType => head ⟨i.1, hik⟩ = u),
        ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
          (head r)) = hatWeight (hExp i) tK u := hhead_marg ω tail
  have hsum_all_one : (∑ head : HeadType,
      ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
        (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
        (head r)) = 1 := by
    rw [hpartH]
    simp_rw [hmarg, hatWeight_sum_one]
  have hLHS : ∑ head : HeadType,
      ρ ω * hatChainProb τVal hExp ω (splitK.symm (head, tail)) *
        g ω (fun r => splitK.symm (head, tail) r.1) (uStar ω (stageTime τVal hExp ω (splitK.symm (head, tail)) k)) =
      wTail * g ω tail (uStar ω tK) := by
    simp_rw [hstK, htail_eq, hprodK, mul_assoc]
    rw [← Finset.sum_mul, hsum_all_one, one_mul]
  have hRHS : ∑ head : HeadType,
      ρ ω * hatChainProb τVal hExp ω (splitK.symm (head, tail)) *
        g ω (fun r => splitK.symm (head, tail) r.1) (splitK.symm (head, tail) i) =
      wTail * ∑ u : Fin (2 ^ hExp i), hatWeight (hExp i) tK u * g ω tail u := by
    rw [hpartH]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hterm : ∀ head ∈ Finset.univ.filter (fun head : HeadType => head ⟨i.1, hik⟩ = u),
        ρ ω * hatChainProb τVal hExp ω (splitK.symm (head, tail)) *
          g ω (fun r => splitK.symm (head, tail) r.1) (splitK.symm (head, tail) i) =
        (∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
          (head r)) * (wTail * g ω tail u) := fun head hhead => by
      have hu' : splitK.symm (head, tail) i = u := by
        dsimp only [splitK, Equiv.coe_fn_symm_mk]; rw [dite_eq_left hik]
        exact (Finset.mem_filter.mp hhead).2
      rw [htail_eq, hprodK, hu']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hmarg u]; ring
  rw [hLHS, hRHS]
  have hwTail_nn : 0 ≤ wTail :=
    mul_nonneg (hρ.1 ω) (Finset.prod_nonneg fun r _ => by
      by_cases hr : k.1 ≤ r.1
      · rw [dite_eq_left hr]; exact hatWeight_nonneg ..
      · rw [dite_eq_right hr]; exact zero_le_one)
  by_cases hw0 : wTail = 0
  · rw [hw0, zero_mul, zero_mul, mul_zero]
  · have hw_pos : 0 < wTail := lt_of_le_of_ne hwTail_nn (Ne.symm hw0)
    -- Since `sum_all_one = 1`, there exists `head₀` with positive head product, hence `0 < ρ ω * hatChainProb`!
    have hex_head : ∃ head₀ : HeadType,
        0 < ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
          (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head₀ ⟨r.1 + 1, h⟩) else tK)
          (head₀ r) := by
      by_contra hall
      push Not at hall
      have h0 : (∑ head : HeadType,
          ∏ r : Fin k.1, hatWeight (hExp ⟨r.1, by have := k.2; omega⟩)
            (if h : r.1 + 1 < k.1 then dyadicNode (hExp ⟨r.1 + 1, by have := k.2; omega⟩) (head ⟨r.1 + 1, h⟩) else tK)
            (head r)) = 0 :=
        Finset.sum_eq_zero fun head _ => le_antisymm (hall head) (Finset.prod_nonneg fun _ _ => hatWeight_nonneg ..)
      linarith only [h0, hsum_all_one]
    obtain ⟨head₀, hhead₀⟩ := hex_head
    have hprob_pos : 0 < ρ ω * hatChainProb τVal hExp ω (splitK.symm (head₀, tail)) := by
      rw [hprodK head₀]; exact mul_pos hhead₀ hw_pos
    have hwt : (1 / 3 : ℝ) ≤ hatWeight (hExp i) tK (uStar ω tK) := by
      have h1 := huStar_ge ω (splitK.symm (head₀, tail)) hprob_pos
      rwa [hstK head₀] at h1
    have hsingle : hatWeight (hExp i) tK (uStar ω tK) * g ω tail (uStar ω tK) ≤
        ∑ u : Fin (2 ^ hExp i), hatWeight (hExp i) tK u * g ω tail u :=
      Finset.single_le_sum (f := fun u => hatWeight (hExp i) tK u * g ω tail u)
        (fun u _ => mul_nonneg (hatWeight_nonneg ..) (hg_nn ω tail u)) (Finset.mem_univ (uStar ω tK))
    have hg0 : 0 ≤ g ω tail (uStar ω tK) := hg_nn ω tail (uStar ω tK)
    have hstep1 : (1 / 3 : ℝ) * g ω tail (uStar ω tK) ≤
        ∑ u : Fin (2 ^ hExp i), hatWeight (hExp i) tK u * g ω tail u :=
      (mul_le_mul_of_nonneg_right hwt hg0).trans hsingle
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 hw_pos.le
    linarith only [hstep2]

/-- At a dyadic node `dyadicNode e k`, `hatWeight e (dyadicNode e k) k = 1`, hence `s = k` whenever
`0 < hatWeight e (dyadicNode e k) s`! -/
lemma hatWeight_pos_same_scale_eq {e : ℕ} {k s : Fin (2 ^ e)}
    (h : 0 < hatWeight e (dyadicNode e k) s) : s = k := by
  have h1 : hatWeight e (dyadicNode e k) k = 1 := by
    have hlt1 : dyadicNode e k < 1 := by
      unfold dyadicNode; rw [div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)]
      exact_mod_cast k.2
    have hnn : 0 ≤ dyadicNode e k := by unfold dyadicNode; positivity
    have hfr : Int.fract (dyadicNode e k) = dyadicNode e k := Int.fract_eq_self.mpr ⟨hnn, hlt1⟩
    have hprod : Int.fract (dyadicNode e k) * ((2 ^ e : ℕ) : ℝ) = (k.1 : ℝ) := by
      rw [hfr]; unfold dyadicNode; push_cast; field_simp
    have hcf : cellFrac e (dyadicNode e k) = 0 := by
      unfold cellFrac; rw [hprod]; exact Int.fract_natCast k.1
    have hl : leftCellIdx e (dyadicNode e k) = k := by
      apply Fin.ext; dsimp only [leftCellIdx]; rw [hprod, Int.floor_natCast]; exact Int.toNat_natCast k.1
    unfold hatWeight; rw [hl, hcf]; simp
  by_contra hne
  have hsum := hatWeight_sum_one e (dyadicNode e k)
  have hle : hatWeight e (dyadicNode e k) k + hatWeight e (dyadicNode e k) s ≤
      ∑ u : Fin (2 ^ e), hatWeight e (dyadicNode e k) u := by
    have hpair : ({k, s} : Finset (Fin (2 ^ e))) ⊆ Finset.univ := Finset.subset_univ _
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => hatWeight e (dyadicNode e k) u)
      hpair (fun u _ _ => hatWeight_nonneg e _ u)
    rwa [Finset.sum_pair (Ne.symm hne)] at h2
  linarith only [h, h1, hsum, hle]

/-- Along any positive-probability trajectory of `hatChainProb` with monotone `hExp`,
for ANY `i < k`:
1. `circDist (stageTime i) (stageTime k) ≤ 2 * 2^{-hExp i}`!
2. If `k.1 < m_st` and `hExp i = hExp ⟨k.1, hk⟩`, then `stageTime i = stageTime k`! -/
theorem hatChainProb_pos_circDist_le {Ω₀ : Type*} {m_st : ℕ}
    {τVal : Ω₀ → ℝ} {hExp : Fin m_st → ℕ}
    (he : ∀ r : Fin m_st, ∀ h : r.1 + 1 < m_st, hExp r ≤ hExp ⟨r.1 + 1, h⟩)
    {ω : Ω₀} {J : NodeTuple hExp} (hpos : 0 < hatChainProb τVal hExp ω J) :
    (∀ (i : Fin m_st) (k : Fin (m_st + 1)), i.1 < k.1 →
      circDist (stageTime τVal hExp ω J i.castSucc) (stageTime τVal hExp ω J k) ≤
        2 * (2 : ℝ) ^ (-(hExp i : ℤ))) ∧
    (∀ (i j : Fin m_st), i.1 ≤ j.1 → hExp i = hExp j →
      stageTime τVal hExp ω J i.castSucc = stageTime τVal hExp ω J j.castSucc) := by
  have hstep_pos : ∀ r : Fin m_st, 0 < hatWeight (hExp r) (stageTime τVal hExp ω J r.succ) (J r) := fun r => by
    by_contra hle; push Not at hle
    have h0 : hatWeight (hExp r) (stageTime τVal hExp ω J r.succ) (J r) = 0 :=
      le_antisymm hle (hatWeight_nonneg ..)
    have hp0 : hatChainProb τVal hExp ω J = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) h0
    linarith only [hpos, hp0]
  have hstep_eq_of_same : ∀ (r : Fin m_st) (hr : r.1 + 1 < m_st),
      hExp r = hExp ⟨r.1 + 1, hr⟩ →
      stageTime τVal hExp ω J r.castSucc = stageTime τVal hExp ω J r.succ := fun r hr heq => by
    have hp := hstep_pos r
    unfold stageTime at hp ⊢
    simp only [Fin.val_castSucc, Fin.val_succ, r.2, hr, ↓reduceDIte] at hp ⊢
    have hcast : ∀ (e1 e2 : ℕ) (h : e1 = e2) (k : Fin (2 ^ e2)) (s : Fin (2 ^ e1)),
        0 < hatWeight e1 (dyadicNode e2 k) s → dyadicNode e1 s = dyadicNode e2 k := by
      rintro e1 _ rfl k s h; rw [hatWeight_pos_same_scale_eq h]
    exact hcast _ _ heq _ _ hp
  have hsame : ∀ (i j : Fin m_st), i.1 ≤ j.1 → hExp i = hExp j →
      stageTime τVal hExp ω J i.castSucc = stageTime τVal hExp ω J j.castSucc := by
    intro i j hij heq
    have hrec : ∀ (d_n : ℕ) (a : Fin m_st) (ha : a.1 + d_n < m_st),
        hExp a = hExp ⟨a.1 + d_n, ha⟩ →
        stageTime τVal hExp ω J a.castSucc = stageTime τVal hExp ω J ⟨a.1 + d_n, by omega⟩ := by
      intro d_n
      induction d_n with
      | zero => intro a _ _; rfl
      | succ n ihn =>
          intro a ha heq'
          have ha1 : a.1 + 1 < m_st := by omega
          have he1 : hExp a ≤ hExp ⟨a.1 + 1, ha1⟩ := he a ha1
          have he2 : hExp ⟨a.1 + 1, ha1⟩ ≤ hExp ⟨a.1 + (n + 1), ha⟩ := by
            have hmono : ∀ (t : ℕ) (b : Fin m_st) (hb : b.1 + t < m_st), hExp b ≤ hExp ⟨b.1 + t, hb⟩ := by
              intro t; induction t with
              | zero => intro b _; exact le_rfl
              | succ t iht =>
                  intro b hb
                  have hfin : (⟨(⟨b.1 + t, by omega⟩ : Fin m_st).1 + 1, by dsimp only; omega⟩ : Fin m_st) = ⟨b.1 + (t + 1), hb⟩ :=
                    Fin.ext (by dsimp only; omega)
                  exact (iht b (by omega)).trans (hfin ▸ he ⟨b.1 + t, by omega⟩ (by dsimp only; omega))
            have hfin2 : (⟨(⟨a.1 + 1, ha1⟩ : Fin m_st).1 + n, by dsimp only; omega⟩ : Fin m_st) = ⟨a.1 + (n + 1), ha⟩ :=
              Fin.ext (by dsimp only; omega)
            exact hfin2 ▸ hmono n ⟨a.1 + 1, ha1⟩ (by dsimp only; omega)
          have heq1 : hExp a = hExp ⟨a.1 + 1, ha1⟩ := le_antisymm he1 (he2.trans heq'.symm.le)
          have h1 := hstep_eq_of_same a ha1 heq1
          have hfin3 : (⟨(⟨a.1 + 1, ha1⟩ : Fin m_st).1 + n, by dsimp only; omega⟩ : Fin m_st) = ⟨a.1 + (n + 1), ha⟩ :=
            Fin.ext (by dsimp only; omega)
          have h2 := ihn ⟨a.1 + 1, ha1⟩ (by dsimp only; omega) (heq1.symm.trans (hfin3.symm ▸ heq'))
          have hfin4 : (⟨(⟨a.1 + 1, ha1⟩ : Fin m_st).1 + n, by dsimp only; omega⟩ : Fin (m_st + 1)) =
              ⟨a.1 + (n + 1), by have := a.2; omega⟩ := Fin.ext (by dsimp only; omega)
          exact h1.trans (hfin4 ▸ h2)
    have hEq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin m_st) = j := Fin.ext (by dsimp only; omega)
    have hres := hrec (j.1 - i.1) i (by have := j.2; omega) (by rwa [hEq])
    have hEq2 : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (m_st + 1)) = j.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rwa [hEq2] at hres
  refine ⟨?_, hsame⟩
  -- Strong backward induction on `k.1 - i.1`:
  intro i k hik
  have hrec : ∀ (len : ℕ) (a : Fin m_st) (b : Fin (m_st + 1)),
      b.1 - a.1 = len → a.1 < b.1 →
      circDist (stageTime τVal hExp ω J a.castSucc) (stageTime τVal hExp ω J b) ≤
        2 * (2 : ℝ) ^ (-(hExp a : ℤ)) := by
    intro len
    induction len with
    | zero => intro a b hlen hlt; omega
    | succ n ihn =>
        intro a b hlen hlt
        by_cases h1 : a.1 + 1 = b.1
        · have hb : b = a.succ := Fin.ext h1.symm
          rw [hb]
          have hcd := circDist_le_spacing_of_hatWeight_pos _ _ _ (hstep_pos a)
          rw [circDist_symm] at hcd
          have hst : stageTime τVal hExp ω J a.castSucc = dyadicNode (hExp a) (J a) := by
            unfold stageTime; simp only [Fin.val_castSucc, a.2, ↓reduceDIte]
          rw [hst]
          have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(hExp a : ℤ)) := by positivity
          linarith only [hcd, hpos2]
        · have ha1 : a.1 + 1 < m_st := by have := b.2; omega
          have hlt' : (⟨a.1 + 1, ha1⟩ : Fin m_st).1 < b.1 := by dsimp only; omega
          have hih := ihn ⟨a.1 + 1, ha1⟩ b (by dsimp only; omega) hlt'
          by_cases heq : hExp a = hExp ⟨a.1 + 1, ha1⟩
          · rw [hstep_eq_of_same a ha1 heq, heq]
            exact hih
          · have hstrict : hExp a + 1 ≤ hExp ⟨a.1 + 1, ha1⟩ := by
              have := he a ha1; omega
            have hstep1 : circDist (stageTime τVal hExp ω J a.castSucc) (stageTime τVal hExp ω J a.succ) ≤
                (2 : ℝ) ^ (-(hExp a : ℤ)) := by
              have hcd := circDist_le_spacing_of_hatWeight_pos _ _ _ (hstep_pos a)
              rw [circDist_symm] at hcd
              have hst : stageTime τVal hExp ω J a.castSucc = dyadicNode (hExp a) (J a) := by
                unfold stageTime; simp only [Fin.val_castSucc, a.2, ↓reduceDIte]
              rwa [hst]
            have hpow : 2 * (2 : ℝ) ^ (-(hExp ⟨a.1 + 1, ha1⟩ : ℤ)) ≤ (2 : ℝ) ^ (-(hExp a : ℤ)) := by
              have hleZ : -(hExp ⟨a.1 + 1, ha1⟩ : ℤ) ≤ -(hExp a : ℤ) - 1 := by omega
              calc 2 * (2 : ℝ) ^ (-(hExp ⟨a.1 + 1, ha1⟩ : ℤ))
                  ≤ 2 * (2 : ℝ) ^ (-(hExp a : ℤ) - 1) :=
                    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hleZ) (by norm_num)
                _ = (2 : ℝ) ^ (-(hExp a : ℤ)) := by
                    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
            have htri := circDist_triangle (stageTime τVal hExp ω J a.castSucc)
              (stageTime τVal hExp ω J a.succ) (stageTime τVal hExp ω J b)
            have hih' : circDist (stageTime τVal hExp ω J a.succ) (stageTime τVal hExp ω J b) ≤
                2 * (2 : ℝ) ^ (-(hExp ⟨a.1 + 1, ha1⟩ : ℤ)) := hih
            linarith only [htri, hstep1, hih', hpow]
  exact hrec (k.1 - i.1) i k rfl hik

/-! ### Part 3: Universal `DisclosureList` → `Comparisons d` Builder -/

/-- One deterministic disclosure stage: timestamp `stamp`, dyadic exponent `exp`, and
nonnegative `PriceFunc d`. -/
structure DisclosureStage (d : ℕ) where
  stamp : ℕ
  exp : ℕ
  price : PriceFunc d
  price_nn : ∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → 0 ≤ price.val u

/-- Monotone list of disclosure stages (nondecreasing in `stamp`, nondecreasing in `exp`,
pointwise nonincreasing in `price`). -/
structure DisclosureList (d : ℕ) where
  stages : List (DisclosureStage d)
  stamp_mono : ∀ (i : ℕ) (h : i + 1 < stages.length),
    (stages[i]'(by omega)).stamp ≤ (stages[i + 1]'h).stamp
  exp_mono : ∀ (i : ℕ) (h : i + 1 < stages.length),
    (stages[i]'(by omega)).exp ≤ (stages[i + 1]'h).exp
  price_anti : ∀ (i : ℕ) (h : i + 1 < stages.length) (u : Fin d → ℝ), (∀ j, 1 ≤ u j) →
    (stages[i + 1]'h).price.val u ≤ (stages[i]'(by omega)).price.val u

namespace DisclosureList

variable {d : ℕ} (L : DisclosureList d)

def len : ℕ := L.stages.length

def eFn : Fin L.len → ℕ := fun i => (L.stages[i.1]'i.2).exp

lemma eFn_mono : ∀ (i : Fin L.len) (h : i.1 + 1 < L.len),
    L.eFn i ≤ L.eFn ⟨i.1 + 1, h⟩ := fun i h => L.exp_mono i.1 h

def stampFn : Fin L.len → ℕ := fun i => (L.stages[i.1]'i.2).stamp

lemma stampFn_mono : ∀ (i : Fin L.len) (h : i.1 + 1 < L.len),
    L.stampFn i ≤ L.stampFn ⟨i.1 + 1, h⟩ := fun i h => L.stamp_mono i.1 h

noncomputable def gammaFn {Ω_ext : Type*} : Fin (L.len + 1) → Ω_ext → PriceFunc d :=
  fun t _ => if h : t.1 < L.len then (L.stages[t.1]'h).price else PriceFunc.zero d

lemma gammaFn_dec {Ω_ext : Type*} (t : Fin L.len) (x : Ω_ext) (u : Fin d → ℝ) (hu : ∀ j, 1 ≤ u j) :
    (L.gammaFn t.succ x).val u ≤ (L.gammaFn t.castSucc x).val u := by
  unfold gammaFn
  simp only [Fin.val_castSucc, Fin.val_succ, t.2, ↓reduceDIte]
  by_cases h1 : t.1 + 1 < L.len
  · rw [dite_eq_left h1]; exact L.price_anti t.1 h1 u hu
  · rw [dite_eq_right h1]; exact (L.stages[t.1]'t.2).price_nn u hu

/-- Build a `Comparisons d` from a `DisclosureList d` and any monotone family of pairwise-disjoint
deterministic intervals `start i ≤ stop i` (`i₁ < i₂ → stop i₁ ≤ start i₂`)! -/
noncomputable def toComparisons_disjoint
    {Ω : Type} [Fintype Ω] {R : Type} [Fintype R]
    (mask : ℕ → Ω → R)
    (hmask_ref : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ ω₁ ω₂ : Ω, mask k₂ ω₁ = mask k₂ ω₂ → mask k₁ ω₁ = mask k₁ ω₂)
    (τ : Ω → ℝ) (z : Ω → Fin d × Bool) {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {ρ : Ω → ℝ} (hρ : ρ ∈ ProbSimplex Ω)
    {m_int : ℕ} (start stop : Fin m_int → Fin (L.len + 1))
    (hmono : Monotone start)
    (hle : ∀ i, start i ≤ stop i)
    (hdisj : ∀ i₁ i₂ : Fin m_int, i₁.1 < i₂.1 → (stop i₁).1 ≤ (start i₂).1) :
    Comparisons d where
  Ω := Ω × NodeTuple L.eFn
  finite := inferInstance
  T := L.len
  m := m_int
  F := extHatFiltration ρ hρ τ L.eFn (fun i ω => mask (L.stampFn i) ω)
    (fun i h ω u hm => hmask_ref (L.stampFn_mono i h) u ω hm)
  μ := fun t x =>
    if h : t.1 < L.len then
      let i : Fin L.len := ⟨t.1, h⟩
      Feedback.posterior ν₀ z ρ (Feedback.likelihood (fun ω => mask (L.stampFn i) ω) (mask (L.stampFn i) x.1) τ (L.eFn i) (x.2 i))
    else Pi.single (z x.1) 1
  mart := Feedback.posterior_martingale hν₀ z hρ τ L.eFn L.eFn_mono
    (fun i ω => mask (L.stampFn i) ω) (fun i h ω u hm => hmask_ref (L.stampFn_mono i h) u ω hm)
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

end DisclosureList

/-! ### Part 4: Full Embedded Nodes (`FullNodeEmbed`) & Exact Band / Tree Monotonicity -/

/-- Helper: `winStart` is monotone across band indices. -/
lemma BandDecomp.winStart_mono {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) {β₁ β₂ : Fin D.numBands} (h : β₁.1 ≤ β₂.1) :
    (D.bands β₁).winStart ≤ (D.bands β₂).winStart := by
  have hstep : ∀ (k : ℕ) (a : Fin D.numBands) (ha : a.1 + k < D.numBands),
      (D.bands a).winStart ≤ (D.bands ⟨a.1 + k, ha⟩).winStart := by
    intro k
    induction k with
    | zero => intro a _; exact le_rfl
    | succ k ihk =>
        intro a ha
        have h1 := (D.winStart_step ⟨a.1 + k, by omega⟩ (by dsimp only; omega)).1
        have hfin : (⟨(⟨a.1 + k, by omega⟩ : Fin D.numBands).1 + 1, by dsimp only; omega⟩ : Fin D.numBands) =
            ⟨a.1 + (k + 1), ha⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin] at h1
        have hW : (0 : ℤ) ≤ (bandW q : ℤ) := Nat.cast_nonneg _
        exact (ihk a (by omega)).trans (by omega)
  have hEq : (⟨β₁.1 + (β₂.1 - β₁.1), by have := β₂.2; omega⟩ : Fin D.numBands) = β₂ :=
    Fin.ext (by dsimp only; omega)
  simpa only [hEq] using hstep (β₂.1 - β₁.1) β₁ (by have := β₂.2; omega)

/-- Scale monotonicity along bands of a single `NodeCore`. -/
lemma NodeCore.bandEntryRawExp_mono {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β₁ β₂ : Fin core.D.numBands} (h : β₁.1 ≤ β₂.1) :
    core.bandEntryRawExp β₁ ≤ core.bandEntryRawExp β₂ := by
  have hws := core.D.winStart_mono h
  unfold NodeCore.bandEntryRawExp bandMeshExpH
  have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
  exact Int.toNat_le_toNat (max_le_max_left 0 (mul_le_mul_of_nonneg_right (by omega) hL8))

lemma NodeCore.bandExitRawExp_eq_nextEntry {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandExitRawExp β = core.bandEntryRawExp ⟨β.1 + 1, hβ⟩ := by
  unfold NodeCore.bandExitRawExp NodeCore.bandEntryRawExp
  rw [core.D.nextStart_eq β, dite_eq_left hβ]

lemma NodeCore.bandExitEffExp_eq_nextEntry {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandExitEffExp β = core.bandEntryEffExp ⟨β.1 + 1, hβ⟩ := by
  unfold NodeCore.bandExitEffExp NodeCore.bandEntryEffExp
  rw [core.bandExitRawExp_eq_nextEntry β hβ]

lemma NodeCore.bandEntryEffExp_le_exitEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandEntryEffExp β ≤ core.bandExitEffExp β := by
  rw [core.bandExitEffExp_eq_nextEntry β hβ]
  exact effScaleExp_mono inp.h_star (core.bandEntryRawExp_mono (show β.1 ≤ β.1 + 1 by omega))

lemma NodeCore.bandExitEffExp_le_bdryEffExp {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    core.bandExitEffExp β ≤ core.bandBdryEffExp β := by
  refine effScaleExp_mono inp.h_star ?_
  unfold NodeCore.bandExitRawExp NodeCore.bandBdryRawExp
  rw [core.D.nextStart_eq β, dite_eq_left hβ]
  unfold bandMeshExpH bandMeshExpS
  have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
  have hnn : (0 : ℤ) ≤ (core.D.bands ⟨β.1 + 1, hβ⟩).winStart := (core.D.winStart_step β hβ).2
  refine Int.toNat_le_toNat (max_le (mul_nonneg (by omega) hL8) ?_)
  exact mul_le_mul_of_nonneg_right (by omega) hL8

lemma NodeCore.bandBdryEffExp_le_entryEffExp_add_two {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ2 : β.1 + 2 < core.D.numBands) :
    core.bandBdryEffExp β ≤ core.bandEntryEffExp ⟨β.1 + 2, hβ2⟩ := by
  refine effScaleExp_mono inp.h_star ?_
  have hβ1 : β.1 + 1 < core.D.numBands := by omega
  unfold NodeCore.bandBdryRawExp NodeCore.bandEntryRawExp
  rw [core.D.nextStart_eq β, dite_eq_left hβ1]
  unfold bandMeshExpS bandMeshExpH
  have hstep := (core.D.winStart_step ⟨β.1 + 1, hβ1⟩ hβ2).1
  have hfin : (⟨(⟨β.1 + 1, hβ1⟩ : Fin core.D.numBands).1 + 1, hβ2⟩ : Fin core.D.numBands) = ⟨β.1 + 2, hβ2⟩ :=
    Fin.ext rfl
  rw [hfin] at hstep
  have hW : 2000 ≤ bandW inp.q := by
    unfold bandW
    have hL30 := bandL_ge_two_pow_30 inp.hq
    have h2000 : 2000 ≤ 2 ^ 30 := by norm_num
    have h1 : 2000 ≤ bandL inp.q := h2000.trans hL30
    exact h1.trans ((pow_one (bandL inp.q)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
  refine Int.toNat_le_toNat (le_max_of_le_right ?_)
  exact mul_le_mul_of_nonneg_right (by omega) hL8

lemma NodeCore.bandBdryEffExp_mono {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β₁ β₂ : Fin core.D.numBands} (h12 : β₁.1 ≤ β₂.1) (hβ₂ : β₂.1 + 1 < core.D.numBands) :
    core.bandBdryEffExp β₁ ≤ core.bandBdryEffExp β₂ := by
  refine effScaleExp_mono inp.h_star ?_
  have hβ₁ : β₁.1 + 1 < core.D.numBands := by omega
  unfold NodeCore.bandBdryRawExp
  rw [core.D.nextStart_eq β₁, dite_eq_left hβ₁, core.D.nextStart_eq β₂, dite_eq_left hβ₂]
  unfold bandMeshExpS
  have hstep := core.D.winStart_mono (β₁ := ⟨β₁.1 + 1, hβ₁⟩) (β₂ := ⟨β₂.1 + 1, hβ₂⟩) (by dsimp only; omega)
  have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
  exact Int.toNat_le_toNat (mul_le_mul_of_nonneg_right (by omega) hL8)

lemma NodeCore.bandSuppE_eq_next_bandSuppA {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ : β.1 + 1 < core.D.numBands) :
    bandSuppE core.D β = bandSuppA core.D ⟨β.1 + 1, hβ⟩ := by
  unfold bandSuppE bandSuppA
  rw [core.D.nextStart_eq β, dite_eq_left hβ]

lemma NodeCore.bandSuppA_add_two_subset_bandSuppG {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hβ2 : β.1 + 2 < core.D.numBands) :
    bandSuppA core.D ⟨β.1 + 2, hβ2⟩ ⊆ bandSuppG core.D β := by
  have hβ1 : β.1 + 1 < core.D.numBands := by omega
  unfold bandSuppA bandSuppG
  rw [core.D.nextStart_eq β, dite_eq_left hβ1]
  have hstep := (core.D.winStart_step ⟨β.1 + 1, hβ1⟩ hβ2).1
  have hfin : (⟨(⟨β.1 + 1, hβ1⟩ : Fin core.D.numBands).1 + 1, hβ2⟩ : Fin core.D.numBands) = ⟨β.1 + 2, hβ2⟩ :=
    Fin.ext rfl
  rw [hfin] at hstep
  have hW : 1200 ≤ bandW inp.q := by
    unfold bandW
    have hL30 := bandL_ge_two_pow_30 inp.hq
    have h1200 : 1200 ≤ 2 ^ 30 := by norm_num
    have h1 : 1200 ≤ bandL inp.q := h1200.trans hL30
    exact h1.trans ((pow_one (bandL inp.q)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
  intro a ha
  simp only [bandCutSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

lemma NodeCore.bandSuppG_anti {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {β₁ β₂ : Fin core.D.numBands} (h12 : β₁.1 ≤ β₂.1) :
    bandSuppG core.D β₂ ⊆ bandSuppG core.D β₁ := by
  unfold bandSuppG
  rw [core.D.nextStart_eq β₁, core.D.nextStart_eq β₂]
  by_cases h2 : β₂.1 + 1 < core.D.numBands
  · have h1 : β₁.1 + 1 < core.D.numBands := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    have hstep := core.D.winStart_mono (β₁ := ⟨β₁.1 + 1, h1⟩) (β₂ := ⟨β₂.1 + 1, h2⟩) (by dsimp only; omega)
    intro a ha
    simp only [bandCutSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  · rw [dite_eq_right h2]; exact Finset.empty_subset _

lemma SteinitzNode.numStamps_pos {d : ℕ} {inp : NodeInput d} (t : SteinitzNode d inp) :
    1 ≤ t.numStamps := by
  cases t with
  | mk core children =>
      unfold SteinitzNode.numStamps
      have h0 : ⟨0, core.hnumBands_pos⟩ ∈ (Finset.univ : Finset (Fin core.D.numBands)) := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun β : Fin core.D.numBands =>
        1 + (match h : core.childInput β with | some cinp => (children β cinp h).numStamps | none => 0) + 1)
        (fun _ _ => Nat.zero_le _) h0
      exact (Nat.le_add_right 1 _).trans ((Nat.le_add_right _ 1).trans hle)

/-- Extended subtree embedding carrying entry/exit stamps, entry scale, and rightmost/scale invariants! -/
structure FullNodeEmbed {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀)
    {inp : NodeInput d} (t : SteinitzNode d inp) where
  emb : SubtreeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t
  inStamp : ℕ
  inExp : ℕ
  outStamp : ℕ
  hin_le_off : inStamp ≤ emb.off
  hoff_le_out : emb.off + t.numStamps ≤ outStamp
  hout_le_root : outStamp ≤ (SteinitzNode.mk rootCore rootChildren).numStamps
  hzero_right : inp.h_star = .zero →
    outStamp = (SteinitzNode.mk rootCore rootChildren).numStamps ∧ inp.K = ⊥
  hnonroot_in : ∀ (core : NodeCore d inp) (children : _), t = .mk core children →
    inExp ≤ core.bandEntryEffExp ⟨0, core.hnumBands_pos⟩
  hscale_in_le_star : match inp.h_star with
    | .zero => True
    | .dyadic jStar => inExp ≤ jStar

/-- Canonical `FullNodeEmbed` of `root` into itself (`inStamp = 0`, `inExp = 0`, `outStamp = root.numStamps`). -/
noncomputable def FullNodeEmbed.root {A : Finset ℝ} (hA : A.Nonempty)
    (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (hroot_zero : rootInp.h_star = .zero → rootInp.K = ⊥)
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) :
    FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (.mk rootCore rootChildren) where
  emb := SubtreeEmbed.root hA hAsub hd ν₀ hν₀
  inStamp := 0
  inExp := 0
  outStamp := (SteinitzNode.mk rootCore rootChildren).numStamps
  hin_le_off := le_rfl
  hoff_le_out := by simp [SubtreeEmbed.root]
  hout_le_root := le_rfl
  hzero_right := fun hz => ⟨rfl, hroot_zero hz⟩
  hnonroot_in := fun _ _ _ => Nat.zero_le _
  hscale_in_le_star := by cases rootInp.h_star <;> simp

/-- Descend a `FullNodeEmbed` into recursive child `β` (`hSmall`, `hBig`, `hRet`). -/
noncomputable def FullNodeEmbed.child {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) :
    let hSome := core.childInput_eq_some β hSmall hBig hRet
    FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
      (children β (core.mkChildInput β hSmall hBig hRet) hSome) :=
  let hSome := core.childInput_eq_some β hSmall hBig hRet
  let cinp := core.mkChildInput β hSmall hBig hRet
  let ch := children β cinp hSome
  let cOutStamp : ℕ :=
    if hβ : β.1 + 1 < core.D.numBands then
      SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩
    else fe.outStamp
  { emb := fe.emb.child β hSmall hBig hRet
    inStamp := SteinitzNode.bandStartStamp core children fe.emb.off β
    inExp := core.bandEntryEffExp β
    outStamp := cOutStamp
    hin_le_off := Nat.le_succ _
    hoff_le_out := by
      have hcs := bandChildStamps_eq_some core children β hSome
      have hafter : (fe.emb.child β hSmall hBig hRet).off + (children β (core.mkChildInput β hSmall hBig hRet) hSome).numStamps + 1 =
          SteinitzNode.bandAfterStamp core children fe.emb.off β := by
        dsimp only [SubtreeEmbed.child, SteinitzNode.bandAfterStamp, SteinitzNode.bandRepStamp]
        rw [hcs]
      dsimp only [cOutStamp]
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]; omega
      · have hle := bandAfterStamp_le_end core children fe.emb.off β
        have := fe.hoff_le_out; omega
    hout_le_root := by
      dsimp only [cOutStamp]
      split_ifs with hβ
      · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
        exact (bandAfterStamp_le_end core children fe.emb.off β).trans (fe.hoff_le_out.trans fe.hout_le_root)
      · exact fe.hout_le_root
    hzero_right := fun hz => by
      have hfin : ¬ β.1 + 1 < core.D.numBands := by
        intro hβ
        have hdy : cinp.h_star = .dyadic (core.bandExitEffExp β) := core.bandExitScale_eq_dyadic β hβ
        rw [hdy] at hz; exact nomatch hz
      have hnxt : (core.D.bands β).nextStart = none := by
        rw [core.D.nextStart_eq β, dite_eq_right hfin]
      have hpar_zero : inp.h_star = .zero := by
        change core.bandExitScale β = .zero at hz
        unfold NodeCore.bandExitScale at hz; rw [hnxt] at hz; exact hz
      obtain ⟨hout_r, hK_bot⟩ := fe.hzero_right hpar_zero
      refine ⟨by dsimp only [cOutStamp]; rw [dite_eq_right hfin]; exact hout_r, ?_⟩
      change augSubspace inp.K (coordSubspace (bandSuppE core.D β)) = ⊥
      have hE_empty : bandSuppE core.D β = ∅ := by unfold bandSuppE; rw [hnxt]
      rw [hK_bot, hE_empty]
      ext x
      simp only [augSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_bot, Finset.notMem_empty,
        not_false_eq_true, forall_const]
      constructor
      · rintro ⟨hL, hR⟩
        rw [← augJoin_augLeft_augRight x, hL, show augRight x = 0 from funext hR]
        ext i; refine Fin.addCases (fun _ => by simp [augJoin]) (fun _ => by simp [augJoin]) i
      · rintro rfl
        exact ⟨funext fun _ => rfl, fun _ => rfl⟩
    hnonroot_in := fun cCore cChildren hEq => by
      -- From `cCore.hfirst_mesh_le`: `2^{-cCore.bandEntryRawExp 0} ≤ 2^{-core.bandEntryRawExp β}`!
      have hraw : core.bandEntryRawExp β ≤ cCore.bandEntryRawExp ⟨0, cCore.hnumBands_pos⟩ := by
        have hm := cCore.hfirst_mesh_le
        change bandMeshH cinp.q (cCore.D.bands ⟨0, cCore.hnumBands_pos⟩).winStart ≤
          bandMeshH inp.q (core.D.bands β).winStart at hm
        rw [bandMeshH_eq_dyadic, bandMeshH_eq_dyadic] at hm
        by_contra hlt; push Not at hlt
        have hgt : (2 : ℝ) ^ (-(core.bandEntryRawExp β : ℤ)) <
            (2 : ℝ) ^ (-(cCore.bandEntryRawExp ⟨0, cCore.hnumBands_pos⟩ : ℤ)) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        exact not_lt.mpr hm hgt
      change core.bandEntryEffExp β ≤ effScaleExp cinp.h_star (cCore.bandEntryRawExp ⟨0, cCore.hnumBands_pos⟩)
      by_cases hβ : β.1 + 1 < core.D.numBands
      · have hdy : cinp.h_star = .dyadic (core.bandExitEffExp β) := core.bandExitScale_eq_dyadic β hβ
        rw [hdy]; unfold effScaleExp
        exact le_min (core.bandEntryEffExp_le_exitEffExp β hβ) ((effScaleExp_le_raw _ _).trans hraw)
      · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
        have hstar : cinp.h_star = inp.h_star := by
          change core.bandExitScale β = inp.h_star
          unfold NodeCore.bandExitScale; rw [hnxt]
        rw [hstar]
        exact effScaleExp_mono inp.h_star hraw
    hscale_in_le_star := by
      cases hsc : cinp.h_star with
      | zero => trivial
      | dyadic jStar =>
          by_cases hβ : β.1 + 1 < core.D.numBands
          · have hdy : cinp.h_star = .dyadic (core.bandExitEffExp β) := core.bandExitScale_eq_dyadic β hβ
            rw [hdy] at hsc; injection hsc with hj; subst hj
            exact core.bandEntryEffExp_le_exitEffExp β hβ
          · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
            have hstar : cinp.h_star = inp.h_star := by
              change core.bandExitScale β = inp.h_star
              unfold NodeCore.bandExitScale; rw [hnxt]
            rw [hstar] at hsc
            unfold NodeCore.bandEntryEffExp; rw [hsc]; exact effScaleExp_le_dyadic }

/-- Every child node strictly lowers the dimension class `l`: `cCore.l < core.l`! -/
lemma child_class_lt {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card)
    (cCore : NodeCore d (core.mkChildInput β hSmall hBig hRet)) :
    cCore.l < core.l := by
  have hq2 := q_pos_of_largeBandDim inp.hq
  have hr_lt : (core.mkChildInput β hSmall hBig hRet).q < 2 * bandB inp.q :=
    core.D.rank_small β hSmall
  have h2B := (eq_hierarchy inp.hq).2.2.2.1
  have hq4 : (inp.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp.q : ℝ) / 2 := by
    have hq16 : (16 : ℝ) ≤ (inp.q : ℝ) ^ (3 : ℕ) := by
      have hq10 : (10 : ℝ) ≤ (inp.q : ℝ) := by
        have hL := bandL_ge_two_pow_30 inp.hq
        have h2 := (two_pow_bandL_bounds hq2).1
        have h4 : (4 : ℝ) ≤ (bandL inp.q : ℝ) - 2 := by
          have : (6 : ℝ) ≤ (bandL inp.q : ℝ) := by exact_mod_cast ((by decide : 6 ≤ 2 ^ 30).trans hL)
          linarith only [this]
        exact (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h4).trans h2)
      have hq10_sq : (100 : ℝ) ≤ (inp.q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq10]
      have hq10_cb : (1000 : ℝ) ≤ (inp.q : ℝ) ^ (3 : ℕ) := by
        have hrew : (inp.q : ℝ) ^ (3 : ℕ) = (inp.q : ℝ) * (inp.q : ℝ) ^ (2 : ℕ) := by ring
        rw [hrew]; nlinarith only [hq10, hq10_sq]
      linarith only [hq10_cb]
    have hpow4 : (inp.q : ℝ) ≤ ((inp.q : ℝ) / 2) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 4)]
      have hq_nn : (0 : ℝ) ≤ (inp.q : ℝ) := Nat.cast_nonneg _
      have hrew : (inp.q : ℝ) ^ (4 : ℕ) = (inp.q : ℝ) * (inp.q : ℝ) ^ (3 : ℕ) := by ring
      rw [hrew]; nlinarith only [hq16, hq_nn]
    have hrt := Real.rpow_le_rpow (Nat.cast_nonneg _) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hrt
    exact hrt
  have hcq_lt_half : 2 * (core.mkChildInput β hSmall hBig hRet).q < inp.q := by
    have hr_r : ((core.mkChildInput β hSmall hBig hRet).q : ℝ) < (inp.q : ℝ) / 2 :=
      lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast hr_lt) h2B.le) hq4
    have : 2 * ((core.mkChildInput β hSmall hBig hRet).q : ℝ) < (inp.q : ℝ) := by linarith only [hr_r]
    exact_mod_cast this
  by_contra hge; push Not at hge
  have hpow : 2 ^ core.l ≤ 2 ^ cCore.l := Nat.pow_le_pow_right (by decide) hge
  have h1 := cCore.hl_lo
  have h2 := core.hl_hi
  rw [pow_succ'] at h2
  omega

/-- Packed existential node inside `root` (for building flat DFS-ordered lists across the tree). -/
structure PackedNode {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) where
  inp : NodeInput d
  core : NodeCore d inp
  children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
    core.childInput β = some cinp → SteinitzNode d cinp
  fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
    (.mk core children)

/-- Packed terminal band `(node, β)` inside `root` (`core.childInput β = none`). -/
structure PackedTermBand {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} (hd : 1 ≤ d) {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    (ν₀ : Fin d × Bool → ℝ) (hν₀ : IsProbVec ν₀) where
  node : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀
  β : Fin node.core.D.numBands
  hTerm : node.core.childInput β = none

/-- Entry scale exponent of a `PackedNode` (`fe.inExp`) and exit scale (`inp.h_star`). -/
def PackedNode.outScale {A : Finset ℝ} {hA : A.Nonempty} {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1}
    {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : _} {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (v : PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) :
    DyadicScale := v.inp.h_star

/-- Entry and exit timestamps / scales / prices of a `PackedTermBand`. -/
noncomputable def PackedTermBand.entryStamp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp} {rootChildren : _} {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : ℕ :=
  SteinitzNode.bandStartStamp tb.node.core tb.node.children tb.node.fe.emb.off tb.β

noncomputable def PackedTermBand.exitStamp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp} {rootChildren : _} {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : ℕ :=
  if hβ : tb.β.1 + 1 < tb.node.core.D.numBands then
    SteinitzNode.bandStartStamp tb.node.core tb.node.children tb.node.fe.emb.off ⟨tb.β.1 + 1, hβ⟩
  else tb.node.fe.outStamp

def PackedTermBand.entryExp {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp} {rootChildren : _} {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : ℕ :=
  tb.node.core.bandEntryEffExp tb.β

def PackedTermBand.exitScale {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d} {rootInp : NodeInput d}
    {rootCore : NodeCore d rootInp} {rootChildren : _} {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (tb : PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀) : DyadicScale :=
  tb.node.core.bandExitScale tb.β

/-- Ordering relation on two `DyadicScale`s (`sc₁ ≤ sc₂`, where `.zero` is finest / top!). -/
def DyadicScale.le (sc₁ sc₂ : DyadicScale) : Prop :=
  match sc₁, sc₂ with
  | .dyadic e₁, .dyadic e₂ => e₁ ≤ e₂
  | .dyadic _, .zero => True
  | .zero, .zero => True
  | .zero, .dyadic _ => False

lemma DyadicScale.le_refl (sc : DyadicScale) : sc.le sc := by
  cases sc <;> simp [DyadicScale.le]

lemma DyadicScale.le_trans {a b c : DyadicScale} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp [DyadicScale.le] at h1 h2 ⊢
  exact h1.trans h2

/-- Helper: ordering relation between two disjoint intervals `(inStamp, inExp, inPrice)` to
`(outStamp, outScale, outPrice)` so we can prove pairwise DFS monotonicity uniformly for BOTH
`nodesInClass l` and `terminalBands`! -/
def IntervalPrecedes {d : ℕ}
    (outStamp₁ : ℕ) (outScale₁ : DyadicScale) (outPrice₁ : PriceFunc d)
    (inStamp₂ : ℕ) (inExp₂ : ℕ) (inPrice₂ : PriceFunc d) : Prop :=
  outStamp₁ ≤ inStamp₂ ∧
  outScale₁.le (.dyadic inExp₂) ∧
  (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) → inPrice₂.val u ≤ outPrice₁.val u)

/-- Recursive DFS list of all nodes of class `l` inside subtree `t`. -/
noncomputable def FullNodeEmbed.nodesInClass {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (l : ℕ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp},
      FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t →
      List (PackedNode (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
  | inp, .mk core children, fe => by
      classical
      exact if core.l = l then
        [⟨inp, core, children, fe⟩]
      else
        ((List.finRange core.D.numBands).map fun β =>
          if hSmall : (core.D.bands β).isLarge = false then
            if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
              if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
                FullNodeEmbed.nodesInClass l (fe.child β hSmall hBig hRet)
              else []
            else []
          else []).flatten

/-- Recursive DFS list of all terminal bands inside subtree `t`. -/
noncomputable def FullNodeEmbed.terminalBands {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp},
      FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t →
      List (PackedTermBand (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀)
  | inp, .mk core children, fe => by
      classical
      exact ((List.finRange core.D.numBands).map fun β =>
        if hSmall : (core.D.bands β).isLarge = false then
          if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
            if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
              FullNodeEmbed.terminalBands (fe.child β hSmall hBig hRet)
            else
              [⟨⟨inp, core, children, fe⟩, β, by
                unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet]⟩]
          else
            [⟨⟨inp, core, children, fe⟩, β, by
              unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_right hBig]⟩]
        else
          [⟨⟨inp, core, children, fe⟩, β, by
            unfold NodeCore.childInput; rw [dite_eq_right hSmall]⟩]).flatten

/-- Helper for `List.Pairwise` on flattened lists of blocks whose endpoints lie inside ordered slots! -/
lemma pairwise_flatten_of_blocks {α : Type*} {R : α → α → Prop} {L : List (List α)}
    (hinner : ∀ B ∈ L, B.Pairwise R)
    (hcross : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
      ∀ a ∈ L[i]'hi, ∀ b ∈ L[j]'hj, R a b) :
    L.flatten.Pairwise R := by
  induction L with
  | nil => simp
  | cons B Bs ih =>
      simp only [List.flatten_cons, List.pairwise_append]
      refine ⟨hinner B (List.mem_cons_self ..),
        ih (fun B' hB' => hinner B' (List.mem_cons_of_mem _ hB'))
          (fun i j hi hj hij a ha b hb =>
            hcross (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) a ha b hb),
        fun a ha b hb => ?_⟩
      obtain ⟨B', hB', hb'⟩ := List.mem_flatten.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB'
      exact hcross 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j) a ha b hb'

/-- **Exact containment & DFS pairwise ordering of `FullNodeEmbed.nodesInClass l`**:
every `v ∈ fe.nodesInClass l` has `v.core.l = l`, lies inside `[fe.inStamp, fe.outStamp]`,
has `fe.inExp ≤ v.fe.inExp` and `v.outScale ≤ inp.h_star` and `Γ(v.in) ≤ Γ(fe.in)` and
`Γ(fe.out) ≤ Γ(v.out)`, AND any two distinct `v₁, v₂` in DFS order satisfy `IntervalPrecedes`! -/
theorem FullNodeEmbed.nodesInClass_spec {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (l : ℕ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      (∀ v ∈ fe.nodesInClass l,
        v.core.l = l ∧
        fe.inStamp ≤ v.fe.inStamp ∧ v.fe.outStamp ≤ fe.outStamp ∧
        fe.inExp ≤ v.fe.inExp ∧ v.outScale.le inp.h_star ∧
        (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
          (PriceFunc.ofExtSpace hd v.inp.E v.inp.H).val u ≤ (PriceFunc.ofExtSpace hd inp.E inp.H).val u ∧
          (PriceFunc.ofExtSpace hd inp.E inp.K).val u ≤ (PriceFunc.ofExtSpace hd v.inp.E v.inp.K).val u)) ∧
      (fe.nodesInClass l).Pairwise (fun v₁ v₂ =>
        IntervalPrecedes v₁.fe.outStamp v₁.outScale (PriceFunc.ofExtSpace hd v₁.inp.E v₁.inp.K)
          v₂.fe.inStamp v₂.fe.inExp (PriceFunc.ofExtSpace hd v₂.inp.E v₂.inp.H))
  | inp, .mk core children, fe => by
      classical
      unfold FullNodeEmbed.nodesInClass
      split_ifs with hl
      · refine ⟨fun v hv => ?_, by simp⟩
        rw [List.mem_singleton.mp hv]
        exact ⟨hl, le_rfl, le_rfl, le_rfl, DyadicScale.le_refl _, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
      · -- Helper properties for each child block `β`:
        have hblk : ∀ (β : Fin core.D.numBands)
            (hSmall : (core.D.bands β).isLarge = false)
            (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
            (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card),
            let fc := fe.child β hSmall hBig hRet
            let cinp := core.mkChildInput β hSmall hBig hRet
            fe.inStamp ≤ fc.inStamp ∧ fc.outStamp ≤ fe.outStamp ∧
            fe.inExp ≤ fc.inExp ∧ cinp.h_star.le inp.h_star ∧
            (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
              (PriceFunc.ofExtSpace hd cinp.E cinp.H).val u ≤ (PriceFunc.ofExtSpace hd inp.E inp.H).val u ∧
              (PriceFunc.ofExtSpace hd inp.E inp.K).val u ≤ (PriceFunc.ofExtSpace hd cinp.E cinp.K).val u) := by
          intro β hSmall hBig hRet fc cinp
          refine ⟨fe.hin_le_off.trans (off_le_bandStartStamp core children fe.emb.off β), ?_, ?_, ?_, fun u hu => ?_⟩
          · dsimp only [fc, FullNodeEmbed.child]
            split_ifs with hβ
            · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
              exact (bandAfterStamp_le_end core children fe.emb.off β).trans fe.hoff_le_out
            · exact le_rfl
          · have h0 := fe.hnonroot_in core children rfl
            exact h0.trans (effScaleExp_mono inp.h_star (core.bandEntryRawExp_mono (Nat.zero_le β.1)))
          · change (core.bandExitScale β).le inp.h_star
            by_cases hβ : β.1 + 1 < core.D.numBands
            · rw [core.bandExitScale_eq_dyadic β hβ]
              cases hsc : inp.h_star with
              | zero => trivial
              | dyadic jStar =>
                  change effScaleExp inp.h_star _ ≤ jStar
                  rw [hsc]; exact effScaleExp_le_dyadic
            · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
              have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
              rw [hEq]; exact DyadicScale.le_refl _
          · refine ⟨PriceFunc.ofExtSpace_aug_le hd core (bandSuppA core.D β) hu, ?_⟩
            rw [← PriceFunc.ofExtSpace_aug_bot_eq hd core hu]
            exact PriceFunc.ofExtSpace_mono_subspace hd core.Ehat (augSubspace_mono le_rfl bot_le) hu
        constructor
        · intro v hv
          obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp hv
          obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
          split_ifs at hvB with hSmall hBig hRet
          · have hih := (FullNodeEmbed.nodesInClass_spec l (fe.child β hSmall hBig hRet)).1 v hvB
            have hb := hblk β hSmall hBig hRet
            exact ⟨hih.1, hb.1.trans hih.2.1, hih.2.2.1.trans hb.2.1, hb.2.2.1.trans hih.2.2.2.1,
              DyadicScale.le_trans hih.2.2.2.2.1 hb.2.2.2.1, fun u hu =>
                ⟨(hih.2.2.2.2.2 u hu).1.trans (hb.2.2.2.2 u hu).1,
                 (hb.2.2.2.2 u hu).2.trans (hih.2.2.2.2.2 u hu).2⟩⟩
          · exact nomatch hvB
          · exact nomatch hvB
          · exact nomatch hvB
        · refine pairwise_flatten_of_blocks ?_ ?_
          · intro B hB
            obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
            split_ifs with hSmall hBig hRet
            · exact (FullNodeEmbed.nodesInClass_spec l (fe.child β hSmall hBig hRet)).2
            · simp
            · simp
            · simp
          · intro i j hi hj hij v₁ hv₁ v₂ hv₂
            simp only [List.length_map, List.length_finRange] at hi hj
            simp only [List.getElem_map] at hv₁ hv₂
            let β₁ : Fin core.D.numBands := ⟨i, hi⟩
            let β₂ : Fin core.D.numBands := ⟨j, hj⟩
            have hfr1 : (List.finRange core.D.numBands)[i]'(by simpa using hi) = β₁ := Fin.ext (by simp [β₁])
            have hfr2 : (List.finRange core.D.numBands)[j]'(by simpa using hj) = β₂ := Fin.ext (by simp [β₂])
            rw [hfr1] at hv₁; rw [hfr2] at hv₂
            split_ifs at hv₁ with hS₁ hB₁ hR₁ <;> try exact absurd hv₁ (List.not_mem_nil)
            split_ifs at hv₂ with hS₂ hB₂ hR₂ <;> try exact absurd hv₂ (List.not_mem_nil)
            have h1 := (FullNodeEmbed.nodesInClass_spec l (fe.child β₁ hS₁ hB₁ hR₁)).1 v₁ hv₁
            have h2 := (FullNodeEmbed.nodesInClass_spec l (fe.child β₂ hS₂ hB₂ hR₂)).1 v₂ hv₂
            have hβ₁_lt : β₁.1 + 1 < core.D.numBands := by dsimp only [β₁, β₂]; omega
            refine ⟨?_, ?_, fun u hu => ?_⟩
            · -- `v₁.fe.outStamp ≤ fc₁.outStamp = start (β₁ + 1) ≤ start β₂ = fc₂.inStamp ≤ v₂.fe.inStamp`
              have hout1 : (fe.child β₁ hS₁ hB₁ hR₁).outStamp =
                  SteinitzNode.bandStartStamp core children fe.emb.off ⟨β₁.1 + 1, hβ₁_lt⟩ := by
                dsimp only [FullNodeEmbed.child]; rw [dite_eq_left hβ₁_lt]
              exact h1.2.2.1.trans (hout1.le.trans ((bandStartStamp_mono core children fe.emb.off
                (show β₁.1 + 1 ≤ β₂.1 by dsimp only [β₁, β₂]; omega)).trans h2.2.1))
            · -- `v₁.outScale ≤ bandExitScale β₁ = .dyadic (bandExitEffExp β₁) ≤ .dyadic (bandEntryEffExp β₂) ≤ .dyadic v₂.fe.inExp`
              have hsc1 : (core.mkChildInput β₁ hS₁ hB₁ hR₁).h_star = .dyadic (core.bandExitEffExp β₁) :=
                core.bandExitScale_eq_dyadic β₁ hβ₁_lt
              have hexp : core.bandExitEffExp β₁ ≤ core.bandEntryEffExp β₂ := by
                rw [core.bandExitEffExp_eq_nextEntry β₁ hβ₁_lt]
                exact effScaleExp_mono inp.h_star (core.bandEntryRawExp_mono (show β₁.1 + 1 ≤ β₂.1 by dsimp only [β₁, β₂]; omega))
              exact DyadicScale.le_trans h1.2.2.2.2.1
                (by rw [hsc1]; exact hexp.trans h2.2.2.2.1)
            · -- `Γ(v₂.in) ≤ Γ(H_{A_{β₂}}) ≤ Γ(H_{E_{β₁}}) ≤ Γ(v₁.out)`!
              have hsub : bandSuppA core.D β₂ ⊆ bandSuppE core.D β₁ := by
                rw [core.bandSuppE_eq_next_bandSuppA β₁ hβ₁_lt]
                unfold bandSuppA bandCutSupp
                have hws := core.D.winStart_mono (β₁ := ⟨β₁.1 + 1, hβ₁_lt⟩) (β₂ := β₂) (by dsimp only [β₁, β₂]; omega)
                intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
              have hmid := PriceFunc.ofExtSpace_mono_subspace hd core.Ehat
                (augSubspace_mono (K₁ := inp.K) le_rfl (coordSubspace_mono hsub)) hu
              exact ((h2.2.2.2.2.2 u hu).1.trans hmid).trans (h1.2.2.2.2.2 u hu).2

/-- **Exact containment & DFS pairwise ordering of `FullNodeEmbed.terminalBands`**! -/
theorem FullNodeEmbed.terminalBands_spec {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      (∀ tb ∈ fe.terminalBands,
        fe.inStamp ≤ tb.entryStamp ∧ tb.exitStamp ≤ fe.outStamp ∧
        fe.inExp ≤ tb.entryExp ∧ tb.exitScale.le inp.h_star ∧
        (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
          (PriceFunc.ofExtSpace hd tb.node.core.Ehat (augSubspace tb.node.inp.K (coordSubspace (bandSuppA tb.node.core.D tb.β)))).val u ≤
            (PriceFunc.ofExtSpace hd inp.E inp.H).val u ∧
          (PriceFunc.ofExtSpace hd inp.E inp.K).val u ≤
            (PriceFunc.ofExtSpace hd tb.node.core.Ehat (augSubspace tb.node.inp.K (coordSubspace (bandSuppE tb.node.core.D tb.β)))).val u)) ∧
      fe.terminalBands.Pairwise (fun tb₁ tb₂ =>
        IntervalPrecedes tb₁.exitStamp tb₁.exitScale
          (PriceFunc.ofExtSpace hd tb₁.node.core.Ehat (augSubspace tb₁.node.inp.K (coordSubspace (bandSuppE tb₁.node.core.D tb₁.β))))
          tb₂.entryStamp tb₂.entryExp
          (PriceFunc.ofExtSpace hd tb₂.node.core.Ehat (augSubspace tb₂.node.inp.K (coordSubspace (bandSuppA tb₂.node.core.D tb₂.β)))))
  | inp, .mk core children, fe => by
      classical
      unfold FullNodeEmbed.terminalBands
      -- Uniform per-band block properties (whether recursive child or single terminal band `β`)!
      have hband_spec : ∀ β : Fin core.D.numBands,
          let blk :=
            if hSmall : (core.D.bands β).isLarge = false then
              if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
                if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
                  FullNodeEmbed.terminalBands (fe.child β hSmall hBig hRet)
                else [⟨⟨inp, core, children, fe⟩, β, by unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet]⟩]
              else [⟨⟨inp, core, children, fe⟩, β, by unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_right hBig]⟩]
            else [⟨⟨inp, core, children, fe⟩, β, by unfold NodeCore.childInput; rw [dite_eq_right hSmall]⟩]
          (∀ tb ∈ blk,
            SteinitzNode.bandStartStamp core children fe.emb.off β ≤ tb.entryStamp ∧
            tb.exitStamp ≤ (if hβ : β.1 + 1 < core.D.numBands then
              SteinitzNode.bandStartStamp core children fe.emb.off ⟨β.1 + 1, hβ⟩ else fe.outStamp) ∧
            core.bandEntryEffExp β ≤ tb.entryExp ∧
            tb.exitScale.le (core.bandExitScale β) ∧
            (∀ u : Fin d → ℝ, (∀ j, 1 ≤ u j) →
              (PriceFunc.ofExtSpace hd tb.node.core.Ehat (augSubspace tb.node.inp.K (coordSubspace (bandSuppA tb.node.core.D tb.β)))).val u ≤
                (PriceFunc.ofExtSpace hd core.Ehat (augSubspace inp.K (coordSubspace (bandSuppA core.D β)))).val u ∧
              (PriceFunc.ofExtSpace hd core.Ehat (augSubspace inp.K (coordSubspace (bandSuppE core.D β)))).val u ≤
                (PriceFunc.ofExtSpace hd tb.node.core.Ehat (augSubspace tb.node.inp.K (coordSubspace (bandSuppE tb.node.core.D tb.β)))).val u)) ∧
          blk.Pairwise (fun tb₁ tb₂ =>
            IntervalPrecedes tb₁.exitStamp tb₁.exitScale
              (PriceFunc.ofExtSpace hd tb₁.node.core.Ehat (augSubspace tb₁.node.inp.K (coordSubspace (bandSuppE tb₁.node.core.D tb₁.β))))
              tb₂.entryStamp tb₂.entryExp
              (PriceFunc.ofExtSpace hd tb₂.node.core.Ehat (augSubspace tb₂.node.inp.K (coordSubspace (bandSuppA tb₂.node.core.D tb₂.β))))) := by
        intro β blk
        dsimp only [blk]
        by_cases hSmall : (core.D.bands β).isLarge = false
        · by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
            · simp only [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_left hRet]
              exact FullNodeEmbed.terminalBands_spec (fe.child β hSmall hBig hRet)
            · simp only [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet]
              refine ⟨fun tb htb => ?_, by simp⟩
              rw [List.mem_singleton.mp htb]
              exact ⟨le_rfl, le_rfl, le_rfl, DyadicScale.le_refl _, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
          · simp only [dite_eq_left hSmall, dite_eq_right hBig]
            refine ⟨fun tb htb => ?_, by simp⟩
            rw [List.mem_singleton.mp htb]
            exact ⟨le_rfl, le_rfl, le_rfl, DyadicScale.le_refl _, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
        · simp only [dite_eq_right hSmall]
          refine ⟨fun tb htb => ?_, by simp⟩
          rw [List.mem_singleton.mp htb]
          exact ⟨le_rfl, le_rfl, le_rfl, DyadicScale.le_refl _, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
      constructor
      · intro tb htb
        obtain ⟨B, hB, htbB⟩ := List.mem_flatten.mp htb
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB
        have hb := (hband_spec β).1 tb htbB
        refine ⟨(fe.hin_le_off.trans (off_le_bandStartStamp core children fe.emb.off β)).trans hb.1,
          hb.2.1.trans ?_, ?_, DyadicScale.le_trans hb.2.2.2.1 ?_, fun u hu => ?_⟩
        · split_ifs with hβ
          · rw [← bandAfterStamp_eq_nextStart core children fe.emb.off β hβ]
            exact (bandAfterStamp_le_end core children fe.emb.off β).trans fe.hoff_le_out
          · exact le_rfl
        · exact ((fe.hnonroot_in core children rfl).trans
            (effScaleExp_mono inp.h_star (core.bandEntryRawExp_mono (Nat.zero_le β.1)))).trans hb.2.2.1
        · by_cases hβ : β.1 + 1 < core.D.numBands
          · rw [core.bandExitScale_eq_dyadic β hβ]
            cases hsc : inp.h_star with
            | zero => trivial
            | dyadic jStar => change effScaleExp inp.h_star _ ≤ jStar; rw [hsc]; exact effScaleExp_le_dyadic
          · have hnxt : (core.D.bands β).nextStart = none := by rw [core.D.nextStart_eq β, dite_eq_right hβ]
            have hEq : core.bandExitScale β = inp.h_star := by unfold NodeCore.bandExitScale; rw [hnxt]
            rw [hEq]; exact DyadicScale.le_refl _
        · refine ⟨(hb.2.2.2.2 u hu).1.trans (PriceFunc.ofExtSpace_aug_le hd core (bandSuppA core.D β) hu), ?_⟩
          rw [← PriceFunc.ofExtSpace_aug_bot_eq hd core hu]
          exact (PriceFunc.ofExtSpace_mono_subspace hd core.Ehat (augSubspace_mono le_rfl bot_le) hu).trans
            (hb.2.2.2.2 u hu).2
      · refine pairwise_flatten_of_blocks ?_ ?_
        · intro B hB; obtain ⟨β, _, rfl⟩ := List.mem_map.mp hB; exact (hband_spec β).2
        · intro i j hi hj hij tb₁ htb₁ tb₂ htb₂
          simp only [List.length_map, List.length_finRange] at hi hj
          simp only [List.getElem_map] at htb₁ htb₂
          let β₁ : Fin core.D.numBands := ⟨i, hi⟩
          let β₂ : Fin core.D.numBands := ⟨j, hj⟩
          have hfr1 : (List.finRange core.D.numBands)[i]'(by simpa using hi) = β₁ := Fin.ext (by simp [β₁])
          have hfr2 : (List.finRange core.D.numBands)[j]'(by simpa using hj) = β₂ := Fin.ext (by simp [β₂])
          rw [hfr1] at htb₁; rw [hfr2] at htb₂
          have h1 := (hband_spec β₁).1 tb₁ htb₁
          have h2 := (hband_spec β₂).1 tb₂ htb₂
          have hβ₁_lt : β₁.1 + 1 < core.D.numBands := by dsimp only [β₁, β₂]; omega
          refine ⟨?_, ?_, fun u hu => ?_⟩
          · have hout1 := h1.2.1
            rw [dite_eq_left hβ₁_lt] at hout1
            exact hout1.trans ((bandStartStamp_mono core children fe.emb.off
              (show β₁.1 + 1 ≤ β₂.1 by dsimp only [β₁, β₂]; omega)).trans h2.1)
          · have hsc1 := core.bandExitScale_eq_dyadic β₁ hβ₁_lt
            have hexp : core.bandExitEffExp β₁ ≤ core.bandEntryEffExp β₂ := by
              rw [core.bandExitEffExp_eq_nextEntry β₁ hβ₁_lt]
              exact effScaleExp_mono inp.h_star (core.bandEntryRawExp_mono (show β₁.1 + 1 ≤ β₂.1 by dsimp only [β₁, β₂]; omega))
            exact DyadicScale.le_trans h1.2.2.2.1 (by rw [hsc1]; exact hexp.trans h2.2.2.1)
          · have hsub : bandSuppA core.D β₂ ⊆ bandSuppE core.D β₁ := by
              rw [core.bandSuppE_eq_next_bandSuppA β₁ hβ₁_lt]
              unfold bandSuppA bandCutSupp
              have hws := core.D.winStart_mono (β₁ := ⟨β₁.1 + 1, hβ₁_lt⟩) (β₂ := β₂) (by dsimp only [β₁, β₂]; omega)
              intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
            have hmid := PriceFunc.ofExtSpace_mono_subspace hd core.Ehat
              (augSubspace_mono (K₁ := inp.K) le_rfl (coordSubspace_mono hsub)) hu
            exact ((h2.2.2.2.2 u hu).1.trans hmid).trans (h1.2.2.2.2 u hu).2

/-- Exact accounting: summing `f v.inp.q v.core.D.numBands v.core.boundaryRank` over `fe.nodesInClass l`
equals `t.toSubdivTree.classSum l f`! -/
theorem FullNodeEmbed.sum_nodesInClass_eq_classSum {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀}
    (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      ((fe.nodesInClass l).map fun v => f v.inp.q v.core.D.numBands v.core.boundaryRank).sum =
        t.toSubdivTree.classSum l f
  | inp, .mk core children, fe => by
      classical
      have hclass_iff : (2 ^ l ≤ inp.q ∧ inp.q < 2 ^ (l + 1)) ↔ core.l = l := by
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : core.l + 1 ≤ l := hlt
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
            have := core.hl_hi; omega
          · have hle : l + 1 ≤ core.l := hgt
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
            have := core.hl_lo; omega
        · rintro rfl; exact ⟨core.hl_lo, core.hl_hi⟩
      have hzero_of_lt : ∀ {inp' : NodeInput d} (t' : SteinitzNode d inp'),
          inp'.q < 2 ^ l → t'.toSubdivTree.classSum l f = 0 := by
        intro inp' t'
        induction t' with
        | @mk inp'' cCore cCh ih =>
            intro hlt
            simp only [SteinitzNode.toSubdivTree, SubdivTree.classSum]
            rw [ite_eq_right (fun h => not_lt.mpr h.1 hlt), zero_add]
            rw [List.map_map]
            have hsum0 : ∀ (L : List (Fin cCore.D.numBands)) (g : Fin cCore.D.numBands → ℝ),
                (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := by
              intro L g hg; induction L with
              | nil => simp
              | cons x xs ihs => simp [hg x (List.mem_cons_self ..), ihs fun y hy => hg y (List.mem_cons_of_mem _ hy)]
            refine hsum0 _ _ fun β _ => ?_
            dsimp only [Function.comp_apply]
            split
            · rename_i cinp hSome
              obtain ⟨hS, hB, hR, rfl⟩ := cCore.childInput_some_elim hSome
              have h2B := (eq_hierarchy inp''.hq).2.2.2.1
              have hr1 : (cCore.mkChildInput β hS hB hR).q < 2 * bandB inp''.q := cCore.D.rank_small β hS
              have hq1 : (1 : ℝ) ≤ (inp''.q : ℝ) := by have := q_pos_of_largeBandDim inp''.hq; exact_mod_cast (by omega : 1 ≤ inp''.q)
              have hq4 : (inp''.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp''.q : ℝ) :=
                (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
              have hr1' : ((cCore.mkChildInput β hS hB hR).q : ℝ) < 2 * (bandB inp''.q : ℝ) := by
                simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hr1
              have hq_lt : (cCore.mkChildInput β hS hB hR).q < inp''.q :=
                (Nat.cast_lt (α := ℝ)).mp (lt_of_lt_of_le hr1' (h2B.le.trans hq4))
              exact ih β _ hSome (hq_lt.trans hlt)
            · simp [SubdivTree.classSum]
      unfold FullNodeEmbed.nodesInClass
      simp only [SteinitzNode.toSubdivTree, SubdivTree.classSum]
      by_cases hl : core.l = l
      · rw [ite_eq_left hl, ite_eq_left (hclass_iff.mpr hl)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        suffices hch0 : ((List.map (SubdivTree.classSum l f)
            (List.map (fun β => match h : core.childInput β with
              | some cinp => (children β cinp h).toSubdivTree
              | none => SubdivTree.leaf (∑ i ∈ (core.D.bands β).groups, core.data.r i))
              (List.finRange core.D.numBands))).sum) = 0 by
          exact (add_zero _).symm.trans (congrArg _ hch0.symm)
        rw [List.map_map]
        have hsum0 : ∀ (L : List (Fin core.D.numBands)) (g : Fin core.D.numBands → ℝ),
            (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := by
          intro L g hg; induction L with
          | nil => simp
          | cons x xs ihs => simp [hg x (List.mem_cons_self ..), ihs fun y hy => hg y (List.mem_cons_of_mem _ hy)]
        refine hsum0 _ _ fun β _ => ?_
        dsimp only [Function.comp_apply]
        split
        · rename_i cinp hSome
          obtain ⟨hS, hB, hR, rfl⟩ := core.childInput_some_elim hSome
          cases hch : children β _ hSome with
          | mk cCore cCh =>
              have hlt := child_class_lt core β hS hB hR cCore
              have hqlt : (core.mkChildInput β hS hB hR).q < 2 ^ l := by
                have h1 := cCore.hl_hi
                have h2 : 2 ^ (cCore.l + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [← hch]
              exact hzero_of_lt (children β _ hSome) hqlt
        · simp [SubdivTree.classSum]
      · rw [ite_eq_right hl, ite_eq_right (fun h => hl (hclass_iff.mp h)), zero_add]
        rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun β _ => ?_
        dsimp only [Function.comp_apply]
        by_cases hS : (core.D.bands β).isLarge = false
        · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
            · rw [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
              have hSome := core.childInput_eq_some β hS hB hR
              split
              · rename_i cinp hSome'
                rw [hSome'] at hSome; injection hSome with hEq; subst hEq
                exact FullNodeEmbed.sum_nodesInClass_eq_classSum l f (fe.child β hS hB hR)
              · rename_i hN; rw [hN] at hSome; cases hSome
            · rw [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR]
              have hNone : core.childInput β = none := by
                unfold NodeCore.childInput; rw [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR]
              split
              · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
              · simp [SubdivTree.classSum]
          · rw [dite_eq_left hS, dite_eq_right hB]
            have hNone : core.childInput β = none := by
              unfold NodeCore.childInput; rw [dite_eq_left hS, dite_eq_right hB]
            split
            · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
            · simp [SubdivTree.classSum]
        · rw [dite_eq_right hS]
          have hNone : core.childInput β = none := by
            unfold NodeCore.childInput; rw [dite_eq_right hS]
          split
          · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
          · simp [SubdivTree.classSum]

/-- Exact accounting: summing `r_β` over `fe.terminalBands` equals `t.toSubdivTree.leafRankSum`! -/
theorem FullNodeEmbed.sum_terminalBands_eq_leafRankSum {A : Finset ℝ} {hA : A.Nonempty}
    {hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1} {d : ℕ} {hd : 1 ≤ d}
    {rootInp : NodeInput d} {rootCore : NodeCore d rootInp}
    {rootChildren : ∀ (β : Fin rootCore.D.numBands) (cinp : NodeInput d),
      rootCore.childInput β = some cinp → SteinitzNode d cinp}
    {ν₀ : Fin d × Bool → ℝ} {hν₀ : IsProbVec ν₀} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp}
      (fe : FullNodeEmbed (rootCore := rootCore) (rootChildren := rootChildren) hA hAsub hd ν₀ hν₀ t),
      (fe.terminalBands.map fun tb =>
        ((∑ i ∈ (tb.node.core.D.bands tb.β).groups, tb.node.core.data.r i : ℕ) : ℝ)).sum =
        t.toSubdivTree.leafRankSum
  | inp, .mk core children, fe => by
      classical
      unfold FullNodeEmbed.terminalBands
      simp only [SteinitzNode.toSubdivTree, SubdivTree.leafRankSum]
      rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun β _ => ?_
      dsimp only [Function.comp_apply]
      by_cases hS : (core.D.bands β).isLarge = false
      · by_cases hB : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
        · by_cases hR : 1 ≤ (core.smallSetup β hS hB).retIdx.card
          · rw [dite_eq_left hS, dite_eq_left hB, dite_eq_left hR]
            have hSome := core.childInput_eq_some β hS hB hR
            split
            · rename_i cinp hSome'
              rw [hSome'] at hSome; injection hSome with hEq; subst hEq
              exact FullNodeEmbed.sum_terminalBands_eq_leafRankSum (fe.child β hS hB hR)
            · rename_i hN; rw [hN] at hSome; cases hSome
          · rw [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR]
            have hNone : core.childInput β = none := by
              unfold NodeCore.childInput; rw [dite_eq_left hS, dite_eq_left hB, dite_eq_right hR]
            split
            · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
            · simp [SubdivTree.leafRankSum]
        · rw [dite_eq_left hS, dite_eq_right hB]
          have hNone : core.childInput β = none := by
            unfold NodeCore.childInput; rw [dite_eq_left hS, dite_eq_right hB]
          split
          · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
          · simp [SubdivTree.leafRankSum]
      · rw [dite_eq_right hS]
        have hNone : core.childInput β = none := by
          unfold NodeCore.childInput; rw [dite_eq_right hS]
        split
        · rename_i cinp hSome'; rw [hNone] at hSome'; cases hSome'
        · simp [SubdivTree.leafRankSum]

end SharpSteinitz
