module

public import SharpSteinitz.TreePlayData

@[expose] public section

/-!
# Deterministic Per-Node Control Implementation, Clip/Direct Helpers, and Exact `node_identity` Expansion

Given any `t : SteinitzNode d inp`, incoming profile package `q_in`, auxiliary rows `a_aux`,
and reply `r : NodeReply A t`:
1. Packs nodal controls for large and small bands (zeroing trivial `j = 0` slots, where
   `hatCtrlScalar 0 = 0`) and applies `band_action_modified_profiles` to produce `bandProf q_in r`,
   proving `hImpl_Z`, `hImpl_E0`, `hImpl_l1`, `hqBand_01`, `hqBand_lip`, `hqBand_interp`, and
   `nodeCtrlTot_l2Norm_le`.
2. Deterministically constructs `small_band_clip` outputs (`tF, qPrime, cClip`) and
   `direct_band_assign` outputs (`tDirect, wDirect`) depending ONLY on `(q_in, a_aux, r)`.
3. Defines the exact tables `prelimMarks`, `bandEta0`, `bandEta`, `bandW`, `bandU0`, `bandY`,
   `bandR`, `nodeDv`, and `nodeRemVec`, and proves the exact recursive expansion
   `tree_node_identity` and root payoff identity `table_eq_nodeRemVec` with ZERO residual!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix

attribute [local instance] instFintypeNodeReply instDecidableEqNodeReply
  instFintypeCtrlSite instDecidableEqCtrlSite

lemma l2Norm_zero_vec {m : ℕ} : l2Norm (0 : Fin m → ℝ) = 0 := by
  simp [l2Norm, l2NormSq]

lemma l2Norm_add_le_vec {m : ℕ} (x y : Fin m → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hcs : ∑ i : Fin m, x i * y i ≤ l2Norm x * l2Norm y := by
    have hsq : (∑ i : Fin m, x i * y i) ^ 2 ≤ (l2Norm x * l2Norm y) ^ 2 := by
      rw [mul_pow, l2Norm_sq, l2Norm_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    exact le_of_sq_le_sq hsq (mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y))
  have hsum : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hexp : l2NormSq (x + y) = l2NormSq x + l2NormSq y + 2 * ∑ i : Fin m, x i * y i := by
      unfold l2NormSq
      have : ∀ i : Fin m, (x i + y i) ^ 2 = (x i) ^ 2 + (y i) ^ 2 + 2 * (x i * y i) := fun i => by ring
      simp_rw [Pi.add_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]
    linarith only [hcs]
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)))

lemma l2Norm_sum_le_vec {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → Fin m → ℝ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm_zero_vec]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l2Norm_add_le_vec _ _).trans (add_le_add le_rfl ih)

lemma hatInterp_smul_real (s : DyadicScale) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hatInterp s (fun t => c * f t) x = c * hatInterp s f x := by
  cases s with
  | zero => rfl
  | dyadic j => simp [hatInterp, hatInterpDyadic, Finset.mul_sum, smul_eq_mul, mul_left_comm]

/-! ### Part 1: Interpolation Helpers (`hatInterp` & `hatCtrlScalar`) -/

lemma hatInterp_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : DyadicScale) (f g : ℝ → E) (x : ℝ) :
    hatInterp s (fun t => f t + g t) x = hatInterp s f x + hatInterp s g x := by
  cases s with
  | zero => rfl
  | dyadic j =>
      simp only [hatInterp, hatInterpDyadic, smul_add, Finset.sum_add_distrib]

lemma hatInterp_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : DyadicScale) (S : Finset ι) (f : ι → ℝ → E) (x : ℝ) :
    hatInterp s (fun t => ∑ i ∈ S, f i t) x = ∑ i ∈ S, hatInterp s (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      cases s with
      | zero => simp [hatInterp]
      | dyadic j => simp [hatInterp, hatInterpDyadic]
  | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [hatInterp_add, ih]

lemma hatInterp_zero_fn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : DyadicScale) (x : ℝ) :
    hatInterp s (fun _ => (0 : E)) x = 0 := by
  cases s with
  | zero => rfl
  | dyadic j => simp [hatInterp, hatInterpDyadic]

lemma hatInterp_at_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : DyadicScale) (f : ℝ → E) :
    hatInterp s f 0 = f 0 := by
  cases s with
  | zero => rfl
  | dyadic j =>
      simpa [hatInterp, dyadicNode] using hatInterpDyadic_at_node j f ⟨0, pow_pos (by decide) j⟩

lemma hatCtrlScalar_zero_exp (c : Fin (2 ^ 0) → ℝ) (x : ℝ) :
    hatCtrlScalar 0 c x = 0 := by
  unfold hatCtrlScalar
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr : r = ⟨0, by decide⟩ := Fin.ext (by have := r.2; simp at this; omega)
  simp [hr]

lemma hatCtrlScalar_zero_fn (j : ℕ) (x : ℝ) :
    hatCtrlScalar j (fun _ => 0) x = 0 := by
  simp [hatCtrlScalar]

lemma hatCtrlScalar_eq_hatInterpDyadic (j : ℕ) (c : Fin (2 ^ j) → ℝ) (x : ℝ) :
    hatCtrlScalar j c x =
      hatInterpDyadic j (fun t => c (leftCellIdx j t) - c ⟨0, pow_pos (by decide) j⟩) x := by
  unfold hatCtrlScalar hatInterpDyadic
  refine Finset.sum_congr rfl fun k _ => ?_
  have hL : leftCellIdx j (dyadicNode j k) = k := by
    have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hk_lt : (k.1 : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast k.2
    have hfr : Int.fract (dyadicNode j k) = dyadicNode j k :=
      Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hk_lt⟩
    have hmul : Int.fract (dyadicNode j k) * ((2 ^ j : ℕ) : ℝ) = (k.1 : ℝ) := by
      rw [hfr, dyadicNode]; push_cast; field_simp
    ext; dsimp only [leftCellIdx]; rw [hmul, Int.floor_natCast]; simp
  dsimp only
  rw [hL, smul_eq_mul]

/-- Any `hatCtrlScalar` on an effective scale `e = effScaleExp h_star jRaw` is fixed by `hatInterp h_star`! -/
lemma hatInterp_hatCtrlScalar (h_star : DyadicScale) (jRaw : ℕ)
    (c : Fin (2 ^ effScaleExp h_star jRaw) → ℝ) (x : ℝ) :
    hatInterp h_star (hatCtrlScalar (effScaleExp h_star jRaw) c) x =
      hatCtrlScalar (effScaleExp h_star jRaw) c x := by
  have hf : hatCtrlScalar (effScaleExp h_star jRaw) c =
      hatInterp (.dyadic (effScaleExp h_star jRaw))
        (fun t => c (leftCellIdx (effScaleExp h_star jRaw) t) -
          c ⟨0, pow_pos (by decide) (effScaleExp h_star jRaw)⟩) :=
    funext (hatCtrlScalar_eq_hatInterpDyadic (effScaleExp h_star jRaw) c)
  rw [hf, eq_hats]
  have hco : h_star.coarser (.dyadic (effScaleExp h_star jRaw)) = .dyadic (effScaleExp h_star jRaw) := by
    cases h_star with
    | zero => rfl
    | dyadic jStar =>
        simp [DyadicScale.coarser, effScaleExp]
  rw [hco]

/-- A `hatCtrlScalar` on a coarser dyadic mesh `j₁ ≤ j₂` is exactly affine on every `j₂`-cell! -/
lemma hatCtrlScalar_affine_on_finer_cell {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂)
    (c : Fin (2 ^ j₁) → ℝ) (cell : Fin (2 ^ j₂)) {x : ℝ}
    (hx_lo : dyadicNode j₂ cell ≤ x)
    (hx_hi : x ≤ dyadicNode j₂ cell + (2 : ℝ) ^ (-(j₂ : ℤ))) :
    let u_c := dyadicNode j₂ cell
    let v_c := u_c + (2 : ℝ) ^ (-(j₂ : ℤ))
    let θ := (x - u_c) / (2 : ℝ) ^ (-(j₂ : ℤ))
    (1 - θ) * hatCtrlScalar j₁ c u_c + θ * hatCtrlScalar j₁ c v_c = hatCtrlScalar j₁ c x := by
  intro u_c v_c θ
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j₂ : ℤ)) := by positivity
  rcases eq_or_lt_of_le hx_hi with rfl | hx_lt
  · have hθ1 : θ = 1 := by
      dsimp only [θ, u_c]; rw [add_sub_cancel_left, div_self hh_pos.ne']
    rw [hθ1]; ring
  · have hf : hatCtrlScalar j₁ c =
        hatInterp (.dyadic j₁) (fun t => c (leftCellIdx j₁ t) - c ⟨0, pow_pos (by decide) j₁⟩) :=
      funext (hatCtrlScalar_eq_hatInterpDyadic j₁ c)
    have hfix : ∀ t : ℝ, hatInterpDyadic j₂ (hatCtrlScalar j₁ c) t = hatCtrlScalar j₁ c t := fun t => by
      change hatInterp (.dyadic j₂) (hatCtrlScalar j₁ c) t = _
      rw [hf, eq_hats]
      have hco : (DyadicScale.dyadic j₂).coarser (.dyadic j₁) = .dyadic j₁ := by
        simp [DyadicScale.coarser, min_eq_right hle]
      rw [hco]
    have hu0 : 0 ≤ u_c := by unfold u_c dyadicNode; positivity
    have hv1 : v_c ≤ 1 := by
      have hc1 : (cell.1 : ℝ) + 1 ≤ (2 ^ j₂ : ℝ) := by exact_mod_cast cell.2
      have hpow : (0 : ℝ) < (2 ^ j₂ : ℝ) := by positivity
      dsimp only [v_c, u_c, dyadicNode]
      rw [zpow_neg, zpow_natCast, ← one_div, ← add_div]
      exact (div_le_one hpow).mpr hc1
    have hx0 : 0 ≤ x := hu0.trans hx_lo
    have hx1 : x < 1 := hx_lt.trans_le hv1
    have hcell := hatInterpDyadic_eq_cell_unit j₂ (f := hatCtrlScalar j₁ c)
      (by rw [hatCtrlScalar_zero, hatCtrlScalar_one]) hx0 hx1
    have hpow_pos : (0 : ℝ) < (2 ^ j₂ : ℝ) := by positivity
    have hleft_eq : leftCellIdx j₂ x = cell := by
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
      have hlo' : (cell.1 : ℝ) ≤ x * ((2 ^ j₂ : ℕ) : ℝ) := by
        have h1 : dyadicNode j₂ cell * (2 ^ j₂ : ℝ) ≤ x * (2 ^ j₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hx_lo hpow_pos.le
        unfold dyadicNode at h1; rw [div_mul_cancel₀ _ hpow_pos.ne'] at h1
        simpa using h1
      have hhi' : x * ((2 ^ j₂ : ℕ) : ℝ) < (cell.1 : ℝ) + 1 := by
        have h1 : x * (2 ^ j₂ : ℝ) < (dyadicNode j₂ cell + (2 : ℝ) ^ (-(j₂ : ℤ))) * (2 ^ j₂ : ℝ) :=
          mul_lt_mul_of_pos_right hx_lt hpow_pos
        have h2 : (dyadicNode j₂ cell + (2 : ℝ) ^ (-(j₂ : ℤ))) * (2 ^ j₂ : ℝ) = (cell.1 : ℝ) + 1 := by
          unfold dyadicNode; rw [zpow_neg, zpow_natCast, add_mul, div_mul_cancel₀ _ hpow_pos.ne',
            inv_mul_cancel₀ hpow_pos.ne']
        rw [h2] at h1; simpa using h1
      have hfl : ⌊x * ((2 ^ j₂ : ℕ) : ℝ)⌋ = (cell.1 : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
      ext; dsimp only [leftCellIdx]; rw [hfr, hfl]; simp
    have hθ_eq : cellFrac j₂ x = θ := by
      have h1 := hcell.2.2.2.2.2.2.1
      rw [hleft_eq] at h1
      have hsub : x - u_c = cellFrac j₂ x * (2 : ℝ) ^ (-(j₂ : ℤ)) := by
        dsimp only [u_c]; linarith only [h1]
      dsimp only [θ]; rw [hsub, mul_div_cancel_right₀ _ hh_pos.ne']
    have hinterp := hcell.2.2.2.2.2.2.2
    rw [hleft_eq, hθ_eq, hfix x] at hinterp
    simpa only [u_c, v_c, smul_eq_mul] using hinterp.symm

lemma hatCtrlScalar_cast {e₁ e₂ : ℕ} (h : e₁ = e₂) (c : Fin (2 ^ e₂) → ℝ) (x : ℝ) :
    hatCtrlScalar e₁ (fun m => c (cast (congrArg (fun e => Fin (2 ^ e)) h) m)) x =
      hatCtrlScalar e₂ c x := by
  subst h; rfl

lemma hatCtrlScalar_abs_le {j : ℕ} {c : Fin (2 ^ j) → ℝ} {B : ℝ}
    (hc : ∀ m, |c m| ≤ B) (x : ℝ) :
    |hatCtrlScalar j c x| ≤ 2 * B := by
  unfold hatCtrlScalar
  calc |∑ m : Fin (2 ^ j), hatWeight j x m * (c m - c ⟨0, pow_pos (by decide) j⟩)|
      ≤ ∑ m : Fin (2 ^ j), |hatWeight j x m * (c m - c ⟨0, pow_pos (by decide) j⟩)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin (2 ^ j), hatWeight j x m * (2 * B) :=
        Finset.sum_le_sum fun m _ => by
          rw [abs_mul, abs_of_nonneg (hatWeight_nonneg j x m)]
          refine mul_le_mul_of_nonneg_left ?_ (hatWeight_nonneg j x m)
          have h1 := abs_sub (c m) (c ⟨0, pow_pos (by decide) j⟩)
          linarith only [h1, hc m, hc ⟨0, pow_pos (by decide) j⟩]
    _ = 2 * B := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]

/-! ### Part 2: Basic Dimension, Band-Count, and Bin-Size Arithmetic Helpers -/

lemma NodeCore.numBands_le_six_q_add_two {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) :
    core.D.numBands ≤ 6 * inp.q + 2 := by
  have hdisj : core.D.numBands ≤ core.data.m := by
    have hnon : ∀ β : Fin core.D.numBands, ∃ g : Fin core.data.m, g ∈ (core.D.bands β).groups :=
      fun β => (core.D.bands β).groups_nonempty
    choose gOf hgOf using hnon
    have hinj : Function.Injective gOf := fun β₁ β₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (core.D.band_disj _ _ hne) (hgOf β₁) (heq ▸ hgOf β₂)
    simpa using Fintype.card_le_of_injective gOf hinj
  have hm := core.data.m_le
  have hk := core.hk_le
  omega

lemma NodeCore.numBands_le_eight_q {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) :
    core.D.numBands ≤ 8 * inp.q := by
  have := core.numBands_le_six_q_add_two
  have := q_pos_of_largeBandDim inp.hq
  omega

lemma NodeCore.two_numBands_le_64q {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) :
    2 * core.D.numBands ≤ 64 * inp.q := by
  have := core.numBands_le_eight_q; omega

lemma bandWinStart_step_le {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) {β₁ β₂ : Fin D.numBands} (hlt : β₁.1 < β₂.1) :
    (D.bands β₁).winStart + (bandW q : ℤ) ≤ (D.bands β₂).winStart := by
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  induction g generalizing β₂ with
  | zero =>
      have h1 : β₁.1 + 1 < D.numBands := by have := β₂.2; omega
      have hEq : (⟨β₁.1 + 1, h1⟩ : Fin D.numBands) = β₂ := Fin.ext (by dsimp only; omega)
      rw [← hEq]; exact (D.winStart_step β₁ h1).1
  | succ g ih =>
      have hprev : β₂.1 - 1 < D.numBands := by have := β₂.2; omega
      let βm : Fin D.numBands := ⟨β₂.1 - 1, hprev⟩
      have h1 := ih (β₂ := βm) (by dsimp only [βm]; omega) (by dsimp only [βm]; omega)
      have h2 := (D.winStart_step βm (by dsimp only [βm]; have := β₂.2; omega)).1
      have hEq : (⟨βm.1 + 1, by dsimp only [βm]; have := β₂.2; omega⟩ : Fin D.numBands) = β₂ :=
        Fin.ext (by dsimp only [βm]; omega)
      rw [hEq] at h2
      have hW0 : (0 : ℤ) ≤ (bandW q : ℤ) := Nat.cast_nonneg _
      omega

lemma bandWinStart_mono {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) {β₁ β₂ : Fin D.numBands} (hle : β₁.1 ≤ β₂.1) :
    (D.bands β₁).winStart ≤ (D.bands β₂).winStart := by
  rcases eq_or_lt_of_le hle with hEq | hlt
  · exact (congrArg (fun β => (D.bands β).winStart) (Fin.ext hEq)).le
  · have := bandWinStart_step_le D hlt
    have hW0 : (0 : ℤ) ≤ (bandW q : ℤ) := Nat.cast_nonneg _
    omega

lemma bandM_pos {q : ℕ} : 0 < bandM q := by unfold bandM; positivity

lemma bandM_gt_one {q : ℕ} (hq : IsLargeBandDim q) : 1 < bandM q := by
  unfold bandM
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))

lemma bandT_pos {q : ℕ} : 0 < bandT q := by unfold bandT; positivity

lemma bandT_gt_one {q : ℕ} (hq : IsLargeBandDim q) : 1 < bandT q := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
  exact lt_of_lt_of_le h1 (bandT_ge_two_pow_100 hq)

lemma bandW_ge_10000 {q : ℕ} (hq : IsLargeBandDim q) : 10000 ≤ bandW q := by
  have hL := bandL_ge_10_pow_100 hq
  have h1 : 10000 ≤ bandL q := le_trans (by norm_num)
    ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 4 ≤ 100)).trans hL)
  exact h1.trans ((pow_one (bandL q)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))

lemma q_ge_1000_of_large {q : ℕ} (hq : IsLargeBandDim q) : (1000 : ℝ) ≤ (q : ℝ) := by
  have hL := bandL_ge_two_pow_30 hq
  have h1 := (two_pow_bandL_bounds (q_pos_of_largeBandDim hq)).1
  have h2 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
    have : (12 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 12 ≤ 2 ^ 30).trans hL)
    linarith only [this]
  exact (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans h1)

lemma bandBin_nPre_ge {q N : ℕ} (hq : IsLargeBandDim q) (hN : 1 ≤ N) {b : ℤ}
    (hb : b ≤ (bandBin q N : ℤ)) :
    (bandM q) ^ (b : ℝ) ≤ (N : ℝ) := by
  have hM_gt1 := bandM_gt_one hq
  have hlog : bandBin q N * bandL q ^ 8 ≤ Nat.log 2 N := Nat.div_mul_le_self _ _
  have h2pow : (2 : ℝ) ^ (bandBin q N * bandL q ^ 8 : ℕ) ≤ (N : ℝ) := by
    have h1 : 2 ^ (bandBin q N * bandL q ^ 8) ≤ 2 ^ (Nat.log 2 N) := Nat.pow_le_pow_right (by decide) hlog
    have h2 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast h1.trans h2
  have hMeq : (bandM q) ^ ((bandBin q N : ℕ) : ℝ) = (2 : ℝ) ^ (bandBin q N * bandL q ^ 8 : ℕ) := by
    unfold bandM
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ)]
    congr 1; push_cast; ring
  have hle_r : (b : ℝ) ≤ ((bandBin q N : ℕ) : ℝ) := by exact_mod_cast hb
  exact (Real.rpow_le_rpow_of_exponent_le hM_gt1.le hle_r).trans (hMeq.le.trans h2pow)

lemma bandBin_nPre_lt {q N : ℕ} (hq : IsLargeBandDim q) {b : ℤ}
    (hb : (bandBin q N : ℤ) < b) :
    (N : ℝ) < (bandM q) ^ (b : ℝ) := by
  have hL8_pos : 0 < bandL q ^ 8 := by have := bandL_ge_two_pow_30 hq; positivity
  have hb_nat : bandBin q N + 1 ≤ Int.toNat b := by omega
  have hlog_lt : Nat.log 2 N < (bandBin q N + 1) * bandL q ^ 8 := by
    unfold bandBin
    have h := Nat.lt_div_mul_add (a := Nat.log 2 N) hL8_pos
    linarith only [h, show (Nat.log 2 N / bandL q ^ 8 + 1) * bandL q ^ 8 =
      Nat.log 2 N / bandL q ^ 8 * bandL q ^ 8 + bandL q ^ 8 by ring]
  have hN_lt : N < 2 ^ (Int.toNat b * bandL q ^ 8) := by
    have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two N
    have h2 : Nat.log 2 N + 1 ≤ Int.toNat b * bandL q ^ 8 := by
      have : (bandBin q N + 1) * bandL q ^ 8 ≤ Int.toNat b * bandL q ^ 8 :=
        Nat.mul_le_mul_right _ hb_nat
      omega
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) h2)
  have hMeq : (bandM q) ^ (b : ℝ) = (2 : ℝ) ^ (Int.toNat b * bandL q ^ 8 : ℕ) := by
    unfold bandM
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ)]
    have hbc : (b : ℝ) = ((Int.toNat b : ℕ) : ℝ) := by
      have : (Int.toNat b : ℤ) = b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this.symm
    rw [hbc]; congr 1; push_cast; ring
  rw [hMeq]
  exact_mod_cast hN_lt

lemma card_bin_lt_le {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    {b : ℤ} (hb0 : 0 ≤ b) :
    ((Finset.univ.filter fun j : Fin n => (bandBin q (data.nPre (data.groupOf j)) : ℤ) < b).card : ℝ) ≤
      4 * (bandM q) ^ (b : ℝ) := by
  by_cases hbz : b = 0
  · subst hbz
    have hemp : (Finset.univ.filter fun j : Fin n => (bandBin q (data.nPre (data.groupOf j)) : ℤ) < 0) = ∅ := by
      ext j; simp
    rw [hemp, Finset.card_empty, Nat.cast_zero, Int.cast_zero, Real.rpow_zero]; norm_num
  · let N_cap : ℕ := 2 ^ (Int.toNat b * bandL q ^ 8)
    have hN_eq : (N_cap : ℝ) = (bandM q) ^ (b : ℝ) := by
      unfold N_cap bandM
      push_cast
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ)]
      have hbc : (b : ℝ) = ((Int.toNat b : ℕ) : ℝ) := by
        have : (Int.toNat b : ℤ) = b := Int.toNat_of_nonneg hb0
        exact_mod_cast this.symm
      rw [hbc]; congr 1; push_cast; ring
    have hcard : ((Finset.univ.filter fun j : Fin n => (bandBin q (data.nPre (data.groupOf j)) : ℤ) < b).card : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin data.m => data.nPre i ≤ N_cap), (data.grpCard i : ℝ) := by
      have hfib : (Finset.univ.filter fun j : Fin n => (bandBin q (data.nPre (data.groupOf j)) : ℤ) < b).card =
          ∑ i ∈ Finset.univ.filter (fun i : Fin data.m => (bandBin q (data.nPre i) : ℤ) < b),
            (Finset.univ.filter fun j : Fin n => data.groupOf j = i).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := data.groupOf)
          (t := Finset.univ.filter fun i : Fin data.m => (bandBin q (data.nPre i) : ℤ) < b)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        refine Finset.sum_congr rfl fun i hi => ?_
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hi).2, h⟩⟩
      rw [hfib, Nat.cast_sum]
      have hsub : (Finset.univ.filter fun i : Fin data.m => (bandBin q (data.nPre i) : ℤ) < b) ⊆
          Finset.univ.filter fun i : Fin data.m => data.nPre i ≤ N_cap := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt := bandBin_nPre_lt hq (Finset.mem_filter.mp hi).2
        rw [← hN_eq] at hlt
        exact_mod_cast hlt.le
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ => by rw [data.grpCard_eq i]
    exact hcard.trans ((data.sum_card_le_four N_cap).trans_eq (by rw [hN_eq]))

lemma bandMeshExpH_mono {q : ℕ} {a₁ a₂ : ℤ} (h : a₁ ≤ a₂) :
    bandMeshExpH q a₁ ≤ bandMeshExpH q a₂ := by
  unfold bandMeshExpH
  have hL8 : (0 : ℤ) ≤ (bandL q : ℤ) ^ 8 := by positivity
  have hm : (a₁ - 1000) * (bandL q : ℤ) ^ 8 ≤ (a₂ - 1000) * (bandL q : ℤ) ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) hL8
  have hmax : max (0 : ℤ) ((a₁ - 1000) * (bandL q : ℤ) ^ 8) ≤ max 0 ((a₂ - 1000) * (bandL q : ℤ) ^ 8) :=
    max_le_max_left 0 hm
  omega

lemma bandMeshExpS_mono {q : ℕ} {e₁ e₂ : ℤ} (h : e₁ ≤ e₂) :
    bandMeshExpS q e₁ ≤ bandMeshExpS q e₂ := by
  unfold bandMeshExpS
  have hL8 : (0 : ℤ) ≤ (bandL q : ℤ) ^ 8 := by positivity
  have hm : (e₁ + 100) * (bandL q : ℤ) ^ 8 ≤ (e₂ + 100) * (bandL q : ℤ) ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) hL8
  have hmax : max (0 : ℤ) ((e₁ + 100) * (bandL q : ℤ) ^ 8) ≤ max 0 ((e₂ + 100) * (bandL q : ℤ) ^ 8) :=
    max_le_max_left 0 hm
  omega

lemma bandMeshExpH_le_bandMeshExpS {q : ℕ} {a e : ℤ} (hae : a ≤ e) :
    bandMeshExpH q a ≤ bandMeshExpS q e := by
  unfold bandMeshExpH bandMeshExpS
  have hL8 : (0 : ℤ) ≤ (bandL q : ℤ) ^ 8 := by positivity
  have hm : (a - 1000) * (bandL q : ℤ) ^ 8 ≤ (e + 100) * (bandL q : ℤ) ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) hL8
  have hmax : max (0 : ℤ) ((a - 1000) * (bandL q : ℤ) ^ 8) ≤ max 0 ((e + 100) * (bandL q : ℤ) ^ 8) :=
    max_le_max_left 0 hm
  omega

lemma bandMeshExpS_le_bandMeshExpH_step {q : ℕ} (hq : IsLargeBandDim q) {e a : ℤ}
    (hstep : e + (bandW q : ℤ) ≤ a) :
    bandMeshExpS q e ≤ bandMeshExpH q a := by
  have hW := bandW_ge_10000 hq
  unfold bandMeshExpS bandMeshExpH
  have hL8 : (0 : ℤ) ≤ (bandL q : ℤ) ^ 8 := by positivity
  have hm : (e + 100) * (bandL q : ℤ) ^ 8 ≤ (a - 1000) * (bandL q : ℤ) ^ 8 :=
    mul_le_mul_of_nonneg_right (by omega) hL8
  have hmax : max (0 : ℤ) ((e + 100) * (bandL q : ℤ) ^ 8) ≤ max 0 ((a - 1000) * (bandL q : ℤ) ^ 8) :=
    max_le_max_left 0 hm
  omega

lemma bandMeshS_eq_dyadic_of_nonneg {q : ℕ} {e : ℤ} (he0 : 0 ≤ e) :
    (bandM q) ^ (-100 - e : ℝ) = (2 : ℝ) ^ (-(bandMeshExpS q e : ℤ)) := by
  unfold bandMeshExpS bandM
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
  have hL8 : (0 : ℤ) ≤ (bandL q : ℤ) ^ 8 := by positivity
  have hnn : (0 : ℤ) ≤ (e + 100) * (bandL q : ℤ) ^ 8 := mul_nonneg (by omega) hL8
  rw [Int.toNat_of_nonneg hnn]
  congr 1; push_cast; ring

lemma dyadic_neg_le_of_le {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (2 : ℝ) ^ (-(j₂ : ℤ)) ≤ (2 : ℝ) ^ (-(j₁ : ℤ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (show -(j₂ : ℤ) ≤ -(j₁ : ℤ) by omega))

/-! ### Part 3: Nodal Control Packing and `bandProf` Implementation -/

/-- Number of control slots per node (`2 * numBands ≤ 64 * q`). -/
abbrev NodeCore.numActSlots {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) : ℕ :=
  2 * core.D.numBands

/-- Packed dyadic exponents for a large band `β` (lists `0` and `1`). -/
def NodeCore.largeCtrlJ {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (ℓ : Fin 2) (α : Fin core.numActSlots) : ℕ :=
  if ℓ = 0 then
    if hlt : α.1 / 2 < core.D.numBands then
      let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
      if α.1 % 2 = 0 then
        if β'.1 ≤ β.1 then core.bandEntryEffExp β' else 0
      else
        if β'.1 + 1 < β.1 then core.bandBdryEffExp β' else 0
    else 0
  else
    if α.1 = 0 ∧ 0 < β.1 then core.bandBdryEffExp (prevBandIdx β) else 0

/-- Packed control vectors for a large band `β` from `r : NodeReply A (.mk core children)`.
Zeroed whenever `largeCtrlJ = 0` (leaving `hatCtrlScalar` unchanged since `hatCtrlScalar 0 = 0`). -/
noncomputable def NodeReply.largeCtrlC {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (ℓ : Fin 2) (α : Fin core.numActSlots)
    (m : Fin (2 ^ core.largeCtrlJ β ℓ α)) (b : Fin core.data.k) : ℝ :=
  if core.largeCtrlJ β ℓ α = 0 then 0
  else
    have hslots : core.numActSlots = 2 * core.D.numBands := rfl
  let split := core.largeSplit β hLarge
    if h0 : ℓ = 0 then
      if hlt : α.1 / 2 < core.D.numBands then
        let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
        if heven : α.1 % 2 = 0 then
          if hle : β'.1 ≤ β.1 then
            if hb : b ∈ split.availBlk 0 ∧ b ∈ bandSuppA core.D β' then
              have hExp : core.largeCtrlJ β ℓ α = core.bandEntryEffExp β' := by
                simp [NodeCore.largeCtrlJ, h0, hlt, heven, hle, β']
              (bandT inp.q) ^ (90 : ℕ) *
                ((r β').1 (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hb.2⟩ : ℝ)
            else 0
          else 0
        else
          if hlt2 : β'.1 + 1 < β.1 then
            let βnext : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
            have hpos : 0 < βnext.1 := by dsimp only [βnext]; omega
            have hprev : prevBandIdx βnext = β' := Fin.ext (by dsimp only [prevBandIdx, βnext]; omega)
            if hb : b ∈ split.availBlk 0 ∧ b ∈ bandSuppG core.D β' then
              have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp β' := by
                simp [NodeCore.largeCtrlJ, h0, hlt, heven, hlt2, β']
              (bandT inp.q) ^ (90 : ℕ) *
                ((r βnext).2.1 ⟨hpos⟩
                  (cast (congrArg (fun e => Fin (2 ^ e)) (hExp.trans (congrArg core.bandBdryEffExp hprev.symm))) m)
                  ⟨b, hprev.symm ▸ hb.2⟩ : ℝ)
            else 0
          else 0
      else 0
    else
      if h1 : α.1 = 0 ∧ 0 < β.1 then
        if hb : b ∈ split.availBlk 1 ∧ b ∈ bandSuppG core.D (prevBandIdx β) then
          have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp (prevBandIdx β) := by
            simp [NodeCore.largeCtrlJ, h0, h1]
          (bandT inp.q) ^ (90 : ℕ) *
            ((r β).2.1 ⟨h1.2⟩ (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hb.2⟩ : ℝ)
        else 0
      else 0

/-- Packed dyadic exponents for a small band `β`. -/
def NodeCore.smallCtrlJ {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (α : Fin core.numActSlots) : ℕ :=
  if hlt : α.1 / 2 < core.D.numBands then
    let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
    if α.1 % 2 = 0 then
      if β'.1 ≤ β.1 then core.bandEntryEffExp β' else 0
    else
      if β'.1 < β.1 then core.bandBdryEffExp β' else 0
  else 0

/-- Packed control vectors for a small band `β` from `r : NodeReply A (.mk core children)`.
Zeroed whenever `smallCtrlJ = 0`. -/
noncomputable def NodeReply.smallCtrlC {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (α : Fin core.numActSlots)
    (m : Fin (2 ^ core.smallCtrlJ β α)) (b : Fin core.data.k) : ℝ :=
  if core.smallCtrlJ β α = 0 then 0
  else
    if hlt : α.1 / 2 < core.D.numBands then
      let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
      if heven : α.1 % 2 = 0 then
        if hle : β'.1 ≤ β.1 then
          if hb : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppA core.D β' then
            have hExp : core.smallCtrlJ β α = core.bandEntryEffExp β' := by
              simp [NodeCore.smallCtrlJ, hlt, heven, hle, β']
            (bandT inp.q) ^ (90 : ℕ) *
              ((r β').1 (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hb.2⟩ : ℝ)
          else 0
        else 0
      else
        if hlt1 : β'.1 < β.1 then
          let βnext : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
          have hpos : 0 < βnext.1 := by dsimp only [βnext]; omega
          have hprev : prevBandIdx βnext = β' := Fin.ext (by dsimp only [prevBandIdx, βnext]; omega)
          if hb : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppG core.D β' then
            have hExp : core.smallCtrlJ β α = core.bandBdryEffExp β' := by
              simp [NodeCore.smallCtrlJ, hlt, heven, hlt1, β']
            (bandT inp.q) ^ (90 : ℕ) *
              ((r βnext).2.1 ⟨hpos⟩
                (cast (congrArg (fun e => Fin (2 ^ e)) (hExp.trans (congrArg core.bandBdryEffExp hprev.symm))) m)
                ⟨b, hprev.symm ▸ hb.2⟩ : ℝ)
          else 0
        else 0
    else 0

lemma largeCtrlC_bd {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (ℓ : Fin 2) (α : Fin core.numActSlots) (m : Fin (2 ^ core.largeCtrlJ β ℓ α)) (b : Fin core.data.k) :
    |r.largeCtrlC β hLarge ℓ α m b| ≤ (bandT inp.q) ^ (100 : ℝ) := by
  have hT_ge1 : (1 : ℝ) ≤ bandT inp.q := (bandT_gt_one inp.hq).le
  have hT90_le : (bandT inp.q) ^ (90 : ℕ) ≤ (bandT inp.q) ^ (100 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hmul : ∀ a : ↥A, |(bandT inp.q) ^ (90 : ℕ) * (a : ℝ)| ≤ (bandT inp.q) ^ (100 : ℝ) := fun a => by
    rw [abs_mul, abs_of_pos (pow_pos bandT_pos 90)]
    exact (mul_le_of_le_one_right (pow_nonneg bandT_pos.le 90) (abs_le.mpr (hAsub a.1 a.2))).trans hT90_le
  dsimp only [NodeReply.largeCtrlC]
  split_ifs
  all_goals first | exact hmul _ | (rw [abs_zero]; positivity)

lemma smallCtrlC_bd {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (α : Fin core.numActSlots)
    (m : Fin (2 ^ core.smallCtrlJ β α)) (b : Fin core.data.k) :
    |r.smallCtrlC β α m b| ≤ (bandT inp.q) ^ (100 : ℝ) := by
  have hT_ge1 : (1 : ℝ) ≤ bandT inp.q := (bandT_gt_one inp.hq).le
  have hT90_le : (bandT inp.q) ^ (90 : ℕ) ≤ (bandT inp.q) ^ (100 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hmul : ∀ a : ↥A, |(bandT inp.q) ^ (90 : ℕ) * (a : ℝ)| ≤ (bandT inp.q) ^ (100 : ℝ) := fun a => by
    rw [abs_mul, abs_of_pos (pow_pos bandT_pos 90)]
    exact (mul_le_of_le_one_right (pow_nonneg bandT_pos.le 90) (abs_le.mpr (hAsub a.1 a.2))).trans hT90_le
  dsimp only [NodeReply.smallCtrlC]
  split_ifs
  all_goals first | exact hmul _ | (rw [abs_zero]; positivity)

/-- Helper: if `bandEntryEffExp β' ≠ 0` and `b ∈ bandSuppA β'`, then `M^{1000} ≤ nPre(blockOf b) * 2^{-bandEntryEffExp β'}`. -/
lemma entry_mesh_ge {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β' : Fin core.D.numBands) (hne0 : core.bandEntryEffExp β' ≠ 0)
    (b : Fin core.data.k) (hb : b ∈ bandSuppA core.D β') :
    (bandM inp.q) ^ (1000 : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) *
      (2 : ℝ) ^ (-(core.bandEntryEffExp β' : ℤ)) := by
  have hM_gt1 := bandM_gt_one inp.hq
  have hM_pos : 0 < bandM inp.q := bandM_pos
  have hraw_ne0 : core.bandEntryRawExp β' ≠ 0 := by
    intro h0
    have hle : core.bandEntryEffExp β' ≤ core.bandEntryRawExp β' := effScaleExp_le_raw inp.h_star _
    rw [h0] at hle; exact hne0 (Nat.eq_zero_of_le_zero hle)
  have ha_gt : 1000 < (core.D.bands β').winStart := by
    by_contra hle; push Not at hle
    apply hraw_ne0; unfold NodeCore.bandEntryRawExp bandMeshExpH
    have hL8 : (0 : ℤ) ≤ (bandL inp.q : ℤ) ^ 8 := by positivity
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8)]; rfl
  have hbin_ge : (core.D.bands β').winStart ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) :=
    (Finset.mem_filter.mp hb).2
  have hnPre_ge : (bandM inp.q) ^ ((core.D.bands β').winStart : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) :=
    bandBin_nPre_ge inp.hq (core.data.nPre_pos _) hbin_ge
  have h2ge : (bandM inp.q) ^ (1000 - (core.D.bands β').winStart : ℝ) ≤ (2 : ℝ) ^ (-(core.bandEntryEffExp β' : ℤ)) := by
    have hlt1 : (bandM inp.q) ^ (1000 - (core.D.bands β').winStart : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast (show 1000 - (core.D.bands β').winStart ≤ 0 by omega))).trans_eq (Real.rpow_zero _)
    have hmin : bandMeshH inp.q (core.D.bands β').winStart = (bandM inp.q) ^ (1000 - (core.D.bands β').winStart : ℝ) :=
      min_eq_right hlt1
    rw [← hmin, bandMeshH_eq_dyadic]
    exact dyadic_neg_le_of_le (effScaleExp_le_raw inp.h_star _)
  calc (bandM inp.q) ^ (1000 : ℝ)
      = (bandM inp.q) ^ ((core.D.bands β').winStart : ℝ) * (bandM inp.q) ^ (1000 - (core.D.bands β').winStart : ℝ) := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
    _ ≤ (core.data.nPre (core.data.blockOf b) : ℝ) * (2 : ℝ) ^ (-(core.bandEntryEffExp β' : ℤ)) :=
        mul_le_mul hnPre_ge h2ge (by positivity) (Nat.cast_nonneg _)

/-- Helper: if `β'.1 + 1 < numBands` and `b ∈ bandSuppG β'`, then `M^{1000} ≤ nPre(blockOf b) * 2^{-bandBdryEffExp β'}`. -/
lemma bdry_mesh_ge {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β' : Fin core.D.numBands) (hβ' : β'.1 + 1 < core.D.numBands)
    (b : Fin core.data.k) (hb : b ∈ bandSuppG core.D β') :
    (bandM inp.q) ^ (1000 : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) *
      (2 : ℝ) ^ (-(core.bandBdryEffExp β' : ℤ)) := by
  have hM_gt1 := bandM_gt_one inp.hq
  have hM_pos : 0 < bandM inp.q := bandM_pos
  let e := (core.D.bands ⟨β'.1 + 1, hβ'⟩).winStart
  have hnxt : (core.D.bands β').nextStart = some e := by rw [core.D.nextStart_eq β', dite_eq_left hβ']
  have he0 : 0 ≤ e := (core.D.winStart_step β' hβ').2
  have hbin_ge : e + 1200 ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) := by
    unfold bandSuppG at hb; rw [hnxt] at hb; exact (Finset.mem_filter.mp hb).2
  have hnPre_ge : (bandM inp.q) ^ (e + 1200 : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) := by
    have := bandBin_nPre_ge inp.hq (core.data.nPre_pos _) hbin_ge
    exact_mod_cast this
  have hraw : core.bandBdryRawExp β' = bandMeshExpS inp.q e := by
    unfold NodeCore.bandBdryRawExp; rw [hnxt]
  have h2ge : (bandM inp.q) ^ (-100 - e : ℝ) ≤ (2 : ℝ) ^ (-(core.bandBdryEffExp β' : ℤ)) := by
    rw [bandMeshS_eq_dyadic_of_nonneg he0, ← hraw]
    exact dyadic_neg_le_of_le (effScaleExp_le_raw inp.h_star _)
  calc (bandM inp.q) ^ (1000 : ℝ)
      ≤ (bandM inp.q) ^ (1100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    _ = (bandM inp.q) ^ (e + 1200 : ℝ) * (bandM inp.q) ^ (-100 - e : ℝ) := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
    _ ≤ (core.data.nPre (core.data.blockOf b) : ℝ) * (2 : ℝ) ^ (-(core.bandBdryEffExp β' : ℤ)) :=
        mul_le_mul hnPre_ge h2ge (by positivity) (Nat.cast_nonneg _)

lemma largeCtrlC_mesh {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (ℓ : Fin 2) (α : Fin core.numActSlots) (b : Fin core.data.k)
    (hne : ∃ m, r.largeCtrlC β hLarge ℓ α m b ≠ 0) :
    (bandM inp.q) ^ (1000 : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) *
      (2 : ℝ) ^ (-(core.largeCtrlJ β ℓ α : ℤ)) := by
  obtain ⟨m, hm⟩ := hne
  dsimp only [NodeReply.largeCtrlC] at hm
  by_cases hj0 : core.largeCtrlJ β ℓ α = 0
  · rw [ite_eq_left hj0] at hm; exact (hm rfl).elim
  rw [ite_eq_right hj0] at hm
  by_cases h0 : ℓ = 0
  · rw [dite_eq_left h0] at hm
    by_cases hlt : α.1 / 2 < core.D.numBands
    · rw [dite_eq_left hlt] at hm
      let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
      by_cases heven : α.1 % 2 = 0
      · rw [dite_eq_left heven] at hm
        by_cases hle : β'.1 ≤ β.1
        · rw [dite_eq_left hle] at hm
          by_cases hb : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppA core.D β'
          · have hExp : core.largeCtrlJ β ℓ α = core.bandEntryEffExp β' := by
              simp [NodeCore.largeCtrlJ, h0, hlt, heven, hle, β']
            rw [hExp] at hj0 ⊢
            exact entry_mesh_ge core β' hj0 b hb.2
          · rw [dite_eq_right hb] at hm; exact (hm rfl).elim
        · rw [dite_eq_right hle] at hm; exact (hm rfl).elim
      · rw [dite_eq_right heven] at hm
        by_cases hlt2 : β'.1 + 1 < β.1
        · rw [dite_eq_left hlt2] at hm
          by_cases hb2 : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppG core.D β'
          · have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp β' := by
              simp [NodeCore.largeCtrlJ, h0, hlt, heven, hlt2, β']
            rw [hExp]
            exact bdry_mesh_ge core β' (by have := β.2; change α.1 / 2 + 1 < core.D.numBands; change α.1 / 2 + 1 < β.1 at hlt2; omega) b hb2.2
          · rw [dite_eq_right hb2] at hm; exact (hm rfl).elim
        · rw [dite_eq_right hlt2] at hm; exact (hm rfl).elim
    · rw [dite_eq_right hlt] at hm; exact (hm rfl).elim
  · rw [dite_eq_right h0] at hm
    by_cases h1 : α.1 = 0 ∧ 0 < β.1
    · rw [dite_eq_left h1] at hm
      by_cases hb3 : b ∈ (core.largeSplit β hLarge).availBlk 1 ∧ b ∈ bandSuppG core.D (prevBandIdx β)
      · have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp (prevBandIdx β) := by
          simp [NodeCore.largeCtrlJ, h0, h1]
        rw [hExp]
        exact bdry_mesh_ge core (prevBandIdx β) (by dsimp only [prevBandIdx]; have := β.2; omega) b hb3.2
      · rw [dite_eq_right hb3] at hm; exact (hm rfl).elim
    · rw [dite_eq_right h1] at hm; exact (hm rfl).elim

lemma smallCtrlC_mesh {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (α : Fin core.numActSlots) (b : Fin core.data.k)
    (hne : ∃ m, r.smallCtrlC β α m b ≠ 0) :
    (bandM inp.q) ^ (1000 : ℝ) ≤ (core.data.nPre (core.data.blockOf b) : ℝ) *
      (2 : ℝ) ^ (-(core.smallCtrlJ β α : ℤ)) := by
  obtain ⟨m, hm⟩ := hne
  dsimp only [NodeReply.smallCtrlC] at hm
  by_cases hj0 : core.smallCtrlJ β α = 0
  · rw [ite_eq_left hj0] at hm; exact (hm rfl).elim
  rw [ite_eq_right hj0] at hm
  by_cases hlt : α.1 / 2 < core.D.numBands
  · rw [dite_eq_left hlt] at hm
    let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
    by_cases heven : α.1 % 2 = 0
    · rw [dite_eq_left heven] at hm
      by_cases hle : β'.1 ≤ β.1
      · rw [dite_eq_left hle] at hm
        by_cases hb : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppA core.D β'
        · have hExp : core.smallCtrlJ β α = core.bandEntryEffExp β' := by
            simp [NodeCore.smallCtrlJ, hlt, heven, hle, β']
          rw [hExp] at hj0 ⊢
          exact entry_mesh_ge core β' hj0 b hb.2
        · rw [dite_eq_right hb] at hm; exact (hm rfl).elim
      · rw [dite_eq_right hle] at hm; exact (hm rfl).elim
    · rw [dite_eq_right heven] at hm
      by_cases hlt1 : β'.1 < β.1
      · rw [dite_eq_left hlt1] at hm
        by_cases hb2 : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppG core.D β'
        · have hExp : core.smallCtrlJ β α = core.bandBdryEffExp β' := by
            simp [NodeCore.smallCtrlJ, hlt, heven, hlt1, β']
          rw [hExp]
          exact bdry_mesh_ge core β' (by have := β.2; change α.1 / 2 + 1 < core.D.numBands; change α.1 / 2 < β.1 at hlt1; omega) b hb2.2
        · rw [dite_eq_right hb2] at hm; exact (hm rfl).elim
      · rw [dite_eq_right hlt1] at hm; exact (hm rfl).elim
  · rw [dite_eq_right hlt] at hm; exact (hm rfl).elim

/-- Period compatibility `hAct_p` for `large_band_realize`! -/
lemma largeCtrlC_act_p {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (ℓ : Fin 2) (α : Fin core.numActSlots) (b : Fin core.data.k)
    (hne : ∃ m, r.largeCtrlC β hLarge ℓ α m b ≠ 0) :
    (largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ = 0 → core.largeCtrlJ β ℓ α = 0) ∧
    (1 ≤ largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ →
      (2 ^ core.largeCtrlJ β ℓ α : ℝ) *
        (2 : ℝ) ^ (-(largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ)) ≤
      (bandM inp.q) ^ (-100 : ℝ)) := by
  have hW := bandW_ge_10000 inp.hq
  have hL8_pos : (0 : ℤ) < (bandL inp.q : ℤ) ^ 8 := by have := bandL_ge_two_pow_30 inp.hq; positivity
  obtain ⟨m, hm⟩ := hne
  dsimp only [NodeReply.largeCtrlC] at hm
  have hpow_le : ∀ (j p : ℕ) (gap : ℤ), (j : ℤ) - (p : ℤ) ≤ gap * (bandL inp.q : ℤ) ^ 8 →
      (2 ^ j : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) ≤ (bandM inp.q) ^ (gap : ℝ) := fun j p gap hgap => by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_intCast (2 : ℝ) (-(p : ℤ)),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold bandM
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hgap_r : ((j : ℤ) - (p : ℤ) : ℝ) ≤ (gap : ℝ) * ((bandL inp.q : ℝ) ^ (8 : ℕ)) := by
      exact_mod_cast hgap
    push_cast at hgap_r ⊢; linarith only [hgap_r]
  by_cases hj0 : core.largeCtrlJ β ℓ α = 0
  · rw [ite_eq_left hj0] at hm; exact (hm rfl).elim
  rw [ite_eq_right hj0] at hm
  by_cases h0 : ℓ = 0
  · rw [dite_eq_left h0] at hm
    by_cases hlt : α.1 / 2 < core.D.numBands
    · rw [dite_eq_left hlt] at hm
      let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
      by_cases heven : α.1 % 2 = 0
      · rw [dite_eq_left heven] at hm
        by_cases hle : β'.1 ≤ β.1
        · have hExp : core.largeCtrlJ β ℓ α = core.bandEntryEffExp β' := by
            simp [NodeCore.largeCtrlJ, h0, hlt, heven, hle, β']
          rw [hExp] at hj0 ⊢
          have hraw_ne0 : core.bandEntryRawExp β' ≠ 0 := by
            intro h
            have hle' : core.bandEntryEffExp β' ≤ core.bandEntryRawExp β' := effScaleExp_le_raw inp.h_star _
            rw [h] at hle'; exact hj0 (Nat.eq_zero_of_le_zero hle')
          have ha'_gt : 1000 < (core.D.bands β').winStart := by
            by_contra hle'; push Not at hle'
            apply hraw_ne0; unfold NodeCore.bandEntryRawExp bandMeshExpH
            rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8_pos.le)]; rfl
          have ha_ge : (core.D.bands β').winStart ≤ (core.D.bands β).winStart := bandWinStart_mono core.D hle
          have hp_val : largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ =
              Int.toNat (((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8) := by
            unfold largeBandPeriodExp; rw [ite_eq_left h0, max_eq_right (mul_nonneg (by omega) hL8_pos.le)]
          have hp_pos : 1 ≤ largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ := by
            rw [hp_val]; have : (1 : ℤ) ≤ ((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8 := by nlinarith only [ha'_gt, ha_ge, hL8_pos]
            omega
          refine ⟨fun hp0 => by omega, fun _ => ?_⟩
          have hle_raw : core.bandEntryEffExp β' ≤ core.bandEntryRawExp β' := effScaleExp_le_raw inp.h_star _
          have hraw_eq : (core.bandEntryRawExp β' : ℤ) = ((core.D.bands β').winStart - 1000) * (bandL inp.q : ℤ) ^ 8 := by
            unfold NodeCore.bandEntryRawExp bandMeshExpH
            rw [max_eq_right (mul_nonneg (by omega) hL8_pos.le), Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
          have hp_eq : (largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ) =
              ((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8 := by
            rw [hp_val, Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
          exact (hpow_le _ _ (-100) (by
            have hle_z : (core.bandEntryEffExp β' : ℤ) ≤ (core.bandEntryRawExp β' : ℤ) := by exact_mod_cast hle_raw
            rw [hraw_eq] at hle_z; rw [hp_eq]
            nlinarith only [hle_z, ha_ge, hL8_pos])).trans_eq (by norm_num)
        · rw [dite_eq_right hle] at hm; exact (hm rfl).elim
      · rw [dite_eq_right heven] at hm
        by_cases hlt2 : β'.1 + 1 < β.1
        · have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp β' := by
            simp [NodeCore.largeCtrlJ, h0, hlt, heven, hlt2, β']
          rw [hExp] at hj0 ⊢
          let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
          have hnxt : (core.D.bands β').nextStart = some (core.D.bands βn).winStart := by
            rw [core.D.nextStart_eq β', dite_eq_left (by have := β.2; omega)]
          have he0 : 0 ≤ (core.D.bands βn).winStart := (core.D.winStart_step β' (by have := β.2; omega)).2
          have hstep : (core.D.bands βn).winStart + (bandW inp.q : ℤ) ≤ (core.D.bands β).winStart :=
            bandWinStart_step_le core.D (by dsimp only [βn]; omega)
          have hp_val : largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ =
              Int.toNat (((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8) := by
            unfold largeBandPeriodExp; rw [ite_eq_left h0, max_eq_right (mul_nonneg (by omega) hL8_pos.le)]
          have hp_pos : 1 ≤ largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ := by
            rw [hp_val]; have : (1 : ℤ) ≤ ((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8 := by nlinarith only [he0, hstep, hW, hL8_pos]
            omega
          refine ⟨fun hp0 => by omega, fun _ => ?_⟩
          have hle_raw : core.bandBdryEffExp β' ≤ core.bandBdryRawExp β' := effScaleExp_le_raw inp.h_star _
          have hraw_eq : (core.bandBdryRawExp β' : ℤ) = ((core.D.bands βn).winStart + 100) * (bandL inp.q : ℤ) ^ 8 := by
            unfold NodeCore.bandBdryRawExp; rw [hnxt]; unfold bandMeshExpS
            rw [Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
          have hp_eq : (largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ) =
              ((core.D.bands β).winStart - 100) * (bandL inp.q : ℤ) ^ 8 := by
            rw [hp_val, Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
          exact (hpow_le _ _ (-100) (by
            have hle_z : (core.bandBdryEffExp β' : ℤ) ≤ (core.bandBdryRawExp β' : ℤ) := by exact_mod_cast hle_raw
            rw [hraw_eq] at hle_z; rw [hp_eq]
            nlinarith only [hle_z, hstep, hW, hL8_pos])).trans_eq (by norm_num)
        · rw [dite_eq_right hlt2] at hm; exact (hm rfl).elim
    · rw [dite_eq_right hlt] at hm; exact (hm rfl).elim
  · rw [dite_eq_right h0] at hm
    by_cases h1 : α.1 = 0 ∧ 0 < β.1
    · have hExp : core.largeCtrlJ β ℓ α = core.bandBdryEffExp (prevBandIdx β) := by
        simp [NodeCore.largeCtrlJ, h0, h1]
      rw [hExp] at hj0 ⊢
      have hβprev : (prevBandIdx β).1 + 1 < core.D.numBands := by dsimp only [prevBandIdx]; have := β.2; omega
      have hβeq : (⟨(prevBandIdx β).1 + 1, hβprev⟩ : Fin core.D.numBands) = β :=
        Fin.ext (by dsimp only [prevBandIdx]; omega)
      have hnxt : (core.D.bands (prevBandIdx β)).nextStart = some (core.D.bands β).winStart := by
        rw [core.D.nextStart_eq (prevBandIdx β), dite_eq_left hβprev, hβeq]
      have ha0 : 0 ≤ (core.D.bands β).winStart := by
        have := (core.D.winStart_step (prevBandIdx β) hβprev).2; rwa [hβeq] at this
      have hp_val : largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ =
          Int.toNat (((core.D.bands β).winStart + 200) * (bandL inp.q : ℤ) ^ 8) := by
        unfold largeBandPeriodExp; rw [ite_eq_right h0]
      have hp_pos : 1 ≤ largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ := by
        rw [hp_val]; have : (1 : ℤ) ≤ ((core.D.bands β).winStart + 200) * (bandL inp.q : ℤ) ^ 8 := by nlinarith only [ha0, hL8_pos]
        omega
      refine ⟨fun hp0 => by omega, fun _ => ?_⟩
      have hle_raw : core.bandBdryEffExp (prevBandIdx β) ≤ core.bandBdryRawExp (prevBandIdx β) :=
        effScaleExp_le_raw inp.h_star _
      have hraw_eq : (core.bandBdryRawExp (prevBandIdx β) : ℤ) = ((core.D.bands β).winStart + 100) * (bandL inp.q : ℤ) ^ 8 := by
        unfold NodeCore.bandBdryRawExp; rw [hnxt]; unfold bandMeshExpS
        rw [Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
      have hp_eq : (largeBandPeriodExp inp.q (core.D.bands β).winStart ℓ : ℤ) =
          ((core.D.bands β).winStart + 200) * (bandL inp.q : ℤ) ^ 8 := by
        rw [hp_val, Int.toNat_of_nonneg (mul_nonneg (by omega) hL8_pos.le)]
      exact (hpow_le _ _ (-100) (by
        have hle_z : (core.bandBdryEffExp (prevBandIdx β) : ℤ) ≤ (core.bandBdryRawExp (prevBandIdx β) : ℤ) := by exact_mod_cast hle_raw
        rw [hraw_eq] at hle_z; rw [hp_eq]
        nlinarith only [hle_z, hL8_pos])).trans_eq (by norm_num)
    · rw [dite_eq_right h1] at hm; exact (hm rfl).elim

/-- Helper: every active control exponent in band `β` is `≤ bandMeshExpH inp.q e` for nonfinal `β` (`nextStart = some e`). -/
lemma largeCtrlJ_le_exit {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) {e : ℤ} (he : (core.D.bands β).nextStart = some e)
    (ℓ : Fin 2) (α : Fin core.numActSlots) :
    core.largeCtrlJ β ℓ α ≤ bandMeshExpH inp.q e := by
  have hβ_lt : β.1 + 1 < core.D.numBands := by
    rw [core.D.nextStart_eq β] at he; by_cases h : β.1 + 1 < core.D.numBands; exact h; rw [dite_eq_right h] at he; cases he
  have he_eq : e = (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
    rw [core.D.nextStart_eq β, dite_eq_left hβ_lt] at he; exact (Option.some.inj he).symm
  have hstep : (core.D.bands β).winStart + (bandW inp.q : ℤ) ≤ e := by
    rw [he_eq]; exact (core.D.winStart_step β hβ_lt).1
  dsimp only [NodeCore.largeCtrlJ]
  by_cases h0 : ℓ = 0
  · rw [ite_eq_left h0]
    by_cases hlt : α.1 / 2 < core.D.numBands
    · rw [dite_eq_left hlt]
      let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
      by_cases heven : α.1 % 2 = 0
      · rw [ite_eq_left heven]
        by_cases hle : β'.1 ≤ β.1
        · rw [ite_eq_left hle]
          exact (effScaleExp_le_raw inp.h_star _).trans
            (bandMeshExpH_mono ((bandWinStart_mono core.D hle).trans (by have := bandW_ge_10000 inp.hq; omega)))
        · rw [ite_eq_right hle]; exact Nat.zero_le _
      · rw [ite_eq_right heven]
        by_cases hlt2 : β'.1 + 1 < β.1
        · rw [ite_eq_left hlt2]
          let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
          have hnxt : (core.D.bands β').nextStart = some (core.D.bands βn).winStart := by
            rw [core.D.nextStart_eq β', dite_eq_left (by have := β.2; omega)]
          have hraw : core.bandBdryRawExp β' = bandMeshExpS inp.q (core.D.bands βn).winStart := by
            unfold NodeCore.bandBdryRawExp; rw [hnxt]
          have hle_e : (core.D.bands βn).winStart + (bandW inp.q : ℤ) ≤ e :=
            (bandWinStart_step_le core.D (by dsimp only [βn]; omega)).trans (by have := bandW_ge_10000 inp.hq; omega)
          exact (effScaleExp_le_raw inp.h_star _).trans (hraw ▸ bandMeshExpS_le_bandMeshExpH_step inp.hq hle_e)
        · rw [ite_eq_right hlt2]; exact Nat.zero_le _
    · rw [dite_eq_right hlt]; exact Nat.zero_le _
  · rw [ite_eq_right h0]
    by_cases h1 : α.1 = 0 ∧ 0 < β.1
    · rw [ite_eq_left h1]
      have hβprev : (prevBandIdx β).1 + 1 < core.D.numBands := by dsimp only [prevBandIdx]; have := β.2; omega
      have hβeq : (⟨(prevBandIdx β).1 + 1, hβprev⟩ : Fin core.D.numBands) = β :=
        Fin.ext (by dsimp only [prevBandIdx]; omega)
      have hnxt : (core.D.bands (prevBandIdx β)).nextStart = some (core.D.bands β).winStart := by
        rw [core.D.nextStart_eq (prevBandIdx β), dite_eq_left hβprev, hβeq]
      have hraw : core.bandBdryRawExp (prevBandIdx β) = bandMeshExpS inp.q (core.D.bands β).winStart := by
        unfold NodeCore.bandBdryRawExp; rw [hnxt]
      exact (effScaleExp_le_raw inp.h_star _).trans (hraw ▸ bandMeshExpS_le_bandMeshExpH_step inp.hq hstep)
    · rw [ite_eq_right h1]; exact Nat.zero_le _

lemma smallCtrlJ_le_exit {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) {e : ℤ} (he : (core.D.bands β).nextStart = some e)
    (α : Fin core.numActSlots) :
    core.smallCtrlJ β α ≤ bandMeshExpH inp.q e := by
  have hβ_lt : β.1 + 1 < core.D.numBands := by
    rw [core.D.nextStart_eq β] at he; by_cases h : β.1 + 1 < core.D.numBands; exact h; rw [dite_eq_right h] at he; cases he
  have he_eq : e = (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
    rw [core.D.nextStart_eq β, dite_eq_left hβ_lt] at he; exact (Option.some.inj he).symm
  have hstep : (core.D.bands β).winStart + (bandW inp.q : ℤ) ≤ e := by
    rw [he_eq]; exact (core.D.winStart_step β hβ_lt).1
  dsimp only [NodeCore.smallCtrlJ]
  by_cases hlt : α.1 / 2 < core.D.numBands
  · rw [dite_eq_left hlt]
    let β' : Fin core.D.numBands := ⟨α.1 / 2, hlt⟩
    by_cases heven : α.1 % 2 = 0
    · rw [ite_eq_left heven]
      by_cases hle : β'.1 ≤ β.1
      · rw [ite_eq_left hle]
        exact (effScaleExp_le_raw inp.h_star _).trans
          (bandMeshExpH_mono ((bandWinStart_mono core.D hle).trans (by have := bandW_ge_10000 inp.hq; omega)))
      · rw [ite_eq_right hle]; exact Nat.zero_le _
    · rw [ite_eq_right heven]
      by_cases hlt1 : β'.1 < β.1
      · rw [ite_eq_left hlt1]
        let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
        have hnxt : (core.D.bands β').nextStart = some (core.D.bands βn).winStart := by
          rw [core.D.nextStart_eq β', dite_eq_left (by have := β.2; omega)]
        have hraw : core.bandBdryRawExp β' = bandMeshExpS inp.q (core.D.bands βn).winStart := by
          unfold NodeCore.bandBdryRawExp; rw [hnxt]
        have hle_e : (core.D.bands βn).winStart + (bandW inp.q : ℤ) ≤ e := by
          have hm := bandWinStart_mono core.D (β₁ := βn) (β₂ := β) (by dsimp only [βn]; omega)
          linarith only [hm, hstep]
        exact (effScaleExp_le_raw inp.h_star _).trans (hraw ▸ bandMeshExpS_le_bandMeshExpH_step inp.hq hle_e)
      · rw [ite_eq_right hlt1]; exact Nat.zero_le _
  · rw [dite_eq_right hlt]; exact Nat.zero_le _

/-- Helper: splitting `∑ α : Fin (2 * m), f α` into even `2*k` and odd `2*k + 1` slots. -/
lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ α : Fin (2 * m), f α =
      ∑ k : Fin m, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
      invFun := fun α => (⟨α.1 / 2, by have := α.2; omega⟩, ⟨α.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨k, b⟩ => Prod.ext (Fin.ext (by have := b.2; dsimp only; omega))
        (Fin.ext (by have := b.2; dsimp only; omega))
      right_inv := fun α => Fin.ext (by dsimp only; omega) }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => by
    simp [Fin.sum_univ_two, e]

private lemma nodeReply_entry_eq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    {β₁ β₂ : Fin core.D.numBands} (hβ : β₁ = β₂) {e : ℕ}
    (he₁ : Fin (2 ^ e) = Fin (2 ^ core.bandEntryEffExp β₁))
    (he₂ : Fin (2 ^ e) = Fin (2 ^ core.bandEntryEffExp β₂))
    (m : Fin (2 ^ e)) (b : Fin core.data.k)
    (hb₁ : b ∈ bandSuppA core.D β₁) (hb₂ : b ∈ bandSuppA core.D β₂) :
    (r β₁).1 (cast he₁ m) ⟨b, hb₁⟩ = (r β₂).1 (cast he₂ m) ⟨b, hb₂⟩ := by
  subst hβ; rfl

private lemma nodeReply_bdry_eq {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    {β₁ β₂ : Fin core.D.numBands} (hβ : β₁ = β₂)
    (hp₁ : 0 < β₁.1) (hp₂ : 0 < β₂.1) {e : ℕ}
    (he₁ : Fin (2 ^ e) = Fin (2 ^ core.bandBdryEffExp (prevBandIdx β₁)))
    (he₂ : Fin (2 ^ e) = Fin (2 ^ core.bandBdryEffExp (prevBandIdx β₂)))
    (m : Fin (2 ^ e)) (b : Fin core.data.k)
    (hb₁ : b ∈ bandSuppG core.D (prevBandIdx β₁))
    (hb₂ : b ∈ bandSuppG core.D (prevBandIdx β₂)) :
    (r β₁).2.1 ⟨hp₁⟩ (cast he₁ m) ⟨b, hb₁⟩ = (r β₂).2.1 ⟨hp₂⟩ (cast he₂ m) ⟨b, hb₂⟩ := by
  subst hβ; rfl

/-- Exact sum of packed controls on a large band `β` (lists `0` + `1`) equals `r.nodeCtrlTot x b` on `currBlk β`! -/
lemma largeCtrlC_sum_eq_nodeCtrlTot {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    (b : Fin core.data.k) (hb_curr : core.data.blockOf b ∈ (core.D.bands β).groups) (x : ℝ) :
    (∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
      hatCtrlScalar (core.largeCtrlJ β ℓ α) (fun m => r.largeCtrlC β hLarge ℓ α m b) x) =
    r.nodeCtrlTot x b := by
  have hslots : core.numActSlots = 2 * core.D.numBands := rfl
  let split := core.largeSplit β hLarge
  have hb0 : b ∈ split.availBlk 0 := by rw [split.havail_eq 0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_curr, Or.inl rfl⟩
  have hslots : core.numActSlots = 2 * core.D.numBands := rfl
  have hnotA : ∀ β' : Fin core.D.numBands, β.1 < β'.1 → b ∉ bandSuppA core.D β' := fun β' hlt hmem => by
    have hβ_lt : β.1 + 1 < core.D.numBands := by have := β'.2; omega
    have hnxt : (core.D.bands β).nextStart = some (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
      rw [core.D.nextStart_eq β, dite_eq_left hβ_lt]
    have hlt_bin := core.D.bin_lt_next β _ hnxt _ hb_curr
    have hge_bin : (core.D.bands β').winStart ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) :=
      (Finset.mem_filter.mp hmem).2
    have hmono := bandWinStart_mono core.D (β₁ := ⟨β.1 + 1, hβ_lt⟩) (β₂ := β') (by dsimp only; omega)
    omega
  have hnotG : ∀ β' : Fin core.D.numBands, β.1 ≤ β'.1 → b ∉ bandSuppG core.D β' := fun β' hle hmem => by
    unfold bandSuppG at hmem
    rw [core.D.nextStart_eq β'] at hmem
    by_cases hlt' : β'.1 + 1 < core.D.numBands
    · rw [dite_eq_left hlt'] at hmem
      have hβ_lt : β.1 + 1 < core.D.numBands := by omega
      have hnxt : (core.D.bands β).nextStart = some (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
        rw [core.D.nextStart_eq β, dite_eq_left hβ_lt]
      have hlt_bin := core.D.bin_lt_next β _ hnxt _ hb_curr
      have hge_bin : (core.D.bands ⟨β'.1 + 1, hlt'⟩).winStart + 1200 ≤
          (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) := (Finset.mem_filter.mp hmem).2
      have hmono := bandWinStart_mono core.D (β₁ := ⟨β.1 + 1, hβ_lt⟩) (β₂ := ⟨β'.1 + 1, hlt'⟩) (by dsimp only; omega)
      omega
    · rw [dite_eq_right hlt'] at hmem; simp at hmem
  rw [Fin.sum_univ_two]
  -- Evaluate `ℓ = 0` sum via `sum_fin_two_mul`
  have hL0 : (∑ α : Fin core.numActSlots,
      hatCtrlScalar (core.largeCtrlJ β 0 α) (fun m => r.largeCtrlC β hLarge 0 α m b) x) =
      (∑ β' : Fin core.D.numBands,
        if hb : b ∈ bandSuppA core.D β' then
          (bandT inp.q) ^ (90 : ℕ) *
            hatCtrlScalar (core.bandEntryEffExp β') (fun m => ((r β').1 m ⟨b, hb⟩ : ℝ)) x
        else 0) +
      (∑ β' : Fin core.D.numBands,
        if hlt2 : β'.1 + 1 < β.1 then
          let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
          if hb : b ∈ bandSuppG core.D (prevBandIdx βn) then
            (bandT inp.q) ^ (90 : ℕ) *
              hatCtrlScalar (core.bandBdryEffExp (prevBandIdx βn))
                (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hb⟩ : ℝ)) x
          else 0
        else 0) := by
    change (∑ α : Fin (2 * core.D.numBands),
        hatCtrlScalar (core.largeCtrlJ β 0 α) (fun m => r.largeCtrlC β hLarge 0 α m b) x) = _
    rw [sum_fin_two_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun β' _ => ?_
      have hdiv : 2 * β'.1 / 2 = β'.1 := by omega
      have hmod : 2 * β'.1 % 2 = 0 := by omega
      have hlt_a : 2 * β'.1 < core.numActSlots := by have := β'.2; omega
      have hlt_d : 2 * β'.1 / 2 < core.D.numBands := by omega
      have hβ'eq : (⟨2 * β'.1 / 2, hlt_d⟩ : Fin core.D.numBands) = β' := Fin.ext hdiv
      by_cases hle : β'.1 ≤ β.1
      · by_cases hbA : b ∈ bandSuppA core.D β'
        · rw [dite_eq_left hbA]
          have hExp : core.largeCtrlJ β 0 ⟨2 * β'.1, hlt_a⟩ = core.bandEntryEffExp β' := by
            simp [NodeCore.largeCtrlJ, hdiv, hmod, hle]
          by_cases hj0 : core.largeCtrlJ β 0 ⟨2 * β'.1, hlt_a⟩ = 0
          · have he0 : core.bandEntryEffExp β' = 0 := hExp.symm.trans hj0
            have h0L : hatCtrlScalar (core.largeCtrlJ β 0 ⟨2 * β'.1, hlt_a⟩)
                (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1, hlt_a⟩ m b) x = 0 := by
              have : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 :=
                funext fun m => by simp [NodeReply.largeCtrlC, hj0]
              rw [this, hatCtrlScalar_zero_fn]
            have h0R : hatCtrlScalar (core.bandEntryEffExp β') (fun m => ((r β').1 m ⟨b, hbA⟩ : ℝ)) x = 0 := by
              generalize hfn : (fun m : Fin (2 ^ core.bandEntryEffExp β') => ((r β').1 m ⟨b, hbA⟩ : ℝ)) = g
              clear hfn; revert g; rw [he0]; exact fun g => hatCtrlScalar_zero_exp g x
            rw [h0L, h0R, mul_zero]
          · have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1, hlt_a⟩ m b) =
                fun m => (bandT inp.q) ^ (90 : ℕ) *
                  ((r β').1 (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hbA⟩ : ℝ) := by
              funext m
              dsimp only [NodeReply.largeCtrlC]
              rw [ite_eq_right hj0, dite_eq_left rfl, dite_eq_left hlt_d, dite_eq_left hmod]
              have hle' : (⟨2 * β'.1 / 2, hlt_d⟩ : Fin core.D.numBands).1 ≤ β.1 := by rw [hβ'eq]; exact hle
              rw [dite_eq_left hle']
              have hb' : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppA core.D ⟨2 * β'.1 / 2, hlt_d⟩ := by
                rw [hβ'eq]; exact ⟨hb0, hbA⟩
              rw [dite_eq_left hb']
              exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
                (nodeReply_entry_eq r hβ'eq _ _ m b _ hbA)
            rw [hfn]
            have hsmul : ∀ (e : ℕ) (c : ℝ) (g : Fin (2 ^ e) → ℝ),
                hatCtrlScalar e (fun m => c * g m) x = c * hatCtrlScalar e g x := fun e c g => by
              unfold hatCtrlScalar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            rw [hsmul]
            exact congrArg ((bandT inp.q) ^ (90 : ℕ) * ·)
              (hatCtrlScalar_cast hExp (fun m => ((r β').1 m ⟨b, hbA⟩ : ℝ)) x)
        · rw [dite_eq_right hbA]
          have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 := by
            funext m; simp [NodeReply.largeCtrlC, hdiv, hmod, hle, hbA]
          rw [hfn, hatCtrlScalar_zero_fn]
      · have hbA : b ∉ bandSuppA core.D β' := hnotA β' (by omega)
        rw [dite_eq_right hbA]
        have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.largeCtrlC, hdiv, hmod, hle]
        rw [hfn, hatCtrlScalar_zero_fn]
    · refine Finset.sum_congr rfl fun β' _ => ?_
      have hdiv : (2 * β'.1 + 1) / 2 = β'.1 := by omega
      have hmod : (2 * β'.1 + 1) % 2 ≠ 0 := by omega
      have hlt_a : 2 * β'.1 + 1 < core.numActSlots := by have := β'.2; omega
      have hlt_d : (2 * β'.1 + 1) / 2 < core.D.numBands := by omega
      have hβ'eq : (⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands) = β' := Fin.ext hdiv
      by_cases hlt2 : β'.1 + 1 < β.1
      · rw [dite_eq_left hlt2]
        let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
        have hprev : prevBandIdx βn = β' := Fin.ext (by dsimp only [prevBandIdx, βn]; omega)
        by_cases hbG : b ∈ bandSuppG core.D β'
        · have hbG' : b ∈ bandSuppG core.D (prevBandIdx βn) := hprev.symm ▸ hbG
          rw [dite_eq_left hbG']
          have hExp : core.largeCtrlJ β 0 ⟨2 * β'.1 + 1, hlt_a⟩ = core.bandBdryEffExp (prevBandIdx βn) := by
            simp [NodeCore.largeCtrlJ, hdiv, hlt2, hprev]
          by_cases hj0 : core.largeCtrlJ β 0 ⟨2 * β'.1 + 1, hlt_a⟩ = 0
          · have he0 : core.bandBdryEffExp (prevBandIdx βn) = 0 := hExp.symm.trans hj0
            have h0L : hatCtrlScalar (core.largeCtrlJ β 0 ⟨2 * β'.1 + 1, hlt_a⟩)
                (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1 + 1, hlt_a⟩ m b) x = 0 := by
              have : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 :=
                funext fun m => by simp [NodeReply.largeCtrlC, hj0]
              rw [this, hatCtrlScalar_zero_fn]
            have h0R : hatCtrlScalar (core.bandBdryEffExp (prevBandIdx βn))
                (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) x = 0 := by
              generalize hfn : (fun m : Fin (2 ^ core.bandBdryEffExp (prevBandIdx βn)) =>
                ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) = g
              clear hfn; revert g; rw [he0]; exact fun g => hatCtrlScalar_zero_exp g x
            rw [h0L, h0R, mul_zero]
          · have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1 + 1, hlt_a⟩ m b) =
                fun m => (bandT inp.q) ^ (90 : ℕ) *
                  ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩
                    (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hbG'⟩ : ℝ) := by
              funext m
              dsimp only [NodeReply.largeCtrlC]
              rw [ite_eq_right hj0, dite_eq_left rfl, dite_eq_left hlt_d, dite_eq_right hmod]
              have hlt2' : (⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands).1 + 1 < β.1 := by rw [hβ'eq]; exact hlt2
              rw [dite_eq_left hlt2']
              have hb' : b ∈ (core.largeSplit β hLarge).availBlk 0 ∧ b ∈ bandSuppG core.D ⟨(2 * β'.1 + 1) / 2, hlt_d⟩ := by
                rw [hβ'eq]; exact ⟨hb0, hbG⟩
              rw [dite_eq_left hb']
              have hβn_eq : (⟨(⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands).1 + 1, by have := β.2; omega⟩ : Fin core.D.numBands) = βn :=
                Fin.ext (by dsimp only [βn]; omega)
              exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
                (nodeReply_bdry_eq r hβn_eq _ _ _ _ m b _ hbG')
            rw [hfn]
            have hsmul : ∀ (e : ℕ) (c : ℝ) (g : Fin (2 ^ e) → ℝ),
                hatCtrlScalar e (fun m => c * g m) x = c * hatCtrlScalar e g x := fun e c g => by
              unfold hatCtrlScalar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            rw [hsmul]
            exact congrArg ((bandT inp.q) ^ (90 : ℕ) * ·)
              (hatCtrlScalar_cast hExp (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) x)
        · have hbG' : b ∉ bandSuppG core.D (prevBandIdx βn) := by rwa [hprev]
          rw [dite_eq_right hbG']
          have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 := by
            funext m; simp [NodeReply.largeCtrlC, hdiv, hlt2, hbG]
          rw [hfn, hatCtrlScalar_zero_fn]
      · rw [dite_eq_right hlt2]
        have hfn : (fun m => r.largeCtrlC β hLarge 0 ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.largeCtrlC, hdiv, hlt2]
        rw [hfn, hatCtrlScalar_zero_fn]
  -- Evaluate `ℓ = 1` sum (only slot `0` can be nonzero!)
  have hL1 : (∑ α : Fin core.numActSlots,
      hatCtrlScalar (core.largeCtrlJ β 1 α) (fun m => r.largeCtrlC β hLarge 1 α m b) x) =
      if hβ : 0 < β.1 then
        if hb : b ∈ bandSuppG core.D (prevBandIdx β) then
          (bandT inp.q) ^ (90 : ℕ) *
            hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
              (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x
        else 0
      else 0 := by
    have h0slot : 0 < core.numActSlots := by unfold NodeCore.numActSlots; have := core.hnumBands_pos; omega
    rw [Finset.sum_eq_single ⟨0, h0slot⟩
      (fun α _ hne => by
        have hne0 : α.1 ≠ 0 := fun h => hne (Fin.ext h)
        have hfn : (fun m => r.largeCtrlC β hLarge 1 α m b) = fun _ => 0 := by
          funext m; simp [NodeReply.largeCtrlC, hne0]
        rw [hfn, hatCtrlScalar_zero_fn])
      (fun hm => (hm (Finset.mem_univ _)).elim)]
    by_cases hβ : 0 < β.1
    · rw [dite_eq_left hβ]
      by_cases hbG : b ∈ bandSuppG core.D (prevBandIdx β)
      · rw [dite_eq_left hbG]
        have hb1 : b ∈ split.availBlk 1 := by
          rw [split.havail_eq 1]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_curr, Or.inr ⟨hβ, ?_⟩⟩
          have hβprev : (prevBandIdx β).1 + 1 < core.D.numBands := by dsimp only [prevBandIdx]; have := β.2; omega
          have hβeq : (⟨(prevBandIdx β).1 + 1, hβprev⟩ : Fin core.D.numBands) = β :=
            Fin.ext (by dsimp only [prevBandIdx]; omega)
          have hnxt : (core.D.bands (prevBandIdx β)).nextStart = some (core.D.bands β).winStart := by
            rw [core.D.nextStart_eq (prevBandIdx β), dite_eq_left hβprev, hβeq]
          unfold bandSuppG at hbG; rw [hnxt] at hbG
          exact (Finset.mem_filter.mp hbG).2
        have hExp : core.largeCtrlJ β 1 ⟨0, h0slot⟩ = core.bandBdryEffExp (prevBandIdx β) := by
          simp [NodeCore.largeCtrlJ, hβ]
        by_cases hj0 : core.largeCtrlJ β 1 ⟨0, h0slot⟩ = 0
        · have he0 : core.bandBdryEffExp (prevBandIdx β) = 0 := hExp.symm.trans hj0
          have h0L : hatCtrlScalar (core.largeCtrlJ β 1 ⟨0, h0slot⟩)
              (fun m => r.largeCtrlC β hLarge 1 ⟨0, h0slot⟩ m b) x = 0 := by
            have : (fun m => r.largeCtrlC β hLarge 1 ⟨0, h0slot⟩ m b) = fun _ => 0 :=
              funext fun m => by simp [NodeReply.largeCtrlC, hj0]
            rw [this, hatCtrlScalar_zero_fn]
          have h0R : hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β))
              (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hbG⟩ : ℝ)) x = 0 := by
            generalize hfn : (fun m : Fin (2 ^ core.bandBdryEffExp (prevBandIdx β)) =>
              ((r β).2.1 ⟨hβ⟩ m ⟨b, hbG⟩ : ℝ)) = g
            clear hfn; revert g; rw [he0]; exact fun g => hatCtrlScalar_zero_exp g x
          rw [h0L, h0R, mul_zero]
        · have hfn : (fun m => r.largeCtrlC β hLarge 1 ⟨0, h0slot⟩ m b) =
              fun m => (bandT inp.q) ^ (90 : ℕ) *
                ((r β).2.1 ⟨hβ⟩ (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hbG⟩ : ℝ) := by
            funext m; simp [NodeReply.largeCtrlC, hj0, hβ, split, hb1, hbG]
          rw [hfn]
          have hsmul : ∀ (e : ℕ) (c : ℝ) (g : Fin (2 ^ e) → ℝ),
              hatCtrlScalar e (fun m => c * g m) x = c * hatCtrlScalar e g x := fun e c g => by
            unfold hatCtrlScalar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          rw [hsmul]
          exact congrArg ((bandT inp.q) ^ (90 : ℕ) * ·)
            (hatCtrlScalar_cast hExp (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hbG⟩ : ℝ)) x)
      · rw [dite_eq_right hbG]
        have hfn : (fun m => r.largeCtrlC β hLarge 1 ⟨0, h0slot⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.largeCtrlC, hβ, hbG]
        rw [hfn, hatCtrlScalar_zero_fn]
    · rw [dite_eq_right hβ]
      have hfn : (fun m => r.largeCtrlC β hLarge 1 ⟨0, h0slot⟩ m b) = fun _ => 0 := by
        funext m; simp [NodeReply.largeCtrlC, hβ]
      rw [hfn, hatCtrlScalar_zero_fn]
  -- Combine `hL0` and `hL1` to match `r.nodeCtrlTot x b`!
  rw [hL0, hL1]
  unfold NodeReply.nodeCtrlTot
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  -- Match boundary sum `∑ β''` (over `0 < β''.1`) with `∑_{β'.1 + 1 < β.1} + (if 0 < β.1 then term β)`!
  let F : Fin core.D.numBands → ℝ := fun β'' =>
    if hβ'' : 0 < β''.1 then
      if hb : b ∈ bandSuppG core.D (prevBandIdx β'') then
        (bandT inp.q) ^ (90 : ℕ) *
          hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β''))
            (fun m => ((r β'').2.1 ⟨hβ''⟩ m ⟨b, hb⟩ : ℝ)) x
      else 0
    else 0
  have hF_zero_after : ∀ β'' : Fin core.D.numBands, β.1 < β''.1 → F β'' = 0 := fun β'' hgt => by
    dsimp only [F]
    split_ifs with h1 h2
    · exfalso; exact hnotG (prevBandIdx β'') (by dsimp only [prevBandIdx]; omega) h2
    · rfl
    · rfl
  have hshift : (∑ β' : Fin core.D.numBands,
      if hlt2 : β'.1 + 1 < β.1 then
        let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
        if hb : b ∈ bandSuppG core.D (prevBandIdx βn) then
          (bandT inp.q) ^ (90 : ℕ) *
            hatCtrlScalar (core.bandBdryEffExp (prevBandIdx βn))
              (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hb⟩ : ℝ)) x
        else 0
      else 0) = ∑ β'' ∈ Finset.univ.filter (fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 < β.1), F β'' := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β' : Fin core.D.numBands => β'.1 + 1 < β.1),
      Finset.sum_eq_zero (fun β' h => dite_eq_right (Finset.mem_filter.mp h).2), add_zero]
    refine Finset.sum_bij (fun β' h => ⟨β'.1 + 1, by have := (Finset.mem_filter.mp h).2; have := β.2; omega⟩)
      ?_ ?_ ?_ ?_
    · intro β' h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; omega
    · intro β₁ _ β₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
    · intro β'' h
      have h12 := (Finset.mem_filter.mp h).2
      refine ⟨⟨β''.1 - 1, by have := β''.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change β''.1 - 1 + 1 < β.1; omega⟩,
        Fin.ext (by change β''.1 - 1 + 1 = β''.1; omega)⟩
    · intro β' h
      have hlt2 := (Finset.mem_filter.mp h).2
      dsimp only [F]; rw [dite_eq_left hlt2]
      by_cases hb : b ∈ bandSuppG core.D (prevBandIdx ⟨β'.1 + 1, by have := β.2; omega⟩)
      · simp [hb]
      · simp [hb]
  rw [hshift]
  change (∑ β'' ∈ Finset.univ.filter (fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 < β.1), F β'') + F β =
      ∑ β'' : Fin core.D.numBands, F β''
  have hF0 : ∀ β'' : Fin core.D.numBands, β''.1 = 0 → F β'' = 0 := fun β'' h0 => by
    dsimp only [F]; rw [dite_eq_right (by omega)]
  by_cases hβ0 : 0 < β.1
  · have hsplit : Finset.univ.filter (fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 ≤ β.1) =
        insert β (Finset.univ.filter fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 < β.1) := by
      ext β''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with hEq | hlt
        · exact Or.inl (Fin.ext hEq)
        · exact Or.inr ⟨h1, hlt⟩
      · rintro (rfl | ⟨h1, h2⟩); exact ⟨hβ0, le_rfl⟩; exact ⟨h1, h2.le⟩
    have hnm : β ∉ Finset.univ.filter (fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 < β.1) := by simp
    rw [add_comm, ← Finset.sum_insert hnm, ← hsplit]
    refine Finset.sum_subset (Finset.subset_univ _) fun β'' _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
    by_cases hpos : 0 < β''.1
    · exact hF_zero_after β'' (hnot hpos)
    · exact hF0 β'' (by omega)
  · have hemp : Finset.univ.filter (fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 < β.1) = ∅ := by
      ext β''; simp; omega
    rw [hemp, Finset.sum_empty, zero_add, hF0 β (by omega)]
    symm; refine Finset.sum_eq_zero fun β'' _ => ?_
    by_cases hpos : 0 < β''.1
    · exact hF_zero_after β'' (by omega)
    · exact hF0 β'' (by omega)

/-- Exact sum of packed controls on a small band `β` equals `r.nodeCtrlTot x b` on `currBlk β`! -/
lemma smallCtrlC_sum_eq_nodeCtrlTot {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands)
    (b : Fin core.data.k) (hb_curr : core.data.blockOf b ∈ (core.D.bands β).groups) (x : ℝ) :
    (∑ α : Fin core.numActSlots,
      hatCtrlScalar (core.smallCtrlJ β α) (fun m => r.smallCtrlC β α m b) x) =
    r.nodeCtrlTot x b := by
  have hslots : core.numActSlots = 2 * core.D.numBands := rfl
  have hnotA : ∀ β' : Fin core.D.numBands, β.1 < β'.1 → b ∉ bandSuppA core.D β' := fun β' hlt hmem => by
    have hβ_lt : β.1 + 1 < core.D.numBands := by have := β'.2; omega
    have hnxt : (core.D.bands β).nextStart = some (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
      rw [core.D.nextStart_eq β, dite_eq_left hβ_lt]
    have hlt_bin := core.D.bin_lt_next β _ hnxt _ hb_curr
    have hge_bin : (core.D.bands β').winStart ≤ (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) :=
      (Finset.mem_filter.mp hmem).2
    have hmono := bandWinStart_mono core.D (β₁ := ⟨β.1 + 1, hβ_lt⟩) (β₂ := β') (by dsimp only; omega)
    omega
  have hnotG : ∀ β' : Fin core.D.numBands, β.1 ≤ β'.1 → b ∉ bandSuppG core.D β' := fun β' hle hmem => by
    unfold bandSuppG at hmem
    rw [core.D.nextStart_eq β'] at hmem
    by_cases hlt' : β'.1 + 1 < core.D.numBands
    · rw [dite_eq_left hlt'] at hmem
      have hβ_lt : β.1 + 1 < core.D.numBands := by omega
      have hnxt : (core.D.bands β).nextStart = some (core.D.bands ⟨β.1 + 1, hβ_lt⟩).winStart := by
        rw [core.D.nextStart_eq β, dite_eq_left hβ_lt]
      have hlt_bin := core.D.bin_lt_next β _ hnxt _ hb_curr
      have hge_bin : (core.D.bands ⟨β'.1 + 1, hlt'⟩).winStart + 1200 ≤
          (bandBin inp.q (core.data.nPre (core.data.blockOf b)) : ℤ) := (Finset.mem_filter.mp hmem).2
      have hmono := bandWinStart_mono core.D (β₁ := ⟨β.1 + 1, hβ_lt⟩) (β₂ := ⟨β'.1 + 1, hlt'⟩) (by dsimp only; omega)
      omega
    · rw [dite_eq_right hlt'] at hmem; simp at hmem
  change (∑ α : Fin (2 * core.D.numBands),
      hatCtrlScalar (core.smallCtrlJ β α) (fun m => r.smallCtrlC β α m b) x) = _
  rw [sum_fin_two_mul, Finset.sum_add_distrib]
  unfold NodeReply.nodeCtrlTot
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun β' _ => ?_
    have hdiv : 2 * β'.1 / 2 = β'.1 := by omega
    have hmod : 2 * β'.1 % 2 = 0 := by omega
    have hlt_a : 2 * β'.1 < core.numActSlots := by have := β'.2; omega
    have hlt_d : 2 * β'.1 / 2 < core.D.numBands := by omega
    have hβ'eq : (⟨2 * β'.1 / 2, hlt_d⟩ : Fin core.D.numBands) = β' := Fin.ext hdiv
    by_cases hle : β'.1 ≤ β.1
    · by_cases hbA : b ∈ bandSuppA core.D β'
      · rw [dite_eq_left hbA]
        have hExp : core.smallCtrlJ β ⟨2 * β'.1, hlt_a⟩ = core.bandEntryEffExp β' := by
          simp [NodeCore.smallCtrlJ, hdiv, hmod, hle]
        by_cases hj0 : core.smallCtrlJ β ⟨2 * β'.1, hlt_a⟩ = 0
        · have he0 : core.bandEntryEffExp β' = 0 := hExp.symm.trans hj0
          have h0L : hatCtrlScalar (core.smallCtrlJ β ⟨2 * β'.1, hlt_a⟩)
              (fun m => r.smallCtrlC β ⟨2 * β'.1, hlt_a⟩ m b) x = 0 := by
            have : (fun m => r.smallCtrlC β ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 :=
              funext fun m => by simp [NodeReply.smallCtrlC, hj0]
            rw [this, hatCtrlScalar_zero_fn]
          have h0R : hatCtrlScalar (core.bandEntryEffExp β') (fun m => ((r β').1 m ⟨b, hbA⟩ : ℝ)) x = 0 := by
            generalize hfn : (fun m : Fin (2 ^ core.bandEntryEffExp β') => ((r β').1 m ⟨b, hbA⟩ : ℝ)) = g
            clear hfn; revert g; rw [he0]; exact fun g => hatCtrlScalar_zero_exp g x
          rw [h0L, h0R, mul_zero]
        · have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1, hlt_a⟩ m b) =
              fun m => (bandT inp.q) ^ (90 : ℕ) *
                ((r β').1 (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hbA⟩ : ℝ) := by
            funext m
            dsimp only [NodeReply.smallCtrlC]
            rw [ite_eq_right hj0, dite_eq_left hlt_d, dite_eq_left hmod]
            have hle' : (⟨2 * β'.1 / 2, hlt_d⟩ : Fin core.D.numBands).1 ≤ β.1 := by rw [hβ'eq]; exact hle
            rw [dite_eq_left hle']
            have hb' : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppA core.D ⟨2 * β'.1 / 2, hlt_d⟩ := by
              rw [hβ'eq]; exact ⟨hb_curr, hbA⟩
            rw [dite_eq_left hb']
            exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
              (nodeReply_entry_eq r hβ'eq _ _ m b _ hbA)
          rw [hfn]
          have hsmul : ∀ (e : ℕ) (c : ℝ) (g : Fin (2 ^ e) → ℝ),
              hatCtrlScalar e (fun m => c * g m) x = c * hatCtrlScalar e g x := fun e c g => by
            unfold hatCtrlScalar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          rw [hsmul]
          exact congrArg ((bandT inp.q) ^ (90 : ℕ) * ·)
            (hatCtrlScalar_cast hExp (fun m => ((r β').1 m ⟨b, hbA⟩ : ℝ)) x)
      · rw [dite_eq_right hbA]
        have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.smallCtrlC, hdiv, hmod, hle, hbA]
        rw [hfn, hatCtrlScalar_zero_fn]
    · have hbA : b ∉ bandSuppA core.D β' := hnotA β' (by omega)
      rw [dite_eq_right hbA]
      have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1, hlt_a⟩ m b) = fun _ => 0 := by
        funext m; simp [NodeReply.smallCtrlC, hdiv, hmod, hle]
      rw [hfn, hatCtrlScalar_zero_fn]
  · let F : Fin core.D.numBands → ℝ := fun β'' =>
      if hβ'' : 0 < β''.1 then
        if hb : b ∈ bandSuppG core.D (prevBandIdx β'') then
          (bandT inp.q) ^ (90 : ℕ) *
            hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β''))
              (fun m => ((r β'').2.1 ⟨hβ''⟩ m ⟨b, hb⟩ : ℝ)) x
        else 0
      else 0
    have hL : (∑ β' : Fin core.D.numBands,
        hatCtrlScalar (core.smallCtrlJ β ⟨2 * β'.1 + 1, by have := β'.2; omega⟩)
          (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, by have := β'.2; omega⟩ m b) x) =
        ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => β'.1 < β.1),
          if hlt1 : β'.1 < β.1 then F ⟨β'.1 + 1, by have := β.2; omega⟩ else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun β' : Fin core.D.numBands => β'.1 < β.1)]
      have h0 : ∑ β' ∈ Finset.univ.filter (fun β' : Fin core.D.numBands => ¬ β'.1 < β.1),
          hatCtrlScalar (core.smallCtrlJ β ⟨2 * β'.1 + 1, by have := β'.2; omega⟩)
            (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, by have := β'.2; omega⟩ m b) x = 0 := by
        refine Finset.sum_eq_zero fun β' hβ' => ?_
        have hnot := (Finset.mem_filter.mp hβ').2
        have hdiv : (2 * β'.1 + 1) / 2 = β'.1 := by omega
        have hmod : (2 * β'.1 + 1) % 2 ≠ 0 := by omega
        have hlt_a : 2 * β'.1 + 1 < core.numActSlots := by have := β'.2; omega
        have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.smallCtrlC, hdiv, hnot]
        rw [hfn, hatCtrlScalar_zero_fn]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun β' hβ' => ?_
      have hlt1 := (Finset.mem_filter.mp hβ').2
      rw [dite_eq_left hlt1]
      have hdiv : (2 * β'.1 + 1) / 2 = β'.1 := by omega
      have hmod : (2 * β'.1 + 1) % 2 ≠ 0 := by omega
      have hlt_a : 2 * β'.1 + 1 < core.numActSlots := by have := β'.2; omega
      have hlt_d : (2 * β'.1 + 1) / 2 < core.D.numBands := by omega
      have hβ'eq : (⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands) = β' := Fin.ext hdiv
      let βn : Fin core.D.numBands := ⟨β'.1 + 1, by have := β.2; omega⟩
      have hprev : prevBandIdx βn = β' := Fin.ext (by dsimp only [prevBandIdx, βn]; omega)
      dsimp only [F]
      rw [dite_eq_left (by dsimp only [βn]; omega : 0 < βn.1)]
      by_cases hbG : b ∈ bandSuppG core.D β'
      · have hbG' : b ∈ bandSuppG core.D (prevBandIdx βn) := hprev.symm ▸ hbG
        rw [dite_eq_left hbG']
        have hExp : core.smallCtrlJ β ⟨2 * β'.1 + 1, hlt_a⟩ = core.bandBdryEffExp (prevBandIdx βn) := by
          simp [NodeCore.smallCtrlJ, hdiv, hlt1, hprev]
        by_cases hj0 : core.smallCtrlJ β ⟨2 * β'.1 + 1, hlt_a⟩ = 0
        · have he0 : core.bandBdryEffExp (prevBandIdx βn) = 0 := hExp.symm.trans hj0
          have h0L : hatCtrlScalar (core.smallCtrlJ β ⟨2 * β'.1 + 1, hlt_a⟩)
              (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, hlt_a⟩ m b) x = 0 := by
            have : (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 :=
              funext fun m => by simp [NodeReply.smallCtrlC, hj0]
            rw [this, hatCtrlScalar_zero_fn]
          have h0R : hatCtrlScalar (core.bandBdryEffExp (prevBandIdx βn))
              (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) x = 0 := by
            generalize hfn : (fun m : Fin (2 ^ core.bandBdryEffExp (prevBandIdx βn)) =>
              ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) = g
            clear hfn; revert g; rw [he0]; exact fun g => hatCtrlScalar_zero_exp g x
          rw [h0L, h0R, mul_zero]
        · have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, hlt_a⟩ m b) =
              fun m => (bandT inp.q) ^ (90 : ℕ) *
                ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩
                  (cast (congrArg (fun e => Fin (2 ^ e)) hExp) m) ⟨b, hbG'⟩ : ℝ) := by
            funext m
            dsimp only [NodeReply.smallCtrlC]
            rw [ite_eq_right hj0, dite_eq_left hlt_d, dite_eq_right hmod]
            have hlt1' : (⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands).1 < β.1 := by rw [hβ'eq]; exact hlt1
            rw [dite_eq_left hlt1']
            have hb' : core.data.blockOf b ∈ (core.D.bands β).groups ∧ b ∈ bandSuppG core.D ⟨(2 * β'.1 + 1) / 2, hlt_d⟩ := by
              rw [hβ'eq]; exact ⟨hb_curr, hbG⟩
            rw [dite_eq_left hb']
            have hβn_eq : (⟨(⟨(2 * β'.1 + 1) / 2, hlt_d⟩ : Fin core.D.numBands).1 + 1, by have := β.2; omega⟩ : Fin core.D.numBands) = βn :=
              Fin.ext (by dsimp only [βn]; omega)
            exact congrArg (fun a : ↥A => (bandT inp.q) ^ (90 : ℕ) * (a : ℝ))
              (nodeReply_bdry_eq r hβn_eq _ _ _ _ m b _ hbG')
          rw [hfn]
          have hsmul : ∀ (e : ℕ) (c : ℝ) (g : Fin (2 ^ e) → ℝ),
              hatCtrlScalar e (fun m => c * g m) x = c * hatCtrlScalar e g x := fun e c g => by
            unfold hatCtrlScalar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          rw [hsmul]
          exact congrArg ((bandT inp.q) ^ (90 : ℕ) * ·)
            (hatCtrlScalar_cast hExp (fun m => ((r βn).2.1 ⟨by dsimp only [βn]; omega⟩ m ⟨b, hbG'⟩ : ℝ)) x)
      · have hbG' : b ∉ bandSuppG core.D (prevBandIdx βn) := by rwa [hprev]
        rw [dite_eq_right hbG']
        have hfn : (fun m => r.smallCtrlC β ⟨2 * β'.1 + 1, hlt_a⟩ m b) = fun _ => 0 := by
          funext m; simp [NodeReply.smallCtrlC, hdiv, hlt1, hbG]
        rw [hfn, hatCtrlScalar_zero_fn]
    rw [hL]
    change _ = ∑ β'' : Fin core.D.numBands, F β''
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun β'' : Fin core.D.numBands => 0 < β''.1 ∧ β''.1 ≤ β.1))]
    · symm
      refine Finset.sum_bij (fun β' h => ⟨β'.1 + 1, by have := (Finset.mem_filter.mp h).2; have := β.2; omega⟩)
        ?_ ?_ ?_ (fun β' h => dite_eq_left (Finset.mem_filter.mp h).2)
      · intro β' h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; omega
      · intro β₁ _ β₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
      · intro β'' h
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp h).2
        exact ⟨⟨β''.1 - 1, by have := β''.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change β''.1 - 1 < β.1; omega⟩, Fin.ext (by dsimp only; omega)⟩
    · intro β'' _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
      dsimp only [F]
      by_cases hpos : 0 < β''.1
      · rw [dite_eq_left hpos]
        split_ifs with hb
        · exfalso; exact hnotG (prevBandIdx β'') (by dsimp only [prevBandIdx]; have := hnot hpos; omega) hb
        · rfl
      · rw [dite_eq_right hpos]

/-- Small-band restriction of `core.data.R` to columns and blocks of band `β`. -/
def NodeCore.smallBandR {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : Matrix (Fin inp.n_v) (Fin core.data.k) ℝ :=
  Matrix.of fun j b =>
    if j ∈ core.bandCols β ∧ core.data.blockOf b ∈ (core.D.bands β).groups then core.data.R j b else 0

lemma smallBandR_diag {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (j : Fin inp.n_v) (b : Fin core.data.k)
    (hne : core.data.groupOf j ≠ core.data.blockOf b) :
    core.smallBandR β j b = 0 := by
  unfold NodeCore.smallBandR; simp only [Matrix.of_apply]
  split_ifs; exact core.data.R_block_diag j b hne.symm; rfl

lemma smallBandR_entry {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (j : Fin inp.n_v) (b : Fin core.data.k) :
    |core.smallBandR β j b| ≤ 8 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ) := by
  unfold NodeCore.smallBandR; simp only [Matrix.of_apply]
  split_ifs
  · have h := core.data.R_linf (core.data.blockOf b) (Pi.single b (1 : ℝ))
      (fun a ha => Pi.single_eq_of_ne (fun h => ha (congrArg core.data.blockOf h)) 1) j
    have hsum : (∑ a : Fin core.data.k, core.data.R j a * (Pi.single b (1 : ℝ) : Fin core.data.k → ℝ) a) = core.data.R j b := by
      rw [Finset.sum_eq_single b (fun a _ ha => by simp [Pi.single_eq_of_ne ha])
        (fun hb => (hb (Finset.mem_univ b)).elim)]
      simp
    have hl2 : l2Norm (Pi.single b (1 : ℝ) : Fin core.data.k → ℝ) = 1 := by
      unfold l2Norm l2NormSq
      rw [Finset.sum_eq_single b (fun a _ ha => by simp [Pi.single_eq_of_ne ha])
        (fun hb => (hb (Finset.mem_univ b)).elim)]
      simp
    rw [hsum, hl2, mul_one] at h
    have hnn : 0 ≤ Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ) := by
      unfold bandP; positivity
    linarith only [h, hnn,
      show 2 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ) =
        2 * (Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ)) by ring,
      show 8 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ) =
        8 * (Real.sqrt (inp.q : ℝ) * bandP inp.q / (core.data.nPre (core.data.blockOf b) : ℝ)) by ring]
  · rw [abs_zero]; unfold bandP; positivity

/-- Modified profile package for large band `β`, list `ℓ ∈ Fin 2`. -/
noncomputable def largeBandQTilde {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true) (ℓ : Fin 2) :
    ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) :=
  Classical.choose (band_action_modified_profiles inp.hq core.data q_in
    ((core.largeSplit β hLarge).R' ℓ)
    ((core.largeSplit β hLarge).hR'_diag ℓ)
    ((core.largeSplit β hLarge).hR'_entry ℓ)
    core.two_numBands_le_64q
    (core.largeCtrlJ β ℓ) (r.largeCtrlC β hLarge ℓ)
    (largeCtrlC_bd hAsub r β hLarge ℓ)
    (largeCtrlC_mesh r β hLarge ℓ))

lemma largeBandQTilde_eval {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true) (ℓ : Fin 2)
    (j : Fin inp.n_v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (largeBandQTilde hAsub q_in r β hLarge ℓ).eval j x =
      q_in.eval j x +
        ∑ α : Fin core.numActSlots, ∑ b : Fin core.data.k,
          (core.largeSplit β hLarge).R' ℓ j b *
            hatCtrlScalar (core.largeCtrlJ β ℓ α) (fun m => r.largeCtrlC β hLarge ℓ α m b) x :=
  Classical.choose_spec (band_action_modified_profiles inp.hq core.data q_in
    ((core.largeSplit β hLarge).R' ℓ)
    ((core.largeSplit β hLarge).hR'_diag ℓ)
    ((core.largeSplit β hLarge).hR'_entry ℓ)
    core.two_numBands_le_64q
    (core.largeCtrlJ β ℓ) (r.largeCtrlC β hLarge ℓ)
    (largeCtrlC_bd hAsub r β hLarge ℓ)
    (largeCtrlC_mesh r β hLarge ℓ)) j x hx0 hx1

/-- Modified profile package for small band `β`. -/
noncomputable def smallBandQTilde {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) :
    ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)) :=
  Classical.choose (band_action_modified_profiles inp.hq core.data q_in
    (core.smallBandR β) (smallBandR_diag core β) (smallBandR_entry core β)
    core.two_numBands_le_64q
    (core.smallCtrlJ β) (r.smallCtrlC β)
    (smallCtrlC_bd hAsub r β)
    (smallCtrlC_mesh r β))

lemma smallBandQTilde_eval {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (j : Fin inp.n_v) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (smallBandQTilde hAsub q_in r β).eval j x =
      q_in.eval j x +
        ∑ α : Fin core.numActSlots, ∑ b : Fin core.data.k,
          core.smallBandR β j b *
            hatCtrlScalar (core.smallCtrlJ β α) (fun m => r.smallCtrlC β α m b) x :=
  Classical.choose_spec (band_action_modified_profiles inp.hq core.data q_in
    (core.smallBandR β) (smallBandR_diag core β) (smallBandR_entry core β)
    core.two_numBands_le_64q
    (core.smallCtrlJ β) (r.smallCtrlC β)
    (smallCtrlC_bd hAsub r β)
    (smallCtrlC_mesh r β)) j x hx0 hx1

/-- Combined implemented profile function `bandProf` across all bands of node `core`. -/
noncomputable def bandProf {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children)) (j : Fin inp.n_v) (x : ℝ) : ℝ :=
  let β := core.D.bandOf (core.data.groupOf j)
  if hL : (core.D.bands β).isLarge = true then
    if j ∈ (core.largeSplit β hL).inList 0 then
      (largeBandQTilde hAsub q_in r β hL 0).eval j x
    else
      (largeBandQTilde hAsub q_in r β hL 1).eval j x
  else
    (smallBandQTilde hAsub q_in r β).eval j x

/-- `bandProf` on `j ∈ bandCols β` when `β` is small equals `smallBandQTilde.eval j`. -/
lemma bandProf_small_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) (x : ℝ) :
    bandProf hAsub q_in r j x = (smallBandQTilde hAsub q_in r β).eval j x := by
  have hbo : core.D.bandOf (core.data.groupOf j) = β := (core.mem_bandCols_iff β j).mp hj
  unfold bandProf; simp only [hbo, hSmall, Bool.false_eq_true, ↓reduceDIte]

/-- `bandProf` on `j ∈ bandCols β` when `β` is large equals `largeBandQTilde 0` on `inList 0` and `1` otherwise. -/
lemma bandProf_large_eq {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hLarge : (core.D.bands β).isLarge = true)
    {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) (x : ℝ) :
    bandProf hAsub q_in r j x =
      if j ∈ (core.largeSplit β hLarge).inList 0 then
        (largeBandQTilde hAsub q_in r β hLarge 0).eval j x
      else
        (largeBandQTilde hAsub q_in r β hLarge 1).eval j x := by
  have hbo : core.D.bandOf (core.data.groupOf j) = β := (core.mem_bandCols_iff β j).mp hj
  dsimp only [bandProf]; rw [hbo, dite_eq_left hLarge]

lemma bandProf_01 {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children)) (j : Fin inp.n_v) :
    bandProf hAsub q_in r j 0 = 0 ∧ bandProf hAsub q_in r j 1 = 1 := by
  dsimp only [bandProf]
  split_ifs
  all_goals exact ⟨ProfilePackage.eval_zero _ j, ProfilePackage.eval_one _ j⟩

lemma bandProf_lip {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children)) (j : Fin inp.n_v)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |bandProf hAsub q_in r j y - bandProf hAsub q_in r j x| ≤ 2 * (y - x) := by
  have hMle1 : (bandM inp.q) ^ (-200 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (bandM_gt_one inp.hq).le (by norm_num)).trans_eq (Real.rpow_zero _)
  have hP : ∀ P : ProfilePackage inp.n_v ((bandM inp.q) ^ (-200 : ℝ)),
      |P.eval j y - P.eval j x| ≤ 2 * (y - x) := fun P => by
    have h1 := P.slope_diff_le j hx0 hxy hy1
    have h2 : |P.eval j y - P.eval j x| ≤ |(P.eval j y - P.eval j x) - (y - x)| + (y - x) := by
      have h := abs_add_le ((P.eval j y - P.eval j x) - (y - x)) (y - x)
      have hyx : |y - x| = y - x := abs_of_nonneg (by linarith only [hxy])
      rw [sub_add_cancel, hyx] at h; exact h
    have h3 : (bandM inp.q) ^ (-200 : ℝ) * (y - x) ≤ 1 * (y - x) :=
      mul_le_mul_of_nonneg_right hMle1 (by linarith only [hxy])
    linarith only [h1, h2, h3]
  dsimp only [bandProf]; split_ifs <;> exact hP _

/-- Exact interpolation-defect bound for `bandProf` on a nonfinal band `β`:
because every control `hatCtrlScalar` acting on band `β` has mesh exponent `≤ j_e`,
it is identically affine on every `j_e`-cell, leaving only `q_in`'s `(bandD q)^{-100}` defect! -/
lemma bandProf_interp {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) {e : ℤ} (he : (core.D.bands β).nextStart = some e)
    (c : Fin (2 ^ bandMeshExpH inp.q e)) (x : ℝ)
    (hx_lo : dyadicNode (bandMeshExpH inp.q e) c ≤ x)
    (hx_hi : x ≤ dyadicNode (bandMeshExpH inp.q e) c + (2 : ℝ) ^ (-(bandMeshExpH inp.q e : ℤ))) :
    let j_e := bandMeshExpH inp.q e
    let u_c := dyadicNode j_e c
    let v_c := u_c + (2 : ℝ) ^ (-(j_e : ℤ))
    let θ := (x - u_c) / (2 : ℝ) ^ (-(j_e : ℤ))
    ∑ j ∈ core.bandCols β,
      |(1 - θ) * bandProf hAsub q_in r j u_c + θ * bandProf hAsub q_in r j v_c -
        bandProf hAsub q_in r j x| ≤ (bandM inp.q) ^ (-80 : ℝ) := by
  intro j_e u_c v_c θ
  have hhe_pos : 0 < (2 : ℝ) ^ (-(j_e : ℤ)) := by positivity
  have hu0 : 0 ≤ u_c := by unfold u_c dyadicNode; positivity
  have hv1 : v_c ≤ 1 := by
    unfold v_c u_c dyadicNode
    have hc1 : (c.1 : ℝ) + 1 ≤ (2 ^ j_e : ℝ) := by exact_mod_cast c.2
    have hpow : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
    rw [zpow_neg, zpow_natCast, ← one_div, ← add_div]
    exact (div_le_one hpow).mpr hc1
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hx_lo]) hhe_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hhe_pos).mpr (by linarith only [hx_hi])
  have hθt : (1 - θ) * u_c + θ * v_c = x := by
    dsimp only [v_c, θ]; field_simp [hhe_pos.ne']; ring
  -- On every `j ∈ core.bandCols β`, the control sum is affine on `[u_c, v_c]`, so defect = `q_in` defect!
  have hterm : ∀ j ∈ core.bandCols β,
      |(1 - θ) * bandProf hAsub q_in r j u_c + θ * bandProf hAsub q_in r j v_c -
        bandProf hAsub q_in r j x| ≤ 2 * (bandD inp.q) ^ (-100 : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) := fun j hj => by
    have hq_def : |(1 - θ) * q_in.eval j u_c + θ * q_in.eval j v_c - q_in.eval j x| ≤
        2 * (bandD inp.q) ^ (-100 : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) := by
      have h1 := q_in.interp_defect_le j hu0 hx_lo hx_hi hv1 hθ0 hθ1 hθt
      have hsub : v_c - u_c = (2 : ℝ) ^ (-(j_e : ℤ)) := add_sub_cancel_left _ _
      rwa [hsub] at h1
    have haff : ∀ {N : ℕ} (jA : Fin N → ℕ) (hjA : ∀ α, jA α ≤ j_e)
        (cA : (α : Fin N) → Fin (2 ^ jA α) → Fin core.data.k → ℝ)
        (Rmat : Matrix (Fin inp.n_v) (Fin core.data.k) ℝ),
        let f := fun t => ∑ α : Fin N, ∑ b : Fin core.data.k, Rmat j b * hatCtrlScalar (jA α) (fun m => cA α m b) t
        (1 - θ) * f u_c + θ * f v_c - f x = 0 := fun jA hjA cA Rmat => by
      dsimp only
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      have h := hatCtrlScalar_affine_on_finer_cell (hjA α) (fun m => cA α m b) c hx_lo hx_hi
      dsimp only at h
      have hrew : (1 - θ) * (Rmat j b * hatCtrlScalar (jA α) (fun m => cA α m b) u_c) +
          θ * (Rmat j b * hatCtrlScalar (jA α) (fun m => cA α m b) v_c) -
          Rmat j b * hatCtrlScalar (jA α) (fun m => cA α m b) x =
          Rmat j b * ((1 - θ) * hatCtrlScalar (jA α) (fun m => cA α m b) u_c +
            θ * hatCtrlScalar (jA α) (fun m => cA α m b) v_c -
            hatCtrlScalar (jA α) (fun m => cA α m b) x) := by ring
      rw [hrew, h, sub_self, mul_zero]
    have hlin : ∀ a1 a2 a3 b1 b2 b3 : ℝ, (1 - θ) * b1 + θ * b2 - b3 = 0 →
        (1 - θ) * (a1 + b1) + θ * (a2 + b2) - (a3 + b3) = (1 - θ) * a1 + θ * a2 - a3 :=
      fun _ _ _ _ _ _ h => by linarith only [h]
    by_cases hL : (core.D.bands β).isLarge = true
    · rw [bandProf_large_eq hAsub q_in r β hL hj, bandProf_large_eq hAsub q_in r β hL hj,
        bandProf_large_eq hAsub q_in r β hL hj]
      split_ifs
      · rw [largeBandQTilde_eval hAsub q_in r β hL 0 j hu0 (hx_lo.trans (hx_hi.trans hv1)),
          largeBandQTilde_eval hAsub q_in r β hL 0 j (hu0.trans (hx_lo.trans hx_hi)) hv1,
          largeBandQTilde_eval hAsub q_in r β hL 0 j (hu0.trans hx_lo) (hx_hi.trans hv1)]
        have ha := haff (core.largeCtrlJ β 0) (fun α => largeCtrlJ_le_exit core β he 0 α)
          (r.largeCtrlC β hL 0) ((core.largeSplit β hL).R' 0)
        rw [hlin _ _ _ _ _ _ ha]; exact hq_def
      · rw [largeBandQTilde_eval hAsub q_in r β hL 1 j hu0 (hx_lo.trans (hx_hi.trans hv1)),
          largeBandQTilde_eval hAsub q_in r β hL 1 j (hu0.trans (hx_lo.trans hx_hi)) hv1,
          largeBandQTilde_eval hAsub q_in r β hL 1 j (hu0.trans hx_lo) (hx_hi.trans hv1)]
        have ha := haff (core.largeCtrlJ β 1) (fun α => largeCtrlJ_le_exit core β he 1 α)
          (r.largeCtrlC β hL 1) ((core.largeSplit β hL).R' 1)
        rw [hlin _ _ _ _ _ _ ha]; exact hq_def
    · have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      rw [bandProf_small_eq hAsub q_in r β hSmall hj, bandProf_small_eq hAsub q_in r β hSmall hj,
        bandProf_small_eq hAsub q_in r β hSmall hj,
        smallBandQTilde_eval hAsub q_in r β j hu0 (hx_lo.trans (hx_hi.trans hv1)),
        smallBandQTilde_eval hAsub q_in r β j (hu0.trans (hx_lo.trans hx_hi)) hv1,
        smallBandQTilde_eval hAsub q_in r β j (hu0.trans hx_lo) (hx_hi.trans hv1)]
      have ha := haff (core.smallCtrlJ β) (fun α => smallCtrlJ_le_exit core β he α)
        (r.smallCtrlC β) (core.smallBandR β)
      rw [hlin _ _ _ _ _ _ ha]; exact hq_def
  -- Sum over `j ∈ core.bandCols β`: `(bandCols β).card * 2^{-j_e} ≤ 4 * M^{1000}` and `8 M^{1000} D^{-100} ≤ M^{-80}`!
  have hβ_lt : β.1 + 1 < core.D.numBands := by
    rw [core.D.nextStart_eq β] at he; by_cases h : β.1 + 1 < core.D.numBands; exact h; rw [dite_eq_right h] at he; cases he
  have he0 : 0 ≤ e := by
    rw [core.D.nextStart_eq β, dite_eq_left hβ_lt] at he
    have := (core.D.winStart_step β hβ_lt).2
    rwa [Option.some.inj he] at this
  have hcard_le : ((core.bandCols β).card : ℝ) ≤ 4 * (bandM inp.q) ^ (e : ℝ) := by
    have hsub : core.bandCols β ⊆ Finset.univ.filter fun j : Fin inp.n_v =>
        (bandBin inp.q (core.data.nPre (core.data.groupOf j)) : ℤ) < e := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, core.D.bin_lt_next β e he _ (Finset.mem_filter.mp hj).2⟩
    have hle_c : ((core.bandCols β).card : ℝ) ≤
        ((Finset.univ.filter fun j : Fin inp.n_v => (bandBin inp.q (core.data.nPre (core.data.groupOf j)) : ℤ) < e).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle_c.trans (card_bin_lt_le inp.hq core.data he0)
  have hhe_le : (2 : ℝ) ^ (-(j_e : ℤ)) ≤ (bandM inp.q) ^ (1000 - e : ℝ) := by
    dsimp only [j_e]; rw [← bandMeshH_eq_dyadic]; exact min_le_right _ _
  have hM_pos : 0 < bandM inp.q := bandM_pos
  have hM_gt1 := bandM_gt_one inp.hq
  have hD_pos : 0 < bandD inp.q := by unfold bandD; positivity
  have hprod : ((core.bandCols β).card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) ≤ 4 * (bandM inp.q) ^ (1000 : ℝ) := by
    calc ((core.bandCols β).card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ))
        ≤ (4 * (bandM inp.q) ^ (e : ℝ)) * (bandM inp.q) ^ (1000 - e : ℝ) :=
          mul_le_mul hcard_le hhe_le hhe_pos.le (by positivity)
      _ = 4 * (bandM inp.q) ^ (1000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; ring
  have hD_big : 8 * (bandM inp.q) ^ (1080 : ℝ) ≤ (bandD inp.q) ^ (100 : ℝ) := by
    have hW := bandW_ge_10000 inp.hq
    have hHier := eq_hierarchy inp.hq
    have h8M : (8 : ℝ) ≤ bandM inp.q := by
      have h1 : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      exact h1.trans ((bandT_ge_two_pow_100 inp.hq).trans (by simpa using hHier.2.1 1 (by norm_num) (by norm_num)))
    have h1 : 8 * (bandM inp.q) ^ (1080 : ℝ) ≤ (bandM inp.q) ^ (1081 : ℝ) := by
      calc 8 * (bandM inp.q) ^ (1080 : ℝ) ≤ (bandM inp.q) ^ (1 : ℝ) * (bandM inp.q) ^ (1080 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h8M (by positivity)
        _ = (bandM inp.q) ^ (1081 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have h2 : (bandM inp.q) ^ (1081 : ℝ) ≤ bandD inp.q := by
      have hW_r : (1081 : ℝ) ≤ (bandW inp.q : ℝ) := by exact_mod_cast (by omega : 1081 ≤ bandW inp.q)
      exact (Real.rpow_le_rpow_of_exponent_le hM_gt1.le hW_r).trans (by simpa using hHier.2.2.1 1 (by norm_num) (by norm_num))
    have hD1 : 1 ≤ bandD inp.q := (by norm_num : (1 : ℝ) ≤ 8 * 1).trans
      ((mul_le_mul_of_nonneg_left (Real.one_le_rpow hM_gt1.le (by norm_num)) (by norm_num)).trans (h1.trans h2))
    exact (h1.trans h2).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)))
  calc ∑ j ∈ core.bandCols β, |(1 - θ) * bandProf hAsub q_in r j u_c + θ * bandProf hAsub q_in r j v_c - bandProf hAsub q_in r j x|
      ≤ ∑ _j ∈ core.bandCols β, 2 * (bandD inp.q) ^ (-100 : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (bandD inp.q) ^ (-100 : ℝ) * (((core.bandCols β).card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (bandD inp.q) ^ (-100 : ℝ) * (4 * (bandM inp.q) ^ (1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (8 * (bandM inp.q) ^ (1080 : ℝ)) * (bandD inp.q) ^ (-100 : ℝ) * (bandM inp.q) ^ (-80 : ℝ) := by
        have hM : (bandM inp.q) ^ (1080 : ℝ) * (bandM inp.q) ^ (-80 : ℝ) = (bandM inp.q) ^ (1000 : ℝ) := by
          rw [← Real.rpow_add hM_pos]; norm_num
        rw [← hM]; ring
    _ ≤ ((bandD inp.q) ^ (100 : ℝ)) * (bandD inp.q) ^ (-100 : ℝ) * (bandM inp.q) ^ (-80 : ℝ) := by gcongr
    _ = (bandM inp.q) ^ (-80 : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num

/-- `l2Norm (r.nodeCtrlTot x) ≤ (bandT inp.q) ^ 104` for all `r` and `x`. -/
lemma nodeCtrlTot_l2Norm_le {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (x : ℝ) :
    l2Norm (r.nodeCtrlTot x) ≤ (bandT inp.q) ^ (104 : ℝ) := by
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_gt1 := bandT_gt_one inp.hq
  have hq_big := q_ge_1000_of_large inp.hq
  have hcoord : ∀ b : Fin core.data.k, |r.nodeCtrlTot x b| ≤ 32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ) := fun b => by
    unfold NodeReply.nodeCtrlTot
    calc |∑ β : Fin core.D.numBands, _|
        ≤ ∑ β : Fin core.D.numBands,
            (|if hb : b ∈ bandSuppA core.D β then (bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x else 0| +
             |if hβ : 0 < β.1 then if hb : b ∈ bandSuppG core.D (prevBandIdx β) then (bandT inp.q) ^ (90 : ℕ) * hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β)) (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x else 0 else 0|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_add_le _ _)
      _ ≤ ∑ _β : Fin core.D.numBands, (4 * (bandT inp.q) ^ (90 : ℕ)) := Finset.sum_le_sum fun β _ => by
          have h1 : |if hb : b ∈ bandSuppA core.D β then (bandT inp.q) ^ (90 : ℕ) *
              hatCtrlScalar (core.bandEntryEffExp β) (fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) x else 0| ≤
              2 * (bandT inp.q) ^ (90 : ℕ) := by
            by_cases hb : b ∈ bandSuppA core.D β
            · rw [dite_eq_left hb, abs_mul, abs_of_pos (pow_pos hT_pos 90)]
              have := hatCtrlScalar_abs_le (j := core.bandEntryEffExp β)
                (c := fun m => ((r β).1 m ⟨b, hb⟩ : ℝ)) (B := 1) (fun m => abs_le.mpr (hAsub _ ((r β).1 m ⟨b, hb⟩).2)) x
              nlinarith only [this, pow_pos hT_pos 90]
            · rw [dite_eq_right hb, abs_zero]; positivity
          have h2 : |if hβ : 0 < β.1 then if hb : b ∈ bandSuppG core.D (prevBandIdx β) then (bandT inp.q) ^ (90 : ℕ) *
              hatCtrlScalar (core.bandBdryEffExp (prevBandIdx β)) (fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) x else 0 else 0| ≤
              2 * (bandT inp.q) ^ (90 : ℕ) := by
            by_cases hβ : 0 < β.1
            · rw [dite_eq_left hβ]
              by_cases hb : b ∈ bandSuppG core.D (prevBandIdx β)
              · rw [dite_eq_left hb, abs_mul, abs_of_pos (pow_pos hT_pos 90)]
                have := hatCtrlScalar_abs_le (j := core.bandBdryEffExp (prevBandIdx β))
                  (c := fun m => ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩ : ℝ)) (B := 1) (fun m => abs_le.mpr (hAsub _ ((r β).2.1 ⟨hβ⟩ m ⟨b, hb⟩).2)) x
                nlinarith only [this, pow_pos hT_pos 90]
              · rw [dite_eq_right hb, abs_zero]; positivity
            · rw [dite_eq_right hβ, abs_zero]; positivity
          linarith only [h1, h2]
      _ = (core.D.numBands : ℝ) * (4 * (bandT inp.q) ^ (90 : ℕ)) := by simp
      _ ≤ (8 * (inp.q : ℝ)) * (4 * (bandT inp.q) ^ (90 : ℕ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast core.numBands_le_eight_q) (by positivity)
      _ = 32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ) := by ring
  have hsq : l2NormSq (r.nodeCtrlTot x) ≤ ((bandT inp.q) ^ (104 : ℝ)) ^ 2 := by
    unfold l2NormSq
    have hcoeff : Real.sqrt (2 * (inp.q : ℝ)) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ)) ≤ (bandT inp.q) ^ (104 : ℝ) := by
      have hrt : Real.sqrt (2 * (inp.q : ℝ)) ≤ 2 * (inp.q : ℝ) := by
        have h1 : (1 : ℝ) ≤ 2 * (inp.q : ℝ) := by linarith only [hq_big]
        exact (Real.sqrt_le_sqrt (by nlinarith only [h1])).trans_eq (Real.sqrt_sq (by linarith only [h1]))
      have hq3 : 64 * (inp.q : ℝ) ^ (2 : ℕ) ≤ (bandT inp.q) ^ (14 : ℝ) := by
        have h1 : 64 * (inp.q : ℝ) ^ (2 : ℕ) ≤ (inp.q : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          have : 64 * (inp.q : ℝ) ^ (2 : ℕ) ≤ (inp.q : ℝ) * (inp.q : ℝ) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hq_big]) (sq_nonneg _)
          linarith only [this, show (inp.q : ℝ) * (inp.q : ℝ) ^ (2 : ℕ) = (inp.q : ℝ) ^ (3 : ℕ) by ring]
        exact h1.trans (((eq_hierarchy inp.hq).1 3 (by norm_num) (by norm_num)).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
      calc Real.sqrt (2 * (inp.q : ℝ)) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ))
          ≤ (2 * (inp.q : ℝ)) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ)) :=
            mul_le_mul_of_nonneg_right hrt (by positivity)
        _ = (64 * (inp.q : ℝ) ^ (2 : ℕ)) * (bandT inp.q) ^ (90 : ℝ) := by
            rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (bandT inp.q) ^ (14 : ℝ) * (bandT inp.q) ^ (90 : ℝ) := mul_le_mul_of_nonneg_right hq3 (by positivity)
        _ = (bandT inp.q) ^ (104 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    calc ∑ b : Fin core.data.k, (r.nodeCtrlTot x b) ^ 2
        ≤ ∑ _b : Fin core.data.k, (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ)) ^ 2 :=
          Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
      _ = (core.data.k : ℝ) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ)) ^ 2 := by simp
      _ ≤ (2 * (inp.q : ℝ)) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast core.hk_le) (sq_nonneg _)
      _ = (Real.sqrt (2 * (inp.q : ℝ)) * (32 * (inp.q : ℝ) * (bandT inp.q) ^ (90 : ℕ))) ^ 2 := by
          symm; rw [mul_pow, Real.sq_sqrt (by linarith only [hq_big] : (0 : ℝ) ≤ 2 * (inp.q : ℝ))]
      _ ≤ ((bandT inp.q) ^ (104 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hcoeff 2
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Whole-node implementation bounds (`hImpl_Z`, `hImpl_E0`, `hImpl_l1`) for `bandProf`! -/
theorem bandProf_impl_bounds {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    l2Norm (fun b : Fin core.data.k =>
      (∑ j : Fin inp.n_v, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j) -
        r.nodeCtrlTot x b) ≤ (bandM inp.q) ^ (-1000 : ℝ) ∧
    (∀ row : Fin inp.q,
      |∑ j : Fin inp.n_v, (bandProf hAsub q_in r j x - q_in.eval j x) *
        (core.data.E row j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q))| ≤ 1) ∧
    ∑ j : Fin inp.n_v, |bandProf hAsub q_in r j x - q_in.eval j x| ≤ (bandT inp.q) ^ (140 : ℝ) := by
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hT_gt1 := bandT_gt_one inp.hq
  have hM_pos : 0 < bandM inp.q := bandM_pos
  have hM_gt1 := bandM_gt_one inp.hq
  have hq_big := q_ge_1000_of_large inp.hq
  have hHier := eq_hierarchy inp.hq
  -- Sum over `Fin inp.n_v` splits by band `β`!
  have hsum_bands : ∀ {E' : Type} [AddCommGroup E'] (f : Fin inp.n_v → E'),
      ∑ j : Fin inp.n_v, f j = ∑ β : Fin core.D.numBands, ∑ j ∈ core.bandCols β, f j := fun f => by
    have h1 := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin inp.n_v))) (t := (Finset.univ : Finset (Fin core.D.numBands)))
      (g := fun j => core.D.bandOf (core.data.groupOf j)) (fun _ _ => Finset.mem_univ _) f).symm
    rw [h1]; refine Finset.sum_congr rfl fun β _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [core.mem_bandCols_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Helper: single-slot l2Norm bound `≤ 4 * q * T^{100}`
  have hslot_l2 : ∀ (u : Fin core.data.k → ℝ), (∀ b, |u b| ≤ 2 * (bandT inp.q) ^ (100 : ℝ)) →
      l2Norm u ≤ 4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ) := fun u hu => by
    have hsq : l2NormSq u ≤ (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) ^ 2 := by
      unfold l2NormSq
      calc ∑ b : Fin core.data.k, (u b) ^ 2
          ≤ ∑ _b : Fin core.data.k, (2 * (bandT inp.q) ^ (100 : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu b) 2
        _ = (core.data.k : ℝ) * (2 * (bandT inp.q) ^ (100 : ℝ)) ^ 2 := by simp
        _ ≤ (2 * (inp.q : ℝ)) * (2 * (bandT inp.q) ^ (100 : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast core.hk_le) (sq_nonneg _)
        _ ≤ (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) ^ 2 := by
            have hq2 : (2 : ℝ) * (inp.q : ℝ) ≤ 4 * (inp.q : ℝ) ^ 2 := by nlinarith only [hq_big]
            have h1 : (2 * (inp.q : ℝ)) * (4 * ((bandT inp.q) ^ (100 : ℝ)) ^ 2) ≤
                (4 * (inp.q : ℝ) ^ 2) * (4 * ((bandT inp.q) ^ (100 : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hq2 (by positivity)
            linarith only [h1,
              show (2 * (inp.q : ℝ)) * (2 * (bandT inp.q) ^ (100 : ℝ)) ^ 2 =
                (2 * (inp.q : ℝ)) * (4 * ((bandT inp.q) ^ (100 : ℝ)) ^ 2) by ring,
              show (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) ^ 2 =
                (4 * (inp.q : ℝ) ^ 2) * (4 * ((bandT inp.q) ^ (100 : ℝ)) ^ 2) by ring]
    unfold l2Norm; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  -- Per-band `Z` defect + `E0` defect + `ℓ¹` bound!
  let E0 : Fin inp.q → Fin inp.n_v → ℝ := fun row j =>
    core.data.E row j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
  let errZ_band : Fin core.D.numBands → Fin core.data.k → ℝ := fun β b =>
    (∑ j ∈ core.bandCols β, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j) -
      if core.data.blockOf b ∈ (core.D.bands β).groups then r.nodeCtrlTot x b else 0
  let errE_band : Fin core.D.numBands → Fin inp.q → ℝ := fun β row =>
    ∑ j ∈ core.bandCols β, (bandProf hAsub q_in r j x - q_in.eval j x) * E0 row j
  have hper_band : ∀ β : Fin core.D.numBands,
      l2Norm (errZ_band β) + l2Norm (errE_band β) ≤
        2 * (core.numActSlots : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) ∧
      ∑ j ∈ core.bandCols β, |bandProf hAsub q_in r j x - q_in.eval j x| ≤
        2 * (core.numActSlots : ℝ) * (core.data.m : ℝ) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ))) := fun β => by
    by_cases hL : (core.D.bands β).isLarge = true
    · let split := core.largeSplit β hL
      have hunion : split.inList 0 ∪ split.inList 1 = core.bandCols β := split.hunion
      let uSlot : Fin 2 → Fin core.numActSlots → Fin core.data.k → ℝ := fun ℓ α b =>
        hatCtrlScalar (core.largeCtrlJ β ℓ α) (fun m => r.largeCtrlC β hL ℓ α m b) x
      have hu_supp : ∀ ℓ α b, b ∉ split.availBlk ℓ → uSlot ℓ α b = 0 := fun ℓ α b hb => by
        have hfn : (fun m => r.largeCtrlC β hL ℓ α m b) = fun _ => 0 := by
          funext m; dsimp only [NodeReply.largeCtrlC]
          by_cases hj0 : core.largeCtrlJ β ℓ α = 0
          · rw [ite_eq_left hj0]
          rw [ite_eq_right hj0]
          by_cases h0 : ℓ = 0
          · rw [dite_eq_left h0]
            by_cases hlt : α.1 / 2 < core.D.numBands
            · rw [dite_eq_left hlt]
              by_cases heven : α.1 % 2 = 0
              · rw [dite_eq_left heven]
                by_cases hle : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 ≤ β.1
                · rw [dite_eq_left hle, dite_eq_right (fun h => hb (h0 ▸ h.1))]
                · rw [dite_eq_right hle]
              · rw [dite_eq_right heven]
                by_cases hlt2 : (⟨α.1 / 2, hlt⟩ : Fin core.D.numBands).1 + 1 < β.1
                · rw [dite_eq_left hlt2, dite_eq_right (fun h => hb (h0 ▸ h.1))]
                · rw [dite_eq_right hlt2]
            · rw [dite_eq_right hlt]
          · rw [dite_eq_right h0]
            have hℓ1 : ℓ = 1 := by fin_cases ℓ; exact absurd rfl h0; rfl
            by_cases h1 : α.1 = 0 ∧ 0 < β.1
            · rw [dite_eq_left h1, dite_eq_right (fun h => hb (hℓ1 ▸ h.1))]
            · rw [dite_eq_right h1]
        dsimp only [uSlot]; rw [hfn, hatCtrlScalar_zero_fn]
      have hu_l2 : ∀ ℓ α, l2Norm (uSlot ℓ α) ≤ 4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ) := fun ℓ α =>
        hslot_l2 (uSlot ℓ α) fun b => hatCtrlScalar_abs_le (fun m => largeCtrlC_bd hAsub r β hL ℓ α m b) x
      have hdiff_on : ∀ ℓ : Fin 2, ∀ j ∈ split.inList ℓ,
          bandProf hAsub q_in r j x - q_in.eval j x =
            ∑ α : Fin core.numActSlots, ∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b' := fun ℓ j hj => by
        have hjB : j ∈ core.bandCols β := by
          rw [← hunion]; fin_cases ℓ; exact Finset.mem_union_left _ hj; exact Finset.mem_union_right _ hj
        rw [bandProf_large_eq hAsub q_in r β hL hjB]
        rcases ℓ with ⟨v, hv⟩; interval_cases v
        · have hj0 : j ∈ split.inList 0 := hj
          change (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hL 0).eval j x
            else (largeBandQTilde hAsub q_in r β hL 1).eval j x) - q_in.eval j x =
            ∑ α : Fin core.numActSlots, ∑ b' : Fin core.data.k, split.R' 0 j b' * uSlot 0 α b'
          rw [ite_eq_left hj0, largeBandQTilde_eval hAsub q_in r β hL 0 j hx0 hx1, add_sub_cancel_left]
        · have hj1 : j ∈ split.inList 1 := hj
          change (if j ∈ split.inList 0 then (largeBandQTilde hAsub q_in r β hL 0).eval j x
            else (largeBandQTilde hAsub q_in r β hL 1).eval j x) - q_in.eval j x =
            ∑ α : Fin core.numActSlots, ∑ b' : Fin core.data.k, split.R' 1 j b' * uSlot 1 α b'
          rw [ite_eq_right (Finset.disjoint_right.mp split.hdisj hj1),
            largeBandQTilde_eval hAsub q_in r β hL 1 j hx0 hx1, add_sub_cancel_left]
      have herrZ_eq : errZ_band β = ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
          fun b : Fin core.data.k =>
            (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) -
              uSlot ℓ α b := by
        ext b
        simp only [Finset.sum_apply]
        dsimp only [errZ_band]
        rw [← hunion, Finset.sum_union split.hdisj]
        have hpart : ∀ ℓ : Fin 2,
            (∑ j ∈ split.inList ℓ, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j) =
            ∑ α : Fin core.numActSlots, ∑ j ∈ split.inList ℓ,
              core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b') := fun ℓ => by
          calc ∑ j ∈ split.inList ℓ, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j
              = ∑ j ∈ split.inList ℓ, (∑ α : Fin core.numActSlots,
                  core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) :=
                Finset.sum_congr rfl fun j hj => by
                  rw [hdiff_on ℓ j hj, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
            _ = _ := Finset.sum_comm
        rw [hpart 0, hpart 1, Fin.sum_univ_two, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hu_sum : (∑ α : Fin core.numActSlots, uSlot 0 α b) + ∑ α : Fin core.numActSlots, uSlot 1 α b =
            if core.data.blockOf b ∈ (core.D.bands β).groups then r.nodeCtrlTot x b else 0 := by
          by_cases hbc : core.data.blockOf b ∈ (core.D.bands β).groups
          · rw [ite_eq_left hbc, ← Fin.sum_univ_two (f := fun ℓ : Fin 2 => ∑ α : Fin core.numActSlots, uSlot ℓ α b)]
            exact largeCtrlC_sum_eq_nodeCtrlTot r β hL b hbc x
          · rw [ite_eq_right hbc]
            have h0 : ∀ ℓ α, uSlot ℓ α b = 0 := fun ℓ α => hu_supp ℓ α b (by rw [split.havail_eq ℓ]; simp [hbc])
            simp [h0]
        linarith only [hu_sum]
      have herrE_eq : errE_band β = ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
          fun row : Fin inp.q =>
            ∑ j ∈ split.inList ℓ, E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b') := by
        ext row; simp only [Finset.sum_apply]; dsimp only [errE_band]
        rw [← hunion, Finset.sum_union split.hdisj, Fin.sum_univ_two]
        have hpart : ∀ ℓ : Fin 2,
            (∑ j ∈ split.inList ℓ, (bandProf hAsub q_in r j x - q_in.eval j x) * E0 row j) =
            ∑ α : Fin core.numActSlots, ∑ j ∈ split.inList ℓ,
              E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b') := fun ℓ => by
          calc _ = ∑ j ∈ split.inList ℓ, ∑ α : Fin core.numActSlots,
                  E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b') :=
                Finset.sum_congr rfl fun j hj => by
                  rw [hdiff_on ℓ j hj, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
            _ = _ := Finset.sum_comm
        rw [hpart 0, hpart 1]
      refine ⟨?_, ?_⟩
      · rw [herrZ_eq, herrE_eq]
        have h1 : l2Norm (∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
              fun b : Fin core.data.k =>
                (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) - uSlot ℓ α b) ≤
            ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
              l2Norm (fun b : Fin core.data.k =>
                (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) - uSlot ℓ α b) :=
          (l2Norm_sum_le_vec (Finset.univ : Finset (Fin 2)) (fun ℓ => ∑ α : Fin core.numActSlots,
              fun b : Fin core.data.k =>
                (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) - uSlot ℓ α b)).trans
            (Finset.sum_le_sum fun ℓ _ => l2Norm_sum_le_vec (Finset.univ : Finset (Fin core.numActSlots)) (fun α =>
              fun b : Fin core.data.k =>
                (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) - uSlot ℓ α b))
        have h2 : l2Norm (∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
              fun row : Fin inp.q =>
                ∑ j ∈ split.inList ℓ, E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) ≤
            ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
              l2Norm (fun row : Fin inp.q =>
                ∑ j ∈ split.inList ℓ, E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')) :=
          (l2Norm_sum_le_vec (Finset.univ : Finset (Fin 2)) (fun ℓ => ∑ α : Fin core.numActSlots,
              fun row : Fin inp.q =>
                ∑ j ∈ split.inList ℓ, E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b'))).trans
            (Finset.sum_le_sum fun ℓ _ => l2Norm_sum_le_vec (Finset.univ : Finset (Fin core.numActSlots)) (fun α =>
              fun row : Fin inp.q =>
                ∑ j ∈ split.inList ℓ, E0 row j * (∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b')))
        calc l2Norm _ + l2Norm _
            ≤ (∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots, _) + (∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots, _) :=
              add_le_add h1 h2
          _ = ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
                (l2Norm (fun b => (∑ j ∈ split.inList ℓ, core.data.Z b j * (∑ b', split.R' ℓ j b' * uSlot ℓ α b')) - uSlot ℓ α b) +
                 l2Norm (fun row => ∑ j ∈ split.inList ℓ, E0 row j * (∑ b', split.R' ℓ j b' * uSlot ℓ α b'))) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ => (Finset.sum_add_distrib).symm
          _ ≤ ∑ ℓ : Fin 2, ∑ α : Fin core.numActSlots,
                (bandM inp.q) ^ (-1100 : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) :=
              Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun α _ =>
                (split.hImpl ℓ (uSlot ℓ α) (hu_supp ℓ α)).trans
                  (mul_le_mul_of_nonneg_left (hu_l2 ℓ α) (by positivity))
          _ = _ := by simp; ring
      · rw [← hunion, Finset.sum_union split.hdisj]
        have hL_l1 : ∀ ℓ : Fin 2,
            ∑ j ∈ split.inList ℓ, |bandProf hAsub q_in r j x - q_in.eval j x| ≤
              (core.numActSlots : ℝ) * (core.data.m : ℝ) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ))) := fun ℓ => by
          calc ∑ j ∈ split.inList ℓ, |bandProf hAsub q_in r j x - q_in.eval j x|
              ≤ ∑ j ∈ split.inList ℓ, ∑ α : Fin core.numActSlots,
                  |∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b'| :=
                Finset.sum_le_sum fun j hj => by rw [hdiff_on ℓ j hj]; exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ α : Fin core.numActSlots, ∑ j ∈ split.inList ℓ,
                  |∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b'| := Finset.sum_comm
            _ ≤ ∑ α : Fin core.numActSlots, ∑ g : Fin core.data.m,
                  2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) := Finset.sum_le_sum fun α _ => by
                let ug : Fin core.data.m → Fin core.data.k → ℝ := fun g b' =>
                  if core.data.blockOf b' = g then uSlot ℓ α b' else 0
                have hsplit_g : ∀ j ∈ split.inList ℓ,
                    |∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b'| ≤
                    ∑ g : Fin core.data.m, |∑ b' : Fin core.data.k, split.R' ℓ j b' * ug g b'| := fun j _ => by
                  have heq : ∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b' =
                      ∑ g : Fin core.data.m, ∑ b' : Fin core.data.k, split.R' ℓ j b' * ug g b' := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by
                      dsimp only [ug]; simp [mul_ite]
                  rw [heq]; exact Finset.abs_sum_le_sum_abs _ _
                calc ∑ j ∈ split.inList ℓ, |∑ b' : Fin core.data.k, split.R' ℓ j b' * uSlot ℓ α b'|
                    ≤ ∑ g : Fin core.data.m, ∑ j ∈ split.inList ℓ, |∑ b' : Fin core.data.k, split.R' ℓ j b' * ug g b'| := by
                      rw [Finset.sum_comm]; exact Finset.sum_le_sum hsplit_g
                  _ ≤ ∑ g : Fin core.data.m, 2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) :=
                      Finset.sum_le_sum fun g _ =>
                        (split.hR'_l1 ℓ g (ug g) (fun b' hb' => by simp [ug, hb'])).trans
                          (mul_le_mul_of_nonneg_left
                            ((show l2Norm (ug g) ≤ l2Norm (uSlot ℓ α) from
                              Real.sqrt_le_sqrt (Finset.sum_le_sum fun b' _ => by
                                dsimp only [ug]; split_ifs
                                · exact le_rfl
                                · simp; exact sq_nonneg _)).trans (hu_l2 ℓ α))
                            (by norm_num))
            _ = _ := by simp [mul_assoc]
        linarith only [hL_l1 0, hL_l1 1]
    · -- Small band: `ZR_id` & `ER_zero` give ZERO `Z` and `E0` defect!
      have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      let uSlot : Fin core.numActSlots → Fin core.data.k → ℝ := fun α b =>
        hatCtrlScalar (core.smallCtrlJ β α) (fun m => r.smallCtrlC β α m b) x
      have hu_l2 : ∀ α, l2Norm (uSlot α) ≤ 4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ) := fun α =>
        hslot_l2 (uSlot α) fun b => hatCtrlScalar_abs_le (fun m => smallCtrlC_bd hAsub r β α m b) x
      have hdiff_on : ∀ j ∈ core.bandCols β,
          bandProf hAsub q_in r j x - q_in.eval j x =
            ∑ b' : Fin core.data.k,
              if core.data.blockOf b' ∈ (core.D.bands β).groups then
                core.data.R j b' * r.nodeCtrlTot x b'
              else 0 := fun j hj => by
        rw [bandProf_small_eq hAsub q_in r β hSmall hj,
          smallBandQTilde_eval hAsub q_in r β j hx0 hx1, add_sub_cancel_left, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        unfold NodeCore.smallBandR; simp only [Matrix.of_apply]
        by_cases hbc : core.data.blockOf b' ∈ (core.D.bands β).groups
        · rw [ite_eq_left hbc, ite_eq_left ⟨hj, hbc⟩, ← Finset.mul_sum, smallCtrlC_sum_eq_nodeCtrlTot r β b' hbc x]
        · simp [hbc]
      have hZ0 : errZ_band β = 0 := by
        ext b; dsimp only [errZ_band, Pi.zero_apply]
        have hsum : ∑ j ∈ core.bandCols β, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j =
            ∑ b' : Fin core.data.k,
              (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
              (∑ j : Fin inp.n_v, core.data.Z b j * core.data.R j b') := by
          calc ∑ j ∈ core.bandCols β, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j
              = ∑ j ∈ core.bandCols β, ∑ b' : Fin core.data.k,
                  (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
                  (core.data.Z b j * core.data.R j b') :=
                Finset.sum_congr rfl fun j hj => by
                  rw [hdiff_on j hj, Finset.sum_mul]; refine Finset.sum_congr rfl fun b' _ => by
                    split_ifs <;> ring
            _ = ∑ b' : Fin core.data.k,
                  (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
                  (∑ j ∈ core.bandCols β, core.data.Z b j * core.data.R j b') := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => (Finset.mul_sum ..).symm
            _ = _ := Finset.sum_congr rfl fun b' _ => by
                by_cases hbc : core.data.blockOf b' ∈ (core.D.bands β).groups
                · rw [ite_eq_left hbc]; congr 1
                  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
                  have hne : core.data.blockOf b' ≠ core.data.groupOf j := fun heq =>
                    hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hbc⟩)
                  rw [core.data.R_block_diag j b' hne, mul_zero]
                · simp [hbc]
        rw [hsum]
        simp only [core.data.ZR_id b, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
      have hE0 : errE_band β = 0 := by
        ext row; dsimp only [errE_band, Pi.zero_apply]
        calc ∑ j ∈ core.bandCols β, (bandProf hAsub q_in r j x - q_in.eval j x) * E0 row j
            = ∑ b' : Fin core.data.k,
                (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
                ((∑ j : Fin inp.n_v, core.data.E row j * core.data.R j b') /
                  (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) := by
              calc _ = ∑ j ∈ core.bandCols β, ∑ b' : Fin core.data.k,
                    (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
                    (core.data.E row j * core.data.R j b' / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [hdiff_on j hj, Finset.sum_mul]; refine Finset.sum_congr rfl fun b' _ => by
                      dsimp only [E0]; split_ifs <;> ring
                _ = ∑ b' : Fin core.data.k,
                    (if core.data.blockOf b' ∈ (core.D.bands β).groups then r.nodeCtrlTot x b' else 0) *
                    ((∑ j ∈ core.bandCols β, core.data.E row j * core.data.R j b') /
                      (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)) := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by
                    rw [Finset.sum_div, ← Finset.mul_sum]
                _ = _ := Finset.sum_congr rfl fun b' _ => by
                  by_cases hbc : core.data.blockOf b' ∈ (core.D.bands β).groups
                  · rw [ite_eq_left hbc]; congr 2
                    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
                    have hne : core.data.blockOf b' ≠ core.data.groupOf j := fun heq =>
                      hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hbc⟩)
                    rw [core.data.R_block_diag j b' hne, mul_zero]
                  · simp [hbc]
          _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [core.data.ER_zero row b', zero_div, mul_zero]
      refine ⟨?_, ?_⟩
      · rw [hZ0, hE0, l2Norm_zero_vec, l2Norm_zero_vec, add_zero]; positivity
      · calc ∑ j ∈ core.bandCols β, |bandProf hAsub q_in r j x - q_in.eval j x|
            ≤ ∑ j ∈ core.bandCols β, ∑ α : Fin core.numActSlots,
                |∑ b' : Fin core.data.k, core.smallBandR β j b' * uSlot α b'| :=
              Finset.sum_le_sum fun j hj => by
                rw [bandProf_small_eq hAsub q_in r β hSmall hj,
                  smallBandQTilde_eval hAsub q_in r β j hx0 hx1, add_sub_cancel_left]
                exact Finset.abs_sum_le_sum_abs _ _
          _ = ∑ α : Fin core.numActSlots, ∑ j ∈ core.bandCols β,
                |∑ b' : Fin core.data.k, core.smallBandR β j b' * uSlot α b'| := Finset.sum_comm
          _ ≤ ∑ α : Fin core.numActSlots, ∑ g : Fin core.data.m,
                (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) := Finset.sum_le_sum fun α _ => by
              let ug : Fin core.data.m → Fin core.data.k → ℝ := fun g b' =>
                if core.data.blockOf b' = g ∧ core.data.blockOf b' ∈ (core.D.bands β).groups then uSlot α b' else 0
              calc ∑ j ∈ core.bandCols β, |∑ b' : Fin core.data.k, core.smallBandR β j b' * uSlot α b'|
                  ≤ ∑ g : Fin core.data.m, ∑ j ∈ core.bandCols β, |∑ b' : Fin core.data.k, core.data.R j b' * ug g b'| := by
                    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j hj => ?_
                    have heq : ∑ b' : Fin core.data.k, core.smallBandR β j b' * uSlot α b' =
                        ∑ g : Fin core.data.m, ∑ b' : Fin core.data.k, core.data.R j b' * ug g b' := by
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => by
                        unfold NodeCore.smallBandR; simp only [Matrix.of_apply, ug, hj, true_and]
                        by_cases hbc : core.data.blockOf b' ∈ (core.D.bands β).groups
                        · simp [hbc, mul_ite]
                        · simp [hbc]
                    rw [heq]; exact Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ g : Fin core.data.m, (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) :=
                    Finset.sum_le_sum fun g _ =>
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans
                        ((core.data.R_l1 g (ug g) (fun b' hb' => by simp [ug, hb'])).trans
                          ((show l2Norm (ug g) ≤ l2Norm (uSlot α) from
                            Real.sqrt_le_sqrt (Finset.sum_le_sum fun b' _ => by
                              dsimp only [ug]; split_ifs
                              · exact le_rfl
                              · simp; exact sq_nonneg _)).trans (hu_l2 α)))
          _ = (core.numActSlots : ℝ) * (core.data.m : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) := by
              simp [mul_assoc]
          _ ≤ 2 * (core.numActSlots : ℝ) * (core.data.m : ℝ) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ))) := by
              have hnn : 0 ≤ (core.numActSlots : ℝ) * (core.data.m : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)) := by positivity
              linarith only [hnn]
  -- Now sum `hper_band` over all `β : Fin core.D.numBands` (`≤ 8 * q`)!
  have hZ_sum_eq : (fun b : Fin core.data.k =>
      (∑ j : Fin inp.n_v, (bandProf hAsub q_in r j x - q_in.eval j x) * core.data.Z b j) - r.nodeCtrlTot x b) =
      ∑ β : Fin core.D.numBands, errZ_band β := by
    ext b; simp only [Finset.sum_apply]; dsimp only [errZ_band]
    rw [Finset.sum_sub_distrib, hsum_bands]
    congr 1
    let βb := core.D.bandOf (core.data.blockOf b)
    rw [Finset.sum_eq_single βb
      (fun β _ hne => by
        rw [ite_eq_right]; intro hm
        exact Finset.disjoint_left.mp (core.D.band_disj _ _ hne) hm (core.D.mem_bandOf _))
      (fun hm => (hm (Finset.mem_univ _)).elim), ite_eq_left (core.D.mem_bandOf _)]
  have hE_sum_eq : (fun row : Fin inp.q =>
      ∑ j : Fin inp.n_v, (bandProf hAsub q_in r j x - q_in.eval j x) * E0 row j) =
      ∑ β : Fin core.D.numBands, errE_band β := by
    ext row; simp only [Finset.sum_apply]; exact hsum_bands _
  -- Numeric bound: `(8 * q) * 2 * (64 * q) * 4 * q * T^{100} = 4096 * q^3 * T^{100} ≤ M^{100}`!
  have hnum_M : (core.D.numBands : ℝ) *
      (2 * (core.numActSlots : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ))) ≤
      (bandM inp.q) ^ (-1000 : ℝ) := by
    have hnb : (core.D.numBands : ℝ) ≤ 8 * (inp.q : ℝ) := by exact_mod_cast core.numBands_le_eight_q
    have hna : (core.numActSlots : ℝ) ≤ 64 * (inp.q : ℝ) := by exact_mod_cast core.two_numBands_le_64q
    have hq4T : 4096 * (inp.q : ℝ) ^ (3 : ℕ) ≤ (bandT inp.q) ^ (2 : ℝ) := by
      have h1 : 4096 * (inp.q : ℝ) ^ (3 : ℕ) ≤ (inp.q : ℝ) ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
        have h4 : (4096 : ℝ) ≤ (inp.q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
        have := mul_le_mul_of_nonneg_right h4 (pow_nonneg (by linarith only [hq_big] : (0 : ℝ) ≤ (inp.q : ℝ)) 3)
        linarith only [this, show (inp.q : ℝ) ^ (2 : ℕ) * (inp.q : ℝ) ^ (3 : ℕ) = (inp.q : ℝ) ^ (5 : ℕ) by ring]
      exact h1.trans ((hHier.1 5 (by norm_num) (by norm_num)).trans
        ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
    have hT102M : (bandT inp.q) ^ (102 : ℝ) ≤ (bandM inp.q) ^ (100 : ℝ) := by
      have h1 : (bandT inp.q) ^ (102 : ℝ) ≤ (bandM inp.q) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact hHier.2.1 102 (by norm_num) (by norm_num)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))
    calc (core.D.numBands : ℝ) * (2 * (core.numActSlots : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)))
        ≤ (8 * (inp.q : ℝ)) * (2 * (64 * (inp.q : ℝ)) * (bandM inp.q) ^ (-1100 : ℝ) * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ))) := by gcongr
      _ = (4096 * (inp.q : ℝ) ^ (3 : ℕ)) * (bandT inp.q) ^ (100 : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) := by ring
      _ ≤ (bandT inp.q) ^ (2 : ℝ) * (bandT inp.q) ^ (100 : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) := by gcongr
      _ = (bandT inp.q) ^ (102 : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      _ ≤ (bandM inp.q) ^ (100 : ℝ) * (bandM inp.q) ^ (-1100 : ℝ) := by gcongr
      _ = (bandM inp.q) ^ (-1000 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
  have hsum_ZE : l2Norm (∑ β : Fin core.D.numBands, errZ_band β) +
      l2Norm (∑ β : Fin core.D.numBands, errE_band β) ≤ (bandM inp.q) ^ (-1000 : ℝ) := by
    calc l2Norm _ + l2Norm _
        ≤ (∑ β : Fin core.D.numBands, l2Norm (errZ_band β)) + ∑ β : Fin core.D.numBands, l2Norm (errE_band β) :=
          add_le_add (l2Norm_sum_le_vec _ _) (l2Norm_sum_le_vec _ _)
      _ = ∑ β : Fin core.D.numBands, (l2Norm (errZ_band β) + l2Norm (errE_band β)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _β : Fin core.D.numBands, _ := Finset.sum_le_sum fun β _ => (hper_band β).1
      _ = _ := by simp
      _ ≤ (bandM inp.q) ^ (-1000 : ℝ) := hnum_M
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ_sum_eq]; linarith only [hsum_ZE, l2Norm_nonneg (∑ β : Fin core.D.numBands, errE_band β)]
  · intro row
    have hE_le : l2Norm (∑ β : Fin core.D.numBands, errE_band β) ≤ 1 := by
      have hMle1 : (bandM inp.q) ^ (-1000 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)).trans_eq (Real.rpow_zero _)
      linarith only [hsum_ZE, hMle1, l2Norm_nonneg (∑ β : Fin core.D.numBands, errZ_band β)]
    have hcoord : |(∑ β : Fin core.D.numBands, errE_band β) row| ≤ l2Norm (∑ β : Fin core.D.numBands, errE_band β) := by
      rw [← Real.sqrt_sq_eq_abs]; unfold l2Norm l2NormSq
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((∑ β : Fin core.D.numBands, errE_band β) i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ row))
    rw [← congrFun hE_sum_eq row] at hcoord
    exact hcoord.trans hE_le
  · rw [hsum_bands]
    have hnb : (core.D.numBands : ℝ) ≤ 8 * (inp.q : ℝ) := by exact_mod_cast core.numBands_le_eight_q
    have hna : (core.numActSlots : ℝ) ≤ 64 * (inp.q : ℝ) := by exact_mod_cast core.two_numBands_le_64q
    have hm : (core.data.m : ℝ) ≤ 8 * (inp.q : ℝ) := by
      have := core.data.m_le; have := core.hk_le; have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : core.data.m ≤ 8 * inp.q)
    have hq_T40 : 65536 * (inp.q : ℝ) ^ (4 : ℕ) ≤ (bandT inp.q) ^ (40 : ℝ) := by
      have h1 : 65536 * (inp.q : ℝ) ^ (4 : ℕ) ≤ (inp.q : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
        have h6 : (65536 : ℝ) ≤ (inp.q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
        have := mul_le_mul_of_nonneg_right h6 (pow_nonneg (by linarith only [hq_big] : (0 : ℝ) ≤ (inp.q : ℝ)) 4)
        linarith only [this, show (inp.q : ℝ) ^ (2 : ℕ) * (inp.q : ℝ) ^ (4 : ℕ) = (inp.q : ℝ) ^ (6 : ℕ) by ring]
      exact h1.trans ((hHier.1 6 (by norm_num) (by norm_num)).trans
        ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
    calc ∑ β : Fin core.D.numBands, ∑ j ∈ core.bandCols β, |bandProf hAsub q_in r j x - q_in.eval j x|
        ≤ ∑ _β : Fin core.D.numBands, (2 * (core.numActSlots : ℝ) * (core.data.m : ℝ) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)))) :=
          Finset.sum_le_sum fun β _ => (hper_band β).2
      _ = (core.D.numBands : ℝ) * (2 * (core.numActSlots : ℝ) * (core.data.m : ℝ) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)))) := by simp
      _ ≤ (8 * (inp.q : ℝ)) * (2 * (64 * (inp.q : ℝ)) * (8 * (inp.q : ℝ)) * (2 * (4 * (inp.q : ℝ) * (bandT inp.q) ^ (100 : ℝ)))) := by gcongr
      _ = (65536 * (inp.q : ℝ) ^ (4 : ℕ)) * (bandT inp.q) ^ (100 : ℝ) := by ring
      _ ≤ (bandT inp.q) ^ (40 : ℝ) * (bandT inp.q) ^ (100 : ℝ) := by gcongr
      _ = (bandT inp.q) ^ (140 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num

/-! ### Part 4: Deterministic Auxiliary Rows, Clip/Direct Extraction, and Band/Node Tables -/

/-- Pack normalized `data.Z`, `E0`, and parent `a_aux` rows for a direct small band or child node. -/
noncomputable def packBandAux {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (a_aux : ℕ+ → Fin inp.n_v → ℝ) (p : ℕ+) (j : Fin inp.n_v) : ℝ :=
  if h1 : p.1 = 1 then 1
  else if hZ : p.1 - 2 < core.data.k then
    core.data.Z ⟨p.1 - 2, hZ⟩ j / (4 * bandT inp.q * Real.sqrt (inp.q : ℝ))
  else if hE : p.1 - 2 - core.data.k < inp.q then
    core.data.E ⟨p.1 - 2 - core.data.k, hE⟩ j / (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q)
  else
    a_aux ⟨p.1 - 1 - core.data.k - inp.q, by have := p.2; omega⟩ j

lemma packBandAux_abs_le_one {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1) (p : ℕ+) (j : Fin inp.n_v) :
    |packBandAux core a_aux p j| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 0 < inp.q)
  have hT_pos : 0 < bandT inp.q := bandT_pos
  have hε_pos : 0 < bandEps inp.q := by unfold bandEps; positivity
  unfold packBandAux
  split_ifs with h1 hZ hE
  · norm_num
  · have hden : 0 < 4 * bandT inp.q * Real.sqrt (inp.q : ℝ) := by positivity
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : (core.data.Z ⟨p.1 - 2, hZ⟩ j) ^ 2 ≤ (4 * bandT inp.q * Real.sqrt (inp.q : ℝ)) ^ 2 := by
      have hfull := core.data.Z_full_norm j
      have hle : (core.data.Z ⟨p.1 - 2, hZ⟩ j) ^ 2 ≤ l2NormSq (fun a => core.data.Z a j) :=
        Finset.single_le_sum (f := fun a => (core.data.Z a j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact (hle.trans hfull).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hden.le) |> fun h => by rwa [Real.sqrt_sq_eq_abs] at h
  · have hden : 0 < 2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q := by positivity
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : (core.data.E ⟨p.1 - 2 - core.data.k, hE⟩ j) ^ 2 ≤ (2 * Real.sqrt (inp.q : ℝ) * bandEps inp.q) ^ 2 := by
      have hfull := core.data.E_norm j
      have hle : (core.data.E ⟨p.1 - 2 - core.data.k, hE⟩ j) ^ 2 ≤ l2NormSq (fun c => core.data.E c j) :=
        Finset.single_le_sum (f := fun c => (core.data.E c j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      exact (hle.trans hfull).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hden.le) |> fun h => by rwa [Real.sqrt_sq_eq_abs] at h
  · exact ha _ j

lemma packBandAux_one {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (a_aux : ℕ+ → Fin inp.n_v → ℝ) (j : Fin inp.n_v) :
    packBandAux core a_aux 1 j = 1 := by
  unfold packBandAux
  split_ifs with h1 <;> first | rfl | exact absurd PNat.one_coe h1

/-- Child auxiliary rows for a recursive child `core.childInput β = some cinp`. -/
noncomputable def childAux {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (a_aux : ℕ+ → Fin inp.n_v → ℝ)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card)
    (p : ℕ+) (u : Fin (core.mkChildInput β hSmall hBig hRet).n_v) : ℝ :=
  let S := core.smallSetup β hSmall hBig
  packBandAux core a_aux p (S.eBand ((S.retIdx.orderEmbOfFin rfl).toEmbedding u))

lemma childAux_abs_le_one {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card)
    (p : ℕ+) (u : Fin (core.mkChildInput β hSmall hBig hRet).n_v) :
    |childAux core a_aux β hSmall hBig hRet p u| ≤ 1 :=
  packBandAux_abs_le_one core ha p _

lemma childAux_one {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (a_aux : ℕ+ → Fin inp.n_v → ℝ)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card)
    (u : Fin (core.mkChildInput β hSmall hBig hRet).n_v) :
    childAux core a_aux β hSmall hBig hRet 1 u = 1 :=
  packBandAux_one core a_aux _

/-- Reusable band inclusion `vHat j ∈ H_a` for every `j ∈ bandCols β`. -/
lemma NodeCore.vHat_mem_bandHa {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) {j : Fin inp.n_v} (hj : j ∈ core.bandCols β) :
    core.vHat j ∈ augSubspace inp.K (coordSubspace (bandSuppA core.D β)) := by
  have hgrp := (Finset.mem_filter.mp hj).2
  rw [core.hvHat_eq]
  refine augJoin_mem_augSubspace.mpr ⟨?_, ?_⟩
  · have h := inp.K.neg_mem (core.hS_mod _ (inp.hcols_H j)); rwa [neg_sub] at h
  · intro a ha
    have hlt_cut : (bandBin inp.q (core.data.nPre (core.data.blockOf a)) : ℤ) < (core.D.bands β).winStart := by
      simp [bandSuppA, bandCutSupp] at ha; exact ha
    have hge_cut := core.D.bin_ge_start β _ hgrp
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

/-- Reusable norm bound `extStarNorm core.Ehat (core.vHat j) ≤ 2` for every `j`. -/
lemma NodeCore.vHat_norm_le_two {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) (j : Fin inp.n_v) :
    extStarNorm core.Ehat (core.vHat j) ≤ 2 := by
  have h1 := core.hvHat_norm j
  have h2 := inp.hRin_le
  have hq_big := q_ge_1000_of_large inp.hq
  have h3 : 3 / (inp.q : ℝ) ≤ 1 := (div_le_one (by linarith only [hq_big])).mpr (by linarith only [hq_big])
  linarith only [h1, h2, h3, show 2 / (inp.q : ℝ) + 1 / (inp.q : ℝ) = 3 / (inp.q : ℝ) by ring]

/-- Helper: marks of any `SteinitzNode d inp` without pattern-matching on `t`. -/
noncomputable def NodeReply.marksAny {A : Finset ℝ} {d : ℕ} {inp : NodeInput d} :
    ∀ {t : SteinitzNode d inp}, NodeReply A t → Fin inp.n_v → ℝ
  | .mk _ _, r => r.marks

/-- Helper: `liftedError` of any `SteinitzNode d inp` without pattern-matching on `t`. -/
noncomputable def SteinitzNode.liftedErrorAny {d : ℕ} {inp : NodeInput d} :
    SteinitzNode d inp → (Fin inp.n_v → ℝ) → Fin inp.m → ℝ
  | .mk core _, a => core.liftedError a

/-- Helper: `core.childInput β = some (core.mkChildInput β hSmall hBig hRet)`. -/
lemma NodeCore.childInput_eq_some {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) :
    core.childInput β = some (core.mkChildInput β hSmall hBig hRet) := by
  unfold NodeCore.childInput
  rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_left hRet]

/-- Clipped marks `tF` for a recursive small band (purely deterministic from `q_in, a_aux, r`). -/
noncomputable def smallClipTF {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)) :
    Fin inp.n_v → ℝ :=
  let S := core.smallSetup β hSmall hBig
  Classical.choose (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
    S.eBand S.heBand_img S.childData0 (smallBandQTilde hAsub q_in r β)
    (core.isSlowBand β) a_aux ha).2.2

/-- Child incoming profile package `qPrime` for a recursive small band (purely deterministic). -/
noncomputable def smallClipQPrime {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)) :
    ProfilePackage (core.smallSetup β hSmall hBig).retIdx.card
      ((bandD (∑ i ∈ (core.D.bands β).groups, core.data.r i)) ^ (-100 : ℝ)) := by
  let S := core.smallSetup β hSmall hBig
  have hret := S.hret_eq
  exact cast (congrArg (fun F : Finset (Fin (core.bandCols β).card) =>
    ProfilePackage F.card ((bandD (∑ i ∈ (core.D.bands β).groups, core.data.r i)) ^ (-100 : ℝ))) hret)
    (Classical.choose (Classical.choose_spec
      (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
        S.eBand S.heBand_img S.childData0 (smallBandQTilde hAsub q_in r β)
        (core.isSlowBand β) a_aux ha).2.2))

/-- Clipped column set `F` of a recursive small band `β`. -/
noncomputable def smallClipSet {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)) : Finset (Fin inp.n_v) :=
  let S := core.smallSetup β hSmall hBig
  (Finset.univ \ S.retIdx).image S.eBand

/-- Restricted profile package for a direct small band `β`. -/
noncomputable def directBandQ {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) :
    ProfilePackage (core.bandCols β).card ((10 : ℝ) ^ (-9 : ℤ)) :=
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  let P := (smallBandQTilde hAsub q_in r β).restrict eB
  { z := P.z, γ := P.γ, m_l := P.m_l, c_l := P.c_l,
    hz := P.hz, hγ0 := P.hγ0, hγ1 := P.hγ1, hm_ge := P.hm_ge, hc_nn := P.hc_nn,
    hγ_bound := P.hγ_bound, hc_sum := P.hc_sum,
    hc_le := P.hc_le.trans (by
      have hM_ge : (10 : ℝ) ^ (9 : ℕ) ≤ (bandM inp.q) ^ (200 : ℝ) := by
        have h1 : (10 : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
        have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ bandM inp.q :=
          (bandT_ge_two_pow_100 inp.hq).trans (by simpa using (eq_hierarchy inp.hq).2.1 1 (by norm_num) (by norm_num))
        exact h1.trans (h2.trans ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (bandM_gt_one inp.hq).le (by norm_num))))
      rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        Real.rpow_neg bandM_pos.le]
      exact inv_anti₀ (by positivity) hM_ge) }

lemma directBandQ_eval {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (u : Fin (core.bandCols β).card) (x : ℝ) :
    (directBandQ hAsub q_in r β).eval u x =
      (smallBandQTilde hAsub q_in r β).eval (((core.bandCols β).orderEmbOfFin rfl).toEmbedding u) x :=
  rfl

/-- Deterministic `direct_band_assign` marks for a direct small band `β`. -/
noncomputable def directBandMarks {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) : Fin (core.bandCols β).card → ℝ :=
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  Classical.choose (direct_band_assign (core.bandCols_card_pos β) core.Ehat
    (K := augSubspace inp.K (coordSubspace (bandSuppE core.D β)))
    (H := augSubspace inp.K (coordSubspace (bandSuppA core.D β)))
    (augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1)))
    (fun u => core.vHat (eB u))
    (fun u => core.vHat_mem_bandHa β (Finset.orderEmbOfFin_mem (core.bandCols β) rfl u))
    (fun u => core.vHat_norm_le_two (eB u))
    (directBandQ hAsub q_in r β)
    (fun u => core.isSlowBand β (eB u))
    (fun p u => packBandAux core a_aux p (eB u))
    (fun p u => packBandAux_abs_le_one core ha p (eB u)))

/-- Deterministic `direct_band_assign` quotient error lift `w` for a direct small band `β`. -/
noncomputable def directBandLift {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) : ℝ → Fin (inp.m + core.data.k) → ℝ :=
  let eB : Fin (core.bandCols β).card ↪ Fin inp.n_v := ((core.bandCols β).orderEmbOfFin rfl).toEmbedding
  Classical.choose (Classical.choose_spec (direct_band_assign (core.bandCols_card_pos β) core.Ehat
    (K := augSubspace inp.K (coordSubspace (bandSuppE core.D β)))
    (H := augSubspace inp.K (coordSubspace (bandSuppA core.D β)))
    (augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1)))
    (fun u => core.vHat (eB u))
    (fun u => core.vHat_mem_bandHa β (Finset.orderEmbOfFin_mem (core.bandCols β) rfl u))
    (fun u => core.vHat_norm_le_two (eB u))
    (directBandQ hAsub q_in r β)
    (fun u => core.isSlowBand β (eB u))
    (fun p u => packBandAux core a_aux p (eB u))
    (fun p u => packBandAux_abs_le_one core ha p (eB u))))

/-- Preliminary marks `prelimMarks` on band `β` (defined on all `Fin inp.n_v`, used on `bandCols β`). -/
noncomputable def prelimMarks {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (j : Fin inp.n_v) : ℝ := by
  classical
  exact
    if hj : j ∈ core.bandCols β then
      if hL : (core.D.bands β).isLarge = true then
        have hNone : core.childInput β = none := by
          unfold NodeCore.childInput; rw [dite_eq_right (by rw [hL]; decide)]
        (r.largePrelimOf β hNone hL ⟨j, hj⟩ : ℝ)
      else
        have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
        if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
          let S := core.smallSetup β hSmall hBig
          if hRet : 1 ≤ S.retIdx.card then
            have hSome : core.childInput β = some (core.mkChildInput β hSmall hBig hRet) :=
              core.childInput_eq_some β hSmall hBig hRet
            let eRet : Fin S.retIdx.card ↪ Fin (core.bandCols β).card := (S.retIdx.orderEmbOfFin rfl).toEmbedding
            if hu : ∃ u : Fin S.retIdx.card, S.eBand (eRet u) = j then
              NodeReply.marksAny (r.childOf β hSome) hu.choose
            else
              smallClipTF hAsub q_in ha r β hSmall hBig j
          else
            smallClipTF hAsub q_in ha r β hSmall hBig j
        else
          directBandMarks hAsub q_in ha r β (((core.bandCols β).orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else 0

/-- Preliminary coefficient error `η^0_β(x) : Fin core.data.k → ℝ`. -/
noncomputable def bandEta0 {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) (b : Fin core.data.k) : ℝ :=
  ∑ j ∈ core.bandCols β,
    ((if prelimMarks hAsub q_in ha r β j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) *
      core.data.Z b j

/-- Final coefficient error `η_β(x) : Fin core.data.k → ℝ`. -/
noncomputable def bandEta {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) (b : Fin core.data.k) : ℝ :=
  ∑ j ∈ core.bandCols β,
    ((if r.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x) * core.data.Z b j

/-- Local band exit interpolation scale `I_a^+`: `.dyadic (bandMeshExpH q e)` for nonfinal `β`, `.zero` for final `β`. -/
def NodeCore.bandLocalExitScale {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : DyadicScale :=
  match (core.D.bands β).nextStart with
  | some e => .dyadic (bandMeshExpH inp.q e)
  | none => .zero

lemma NodeCore.h_star_coarser_localExit {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) :
    inp.h_star.coarser (core.bandLocalExitScale β) = core.bandExitScale β := by
  unfold NodeCore.bandLocalExitScale NodeCore.bandExitScale
  cases (core.D.bands β).nextStart with
  | some e => rfl
  | none => cases inp.h_star <;> rfl

/-- Term `w_β(x)` in `eq:child` (`(0, η^0_β) = w_β + u_β^0 + y_β`). -/
noncomputable def bandTermW {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) : Fin (inp.m + core.data.k) → ℝ := by
  classical
  exact
    if hL : (core.D.bands β).isLarge = true then
      augJoin 0 (bandEta0 hAsub q_in ha r β x)
    else
      have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
        let S := core.smallSetup β hSmall hBig
        if hRet : 1 ≤ S.retIdx.card then
          have hSome : core.childInput β = some (core.mkChildInput β hSmall hBig hRet) :=
            core.childInput_eq_some β hSmall hBig hRet
          let ch := children β (core.mkChildInput β hSmall hBig hRet) hSome
          let rch := r.childOf β hSome
          let qP := smallClipQPrime hAsub q_in ha r β hSmall hBig
          ch.liftedErrorAny (fun u => (if NodeReply.marksAny rch u ≤ x then (1 : ℝ) else 0) - qP.eval u x)
        else 0
      else
        directBandLift hAsub q_in ha r β x

/-- Clipping term `u_β^0(x)` in `eq:child` (`0` on large/direct bands; `∑_{j ∈ F} cClip x j • vHat j` on recursive small bands). -/
noncomputable def bandU0 {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) : Fin (inp.m + core.data.k) → ℝ := by
  classical
  exact
    if hL : (core.D.bands β).isLarge = true then 0
    else
      have hSmall : (core.D.bands β).isLarge = false := Bool.eq_false_iff.mpr hL
      if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
        if hx : 0 ≤ x ∧ x ≤ 1 then
          let S := core.smallSetup β hSmall hBig
          let hspec := Classical.choose_spec (Classical.choose_spec
            (small_band_clip inp.hq S.hr_large S.hr_lt core.data core.D β (core.bandCols β) rfl rfl
              S.eBand S.heBand_img S.childData0 (smallBandQTilde hAsub q_in r β)
              (core.isSlowBand β) a_aux ha).2.2)
          let cClip := Classical.choose (hspec.2.2.2.2.2 x hx.1 hx.2)
          ∑ j ∈ smallClipSet core β hSmall hBig, cClip j • core.vHat j
        else 0
      else 0

/-- Remainder term `y_β(x) := (0, η^0_β(x)) - w_β(x) - u_β^0(x)` in `eq:child`. -/
noncomputable def bandY {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) : Fin (inp.m + core.data.k) → ℝ :=
  augJoin 0 (bandEta0 hAsub q_in ha r β x) - bandTermW hAsub q_in ha r β x - bandU0 hAsub q_in ha r β x

/-- Interpolation difference `R_β(x) := η_β(x) - I_β^+(η^0_β)(x)` in `eq:difference`. -/
noncomputable def bandR {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children))
    (β : Fin core.D.numBands) (x : ℝ) : Fin core.data.k → ℝ :=
  bandEta hAsub q_in r β x - hatInterp (core.bandLocalExitScale β) (bandEta0 hAsub q_in ha r β) x

/-- Node residual `d_v(x)` in `eq:nodeidentity`. -/
noncomputable def nodeDv {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    (r : NodeReply A (.mk core children)) (x : ℝ) : Fin inp.m → ℝ :=
  core.residual
    (fun j => (if r.marks j ≤ x then (1 : ℝ) else 0) - q_in.eval j x)
    (fun j => (if r.marks j ≤ x then (1 : ℝ) else 0) - bandProf hAsub q_in r j x)
    (r.nodeCtrlTot x)

/-- Total recursive remainder vector `nodeRemVec q_in a_aux r x : Fin d → ℝ` across subtree `t`:
collects `d_v`, `u_β^0`, `y_β`, `R_β`, and terminal `w_β` (expanding child `w_β` recursively). -/
noncomputable def nodeRemVec {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ} :
    ∀ {inp : NodeInput d} {t : SteinitzNode d inp},
      ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)) →
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} → (∀ p j, |a_aux p j| ≤ 1) →
      NodeReply A t → ℝ → Fin d → ℝ
  | inp, .mk core children, q_in, _a_aux, ha, r, x => by
      classical
      exact
        inp.E.V.mulVec (hatInterp inp.h_star (nodeDv hAsub q_in r) x) +
        ∑ β : Fin core.D.numBands,
          (core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandU0 hAsub q_in ha r β) x) +
           core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandY hAsub q_in ha r β) x) +
           core.Ehat.V.mulVec (hatInterp inp.h_star (fun s => augJoin 0 (bandR hAsub q_in ha r β s)) x) +
           if hSmall : (core.D.bands β).isLarge = false then
             if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
               if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
                 have hSome : core.childInput β = some (core.mkChildInput β hSmall hBig hRet) :=
                   core.childInput_eq_some β hSmall hBig hRet
                 nodeRemVec hAsub (t := children β (core.mkChildInput β hSmall hBig hRet) hSome)
                   (smallClipQPrime hAsub q_in ha r β hSmall hBig)
                   (childAux_abs_le_one core ha β hSmall hBig hRet)
                   (r.childOf β hSome) x
               else
                 core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x)
             else
               core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x)
           else
             core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x))

/-- Per-band remainder contribution inside `nodeRemVec`. -/
noncomputable def nodeRemBand {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ}
    {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children)) (β : Fin core.D.numBands) (x : ℝ) : Fin d → ℝ := by
  classical
  exact
    core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandU0 hAsub q_in ha r β) x) +
    core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandY hAsub q_in ha r β) x) +
    core.Ehat.V.mulVec (hatInterp inp.h_star (fun s => augJoin 0 (bandR hAsub q_in ha r β s)) x) +
    if hSmall : (core.D.bands β).isLarge = false then
      if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
        if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
          have hSome : core.childInput β = some (core.mkChildInput β hSmall hBig hRet) :=
            core.childInput_eq_some β hSmall hBig hRet
          nodeRemVec hAsub (t := children β (core.mkChildInput β hSmall hBig hRet) hSome)
            (smallClipQPrime hAsub q_in ha r β hSmall hBig)
            (childAux_abs_le_one core ha β hSmall hBig hRet)
            (r.childOf β hSome) x
        else
          core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x)
      else
        core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x)
    else
      core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x)

lemma nodeRemVec_eq_add_sum_nodeRemBand {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    {d : ℕ} {inp : NodeInput d} {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
    {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
    (r : NodeReply A (.mk core children)) (x : ℝ) :
    nodeRemVec hAsub q_in ha r x =
      inp.E.V.mulVec (hatInterp inp.h_star (nodeDv hAsub q_in r) x) +
        ∑ β : Fin core.D.numBands, nodeRemBand hAsub q_in ha r β x := rfl

/-! ### Part 5: Exact Recursive `tree_node_identity` and Root Table Identity -/

lemma hatInterp_nodeCtrlTot {A : Finset ℝ} {d : ℕ} {inp : NodeInput d}
    {core : NodeCore d inp}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    (r : NodeReply A (.mk core children)) (x : ℝ) :
    hatInterp inp.h_star (fun s => core.outputMap (r.nodeCtrlTot s)) x =
      core.outputMap (r.nodeCtrlTot x) := by
  rw [hatInterp_linear_map]
  congr 1
  have hpi : ∀ (s : DyadicScale) (f : ℝ → Fin core.data.k → ℝ) (b : Fin core.data.k),
      hatInterp s f x b = hatInterp s (fun t => f t b) x := fun s f b => by
    cases s with
    | zero => rfl
    | dyadic j => simp [hatInterp, hatInterpDyadic, Finset.sum_apply, smul_eq_mul]
  ext b
  rw [hpi]
  unfold NodeReply.nodeCtrlTot
  rw [hatInterp_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hatInterp_add]
  congr 1
  · by_cases hb : b ∈ bandSuppA core.D β
    · rw [dite_eq_left hb]
      simp_rw [dite_eq_left hb]
      rw [hatInterp_smul_real]
      exact congrArg _ (hatInterp_hatCtrlScalar inp.h_star (core.bandEntryRawExp β) _ x)
    · rw [dite_eq_right hb]
      simp_rw [dite_eq_right hb]
      exact hatInterp_zero_fn _ _
  · by_cases hβ : 0 < β.1
    · rw [dite_eq_left hβ]
      simp_rw [dite_eq_left hβ]
      by_cases hb : b ∈ bandSuppG core.D (prevBandIdx β)
      · rw [dite_eq_left hb]
        simp_rw [dite_eq_left hb]
        rw [hatInterp_smul_real]
        exact congrArg _ (hatInterp_hatCtrlScalar inp.h_star (core.bandBdryRawExp (prevBandIdx β)) _ x)
      · rw [dite_eq_right hb]
        simp_rw [dite_eq_right hb]
        exact hatInterp_zero_fn _ _
    · rw [dite_eq_right hβ]
      simp_rw [dite_eq_right hβ]
      exact hatInterp_zero_fn _ _

/-- **Exact recursive `eq:nodeidentity` expansion (`tree_node_identity`, Section 12.1–12.2)**:
for EVERY subtree `t : SteinitzNode d inp`, EVERY `q_in`, `a_aux`, `r : NodeReply A t`, and EVERY `x : ℝ`:
`E.V *ᵥ I_{h_*}(D_v)(x) = treeActionVec r x + nodeRemVec q_in a_aux r x`! -/
theorem tree_node_identity {A : Finset ℝ} (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1) {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp)
      (q_in : ProfilePackage inp.n_v ((bandD inp.q) ^ (-100 : ℝ)))
      {a_aux : ℕ+ → Fin inp.n_v → ℝ} (ha : ∀ p j, |a_aux p j| ≤ 1)
      (r : NodeReply A t) (x : ℝ),
      inp.E.V.mulVec (hatInterp inp.h_star
        (fun s => t.liftedErrorAny (fun j => (if NodeReply.marksAny r j ≤ s then (1 : ℝ) else 0) - q_in.eval j s)) x) =
      NodeReply.treeActionVec r x + nodeRemVec hAsub q_in ha r x
  | inp, .mk core children, q_in, a_aux, ha, r, x => by
      classical
      -- First apply `NodeCore.node_identity` pointwise at every `s : ℝ`!
      have hpt : ∀ s : ℝ,
          core.liftedError (fun j => (if r.marks j ≤ s then (1 : ℝ) else 0) - q_in.eval j s) =
          core.outputMap (r.nodeCtrlTot s) + nodeDv hAsub q_in r s +
            ∑ β : Fin core.D.numBands,
              augPhi core.S core.Ymat
                (hatInterp (core.bandLocalExitScale β)
                    (fun t => bandTermW hAsub q_in ha r β t + bandU0 hAsub q_in ha r β t + bandY hAsub q_in ha r β t) s +
                  augJoin 0 (bandR hAsub q_in ha r β s)) := fun s => by
        have hchild : ∀ β t,
            augJoin (0 : Fin inp.m → ℝ) (bandEta0 hAsub q_in ha r β t) =
              bandTermW hAsub q_in ha r β t + bandU0 hAsub q_in ha r β t + bandY hAsub q_in ha r β t :=
          fun β t => by unfold bandY; abel
        have hni := core.node_identity
          (fun j => (if r.marks j ≤ s then (1 : ℝ) else 0) - q_in.eval j s)
          (fun j => (if r.marks j ≤ s then (1 : ℝ) else 0) - bandProf hAsub q_in r j s)
          (r.nodeCtrlTot s) core.bandLocalExitScale (bandEta0 hAsub q_in ha r)
          (bandTermW hAsub q_in ha r) (bandU0 hAsub q_in ha r) (bandY hAsub q_in ha r) hchild s
        have hbe : ∀ β, core.bandError (fun j => (if r.marks j ≤ s then (1 : ℝ) else 0) - bandProf hAsub q_in r j s) β =
            bandEta hAsub q_in r β s := fun β => by
          ext b; simp only [NodeCore.bandError, bandEta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NodeCore.bandCols]
        simpa only [nodeDv, bandR, hbe] using hni
      change inp.E.V.mulVec (hatInterp inp.h_star
        (fun s => core.liftedError (fun j => (if r.marks j ≤ s then (1 : ℝ) else 0) - q_in.eval j s)) x) = _
      simp_rw [hpt]
      rw [hatInterp_add, hatInterp_add, hatInterp_nodeCtrlTot, hatInterp_sum,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sum]
      -- Simplify each band term using `hatInterp_linear_map`, `core.output_preserved`, `eq_hats`, and IH!
      have hband_eq : ∀ β : Fin core.D.numBands,
          inp.E.V.mulVec (hatInterp inp.h_star (fun s => augPhi core.S core.Ymat
            (hatInterp (core.bandLocalExitScale β)
                (fun t => bandTermW hAsub q_in ha r β t + bandU0 hAsub q_in ha r β t + bandY hAsub q_in ha r β t) s +
              augJoin 0 (bandR hAsub q_in ha r β s))) x) =
          OptCase.elim
            (fun cinp h rc => NodeReply.treeActionVec (t := children β cinp h) rc x)
            (fun _ _ => 0) (r β).2.2.1 +
          nodeRemBand hAsub q_in ha r β x := fun β => by
        rw [hatInterp_linear_map (augPhi core.S core.Ymat), ← core.output_preserved,
          hatInterp_add, eq_hats, core.h_star_coarser_localExit,
          hatInterp_add, hatInterp_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
        dsimp only [nodeRemBand]
        by_cases hSmall : (core.D.bands β).isLarge = false
        · by_cases hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i)
          · by_cases hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card
            · have hSome : core.childInput β = some (core.mkChildInput β hSmall hBig hRet) :=
                core.childInput_eq_some β hSmall hBig hRet
              rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_left hRet]
              rw [OptCase.elim_eq_getSome _ _ hSome (r β).2.2.1]
              change _ = NodeReply.treeActionVec (r.childOf β hSome) x + _
              -- Apply IH directly to `children β (core.mkChildInput β hSmall hBig hRet) hSome`!
              have hch_eq : core.Ehat.V.mulVec (hatInterp (core.bandExitScale β) (bandTermW hAsub q_in ha r β) x) =
                  NodeReply.treeActionVec (r.childOf β hSome) x +
                  nodeRemVec hAsub (t := children β (core.mkChildInput β hSmall hBig hRet) hSome)
                    (smallClipQPrime hAsub q_in ha r β hSmall hBig)
                    (childAux_abs_le_one core ha β hSmall hBig hRet)
                    (r.childOf β hSome) x := by
                have hw : bandTermW hAsub q_in ha r β = fun s =>
                    (children β (core.mkChildInput β hSmall hBig hRet) hSome).liftedErrorAny
                      (fun u => (if NodeReply.marksAny (r.childOf β hSome) u ≤ s then (1 : ℝ) else 0) -
                        (smallClipQPrime hAsub q_in ha r β hSmall hBig).eval u s) := by
                  funext s
                  have hnotL : (core.D.bands β).isLarge ≠ true := by rw [hSmall]; decide
                  dsimp only [bandTermW]
                  rw [dite_eq_right hnotL, dite_eq_left hBig]
                  exact dite_eq_left hRet
                rw [hw]
                exact tree_node_identity hAsub
                  (children β (core.mkChildInput β hSmall hBig hRet) hSome)
                  (smallClipQPrime hAsub q_in ha r β hSmall hBig)
                  (childAux_abs_le_one core ha β hSmall hBig hRet)
                  (r.childOf β hSome) x
              rw [hch_eq]; abel
            · have hNone : core.childInput β = none := by
                unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet]
              rw [dite_eq_left hSmall, dite_eq_left hBig, dite_eq_right hRet,
                OptCase.elim_eq_getNone _ _ hNone (r β).2.2.1, zero_add]; abel
          · have hNone : core.childInput β = none := by
              unfold NodeCore.childInput; rw [dite_eq_left hSmall, dite_eq_right hBig]
            rw [dite_eq_left hSmall, dite_eq_right hBig,
              OptCase.elim_eq_getNone _ _ hNone (r β).2.2.1, zero_add]; abel
        · have hNone : core.childInput β = none := by
            unfold NodeCore.childInput; rw [dite_eq_right hSmall]
          rw [dite_eq_right hSmall,
            OptCase.elim_eq_getNone _ _ hNone (r β).2.2.1, zero_add]; abel
      simp_rw [hband_eq]
      rw [Finset.sum_add_distrib, nodeRemVec_eq_add_sum_nodeRemBand]
      conv_rhs => unfold NodeReply.treeActionVec
      abel

/-- At the root (`inp = rootNodeInput`, `q_in = uniform`, `a_aux = 1`), for any `r` with `r.validMarks`
and `a` matching `r`'s stored actions, `g.table v (a, r, u, i, sgn)` equals
`sign sgn * nodeRemVec q_unif a_root r (treeTime r u) i` at EVERY `u = some j` (and `= 0` at `u = none`)! -/
theorem root_table_eq_nodeRemVec {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d)
    {core : NodeCore d (rootNodeInput hd hn v hv)}
    {children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
      core.childInput β = some cinp → SteinitzNode d cinp}
    {A : Finset ℝ} (hA : A.Nonempty) (hAsub : ∀ a ∈ A, a ∈ Set.Icc (-1 : ℝ) 1)
    (g : Feedback.Rule d n (treeControls (core := core) (children := children) A hA).Slots
      (NodeReply A (.mk core children)) A)
    (ht : g.t = NodeReply.ruleMarks)
    (hw : g.w = (treeControls (core := core) (children := children) A hA).coeff)
    (r : NodeReply A (.mk core children))
    (hvalid : r.validMarks)
    (a : (treeControls (core := core) (children := children) A hA).Slots → ↥A)
    (hmatch : ∀ (s : CtrlSite (.mk core children)) (m : Fin (2 ^ s.exp)) (k : ↥s.cell.supp),
      a ⟨⟨s, NodeReply.mask hA 0 (s.stamp 0) r, m⟩, k⟩ = CtrlSite.readAct r s m k)
    (u : Option (Fin n)) (i : Fin d) (sgn : Bool) :
    let q_unif : ProfilePackage (rootNodeInput hd hn v hv).n_v ((bandD (rootNodeInput hd hn v hv).q) ^ (-100 : ℝ)) :=
      ProfilePackage.uniform n (Real.rpow_nonneg (by unfold bandD; positivity) _)
    let ha_root : ∀ (_p : ℕ+) (_j : Fin (rootNodeInput hd hn v hv).n_v), |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
    g.table v (a, r, u, i, sgn) =
      match u with
      | none => 0
      | some j => Feedback.Rule.sign sgn *
          nodeRemVec hAsub (t := .mk core children) q_unif (a_aux := fun _ _ => 1) ha_root r (r.marks j) i := by
  intro q_unif ha_root
  unfold Feedback.Rule.table
  have hact := treeControls_action_sub_zero hA g hw r a hmatch u i
  cases u with
  | none =>
      dsimp only
      have h0 : g.err v r none i = 0 := rfl
      rw [h0]; ring
  | some j =>
      dsimp only
      have herr : g.err v r (some j) i = trackingVec v r.marks (r.marks j) i := by
        unfold Feedback.Rule.err
        rw [ht, NodeReply.ruleMarks_eq_marks hvalid]
      have htime : @treeTime _ _ (rootNodeInput hd hn v hv) core children r (some j) = r.marks j := by
        unfold treeTime; rw [NodeReply.ruleMarks_eq_marks hvalid]
      have hid := tree_node_identity hAsub (.mk core children) q_unif (a_aux := fun _ _ => 1) ha_root r (r.marks j)
      have hqeval : ∀ j' s, q_unif.eval j' s = s := fun j' s => ProfilePackage.uniform_eval n _ j' s
      have hlhs : (rootNodeInput hd hn v hv).E.V.mulVec
          (hatInterp (rootNodeInput hd hn v hv).h_star
            (fun s => (SteinitzNode.mk core children).liftedErrorAny
              (fun j' => (if NodeReply.marksAny r j' ≤ s then (1 : ℝ) else 0) - q_unif.eval j' s))
            (r.marks j)) = trackingVec v r.marks (r.marks j) := by
        have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).mulVec
            (core.liftedError (fun j' : Fin n => (if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - q_unif.eval j' (r.marks j))) =
            core.liftedError (fun j' : Fin n => (if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - q_unif.eval j' (r.marks j)) :=
          Matrix.one_mulVec _
        have h2 : core.liftedError (fun j' : Fin n => (if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - q_unif.eval j' (r.marks j)) =
            trackingVec v r.marks (r.marks j) := by
          have hfn : (fun j' : Fin n => (if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - q_unif.eval j' (r.marks j)) =
              (fun j' : Fin n => (if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - r.marks j) :=
            funext fun j' => congrArg ((if r.marks j' ≤ r.marks j then (1 : ℝ) else 0) - ·) (hqeval j' (r.marks j))
          exact (congrArg core.liftedError hfn).trans (core.root_error hd hn v hv r.marks (r.marks j))
        exact h1.trans h2
      rw [hlhs] at hid
      have hi := congrFun hid i
      simp only [Pi.add_apply] at hi
      have hact' : g.action r (some j) i (fun k => (a k : ℝ)) - g.action r none i (fun k => (a k : ℝ)) =
          r.treeActionVec (r.marks j) i :=
        hact.trans (congrArg (fun x => r.treeActionVec x i) htime)
      rw [herr]
      have hsub : trackingVec v r.marks (r.marks j) i -
          g.action r (some j) i (fun k => (a k : ℝ)) +
          g.action r none i (fun k => (a k : ℝ)) =
          nodeRemVec hAsub (t := .mk core children) q_unif (a_aux := fun _ _ => 1) ha_root r (r.marks j) i := by
        linarith only [hact', hi]
      rw [hsub]

end SharpSteinitz
