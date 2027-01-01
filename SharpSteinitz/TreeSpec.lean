module

public import SharpSteinitz.LargeBand
public import SharpSteinitz.SmallBand
public import SharpSteinitz.SummingTests

@[expose] public section

/-!
# Section 12.1 & 13.1 (`TreeSpec`): Suffix-Restricted Extraction, Cut-Subspace Projections, and the Deterministic Pre-Game Subdivision Tree

Formalizes the deterministic pre-game infrastructure of Sections 12.1 and 13.1:
1. **Part 1 (`TwoClassExtraction.restrictSuffix`)**: Zero-copy suffix restriction of a
   `TwoClassExtraction` after deleting a monotone prefix of groups (`small_band_clip`), preserving
   every algebraic, norm, operator, group-count (`m' ≤ 3 k' + 2` via `no_adj_zero`), and
   determinant-rank invariant verbatim with unchanged `nPre`!
2. **Part 2 (Cut-based suffix subspaces & `eq:suffix` / `eq:projection` / `eq:return`)**:
   `bandCutSupp`, `bandCutSubspace`, `bandProjNorm`, exact quotient `finrank` identities,
   `eq_suffix_band` (`dualNormK_aug_suffix` with `bandAugWPen q`), `eq_projection_rep`,
   `eq_projection_single`, and `rootExtSpace d` (`V = 1, Λ = 0`).
3. **Part 3 (Deterministic pre-game tree `SteinitzNode d`)**:
   `NodeInput d`, `NodeCore d inp`, `SteinitzNode d inp`, `buildSteinitzNode` (strong induction on
   `q`), and `buildRootNode` (from unit-cube vectors in `ℝ^d` at `IsLargeBandDim d`).
4. **Part 4 (`SteinitzNode.toSubdivTree` & `toSubdivTree_valid`)**:
   Connects every `SteinitzNode d` directly to `Bands.lean`'s `SubdivTree`, `subdivTree_leafRankSum_le`,
   `eq_classes`, and `eq_classes_budget`!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Zero-Copy Suffix Restriction of `TwoClassExtraction` & Helper Lemmas -/

lemma twoClass_k_le_two_q {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass) :
    data.k ≤ 2 * q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have := q_pos_of_largeBandDim hq; exact_mod_cast (by omega : 0 < q)
  have h1 := eq_ranktree hq data.rank_bound
  have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
  have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
    have hle : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
    have hnn : (0 : ℝ) ≤ (bandL q : ℝ)⁻¹ := inv_nonneg.mpr (by linarith only [hL1])
    nlinarith only [hle, hnn]
  exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))

/-- Operator norm bound `l2Norm (Ymat.mulVec z) ≤ 2 * q * l2Norm z` for any `TwoClassExtraction`
with `data.k ≤ 2 * q` and `∀ j, l2NormSq (X j) ≤ q`. -/
lemma twoClass_Ymat_op_le {q n : ℕ} {ε T P : ℝ}
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (hX : ∀ j : Fin n, l2NormSq (X j) ≤ (q : ℝ))
    (data : TwoClassExtraction q n ε T P X colClass) (hk_le : data.k ≤ 2 * q) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin n, X l c * data.R l a
    ∀ z : Fin data.k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (q : ℝ) * l2Norm z := by
  intro Ymat z
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hcol : ∀ a : Fin data.k, l2NormSq (fun c => Ymat c a) ≤ (q : ℝ) := fun a => by
    have hR1 : ∑ l : Fin n, |data.R l a| ≤ 1 := by
      let u : Fin data.k → ℝ := Pi.single a 1
      have hu_supp : ∀ b, data.blockOf b ≠ data.blockOf a → u b = 0 := fun b hne =>
        Pi.single_eq_of_ne (fun h => hne (congrArg data.blockOf h)) 1
      have h1 := data.R_l1 (data.blockOf a) u hu_supp
      have hlhs : ∑ l : Fin n, |∑ b : Fin data.k, data.R l b * u b| = ∑ l : Fin n, |data.R l a| :=
        Finset.sum_congr rfl fun l _ => by
          congr 1
          rw [Finset.sum_eq_single a (fun b _ hne => by simp [u, Pi.single_eq_of_ne hne])
            (fun ha => (ha (Finset.mem_univ a)).elim)]
          simp [u]
      have hu_norm : l2Norm u = 1 := by
        unfold l2Norm l2NormSq u
        rw [Finset.sum_eq_single a (fun b _ hne => by simp [Pi.single_eq_of_ne hne])
          (fun ha => (ha (Finset.mem_univ a)).elim)]
        simp
      rw [hlhs, hu_norm] at h1; exact h1
    have hsum_R1_nn : 0 ≤ ∑ l : Fin n, |data.R l a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- Cauchy-Schwarz: `(∑_l |R l a| * (X l c))^2 ≤ (∑_l |R l a|) * (∑_l |R l a| * (X l c)^2)`!
    unfold l2NormSq Ymat
    simp only [Matrix.of_apply]
    have hcs_c : ∀ c : Fin q, (∑ l : Fin n, X l c * data.R l a) ^ 2 ≤
        (∑ l : Fin n, |data.R l a|) * ∑ l : Fin n, |data.R l a| * (X l c) ^ 2 := fun c => by
      have h1 : |∑ l : Fin n, X l c * data.R l a| ≤
          ∑ l : Fin n, Real.sqrt |data.R l a| * (Real.sqrt |data.R l a| * |X l c|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
          rw [abs_mul, mul_comm, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)])
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun l => Real.sqrt |data.R l a|) (fun l => Real.sqrt |data.R l a| * |X l c|)
      have h4 : ∑ l : Fin n, (Real.sqrt |data.R l a|) ^ 2 = ∑ l : Fin n, |data.R l a| :=
        Finset.sum_congr rfl fun l _ => Real.sq_sqrt (abs_nonneg _)
      have h5 : ∑ l : Fin n, (Real.sqrt |data.R l a| * |X l c|) ^ 2 = ∑ l : Fin n, |data.R l a| * (X l c) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [h4, h5] at h3
      exact h2.trans h3
    calc ∑ c : Fin q, (∑ l : Fin n, X l c * data.R l a) ^ 2
        ≤ ∑ c : Fin q, (∑ l : Fin n, |data.R l a|) * ∑ l : Fin n, |data.R l a| * (X l c) ^ 2 :=
          Finset.sum_le_sum fun c _ => hcs_c c
      _ = (∑ l : Fin n, |data.R l a|) * ∑ l : Fin n, |data.R l a| * l2NormSq (X l) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]; rfl
      _ ≤ (∑ l : Fin n, |data.R l a|) * ∑ l : Fin n, |data.R l a| * (q : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hX l) (abs_nonneg _)) hsum_R1_nn
      _ = (∑ l : Fin n, |data.R l a|) ^ 2 * (q : ℝ) := by rw [← Finset.sum_mul]; ring
      _ ≤ 1 ^ 2 * (q : ℝ) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum_R1_nn hR1 2) hq_nn
      _ = (q : ℝ) := by ring
  have hsq : l2NormSq (Ymat.mulVec z) ≤ (2 * (q : ℝ) * l2Norm z) ^ 2 := by
    unfold l2NormSq
    calc ∑ c : Fin q, (Ymat.mulVec z c) ^ 2
        = ∑ c : Fin q, (∑ a : Fin data.k, Ymat c a * z a) ^ 2 := rfl
      _ ≤ ∑ c : Fin q, (∑ a : Fin data.k, (Ymat c a) ^ 2) * (∑ a : Fin data.k, (z a) ^ 2) :=
          Finset.sum_le_sum fun c _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ a : Fin data.k, l2NormSq (fun c => Ymat c a)) * l2NormSq z := by
          rw [← Finset.sum_mul, Finset.sum_comm]; rfl
      _ ≤ (∑ _a : Fin data.k, (q : ℝ)) * l2NormSq z :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => hcol a) (l2NormSq_nonneg z)
      _ = (data.k : ℝ) * (q : ℝ) * l2NormSq z := by simp [mul_assoc]
      _ ≤ (2 * (q : ℝ)) * (q : ℝ) * l2NormSq z := by
          have hkR : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkR hq_nn) (l2NormSq_nonneg z)
      _ ≤ (2 * (q : ℝ) * l2Norm z) ^ 2 := by
          rw [mul_pow, mul_pow, l2Norm_sq]
          have hqsq : 0 ≤ (q : ℝ) ^ 2 * l2NormSq z := mul_nonneg (sq_nonneg _) (l2NormSq_nonneg z)
          nlinarith only [hqsq]
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (l2Norm_nonneg z)))

/-- Elementary count bound from `no_adj_zero` with 2 classes: `m' ≤ 3 * ∑ r + 2`. -/
lemma card_le_three_sum_add_two {m' : ℕ} (grpClass : Fin m' → Fin 2) (r : Fin m' → ℕ)
    (hno_adj : ∀ i₁ i₂ : Fin m', i₁ < i₂ → grpClass i₁ = grpClass i₂ → r i₁ = 0 → r i₂ = 0 →
      ∃ t : Fin m', i₁ < t ∧ t < i₂ ∧ 0 < r t) :
    m' ≤ 3 * (∑ i : Fin m', r i) + 2 := by
  classical
  let posSet : Finset (Fin m') := Finset.univ.filter fun i => 0 < r i
  let zeroSet : Finset (Fin m') := Finset.univ.filter fun i => r i = 0
  have hpos_le : posSet.card ≤ ∑ i : Fin m', r i := by
    calc posSet.card = ∑ _i ∈ posSet, 1 := by simp
      _ ≤ ∑ i ∈ posSet, r i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m', r i := Finset.sum_le_sum_of_subset (Finset.subset_univ posSet)
  let nextP : Fin m' → Option {p : Fin m' // p ∈ posSet} := fun i =>
    if h : (posSet.filter fun p => i < p).Nonempty then
      let p := (posSet.filter fun p => i < p).min' h
      some ⟨p, (Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩
    else none
  let tag : Fin m' → Option {p : Fin m' // p ∈ posSet} × Fin 2 := fun i => (nextP i, grpClass i)
  have htag_inj : Set.InjOn tag (zeroSet : Set (Fin m')) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    have hr1 : r i₁ = 0 := (Finset.mem_filter.mp hi₁).2
    have hr2 : r i₂ = 0 := (Finset.mem_filter.mp hi₂).2
    have hnp : nextP i₁ = nextP i₂ := congrArg Prod.fst hEq
    have hcl : grpClass i₁ = grpClass i₂ := congrArg Prod.snd hEq
    have hno : ∀ a b : Fin m', r a = 0 → r b = 0 → a < b → nextP a = nextP b → grpClass a = grpClass b → False :=
      fun a b hra hrb hab hnp_eq hcl_eq => by
        obtain ⟨t, hat, htb, hrt⟩ := hno_adj a b hab hcl_eq hra hrb
        have ht_pos : t ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hrt⟩
        have ht_mem : t ∈ posSet.filter fun p => a < p := Finset.mem_filter.mpr ⟨ht_pos, hat⟩
        have hne_a : (posSet.filter fun p => a < p).Nonempty := ⟨t, ht_mem⟩
        have hmin_le : (posSet.filter fun p => a < p).min' hne_a ≤ t := Finset.min'_le _ t ht_mem
        have hne_b : (posSet.filter fun p => b < p).Nonempty := by
          by_contra hemp; dsimp only [nextP] at hnp_eq
          rw [dite_eq_left hne_a, dite_eq_right hemp] at hnp_eq; exact absurd hnp_eq (by simp)
        dsimp only [nextP] at hnp_eq
        rw [dite_eq_left hne_a, dite_eq_left hne_b] at hnp_eq
        have hmin_eq : (posSet.filter fun p => a < p).min' hne_a = (posSet.filter fun p => b < p).min' hne_b :=
          congrArg Subtype.val (Option.some.inj hnp_eq)
        have hb_lt : b < (posSet.filter fun p => b < p).min' hne_b :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hne_b)).2
        rw [← hmin_eq] at hb_lt
        exact not_lt.mpr (hmin_le.trans htb.le) hb_lt
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact (hno i₁ i₂ hr1 hr2 hlt hnp hcl).elim
    · rfl
    · exact (hno i₂ i₁ hr2 hr1 hgt hnp.symm hcl.symm).elim
  have hzero_le : zeroSet.card ≤ 2 * (posSet.card + 1) := by
    calc zeroSet.card = (zeroSet.image tag).card := (Finset.card_image_of_injOn htag_inj).symm
      _ ≤ (Finset.univ : Finset (Option {p : Fin m' // p ∈ posSet} × Fin 2)).card := Finset.card_le_univ _
      _ = 2 * (posSet.card + 1) := by simp [Fintype.card_prod, Fintype.card_option, Fintype.card_coe]; ring
  have hall : (Finset.univ : Finset (Fin m')).card ≤ posSet.card + zeroSet.card := by
    have hsub : (Finset.univ : Finset (Fin m')) ⊆ posSet ∪ zeroSet := fun i _ => by
      by_cases h0 : r i = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hall
  omega

/-- Monotonicity of the rank bound `(1 + T^2)^k ≤ (1 + k q T^2 / ε^2)^q` downward to any `k' ≤ k`! -/
lemma rank_bound_downward {q k k' : ℕ} (hq : 1 ≤ q) (hk' : k' ≤ k)
    {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hdet : (1 + T ^ 2) ^ k ≤ (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q) :
    (1 + T ^ 2) ^ k' ≤ (1 + (k' : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q := by
  have hT2_pos : 0 < 1 + T ^ 2 := by positivity
  set A : ℝ := (q : ℝ) * T ^ 2 / ε ^ 2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  have hA_ge_T2 : T ^ 2 ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ (sq_pos_of_pos hε0)]
    have h1 : T ^ 2 * ε ^ 2 ≤ T ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2_le1 (sq_nonneg T)
    have h2 : T ^ 2 ≤ (q : ℝ) * T ^ 2 := le_mul_of_one_le_left (sq_nonneg T) hq1
    linarith only [h1, h2]
  have hA_pos : 0 < A := by nlinarith only [hT, hA_ge_T2]
  by_cases hsmall : k' ≤ q
  · by_cases hk0 : k' = 0
    · subst hk0; simp
    · have hk1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hbase : 1 + T ^ 2 ≤ 1 + (k' : ℝ) * A := by nlinarith only [hk1, hA_ge_T2]
      have hrew : (k' : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2 = (k' : ℝ) * A := by dsimp only [A]; ring
      rw [hrew]
      calc (1 + T ^ 2) ^ k' ≤ (1 + (k' : ℝ) * A) ^ k' := pow_le_pow_left₀ hT2_pos.le hbase k'
        _ ≤ (1 + (k' : ℝ) * A) ^ q := pow_le_pow_right₀ (by nlinarith only [hk1, hA_pos]) hsmall
  · push Not at hsmall
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
    have hrew_k : (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2 = (k : ℝ) * A := by dsimp only [A]; ring
    have hrew_k' : (k' : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2 = (k' : ℝ) * A := by dsimp only [A]; ring
    rw [hrew_k] at hdet; rw [hrew_k']
    have h1_pos : 0 < 1 + (k' : ℝ) * A := by positivity
    -- Show `((1 + k A) / (1 + k' A))^q ≤ (1 + T^2)^(k - k')`!
    have hrat : (1 + (k : ℝ) * A) / (1 + (k' : ℝ) * A) ≤ (k : ℝ) / (k' : ℝ) := by
      rw [div_le_div_iff₀ h1_pos hk'_pos]
      have hkle : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      nlinarith only [hkle]
    have hexp_step : (k : ℝ) / (k' : ℝ) ≤ Real.exp (((k - k' : ℕ) : ℝ) / (k' : ℝ)) := by
      have hsub : (k : ℝ) / (k' : ℝ) = 1 + ((k - k' : ℕ) : ℝ) / (k' : ℝ) := by
        rw [Nat.cast_sub hk']; field_simp [hk'_pos.ne']; ring
      rw [hsub]; linarith only [Real.add_one_le_exp (((k - k' : ℕ) : ℝ) / (k' : ℝ))]
    have hpow_q : ((1 + (k : ℝ) * A) / (1 + (k' : ℝ) * A)) ^ q ≤ (1 + T ^ 2) ^ (k - k') := by
      have h1 : ((1 + (k : ℝ) * A) / (1 + (k' : ℝ) * A)) ^ q ≤ (Real.exp (((k - k' : ℕ) : ℝ) / (k' : ℝ))) ^ q :=
        pow_le_pow_left₀ (by positivity) (hrat.trans hexp_step) q
      rw [← Real.exp_nat_mul] at h1
      have hq_le_k' : (q : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hsmall.le
      have hmul_le : (q : ℝ) * (((k - k' : ℕ) : ℝ) / (k' : ℝ)) ≤ ((k - k' : ℕ) : ℝ) := by
        have h1' : (q : ℝ) / (k' : ℝ) ≤ 1 := (div_le_one hk'_pos).mpr hq_le_k'
        have hrew : (q : ℝ) * (((k - k' : ℕ) : ℝ) / (k' : ℝ)) = ((q : ℝ) / (k' : ℝ)) * ((k - k' : ℕ) : ℝ) := by ring
        rw [hrew]; exact (mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg _)).trans_eq (one_mul _)
      have he_le : Real.exp 1 ≤ 1 + T ^ 2 := by
        have he3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        nlinarith only [he3, hT]
      have h2 : Real.exp (((k - k' : ℕ) : ℝ)) ≤ (1 + T ^ 2) ^ (k - k') := by
        have h3 : Real.exp (((k - k' : ℕ) : ℝ)) = (Real.exp 1) ^ (k - k') := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h3]; exact pow_le_pow_left₀ (Real.exp_pos 1).le he_le (k - k')
      exact h1.trans ((Real.exp_le_exp.mpr hmul_le).trans h2)
    rw [div_pow, div_le_iff₀ (pow_pos h1_pos q)] at hpow_q
    have hsplit : (1 + T ^ 2) ^ k = (1 + T ^ 2) ^ k' * (1 + T ^ 2) ^ (k - k') := by
      rw [← pow_add, Nat.add_sub_of_le hk']
    rw [hsplit] at hdet
    have hpos_d : 0 < (1 + T ^ 2) ^ (k - k') := pow_pos hT2_pos _
    nlinarith only [hdet, hpow_q, hpos_d]

/-- **Zero-copy suffix restriction of `TwoClassExtraction` (`Section 11.1`, `main.tex` L2606)**:
restricting `data` to the retained columns `retIdx = {j | i_cut ≤ (data.groupOf j).1}` preserves
EVERY field of `TwoClassExtraction` identically with UNCHANGED `nPre`! -/
noncomputable def TwoClassExtraction.restrictSuffix {q n : ℕ} (hq : 1 ≤ q)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n ε T P X colClass)
    (i_cut : ℕ) (hi_cut : i_cut ≤ data.m) :
    let retIdx : Finset (Fin n) := Finset.univ.filter fun j => i_cut ≤ (data.groupOf j).1
    let eRet : Fin retIdx.card ↪ Fin n := (retIdx.orderEmbOfFin rfl).toEmbedding
    TwoClassExtraction q retIdx.card ε T P (fun u => X (eRet u)) (fun u => colClass (eRet u)) := by
  classical
  intro retIdx eRet
  let m' : ℕ := data.m - i_cut
  let liftG : Fin m' → Fin data.m := fun i' => ⟨i'.1 + i_cut, by have := i'.2; omega⟩
  have heRet_mem : ∀ u : Fin retIdx.card, eRet u ∈ retIdx := fun u => Finset.orderEmbOfFin_mem retIdx rfl u
  have heRet_ge : ∀ u : Fin retIdx.card, i_cut ≤ (data.groupOf (eRet u)).1 := fun u =>
    (Finset.mem_filter.mp (heRet_mem u)).2
  let toRet : ∀ j : Fin n, j ∈ retIdx → Fin retIdx.card := fun j hj =>
    (retIdx.orderIsoOfFin rfl).symm ⟨j, hj⟩
  have heRet_toRet : ∀ j hj, eRet (toRet j hj) = j := fun j hj => by
    change ((retIdx.orderIsoOfFin rfl) ((retIdx.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
    exact congrArg Subtype.val ((retIdx.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
  have htoRet_eRet : ∀ u : Fin retIdx.card, toRet (eRet u) (heRet_mem u) = u := fun u =>
    eRet.injective (heRet_toRet (eRet u) (heRet_mem u))
  let groupOf' : Fin retIdx.card → Fin m' := fun u =>
    ⟨(data.groupOf (eRet u)).1 - i_cut, by have := (data.groupOf (eRet u)).2; have := heRet_ge u; omega⟩
  have hliftG_groupOf' : ∀ u : Fin retIdx.card, liftG (groupOf' u) = data.groupOf (eRet u) := fun u =>
    Fin.ext (by dsimp only [liftG, groupOf']; have := heRet_ge u; omega)
  let keptBlk : Finset (Fin data.k) := Finset.univ.filter fun a => i_cut ≤ (data.blockOf a).1
  let k' : ℕ := keptBlk.card
  let eBlk : Fin k' ↪ Fin data.k := (keptBlk.orderEmbOfFin rfl).toEmbedding
  have heBlk_mem : ∀ a' : Fin k', eBlk a' ∈ keptBlk := fun a' => Finset.orderEmbOfFin_mem keptBlk rfl a'
  have heBlk_ge : ∀ a' : Fin k', i_cut ≤ (data.blockOf (eBlk a')).1 := fun a' =>
    (Finset.mem_filter.mp (heBlk_mem a')).2
  let toBlk : ∀ a : Fin data.k, a ∈ keptBlk → Fin k' := fun a ha =>
    (keptBlk.orderIsoOfFin rfl).symm ⟨a, ha⟩
  have heBlk_toBlk : ∀ a ha, eBlk (toBlk a ha) = a := fun a ha => by
    change ((keptBlk.orderIsoOfFin rfl) ((keptBlk.orderIsoOfFin rfl).symm ⟨a, ha⟩) : Fin data.k) = a
    exact congrArg Subtype.val ((keptBlk.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)
  have htoBlk_eBlk : ∀ a' : Fin k', toBlk (eBlk a') (heBlk_mem a') = a' := fun a' =>
    eBlk.injective (heBlk_toBlk (eBlk a') (heBlk_mem a'))
  let blockOf' : Fin k' → Fin m' := fun a' =>
    ⟨(data.blockOf (eBlk a')).1 - i_cut, by have := (data.blockOf (eBlk a')).2; have := heBlk_ge a'; omega⟩
  have hliftG_blockOf' : ∀ a' : Fin k', liftG (blockOf' a') = data.blockOf (eBlk a') := fun a' =>
    Fin.ext (by dsimp only [liftG, blockOf']; have := heBlk_ge a'; omega)
  have hgrpCard_eq' : ∀ i' : Fin m', data.grpCard (liftG i') =
      (Finset.univ.filter fun u : Fin retIdx.card => groupOf' u = i').card := fun i' => by
    rw [data.grpCard_eq (liftG i')]
    refine Finset.card_bij (fun j hj => toRet j (by
        have h := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        rw [h]; dsimp only [liftG]; omega)) ?_ ?_ ?_
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hjr : j ∈ retIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h]; dsimp only [liftG]; omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [groupOf']; rw [heRet_toRet j hjr, h]; dsimp only [liftG]; omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : j₁ ∈ retIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by rw [(Finset.mem_filter.mp hj₁).2]; dsimp only [liftG]; omega⟩
      have h2 : j₂ ∈ retIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, by rw [(Finset.mem_filter.mp hj₂).2]; dsimp only [liftG]; omega⟩
      have := congrArg eRet hEq; rwa [heRet_toRet j₁ h1, heRet_toRet j₂ h2] at this
    · intro u hu
      have h := (Finset.mem_filter.mp hu).2
      refine ⟨eRet u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoRet_eRet u⟩
      rw [← hliftG_groupOf' u, h]
  have hblockCard' : ∀ i' : Fin m',
      (Finset.univ.filter fun a' : Fin k' => blockOf' a' = i').card = data.r (liftG i') := fun i' => by
    rw [← data.blockCard (liftG i')]
    refine Finset.card_bij (fun a' _ => eBlk a') ?_ (fun _ _ _ _ h => eBlk.injective h) ?_
    · intro a' ha'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hliftG_blockOf' a', (Finset.mem_filter.mp ha').2]
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      have hak : a ∈ keptBlk := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by rw [h]; dsimp only [liftG]; omega⟩
      refine ⟨toBlk a hak, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, heBlk_toBlk a hak⟩
      dsimp only [blockOf']; rw [heBlk_toBlk a hak, h]; dsimp only [liftG]; omega
  have hk'_eq : k' = ∑ i' : Fin m', data.r (liftG i') := by
    calc k' = (Finset.univ : Finset (Fin k')).card := (Fintype.card_fin k').symm
      _ = ∑ i' : Fin m', (Finset.univ.filter fun a' : Fin k' => blockOf' a' = i').card :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = ∑ i' : Fin m', data.r (liftG i') := Finset.sum_congr rfl fun i' _ => hblockCard' i'
  have hno_adj' : ∀ i₁ i₂ : Fin m', i₁ < i₂ → data.grpClass (liftG i₁) = data.grpClass (liftG i₂) →
      data.r (liftG i₁) = 0 → data.r (liftG i₂) = 0 →
      ∃ t : Fin m', i₁ < t ∧ t < i₂ ∧ 0 < data.r (liftG t) := fun i₁ i₂ h12 hcls hr1 hr2 => by
    obtain ⟨t, ht1, ht2, hrt⟩ := data.no_adj_zero (liftG i₁) (liftG i₂)
      (by dsimp only [liftG]; exact Fin.mk_lt_mk.mpr (by omega)) hcls hr1 hr2
    have ht_ge : i_cut ≤ t.1 := by
      have : i₁.1 + i_cut < t.1 := ht1; omega
    refine ⟨⟨t.1 - i_cut, by have := t.2; omega⟩, Fin.mk_lt_mk.mpr (by have : i₁.1 + i_cut < t.1 := ht1; omega),
      Fin.mk_lt_mk.mpr (by have : t.1 < i₂.1 + i_cut := ht2; omega), ?_⟩
    have hl : liftG ⟨t.1 - i_cut, by have := t.2; omega⟩ = t := Fin.ext (by dsimp only [liftG]; omega)
    rw [hl]; exact hrt
  have hm'_le : m' ≤ 3 * k' + 2 := by
    rw [hk'_eq]; exact card_le_three_sum_add_two (fun i' => data.grpClass (liftG i')) (fun i' => data.r (liftG i')) hno_adj'
  -- Helper: sum over `retIdx` equals full sum over `Fin n` whenever `data.R l (eBlk a') = 0` for `l ∉ retIdx`!
  have hR_zero_out : ∀ (l : Fin n) (a' : Fin k'), l ∉ retIdx → data.R l (eBlk a') = 0 := fun l a' hl => by
    apply data.R_block_diag l (eBlk a')
    intro hEq
    apply hl; refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
    rw [← hEq]; exact heBlk_ge a'
  have hZ_zero_out : ∀ (a : Fin data.k) (u : Fin retIdx.card), a ∉ keptBlk → data.Z a (eRet u) = 0 := fun a u ha => by
    apply data.Z_lower_tri a (eRet u)
    have h1 : (data.blockOf a).1 < i_cut := by simp [keptBlk] at ha; exact ha
    exact lt_of_lt_of_le h1 (heRet_ge u)
  have hsum_R_eq : ∀ (a' : Fin k') (f : Fin n → ℝ),
      ∑ u : Fin retIdx.card, f (eRet u) * data.R (eRet u) (eBlk a') =
        ∑ l : Fin n, f l * data.R l (eBlk a') := fun a' f => by
    rw [← Finset.sum_subset (Finset.subset_univ retIdx) (fun l _ hl => by rw [hR_zero_out l a' hl, mul_zero])]
    exact Finset.sum_bij (fun (u : Fin retIdx.card) _ => eRet u) (fun u _ => heRet_mem u)
      (fun _ _ _ _ h => eRet.injective h) (fun l hl => ⟨toRet l hl, Finset.mem_univ _, heRet_toRet l hl⟩)
      (fun _ _ => rfl)
  -- Helper: for any `u' : Fin k' → ℝ`, lift it to `u_full : Fin data.k → ℝ` by zero outside `keptBlk`!
  let liftU : (Fin k' → ℝ) → Fin data.k → ℝ := fun u a => if ha : a ∈ keptBlk then u (toBlk a ha) else 0
  have hliftU_normSq : ∀ u : Fin k' → ℝ, l2NormSq (liftU u) = l2NormSq u := fun u => by
    unfold l2NormSq liftU
    rw [← Finset.sum_subset (Finset.subset_univ keptBlk) (fun a _ ha => by rw [dite_eq_right ha, zero_pow (by norm_num)])]
    exact (Finset.sum_bij (fun (a' : Fin k') _ => eBlk a') (fun a' _ => heBlk_mem a')
      (fun _ _ _ _ h => eBlk.injective h) (fun a ha => ⟨toBlk a ha, Finset.mem_univ _, heBlk_toBlk a ha⟩)
      (fun a' _ => by rw [dite_eq_left (heBlk_mem a'), htoBlk_eBlk])).symm
  have hliftU_sum : ∀ (u : Fin k' → ℝ) (l : Fin n),
      ∑ a : Fin data.k, data.R l a * liftU u a = ∑ a' : Fin k', data.R l (eBlk a') * u a' := fun u l => by
    dsimp only [liftU]
    rw [← Finset.sum_subset (Finset.subset_univ keptBlk) (fun a _ ha => by rw [dite_eq_right ha, mul_zero])]
    exact (Finset.sum_bij (fun (a' : Fin k') _ => eBlk a') (fun a' _ => heBlk_mem a')
      (fun _ _ _ _ h => eBlk.injective h) (fun a ha => ⟨toBlk a ha, Finset.mem_univ _, heBlk_toBlk a ha⟩)
      (fun a' _ => by rw [dite_eq_left (heBlk_mem a'), htoBlk_eBlk])).symm
  have hliftU_supp : ∀ (i' : Fin m') (u : Fin k' → ℝ), (∀ a', blockOf' a' ≠ i' → u a' = 0) →
      ∀ a : Fin data.k, data.blockOf a ≠ liftG i' → liftU u a = 0 := fun i' u hu a hne => by
    dsimp only [liftU]; split_ifs with ha
    · apply hu; intro hEq; apply hne
      rw [← heBlk_toBlk a ha, ← hliftG_blockOf', hEq]
    · rfl
  exact
    { m := m'
      groupOf := groupOf'
      grpCard := fun i' => data.grpCard (liftG i')
      grpCard_eq := hgrpCard_eq'
      grpCard_pos := fun i' => data.grpCard_pos (liftG i')
      grpClass := fun i' => data.grpClass (liftG i')
      colClass_eq := fun u => by rw [hliftG_groupOf' u]; exact data.colClass_eq (eRet u)
      nPre := fun i' => data.nPre (liftG i')
      nPre_pos := fun i' => data.nPre_pos (liftG i')
      nPre_mono := fun i₁ i₂ hle => data.nPre_mono (Fin.mk_le_mk.mpr (by omega))
      nPre_le_classCard := fun i' => by
        have h1 := (data.nPre_card_bounds (liftG i')).1
        have h2 : data.nPre (liftG i') ≤ 2 * data.grpCard (liftG i') := by
          have : (data.nPre (liftG i') : ℝ) ≤ 2 * (data.grpCard (liftG i') : ℝ) := by linarith only [h1]
          exact_mod_cast this
        rw [hgrpCard_eq' i'] at h2
        have hsub : (Finset.univ.filter fun u : Fin retIdx.card => groupOf' u = i') ⊆
            Finset.univ.filter fun u : Fin retIdx.card => colClass (eRet u) = data.grpClass (liftG i') := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          rw [data.colClass_eq (eRet u), ← hliftG_groupOf' u, (Finset.mem_filter.mp hu).2]
        have hcard := Finset.card_le_card hsub
        omega
      nPre_sameClass_ratio := fun i₁ i₂ hlt hcls =>
        data.nPre_sameClass_ratio (liftG i₁) (liftG i₂) (Fin.mk_lt_mk.mpr (by omega)) hcls
      nPre_card_bounds := fun i' => data.nPre_card_bounds (liftG i')
      sum_card_le_four := fun N => by
        have hsub : (Finset.univ.filter fun i' : Fin m' => data.nPre (liftG i') ≤ N).image liftG ⊆
            Finset.univ.filter fun i : Fin data.m => data.nPre i ≤ N := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
        have hinj : Function.Injective liftG := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only [liftG] at this; omega)
        have himg := Finset.sum_image (f := fun i : Fin data.m => (data.grpCard i : ℝ))
          (s := Finset.univ.filter fun i' : Fin m' => data.nPre (liftG i') ≤ N) (g := liftG) (fun _ _ _ _ h => hinj h)
        exact (himg.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)).trans
          (data.sum_card_le_four N)
      r := fun i' => data.r (liftG i')
      no_adj_zero := hno_adj'
      k := k'
      k_eq := hk'_eq
      m_le := hm'_le
      blockOf := blockOf'
      blockCard := hblockCard'
      R := fun u a' => data.R (eRet u) (eBlk a')
      Z := fun a' u => data.Z (eBlk a') (eRet u)
      E := fun c u => data.E c (eRet u)
      R_block_diag := fun u a' hne => data.R_block_diag (eRet u) (eBlk a') (fun h => hne (by
        rw [← hliftG_blockOf' a', ← hliftG_groupOf' u] at h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp only [liftG] at this; omega)))
      Z_lower_tri := fun a' u hlt => data.Z_lower_tri (eBlk a') (eRet u) (by
        have h1 := congrArg Fin.val (hliftG_blockOf' a')
        have h2 := congrArg Fin.val (hliftG_groupOf' u)
        dsimp only [liftG] at h1 h2; omega)
      factor := fun u c => by
        rw [data.factor (eRet u) c]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ keptBlk) (fun a _ ha => by rw [hZ_zero_out a u ha, mul_zero])]
        exact Finset.sum_bij (fun (a' : Fin k') _ => eBlk a') (fun a' _ => heBlk_mem a')
          (fun _ _ _ _ h => eBlk.injective h) (fun a ha => ⟨toBlk a ha, Finset.mem_univ _, heBlk_toBlk a ha⟩)
          (fun a' _ => by rw [hsum_R_eq a' (fun l => X l c)]) |>.symm
      ZR_id := fun a' b' => by
        rw [hsum_R_eq b' (fun l => data.Z (eBlk a') l), data.ZR_id (eBlk a') (eBlk b')]
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (eBlk.injective h1)).elim
        · exact (h1 (congrArg eBlk h2)).elim
        · rfl
      ER_zero := fun c a' => by rw [hsum_R_eq a' (fun l => data.E c l)]; exact data.ER_zero c (eBlk a')
      Z_diag_norm := fun u => by
        have hsub : (Finset.univ.filter fun a' : Fin k' => blockOf' a' = groupOf' u).image eBlk ⊆
            Finset.univ.filter fun a : Fin data.k => data.blockOf a = data.groupOf (eRet u) := by
          intro a ha; rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hliftG_blockOf' a', (Finset.mem_filter.mp ha').2, hliftG_groupOf' u]
        have himg := Finset.sum_image (f := fun a : Fin data.k => (data.Z a (eRet u)) ^ 2)
          (s := Finset.univ.filter fun a' : Fin k' => blockOf' a' = groupOf' u) (g := eBlk) (fun _ _ _ _ h => eBlk.injective h)
        exact (himg.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)).trans
          (data.Z_diag_norm (eRet u))
      Z_full_norm := fun u => by
        unfold l2NormSq
        have himg := Finset.sum_image (f := fun a : Fin data.k => (data.Z a (eRet u)) ^ 2)
          (s := (Finset.univ : Finset (Fin k'))) (g := eBlk) (fun _ _ _ _ h => eBlk.injective h)
        exact (himg.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)).trans
          (data.Z_full_norm (eRet u))
      E_norm := fun u => data.E_norm (eRet u)
      R_l1 := fun i' u hu => by
        have h1 := data.R_l1 (liftG i') (liftU u) (hliftU_supp i' u hu)
        rw [show l2Norm (liftU u) = l2Norm u by simp [l2Norm, hliftU_normSq]] at h1
        have hsum : ∑ u' : Fin retIdx.card, |∑ a' : Fin k', data.R (eRet u') (eBlk a') * u a'| ≤
            ∑ l : Fin n, |∑ a : Fin data.k, data.R l a * liftU u a| := by
          simp_rw [hliftU_sum]
          have himg := Finset.sum_image (f := fun l : Fin n => |∑ a' : Fin k', data.R l (eBlk a') * u a'|)
            (s := (Finset.univ : Finset (Fin retIdx.card))) (g := eRet) (fun _ _ _ _ h => eRet.injective h)
          exact himg.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)
        exact hsum.trans h1
      R_linf := fun i' u hu u' => by
        have h1 := data.R_linf (liftG i') (liftU u) (hliftU_supp i' u hu) (eRet u')
        rwa [hliftU_sum, show l2Norm (liftU u) = l2Norm u by simp [l2Norm, hliftU_normSq]] at h1
      R_op := fun i' u hu => by
        have h1 := data.R_op (liftG i') (liftU u) (hliftU_supp i' u hu)
        rw [hliftU_normSq] at h1
        have hsum : ∑ u' : Fin retIdx.card, (∑ a' : Fin k', data.R (eRet u') (eBlk a') * u a') ^ 2 ≤
            ∑ l : Fin n, (∑ a : Fin data.k, data.R l a * liftU u a) ^ 2 := by
          simp_rw [hliftU_sum]
          have himg := Finset.sum_image (f := fun l : Fin n => (∑ a' : Fin k', data.R l (eBlk a') * u a') ^ 2)
            (s := (Finset.univ : Finset (Fin retIdx.card))) (g := eRet) (fun _ _ _ _ h => eRet.injective h)
          exact himg.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
        exact hsum.trans h1
      rank_bound := rank_bound_downward hq ((Finset.card_le_univ keptBlk).trans_eq (Fintype.card_fin data.k))
        hε0 hε1 hT data.rank_bound }

/-- Any threshold filter `{u | nPre (groupOf u) < T_thr}` on a `Monotone` `nPre` has complement
equal to the exact suffix `{u | i_cut ≤ (groupOf u).1}` for `i_cut = #{i | nPre i < T_thr}`! -/
lemma monotone_nPre_compl_eq_suffix {m n : ℕ} (groupOf : Fin n → Fin m)
    (nPre : Fin m → ℕ) (hmono : Monotone nPre) (useCut : Bool) (T_thr : ℝ) :
    let F_idx : Finset (Fin n) :=
      if useCut then Finset.univ.filter fun u => (nPre (groupOf u) : ℝ) < T_thr else ∅
    let i_cut : ℕ :=
      if useCut then (Finset.univ.filter fun i : Fin m => (nPre i : ℝ) < T_thr).card else 0
    i_cut ≤ m ∧
    (Finset.univ \ F_idx) = Finset.univ.filter (fun u : Fin n => i_cut ≤ (groupOf u).1) := by
  classical
  intro F_idx i_cut
  cases useCut with
  | false =>
    refine ⟨Nat.zero_le m, ?_⟩
    ext u; simp [F_idx, i_cut]
  | true =>
    dsimp only [F_idx, i_cut]
    simp only [↓reduceIte]
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (nPre i : ℝ) < T_thr
    have hi_le : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    -- Show `i ∈ S ↔ i.1 < S.card` because `S` is downward-closed in `Fin m`!
    have hdown : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S := fun i j hij hj => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have h1 : (nPre i : ℝ) ≤ (nPre j : ℝ) := by exact_mod_cast hmono hij
      exact lt_of_le_of_lt h1 (Finset.mem_filter.mp hj).2
    have hmem_iff : ∀ i : Fin m, i ∈ S ↔ i.1 < S.card := fun i => by
      constructor
      · intro hi
        have hsub : (Finset.univ.filter fun k : Fin m => k.1 ≤ i.1) ⊆ S := fun k hk =>
          hdown k i (Fin.mk_le_mk.mp (Finset.mem_filter.mp hk).2) hi
        have hcard_le : i.1 + 1 ≤ S.card := by
          have h1 : (Finset.univ.filter fun k : Fin m => k.1 ≤ i.1).card = i.1 + 1 := by
            have hinj : (Finset.univ.filter fun k : Fin m => k.1 ≤ i.1).image Fin.val = Finset.range (i.1 + 1) := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
              constructor
              · rintro ⟨k, hk, rfl⟩; omega
              · intro hx; exact ⟨⟨x, by have := i.2; omega⟩, by dsimp only; omega, rfl⟩
            rw [← Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h), hinj, Finset.card_range]
          rw [← h1]; exact Finset.card_le_card hsub
        omega
      · intro hlt
        by_contra hnot
        have hsub : S ⊆ Finset.univ.filter fun k : Fin m => k.1 < i.1 := fun k hk => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          by_contra hge; push Not at hge
          exact hnot (hdown i k (Fin.mk_le_mk.mpr hge) hk)
        have hcard_lt : (Finset.univ.filter fun k : Fin m => k.1 < i.1).card = i.1 := by
          have himg : (Finset.univ.filter fun k : Fin m => k.1 < i.1).image Fin.val = Finset.range i.1 := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · intro hx; exact ⟨⟨x, by have := i.2; omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h), himg, Finset.card_range]
        have := (Finset.card_le_card hsub).trans_eq hcard_lt
        omega
    refine ⟨hi_le, ?_⟩
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    have h := hmem_iff (groupOf u)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [h]; omega

/-! ### Part 2: Cut-Based Suffix Subspaces, Quotient Dimensions, `eq:suffix`, `eq:projection`, `eq:return`, and `rootExtSpace` -/

/-- Coordinate subspace `coordSubspace S = {z : Fin k → ℝ | ∀ a ∉ S, z a = 0}`. -/
def coordSubspace {k : ℕ} (S : Finset (Fin k)) : Submodule ℝ (Fin k → ℝ) where
  carrier := {z | ∀ a : Fin k, a ∉ S → z a = 0}
  add_mem' ha hb a h := by simp [ha a h, hb a h]
  zero_mem' _ _ := rfl
  smul_mem' t _ hz a h := by simp [hz a h]

lemma coordSubspace_mono {k : ℕ} {S₁ S₂ : Finset (Fin k)} (h : S₁ ⊆ S₂) :
    coordSubspace S₁ ≤ coordSubspace S₂ :=
  fun _ hz a ha => hz a (fun ha1 => ha (h ha1))

lemma coordSubspace_univ {k : ℕ} : coordSubspace (Finset.univ : Finset (Fin k)) = ⊤ := by
  ext z; simp [coordSubspace]

lemma coordSubspace_empty {k : ℕ} : coordSubspace (∅ : Finset (Fin k)) = ⊥ := by
  ext z; simp only [coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, forall_const, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h a => by rw [h]; rfl⟩

lemma coordSubspace_finrank {k : ℕ} (S : Finset (Fin k)) :
    Module.finrank ℝ (coordSubspace S) = S.card := by
  classical
  let e : coordSubspace S ≃ₗ[ℝ] (S → ℝ) :=
    { toFun := fun z a => z.1 a.1
      invFun := fun f => ⟨fun a => if ha : a ∈ S then f ⟨a, ha⟩ else 0, fun a ha => by dsimp only; rw [dite_eq_right ha]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨z, hz⟩ => Subtype.ext (funext fun a => by
        dsimp only; split_ifs with ha
        · rfl
        · exact (hz a ha).symm)
      right_inv := fun f => funext fun ⟨a, ha⟩ => by dsimp only; rw [dite_eq_left ha] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Exact quotient `finrank` of two augmented subspaces `K ⊕ U₁` and `K ⊕ U₂` (`U₂ ≤ U₁`):
`finrank ((K ⊕ U₁) ⊓ (K ⊕ U₂)⊥) = finrank U₁ - finrank U₂`! -/
lemma augSubspace_quot_finrank {m k : ℕ} (K : Submodule ℝ (Fin m → ℝ))
    {U₁ U₂ : Submodule ℝ (Fin k → ℝ)} (hU : U₂ ≤ U₁) :
    Module.finrank ℝ ↥(augSubspace K U₁ ⊓ euclidOrthComp (augSubspace K U₂)) =
      Module.finrank ℝ U₁ - Module.finrank ℝ U₂ := by
  have hle : augSubspace K U₂ ≤ augSubspace K U₁ := augSubspace_mono le_rfl hU
  have h1 := (subspace_orth_split hle).2.2.2.2.2.2
  rw [augSubspace_finrank, augSubspace_finrank] at h1
  omega

/-- Exact quotient `finrank` of two coordinate subspaces `coordSubspace S₁` and `coordSubspace S₂`
(`S₂ ⊆ S₁`): equals `(S₁ \ S₂).card`! -/
lemma augSubspace_coord_quot_finrank {m k : ℕ} (K : Submodule ℝ (Fin m → ℝ))
    {S₁ S₂ : Finset (Fin k)} (hS : S₂ ⊆ S₁) :
    Module.finrank ℝ ↥(augSubspace K (coordSubspace S₁) ⊓ euclidOrthComp (augSubspace K (coordSubspace S₂))) =
      (S₁ \ S₂).card := by
  rw [augSubspace_quot_finrank K (coordSubspace_mono hS), coordSubspace_finrank, coordSubspace_finrank,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hS]

/-- Cut-based block support `bandCutSupp q data cut = {a : Fin data.k | cut ≤ bandBin q (data.nPre (data.blockOf a))}`. -/
def bandCutSupp {q n : ℕ} {ε T P : ℝ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n ε T P X colClass) (cut : ℤ) : Finset (Fin data.k) :=
  Finset.univ.filter fun a => cut ≤ (bandBin q (data.nPre (data.blockOf a)) : ℤ)

/-- Cut-based suffix subspace `U_cut = coordSubspace (bandCutSupp data cut)`. -/
def bandCutSubspace {q n : ℕ} {ε T P : ℝ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n ε T P X colClass) (cut : ℤ) : Submodule ℝ (Fin data.k → ℝ) :=
  coordSubspace (bandCutSupp data cut)

lemma bandCutSupp_anti {q n : ℕ} {ε T P : ℝ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n ε T P X colClass) {c₁ c₂ : ℤ} (h : c₁ ≤ c₂) :
    bandCutSupp data c₂ ⊆ bandCutSupp data c₁ := fun a ha =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ a, h.trans (Finset.mem_filter.mp ha).2⟩

/-- Band `β` start support `suppA`, end support `suppE`, and corridor supports `suppF`, `suppG`. -/
noncomputable def bandSuppA {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) : Finset (Fin data.k) :=
  bandCutSupp data (D.bands β).winStart

noncomputable def bandSuppE {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) : Finset (Fin data.k) :=
  match (D.bands β).nextStart with
  | some e => bandCutSupp data e
  | none => ∅

noncomputable def bandSuppF {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) : Finset (Fin data.k) :=
  match (D.bands β).nextStart with
  | some e => bandCutSupp data (e - 1200)
  | none => ∅

noncomputable def bandSuppG {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) : Finset (Fin data.k) :=
  match (D.bands β).nextStart with
  | some e => bandCutSupp data (e + 1200)
  | none => ∅

lemma bandSupp_inclusions {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) :
    bandSuppG D β ⊆ bandSuppE D β ∧
    bandSuppE D β ⊆ bandSuppF D β ∧
    bandSuppF D β ⊆ bandSuppA D β ∧
    (bandSuppA D β \ bandSuppE D β = Finset.univ.filter fun a => data.blockOf a ∈ (D.bands β).groups) := by
  have hW_big : 2400 ≤ bandW q := by
    have hL := bandL_ge_10_pow_100 hq
    have h1 : 2400 ≤ bandL q := le_trans (by norm_num) ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 4 ≤ 100)).trans hL)
    exact h1.trans ((pow_one (bandL q)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
  have hstep_le : ∀ β₁ β₂ : Fin D.numBands, β₁.1 < β₂.1 →
      (D.bands β₁).winStart + (bandW q : ℤ) ≤ (D.bands β₂).winStart := by
    intro β₁ β₂ hlt
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    induction g generalizing β₂ with
    | zero =>
      have h1 : β₁.1 + 1 < D.numBands := by have := β₂.2; omega
      have hEq : (⟨β₁.1 + 1, h1⟩ : Fin D.numBands) = β₂ := Fin.ext (by dsimp only; omega)
      rw [← hEq]; exact (D.winStart_step β₁ h1).1
    | succ g ih =>
      have hprev : β₂.1 - 1 < D.numBands := by have := β₂.2; omega
      let βm : Fin D.numBands := ⟨β₂.1 - 1, hprev⟩
      have h1 := ih βm (by dsimp only [βm]; omega) (by dsimp only [βm]; omega)
      have h2 := (D.winStart_step βm (by dsimp only [βm]; have := β₂.2; omega)).1
      have hEq : (⟨βm.1 + 1, by dsimp only [βm]; have := β₂.2; omega⟩ : Fin D.numBands) = β₂ :=
        Fin.ext (by dsimp only [βm]; omega)
      rw [hEq] at h2; omega
  have hnext := D.nextStart_eq β
  unfold bandSuppA bandSuppE bandSuppF bandSuppG
  rw [hnext]
  split_ifs with hlt
  · have hwe := (D.winStart_step β hlt).1
    refine ⟨bandCutSupp_anti data (by omega), bandCutSupp_anti data (by omega),
      bandCutSupp_anti data (by omega), ?_⟩
    ext a
    simp only [Finset.mem_sdiff, bandCutSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    let βa := D.bandOf (data.blockOf a)
    have hmem_a : data.blockOf a ∈ (D.bands βa).groups := D.mem_bandOf (data.blockOf a)
    constructor
    · rintro ⟨hge, hlt_e⟩
      have hβa_eq : βa = β := by
        rcases lt_trichotomy βa.1 β.1 with h1 | h2 | h3
        · exfalso
          have hnxt_a : (D.bands βa).nextStart = some (D.bands ⟨βa.1 + 1, by have := β.2; omega⟩).winStart := by
            rw [D.nextStart_eq βa, dite_eq_left (by have := β.2; omega)]
          have hbin_lt := D.bin_lt_next βa _ hnxt_a _ hmem_a
          have hle_b : (D.bands ⟨βa.1 + 1, by have := β.2; omega⟩).winStart ≤ (D.bands β).winStart := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with hEq | hlt2
            · have : (⟨βa.1 + 1, by have := β.2; omega⟩ : Fin D.numBands) = β := Fin.ext hEq
              rw [this]
            · have := hstep_le ⟨βa.1 + 1, by have := β.2; omega⟩ β hlt2; omega
          omega
        · exact Fin.ext h2
        · exfalso
          have hge_next : (D.bands ⟨β.1 + 1, hlt⟩).winStart ≤ (D.bands βa).winStart := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with hEq | hlt2
            · have : (⟨β.1 + 1, hlt⟩ : Fin D.numBands) = βa := Fin.ext hEq
              rw [this]
            · have := hstep_le ⟨β.1 + 1, hlt⟩ βa hlt2; omega
          have hbin_ge := D.bin_ge_start βa _ hmem_a
          omega
      rwa [← hβa_eq]
    · intro hmem
      refine ⟨D.bin_ge_start β _ hmem, ?_⟩
      have hnxt : (D.bands β).nextStart = some (D.bands ⟨β.1 + 1, hlt⟩).winStart := by rw [hnext, dite_eq_left hlt]
      exact D.bin_lt_next β _ hnxt _ hmem
  · refine ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    rw [Finset.sdiff_empty]
    ext a
    simp only [bandCutSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    let βa := D.bandOf (data.blockOf a)
    have hmem_a : data.blockOf a ∈ (D.bands βa).groups := D.mem_bandOf (data.blockOf a)
    constructor
    · intro hge
      have hβa_eq : βa = β := by
        have hle : βa.1 ≤ β.1 := by have := βa.2; omega
        rcases eq_or_lt_of_le hle with hEq | h1
        · exact Fin.ext hEq
        · exfalso
          have hnxt_a : (D.bands βa).nextStart = some (D.bands ⟨βa.1 + 1, by have := β.2; omega⟩).winStart := by
            rw [D.nextStart_eq βa, dite_eq_left (by have := β.2; omega)]
          have hbin_lt := D.bin_lt_next βa _ hnxt_a _ hmem_a
          have hle_b : (D.bands ⟨βa.1 + 1, by have := β.2; omega⟩).winStart ≤ (D.bands β).winStart := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with hEq | hlt2
            · have : (⟨βa.1 + 1, by have := β.2; omega⟩ : Fin D.numBands) = β := Fin.ext hEq
              rw [this]
            · have := hstep_le ⟨βa.1 + 1, by have := β.2; omega⟩ β hlt2; omega
          omega
      rwa [← hβa_eq]
    · intro hmem; exact D.bin_ge_start β _ hmem

lemma bandSuppA_zero_univ {q n : ℕ} (_hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (h0 : 0 < D.numBands) :
    bandSuppA D ⟨0, h0⟩ = Finset.univ := by
  have hstep_le : ∀ β : Fin D.numBands, (D.bands ⟨0, h0⟩).winStart ≤ (D.bands β).winStart := by
    intro β
    induction hn : β.1 generalizing β with
    | zero =>
      have : β = ⟨0, h0⟩ := Fin.ext hn
      rw [this]
    | succ m ih =>
      have hm : m < D.numBands := by have := β.2; omega
      have h1 := ih ⟨m, hm⟩ rfl
      have h2 := (D.winStart_step ⟨m, hm⟩ (by dsimp only; omega)).1
      have hEq : (⟨m + 1, by omega⟩ : Fin D.numBands) = β := Fin.ext hn.symm
      rw [hEq] at h2
      have hW0 : (0 : ℤ) ≤ (bandW q : ℤ) := Nat.cast_nonneg _
      omega
  ext a
  simp only [bandSuppA, bandCutSupp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  let βa := D.bandOf (data.blockOf a)
  exact (hstep_le βa).trans (D.bin_ge_start βa _ (D.mem_bandOf (data.blockOf a)))

/-- Exact band rank `∑ i ∈ (D.bands β).groups, data.r i = finrank (H_a ⊓ H_e⊥)`. -/
lemma band_rank_eq_finrank {m q n : ℕ} (hq : IsLargeBandDim q)
    (K : Submodule ℝ (Fin m → ℝ))
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) :
    Module.finrank ℝ ↥(augSubspace K (coordSubspace (bandSuppA D β)) ⊓
      euclidOrthComp (augSubspace K (coordSubspace (bandSuppE D β)))) =
      ∑ i ∈ (D.bands β).groups, data.r i := by
  have hinc := bandSupp_inclusions hq D β
  rw [augSubspace_coord_quot_finrank K (hinc.2.1.trans hinc.2.2.1), hinc.2.2.2]
  rw [Finset.card_eq_sum_card_fiberwise (f := data.blockOf)
    (s := Finset.univ.filter fun a => data.blockOf a ∈ (D.bands β).groups) (t := (D.bands β).groups)
    (fun a ha => (Finset.mem_filter.mp ha).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← data.blockCard i]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩

/-- Exact corridor rank `finrank (H_f ⊓ H_g⊥)` for a nonfinal band `β`: equals the sum of `data.r i`
over all groups with `e - 1200 ≤ bin < e + 1200`. -/
lemma band_corridor_rank_eq {m q n : ℕ} (hq : IsLargeBandDim q)
    (K : Submodule ℝ (Fin m → ℝ))
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    {data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass}
    (D : BandDecomp data) (β : Fin D.numBands) {e : ℤ} (he : (D.bands β).nextStart = some e) :
    Module.finrank ℝ ↥(augSubspace K (coordSubspace (bandSuppF D β)) ⊓
      euclidOrthComp (augSubspace K (coordSubspace (bandSuppG D β)))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin data.m =>
        e - 1200 ≤ (bandBin q (data.nPre i) : ℤ) ∧ (bandBin q (data.nPre i) : ℤ) < e + 1200), data.r i := by
  have hinc := bandSupp_inclusions hq D β
  rw [augSubspace_coord_quot_finrank K (hinc.1.trans hinc.2.1)]
  have hsdiff : bandSuppF D β \ bandSuppG D β =
      Finset.univ.filter fun a : Fin data.k =>
        e - 1200 ≤ (bandBin q (data.nPre (data.blockOf a)) : ℤ) ∧
        (bandBin q (data.nPre (data.blockOf a)) : ℤ) < e + 1200 := by
    unfold bandSuppF bandSuppG; rw [he]
    ext a; simp [bandCutSupp, not_le]
  rw [hsdiff, Finset.card_eq_sum_card_fiberwise (f := data.blockOf)
    (t := Finset.univ.filter fun i : Fin data.m => e - 1200 ≤ (bandBin q (data.nPre i) : ℤ) ∧ (bandBin q (data.nPre i) : ℤ) < e + 1200)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← data.blockCard i]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hi).2, h⟩⟩

/-- Suffix projection norm `L_U(z) = |(V S Y|_U)ᵀ z|_2` (`eq:penalty`, Section 13.1). -/
noncomputable def bandProjNorm {d m q k : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (supp : Finset (Fin k)) (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ a ∈ supp, (dotProduct z (E.V.mulVec (S (fun c => Ymat c a)))) ^ 2)

lemma bandProjNorm_nonneg {d m q k : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (supp : Finset (Fin k)) (z : Fin d → ℝ) :
    0 ≤ bandProjNorm E S Ymat supp z := Real.sqrt_nonneg _

lemma bandProjNorm_empty {d m q k : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (z : Fin d → ℝ) :
    bandProjNorm E S Ymat ∅ z = 0 := by simp [bandProjNorm]

lemma bandProjNorm_mono {d m q k : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    {supp₁ supp₂ : Finset (Fin k)} (h : supp₁ ⊆ supp₂) (z : Fin d → ℝ) :
    bandProjNorm E S Ymat supp₁ z ≤ bandProjNorm E S Ymat supp₂ z :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

/-- **Exact suffix dual-norm bound (`eq:suffix`, Section 13.1)** with `bandAugWPen q = q^{-4} T^{-2}`:
`dualNormK Ehat (augSubspace K (coordSubspace supp)) z ≤ q^2 T L_U(z) + (1 + 4 q^4 T) N_K(z)`! -/
theorem eq_suffix_band {d m q k : ℕ} (hq : IsLargeBandDim q)
    {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)} (hK : PosDefOnΛ E K)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm c)
    (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (hY_op : ∀ z : Fin k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (q : ℝ) * l2Norm z)
    (supp : Finset (Fin k)) (z : Fin d → ℝ) :
    let Ehat := augExtSpace E S Ymat (bandAugWPen q) (bandAugWPen_pos hq)
    dualNormK Ehat (augSubspace K (coordSubspace supp)) z ≤
      (q : ℝ) ^ (2 : ℕ) * bandT q * bandProjNorm E S Ymat supp z +
      (1 + 4 * (q : ℝ) ^ (4 : ℕ) * bandT q) * dualNormK E K z := by
  intro Ehat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by have := q_pos_of_largeBandDim hq; exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hS_Λ : ∀ c, extSeminorm E (S c) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm c := fun c =>
    (le_max_right _ _).trans (hS_norm c)
  have hraw := dualNormK_aug_suffix hK S Ymat (by positivity) (by positivity) hS_Λ hY_op
    (bandAugWPen q) (bandAugWPen_pos hq) supp (coordSubspace supp) (fun y hy a ha => hy a ha) z
  have hsqrt_w : Real.sqrt (bandAugWPen q) = ((q : ℝ) ^ (2 : ℕ) * bandT q)⁻¹ := by
    unfold bandAugWPen
    have heq : (q : ℝ) ^ (-4 : ℤ) * (bandT q) ^ (-2 : ℤ) = (((q : ℝ) ^ (2 : ℕ) * bandT q)⁻¹) ^ 2 := by
      rw [inv_pow, mul_pow, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, mul_inv]
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hinv_w : 1 / Real.sqrt (bandAugWPen q) = (q : ℝ) ^ (2 : ℕ) * bandT q := by
    rw [hsqrt_w, one_div, inv_inv]
  have hCSY : 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ)) / Real.sqrt (bandAugWPen q) ≤ 4 * (q : ℝ) ^ (4 : ℕ) * bandT q := by
    rw [div_eq_mul_one_div, hinv_w]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by have := q_pos_of_largeBandDim hq; exact_mod_cast (by omega : 1 ≤ q)
    have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith only [hq1])).trans_eq (Real.sqrt_sq hq_pos.le)
    have h1 : 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ)) ≤ 4 * (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hrt, hq_pos]
    have h2 : 4 * (q : ℝ) ^ (2 : ℕ) * ((q : ℝ) ^ (2 : ℕ) * bandT q) = 4 * (q : ℝ) ^ (4 : ℕ) * bandT q := by ring
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq h2
  have hN_nn := dualNormK_nonneg hK z
  dsimp only [Ehat, bandProjNorm] at hraw ⊢
  rw [hinv_w] at hraw
  nlinarith only [hraw, hCSY, hN_nn]

/-- **General projection estimate (`eq:projection`, Section 13.1)**:
for `x ∈ H_U`, representative `x' ∈ H_U` with `x - x' ∈ H_{U'}`, `extSeminorm Ehat x' ≤ R_x'`,
`extSeminorm Ehat (x - x') ≤ R_diff`, and `max R_x' R_diff ≤ (bandT q)^{19}`:
`|m(μ) · Vhat x| ≤ |(m(μ) - m(λ)) · Vhat x'| + T^{22} (L_U(m(λ)) + L_{U'}(m(μ)) + N_K(m(λ)) + N_K(m(μ)))`! -/
theorem eq_projection_rep {d m q k : ℕ} (hq : IsLargeBandDim q)
    {E : ExtSpace d m} {K : Submodule ℝ (Fin m → ℝ)} (hK : PosDefOnΛ E K)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm c)
    (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (hY_op : ∀ z : Fin k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (q : ℝ) * l2Norm z)
    (suppU suppU' : Finset (Fin k))
    (x x' : Fin (m + k) → ℝ)
    (hx'_mem : x' ∈ augSubspace K (coordSubspace suppU))
    (hdiff_mem : x - x' ∈ augSubspace K (coordSubspace suppU'))
    (hx'_sem : extSeminorm (augExtSpace E S Ymat (bandAugWPen q) (bandAugWPen_pos hq)) x' ≤ (bandT q) ^ (19 : ℕ))
    (hdiff_sem : extSeminorm (augExtSpace E S Ymat (bandAugWPen q) (bandAugWPen_pos hq)) (x - x') ≤ (bandT q) ^ (19 : ℕ))
    (z_lam z_mu : Fin d → ℝ) :
    let Ehat := augExtSpace E S Ymat (bandAugWPen q) (bandAugWPen_pos hq)
    |dotProduct z_mu (Ehat.V.mulVec x)| ≤
      |dotProduct (z_mu - z_lam) (Ehat.V.mulVec x')| +
      (bandT q) ^ (22 : ℕ) *
        (bandProjNorm E S Ymat suppU z_lam + bandProjNorm E S Ymat suppU' z_mu +
         dualNormK E K z_lam + dualNormK E K z_mu) := by
  intro Ehat
  have hPosU := posDefOnΛ_aug E hK (coordSubspace suppU) S Ymat (bandAugWPen q) (bandAugWPen_pos hq)
  have hPosU' := posDefOnΛ_aug E hK (coordSubspace suppU') S Ymat (bandAugWPen q) (bandAugWPen_pos hq)
  have hsplit : dotProduct z_mu (Ehat.V.mulVec x) =
      dotProduct (z_mu - z_lam) (Ehat.V.mulVec x') +
      dotProduct z_lam (Ehat.V.mulVec x') +
      dotProduct z_mu (Ehat.V.mulVec (x - x')) := by
    rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]; ring
  have h1 : |dotProduct z_lam (Ehat.V.mulVec x')| ≤ (bandT q) ^ (19 : ℕ) * dualNormK Ehat (augSubspace K (coordSubspace suppU)) z_lam :=
    (abs_dotProduct_le_dualNormK hPosU z_lam hx'_mem).trans
      (mul_le_mul_of_nonneg_right hx'_sem (dualNormK_nonneg hPosU _))
  have h2 : |dotProduct z_mu (Ehat.V.mulVec (x - x'))| ≤ (bandT q) ^ (19 : ℕ) * dualNormK Ehat (augSubspace K (coordSubspace suppU')) z_mu :=
    (abs_dotProduct_le_dualNormK hPosU' z_mu hdiff_mem).trans
      (mul_le_mul_of_nonneg_right hdiff_sem (dualNormK_nonneg hPosU' _))
  have hs1 := eq_suffix_band hq hK S hS_norm Ymat hY_op suppU z_lam
  have hs2 := eq_suffix_band hq hK S hS_norm Ymat hY_op suppU' z_mu
  -- Show `(1 + 4 q^4 T) * T^{19} ≤ T^{22}` and `q^2 T * T^{19} ≤ T^{22}`!
  have hHier := eq_hierarchy hq
  have hq4 : (q : ℝ) ^ (4 : ℕ) ≤ bandT q := by
    simpa [Real.rpow_natCast] using hHier.1 4 (by norm_num) (by norm_num)
  have hq2 : (q : ℝ) ^ (2 : ℕ) ≤ bandT q := by
    simpa [Real.rpow_natCast] using hHier.1 2 (by norm_num) (by norm_num)
  have hT_ge5 : (5 : ℝ) ≤ bandT q := by
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) :=
      (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hL4 : (3 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
      have : (3 : ℝ) ≤ (bandL q : ℝ) :=
        (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
      exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ hL1 (by norm_num)))
    unfold bandT
    exact (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL4)
  have hcoeff1 : (bandT q) ^ (19 : ℕ) * ((q : ℝ) ^ (2 : ℕ) * bandT q) ≤ (bandT q) ^ (22 : ℕ) := by
    have hT_nn : 0 ≤ bandT q := by linarith only [hT_ge5]
    have h1' : (q : ℝ) ^ (2 : ℕ) * bandT q ≤ (bandT q) ^ (3 : ℕ) := by
      have ha : (q : ℝ) ^ (2 : ℕ) * bandT q ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right hq2 hT_nn
      have hb : bandT q * bandT q ≤ (bandT q) ^ (3 : ℕ) := by nlinarith only [hT_ge5]
      exact ha.trans hb
    have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ (bandT q) ^ (19 : ℕ))
    linarith only [h2', show (bandT q) ^ (19 : ℕ) * (bandT q) ^ (3 : ℕ) = (bandT q) ^ (22 : ℕ) by ring]
  have hcoeff2 : (bandT q) ^ (19 : ℕ) * (1 + 4 * (q : ℝ) ^ (4 : ℕ) * bandT q) ≤ (bandT q) ^ (22 : ℕ) := by
    have hT_nn : 0 ≤ bandT q := by linarith only [hT_ge5]
    have h1' : 1 + 4 * (q : ℝ) ^ (4 : ℕ) * bandT q ≤ (bandT q) ^ (3 : ℕ) := by
      have ha : (q : ℝ) ^ (4 : ℕ) * bandT q ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right hq4 hT_nn
      have hb : 1 + 4 * (bandT q * bandT q) ≤ (bandT q) ^ (3 : ℕ) := by nlinarith only [hT_ge5]
      linarith only [ha, hb]
    have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ (bandT q) ^ (19 : ℕ))
    linarith only [h2', show (bandT q) ^ (19 : ℕ) * (bandT q) ^ (3 : ℕ) = (bandT q) ^ (22 : ℕ) by ring]
  have hL1_nn := bandProjNorm_nonneg E S Ymat suppU z_lam
  have hL2_nn := bandProjNorm_nonneg E S Ymat suppU' z_mu
  have hN1_nn := dualNormK_nonneg hK z_lam
  have hN2_nn := dualNormK_nonneg hK z_mu
  have hcomb1 : |dotProduct z_lam (Ehat.V.mulVec x')| ≤
      (bandT q) ^ (22 : ℕ) * (bandProjNorm E S Ymat suppU z_lam + dualNormK E K z_lam) := by
    have hm := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (bandT q) ^ (19 : ℕ))
    have h3 : (bandT q) ^ (19 : ℕ) * ((q : ℝ) ^ (2 : ℕ) * bandT q * bandProjNorm E S Ymat suppU z_lam +
        (1 + 4 * (q : ℝ) ^ (4 : ℕ) * bandT q) * dualNormK E K z_lam) ≤
        (bandT q) ^ (22 : ℕ) * (bandProjNorm E S Ymat suppU z_lam + dualNormK E K z_lam) := by
      have ha := mul_le_mul_of_nonneg_right hcoeff1 hL1_nn
      have hb := mul_le_mul_of_nonneg_right hcoeff2 hN1_nn
      linarith only [ha, hb]
    exact h1.trans (hm.trans h3)
  have hcomb2 : |dotProduct z_mu (Ehat.V.mulVec (x - x'))| ≤
      (bandT q) ^ (22 : ℕ) * (bandProjNorm E S Ymat suppU' z_mu + dualNormK E K z_mu) := by
    have hm := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ (bandT q) ^ (19 : ℕ))
    have h3 : (bandT q) ^ (19 : ℕ) * ((q : ℝ) ^ (2 : ℕ) * bandT q * bandProjNorm E S Ymat suppU' z_mu +
        (1 + 4 * (q : ℝ) ^ (4 : ℕ) * bandT q) * dualNormK E K z_mu) ≤
        (bandT q) ^ (22 : ℕ) * (bandProjNorm E S Ymat suppU' z_mu + dualNormK E K z_mu) := by
      have ha := mul_le_mul_of_nonneg_right hcoeff1 hL2_nn
      have hb := mul_le_mul_of_nonneg_right hcoeff2 hN2_nn
      linarith only [ha, hb]
    exact h2.trans (hm.trans h3)
  rw [hsplit]
  have htri : |dotProduct (z_mu - z_lam) (Ehat.V.mulVec x') +
        dotProduct z_lam (Ehat.V.mulVec x') + dotProduct z_mu (Ehat.V.mulVec (x - x'))| ≤
      |dotProduct (z_mu - z_lam) (Ehat.V.mulVec x')| +
        |dotProduct z_lam (Ehat.V.mulVec x')| + |dotProduct z_mu (Ehat.V.mulVec (x - x'))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri, hcomb1, hcomb2]

/-- **Single-vector pairing with arbitrary (non-symmetric) prior (`eq:return`, Section 13.1)**:
for ANY `x ∈ H` with `extStarNorm E x ≤ R_x` (`R_x ≥ 0`), `K ≤ H`, `PosDefOnΛ E H`, and ANY
probability laws `lam, μ`:
`|m(μ) · V x| ≤ 10^{30} R_x costIb(H, K; lam, μ) / √d + 50 R_x N_H(m(lam)) + 51 R_x N_K(m(μ))`! -/
theorem eq_projection_single {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) (hH_pd : PosDefOnΛ E H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {lam μ : Fin d × Bool → ℝ} (hlam : IsProbVec lam) (hμ : IsProbVec μ)
    {x : Fin m → ℝ} (hxH : x ∈ H) {R_x : ℝ} (hRx : 0 ≤ R_x) (hx_norm : extStarNorm E x ≤ R_x) :
    |dotProduct (lawMean μ) (E.V.mulVec x)| ≤
      (10 : ℝ) ^ (30 : ℕ) * R_x * costIb E b H K lam μ / Real.sqrt (d : ℝ) +
      50 * R_x * dualNormK E H (lawMean lam) +
      51 * R_x * dualNormK E K (lawMean μ) := by
  have hK_pd : PosDefOnΛ E K := posDefOnΛ_mono hKH hH_pd
  by_cases hRx0 : R_x = 0
  · subst hRx0
    have hxV : E.V.mulVec x = 0 := funext fun j =>
      abs_eq_zero.mp (le_antisymm ((extOutputInf_le_iff le_rfl).mp ((le_max_left _ _).trans hx_norm) j) (abs_nonneg _))
    rw [hxV, dotProduct_zero, abs_zero]; simp
  · have hRx_pos : 0 < R_x := lt_of_le_of_ne hRx (Ne.symm hRx0)
    let x' : Fin m → ℝ := R_x⁻¹ • x
    have hx'H : x' ∈ H := H.smul_mem _ hxH
    have hx'_norm : extStarNorm E x' ≤ 1 := by
      dsimp only [x']; rw [(extStarNorm_props E).2.1, abs_of_pos (inv_pos.mpr hRx_pos)]
      exact (mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr hRx_pos.le)).trans_eq (inv_mul_cancel₀ hRx_pos.ne')
    obtain ⟨e', he'H, he'K, he'Λ, he'Pair⟩ := prop_local_single hd E hKH hb_lo hb1 hlam hx'H hx'_norm
    have hxe'_K : x' - e' ∈ K := by have := K.neg_mem he'K; simpa [neg_sub] using this
    have hxe'_Λ : extSeminorm E (x' - e') ≤ 51 := by
      rw [sub_eq_add_neg]
      have htri := (extSeminorm_props E).2.2.2.2.1 x' (-e')
      rw [(extSeminorm_props E).2.2.1] at htri
      have hx'Λ : extSeminorm E x' ≤ 1 := (le_max_right _ _).trans hx'_norm
      have he'Λ' : extSeminorm E e' ≤ 50 := he'Λ
      linarith only [htri, hx'Λ, he'Λ']
    have hsplit : dotProduct (lawMean μ) (E.V.mulVec x') =
        dotProduct (lawMean μ - lawMean lam) (E.V.mulVec e') +
        dotProduct (lawMean lam) (E.V.mulVec e') +
        dotProduct (lawMean μ) (E.V.mulVec (x' - e')) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]; ring
    have h1 := he'Pair hμ
    have h2 : |dotProduct (lawMean lam) (E.V.mulVec e')| ≤ 50 * dualNormK E H (lawMean lam) :=
      (abs_dotProduct_le_dualNormK hH_pd (lawMean lam) he'H).trans
        (mul_le_mul_of_nonneg_right he'Λ (dualNormK_nonneg hH_pd _))
    have h3 : |dotProduct (lawMean μ) (E.V.mulVec (x' - e'))| ≤ 51 * dualNormK E K (lawMean μ) :=
      (abs_dotProduct_le_dualNormK hK_pd (lawMean μ) hxe'_K).trans
        (mul_le_mul_of_nonneg_right hxe'_Λ (dualNormK_nonneg hK_pd _))
    have hbd' : |dotProduct (lawMean μ) (E.V.mulVec x')| ≤
        (10 : ℝ) ^ (30 : ℕ) * costIb E b H K lam μ / Real.sqrt (d : ℝ) +
        50 * dualNormK E H (lawMean lam) + 51 * dualNormK E K (lawMean μ) := by
      rw [hsplit]
      have htri : |dotProduct (lawMean μ - lawMean lam) (E.V.mulVec e') +
            dotProduct (lawMean lam) (E.V.mulVec e') + dotProduct (lawMean μ) (E.V.mulVec (x' - e'))| ≤
          |dotProduct (lawMean μ - lawMean lam) (E.V.mulVec e')| +
            |dotProduct (lawMean lam) (E.V.mulVec e')| + |dotProduct (lawMean μ) (E.V.mulVec (x' - e'))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, h1, h2, h3]
    have hscale : dotProduct (lawMean μ) (E.V.mulVec x) = R_x * dotProduct (lawMean μ) (E.V.mulVec x') := by
      dsimp only [x']
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hRx_pos.ne', one_mul]
    rw [hscale, abs_mul, abs_of_pos hRx_pos]
    have hmul := mul_le_mul_of_nonneg_left hbd' hRx_pos.le
    linarith only [hmul,
      show R_x * ((10 : ℝ) ^ (30 : ℕ) * costIb E b H K lam μ / Real.sqrt (d : ℝ) +
          50 * dualNormK E H (lawMean lam) + 51 * dualNormK E K (lawMean μ)) =
        (10 : ℝ) ^ (30 : ℕ) * R_x * costIb E b H K lam μ / Real.sqrt (d : ℝ) +
        50 * R_x * dualNormK E H (lawMean lam) + 51 * R_x * dualNormK E K (lawMean μ) by ring]

/-- Root extended space `(V = I, Λ = 0)` on `ℝ^d` (Section 12.1). -/
def rootExtSpace (d : ℕ) : ExtSpace d d where
  V := 1
  Λ := 0
  hΛ := Matrix.PosSemidef.zero
  hNorm := fun x hx => Or.inl (by simpa using hx)

lemma rootExtSpace_starNorm_le_one {d : ℕ} {v : Fin d → ℝ} (hv : v ∈ Cube d) :
    extStarNorm (rootExtSpace d) v ≤ 1 := by
  unfold extStarNorm rootExtSpace extSeminorm
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, Real.sqrt_zero]
  refine max_le ?_ zero_le_one
  rw [extOutputInf_le_iff zero_le_one]
  intro j
  have := hv j
  rw [Set.mem_Icc] at this
  exact abs_le.mpr this

lemma root_finrank_eq (d : ℕ) :
    Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ))) = d := by
  have h := (subspace_orth_split (bot_le : (⊥ : Submodule ℝ (Fin d → ℝ)) ≤ ⊤)).2.2.2.2.2.2
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_bot] at h
  omega

/-! ### Part 3: Deterministic Pre-Game Subdivision Tree (`SteinitzNode d`, Section 12.1) -/

/-- Complete input specification for one internal subdivision node of the deterministic tree. -/
structure NodeInput (d : ℕ) where
  m : ℕ
  E : ExtSpace d m
  K : Submodule ℝ (Fin m → ℝ)
  H : Submodule ℝ (Fin m → ℝ)
  hKH : K ≤ H
  hPosDef : PosDefOnΛ E K
  q : ℕ
  hq_eq : q = Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
  hq : IsLargeBandDim q
  hqd : q ≤ d
  n_v : ℕ
  hn_v : 1 ≤ n_v
  cols : Fin n_v → Fin m → ℝ
  hcols_H : ∀ j, cols j ∈ H
  R_in : ℝ
  hRin_nn : 0 ≤ R_in
  hRin_le : R_in ≤ 1 + 2 / (q : ℝ)
  hcols_norm : ∀ j, extStarNorm E (cols j) ≤ R_in
  colClass : Fin n_v → Fin 2
  h_star : DyadicScale
  /-- Parent band mesh `h_a` (or `1` at the root), used to guarantee nonincreasing primary-list scales. -/
  parentH : ℝ
  hparentH_pos : 0 < parentH
  hparentH_le1 : parentH ≤ 1
  /-- True iff this node is the root (`V = I, Λ = 0, K = ⊥`). -/
  isRoot : Bool
  hisRoot_spec : isRoot = true → (∀ (x : Fin m → ℝ), extStarNorm E x ≤ 1 → ∀ (μ : Fin d × Bool → ℝ), IsProbVec μ → |dotProduct (lawMean μ) (E.V.mulVec x)| ≤ 1)
  hnonRoot_pd : isRoot = false → PosDefOnΛ E H

/-- Pre-game deterministic large-band split data (`large_band_two_list_split`). -/
structure LargeBandSplitData {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands) where
  inList : Fin 2 → Finset (Fin n)
  hdisj : Disjoint (inList 0) (inList 1)
  hunion : inList 0 ∪ inList 1 = Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups
  hprev0 : β.1 = 0 → inList 1 = ∅
  hlist1_split : ∀ j ∈ inList 1,
    0 < β.1 ∧ data.groupOf j ∈ (D.bands β).groups ∧ (D.bands β).winStart + 1200 ≤ (bandBin q (data.nPre (data.groupOf j)) : ℤ)
  hgrp_size : ∀ ℓ i, i ∈ (D.bands β).groups → ((inList ℓ).filter fun j => data.groupOf j = i).Nonempty →
    (data.nPre i : ℝ) / 8 ≤ (((inList ℓ).filter fun j => data.groupOf j = i).card : ℝ)
  R' : Fin 2 → Matrix (Fin n) (Fin data.k) ℝ
  hR'_diag : ∀ ℓ j b, data.groupOf j ≠ data.blockOf b → R' ℓ j b = 0
  hR'_supp : ∀ ℓ j b, j ∉ inList ℓ → R' ℓ j b = 0
  hR'_entry : ∀ ℓ j b, |R' ℓ j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ)
  availBlk : Fin 2 → Finset (Fin data.k)
  havail_eq : ∀ ℓ : Fin 2, availBlk ℓ = Finset.univ.filter fun b =>
    data.blockOf b ∈ (D.bands β).groups ∧
      (ℓ = 0 ∨ (0 < β.1 ∧ (D.bands β).winStart + 1200 ≤ (bandBin q (data.nPre (data.blockOf b)) : ℤ)))
  hImpl : ∀ (ℓ : Fin 2) (u : Fin data.k → ℝ), (∀ b, b ∉ availBlk ℓ → u b = 0) →
    l2Norm (fun b : Fin data.k => (∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' ℓ j b' * u b')) - u b) +
    l2Norm (fun c : Fin q => ∑ j ∈ inList ℓ, (data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)) *
      (∑ b' : Fin data.k, R' ℓ j b' * u b')) ≤ (bandM q) ^ (-1100 : ℝ) * l2Norm u
  hR'_l1 : ∀ (ℓ : Fin 2) (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
    ∑ j ∈ inList ℓ, |∑ b : Fin data.k, R' ℓ j b * u b| ≤ 2 * l2Norm u

/-- Pre-game deterministic small-band child setup (`IsLargeBandDim r_β` with `r_β < 2 * bandB q`). -/
structure SmallChildSetup {d m q n : ℕ} (Ehat : ExtSpace d m)
    {H_e H_a : Submodule ℝ (Fin m → ℝ)}
    (vHat : Fin n → Fin m → ℝ)
    (bandCols : Finset (Fin n)) (isSlow : Fin n → Bool)
    (h_a : ℝ) (lam_a : ℝ) (r_β : ℕ) where
  hr_large : IsLargeBandDim r_β
  hr_lt : r_β < 2 * bandB q
  hr_eq : r_β = Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e)
  childCoord : (Fin m → ℝ) →ₗ[ℝ] (Fin r_β → ℝ)
  childS : (Fin r_β → ℝ) →ₗ[ℝ] (Fin m → ℝ)
  hchildCoord_ker : ∀ w ∈ H_e, childCoord w = 0
  hchildS_mem : ∀ c, childS c ∈ H_a
  hchildCoord_S : ∀ c, childCoord (childS c) = c
  hchildS_mod : ∀ x ∈ H_a, childS (childCoord x) - x ∈ H_e
  hchildCoord_bd : ∀ j ∈ bandCols, l2NormSq (childCoord (vHat j)) ≤ (r_β : ℝ)
  hchildS_norm : ∀ c, extStarNorm Ehat (childS c) ≤ 2 * Real.sqrt (r_β : ℝ) * l2Norm c
  eBand : Fin bandCols.card ↪ Fin n
  heBand_img : Finset.univ.image eBand = bandCols
  childData0 : TwoClassExtraction r_β bandCols.card (bandEps r_β) (bandT r_β) (bandP r_β)
    (fun u => childCoord (vHat (eBand u))) (fun u => if isSlow (eBand u) then 1 else 0)
  i_cut : ℕ
  hi_cut : i_cut ≤ childData0.m
  hret_eq : (Finset.univ \ (if h_a = 1 then ∅ else
    Finset.univ.filter fun u : Fin bandCols.card =>
      (childData0.nPre (childData0.groupOf u) : ℝ) < (bandM q) ^ (-50 : ℝ) / lam_a)) =
    Finset.univ.filter (fun u : Fin bandCols.card => i_cut ≤ (childData0.groupOf u).1)

/-- Retained indices `retIdx = {u | i_cut ≤ (childData0.groupOf u).1}` of a `SmallChildSetup`. -/
abbrev SmallChildSetup.retIdx {d m q n : ℕ} {Ehat : ExtSpace d m}
    {H_e H_a : Submodule ℝ (Fin m → ℝ)} {vHat : Fin n → Fin m → ℝ}
    {bandCols : Finset (Fin n)} {isSlow : Fin n → Bool} {h_a lam_a : ℝ} {r_β : ℕ}
    (S : SmallChildSetup (q := q) Ehat (H_e := H_e) (H_a := H_a) vHat bandCols isSlow h_a lam_a r_β) :
    Finset (Fin bandCols.card) :=
  Finset.univ.filter fun u : Fin bandCols.card => S.i_cut ≤ (S.childData0.groupOf u).1

/-- Complete non-recursive pre-game data at one internal node `inp : NodeInput d`. -/
structure NodeCore (d : ℕ) (inp : NodeInput d) where
  l : ℕ
  hl_lo : 2 ^ l ≤ inp.q
  hl_hi : inp.q < 2 ^ (l + 1)
  coord : (Fin inp.m → ℝ) →ₗ[ℝ] (Fin inp.q → ℝ)
  S : (Fin inp.q → ℝ) →ₗ[ℝ] (Fin inp.m → ℝ)
  hcoord_ker : ∀ w ∈ inp.K, coord w = 0
  hS_mem : ∀ c, S c ∈ inp.H
  hcoord_S : ∀ c, coord (S c) = c
  hS_mod : ∀ x ∈ inp.H, S (coord x) - x ∈ inp.K
  hcoord_bd : ∀ j : Fin inp.n_v, l2NormSq (coord (inp.cols j)) ≤ (inp.q : ℝ)
  hS_norm : ∀ c, extStarNorm inp.E (S c) ≤ 2 * Real.sqrt (inp.q : ℝ) * l2Norm c
  data : TwoClassExtraction inp.q inp.n_v (bandEps inp.q) (bandT inp.q) (bandP inp.q)
    (fun j => coord (inp.cols j)) inp.colClass
  hk_le : data.k ≤ 2 * inp.q
  Ymat : Matrix (Fin inp.q) (Fin data.k) ℝ
  hY_eq : ∀ c a, Ymat c a = ∑ j : Fin inp.n_v, coord (inp.cols j) c * data.R j a
  hY_op : ∀ z : Fin data.k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (inp.q : ℝ) * l2Norm z
  Ehat : ExtSpace d (inp.m + data.k)
  hEhat_eq : Ehat = augExtSpace inp.E S Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  vHat : Fin inp.n_v → Fin (inp.m + data.k) → ℝ
  hvHat_eq : ∀ j, vHat j = augJoin (inp.cols j - S (coord (inp.cols j))) (fun a => data.Z a j)
  hvHat_norm : ∀ j, extStarNorm Ehat (vHat j) ≤ inp.R_in + 1 / (inp.q : ℝ)
  D : BandDecomp data
  hnumBands_pos : 0 < D.numBands
  /-- Distinguished class `1` band-size bound (from `breakBin = some (bandBin q (2 * m_dist))`). -/
  hdist_band_size :
    let distSet : Finset (Fin inp.n_v) := Finset.univ.filter fun j => inp.colClass j = 1
    ∀ j ∈ distSet, ∀ β : Fin D.numBands, data.groupOf j ∈ (D.bands β).groups →
      (((Finset.univ.filter fun j' : Fin inp.n_v => data.groupOf j' ∈ (D.bands β).groups).card : ℝ) ≤
        8 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 1) * (distSet.card : ℝ))
  /-- First band spacing `bandMeshH q a_0 ≤ inp.parentH`! -/
  hfirst_mesh_le : bandMeshH inp.q (D.bands ⟨0, hnumBands_pos⟩).winStart ≤ inp.parentH
  /-- Per-band slow indicator: `true` for groups with `bin < e - 1200` on nonfinal bands, `false` on final band. -/
  isSlowBand : Fin D.numBands → Fin inp.n_v → Bool
  hisSlow_def : ∀ β j, isSlowBand β j =
    match (D.bands β).nextStart with
    | some e => decide ((bandBin inp.q (data.nPre (data.groupOf j)) : ℤ) < e - 1200)
    | none => false
  /-- Large-band split data for every large band `β`. -/
  largeSplit : ∀ β : Fin D.numBands, (D.bands β).isLarge = true → LargeBandSplitData data D β
  /-- Small-band child setup for every small band `β` whose rank satisfies `IsLargeBandDim r_β`. -/
  smallSetup : ∀ β : Fin D.numBands,
    (D.bands β).isLarge = false → IsLargeBandDim (∑ i ∈ (D.bands β).groups, data.r i) →
    SmallChildSetup (q := inp.q) Ehat
      (H_e := augSubspace inp.K (coordSubspace (bandSuppE D β)))
      (H_a := augSubspace inp.K (coordSubspace (bandSuppA D β)))
      vHat (Finset.univ.filter fun j => data.groupOf j ∈ (D.bands β).groups)
      (isSlowBand β) (bandMeshH inp.q (D.bands β).winStart) (bandMeshLam inp.q (D.bands β).winStart)
      (∑ i ∈ (D.bands β).groups, data.r i)

/-- Effective exit dyadic scale `h_* ∨ h_e` (or `h_*` at final band) for band `β` of `core`. -/
def NodeCore.bandExitScale {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) (β : Fin core.D.numBands) :
    DyadicScale :=
  match (core.D.bands β).nextStart with
  | some e => inp.h_star.coarser (.dyadic (bandMeshExpH inp.q e))
  | none => inp.h_star

/-- Effective entry dyadic scale `h_* ∨ h_a` for band `β` of `core`. -/
def NodeCore.bandEntryScale {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) (β : Fin core.D.numBands) :
    DyadicScale :=
  inp.h_star.coarser (.dyadic (bandMeshExpH inp.q (core.D.bands β).winStart))

/-- Effective boundary dyadic scale `h_* ∨ s_e` (or `h_*` at final band) for band `β` of `core`. -/
def NodeCore.bandBdryScale {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) (β : Fin core.D.numBands) :
    DyadicScale :=
  match (core.D.bands β).nextStart with
  | some e => inp.h_star.coarser (.dyadic (bandMeshExpS inp.q e))
  | none => inp.h_star

/-- Child `NodeInput d` for a small band `β` with `IsLargeBandDim r_β` and `1 ≤ retIdx.card`. -/
noncomputable def NodeCore.mkChildInput {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) : NodeInput d where
  m := inp.m + core.data.k
  E := core.Ehat
  K := augSubspace inp.K (coordSubspace (bandSuppE core.D β))
  H := augSubspace inp.K (coordSubspace (bandSuppA core.D β))
  hKH := augSubspace_mono le_rfl (coordSubspace_mono (by
    have h := bandSupp_inclusions inp.hq core.D β; exact h.2.1.trans h.2.2.1))
  hPosDef := by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  q := ∑ i ∈ (core.D.bands β).groups, core.data.r i
  hq_eq := (core.smallSetup β hSmall hBig).hr_eq
  hq := (core.smallSetup β hSmall hBig).hr_large
  hqd := by
    let S := core.smallSetup β hSmall hBig
    set r_β := ∑ i ∈ (core.D.bands β).groups, core.data.r i
    have hr_lt_q : r_β < inp.q := by
      have h2B := (eq_hierarchy inp.hq).2.2.2.1
      have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
      have hq4 : (inp.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp.q : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      exact_mod_cast lt_of_le_of_lt (by exact_mod_cast S.hr_lt.le : (r_β : ℝ) ≤ (2 * bandB inp.q : ℝ)) (h2B.trans_le hq4)
    exact hr_lt_q.le.trans inp.hqd
  n_v := (core.smallSetup β hSmall hBig).retIdx.card
  hn_v := hRet
  cols := fun u => core.vHat ((core.smallSetup β hSmall hBig).eBand
    (((core.smallSetup β hSmall hBig).retIdx.orderEmbOfFin rfl).toEmbedding u))
  hcols_H := fun u => by
    let S := core.smallSetup β hSmall hBig
    let eRet := (S.retIdx.orderEmbOfFin rfl).toEmbedding
    have hmem_band : S.eBand (eRet u) ∈ Finset.univ.filter fun j => core.data.groupOf j ∈ (core.D.bands β).groups :=
      (Finset.ext_iff.mp S.heBand_img (S.eBand (eRet u))).mp (Finset.mem_image_of_mem S.eBand (Finset.mem_univ _))
    have hgrp := (Finset.mem_filter.mp hmem_band).2
    rw [core.hvHat_eq]
    refine augJoin_mem_augSubspace.mpr ⟨?_, ?_⟩
    · have hneg := inp.K.neg_mem (core.hS_mod _ (inp.hcols_H (S.eBand (eRet u))))
      rw [neg_sub] at hneg; exact hneg
    · intro a ha
      have hlt_cut : (bandBin inp.q (core.data.nPre (core.data.blockOf a)) : ℤ) < (core.D.bands β).winStart := by
        simp [bandSuppA, bandCutSupp] at ha; exact ha
      have hge_cut := core.D.bin_ge_start β _ hgrp
      have hlt_nPre : core.data.nPre (core.data.blockOf a) < core.data.nPre (core.data.groupOf (S.eBand (eRet u))) := by
        by_contra hge; push Not at hge
        have hbin_ge : bandBin inp.q (core.data.nPre (core.data.groupOf (S.eBand (eRet u)))) ≤
            bandBin inp.q (core.data.nPre (core.data.blockOf a)) :=
          Nat.div_le_div_right (Nat.log_mono_right hge)
        omega
      have hlt_idx : (core.data.blockOf a).1 < (core.data.groupOf (S.eBand (eRet u))).1 := by
        by_contra hge; push Not at hge
        have := core.data.nPre_mono (show core.data.groupOf (S.eBand (eRet u)) ≤ core.data.blockOf a from hge)
        omega
      exact core.data.Z_lower_tri a (S.eBand (eRet u)) hlt_idx
  R_in := inp.R_in + 1 / (inp.q : ℝ)
  hRin_nn := add_nonneg inp.hRin_nn (by positivity)
  hRin_le := by
    let S := core.smallSetup β hSmall hBig
    set r_β := ∑ i ∈ (core.D.bands β).groups, core.data.r i
    have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 0 < inp.q)
    have hr_pos : (0 : ℝ) < (r_β : ℝ) := by have := q_pos_of_largeBandDim S.hr_large; exact_mod_cast (by omega : 0 < r_β)
    have h2B := (eq_hierarchy inp.hq).2.2.2.1
    have hq_big : (1000 : ℝ) ≤ (inp.q : ℝ) := by
      have hL := bandL_ge_two_pow_30 inp.hq
      have h1 := (two_pow_bandL_bounds (q_pos_of_largeBandDim inp.hq)).1
      have h2 : (10 : ℝ) ≤ (bandL inp.q : ℝ) - 2 := by
        have : (12 : ℝ) ≤ (bandL inp.q : ℝ) := by exact_mod_cast ((by norm_num : 12 ≤ 2 ^ 30).trans hL)
        linarith only [this]
      exact (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans h1)
    have hq34 : (2 : ℝ) ≤ (inp.q : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (inp.q : ℝ) := by linarith only [hq_big]
      have h2 : (2 : ℝ) ^ (3 : ℕ) ≤ (inp.q : ℝ) ^ (3 / 4 : ℝ) := by
        have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
          show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
        exact h3
      linarith only [h2, show (2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) by norm_num]
    have h3r : 3 * (r_β : ℝ) ≤ 2 * (inp.q : ℝ) := by
      have hr_lt_q4 : (r_β : ℝ) < (inp.q : ℝ) ^ (1 / 4 : ℝ) := lt_of_le_of_lt (by exact_mod_cast S.hr_lt.le) h2B
      have hprod : 2 * (inp.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp.q : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hq34 (by positivity : 0 ≤ (inp.q : ℝ) ^ (1 / 4 : ℝ))
        rw [← Real.rpow_add hq_pos, show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hmul
        exact hmul
      linarith only [hr_lt_q4, hprod]
    have hdiv : 3 / (inp.q : ℝ) ≤ 2 / (r_β : ℝ) := by
      rw [div_le_div_iff₀ hq_pos hr_pos]; linarith only [h3r]
    have hsum : 2 / (inp.q : ℝ) + 1 / (inp.q : ℝ) = 3 / (inp.q : ℝ) := by ring
    linarith only [inp.hRin_le, hdiv, hsum]
  hcols_norm := fun u => core.hvHat_norm ((core.smallSetup β hSmall hBig).eBand
    (((core.smallSetup β hSmall hBig).retIdx.orderEmbOfFin rfl).toEmbedding u))
  colClass := fun u => if core.isSlowBand β ((core.smallSetup β hSmall hBig).eBand
    (((core.smallSetup β hSmall hBig).retIdx.orderEmbOfFin rfl).toEmbedding u)) then 1 else 0
  h_star := core.bandExitScale β
  parentH := bandMeshH inp.q (core.D.bands β).winStart
  hparentH_pos := by rw [bandMeshH_eq_dyadic]; positivity
  hparentH_le1 := min_le_left _ _
  isRoot := false
  hisRoot_spec := fun h => nomatch h
  hnonRoot_pd := fun _ => by
    rw [core.hEhat_eq]
    exact posDefOnΛ_aug inp.E inp.hPosDef _ core.S core.Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)

/-- Optional child `NodeInput d` for band `β` of `core` (`some` iff small band, `IsLargeBandDim r_β`,
and `1 ≤ retIdx.card`). -/
noncomputable def NodeCore.childInput {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) : Option (NodeInput d) :=
  let _ := Classical.propDecidable
  if hSmall : (core.D.bands β).isLarge = false then
    if hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i) then
      if hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card then
        some (core.mkChildInput β hSmall hBig hRet)
      else none
    else none
  else none

/-- **The deterministic pre-game subdivision tree (`SteinitzNode d`, Section 12.1)**:
a clean indexed inductive type with ZERO dependent casts! -/
inductive SteinitzNode (d : ℕ) : NodeInput d → Type where
  | mk {inp : NodeInput d} (core : NodeCore d inp)
      (children : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → SteinitzNode d cinp) :
      SteinitzNode d inp

/-- Helper: build `NodeCore d inp` from ANY `TwoClassExtraction` whose groups obey the
parent-mesh condition `∀ i, M(q)^{1001 + W(q)} / nPre i ≤ inp.parentH ∨ inp.parentH = 1`. -/
theorem exists_nodeCore {d : ℕ} (inp : NodeInput d)
    (coord : (Fin inp.m → ℝ) →ₗ[ℝ] (Fin inp.q → ℝ))
    (S : (Fin inp.q → ℝ) →ₗ[ℝ] (Fin inp.m → ℝ))
    (hcoord_ker : ∀ w ∈ inp.K, coord w = 0)
    (hS_mem : ∀ c, S c ∈ inp.H)
    (hcoord_S : ∀ c, coord (S c) = c)
    (hS_mod : ∀ x ∈ inp.H, S (coord x) - x ∈ inp.K)
    (hcoord_bd : ∀ j : Fin inp.n_v, l2NormSq (coord (inp.cols j)) ≤ (inp.q : ℝ))
    (hS_norm : ∀ c, extStarNorm inp.E (S c) ≤ 2 * Real.sqrt (inp.q : ℝ) * l2Norm c)
    (data : TwoClassExtraction inp.q inp.n_v (bandEps inp.q) (bandT inp.q) (bandP inp.q)
      (fun j => coord (inp.cols j)) inp.colClass)
    (hmesh_in : ∀ i : Fin data.m,
      (bandM inp.q) ^ ((1001 + bandW inp.q : ℕ) : ℝ) / (data.nPre i : ℝ) ≤ inp.parentH ∨ inp.parentH = 1) :
    Nonempty (NodeCore d inp) := by
  classical
  have hq2 := q_pos_of_largeBandDim inp.hq
  have hq_pos : (0 : ℝ) < (inp.q : ℝ) := by exact_mod_cast (by omega : 0 < inp.q)
  let l : ℕ := Nat.log 2 inp.q
  have hl_lo : 2 ^ l ≤ inp.q := Nat.pow_log_le_self 2 (by omega)
  have hl_hi : inp.q < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two inp.q
  have hk_le : data.k ≤ 2 * inp.q := twoClass_k_le_two_q inp.hq data
  let Ymat : Matrix (Fin inp.q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ j : Fin inp.n_v, coord (inp.cols j) c * data.R j a
  have hY_op : ∀ z : Fin data.k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (inp.q : ℝ) * l2Norm z :=
    twoClass_Ymat_op_le hcoord_bd data hk_le
  let Ehat := augExtSpace inp.E S Ymat (bandAugWPen inp.q) (bandAugWPen_pos inp.hq)
  let vHat : Fin inp.n_v → Fin (inp.m + data.k) → ℝ := fun j =>
    augJoin (inp.cols j - S (coord (inp.cols j))) (fun a => data.Z a j)
  have hvHat_props := band_aug_lift_props inp.hq inp.E inp.hKH S hS_norm inp.cols inp.hcols_H
    inp.hRin_nn inp.hcols_norm coord hS_mod data
  -- Prescribed break bin for distinguished class `1`:
  let distSet : Finset (Fin inp.n_v) := Finset.univ.filter fun j => inp.colClass j = 1
  let breakBin : Option ℕ := if distSet.card = 0 then none else some (bandBin inp.q (2 * distSet.card))
  obtain ⟨D, hD_break, hD_head⟩ := build_band_decomp inp.hq data breakBin
  -- Nonempty `D.numBands` since `1 ≤ inp.n_v`:
  have hnumBands_pos : 0 < D.numBands := by
    let j0 : Fin inp.n_v := ⟨0, inp.hn_v⟩
    exact Fin.pos (D.bandOf (data.groupOf j0))
  -- Prove `hdist_band_size` from `hD_break` + `data.nPre_le_classCard` + `data.sum_card_le_four`!
  have hdist_band_size : ∀ j ∈ distSet, ∀ β : Fin D.numBands, data.groupOf j ∈ (D.bands β).groups →
      (((Finset.univ.filter fun j' : Fin inp.n_v => data.groupOf j' ∈ (D.bands β).groups).card : ℝ) ≤
        8 * (bandM inp.q) ^ ((bandW inp.q : ℝ) + 1) * (distSet.card : ℝ)) := by
    intro j hj β hβ
    have hdist_pos : 1 ≤ distSet.card := Finset.card_pos.mpr ⟨j, hj⟩
    have hbb : breakBin = some (bandBin inp.q (2 * distSet.card)) := by
      dsimp only [breakBin]; rw [ite_eq_right (by omega)]
    have hcls_j : data.grpClass (data.groupOf j) = 1 := by
      rw [← data.colClass_eq j]; exact (Finset.mem_filter.mp hj).2
    have hnPre_le : data.nPre (data.groupOf j) ≤ 2 * distSet.card := by
      have h1 := data.nPre_le_classCard (data.groupOf j)
      rwa [hcls_j] at h1
    have hbin_j : bandBin inp.q (data.nPre (data.groupOf j)) ≤ bandBin inp.q (2 * distSet.card) :=
      Nat.div_le_div_right (Nat.log_mono_right hnPre_le)
    have hbin_all := hD_break (bandBin inp.q (2 * distSet.card)) hbb β ⟨data.groupOf j, hβ, hbin_j⟩
    have hM_pos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
    have hM_gt1 : 1 < bandM inp.q := by
      unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
    let N_max : ℕ := Nat.floor ((bandM inp.q) ^ ((bandBin inp.q (2 * distSet.card) + bandW inp.q + 1 : ℕ) : ℝ))
    have hnPre_all : ∀ i ∈ (D.bands β).groups, data.nPre i ≤ N_max := fun i hi => by
      have h1 := (bandBin_bounds inp.hq (data.nPre_pos i)).2
      have h2 : (data.nPre i : ℝ) < (bandM inp.q) ^ ((bandBin inp.q (2 * distSet.card) + bandW inp.q + 1 : ℕ) : ℝ) :=
        h1.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast Nat.add_le_add_right (hbin_all i hi) 1))
      exact Nat.le_floor h2.le
    have hcard_eq : (Finset.univ.filter fun j' : Fin inp.n_v => data.groupOf j' ∈ (D.bands β).groups).card =
        ∑ i ∈ (D.bands β).groups, data.grpCard i := by
      rw [Finset.card_eq_sum_card_fiberwise (f := data.groupOf)
        (s := Finset.univ.filter fun j' : Fin inp.n_v => data.groupOf j' ∈ (D.bands β).groups) (t := (D.bands β).groups)
        (fun j' hj' => (Finset.mem_filter.mp hj').2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [data.grpCard_eq i]; congr 1; ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
    have hsub_N : (D.bands β).groups ⊆ Finset.univ.filter fun i : Fin data.m => data.nPre i ≤ N_max :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnPre_all i hi⟩
    have hsum4 : ((Finset.univ.filter fun j' : Fin inp.n_v => data.groupOf j' ∈ (D.bands β).groups).card : ℝ) ≤ 4 * (N_max : ℝ) := by
      rw [hcard_eq, Nat.cast_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ => Nat.cast_nonneg _).trans
        (data.sum_card_le_four N_max)
    have hN_le : (N_max : ℝ) ≤ (bandM inp.q) ^ ((bandW inp.q : ℝ) + 1) * (2 * (distSet.card : ℝ)) := by
      have hfl : (N_max : ℝ) ≤ (bandM inp.q) ^ ((bandBin inp.q (2 * distSet.card) + bandW inp.q + 1 : ℕ) : ℝ) :=
        Nat.floor_le (by positivity)
      have hpow_split : (bandM inp.q) ^ ((bandBin inp.q (2 * distSet.card) + bandW inp.q + 1 : ℕ) : ℝ) =
          (bandM inp.q) ^ ((bandW inp.q : ℝ) + 1) * (bandM inp.q) ^ (bandBin inp.q (2 * distSet.card) : ℝ) := by
        rw [← Real.rpow_add hM_pos]; congr 1; push_cast; ring
      have h2m := (bandBin_bounds inp.hq (by omega : 1 ≤ 2 * distSet.card)).1
      rw [Nat.cast_mul, Nat.cast_ofNat] at h2m
      exact hfl.trans (hpow_split.le.trans (mul_le_mul_of_nonneg_left h2m (by positivity)))
    linarith only [hsum4, hN_le]
  -- Prove `hfirst_mesh_le : bandMeshH inp.q (D.bands ⟨0, hnumBands_pos⟩).winStart ≤ inp.parentH`:
  have hfirst_mesh_le : bandMeshH inp.q (D.bands ⟨0, hnumBands_pos⟩).winStart ≤ inp.parentH := by
    obtain ⟨i0, _, hi0_lt⟩ := hD_head ⟨0, hnumBands_pos⟩
    rcases hmesh_in i0 with hle | h1
    · have hM_pos : 0 < bandM inp.q := Real.rpow_pos_of_pos (by norm_num) _
      have hM_gt1 : 1 < bandM inp.q := by
        unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by have := bandL_ge_10_pow_100 inp.hq; positivity : (0 : ℝ) < (bandL inp.q : ℝ) ^ (8 : ℕ))
      have hni0_pos : (0 : ℝ) < (data.nPre i0 : ℝ) := by exact_mod_cast data.nPre_pos i0
      have hni0_lt := (bandBin_bounds inp.hq (data.nPre_pos i0)).2
      have hbin_le : ((bandBin inp.q (data.nPre i0) + 1 : ℕ) : ℝ) ≤
          ((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ) + (bandW inp.q : ℝ) := by
        have : (bandBin inp.q (data.nPre i0) : ℤ) + 1 ≤ (D.bands ⟨0, hnumBands_pos⟩).winStart + (bandW inp.q : ℤ) := by omega
        exact_mod_cast this
      have hni0_le_M : (data.nPre i0 : ℝ) ≤ (bandM inp.q) ^ (((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ) + (bandW inp.q : ℝ)) :=
        hni0_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hM_gt1.le hbin_le)
      have hdiv_le : (bandM inp.q) ^ (1000 - ((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ)) ≤
          (bandM inp.q) ^ ((1001 + bandW inp.q : ℕ) : ℝ) / (data.nPre i0 : ℝ) := by
        rw [le_div_iff₀ hni0_pos]
        calc (bandM inp.q) ^ (1000 - ((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ)) * (data.nPre i0 : ℝ)
            ≤ (bandM inp.q) ^ (1000 - ((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ)) *
                (bandM inp.q) ^ (((D.bands ⟨0, hnumBands_pos⟩).winStart : ℝ) + (bandW inp.q : ℝ)) :=
              mul_le_mul_of_nonneg_left hni0_le_M (by positivity)
          _ = (bandM inp.q) ^ ((1000 : ℝ) + (bandW inp.q : ℝ)) := by
              rw [← Real.rpow_add hM_pos]; congr 1; ring
          _ ≤ (bandM inp.q) ^ ((1001 + bandW inp.q : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by push_cast; linarith only [])
      exact (min_le_right _ _).trans (hdiv_le.trans hle)
    · rw [h1]; exact min_le_left _ _
  -- Build per-band `isSlowBand`, `largeSplit`, and `smallSetup`!
  let isSlowBand : Fin D.numBands → Fin inp.n_v → Bool := fun β j =>
    match (D.bands β).nextStart with
    | some e => decide ((bandBin inp.q (data.nPre (data.groupOf j)) : ℤ) < e - 1200)
    | none => false
  have hlarge_ex : ∀ β : Fin D.numBands, (D.bands β).isLarge = true → Nonempty (LargeBandSplitData data D β) := by
    intro β _
    let hasPrev : Bool := decide (0 < β.1)
    have hprev_nn : hasPrev = true → 0 ≤ (D.bands β).winStart := fun hp => by
      have hpos : 0 < β.1 := of_decide_eq_true hp
      have hprev : β.1 - 1 < D.numBands := by have := β.2; omega
      have hst := (D.winStart_step ⟨β.1 - 1, hprev⟩ (by dsimp only; have := β.2; omega)).2
      have hEq : (⟨β.1 - 1 + 1, by have := β.2; omega⟩ : Fin D.numBands) = β := Fin.ext (by dsimp only; omega)
      rwa [hEq] at hst
    obtain ⟨inList, hdisj, hunion, hprev0, hlist1, hsz, hImpl, hR'_l1⟩ :=
      large_band_two_list_split inp.hq data D β hasPrev hprev_nn
    let a : ℤ := (D.bands β).winStart
    let isSplitGrp : Fin data.m → Bool := fun i =>
      hasPrev && decide (i ∈ (D.bands β).groups ∧ a + 1200 ≤ (bandBin inp.q (data.nPre i) : ℤ))
    let R' : Fin 2 → Matrix (Fin inp.n_v) (Fin data.k) ℝ := fun ℓ =>
      Matrix.of fun j b =>
        if j ∈ inList ℓ then (if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1) * data.R j b else 0
    let availBlk : Fin 2 → Finset (Fin data.k) := fun ℓ =>
      Finset.univ.filter fun b => data.blockOf b ∈ (D.bands β).groups ∧
        (ℓ = 0 ∨ (0 < β.1 ∧ (D.bands β).winStart + 1200 ≤ (bandBin inp.q (data.nPre (data.blockOf b)) : ℤ)))
    refine ⟨{
      inList := inList
      hdisj := hdisj
      hunion := hunion
      hprev0 := fun h0 => hprev0 (by dsimp only [hasPrev]; simp [h0])
      hlist1_split := fun j hj => by
        have h1 := hlist1 j hj
        dsimp only [isSplitGrp, hasPrev, a] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2⟩
      hgrp_size := fun ℓ i hi hne => by
        by_cases hsp : isSplitGrp i = true
        · exact (hsz i hi).1 hsp ℓ |>.1
        · have hsp_f : isSplitGrp i = false := Bool.eq_false_iff.mpr hsp
          have h0 : (inList 0).filter (fun j => data.groupOf j = i) = Finset.univ.filter (fun j => data.groupOf j = i) :=
            (hsz i hi).2 hsp_f
          have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by
            rcases ℓ with ⟨v, hv⟩; interval_cases v
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hℓ_cases with rfl | rfl
          · rw [h0, ← data.grpCard_eq i]
            have hbd := (data.nPre_card_bounds i).1
            have hn_nn : (0 : ℝ) ≤ (data.nPre i : ℝ) := Nat.cast_nonneg _
            linarith only [hbd, hn_nn]
          · exfalso
            obtain ⟨j, hj⟩ := hne
            have hj1 := (Finset.mem_filter.mp hj).1
            have hjg := (Finset.mem_filter.mp hj).2
            have h1 := hlist1 j hj1
            rw [hjg] at h1; exact hsp h1
      R' := R'
      hR'_diag := fun ℓ j b hne => by
        dsimp only [R', Matrix.of_apply]
        by_cases hj : j ∈ inList ℓ
        · rw [ite_eq_left hj, data.R_block_diag j b hne.symm, mul_zero]
        · rw [ite_eq_right hj]
      hR'_supp := fun ℓ j b hnot => by dsimp only [R', Matrix.of_apply]; rw [ite_eq_right hnot]
      hR'_entry := fun ℓ j b => by
        dsimp only [R', Matrix.of_apply]
        by_cases hj : j ∈ inList ℓ
        · rw [ite_eq_left hj]
          have hR_bd : |data.R j b| ≤ 2 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ) := by
            let u : Fin data.k → ℝ := Pi.single b 1
            have hu_supp : ∀ b', data.blockOf b' ≠ data.blockOf b → u b' = 0 := fun b' hne =>
              Pi.single_eq_of_ne (fun h => hne (congrArg data.blockOf h)) 1
            have h1 := data.R_linf (data.blockOf b) u hu_supp j
            have hlhs : ∑ a : Fin data.k, data.R j a * u a = data.R j b := by
              rw [Finset.sum_eq_single b (fun a _ hne => by simp [u, Pi.single_eq_of_ne hne])
                (fun hb => (hb (Finset.mem_univ b)).elim)]
              simp [u]
            have hu_n : l2Norm u = 1 := by
              unfold l2Norm l2NormSq u
              rw [Finset.sum_eq_single b (fun a _ hne => by simp [Pi.single_eq_of_ne hne])
                (fun hb => (hb (Finset.mem_univ b)).elim)]
              simp
            rw [hlhs, hu_n, mul_one] at h1; exact h1
          have hfac_le : |(if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1)| ≤ 2 := by
            split_ifs <;> norm_num
          rw [abs_mul]
          have hP_nn : 0 ≤ Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ) := by
            unfold bandP; positivity
          calc |(if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1)| * |data.R j b|
              ≤ 2 * (2 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ)) :=
                mul_le_mul hfac_le hR_bd (abs_nonneg _) (by norm_num)
            _ ≤ 8 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ) := by
                have h4 : 2 * (2 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ)) =
                    4 * (Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ)) := by ring
                have h8 : 8 * Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ) =
                    8 * (Real.sqrt (inp.q : ℝ) * bandP inp.q / (data.nPre (data.blockOf b) : ℝ)) := by ring
                linarith only [hP_nn, h4, h8]
        · rw [ite_eq_right hj, abs_zero]; unfold bandP; positivity
      availBlk := availBlk
      havail_eq := fun _ => rfl
      hImpl := fun ℓ u hu => hImpl ℓ u fun b hb => hu b (by
        intro hmem; apply hb
        have h1 := (Finset.mem_filter.mp hmem).2
        refine ⟨h1.1, h1.2.elim Or.inl fun h2 => Or.inr ?_⟩
        dsimp only [isSplitGrp, hasPrev, a]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h2.1, h1.1, h2.2⟩)
      hR'_l1 := hR'_l1 }⟩
  let largeSplit : ∀ β : Fin D.numBands, (D.bands β).isLarge = true → LargeBandSplitData data D β :=
    fun β h => Classical.choice (hlarge_ex β h)
  have hsmall_ex : ∀ β : Fin D.numBands, (D.bands β).isLarge = false →
      IsLargeBandDim (∑ i ∈ (D.bands β).groups, data.r i) →
      Nonempty (SmallChildSetup (q := inp.q) Ehat
        (H_e := augSubspace inp.K (coordSubspace (bandSuppE D β)))
        (H_a := augSubspace inp.K (coordSubspace (bandSuppA D β)))
        vHat (Finset.univ.filter fun j => data.groupOf j ∈ (D.bands β).groups)
        (isSlowBand β) (bandMeshH inp.q (D.bands β).winStart) (bandMeshLam inp.q (D.bands β).winStart)
        (∑ i ∈ (D.bands β).groups, data.r i)) := by
    intro β hSmall hBig
    set r_β := ∑ i ∈ (D.bands β).groups, data.r i
    have hr_lt : r_β < 2 * bandB inp.q := D.rank_small β hSmall
    let H_e := augSubspace inp.K (coordSubspace (bandSuppE D β))
    let H_a := augSubspace inp.K (coordSubspace (bandSuppA D β))
    have hHeHa : H_e ≤ H_a := augSubspace_mono le_rfl (coordSubspace_mono (by
      have h := bandSupp_inclusions inp.hq D β; exact h.2.1.trans h.2.2.1))
    have hr_eq : r_β = Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) :=
      (band_rank_eq_finrank inp.hq inp.K D β).symm
    have hr_ge1 : 1 ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) := by
      rw [← hr_eq]; have := q_pos_of_largeBandDim hBig; omega
    obtain ⟨cCoord0, cS0, hcKer, hcSmem, hcCS, hcSmod, hcBd, hcSnorm⟩ :=
      eq_basis_extSpace Ehat hHeHa hr_ge1 (a₀ := 2) (by norm_num)
    let eDim : Fin (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e)) ≃ Fin r_β := finCongr hr_eq.symm
    let linEquiv : (Fin (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e)) → ℝ) ≃ₗ[ℝ] (Fin r_β → ℝ) :=
      LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eDim
    let childCoord : (Fin (inp.m + data.k) → ℝ) →ₗ[ℝ] (Fin r_β → ℝ) := linEquiv.toLinearMap.comp cCoord0
    let childS : (Fin r_β → ℝ) →ₗ[ℝ] (Fin (inp.m + data.k) → ℝ) := cS0.comp linEquiv.symm.toLinearMap
    have hlin_l2 : ∀ x : Fin (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e)) → ℝ, l2NormSq (linEquiv x) = l2NormSq x := fun x => by
      unfold l2NormSq; exact Equiv.sum_comp eDim.symm (fun i => (x i) ^ 2)
    have hlin_symm_l2 : ∀ c : Fin r_β → ℝ, l2Norm (linEquiv.symm c) = l2Norm c := fun c => by
      unfold l2Norm l2NormSq; congr 1; exact Equiv.sum_comp eDim (fun i => (c i) ^ 2)
    let bandCols : Finset (Fin inp.n_v) := Finset.univ.filter fun j => data.groupOf j ∈ (D.bands β).groups
    have hvHat_Ha : ∀ j ∈ bandCols, vHat j ∈ H_a := fun j hj => by
      have hgrp := (Finset.mem_filter.mp hj).2
      refine augJoin_mem_augSubspace.mpr ⟨by have := inp.K.neg_mem (hS_mod _ (inp.hcols_H j)); simpa [neg_sub] using this, ?_⟩
      intro a ha
      have hlt_cut : (bandBin inp.q (data.nPre (data.blockOf a)) : ℤ) < (D.bands β).winStart := by
        simp [bandSuppA, bandCutSupp] at ha; exact ha
      have hge_cut := D.bin_ge_start β _ hgrp
      have hlt_nPre : data.nPre (data.blockOf a) < data.nPre (data.groupOf j) := by
        by_contra hge; push Not at hge
        have := Nat.div_le_div_right (c := (bandL inp.q) ^ 8) (Nat.log_mono_right (b := 2) hge)
        change bandBin inp.q (data.nPre (data.groupOf j)) ≤ bandBin inp.q (data.nPre (data.blockOf a)) at this
        omega
      have hlt_idx : (data.blockOf a).1 < (data.groupOf j).1 := by
        by_contra hge; push Not at hge
        have := data.nPre_mono (show data.groupOf j ≤ data.blockOf a from hge)
        omega
      exact data.Z_lower_tri a j hlt_idx
    have hvHat_le2 : ∀ j : Fin inp.n_v, extStarNorm Ehat (vHat j) ≤ 2 := fun j => by
      have h1 := hvHat_props.2.2.2 j
      have hq_big : (3 : ℝ) ≤ (inp.q : ℝ) := by
        have hL := bandL_ge_two_pow_30 inp.hq
        have h2 := (two_pow_bandL_bounds hq2).1
        have h10 : (2 : ℝ) ≤ (bandL inp.q : ℝ) - 2 := by
          have : (4 : ℝ) ≤ (bandL inp.q : ℝ) := by exact_mod_cast ((by norm_num : 4 ≤ 2 ^ 30).trans hL)
          linarith only [this]
        exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h10).trans h2)
      have h3q : 3 / (inp.q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_big
      have hsum : 2 / (inp.q : ℝ) + 1 / (inp.q : ℝ) = 3 / (inp.q : ℝ) := by ring
      linarith only [h1, inp.hRin_le, h3q, hsum]
    have hchildCoord_bd : ∀ j ∈ bandCols, l2NormSq (childCoord (vHat j)) ≤ (r_β : ℝ) := fun j hj => by
      have h1 := (hcBd (vHat j) (hvHat_Ha j hj) ⟨0, H_e.zero_mem, by simpa using hvHat_le2 j⟩).2
      have hsq : l2NormSq (cCoord0 (vHat j)) ≤ (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) := by
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
        rwa [l2Norm_sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
      change l2NormSq (linEquiv (cCoord0 (vHat j))) ≤ (r_β : ℝ)
      rw [hlin_l2]
      exact hsq.trans_eq (by rw [← hr_eq])
    let eBand : Fin bandCols.card ↪ Fin inp.n_v := (bandCols.orderEmbOfFin rfl).toEmbedding
    have heBand_img : Finset.univ.image eBand = bandCols := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, rfl⟩; exact Finset.orderEmbOfFin_mem bandCols rfl u
      · intro hj
        refine ⟨(bandCols.orderIsoOfFin rfl).symm ⟨j, hj⟩, ?_⟩
        change ((bandCols.orderIsoOfFin rfl) ((bandCols.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin inp.n_v) = j
        exact congrArg Subtype.val ((bandCols.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
    have hr_pre := eq_ranktree_preconds hBig
    obtain ⟨childData0⟩ := lem_extract_two_class (q_pos_of_largeBandDim hBig)
      hr_pre.1 hr_pre.2.1 hr_pre.2.2.1 hr_pre.2.2.2.1
      (fun u => childCoord (vHat (eBand u))) (fun u => hchildCoord_bd (eBand u) (Finset.orderEmbOfFin_mem bandCols rfl u))
      (fun u => if isSlowBand β (eBand u) then 1 else 0)
    let h_a := bandMeshH inp.q (D.bands β).winStart
    let lam_a := bandMeshLam inp.q (D.bands β).winStart
    let useCut : Bool := !decide (h_a = 1)
    let T_thr : ℝ := (bandM inp.q) ^ (-50 : ℝ) / lam_a
    have hcut := monotone_nPre_compl_eq_suffix childData0.groupOf childData0.nPre childData0.nPre_mono useCut T_thr
    let i_cut : ℕ := if useCut then (Finset.univ.filter fun i : Fin childData0.m => (childData0.nPre i : ℝ) < T_thr).card else 0
    have hF_eq : (if h_a = 1 then (∅ : Finset (Fin bandCols.card)) else
        Finset.univ.filter fun u : Fin bandCols.card => (childData0.nPre (childData0.groupOf u) : ℝ) < T_thr) =
        (if useCut then Finset.univ.filter fun u => (childData0.nPre (childData0.groupOf u) : ℝ) < T_thr else ∅) := by
      dsimp only [useCut]; by_cases h1 : h_a = 1 <;> simp [h1]
    refine ⟨{
      hr_large := hBig
      hr_lt := hr_lt
      hr_eq := hr_eq
      childCoord := childCoord
      childS := childS
      hchildCoord_ker := fun w hw => by dsimp only [childCoord, LinearMap.comp_apply]; rw [hcKer w hw, map_zero]
      hchildS_mem := fun c => hcSmem _
      hchildCoord_S := fun c => by dsimp only [childCoord, childS, LinearMap.comp_apply]; rw [hcCS]; exact linEquiv.apply_symm_apply c
      hchildS_mod := fun x hx => by
        change cS0 (linEquiv.symm (linEquiv (cCoord0 x))) - x ∈ _
        rw [linEquiv.symm_apply_apply]; exact hcSmod x hx
      hchildCoord_bd := hchildCoord_bd
      hchildS_norm := fun c => by
        dsimp only [childS, LinearMap.comp_apply]
        have h1 := hcSnorm (linEquiv.symm c)
        rw [hlin_symm_l2] at h1
        exact h1.trans_eq (by rw [← hr_eq])
      eBand := eBand
      heBand_img := heBand_img
      childData0 := childData0
      i_cut := i_cut
      hi_cut := hcut.1
      hret_eq := by rw [hF_eq]; exact hcut.2 }⟩
  let smallSetup : ∀ β : Fin D.numBands, (D.bands β).isLarge = false →
      IsLargeBandDim (∑ i ∈ (D.bands β).groups, data.r i) →
      SmallChildSetup (q := inp.q) Ehat
        (H_e := augSubspace inp.K (coordSubspace (bandSuppE D β)))
        (H_a := augSubspace inp.K (coordSubspace (bandSuppA D β)))
        vHat (Finset.univ.filter fun j => data.groupOf j ∈ (D.bands β).groups)
        (isSlowBand β) (bandMeshH inp.q (D.bands β).winStart) (bandMeshLam inp.q (D.bands β).winStart)
        (∑ i ∈ (D.bands β).groups, data.r i) :=
    fun β hS hB => Classical.choice (hsmall_ex β hS hB)
  exact ⟨{
    l := l
    hl_lo := hl_lo
    hl_hi := hl_hi
    coord := coord
    S := S
    hcoord_ker := hcoord_ker
    hS_mem := hS_mem
    hcoord_S := hcoord_S
    hS_mod := hS_mod
    hcoord_bd := hcoord_bd
    hS_norm := hS_norm
    data := data
    hk_le := hk_le
    Ymat := Ymat
    hY_eq := fun _ _ => rfl
    hY_op := hY_op
    Ehat := Ehat
    hEhat_eq := rfl
    vHat := vHat
    hvHat_eq := fun _ => rfl
    hvHat_norm := hvHat_props.2.2.2
    D := D
    hnumBands_pos := hnumBands_pos
    hdist_band_size := hdist_band_size
    hfirst_mesh_le := hfirst_mesh_le
    isSlowBand := isSlowBand
    hisSlow_def := fun _ _ => rfl
    largeSplit := fun β hL => largeSplit β hL
    smallSetup := smallSetup }⟩

/-- **Recursive deterministic tree builder (`buildSteinitzNode`, Section 12.1)**:
builds the entire `SteinitzNode d inp` by strong induction on `inp.q` (decreasing because every
small child has `r_β < 2 * bandB q < q`), using zero-copy `TwoClassExtraction.restrictSuffix`
on clipped children! -/
theorem exists_steinitzNode {d : ℕ} :
    ∀ (q_lim : ℕ) (inp : NodeInput d), inp.q ≤ q_lim →
    ∀ (coord : (Fin inp.m → ℝ) →ₗ[ℝ] (Fin inp.q → ℝ))
      (S : (Fin inp.q → ℝ) →ₗ[ℝ] (Fin inp.m → ℝ)),
      (∀ w ∈ inp.K, coord w = 0) →
      (∀ c, S c ∈ inp.H) →
      (∀ c, coord (S c) = c) →
      (∀ x ∈ inp.H, S (coord x) - x ∈ inp.K) →
      (∀ j : Fin inp.n_v, l2NormSq (coord (inp.cols j)) ≤ (inp.q : ℝ)) →
      (∀ c, extStarNorm inp.E (S c) ≤ 2 * Real.sqrt (inp.q : ℝ) * l2Norm c) →
      ∀ (data : TwoClassExtraction inp.q inp.n_v (bandEps inp.q) (bandT inp.q) (bandP inp.q)
        (fun j => coord (inp.cols j)) inp.colClass),
      (∀ i : Fin data.m,
        (bandM inp.q) ^ ((1001 + bandW inp.q : ℕ) : ℝ) / (data.nPre i : ℝ) ≤ inp.parentH ∨ inp.parentH = 1) →
      Nonempty (SteinitzNode d inp) := by
  classical
  intro q_lim
  induction q_lim using Nat.strong_induction_on with
  | h q_lim ih =>
    intro inp hq_le coord S hker hSmem hCS hSmod hcbd hSnorm data hmesh_in
    obtain ⟨core⟩ := exists_nodeCore inp coord S hker hSmem hCS hSmod hcbd hSnorm data hmesh_in
    have hch_ex : ∀ (β : Fin core.D.numBands) (cinp : NodeInput d),
        core.childInput β = some cinp → Nonempty (SteinitzNode d cinp) := by
      intro β cinp hsome
      unfold NodeCore.childInput at hsome
      split_ifs at hsome with hSmall hBig hRet
      injection hsome with hEq; subst hEq
      let setup := core.smallSetup β hSmall hBig
      let r_β := ∑ i ∈ (core.D.bands β).groups, core.data.r i
      have hr_lt_q : r_β < inp.q := by
        have h2B := (eq_hierarchy inp.hq).2.2.2.1
        have hq1 : (1 : ℝ) ≤ (inp.q : ℝ) := by have := q_pos_of_largeBandDim inp.hq; exact_mod_cast (by omega : 1 ≤ inp.q)
        have hq4 : (inp.q : ℝ) ^ (1 / 4 : ℝ) ≤ (inp.q : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        exact_mod_cast lt_of_le_of_lt (by exact_mod_cast setup.hr_lt.le : (r_β : ℝ) ≤ (2 * bandB inp.q : ℝ)) (h2B.trans_le hq4)
      have hr_pre := eq_ranktree_preconds setup.hr_large
      let childData : TwoClassExtraction (core.mkChildInput β hSmall hBig hRet).q
          (core.mkChildInput β hSmall hBig hRet).n_v
          (bandEps (core.mkChildInput β hSmall hBig hRet).q)
          (bandT (core.mkChildInput β hSmall hBig hRet).q)
          (bandP (core.mkChildInput β hSmall hBig hRet).q)
          (fun u => setup.childCoord ((core.mkChildInput β hSmall hBig hRet).cols u))
          (core.mkChildInput β hSmall hBig hRet).colClass :=
        setup.childData0.restrictSuffix (by have := q_pos_of_largeBandDim setup.hr_large; omega)
          hr_pre.1 hr_pre.2.1 hr_pre.2.2.1 setup.i_cut setup.hi_cut
      -- Prove the child mesh condition from `small_band_clip` part (1)!
      have hM_nn : (0 : ℝ) ≤ (bandM inp.q) ^ (-200 : ℝ) :=
        Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _
      have hclip := small_band_clip inp.hq setup.hr_large setup.hr_lt core.data core.D β
        (Finset.univ.filter fun j => core.data.groupOf j ∈ (core.D.bands β).groups) rfl rfl
        setup.eBand setup.heBand_img setup.childData0
        (ProfilePackage.uniform inp.n_v hM_nn) (core.isSlowBand β) (fun _ _ => 0) (fun _ _ => by simp)
      have hclip1 := hclip.2.1
      have hmesh_ch : ∀ i' : Fin childData.m,
          (bandM (core.mkChildInput β hSmall hBig hRet).q) ^ ((1001 + bandW (core.mkChildInput β hSmall hBig hRet).q : ℕ) : ℝ) / (childData.nPre i' : ℝ) ≤
            (core.mkChildInput β hSmall hBig hRet).parentH ∨ (core.mkChildInput β hSmall hBig hRet).parentH = 1 := by
        intro i'
        have hcard_pos := childData.grpCard_pos i'
        rw [childData.grpCard_eq i'] at hcard_pos
        obtain ⟨u', hu'⟩ := Finset.card_pos.mp hcard_pos
        have hu'_grp : childData.groupOf u' = i' := (Finset.mem_filter.mp hu').2
        let eRet : Fin setup.retIdx.card ↪ Fin (Finset.univ.filter fun j => core.data.groupOf j ∈ (core.D.bands β).groups).card :=
          (setup.retIdx.orderEmbOfFin rfl).toEmbedding
        have hu_mem : eRet u' ∈ setup.retIdx := Finset.orderEmbOfFin_mem setup.retIdx rfl u'
        have hu_mem' : eRet u' ∈ Finset.univ \ (if bandMeshH inp.q (core.D.bands β).winStart = 1 then ∅ else
            Finset.univ.filter fun u : Fin (Finset.univ.filter fun j => core.data.groupOf j ∈ (core.D.bands β).groups).card =>
              (setup.childData0.nPre (setup.childData0.groupOf u) : ℝ) < (bandM inp.q) ^ (-50 : ℝ) / bandMeshLam inp.q (core.D.bands β).winStart) :=
          (Finset.ext_iff.mp setup.hret_eq (eRet u')).mpr hu_mem
        have h1 := hclip1 (eRet u') hu_mem'
        have hnPre_eq : childData.nPre i' = setup.childData0.nPre (setup.childData0.groupOf (eRet u')) := by
          rw [← hu'_grp]
          dsimp only [childData, TwoClassExtraction.restrictSuffix]
          congr 1; apply Fin.ext
          have hge : setup.i_cut ≤ (setup.childData0.groupOf (eRet u')).1 := (Finset.mem_filter.mp hu_mem).2
          dsimp only [eRet, SmallChildSetup.retIdx] at hge ⊢; omega
        dsimp only [NodeCore.mkChildInput]
        rwa [hnPre_eq]
      have hcbd_ch : ∀ u' : Fin (core.mkChildInput β hSmall hBig hRet).n_v,
          l2NormSq (setup.childCoord ((core.mkChildInput β hSmall hBig hRet).cols u')) ≤ ((core.mkChildInput β hSmall hBig hRet).q : ℝ) :=
        fun u' => setup.hchildCoord_bd (setup.eBand ((setup.retIdx.orderEmbOfFin rfl).toEmbedding u'))
          ((Finset.ext_iff.mp setup.heBand_img _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact ih r_β (lt_of_lt_of_le hr_lt_q hq_le) (core.mkChildInput β hSmall hBig hRet) le_rfl
        setup.childCoord setup.childS setup.hchildCoord_ker setup.hchildS_mem setup.hchildCoord_S setup.hchildS_mod
        hcbd_ch setup.hchildS_norm childData hmesh_ch
    exact ⟨SteinitzNode.mk core fun β cinp hsome => Classical.choice (hch_ex β cinp hsome)⟩

/-- Construct the root `NodeInput d` and full deterministic `SteinitzNode d` for any `d` with
`IsLargeBandDim d`, `1 ≤ n`, and `v : Fin n → Fin d → ℝ` in `Cube d`! -/
noncomputable def rootNodeInput {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d) : NodeInput d where
  m := d
  E := rootExtSpace d
  K := ⊥
  H := ⊤
  hKH := bot_le
  hPosDef := posDefOnΛ_bot (rootExtSpace d)
  q := d
  hq_eq := (root_finrank_eq d).symm
  hq := hd
  hqd := le_rfl
  n_v := n
  hn_v := hn
  cols := v
  hcols_H := fun _ => Submodule.mem_top
  R_in := 1
  hRin_nn := zero_le_one
  hRin_le := by linarith only [show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity]
  hcols_norm := fun j => rootExtSpace_starNorm_le_one (hv j)
  colClass := fun _ => 0
  h_star := .zero
  parentH := 1
  hparentH_pos := zero_lt_one
  hparentH_le1 := le_rfl
  isRoot := true
  hisRoot_spec := fun _ x hx μ hμ => root_dv_pairing_le (rootExtSpace d) rfl zero_le_one hx hμ
  hnonRoot_pd := fun h => nomatch h

theorem exists_rootSteinitzNode {d n : ℕ} (hd : IsLargeBandDim d) (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d) :
    Nonempty (SteinitzNode d (rootNodeInput hd hn v hv)) := by
  let inp := rootNodeInput hd hn v hv
  have hfr_eq : Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ))) = d :=
    root_finrank_eq d
  have hd_ge1 : 1 ≤ Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ))) := by
    rw [hfr_eq]; have := q_pos_of_largeBandDim hd; omega
  obtain ⟨coord0, S0, hker0, hSmem0, hCS0, hSmod0, hcbd0, hSnorm0⟩ :=
    eq_basis_extSpace (rootExtSpace d) (bot_le : (⊥ : Submodule ℝ (Fin d → ℝ)) ≤ ⊤) hd_ge1 (a₀ := 2) (by norm_num)
  let eDim : Fin (Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ)))) ≃ Fin d :=
    finCongr hfr_eq
  let linEquiv : (Fin (Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ)))) → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eDim
  let coord : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := linEquiv.toLinearMap.comp coord0
  let S : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := S0.comp linEquiv.symm.toLinearMap
  have hcbd : ∀ j : Fin n, l2NormSq (coord (v j)) ≤ (d : ℝ) := fun j => by
    have h1 := (hcbd0 (v j) Submodule.mem_top ⟨0, Submodule.zero_mem _, by
      simpa using (rootExtSpace_starNorm_le_one (hv j)).trans (by norm_num : (1 : ℝ) ≤ 2)⟩).2
    have hsq : l2NormSq (coord0 (v j)) ≤ (Module.finrank ℝ ↥((⊤ : Submodule ℝ (Fin d → ℝ)) ⊓ euclidOrthComp (⊥ : Submodule ℝ (Fin d → ℝ))) : ℝ) := by
      have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
      rwa [l2Norm_sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
    have hlin : l2NormSq (coord (v j)) = l2NormSq (coord0 (v j)) := by
      unfold l2NormSq; exact Equiv.sum_comp eDim.symm (fun i => (coord0 (v j) i) ^ 2)
    rw [hlin]
    exact hsq.trans_eq (by rw [hfr_eq])
  have hd_pre := eq_ranktree_preconds hd
  obtain ⟨data⟩ := lem_extract_two_class (q_pos_of_largeBandDim hd)
    hd_pre.1 hd_pre.2.1 hd_pre.2.2.1 hd_pre.2.2.2.1 (fun j => coord (v j)) hcbd (fun _ => 0)
  have hker : ∀ w ∈ (⊥ : Submodule ℝ (Fin d → ℝ)), coord w = 0 := fun w hw => by
    change linEquiv (coord0 w) = 0; rw [hker0 w hw, map_zero]
  have hCS : ∀ c : Fin d → ℝ, coord (S c) = c := fun c => by
    change linEquiv (coord0 (S0 (linEquiv.symm c))) = c
    rw [hCS0]; exact linEquiv.apply_symm_apply c
  have hSmod : ∀ x ∈ (⊤ : Submodule ℝ (Fin d → ℝ)), S (coord x) - x ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) := fun x hx => by
    change S0 (linEquiv.symm (linEquiv (coord0 x))) - x ∈ ⊥
    rw [linEquiv.symm_apply_apply]; exact hSmod0 x hx
  have hSnorm : ∀ c : Fin d → ℝ, extStarNorm (rootExtSpace d) (S c) ≤ 2 * Real.sqrt (d : ℝ) * l2Norm c := fun c => by
    change extStarNorm (rootExtSpace d) (S0 (linEquiv.symm c)) ≤ 2 * Real.sqrt (d : ℝ) * l2Norm c
    have h1 := hSnorm0 (linEquiv.symm c)
    have hlin : l2Norm (linEquiv.symm c) = l2Norm c := by
      unfold l2Norm l2NormSq; congr 1; exact Equiv.sum_comp eDim (fun i => (c i) ^ 2)
    rw [hlin] at h1
    exact h1.trans_eq (by rw [hfr_eq])
  have hSmem : ∀ c : Fin d → ℝ, S c ∈ (⊤ : Submodule ℝ (Fin d → ℝ)) := fun _ => Submodule.mem_top
  exact exists_steinitzNode d (rootNodeInput hd hn v hv) le_rfl coord S
    hker hSmem hCS hSmod hcbd hSnorm data (fun _ => Or.inr rfl)

/-! ### Part 4: Connection to `SubdivTree` (`eq:classes`, `subdivTree_leafRankSum_le`, Section 9.3) -/

/-- Total boundary-corridor rank of a `NodeCore`. -/
def NodeCore.boundaryRank {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp) : ℕ :=
  ∑ β ∈ Finset.univ.filter (fun β : Fin core.D.numBands => (core.D.bands β).nextStart.isSome),
    ∑ i ∈ Finset.univ.filter (fun i : Fin core.data.m =>
      ∃ e, (core.D.bands β).nextStart = some e ∧ e - 1200 ≤ (bandBin inp.q (core.data.nPre i) : ℤ) ∧
        (bandBin inp.q (core.data.nPre i) : ℤ) < e + 1200), core.data.r i

/-- Map any `SteinitzNode d inp` to its abstract `SubdivTree` (`Bands.lean`), placing `.leaf r_β`
for terminal bands (large, direct, or smallEmpty) and recursive child subtrees for actual children! -/
noncomputable def SteinitzNode.toSubdivTree {d : ℕ} : ∀ {inp : NodeInput d}, SteinitzNode d inp → SubdivTree
  | inp, .mk core children =>
    let childList : List SubdivTree :=
      (List.finRange core.D.numBands).map fun β =>
        match h : core.childInput β with
        | some cinp => (children β cinp h).toSubdivTree
        | none => .leaf (∑ i ∈ (core.D.bands β).groups, core.data.r i)
    .node inp.q core.D.numBands core.boundaryRank childList

lemma NodeCore.mkChildInput_q {d : ℕ} {inp : NodeInput d} (core : NodeCore d inp)
    (β : Fin core.D.numBands) (hSmall : (core.D.bands β).isLarge = false)
    (hBig : IsLargeBandDim (∑ i ∈ (core.D.bands β).groups, core.data.r i))
    (hRet : 1 ≤ (core.smallSetup β hSmall hBig).retIdx.card) :
    (core.mkChildInput β hSmall hBig hRet).q = ∑ i ∈ (core.D.bands β).groups, core.data.r i := by
  unfold NodeCore.mkChildInput; rfl

lemma SteinitzNode.toSubdivTree_rootRank {d : ℕ} {inp : NodeInput d} (t : SteinitzNode d inp) :
    t.toSubdivTree.rootRank = inp.q := by
  cases t; simp [SteinitzNode.toSubdivTree, SubdivTree.rootRank]

/-- Every `SteinitzNode d inp` produces a `SubdivTree.Valid` tree, immediately unlocking
`subdivTree_leafRankSum_le` (`≤ 2 d`), `eq_classes`, and `eq_classes_budget`! -/
theorem SteinitzNode.toSubdivTree_valid {d : ℕ} :
    ∀ {inp : NodeInput d} (t : SteinitzNode d inp), t.toSubdivTree.Valid
  | inp, .mk core children => by
    simp only [SteinitzNode.toSubdivTree, SubdivTree.Valid]
    have hbdry : (core.boundaryRank : ℝ) ≤ 4800 * (inp.q : ℝ) / (bandW inp.q : ℝ) := by
      unfold NodeCore.boundaryRank
      simpa only [Nat.cast_sum] using core.D.boundaryRank_le
    refine ⟨inp.hq, core.D.numBands_le, hbdry, ?_, ?_⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨β, _, rfl⟩
      split
      · rename_i cinp hsome
        have hch_v : (children β cinp hsome).toSubdivTree.Valid :=
          SteinitzNode.toSubdivTree_valid (children β cinp hsome)
        refine ⟨hch_v, ?_⟩
        cases hch : (children β cinp hsome) with
        | mk cCore cCh =>
          simp only [SteinitzNode.toSubdivTree]
          have hcinp_q : 1 ≤ cinp.q ∧ cinp.q ≤ 2 * bandB inp.q := by
            unfold NodeCore.childInput at hsome
            split_ifs at hsome with hSmall hBig hRet
            injection hsome with hEq; subst hEq
            rw [NodeCore.mkChildInput_q]
            have hq2 := q_pos_of_largeBandDim hBig
            exact ⟨by omega, (core.D.rank_small β hSmall).le⟩
          exact hcinp_q
      · refine ⟨by simp [SubdivTree.Valid], ?_⟩
        have hsum_le : ∑ i ∈ (core.D.bands β).groups, core.data.r i ≤ core.data.k := by
          rw [core.data.k_eq]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        exact hsum_le.trans core.hk_le
    · -- Sum of child rootRanks equals `∑ β, r_β = core.data.k ≤ q * (1 + (bandL q)⁻¹ ^ 2)`!
      have hroot_eq : ∀ β : Fin core.D.numBands,
          (match h : core.childInput β with
            | some cinp => (children β cinp h).toSubdivTree
            | none => .leaf (∑ i ∈ (core.D.bands β).groups, core.data.r i)).rootRank =
          ∑ i ∈ (core.D.bands β).groups, core.data.r i := fun β => by
        split
        · rename_i cinp hsome
          rw [SteinitzNode.toSubdivTree_rootRank]
          unfold NodeCore.childInput at hsome
          split_ifs at hsome with hSmall hBig hRet
          injection hsome with hEq; subst hEq
          exact core.mkChildInput_q β hSmall hBig hRet
        · rfl
      have hmap_sum : (((List.finRange core.D.numBands).map fun β =>
          match h : core.childInput β with
          | some cinp => (children β cinp h).toSubdivTree
          | none => .leaf (∑ i ∈ (core.D.bands β).groups, core.data.r i)).map fun c => (c.rootRank : ℝ)).sum =
          ∑ β : Fin core.D.numBands, (∑ i ∈ (core.D.bands β).groups, core.data.r i : ℝ) := by
        rw [List.map_map, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Function.comp_apply, hroot_eq β, Nat.cast_sum]
      have hpart : ∑ β : Fin core.D.numBands, ∑ i ∈ (core.D.bands β).groups, core.data.r i = core.data.k := by
        rw [core.data.k_eq, ← Finset.sum_biUnion]
        · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          exact ⟨core.D.bandOf i, core.D.mem_bandOf i⟩
        · intro β₁ _ β₂ _ hne; exact core.D.band_disj β₁ β₂ hne
      rw [hmap_sum]
      have hcast : ∑ β : Fin core.D.numBands, ∑ i ∈ (core.D.bands β).groups, (core.data.r i : ℝ) = (core.data.k : ℝ) := by
        rw [← hpart]; simp [Nat.cast_sum]
      rw [hcast]
      exact eq_ranktree inp.hq core.data.rank_bound

end SharpSteinitz
