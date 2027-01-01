module

public import SharpSteinitz.PriorGroupRealize

@[expose] public section

/-!
# Section 8: Ordering Against a Prior (`Prior` — Proposition 9 / `prop_prior`)

Completes Sections 8.4–8.6 of *The Sharp Square-Root Steinitz Constant for the Real Cube*:
1. **Part 1**: Suffix projection norm `priorProjNorm`, projection inequality `prior_project_bound`
   (`eq:projectprior`), single-column projection `prior_single_col_project`, continuity of `costCb`
   in the reference law, stopped-interval filtration theorem `eq_filtration_stopped_intervals`,
   and greedy 2-coloring of stopping-time intervals `two_color_stopping_intervals`.
2. **Part 2**: Single-list finite-family game (`prior_single_list_finite_M`, Sections 8.4–8.5)
   via `lem_game`, finite-dimensional witness compactness, coarse test (`eq:coarse`), 2-colored
   delayed jumps, continuous residual (`eq:residual`), and `eq:allowance`.
3. **Part 3**: Single-list realization and simultaneous-law compactness (`prior_single_list`,
   Section 8.6) via `prior_group_realize`, `terminal_allowance_adjust`, untested-time grid
   interpolation, and finite-family contradiction.
4. **Part 4**: Cyclic `10^{10}`-list assembly on disjoint interleaved residue subgrids, symmetric
   law undo (`eq_sym`), strong induction on `q` combining `prop_prior_base` with the inductive
   step → **`theorem prop_prior`** (Proposition 9, `eq:prior`)!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

private lemma le_ten_pow_1000 {c : ℝ} (hc : c ≤ (10 : ℝ) ^ (25 : ℕ)) : c ≤ (10 : ℝ) ^ (1000 : ℕ) :=
  hc.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private lemma l2Norm_add_le {k : ℕ} (w₁ w₂ : Fin k → ℝ) :
    l2Norm (w₁ + w₂) ≤ l2Norm w₁ + l2Norm w₂ := by
  have hsq : l2NormSq (w₁ + w₂) ≤ (l2Norm w₁ + l2Norm w₂) ^ 2 := by
    have hexp : l2NormSq (w₁ + w₂) = l2NormSq w₁ + 2 * dotProd w₁ w₂ + l2NormSq w₂ := by
      unfold l2NormSq dotProd
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
    have hcs := (abs_le.mp (abs_dotProd_le_l2 w₁ w₂)).2
    nlinarith only [hexp, hcs, l2Norm_sq w₁, l2Norm_sq w₂]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt

private lemma l2Norm_sub_le {k : ℕ} (w₁ w₂ : Fin k → ℝ) :
    l2Norm (w₁ - w₂) ≤ l2Norm w₁ + l2Norm w₂ := by
  have hneg : l2Norm (-w₂) = l2Norm w₂ := by
    unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp
  rw [sub_eq_add_neg]; exact (l2Norm_add_le w₁ (-w₂)).trans_eq (by rw [hneg])

private lemma l2Norm_sum_le {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Fin k → ℝ) :
    l2Norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, l2Norm (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l2Norm, l2NormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma l2Norm_smul_eq {k : ℕ} (c : ℝ) (w : Fin k → ℝ) :
    l2Norm (c • w) = |c| * l2Norm w := by
  unfold l2Norm l2NormSq
  have heq : ∑ a : Fin k, ((c • w) a) ^ 2 = c ^ 2 * ∑ a : Fin k, (w a) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma priorMeshExp_upper_uncond {q nPre : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nPre) :
    (2 : ℝ) ^ (-(priorMeshExp q nPre : ℤ)) ≤ 2 * (q : ℝ) ^ (1000000000 : ℕ) / (nPre : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (nPre : ℝ) := by exact_mod_cast hn
  rcases priorMeshExp_upper hq hn with h1 | h0
  · simpa only [show (10 ^ 9 : ℕ) = 1000000000 by norm_num] using h1
  · rw [h0, Int.ofNat_zero, neg_zero, zpow_zero, le_div_iff₀ hn_pos, one_mul]
    unfold priorMeshExp at h0
    split_ifs at h0 with hsmall
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (1000000000 : ℕ) := by positivity
      rw [show (10 ^ 9 : ℕ) = 1000000000 by norm_num] at hsmall
      linarith only [hsmall, hq0]
    · have hlt2 : Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) < 2 := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)))
        rw [h0] at h; simpa using h
      have hlt2R : ((Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp hlt2
      have hfl := Nat.lt_floor_add_one ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ))
      have hdiv : (nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) ≤ 2 := by linarith only [hlt2R, hfl]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (10 ^ 9 : ℕ))).mp hdiv
      rw [show (10 ^ 9 : ℕ) = 1000000000 by norm_num] at hmul
      linarith only [hmul]

private lemma circDist_ge_of_sep {a b δ : ℝ} (hδ : 0 < δ)
    (ha0 : δ ≤ a) (ha1 : a ≤ 1 - δ) (hb0 : δ ≤ b) (hb1 : b ≤ 1 - δ) (hab : δ ≤ |a - b|) :
    δ ≤ circDist a b := by
  have hge_ordered : ∀ x y : ℝ, δ ≤ x → x ≤ 1 - δ → δ ≤ y → y ≤ 1 - δ → y ≤ x → δ ≤ x - y → δ ≤ circDist x y := by
    intro x y hx0 hx1 hy0 hy1 hyx hdiff
    unfold circDist
    have hfr : Int.fract (x - y) = x - y :=
      Int.fract_eq_self.mpr ⟨by linarith only [hyx], by linarith only [hx1, hy0, hδ]⟩
    rw [hfr]
    exact le_min hdiff (by linarith only [hx1, hy0, hδ])
  rcases le_or_gt b a with hba | hab_lt
  · exact hge_ordered a b ha0 ha1 hb0 hb1 hba (by rwa [abs_of_nonneg (by linarith only [hba])] at hab)
  · rw [circDist_symm]
    exact hge_ordered b a hb0 hb1 ha0 ha1 hab_lt.le
      (by rwa [abs_sub_comm, abs_of_nonneg (by linarith only [hab_lt])] at hab)

/-! ### Part 1: Projection (`eq:projectprior`), `costCb` Continuity, and Stopped-Interval Filtration -/

/-- Suffix projection norm `|(V S Y_{≥ s})ᵀ z|_2` (Section 8.4). -/
noncomputable def priorProjNorm {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) (s : ℕ) (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ a ∈ Finset.univ.filter (fun a : Fin k => s ≤ (blockOf a).1),
    (dotProduct z (E.V.mulVec (S (fun c => Ymat c a)))) ^ 2)

lemma priorProjNorm_nonneg {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) (s : ℕ) (z : Fin d → ℝ) :
    0 ≤ priorProjNorm E S Ymat blockOf s z :=
  Real.sqrt_nonneg _

lemma priorProjNorm_top {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) (z : Fin d → ℝ) :
    priorProjNorm E S Ymat blockOf m_grp z = 0 := by
  unfold priorProjNorm
  have hemp : (Finset.univ.filter fun a : Fin k => m_grp ≤ (blockOf a).1) = ∅ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact (blockOf a).2
  rw [hemp, Finset.sum_empty, Real.sqrt_zero]

lemma priorProjNorm_anti {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (z : Fin d → ℝ) :
    priorProjNorm E S Ymat blockOf s₂ z ≤ priorProjNorm E S Ymat blockOf s₁ z := by
  unfold priorProjNorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ => sq_nonneg _))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

lemma priorProjNorm_sub_le {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) (s : ℕ) (z₁ z₂ : Fin d → ℝ) :
    priorProjNorm E S Ymat blockOf s (z₁ - z₂) ≤
      priorProjNorm E S Ymat blockOf s z₁ + priorProjNorm E S Ymat blockOf s z₂ := by
  let g : (Fin d → ℝ) → Fin k → ℝ := fun z a =>
    if s ≤ (blockOf a).1 then dotProduct z (E.V.mulVec (S (fun c => Ymat c a))) else 0
  have hnorm : ∀ z, priorProjNorm E S Ymat blockOf s z = l2Norm (g z) := fun z => by
    unfold priorProjNorm l2Norm l2NormSq g
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin k => s ≤ (blockOf a).1))
      fun a _ ha => by
        have hnot : ¬ s ≤ (blockOf a).1 := by simpa using ha
        simp [hnot]]
    exact Finset.sum_congr rfl fun a ha => by
      have hle : s ≤ (blockOf a).1 := (Finset.mem_filter.mp ha).2
      simp [hle]
  rw [hnorm, hnorm, hnorm]
  have hsub : g (z₁ - z₂) = g z₁ - g z₂ := by
    ext a; dsimp only [g, Pi.sub_apply]
    split_ifs
    · exact sub_dotProduct z₁ z₂ _
    · ring
  rw [hsub]
  have hsq : l2NormSq (g z₁ - g z₂) ≤ (l2Norm (g z₁) + l2Norm (g z₂)) ^ 2 := by
    have hexp : l2NormSq (g z₁ - g z₂) = l2NormSq (g z₁) - 2 * dotProd (g z₁) (g z₂) + l2NormSq (g z₂) := by
      unfold l2NormSq dotProd
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    have hcs := (abs_le.mp (abs_dotProd_le_l2 (g z₁) (g z₂))).1
    have h1 := l2Norm_sq (g z₁)
    have h2 := l2Norm_sq (g z₂)
    nlinarith only [hexp, hcs, h1, h2]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt

lemma abs_dot_VSY_le_projNorm {d m q k m_grp : ℕ}
    (E : ExtSpace d m) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (Ymat : Matrix (Fin q) (Fin k) ℝ)
    (blockOf : Fin k → Fin m_grp) (s : ℕ) (z : Fin d → ℝ)
    (x : Fin k → ℝ) (hx : ∀ a : Fin k, (blockOf a).1 < s → x a = 0) :
    |dotProduct z (E.V.mulVec (S (Ymat.mulVec x)))| ≤
      l2Norm x * priorProjNorm E S Ymat blockOf s z := by
  let supp : Finset (Fin k) := Finset.univ.filter fun a : Fin k => s ≤ (blockOf a).1
  have hexp : dotProduct z (E.V.mulVec (S (Ymat.mulVec x))) =
      ∑ a ∈ supp, x a * dotProduct z (E.V.mulVec (S (fun c => Ymat c a))) := by
    have hYx : Ymat.mulVec x = ∑ a ∈ supp, x a • (fun c => Ymat c a) := by
      ext c
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ supp) fun a _ ha => by
        have hlt : (blockOf a).1 < s := by simp [supp] at ha; omega
        rw [hx a hlt, mul_zero]]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hYx, map_sum]
    have hVsum : E.V.mulVec (∑ a ∈ supp, S (x a • (fun c => Ymat c a))) =
        ∑ a ∈ supp, x a • E.V.mulVec (S (fun c => Ymat c a)) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hVsum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  let g : Fin k → ℝ := fun a => if a ∈ supp then dotProduct z (E.V.mulVec (S (fun c => Ymat c a))) else 0
  have hdot : dotProduct z (E.V.mulVec (S (Ymat.mulVec x))) = dotProd x g := by
    rw [hexp]; unfold dotProd g
    rw [← Finset.sum_subset (Finset.subset_univ supp) fun a _ ha => by rw [ite_eq_right ha, mul_zero]]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
  have hg_norm : l2Norm g = priorProjNorm E S Ymat blockOf s z := by
    unfold l2Norm l2NormSq priorProjNorm g supp; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin k => s ≤ (blockOf a).1))
      fun a _ ha => by rw [ite_eq_right ha, zero_pow (by norm_num)]]
    exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
  rw [hdot, ← hg_norm]
  exact abs_dotProd_le_l2 x g

/-- Operator norm bound on `Ymat`: `l2Norm (Ymat.mulVec z) ≤ 2 * q * l2Norm z` when each column of `Ymat`
has `l2NormSq ≤ q` and `k ≤ 2 * q`. -/
lemma prior_Ymat_op_le {q nList : ℕ} (_hq1 : 1 ≤ q)
    {ε T P : ℝ} {X : Fin nList → Fin q → ℝ} (hX : ∀ l, l2NormSq (X l) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ε T P X) (hk_le : data.k ≤ 2 * q) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, X l c * data.R l a
    ∀ z : Fin data.k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (q : ℝ) * l2Norm z := by
  intro Ymat z
  have hcol : ∀ a : Fin data.k, l2Norm (fun c => Ymat c a) ≤ Real.sqrt (q : ℝ) := by
    intro a
    have hR1 : ∑ l : Fin nList, |data.R l a| ≤ 1 := by
      let u : Fin data.k → ℝ := Pi.single a 1
      have hu_supp : ∀ b, data.blockOf b ≠ data.blockOf a → u b = 0 := fun b hne => by
        dsimp only [u]; exact Pi.single_eq_of_ne (fun h => hne (congrArg data.blockOf h)) 1
      have h1 := data.R_l1 (data.blockOf a) u hu_supp
      have hlhs : ∑ l : Fin nList, |∑ b : Fin data.k, data.R l b * u b| = ∑ l : Fin nList, |data.R l a| :=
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
    -- Triangle inequality: `‖∑_l R_{l,a} X_l‖_2 ≤ ∑_l |R_{l,a}| ‖X_l‖_2 ≤ √q`!
    have hsq : l2NormSq (fun c => Ymat c a) ≤ (q : ℝ) := by
      unfold l2NormSq Ymat
      simp only [Matrix.of_apply]
      calc ∑ c : Fin q, (∑ l : Fin nList, X l c * data.R l a) ^ 2
          = ∑ c : Fin q, (∑ l₁ : Fin nList, ∑ l₂ : Fin nList, (X l₁ c * data.R l₁ a) * (X l₂ c * data.R l₂ a)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => Finset.mul_sum ..
        _ = ∑ l₁ : Fin nList, ∑ l₂ : Fin nList, data.R l₁ a * data.R l₂ a * dotProd (X l₁) (X l₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₂ _ => ?_
            unfold dotProd; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ l₁ : Fin nList, ∑ l₂ : Fin nList, |data.R l₁ a| * |data.R l₂ a| * (q : ℝ) := by
            refine Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun l₂ _ => ?_
            have hdot : |dotProd (X l₁) (X l₂)| ≤ (q : ℝ) := by
              have h1 := abs_dotProd_le_l2 (X l₁) (X l₂)
              have h2 : l2Norm (X l₁) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt (hX l₁)
              have h3 : l2Norm (X l₂) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt (hX l₂)
              calc |dotProd (X l₁) (X l₂)| ≤ l2Norm (X l₁) * l2Norm (X l₂) := h1
                _ ≤ Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) := mul_le_mul h2 h3 (l2Norm_nonneg _) (Real.sqrt_nonneg _)
                _ = (q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg q)
            calc data.R l₁ a * data.R l₂ a * dotProd (X l₁) (X l₂)
                ≤ |data.R l₁ a * data.R l₂ a * dotProd (X l₁) (X l₂)| := le_abs_self _
              _ = |data.R l₁ a| * |data.R l₂ a| * |dotProd (X l₁) (X l₂)| := by rw [abs_mul, abs_mul]
              _ ≤ |data.R l₁ a| * |data.R l₂ a| * (q : ℝ) :=
                  mul_le_mul_of_nonneg_left hdot (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∑ l : Fin nList, |data.R l a|) ^ 2 * (q : ℝ) := by
            rw [sq, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ 1 ^ 2 * (q : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg q)
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hR1 2
        _ = (q : ℝ) := by ring
    exact Real.sqrt_le_sqrt hsq
  have hsq : l2NormSq (Ymat.mulVec z) ≤ (2 * (q : ℝ) * l2Norm z) ^ 2 := by
    have hcs_c : ∀ c : Fin q, (Ymat.mulVec z c) ^ 2 ≤ (∑ a : Fin data.k, (Ymat c a) ^ 2) * l2NormSq z := fun c => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Fin data.k => Ymat c a) z
      simpa only [Matrix.mulVec, dotProduct, l2NormSq] using h
    calc l2NormSq (Ymat.mulVec z)
        = ∑ c : Fin q, (Ymat.mulVec z c) ^ 2 := rfl
      _ ≤ ∑ c : Fin q, (∑ a : Fin data.k, (Ymat c a) ^ 2) * l2NormSq z := Finset.sum_le_sum fun c _ => hcs_c c
      _ = (∑ a : Fin data.k, l2NormSq (fun c => Ymat c a)) * l2NormSq z := by
          rw [← Finset.sum_mul, Finset.sum_comm]; rfl
      _ ≤ (∑ _a : Fin data.k, (q : ℝ)) * l2NormSq z := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (l2NormSq_nonneg z)
          have h1 := pow_le_pow_left₀ (l2Norm_nonneg _) (hcol a) 2
          rwa [l2Norm_sq, Real.sq_sqrt (Nat.cast_nonneg q)] at h1
      _ = (data.k : ℝ) * (q : ℝ) * l2NormSq z := by simp
      _ ≤ (2 * (q : ℝ)) * (q : ℝ) * l2NormSq z := by
          have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_r (Nat.cast_nonneg q)) (l2NormSq_nonneg z)
      _ ≤ (2 * (q : ℝ) * l2Norm z) ^ 2 := by
          rw [mul_pow, mul_pow, l2Norm_sq]
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith only [hq_nn, l2NormSq_nonneg z]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg q)) (l2Norm_nonneg z))] at hrt

/-- **Section 8.4 Projection Bound (`eq:projectprior`, `prior_project_bound`)**:
for any `x : Fin data.k → ℝ` supported on blocks `≥ i` with `l2Norm x ≤ q^{200000}`, and any
`(w, z') ∈ Hhat i` agreeing with `x` on block `i` and obeying `extSeminorm Ehat (augJoin w z') ≤ q^{400010}`:
`|z · V S Y x| ≤ |z · Vhat (w, z')| + q^{600000} * (projNorm (i + 1) z + dualNormK E Ksub z)`! -/
theorem prior_project_bound {d m q nList : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub : Submodule ℝ (Fin m → ℝ)} (hPosDef : PosDefOnΛ E Ksub)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (X : Fin nList → Fin q → ℝ) (hX : ∀ l, l2NormSq (X l) ≤ (q : ℝ))
    {ε T P : ℝ} (data : CyclicListExtraction q nList ε T P X) (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (x : Fin data.k → ℝ)
    (hx_supp : ∀ a : Fin data.k, (data.blockOf a).1 < i.1 → x a = 0)
    (hx_norm : l2Norm x ≤ (q : ℝ) ^ (200000 : ℕ))
    (w : Fin m → ℝ) (z' : Fin data.k → ℝ)
    (hwz_mem : augJoin w z' ∈ augSubspace Ksub (augSuffixSubspace data.blockOf i.1))
    (hz'_blk : ∀ a : Fin data.k, data.blockOf a = i → z' a = x a)
    (hsem :
      let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, X l c * data.R l a
      extSeminorm (augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1))
        (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ))
    (z : Fin d → ℝ) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, X l c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    |dotProduct z (E.V.mulVec (S (Ymat.mulVec x)))| ≤
      |dotProduct z (Ehat.V.mulVec (augJoin w z'))| +
      (q : ℝ) ^ (600000 : ℕ) *
        (priorProjNorm E S Ymat data.blockOf (i.1 + 1) z + dualNormK E Ksub z) := by
  intro Ymat Ehat
  obtain ⟨hq1, _, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  obtain ⟨hPhiΛ, hR_bd⟩ := augExtSpace_seminorm_bounds E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1) (augJoin w z')
  rw [augRight_augJoin] at hR_bd
  -- `√(priorAugWPen q) = q^{-100002}`, so `l2Norm z' ≤ q^{500012}`!
  have hsqrt_pen : Real.sqrt (priorAugWPen q) = (q : ℝ) ^ (-100002 : ℤ) := by
    unfold priorAugWPen
    rw [show (q : ℝ) ^ (-200004 : ℤ) = ((q : ℝ) ^ (-100002 : ℤ)) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul]; congr 1]
    exact Real.sqrt_sq (by positivity)
  have hz'_norm : l2Norm z' ≤ (q : ℝ) ^ (500012 : ℕ) := by
    rw [hsqrt_pen] at hR_bd
    have h1 := hR_bd.trans hsem
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (100002 : ℕ))
    have hlhs : (q : ℝ) ^ (100002 : ℕ) * ((q : ℝ) ^ (-100002 : ℤ) * l2Norm z') = l2Norm z' := by
      rw [← mul_assoc, ← zpow_natCast (q : ℝ) 100002, ← zpow_add₀ hq_pos.ne']
      norm_num
    have hrhs : (q : ℝ) ^ (100002 : ℕ) * (q : ℝ) ^ (400010 : ℕ) = (q : ℝ) ^ (500012 : ℕ) := by
      rw [← pow_add]
    linarith only [h2, hlhs, hrhs]
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hSY_Λ : extSeminorm E (S (Ymat.mulVec z')) ≤ (q : ℝ) ^ (500020 : ℕ) := by
    have h1 : extSeminorm E (S (Ymat.mulVec z')) ≤ Real.sqrt (q : ℝ) * l2Norm (Ymat.mulVec z') :=
      (le_max_right _ _).trans (hS_norm _)
    have h2 := prior_Ymat_op_le hq1 hX data hk_le z'
    have hsq_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1_r])
        _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
    calc extSeminorm E (S (Ymat.mulVec z'))
        ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm z') :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ ≤ (q : ℝ) * (2 * (q : ℝ) * (q : ℝ) ^ (500012 : ℕ)) :=
          mul_le_mul hsq_le (mul_le_mul_of_nonneg_left hz'_norm (by positivity))
            (mul_nonneg (by positivity) (l2Norm_nonneg z')) hq_pos.le
      _ = 2 * ((q : ℝ) * ((q : ℝ) * (q : ℝ) ^ (500012 : ℕ))) := by
          generalize (q : ℝ) ^ (500012 : ℕ) = Q0; ring
      _ = 2 * (q : ℝ) ^ (500014 : ℕ) := by rw [← pow_succ', ← pow_succ']
      _ ≤ (q : ℝ) * (q : ℝ) ^ (500014 : ℕ) := mul_le_mul_of_nonneg_right hq_ge2 (by positivity)
      _ = (q : ℝ) ^ (500015 : ℕ) := by rw [show (500015 : ℕ) = 500014 + 1 from rfl]; exact (pow_succ' (q : ℝ) 500014).symm
      _ ≤ (q : ℝ) ^ (500020 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
  have hw_Λ : extSeminorm E w ≤ (q : ℝ) ^ (600000 : ℕ) := by
    have hweq : w = augPhi S Ymat (augJoin w z') + (-(S (Ymat.mulVec z'))) := by
      rw [augPhi_augJoin]; abel
    rw [hweq]
    have htri := (extSeminorm_props E).2.2.2.2.1 (augPhi S Ymat (augJoin w z')) (-(S (Ymat.mulVec z')))
    have hneg : extSeminorm E (-(S (Ymat.mulVec z'))) = extSeminorm E (S (Ymat.mulVec z')) :=
      (extSeminorm_props E).2.2.1 _
    rw [hneg] at htri
    have hpow1 : (q : ℝ) ^ (400010 : ℕ) ≤ (q : ℝ) ^ (500020 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hpow2 : 2 * (q : ℝ) ^ (500020 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
      calc 2 * (q : ℝ) ^ (500020 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (500020 : ℕ) :=
            mul_le_mul_of_nonneg_right hq_ge2 (by positivity)
        _ = (q : ℝ) ^ (500021 : ℕ) := by rw [show (500021 : ℕ) = 500020 + 1 from rfl]; exact (pow_succ' (q : ℝ) 500020).symm
        _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [htri, hPhiΛ.trans hsem, hSY_Λ, hpow1, hpow2]
  -- Exact decomposition: `V S Y x = Vhat (w, z') + V S Y (x - z') - V w`!
  have hsplit : dotProduct z (E.V.mulVec (S (Ymat.mulVec x))) =
      dotProduct z (Ehat.V.mulVec (augJoin w z')) +
      dotProduct z (E.V.mulVec (S (Ymat.mulVec (x - z')))) -
      dotProduct z (E.V.mulVec w) := by
    have h1 : Ehat.V.mulVec (augJoin w z') = E.V.mulVec w + E.V.mulVec (S (Ymat.mulVec z')) := by
      rw [augExtSpace_V_mulVec, augPhi_augJoin, Matrix.mulVec_add]
    have h2 : E.V.mulVec (S (Ymat.mulVec (x - z'))) =
        E.V.mulVec (S (Ymat.mulVec x)) - E.V.mulVec (S (Ymat.mulVec z')) := by
      rw [Matrix.mulVec_sub, map_sub, Matrix.mulVec_sub]
    rw [h1, h2, dotProduct_add, dotProduct_sub]; ring
  have hdiff_supp : ∀ a : Fin data.k, (data.blockOf a).1 < i.1 + 1 → (x - z') a = 0 := fun a hlt => by
    simp only [Pi.sub_apply]
    by_cases hlt' : (data.blockOf a).1 < i.1
    · have hz0 : z' a = 0 := by
        have hmem := hwz_mem.2 a hlt'
        rwa [augRight_augJoin] at hmem
      rw [hx_supp a hlt', hz0, sub_zero]
    · have heq : data.blockOf a = i := Fin.ext (by omega)
      rw [hz'_blk a heq, sub_self]
  have hdiff_norm : l2Norm (x - z') ≤ (q : ℝ) ^ (600000 : ℕ) := by
    have htri : l2Norm (x - z') ≤ l2Norm x + l2Norm z' := by
      have hsq : l2NormSq (x - z') ≤ (l2Norm x + l2Norm z') ^ 2 := by
        have hexp : l2NormSq (x - z') = l2NormSq x - 2 * dotProd x z' + l2NormSq z' := by
          unfold l2NormSq dotProd
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
        have hcs := (abs_le.mp (abs_dotProd_le_l2 x z')).1
        have h1 := l2Norm_sq x; have h2 := l2Norm_sq z'
        nlinarith only [hexp, hcs, h1, h2]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt
    have hpow1 : (q : ℝ) ^ (200000 : ℕ) ≤ (q : ℝ) ^ (500012 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hpow2 : 2 * (q : ℝ) ^ (500012 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
      calc 2 * (q : ℝ) ^ (500012 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (500012 : ℕ) :=
            mul_le_mul_of_nonneg_right hq_ge2 (by positivity)
        _ = (q : ℝ) ^ (500013 : ℕ) := by rw [show (500013 : ℕ) = 500012 + 1 from rfl]; exact (pow_succ' (q : ℝ) 500012).symm
        _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [htri, hx_norm, hz'_norm, hpow1, hpow2]
  have hwK : w ∈ Ksub := by simpa only [augLeft_augJoin] using hwz_mem.1
  have hterm1 : |dotProduct z (E.V.mulVec (S (Ymat.mulVec (x - z'))))| ≤
      (q : ℝ) ^ (600000 : ℕ) * priorProjNorm E S Ymat data.blockOf (i.1 + 1) z :=
    (abs_dot_VSY_le_projNorm E S Ymat data.blockOf (i.1 + 1) z (x - z') hdiff_supp).trans
      (mul_le_mul_of_nonneg_right hdiff_norm (priorProjNorm_nonneg ..))
  have hterm2 : |dotProduct z (E.V.mulVec w)| ≤ (q : ℝ) ^ (600000 : ℕ) * dualNormK E Ksub z :=
    (abs_dotProduct_le_dualNormK hPosDef z hwK).trans
      (mul_le_mul_of_nonneg_right hw_Λ (dualNormK_nonneg hPosDef z))
  rw [hsplit]
  have htri1 := abs_sub (dotProduct z (Ehat.V.mulVec (augJoin w z')) +
    dotProduct z (E.V.mulVec (S (Ymat.mulVec (x - z'))))) (dotProduct z (E.V.mulVec w))
  have htri2 := abs_add_le (dotProduct z (Ehat.V.mulVec (augJoin w z')))
    (dotProduct z (E.V.mulVec (S (Ymat.mulVec (x - z')))))
  linarith

/-- **Single-column projection bound (`prior_single_col_project`, Sections 8.4–8.5)**:
for ANY column `l : Fin nList` in group `i` (`data.groupOf l = i`), ANY later stage `j` (`i.1 < j ≤ data.m`),
and ANY laws `λ, μ` (`IsProbVec`):
`|dotProduct (m(μ) - m(λ)) (V S Y (Z_{·, l}))| ≤ (10^{31} / √d) * costIb(Hhat i, Hhat j; λ, μ) +
  q^{600000} * (projNorm j (m(μ) - m(λ)) + dualNormK E Ksub (m(μ) - m(λ)))`! -/
theorem prior_single_col_project {d m q nList : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (l : Fin nList) (hl : data.groupOf l = i)
    (j : ℕ) (hij : i.1 < j)
    {lam_law μ : Fin d × Bool → ℝ} (hlam : IsProbVec lam_law) (hμ : IsProbVec μ) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l' : Fin nList, coord (v l') c * data.R l' a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let z : Fin d → ℝ := lawMean μ - lawMean lam_law
    |dotProduct z (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a l))))| ≤
      ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * costIb Ehat b (Hhat i.1) (Hhat j) lam_law μ +
      (q : ℝ) ^ (600000 : ℕ) * (priorProjNorm E S Ymat data.blockOf j z + dualNormK E Ksub z) := by
  intro Ymat Ehat Hhat z
  obtain ⟨hq1, _, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  obtain ⟨hvHat_mem, _, hvHat_norm, _⟩ :=
    prior_aug_column_lift hq E hKH coord S hS_mod hS_norm v hvH hv_norm data
  let vHat : Fin (m + data.k) → ℝ := augJoin (v l - S (coord (v l))) (fun a => data.Z a l)
  have hvHat_i : vHat ∈ Hhat i.1 := by
    have h1 := hvHat_mem l
    rwa [hl] at h1
  have hvHalf_mem : (1 / 2 : ℝ) • vHat ∈ Hhat i.1 := (Hhat i.1).smul_mem _ hvHat_i
  have hvHalf_norm : extStarNorm Ehat ((1 / 2 : ℝ) • vHat) ≤ 1 := by
    rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hvHat_norm l]
  have hLH : Hhat j ≤ Hhat i.1 :=
    augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf hij.le)
  obtain ⟨e_half, heH, heK, heΛ, hePair⟩ :=
    prop_local_single hd Ehat hLH hb_lo hb1 hlam hvHalf_mem hvHalf_norm
  let e : Fin (m + data.k) → ℝ := (2 : ℝ) • e_half
  have he_mem : e ∈ Hhat i.1 := (Hhat i.1).smul_mem _ heH
  have he_diff : e - vHat ∈ Hhat j := by
    have h := (Hhat j).smul_mem (2 : ℝ) heK
    have heq : (2 : ℝ) • (e_half - (1 / 2 : ℝ) • vHat) = e - vHat := by
      dsimp only [e]; rw [smul_sub, smul_smul]; norm_num
    rwa [heq] at h
  have he_sem : extSeminorm Ehat e ≤ 100 := by
    dsimp only [e]; rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change extSeminorm Ehat e_half ≤ 50 at heΛ
    linarith only [heΛ]
  have he_pair : |dotProduct z (Ehat.V.mulVec e)| ≤
      ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * costIb Ehat b (Hhat i.1) (Hhat j) lam_law μ := by
    dsimp only [e, z]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hePair hμ
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
    have hc_nn := costIb_nonneg hd Ehat hb0 hLH hlam hμ
    calc 2 * |dotProduct (lawMean μ - lawMean lam_law) (Ehat.V.mulVec e_half)|
        ≤ 2 * ((10 : ℝ) ^ (30 : ℕ) * costIb Ehat b (Hhat i.1) (Hhat j) lam_law μ / Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (2 * (10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * costIb Ehat b (Hhat i.1) (Hhat j) lam_law μ := by ring
      _ ≤ ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * costIb Ehat b (Hhat i.1) (Hhat j) lam_law μ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) hc_nn
  -- Decompose `V S Y (Z_l) = Vhat e + V S Y (Z_l - augRight e) - V (augLeft e)`!
  let w := augLeft e
  let z' := augRight e
  have he_eq : e = augJoin w z' := (augJoin_augLeft_augRight e).symm
  have hsplit : dotProduct z (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a l)))) =
      dotProduct z (Ehat.V.mulVec e) +
      dotProduct z (E.V.mulVec (S (Ymat.mulVec ((fun a => data.Z a l) - z')))) -
      dotProduct z (E.V.mulVec w) := by
    have h1 : Ehat.V.mulVec e = E.V.mulVec w + E.V.mulVec (S (Ymat.mulVec z')) := by
      rw [he_eq, augExtSpace_V_mulVec, augPhi_augJoin, Matrix.mulVec_add]
    have h2 : E.V.mulVec (S (Ymat.mulVec ((fun a => data.Z a l) - z'))) =
        E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a l))) - E.V.mulVec (S (Ymat.mulVec z')) := by
      rw [Matrix.mulVec_sub, map_sub, Matrix.mulVec_sub]
    rw [h1, h2, dotProduct_add, dotProduct_sub]; ring
  have hdiff_supp : ∀ a : Fin data.k, (data.blockOf a).1 < j → ((fun a => data.Z a l) - z') a = 0 := fun a hlt => by
    have h0 := he_diff.2 a hlt
    have hsub : augRight (e - vHat) a = z' a - data.Z a l := by
      have hvR : vHat (Fin.natAdd m a) = data.Z a l :=
        congrFun (augRight_augJoin (v l - S (coord (v l))) (fun a' => data.Z a' l)) a
      change e (Fin.natAdd m a) - vHat (Fin.natAdd m a) = e (Fin.natAdd m a) - data.Z a l
      rw [hvR]
    rw [hsub] at h0
    simp only [Pi.sub_apply]; linarith only [h0]
  -- Bound `l2Norm z' ≤ 100 * q^{100002}`, `l2Norm Z_l ≤ 4 * q^{100001}`, and `extSeminorm E w ≤ q^{600000}`!
  obtain ⟨hPhiΛ, hR_bd⟩ := augExtSpace_seminorm_bounds E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1) e
  have hsqrt_pen : Real.sqrt (priorAugWPen q) = (q : ℝ) ^ (-100002 : ℤ) := by
    unfold priorAugWPen
    rw [show (q : ℝ) ^ (-200004 : ℤ) = ((q : ℝ) ^ (-100002 : ℤ)) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul]; congr 1]
    exact Real.sqrt_sq (by positivity)
  have hz'_norm : l2Norm z' ≤ 100 * (q : ℝ) ^ (100002 : ℕ) := by
    rw [hsqrt_pen] at hR_bd
    have h1 := hR_bd.trans he_sem
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (100002 : ℕ))
    have hlhs : (q : ℝ) ^ (100002 : ℕ) * ((q : ℝ) ^ (-100002 : ℤ) * l2Norm z') = l2Norm z' := by
      rw [← mul_assoc, ← zpow_natCast (q : ℝ) 100002, ← zpow_add₀ hq_pos.ne']
      norm_num
    linarith only [h2, hlhs]
  have hq_ge300 : (300 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (300 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hZl_norm : l2Norm (fun a => data.Z a l) ≤ 4 * (q : ℝ) ^ (100001 : ℕ) := by
    have h1 := data.Z_full_norm l
    have h2 : 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ≤ (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 := by
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1_r]
      have hq101 : (q : ℝ) ^ (100001 : ℕ) = (q : ℝ) ^ (100000 : ℕ) * (q : ℝ) := pow_succ (q : ℝ) 100000
      have hrew : (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ^ 2 := by
        rw [hq101, mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
        generalize ((q : ℝ) ^ (100000 : ℕ)) ^ 2 = Q0; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hq2 (by positivity)
    have hrt := Real.sqrt_le_sqrt (h1.trans h2)
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hdiff_norm : l2Norm ((fun a => data.Z a l) - z') ≤ (q : ℝ) ^ (600000 : ℕ) := by
    have htri : l2Norm ((fun a => data.Z a l) - z') ≤ l2Norm (fun a => data.Z a l) + l2Norm z' := by
      have hsq : l2NormSq ((fun a => data.Z a l) - z') ≤ (l2Norm (fun a => data.Z a l) + l2Norm z') ^ 2 := by
        have hexp : l2NormSq ((fun a => data.Z a l) - z') =
            l2NormSq (fun a => data.Z a l) - 2 * dotProd (fun a => data.Z a l) z' + l2NormSq z' := by
          unfold l2NormSq dotProd
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
        have hcs := (abs_le.mp (abs_dotProd_le_l2 (fun a => data.Z a l) z')).1
        have h1 := l2Norm_sq (fun a => data.Z a l); have h2 := l2Norm_sq z'
        nlinarith only [hexp, hcs, h1, h2]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt
    have hpow1 : (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) ^ (100002 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hpow2 : 104 * (q : ℝ) ^ (100002 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
      calc 104 * (q : ℝ) ^ (100002 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (100002 : ℕ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hq_ge300]) (by positivity)
        _ = (q : ℝ) ^ (100003 : ℕ) := by rw [show (100003 : ℕ) = 100002 + 1 from rfl]; exact (pow_succ' (q : ℝ) 100002).symm
        _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [htri, hZl_norm, hz'_norm, hpow1, hpow2]
  have hw_Λ : extSeminorm E w ≤ (q : ℝ) ^ (600000 : ℕ) := by
    have hweq : w = augPhi S Ymat e + (-(S (Ymat.mulVec z'))) := by
      rw [he_eq, augPhi_augJoin]; abel
    rw [hweq]
    have htri := (extSeminorm_props E).2.2.2.2.1 (augPhi S Ymat e) (-(S (Ymat.mulVec z')))
    have hneg : extSeminorm E (-(S (Ymat.mulVec z'))) = extSeminorm E (S (Ymat.mulVec z')) :=
      (extSeminorm_props E).2.2.1 _
    rw [hneg] at htri
    have hSY_Λ : extSeminorm E (S (Ymat.mulVec z')) ≤ 200 * (q : ℝ) ^ (100004 : ℕ) := by
      have h1 : extSeminorm E (S (Ymat.mulVec z')) ≤ Real.sqrt (q : ℝ) * l2Norm (Ymat.mulVec z') :=
        (le_max_right _ _).trans (hS_norm _)
      have h2 := prior_Ymat_op_le hq1 hX data hk_le z'
      have hsq_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1_r])
          _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
      calc extSeminorm E (S (Ymat.mulVec z'))
          ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm z') :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ ≤ (q : ℝ) * (2 * (q : ℝ) * (100 * (q : ℝ) ^ (100002 : ℕ))) :=
            mul_le_mul hsq_le (mul_le_mul_of_nonneg_left hz'_norm (by positivity))
              (mul_nonneg (by positivity) (l2Norm_nonneg z')) hq_pos.le
        _ = 200 * ((q : ℝ) * ((q : ℝ) * (q : ℝ) ^ (100002 : ℕ))) := by
            generalize (q : ℝ) ^ (100002 : ℕ) = Q0; ring
        _ = 200 * (q : ℝ) ^ (100004 : ℕ) := by rw [← pow_succ', ← pow_succ']
    have hpow : 100 + 200 * (q : ℝ) ^ (100004 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
      have h100 : (100 : ℝ) ≤ (q : ℝ) ^ (100004 : ℕ) := by
        calc (100 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge300]
          _ = (q : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (q : ℝ) ^ (100004 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      calc 100 + 200 * (q : ℝ) ^ (100004 : ℕ) ≤ 201 * (q : ℝ) ^ (100004 : ℕ) := by linarith only [h100]
        _ ≤ (q : ℝ) * (q : ℝ) ^ (100004 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge300]) (by positivity)
        _ = (q : ℝ) ^ (100005 : ℕ) := by rw [show (100005 : ℕ) = 100004 + 1 from rfl]; exact (pow_succ' (q : ℝ) 100004).symm
        _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [htri, hPhiΛ.trans he_sem, hSY_Λ, hpow]
  have hwK : w ∈ Ksub := he_mem.1
  have hterm1 : |dotProduct z (E.V.mulVec (S (Ymat.mulVec ((fun a => data.Z a l) - z'))))| ≤
      (q : ℝ) ^ (600000 : ℕ) * priorProjNorm E S Ymat data.blockOf j z :=
    (abs_dot_VSY_le_projNorm E S Ymat data.blockOf j z _ hdiff_supp).trans
      (mul_le_mul_of_nonneg_right hdiff_norm (priorProjNorm_nonneg ..))
  have hterm2 : |dotProduct z (E.V.mulVec w)| ≤ (q : ℝ) ^ (600000 : ℕ) * dualNormK E Ksub z :=
    (abs_dotProduct_le_dualNormK hPosDef z hwK).trans
      (mul_le_mul_of_nonneg_right hw_Λ (dualNormK_nonneg hPosDef z))
  rw [hsplit]
  have htri1 := abs_sub (dotProduct z (Ehat.V.mulVec e) +
    dotProduct z (E.V.mulVec (S (Ymat.mulVec ((fun a => data.Z a l) - z'))))) (dotProduct z (E.V.mulVec w))
  have htri2 := abs_add_le (dotProduct z (Ehat.V.mulVec e))
    (dotProduct z (E.V.mulVec (S (Ymat.mulVec ((fun a => data.Z a l) - z')))))
  linarith

/-- Continuity of `costCb E b H K ν μ` in the reference law `ν` on `ProbSimplex (Fin d × Bool)`. -/
lemma costCb_continuousOn_first {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m) (b : ℝ)
    (H K : Submodule ℝ (Fin m → ℝ)) (μ : Fin d × Bool → ℝ) :
    ContinuousOn (fun ν : Fin d × Bool → ℝ => costCb E b H K ν μ) (ProbSimplex (Fin d × Bool)) := by
  have hlawU_cont : Continuous (fun ν : Fin d × Bool → ℝ => lawU ν) := by
    refine continuous_pi fun j => ?_
    unfold lawU lawUnsigned
    exact continuous_const.add (continuous_const.mul
      ((continuous_apply (j, true)).add (continuous_apply (j, false))))
  have hlawU_gt1 : ∀ ν ∈ ProbSimplex (Fin d × Bool), ∀ j : Fin d, 1 < lawU ν j := fun ν hν j => by
    unfold lawU lawUnsigned
    have hnn : 0 ≤ (d : ℝ) * (ν (j, true) + ν (j, false)) :=
      mul_nonneg (Nat.cast_nonneg d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))
    linarith
  have hgam_cont : ∀ (S : Submodule ℝ (Fin m → ℝ)),
      ContinuousOn (fun ν : Fin d × Bool → ℝ => extGamma E S (lawU ν)) (ProbSimplex (Fin d × Bool)) := fun S => by
    obtain ⟨L, hL_fderiv, _, _⟩ := extGamma_variation hd E S
    intro ν hν
    exact ((hL_fderiv (lawU ν) (hlawU_gt1 ν hν)).1.continuousAt.comp hlawU_cont.continuousAt).continuousWithinAt
  have hent_cont : ContinuousOn (fun ν : Fin d × Bool → ℝ => priceEntropy ν μ) (ProbSimplex (Fin d × Bool)) := by
    unfold priceEntropy phiRem
    refine continuousOn_finsetSum Finset.univ fun s _ => ?_
    have hs_cont : Continuous (fun ν : Fin d × Bool → ℝ => (2 : ℝ) + (d : ℝ) * ν s) :=
      continuous_const.add (continuous_const.mul (continuous_apply s))
    have hs_maps : Set.MapsTo (fun ν : Fin d × Bool → ℝ => (2 : ℝ) + (d : ℝ) * ν s)
        (ProbSimplex (Fin d × Bool)) (Set.Ici (1 : ℝ)) := fun ν hν => by
      have hnn : 0 ≤ (d : ℝ) * ν s := mul_nonneg (Nat.cast_nonneg d) (hν.1 s)
      show (1 : ℝ) ≤ 2 + (d : ℝ) * ν s; linarith only [hnn]
    have hphi_c : ContinuousOn (fun ν => pricePhi (2 + (d : ℝ) * ν s)) (ProbSimplex (Fin d × Bool)) :=
      continuousOn_pricePhi.comp hs_cont.continuousOn hs_maps
    have hphi'_c : ContinuousOn (fun ν => pricePhi' (2 + (d : ℝ) * ν s)) (ProbSimplex (Fin d × Bool)) :=
      continuousOn_pricePhi'.comp hs_cont.continuousOn hs_maps
    exact (continuousOn_const.sub hphi_c).sub (hphi'_c.mul (continuousOn_const.sub hs_cont.continuousOn))
  unfold costCb extDelta extG
  exact continuousOn_const.add (continuousOn_const.mul
    (((continuousOn_const.add (hgam_cont H)).sub (continuousOn_const.add (hgam_cont K))).add hent_cont))

/-- Stopping time predicate on a `FiniteFiltration Ω T`. -/
def IsStoppingTime {Ω : Type*} [Fintype Ω] {T : ℕ}
    (F : FiniteFiltration Ω T) (τ : Ω → Fin (T + 1)) : Prop :=
  ∀ (t : Fin (T + 1)) (ω₁ ω₂ : Ω), ω₂ ∈ F.atom t ω₁ → (τ ω₁ = t ↔ τ ω₂ = t)

lemma finiteFiltration_atom_mono {Ω : Type*} [Fintype Ω] {T : ℕ}
    (F : FiniteFiltration Ω T) {t₁ t₂ : Fin (T + 1)} (ht : t₁ ≤ t₂) (ω : Ω) :
    F.atom t₂ ω ⊆ F.atom t₁ ω := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t₁.1 ≤ t₂.1 from ht)
  induction k generalizing t₂ with
  | zero =>
    have heq : t₂ = t₁ := Fin.ext (by omega)
    rw [heq]
  | succ k ih =>
    have hlt : t₁.1 + k < T := by have := t₂.2; omega
    let tm : Fin T := ⟨t₁.1 + k, hlt⟩
    have ht2 : t₂ = tm.succ := Fin.ext (by simp only [Fin.val_succ, tm]; omega)
    rw [ht2]
    exact (F.atom_refine tm ω).trans (ih (show t₁ ≤ tm.castSucc from Nat.le_add_right t₁.1 k) rfl)

/-- Stopped filtration `ℱ_{S_0} ⊆ ℱ_{S_1} ⊆ ... ⊆ ℱ_{S_M}` for a monotone sequence of stopping times. -/
def stoppedFiltration {Ω : Type*} [Fintype Ω] {T M : ℕ}
    (F : FiniteFiltration Ω T) (S : Fin (M + 1) → Ω → Fin (T + 1))
    (hS_stop : ∀ k, IsStoppingTime F (S k))
    (hS_mono : ∀ (k : Fin M) ω, S k.castSucc ω ≤ S k.succ ω) :
    FiniteFiltration Ω M where
  p := F.p
  hp_nn := F.hp_nn
  hp_sum := F.hp_sum
  atom := fun k ω => F.atom (S k ω) ω
  atom_mem := fun k ω => F.atom_mem (S k ω) ω
  atom_eq := fun k ω₁ ω₂ hmem => by
    have hSeq : S k ω₂ = S k ω₁ := ((hS_stop k (S k ω₁) ω₁ ω₂ hmem).mp rfl)
    rw [hSeq, F.atom_eq (S k ω₁) ω₁ ω₂ hmem]
  atom_refine := fun k ω => finiteFiltration_atom_mono F (hS_mono k ω) ω

/-- Optional stopping theorem for finite law martingales: `μ_{S_k}` is a law martingale on `ℱ_{S_k}`! -/
lemma isLawMartingale_stopped {Ω : Type*} [Fintype Ω] {T M d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (S : Fin (M + 1) → Ω → Fin (T + 1))
    (hS_stop : ∀ k, IsStoppingTime F (S k))
    (hS_mono : ∀ (k : Fin M) ω, S k.castSucc ω ≤ S k.succ ω) :
    IsLawMartingale (stoppedFiltration F S hS_stop hS_mono) (fun k ω => μ (S k ω) ω) := by
  classical
  refine ⟨fun k ω => hM.prob (S k ω) ω, fun k ω₁ ω₂ hmem => ?_, fun k ω₀ s => ?_⟩
  · have hSeq : S k ω₂ = S k ω₁ := (hS_stop k (S k ω₁) ω₁ ω₂ hmem).mp rfl
    rw [hSeq, hM.adapted (S k ω₁) ω₁ ω₂ hmem]
  · -- Partition `F.atom (S k ω₀) ω₀` into `F_stop.atom k.succ`-atoms and telescope both sides to `Fin.last T`!
    let F_s := stoppedFiltration F S hS_stop hS_mono
    change (∑ ω ∈ F_s.atom k.castSucc ω₀, F.p ω) * μ (S k.castSucc ω₀) ω₀ s =
      ∑ ω ∈ F_s.atom k.castSucc ω₀, F.p ω * μ (S k.succ ω) ω s
    rw [show F_s.atom k.castSucc ω₀ = F.atom (S k.castSucc ω₀) ω₀ from rfl,
      isLawMartingale_mart_last hM (S k.castSucc ω₀) ω₀ s]
    let A := F_s.atom k.castSucc ω₀
    let subAtoms : Finset (Finset Ω) := A.image (F_s.atom k.succ)
    have hsub_le : ∀ ω ∈ A, F_s.atom k.succ ω ⊆ A := fun ω hω => by
      have h1 := F_s.atom_refine k ω
      rwa [F_s.atom_eq k.castSucc ω₀ ω hω] at h1
    have hpart : A = subAtoms.biUnion id := by
      ext ω
      simp only [Finset.mem_biUnion, id_eq, subAtoms, Finset.mem_image]
      constructor
      · intro hω; exact ⟨F_s.atom k.succ ω, ⟨ω, hω, rfl⟩, F_s.atom_mem k.succ ω⟩
      · rintro ⟨_, ⟨ω₁, hω₁, rfl⟩, hω⟩; exact hsub_le ω₁ hω₁ hω
    have hdisj : (subAtoms : Set (Finset Ω)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp hB₁ with ⟨ω₁, _, rfl⟩
      rcases Finset.mem_image.mp hB₂ with ⟨ω₂, _, rfl⟩
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]; intro ω h1 h2
      exact hne ((F_s.atom_eq k.succ ω₁ ω h1).symm.trans (F_s.atom_eq k.succ ω₂ ω h2))
    change ∑ ω ∈ A, F.p ω * μ (Fin.last T) ω s = ∑ ω ∈ A, F.p ω * μ (S k.succ ω) ω s
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun B hB => ?_
    rcases Finset.mem_image.mp hB with ⟨ω₁, _, rfl⟩
    change ∑ ω ∈ F.atom (S k.succ ω₁) ω₁, F.p ω * μ (Fin.last T) ω s =
      ∑ ω ∈ F.atom (S k.succ ω₁) ω₁, F.p ω * μ (S k.succ ω) ω s
    rw [← isLawMartingale_mart_last hM (S k.succ ω₁) ω₁ s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hSeq : S k.succ ω = S k.succ ω₁ := (hS_stop k.succ (S k.succ ω₁) ω₁ ω hω).mp rfl
    rw [hSeq, hM.adapted (S k.succ ω₁) ω₁ ω hω]

/-- **Stopped-interval filtration summation (`eq_filtration_stopped_intervals`, Section 3.4 & 8.5)**:
for any finite collection of stopping-time intervals `[i, σ i)` (`active i` `ℱ_i`-adapted, `σ i` a
stopping time `> i`) that are pairwise disjoint at every `ω`, and any antitone chain `H_chain`,
the expected sum of `(extGamma H_i - extGamma H_{σ i}) + priceEntropy(μ_i, μ_{σ i})` over active `i`
is bounded by `4 * (extGamma H_0 - extGamma H_T) + 16000000 * E[priceEntropy(ν_*, μ_T)]`! -/
theorem eq_filtration_stopped_intervals {Ω : Type*} [Fintype Ω] {T m_int d m : ℕ}
    (hd : 1 ≤ d) (hm_le : m_int ≤ T) (E : ExtSpace d m)
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (H_chain : Fin (T + 1) → Submodule ℝ (Fin m → ℝ))
    (hH_anti : ∀ t₁ t₂ : Fin (T + 1), t₁ ≤ t₂ → H_chain t₂ ≤ H_chain t₁)
    (active : Fin m_int → Ω → Bool)
    (hact_ad : ∀ i : Fin m_int, IsAdapted F ⟨i.1, by omega⟩ (active i))
    (σ : Fin m_int → Ω → Fin (T + 1))
    (hσ_stop : ∀ i : Fin m_int, IsStoppingTime F (σ i))
    (hσ_gt : ∀ (i : Fin m_int) ω, i.1 < (σ i ω).1)
    (hdisj : ∀ (ω : Ω) (i₁ i₂ : Fin m_int),
      active i₁ ω = true → active i₂ ω = true → i₁.1 < i₂.1 → (σ i₁ ω).1 ≤ i₂.1)
    {ν_star : Fin d × Bool → ℝ} (hν_star : IsProbVec ν_star) :
    ∑ ω : Ω, F.p ω * ∑ i : Fin m_int,
        (if active i ω = true then
          (extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
            extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
          priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω)
        else 0) ≤
      4 * (extGamma E (H_chain 0) (lawU ν_star) - extGamma E (H_chain (Fin.last T)) (lawU ν_star)) +
      16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω) := by
  classical
  -- Build the alternating sequence of `2 * m_int + 1` stopping times:
  -- `S 0 = 0`, `S (2k + 1) = nextActive (S (2k))`, `S (2k + 2) = σ (S (2k + 1))` (or `T`), `S (2 m_int + 1) = T`!
  let nextAct (τ : Ω → Fin (T + 1)) (ω : Ω) : Fin (T + 1) :=
    let cand := Finset.univ.filter fun i : Fin m_int => (τ ω).1 ≤ i.1 ∧ active i ω = true
    if h : cand.Nonempty then ⟨(cand.min' h).1, by have := (cand.min' h).2; omega⟩ else Fin.last T
  have hnextAct_ge : ∀ τ ω, τ ω ≤ nextAct τ ω := fun τ ω => by
    dsimp only [nextAct]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
    · exact Nat.le_of_lt_succ (τ ω).2
  have hnextAct_stop : ∀ τ, IsStoppingTime F τ → IsStoppingTime F (nextAct τ) := by
    intro τ hτ t ω₁ ω₂ hmem
    have hτ_le : ∀ r : Fin (T + 1), r ≤ t → (τ ω₁ = r ↔ τ ω₂ = r) := fun r hr =>
      hτ r ω₁ ω₂ (finiteFiltration_atom_mono F hr ω₁ hmem)
    have hact_le : ∀ i : Fin m_int, i.1 ≤ t.1 → active i ω₂ = active i ω₁ := fun i hi =>
      hact_ad i ω₁ ω₂ (finiteFiltration_atom_mono F (show (⟨i.1, by omega⟩ : Fin (T + 1)) ≤ t from hi) ω₁ hmem)
    -- Show that for any `i` with `i.1 ≤ t.1`, `(τ ω₁).1 ≤ i.1 ↔ (τ ω₂).1 ≤ i.1`!
    have hτ_cmp : ∀ u : ℕ, u ≤ t.1 → ((τ ω₁).1 ≤ u ↔ (τ ω₂).1 ≤ u) := fun u hu => by
      constructor
      · intro h1
        have hlt : (τ ω₁).1 ≤ t.1 := h1.trans hu
        have heq := (hτ_le (τ ω₁) hlt).mp rfl
        rw [heq]; exact h1
      · intro h2
        have hlt : (τ ω₂).1 ≤ t.1 := h2.trans hu
        have heq := (hτ_le (τ ω₂) hlt).mpr rfl
        rw [heq]; exact h2
    have hiff : ∀ ωA ωB, (∀ u ≤ t.1, ((τ ωA).1 ≤ u ↔ (τ ωB).1 ≤ u)) →
        (∀ i : Fin m_int, i.1 ≤ t.1 → active i ωB = active i ωA) →
        nextAct τ ωA = t → nextAct τ ωB = t := fun ωA ωB hcmp hact hA => by
      dsimp only [nextAct] at hA ⊢
      split_ifs at hA with hneA
      · have hminA : (Finset.min' _ hneA).1 = t.1 := congrArg Fin.val hA
        set i0 := Finset.min' _ hneA
        have hi0_memA := Finset.min'_mem _ hneA
        have hi0_leA : (τ ωA).1 ≤ i0.1 := (Finset.mem_filter.mp hi0_memA).2.1
        have hi0_actA : active i0 ωA = true := (Finset.mem_filter.mp hi0_memA).2.2
        have hi0_memB : i0 ∈ Finset.univ.filter (fun i : Fin m_int => (τ ωB).1 ≤ i.1 ∧ active i ωB = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcmp i0.1 hminA.le).mp hi0_leA, by rw [hact i0 hminA.le]; exact hi0_actA⟩
        have hneB : (Finset.univ.filter fun i : Fin m_int => (τ ωB).1 ≤ i.1 ∧ active i ωB = true).Nonempty := ⟨i0, hi0_memB⟩
        rw [dite_eq_left hneB]
        refine Fin.ext (le_antisymm ?_ ?_)
        · exact Nat.le_trans (Finset.min'_le _ i0 hi0_memB) hminA.le
        · set i1 := Finset.min' _ hneB
          have hi1_le_t : i1.1 ≤ t.1 := Nat.le_trans (Finset.min'_le _ i0 hi0_memB) hminA.le
          have hi1_memB := Finset.min'_mem _ hneB
          have hi1_memA : i1 ∈ Finset.univ.filter (fun i : Fin m_int => (τ ωA).1 ≤ i.1 ∧ active i ωA = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcmp i1.1 hi1_le_t).mpr (Finset.mem_filter.mp hi1_memB).2.1,
              by rw [← hact i1 hi1_le_t]; exact (Finset.mem_filter.mp hi1_memB).2.2⟩
          rw [← hminA]; exact Finset.min'_le _ i1 hi1_memA
      · have htT : t = Fin.last T := hA.symm
        subst htT
        have hempB : ¬ (Finset.univ.filter fun i : Fin m_int => (τ ωB).1 ≤ i.1 ∧ active i ωB = true).Nonempty := by
          rintro ⟨i, hi⟩
          apply hneA
          have hilt : i.1 ≤ (Fin.last T).1 := by simp only [Fin.val_last]; omega
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcmp i.1 hilt).mpr (Finset.mem_filter.mp hi).2.1,
            by rw [← hact i hilt]; exact (Finset.mem_filter.mp hi).2.2⟩⟩
        rw [dite_eq_right hempB]
    exact ⟨hiff ω₁ ω₂ hτ_cmp hact_le,
      hiff ω₂ ω₁ (fun u hu => (hτ_cmp u hu).symm) (fun i hi => (hact_le i hi).symm)⟩
  let jumpSig (τ : Ω → Fin (T + 1)) (ω : Ω) : Fin (T + 1) :=
    if h : (τ ω).1 < m_int then σ ⟨(τ ω).1, h⟩ ω else Fin.last T
  have hjumpSig_ge : ∀ τ ω, τ ω ≤ jumpSig τ ω := fun τ ω => by
    dsimp only [jumpSig]
    split_ifs with h
    · exact (hσ_gt ⟨(τ ω).1, h⟩ ω).le
    · exact Nat.le_of_lt_succ (τ ω).2
  have hjumpSig_stop : ∀ τ, IsStoppingTime F τ → IsStoppingTime F (jumpSig τ) := by
    intro τ hτ t ω₁ ω₂ hmem
    have hτ_le : ∀ r : Fin (T + 1), r ≤ t → (τ ω₁ = r ↔ τ ω₂ = r) := fun r hr =>
      hτ r ω₁ ω₂ (finiteFiltration_atom_mono F hr ω₁ hmem)
    have hdir : ∀ ωA ωB,
        (∀ r : Fin (T + 1), r ≤ t → (τ ωA = r ↔ τ ωB = r)) →
        (∀ i : Fin m_int, σ i ωA = t → σ i ωB = t) →
        jumpSig τ ωA = t → jumpSig τ ωB = t := fun ωA ωB hτAB hσAB hA => by
      dsimp only [jumpSig] at hA ⊢
      split_ifs at hA with hltA
      · have hτA_lt_t : (τ ωA).1 < t.1 := by rw [← hA]; exact hσ_gt ⟨(τ ωA).1, hltA⟩ ωA
        have hτeq : τ ωB = τ ωA := (hτAB (τ ωA) (show τ ωA ≤ t from hτA_lt_t.le)).mp rfl
        have hltB : (τ ωB).1 < m_int := by rw [hτeq]; exact hltA
        rw [dite_eq_left hltB]
        have hfin : (⟨(τ ωB).1, hltB⟩ : Fin m_int) = ⟨(τ ωA).1, hltA⟩ := Fin.ext (by change (τ ωB).1 = (τ ωA).1; rw [hτeq])
        rw [hfin]; exact hσAB _ hA
      · have htT : t = Fin.last T := hA.symm
        subst htT
        split_ifs with hltB
        · exfalso; apply hltA
          have hτB_le : τ ωB ≤ Fin.last T := Nat.le_of_lt_succ (τ ωB).2
          have hτeq : τ ωA = τ ωB := (hτAB (τ ωB) hτB_le).mpr rfl
          rw [hτeq]; exact hltB
        · rfl
    exact ⟨hdir ω₁ ω₂ hτ_le (fun i hi => (hσ_stop i t ω₁ ω₂ hmem).mp hi),
      hdir ω₂ ω₁ (fun r hr => (hτ_le r hr).symm) (fun i hi => (hσ_stop i t ω₁ ω₂ hmem).mpr hi)⟩
  -- Define `Sseq : ℕ → Ω → Fin (T + 1)` recursively: `0`, then alternating `nextAct`, `jumpSig`!
  let Sseq : ℕ → Ω → Fin (T + 1) := fun k =>
    Nat.rec (motive := fun _ => Ω → Fin (T + 1)) (fun _ => 0)
      (fun n prev => if n % 2 = 0 then nextAct prev else jumpSig prev) k
  have hSseq_zero : Sseq 0 = fun _ => 0 := rfl
  have hSseq_succ : ∀ n, Sseq (n + 1) = if n % 2 = 0 then nextAct (Sseq n) else jumpSig (Sseq n) := fun _ => rfl
  have hSseq_stop : ∀ k, IsStoppingTime F (Sseq k) := by
    intro k; induction k with
    | zero => rw [hSseq_zero]; intro t ω₁ ω₂ _; exact Iff.rfl
    | succ k ih =>
      rw [hSseq_succ]; split_ifs
      · exact hnextAct_stop _ ih
      · exact hjumpSig_stop _ ih
  have hSseq_mono : ∀ k ω, Sseq k ω ≤ Sseq (k + 1) ω := fun k ω => by
    rw [hSseq_succ]; split_ifs
    · exact hnextAct_ge _ ω
    · exact hjumpSig_ge _ ω
  -- Define `S : Fin (2 * m_int + 2) → Ω → Fin (T + 1)` with `S (Fin.last _) = Fin.last T`!
  let M := 2 * m_int + 1
  let S : Fin (M + 1) → Ω → Fin (T + 1) := fun k ω =>
    if k.1 = M then Fin.last T else Sseq k.1 ω
  have hS_stop : ∀ k : Fin (M + 1), IsStoppingTime F (S k) := fun k => by
    dsimp only [S]; split_ifs
    · intro t ω₁ ω₂ _; exact Iff.rfl
    · exact hSseq_stop k.1
  have hS_mono : ∀ (k : Fin M) ω, S k.castSucc ω ≤ S k.succ ω := fun k ω => by
    dsimp only [S]
    have h1 : k.castSucc.1 ≠ M := Nat.ne_of_lt k.2
    rw [ite_eq_right h1]
    split_ifs
    · exact Fin.le_last _
    · exact hSseq_mono k.1 ω
  -- Key coverage claim: for EVERY `ω` and EVERY active `i : Fin m_int`, there exists `r : Fin m_int`
  -- such that `S ⟨2 * r.1 + 1, _⟩ ω = ⟨i.1, _⟩` AND `S ⟨2 * r.1 + 2, _⟩ ω = σ i ω`!
  have hcover : ∀ (ω : Ω) (i : Fin m_int), active i ω = true →
      ∃ r : Fin m_int, S ⟨2 * r.1 + 1, by omega⟩ ω = ⟨i.1, by omega⟩ ∧
        S ⟨2 * r.1 + 2, by omega⟩ ω = σ i ω := by
    intro ω
    -- Strong induction on `i.1`? Even simpler: prove by induction on `k` that `Sseq (2 * k + 1) ω` strictly increases
    -- through all active `i` (with `Sseq (2 * k) ω ≤ i` for the first active `i` not yet visited)!
    have hstep_strict : ∀ k, (Sseq (2 * k + 1) ω).1 < m_int →
        (Sseq (2 * k + 1) ω).1 < (Sseq (2 * (k + 1) + 1) ω).1 := fun k hlt => by
      have h1 : Sseq (2 * k + 2) ω = jumpSig (Sseq (2 * k + 1)) ω := by
        rw [hSseq_succ (2 * k + 1), ite_eq_right (by omega)]
      have h2 : (Sseq (2 * k + 1) ω).1 < (Sseq (2 * k + 2) ω).1 := by
        rw [h1]; dsimp only [jumpSig]; rw [dite_eq_left hlt]; exact hσ_gt ⟨(Sseq (2 * k + 1) ω).1, hlt⟩ ω
      exact lt_of_lt_of_le h2 (hSseq_mono (2 * k + 2) ω)
    have hge_k : ∀ k, min k m_int ≤ (Sseq (2 * k + 1) ω).1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        by_cases hlt : (Sseq (2 * k + 1) ω).1 < m_int
        · have hs := hstep_strict k hlt
          have h1 : k ≤ (Sseq (2 * k + 1) ω).1 := by omega
          omega
        · have hmon := (hSseq_mono (2 * k + 1) ω).trans (hSseq_mono (2 * k + 2) ω)
          have h1 : m_int ≤ (Sseq (2 * k + 1) ω).1 := by omega
          have h2 : m_int ≤ (Sseq (2 * (k + 1) + 1) ω).1 := le_trans h1 hmon
          omega
    intro i hi
    -- Let `r` be the largest `k ≤ m_int` with `(Sseq (2 * k) ω).1 ≤ i.1`!
    let Rset : Finset (Fin (m_int + 1)) := Finset.univ.filter fun k => (Sseq (2 * k.1) ω).1 ≤ i.1
    have hRne : Rset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_zero, Nat.mul_zero, hSseq_zero]; exact Nat.zero_le _⟩⟩
    set rMax := Rset.max' hRne
    have hr_le : (Sseq (2 * rMax.1) ω).1 ≤ i.1 := (Finset.mem_filter.mp (Finset.max'_mem Rset hRne)).2
    have hr_lt : rMax.1 < m_int := by
      by_contra hge
      have hrm : rMax.1 = m_int := by omega
      rw [hrm] at hr_le
      have hge_even : ∀ k, min k m_int ≤ (Sseq (2 * k) ω).1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h2k2]
          by_cases hlt : (Sseq (2 * k + 1) ω).1 < m_int
          · have h1 : Sseq (2 * k + 2) ω = jumpSig (Sseq (2 * k + 1)) ω := by
              rw [hSseq_succ (2 * k + 1), ite_eq_right (by omega)]
            have h2 : (Sseq (2 * k + 1) ω).1 < (Sseq (2 * k + 2) ω).1 := by
              rw [h1]; dsimp only [jumpSig]; rw [dite_eq_left hlt]; exact hσ_gt ⟨(Sseq (2 * k + 1) ω).1, hlt⟩ ω
            have h3 : (Sseq (2 * k) ω).1 ≤ (Sseq (2 * k + 1) ω).1 := hSseq_mono (2 * k) ω
            omega
          · have h3 : (Sseq (2 * k + 1) ω).1 ≤ (Sseq (2 * k + 2) ω).1 := hSseq_mono (2 * k + 1) ω
            have h4 : (Sseq (2 * k) ω).1 ≤ (Sseq (2 * k + 1) ω).1 := hSseq_mono (2 * k) ω
            omega
      have := hge_even m_int; omega
    -- At `rMax`: `Sseq (2 * rMax + 1) ω = nextAct (Sseq (2 * rMax)) ω`!
    -- Since `i` is active and `Sseq (2 * rMax) ≤ i`, `cand` is nonempty and its min `j₀` satisfies `j₀ ≤ i`.
    -- If `j₀ < i`, then by `hdisj`, `σ j₀ ≤ i`, so `Sseq (2 * (rMax + 1)) ω = σ j₀ ≤ i`, contradicting maximality of `rMax`!
    have hodd : Sseq (2 * rMax.1 + 1) ω = nextAct (Sseq (2 * rMax.1)) ω := by
      rw [hSseq_succ (2 * rMax.1), ite_eq_left (by omega)]
    have heven : Sseq (2 * rMax.1 + 2) ω = jumpSig (Sseq (2 * rMax.1 + 1)) ω := by
      rw [hSseq_succ (2 * rMax.1 + 1), ite_eq_right (by omega)]
    let cand := Finset.univ.filter fun j : Fin m_int => (Sseq (2 * rMax.1) ω).1 ≤ j.1 ∧ active j ω = true
    have hi_cand : i ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_le, hi⟩
    have hne : cand.Nonempty := ⟨i, hi_cand⟩
    set j₀ := cand.min' hne
    have hj₀_eq : Sseq (2 * rMax.1 + 1) ω = ⟨j₀.1, by omega⟩ := by
      rw [hodd]; dsimp only [nextAct]; rw [dite_eq_left hne]
    have hj₀_le : j₀.1 ≤ i.1 := Finset.min'_le cand i hi_cand
    have hj₀_act : active j₀ ω = true := (Finset.mem_filter.mp (Finset.min'_mem cand hne)).2.2
    have hjump_eq : Sseq (2 * rMax.1 + 2) ω = σ j₀ ω := by
      rw [heven]; dsimp only [jumpSig]; rw [hj₀_eq, dite_eq_left j₀.2]
    have hj₀_eq_i : j₀ = i := by
      by_contra hne_i
      have hlt : j₀.1 < i.1 := lt_of_le_of_ne hj₀_le (fun h => hne_i (Fin.ext h))
      have hσ_le : (σ j₀ ω).1 ≤ i.1 := hdisj ω j₀ i hj₀_act hi hlt
      have hnext_mem : (⟨rMax.1 + 1, by omega⟩ : Fin (m_int + 1)) ∈ Rset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [show 2 * (rMax.1 + 1) = 2 * rMax.1 + 2 by omega, hjump_eq]
        exact hσ_le
      have hle_max := Finset.le_max' Rset ⟨rMax.1 + 1, by omega⟩ hnext_mem
      have : rMax.1 + 1 ≤ rMax.1 := hle_max
      omega
    refine ⟨⟨rMax.1, hr_lt⟩, ?_, ?_⟩
    · dsimp only [S]; rw [ite_eq_right (by dsimp only [M]; omega), hj₀_eq]
      exact Fin.ext (congrArg (Fin.val : Fin m_int → ℕ) hj₀_eq_i)
    · dsimp only [S]
      have hneM : 2 * rMax.1 + 2 ≠ M := by dsimp only [M]; omega
      rw [ite_eq_right hneM, hjump_eq, hj₀_eq_i]
  -- Apply `eq_filtration_stopped` on `F_stop = stoppedFiltration F S hS_stop hS_mono`!
  let F_stop := stoppedFiltration F S hS_stop hS_mono
  have hM_stop := isLawMartingale_stopped hM S hS_stop hS_mono
  let H_stop : Fin (M + 1) → Ω → Submodule ℝ (Fin m → ℝ) := fun k ω => H_chain (S k ω)
  have hH_ad : ∀ k, IsAdapted F_stop k (H_stop k) := fun k ω₁ ω₂ hmem => by
    dsimp only [H_stop]
    have hSeq : S k ω₂ = S k ω₁ := (hS_stop k (S k ω₁) ω₁ ω₂ hmem).mp rfl
    rw [hSeq]
  have hH_dec : ∀ (k : Fin M) ω, H_stop k.succ ω ≤ H_stop k.castSucc ω := fun k ω =>
    hH_anti _ _ (hS_mono k ω)
  have hH_0 : ∀ ω, H_stop 0 ω = H_chain 0 := fun ω => by
    dsimp only [H_stop, S]
    have h0ne : (0 : Fin (M + 1)).1 ≠ M := by dsimp only [M]; simp
    rw [ite_eq_right h0ne]; change H_chain (Sseq 0 ω) = H_chain 0; rw [hSseq_zero]
  have hH_T : ∀ ω, H_stop (Fin.last M) ω = H_chain (Fin.last T) := fun ω => by
    dsimp only [H_stop, S]; simp only [Fin.val_last, ↓reduceIte]
  have hfilt := (eq_filtration_stopped hd E hM_stop H_stop (H_chain 0) (H_chain (Fin.last T))
    hH_ad hH_dec hH_0 hH_T hν_star).2
  -- Show our active-interval sum is ≤ the stopped-filtration sum at EVERY `ω`!
  have hpt_le : ∀ ω : Ω,
      ∑ i : Fin m_int,
        (if active i ω = true then
          (extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
            extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
          priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω)
        else 0) ≤
      ∑ k : Fin M,
        ((extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
          extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
         priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω)) := by
    intro ω
    have hterm_nn : ∀ k : Fin M,
        0 ≤ (extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
            extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
          priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω) := fun k => by
      have hu : ∀ j, 1 ≤ lawU (μ (S k.castSucc ω) ω) j := fun j => by
        unfold lawU lawUnsigned
        have hnn : 0 ≤ (d : ℝ) * (μ (S k.castSucc ω) ω (j, true) + μ (S k.castSucc ω) ω (j, false)) :=
          mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
            (add_nonneg ((hM.prob (S k.castSucc ω) ω).1 (j, true)) ((hM.prob (S k.castSucc ω) ω).1 (j, false)))
        linarith only [hnn]
      have h1 := (extGamma_mono_subspace hd E (hH_dec k ω) hu).1
      have h2 := priceEntropy_nonneg (hM.prob (S k.castSucc ω) ω) (hM.prob (S k.succ ω) ω)
      linarith
    let actSet := Finset.univ.filter fun i : Fin m_int => active i ω = true
    have hlhs : ∑ i : Fin m_int,
        (if active i ω = true then
          (extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
            extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
          priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω)
        else 0) =
      ∑ i ∈ actSet,
        ((extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
          extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
         priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω)) := by
      rw [← Finset.sum_filter]
    rw [hlhs]
    -- Map each active `i ∈ actSet` injectively to `k(i) = ⟨2 * r(i) + 1, _⟩ : Fin M`!
    choose rFun hr1 hr2 using fun (i : Fin m_int) (hi : i ∈ actSet) =>
      hcover ω i (Finset.mem_filter.mp hi).2
    let fMap : ∀ i : Fin m_int, i ∈ actSet → Fin M := fun i hi => ⟨2 * (rFun i hi).1 + 1, by dsimp only [M]; omega⟩
    have hf_inj : ∀ i₁ (hi₁ : i₁ ∈ actSet) i₂ (hi₂ : i₂ ∈ actSet), fMap i₁ hi₁ = fMap i₂ hi₂ → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have hrEq : rFun i₁ hi₁ = rFun i₂ hi₂ := Fin.ext (by
        have := congrArg Fin.val hEq; dsimp only [fMap] at this; omega)
      have hS1 := hr1 i₁ hi₁
      have hS2 := hr1 i₂ hi₂
      rw [hrEq] at hS1
      have hval := congrArg Fin.val (hS1.symm.trans hS2)
      exact Fin.ext hval
    calc ∑ i ∈ actSet,
          ((extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
            extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
           priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω))
        = ∑ i ∈ actSet.attach,
          ((extGamma E (H_stop (fMap i.1 i.2).castSucc ω) (lawU (μ (S (fMap i.1 i.2).castSucc ω) ω)) -
            extGamma E (H_stop (fMap i.1 i.2).succ ω) (lawU (μ (S (fMap i.1 i.2).castSucc ω) ω))) +
           priceEntropy (μ (S (fMap i.1 i.2).castSucc ω) ω) (μ (S (fMap i.1 i.2).succ ω) ω)) := by
          rw [← Finset.sum_attach actSet]
          refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
          dsimp only [H_stop]
          have hc1 : (fMap i hi).castSucc = ⟨2 * (rFun i hi).1 + 1, by omega⟩ := Fin.ext rfl
          have hc2 : (fMap i hi).succ = ⟨2 * (rFun i hi).1 + 2, by omega⟩ := Fin.ext rfl
          rw [hc1, hc2, hr1 i hi, hr2 i hi]
      _ ≤ ∑ k : Fin M,
          ((extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
            extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
           priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω)) := by
          let gStep : Fin M → ℝ := fun k =>
            (extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
              extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
            priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω)
          have hinj_on : Set.InjOn (fun x : {i // i ∈ actSet} => fMap x.1 x.2) ↑actSet.attach :=
            fun x _ y _ hEq => Subtype.ext (hf_inj x.1 x.2 y.1 y.2 hEq)
          change ∑ x ∈ actSet.attach, gStep (fMap x.1 x.2) ≤ ∑ k : Fin M, gStep k
          rw [← Finset.sum_image (f := gStep) hinj_on]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hterm_nn k
  calc ∑ ω : Ω, F.p ω * ∑ i : Fin m_int,
        (if active i ω = true then
          (extGamma E (H_chain ⟨i.1, by omega⟩) (lawU (μ ⟨i.1, by omega⟩ ω)) -
            extGamma E (H_chain (σ i ω)) (lawU (μ ⟨i.1, by omega⟩ ω))) +
          priceEntropy (μ ⟨i.1, by omega⟩ ω) (μ (σ i ω) ω)
        else 0)
      ≤ ∑ ω : Ω, F.p ω * ∑ k : Fin M,
        ((extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
          extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
         priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω)) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt_le ω) (F.hp_nn ω)
    _ = ∑ k : Fin M, ∑ ω : Ω, F_stop.p ω *
        ((extGamma E (H_stop k.castSucc ω) (lawU (μ (S k.castSucc ω) ω)) -
          extGamma E (H_stop k.succ ω) (lawU (μ (S k.castSucc ω) ω))) +
         priceEntropy (μ (S k.castSucc ω) ω) (μ (S k.succ ω) ω)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
    _ ≤ 4 * (extGamma E (H_chain 0) (lawU ν_star) - extGamma E (H_chain (Fin.last T)) (lawU ν_star)) +
        16000000 * ∑ ω : Ω, F.p ω * priceEntropy ν_star (μ (Fin.last T) ω) := by
        have hlast : ∀ ω, S (Fin.last M) ω = Fin.last T := fun ω => by
          dsimp only [S]; simp only [Fin.val_last, ↓reduceIte]
        simpa only [hlast, F_stop, stoppedFiltration] using hfilt

private def twoColorAux {Ω : Type*} {T m_int : ℕ}
    (σ : Fin m_int → Ω → Fin (T + 1)) (j : ℕ) (hj : j < m_int) (ω : Ω) : Bool :=
  let openSet := Finset.univ.filter fun i : Fin j => j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω).1
  if h : openSet.Nonempty then
    let i0 := openSet.min' h
    !(twoColorAux σ i0.1 (lt_trans i0.2 hj) ω)
  else false
termination_by j

/-- **Greedy 2-coloring of stopping-time intervals (`two_color_stopping_intervals`, Section 8.5)**:
given stopping times `σ i > i` such that at any stage `j` at most ONE earlier interval `[i, σ i)`
remains open, greedy coloring produces `ℱ_i`-adapted `col : Fin m_int → Ω → Bool` such that both
color classes consist of pairwise disjoint intervals! -/
theorem two_color_stopping_intervals {Ω : Type*} [Fintype Ω] {T m_int : ℕ} (hm_le : m_int ≤ T)
    (F : FiniteFiltration Ω T)
    (σ : Fin m_int → Ω → Fin (T + 1))
    (hσ_stop : ∀ i : Fin m_int, IsStoppingTime F (σ i))
    (_hσ_gt : ∀ (i : Fin m_int) ω, i.1 < (σ i ω).1)
    (hopen_le1 : ∀ (ω : Ω) (j : Fin m_int),
      (Finset.univ.filter fun i : Fin m_int => i.1 < j.1 ∧ j.1 < (σ i ω).1).card ≤ 1) :
    ∃ col : Fin m_int → Ω → Bool,
      (∀ i : Fin m_int, IsAdapted F ⟨i.1, by omega⟩ (col i)) ∧
      (∀ (c : Bool) (ω : Ω) (i₁ i₂ : Fin m_int),
        col i₁ ω = c → col i₂ ω = c → i₁.1 < i₂.1 → (σ i₁ ω).1 ≤ i₂.1) := by
  classical
  have hcol_ad : ∀ (j : ℕ) (hj : j < m_int), IsAdapted F ⟨j, by omega⟩ (twoColorAux σ j hj) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj ω₁ ω₂ hmem
      have hopen_iff : ∀ i : Fin j, j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω₁).1 ↔ j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω₂).1 := fun i => by
        have hle_iff : (σ ⟨i.1, lt_trans i.2 hj⟩ ω₁).1 ≤ j ↔ (σ ⟨i.1, lt_trans i.2 hj⟩ ω₂).1 ≤ j := by
          constructor
          · intro h1
            have hle : σ ⟨i.1, lt_trans i.2 hj⟩ ω₁ ≤ ⟨j, by omega⟩ := h1
            have heq := (hσ_stop ⟨i.1, lt_trans i.2 hj⟩ _ ω₁ ω₂ (finiteFiltration_atom_mono F hle ω₁ hmem)).mp rfl
            rw [heq]; exact h1
          · intro h2
            have hle : σ ⟨i.1, lt_trans i.2 hj⟩ ω₂ ≤ ⟨j, by omega⟩ := h2
            have heq := (hσ_stop ⟨i.1, lt_trans i.2 hj⟩ _ ω₁ ω₂ (finiteFiltration_atom_mono F hle ω₁ hmem)).mpr rfl
            rw [heq]; exact h2
        omega
      have hset_eq : (Finset.univ.filter fun i : Fin j => j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω₂).1) =
          (Finset.univ.filter fun i : Fin j => j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω₁).1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hopen_iff i).symm
      rw [twoColorAux, twoColorAux]
      simp only [hset_eq]
      split_ifs with hne
      · set i0 := (Finset.univ.filter fun i : Fin j => j < (σ ⟨i.1, lt_trans i.2 hj⟩ ω₁).1).min' hne
        congr 1
        exact ih i0.1 i0.2 (lt_trans i0.2 hj) ω₁ ω₂
          (finiteFiltration_atom_mono F (show (⟨i0.1, by omega⟩ : Fin (T + 1)) ≤ ⟨j, by omega⟩ from i0.2.le) ω₁ hmem)
      · rfl
  refine ⟨fun i ω => twoColorAux σ i.1 i.2 ω, fun i => hcol_ad i.1 i.2, fun c ω i₁ i₂ hc1 hc2 hlt => ?_⟩
  by_contra hgt
  push Not at hgt
  let openSet := Finset.univ.filter fun i : Fin i₂.1 => i₂.1 < (σ ⟨i.1, lt_trans i.2 i₂.2⟩ ω).1
  have hi1_mem : (⟨i₁.1, hlt⟩ : Fin i₂.1) ∈ openSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
  have hne : openSet.Nonempty := ⟨⟨i₁.1, hlt⟩, hi1_mem⟩
  have hmin_eq : openSet.min' hne = ⟨i₁.1, hlt⟩ := by
    have hcard : openSet.card ≤ 1 := by
      have hinj : openSet.card ≤ (Finset.univ.filter fun i : Fin m_int => i.1 < i₂.1 ∧ i₂.1 < (σ i ω).1).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin i₂.1 => (⟨i.1, lt_trans i.2 i₂.2⟩ : Fin m_int)) ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ hEq; exact Fin.ext (congrArg (Fin.val : Fin m_int → ℕ) hEq)
      exact hinj.trans (hopen_le1 ω i₂)
    have hmem_min := Finset.min'_mem openSet hne
    exact Finset.card_le_one.mp hcard _ hmem_min _ hi1_mem
  have hflip : twoColorAux σ i₂.1 i₂.2 ω = !(twoColorAux σ i₁.1 i₁.2 ω) := by
    conv_lhs => rw [twoColorAux]
    simp only [openSet, dite_eq_left hne, hmin_eq]
  dsimp only at hc1 hc2
  rw [hc1, hc2] at hflip
  cases c <;> simp at hflip

/-! ### Part 2: Reusable Backward Dyadic Hat-Chain Space (`BackwardHatSpace`) -/

/-- Exact 1-step Chapman-Kolmogorov composition of periodic hat weights for `j₁ ≤ j₂`:
`∑ s : Fin (2 ^ j₂), hatWeight j₂ t s * hatWeight j₁ (dyadicNode j₂ s) k = hatWeight j₁ t k`! -/
lemma hatWeight_comp {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (t : ℝ) (k : Fin (2 ^ j₁)) :
    ∑ s : Fin (2 ^ j₂), hatWeight j₂ t s * hatWeight j₁ (dyadicNode j₂ s) k = hatWeight j₁ t k := by
  let f : ℝ → ℝ := fun x => if x = dyadicNode j₁ k then 1 else 0
  have hf_interp : ∀ x : ℝ, hatInterpDyadic j₁ f x = hatWeight j₁ x k := fun x => by
    unfold hatInterpDyadic f
    have hbij : ∀ r : Fin (2 ^ j₁), dyadicNode j₁ r = dyadicNode j₁ k ↔ r = k := fun r => by
      constructor
      · intro h
        unfold dyadicNode at h
        have hpos : (0 : ℝ) < (2 ^ j₁ : ℝ) := by positivity
        have hcast : (r.1 : ℝ) = (k.1 : ℝ) := (div_left_inj' hpos.ne').mp h
        exact Fin.ext (by exact_mod_cast hcast)
      · intro h; rw [h]
    rw [Finset.sum_eq_single k (fun r _ hr => by simp [(hbij r).not.mpr hr])
      (fun hk => (hk (Finset.mem_univ k)).elim)]
    simp
  have hcomp := eq_hats (.dyadic j₂) (.dyadic j₁) f t
  simp only [hatInterp, DyadicScale.coarser, min_eq_right h12] at hcomp
  rw [hf_interp t] at hcomp
  rw [← hcomp]
  change ∑ s : Fin (2 ^ j₂), hatWeight j₂ t s * hatWeight j₁ (dyadicNode j₂ s) k =
    ∑ s : Fin (2 ^ j₂), hatWeight j₂ t s • hatInterpDyadic j₁ f (dyadicNode j₂ s)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, hf_interp (dyadicNode j₂ s)]

/-- Tuple of dyadic nodes across `m_st` stages with nondecreasing dyadic exponents `hExp`. -/
abbrev NodeTuple {m_st : ℕ} (hExp : Fin m_st → ℕ) : Type :=
  ∀ i : Fin m_st, Fin (2 ^ hExp i)

/-- Time at stage `k : Fin (m_st + 1)` (`dyadicNode (hExp k) (J k)` for `k < m_st`, terminal `τVal ω` at `m_st`). -/
noncomputable def stageTime {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (ω : Ω₀) (J : NodeTuple hExp) (k : Fin (m_st + 1)) : ℝ :=
  if h : k.1 < m_st then dyadicNode (hExp ⟨k.1, h⟩) (J ⟨k.1, h⟩) else τVal ω

/-- Backward Markov chain weight on `NodeTuple hExp` given terminal time `τVal ω`. -/
noncomputable def hatChainProb {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (ω : Ω₀) (J : NodeTuple hExp) : ℝ :=
  ∏ i : Fin m_st, hatWeight (hExp i) (stageTime τVal hExp ω J ⟨i.1 + 1, by omega⟩) (J i)

lemma hatChainProb_nonneg {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (ω : Ω₀) (J : NodeTuple hExp) : 0 ≤ hatChainProb τVal hExp ω J :=
  Finset.prod_nonneg fun _ _ => hatWeight_nonneg ..

/-- Partial backward-chain marginal over coordinates `< k` for any `k ≤ m_st`:
summing `∏_{i < k} hatWeight ...` over `J_0..J_{k-1}` equals `1`! -/
lemma hatChainProb_sum_prefix {Ω₀ : Type*} {m_st : ℕ} (_τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (_ω : Ω₀) : ∀ (k : ℕ) (hk : k ≤ m_st) (t_k : ℝ),
    ∑ J : ∀ i : Fin k, Fin (2 ^ hExp ⟨i.1, by omega⟩),
      ∏ i : Fin k, hatWeight (hExp ⟨i.1, by omega⟩)
        (if h : i.1 + 1 < k then dyadicNode (hExp ⟨i.1 + 1, by omega⟩) (J ⟨i.1 + 1, h⟩) else t_k) (J i) = 1 := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hk t_k
    -- Peel off coordinate `0` (Wait: peel off coordinate `k` (the LAST coordinate, which depends only on `t_k`)!)
    let equiv : (∀ i : Fin (k + 1), Fin (2 ^ hExp ⟨i.1, by omega⟩)) ≃
        (∀ i : Fin k, Fin (2 ^ hExp ⟨i.1, by omega⟩)) × Fin (2 ^ hExp ⟨k, by omega⟩) :=
      { toFun := fun J => (fun i => J i.castSucc, J (Fin.last k))
        invFun := fun p i => if h : i.1 < k then p.1 ⟨i.1, h⟩ else
          cast (congrArg (fun x => Fin (2 ^ hExp x)) (Fin.ext (by show k = i.1; have := i.2; omega))) p.2
        left_inv := fun J => funext fun i => by
          dsimp only; split_ifs with h
          · rfl
          · have heq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
            subst heq; rfl
        right_inv := fun p => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (Jpre : ∀ i : Fin k, Fin (2 ^ hExp ⟨i.1, by omega⟩)) (s : Fin (2 ^ hExp ⟨k, by omega⟩)),
        (∏ i : Fin (k + 1), hatWeight (hExp ⟨i.1, by omega⟩)
          (if h : i.1 + 1 < k + 1 then dyadicNode (hExp ⟨i.1 + 1, by omega⟩) (equiv.symm (Jpre, s) ⟨i.1 + 1, h⟩) else t_k)
          (equiv.symm (Jpre, s) i)) =
        (∏ i : Fin k, hatWeight (hExp ⟨i.1, by omega⟩)
          (if h : i.1 + 1 < k then dyadicNode (hExp ⟨i.1 + 1, by omega⟩) (Jpre ⟨i.1 + 1, h⟩)
            else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre i)) *
        hatWeight (hExp ⟨k, by omega⟩) t_k s := fun Jpre s => by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hlt1 : i.castSucc.1 < k := i.2
        have hlt2 : i.castSucc.1 + 1 < k + 1 := by simp [i.2]
        rw [dite_eq_left hlt2]
        dsimp only [equiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left hlt1]
        simp only [Fin.val_castSucc]
        by_cases hlt3 : i.1 + 1 < k
        · rw [dite_eq_left hlt3, dite_eq_left hlt3]
        · rw [dite_eq_right hlt3, dite_eq_right hlt3]
          have hdy : ∀ (a b : Fin m_st) (heq : b = a) (x : Fin (2 ^ hExp b)),
              dyadicNode (hExp a) (cast (congrArg (fun x => Fin (2 ^ hExp x)) heq) x) = dyadicNode (hExp b) x := by
            rintro a _ rfl x; rfl
          rw [hdy ⟨i.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.ext (by show k = i.1 + 1; omega)) s]
      · dsimp only [equiv, Equiv.coe_fn_symm_mk, Fin.val_last]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    calc ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
          ∑ Jpre : ∀ i : Fin k, Fin (2 ^ hExp ⟨i.1, by omega⟩),
            (∏ i : Fin k, hatWeight (hExp ⟨i.1, by omega⟩)
              (if h : i.1 + 1 < k then dyadicNode (hExp ⟨i.1 + 1, by omega⟩) (Jpre ⟨i.1 + 1, h⟩)
                else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre i)) *
            hatWeight (hExp ⟨k, by omega⟩) t_k s
        = ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
            (∑ Jpre : ∀ i : Fin k, Fin (2 ^ hExp ⟨i.1, by omega⟩),
              ∏ i : Fin k, hatWeight (hExp ⟨i.1, by omega⟩)
                (if h : i.1 + 1 < k then dyadicNode (hExp ⟨i.1 + 1, by omega⟩) (Jpre ⟨i.1 + 1, h⟩)
                  else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre i)) *
            hatWeight (hExp ⟨k, by omega⟩) t_k s := Finset.sum_congr rfl fun s _ => (Finset.sum_mul ..).symm
      _ = ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩), 1 * hatWeight (hExp ⟨k, by omega⟩) t_k s :=
          Finset.sum_congr rfl fun s _ => by rw [ih (by omega) (dyadicNode (hExp ⟨k, by omega⟩) s)]
      _ = 1 := by simp only [one_mul]; exact hatWeight_sum_one _ _

lemma hatChainProb_sum_one {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (ω : Ω₀) : ∑ J : NodeTuple hExp, hatChainProb τVal hExp ω J = 1 := by
  have h := hatChainProb_sum_prefix τVal hExp ω m_st le_rfl (τVal ω)
  simpa only [hatChainProb, stageTime] using h

/-- Marginal distribution of `J i` under `hatChainProb` is EXACTLY `hatWeight (hExp i) (τVal ω)`
whenever `hExp` is nondecreasing! -/
lemma hatChainProb_marginal_eq {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (hExp_mono : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    (ω : Ω₀) (i : Fin m_st) (s₀ : Fin (2 ^ hExp i)) :
    ∑ J ∈ Finset.univ.filter (fun J : NodeTuple hExp => J i = s₀), hatChainProb τVal hExp ω J =
      hatWeight (hExp i) (τVal ω) s₀ := by
  classical
  have hExp_le_of_le : ∀ (a b : Fin m_st), a.1 ≤ b.1 → hExp a ≤ hExp b := by
    intro a b hab
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hab
    induction g generalizing b with
    | zero => have : b = a := Fin.ext (by omega); rw [this]
    | succ g ihg =>
      have hb_prev : b.1 - 1 < m_st := by have := b.2; omega
      have h1 := ihg ⟨b.1 - 1, hb_prev⟩ (by show a.1 ≤ b.1 - 1; omega) (by show b.1 - 1 = a.1 + g; omega)
      have h2 := hExp_mono ⟨b.1 - 1, hb_prev⟩ (by show b.1 - 1 + 1 < m_st; have := b.2; omega)
      have hEq : (⟨b.1 - 1 + 1, by show b.1 - 1 + 1 < m_st; have := b.2; omega⟩ : Fin m_st) = b :=
        Fin.ext (by show b.1 - 1 + 1 = b.1; omega)
      rw [hEq] at h2; exact h1.trans h2
  -- Prove by induction on `k` (`i.1 < k ≤ m_st`) that marginal over coordinates `< k` gives `hatWeight (hExp i) t_k s₀`!
  have hgen : ∀ (k : ℕ) (hk : k ≤ m_st) (hik : i.1 < k) (t_k : ℝ),
      ∑ J ∈ Finset.univ.filter (fun J : (∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩)) =>
          J ⟨i.1, hik⟩ = s₀),
        ∏ r : Fin k, hatWeight (hExp ⟨r.1, by omega⟩)
          (if h : r.1 + 1 < k then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (J ⟨r.1 + 1, h⟩) else t_k) (J r) =
      hatWeight (hExp i) t_k s₀ := by
    intro k
    induction k with
    | zero => intro _ hik; omega
    | succ k ih =>
      intro hk hik t_k
      let equiv : (∀ r : Fin (k + 1), Fin (2 ^ hExp ⟨r.1, by omega⟩)) ≃
          (∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩)) × Fin (2 ^ hExp ⟨k, by omega⟩) :=
        { toFun := fun J => (fun r => J r.castSucc, J (Fin.last k))
          invFun := fun p r => if h : r.1 < k then p.1 ⟨r.1, h⟩ else
            cast (congrArg (fun x => Fin (2 ^ hExp x)) (Fin.ext (by show k = r.1; have := r.2; omega))) p.2
          left_inv := fun J => funext fun r => by
            dsimp only; split_ifs with h
            · rfl
            · have heq : r = Fin.last k := Fin.ext (by simp only [Fin.val_last]; have := r.2; omega)
              subst heq; rfl
          right_inv := fun p => Prod.ext (funext fun r => by simp [r.2]) (by simp) }
      have hsplit : ∀ (Jpre : ∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩)) (s : Fin (2 ^ hExp ⟨k, by omega⟩)),
          (∏ r : Fin (k + 1), hatWeight (hExp ⟨r.1, by omega⟩)
            (if h : r.1 + 1 < k + 1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (equiv.symm (Jpre, s) ⟨r.1 + 1, h⟩) else t_k)
            (equiv.symm (Jpre, s) r)) =
          (∏ r : Fin k, hatWeight (hExp ⟨r.1, by omega⟩)
            (if h : r.1 + 1 < k then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (Jpre ⟨r.1 + 1, h⟩)
              else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre r)) *
          hatWeight (hExp ⟨k, by omega⟩) t_k s := fun Jpre s => by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have hlt1 : r.castSucc.1 < k := r.2
          have hlt2 : r.castSucc.1 + 1 < k + 1 := by simp [r.2]
          rw [dite_eq_left hlt2]
          dsimp only [equiv, Equiv.coe_fn_symm_mk]
          rw [dite_eq_left hlt1]
          simp only [Fin.val_castSucc]
          by_cases hlt3 : r.1 + 1 < k
          · rw [dite_eq_left hlt3, dite_eq_left hlt3]
          · rw [dite_eq_right hlt3, dite_eq_right hlt3]
            have hdy : ∀ (a b : Fin m_st) (heq : b = a) (x : Fin (2 ^ hExp b)),
                dyadicNode (hExp a) (cast (congrArg (fun x => Fin (2 ^ hExp x)) heq) x) = dyadicNode (hExp b) x := by
              rintro a _ rfl x; rfl
            rw [hdy ⟨r.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.ext (by show k = r.1 + 1; omega)) s]
        · dsimp only [equiv, Equiv.coe_fn_symm_mk, Fin.val_last]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      by_cases hki : i.1 = k
      · -- Coordinate `k = i`: sum over all `Jpre` (= `1`!) with `s = s₀`!
        have hk_eq : k = i.1 := hki.symm
        subst hk_eq
        rw [Finset.sum_filter, ← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
        simp_rw [hsplit]
        have hcond : ∀ (Jpre : ∀ r : Fin i.1, Fin (2 ^ hExp ⟨r.1, by omega⟩)) (s : Fin (2 ^ hExp i)),
            (equiv.symm (Jpre, s) (Fin.last i.1) = s₀) ↔ s = s₀ := fun _ _ => by
          dsimp only [equiv, Equiv.coe_fn_symm_mk, Fin.val_last]; rw [dite_eq_right (by omega)]; rfl
        simp_rw [show ∀ Jpre s, (equiv.symm (Jpre, s) ⟨i.1, hik⟩ = s₀) = (s = s₀) from fun Jpre s => propext (hcond Jpre s)]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single s₀ (fun s _ hs => Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hs])
          (fun hs0 => (hs0 (Finset.mem_univ s₀)).elim)]
        simp only [↓reduceIte, ← Finset.sum_mul]
        rw [hatChainProb_sum_prefix τVal hExp ω i.1 (by omega) (dyadicNode (hExp ⟨i.1, by omega⟩) s₀), one_mul]
      · -- Coordinate `i < k`: sum over `Jpre` with `Jpre i = s₀` (gives `hatWeight (hExp i) (dyadicNode k s) s₀` by IH),
        -- then sum over `s` using `hatWeight_comp`!
        have hik' : i.1 < k := by omega
        have hExp_le : hExp i ≤ hExp ⟨k, by omega⟩ := hExp_le_of_le i ⟨k, by omega⟩ hik'.le
        rw [Finset.sum_filter, ← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
        simp_rw [hsplit]
        have hcond : ∀ (Jpre : ∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩)) (s : Fin (2 ^ hExp ⟨k, by omega⟩)),
            (equiv.symm (Jpre, s) ⟨i.1, hik⟩ = s₀) ↔ Jpre ⟨i.1, hik'⟩ = s₀ := fun Jpre s => by
          dsimp only [equiv, Equiv.coe_fn_symm_mk]; rw [dite_eq_left hik']
        simp_rw [show ∀ Jpre s, (equiv.symm (Jpre, s) ⟨i.1, hik⟩ = s₀) = (Jpre ⟨i.1, hik'⟩ = s₀) from
          fun Jpre s => propext (hcond Jpre s)]
        rw [Finset.sum_comm]
        calc (∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
              ∑ Jpre : ∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩),
                (if Jpre ⟨i.1, hik'⟩ = s₀ then
                  (∏ r : Fin k, hatWeight (hExp ⟨r.1, by omega⟩)
                    (if h : r.1 + 1 < k then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (Jpre ⟨r.1 + 1, h⟩)
                      else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre r)) *
                  hatWeight (hExp ⟨k, by omega⟩) t_k s
                else 0))
            = ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
                (∑ Jpre ∈ Finset.univ.filter (fun Jpre : (∀ r : Fin k, Fin (2 ^ hExp ⟨r.1, by omega⟩)) =>
                    Jpre ⟨i.1, hik'⟩ = s₀),
                  ∏ r : Fin k, hatWeight (hExp ⟨r.1, by omega⟩)
                    (if h : r.1 + 1 < k then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (Jpre ⟨r.1 + 1, h⟩)
                      else dyadicNode (hExp ⟨k, by omega⟩) s) (Jpre r)) *
                hatWeight (hExp ⟨k, by omega⟩) t_k s := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_mul, Finset.sum_filter]
          _ = ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
                hatWeight (hExp i) (dyadicNode (hExp ⟨k, by omega⟩) s) s₀ *
                hatWeight (hExp ⟨k, by omega⟩) t_k s :=
                Finset.sum_congr rfl fun s _ => by rw [ih (by omega) hik' (dyadicNode (hExp ⟨k, by omega⟩) s)]
          _ = ∑ s : Fin (2 ^ hExp ⟨k, by omega⟩),
                hatWeight (hExp ⟨k, by omega⟩) t_k s *
                hatWeight (hExp i) (dyadicNode (hExp ⟨k, by omega⟩) s) s₀ :=
                Finset.sum_congr rfl fun s _ => mul_comm _ _
          _ = hatWeight (hExp i) t_k s₀ := hatWeight_comp hExp_le t_k s₀
  simpa only [hatChainProb, stageTime] using hgen m_st le_rfl i.2 (τVal ω)

/-- Exact expectation of any piecewise-affine control `hatControl (hExp i) u` under `hatChainProb`! -/
lemma hatChainProb_expect_hatControl {Ω₀ : Type*} {m_st k : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (hExp_mono : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    (ω : Ω₀) (i : Fin m_st) (u : Fin (2 ^ hExp i) → Fin k → ℝ) :
    ∑ J : NodeTuple hExp, hatChainProb τVal hExp ω J • u (J i) =
      fun a => hatControl (hExp i) (fun s => u s a) (τVal ω) := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hatControl]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun J : NodeTuple hExp => J i) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hconst : ∑ J ∈ Finset.univ.filter (fun J : NodeTuple hExp => J i = s),
      hatChainProb τVal hExp ω J * u (J i) a =
      (∑ J ∈ Finset.univ.filter (fun J : NodeTuple hExp => J i = s),
        hatChainProb τVal hExp ω J) * u s a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2]
  rw [hconst, hatChainProb_marginal_eq τVal hExp hExp_mono ω i s]

lemma hatChainProb_expect_hatControl_scalar {Ω₀ : Type*} [Fintype Ω₀] {m_st : ℕ}
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (hExp_mono : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    (ρ : Ω₀ → ℝ) (i : Fin m_st) (g : Ω₀ → Fin (2 ^ hExp i) → ℝ) :
    ∑ x : Ω₀ × NodeTuple hExp, ρ x.1 * hatChainProb τVal hExp x.1 x.2 * g x.1 (x.2 i) =
      ∑ ω : Ω₀, ρ ω * hatControl (hExp i) (g ω) (τVal ω) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold hatControl
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun J : NodeTuple hExp => J i) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hconst : ∑ J ∈ Finset.univ.filter (fun J : NodeTuple hExp => J i = s),
      ρ ω * hatChainProb τVal hExp ω J * g ω (J i) =
      (∑ J ∈ Finset.univ.filter (fun J : NodeTuple hExp => J i = s),
        hatChainProb τVal hExp ω J) * (ρ ω * g ω s) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_filter.mp hJ).2]; ring
  rw [hconst, hatChainProb_marginal_eq τVal hExp hExp_mono ω i s]; ring

/-- Exact circular bracketing on the support of `hatChainProb`:
if `0 < hatChainProb τVal hExp ω J`, then for EVERY `i < k ≤ m_st`,
`circDist (stageTime τVal hExp ω J k) (dyadicNode (hExp i) (J i)) ≤ 2^{-hExp i}`! -/
lemma hatChainProb_circDist_le {Ω₀ : Type*} {m_st : ℕ} (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (hExp_mono : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    (ω : Ω₀) (J : NodeTuple hExp) (hpos : 0 < hatChainProb τVal hExp ω J)
    (i : Fin m_st) (k : Fin (m_st + 1)) (hik : i.1 < k.1) :
    circDist (stageTime τVal hExp ω J k) (dyadicNode (hExp i) (J i)) ≤ (2 : ℝ) ^ (-(hExp i : ℤ)) := by
  -- Every individual factor `hatWeight (hExp r) (stageTime (r+1)) (J r)` is strictly positive!
  have hfac_pos : ∀ r : Fin m_st,
      0 < hatWeight (hExp r) (stageTime τVal hExp ω J ⟨r.1 + 1, by omega⟩) (J r) := fun r => by
    by_contra hle; push Not at hle
    have h0 : hatWeight (hExp r) (stageTime τVal hExp ω J ⟨r.1 + 1, by omega⟩) (J r) = 0 :=
      le_antisymm hle (hatWeight_nonneg ..)
    have hp0 : hatChainProb τVal hExp ω J = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) h0
    linarith
  -- Induction on `d_gap = k.1 - (i.1 + 1)`: show `0 < hatWeight (hExp i) (stageTime k) (J i)`!
  have hExp_le_of_le : ∀ (a b : Fin m_st), a.1 ≤ b.1 → hExp a ≤ hExp b := by
    intro a b hab
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hab
    induction g generalizing b with
    | zero => have : b = a := Fin.ext (by omega); rw [this]
    | succ g ihg =>
      have hb_prev : b.1 - 1 < m_st := by have := b.2; omega
      have h1 := ihg ⟨b.1 - 1, hb_prev⟩ (by show a.1 ≤ b.1 - 1; omega) (by show b.1 - 1 = a.1 + g; omega)
      have h2 := hExp_mono ⟨b.1 - 1, hb_prev⟩ (by show b.1 - 1 + 1 < m_st; have := b.2; omega)
      have hEq : (⟨b.1 - 1 + 1, by show b.1 - 1 + 1 < m_st; have := b.2; omega⟩ : Fin m_st) = b :=
        Fin.ext (by show b.1 - 1 + 1 = b.1; omega)
      rw [hEq] at h2; exact h1.trans h2
  have hwt_pos : ∀ (d_gap : ℕ) (k' : Fin (m_st + 1)), k'.1 = i.1 + 1 + d_gap →
      0 < hatWeight (hExp i) (stageTime τVal hExp ω J k') (J i) := by
    intro d_gap
    induction d_gap with
    | zero =>
      intro k' hk'
      have hk_eq : k' = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hk_eq]; exact hfac_pos i
    | succ d' ih =>
      intro k' hk'
      have hk_prev : k'.1 - 1 < m_st := by have := k'.2; omega
      let r : Fin m_st := ⟨k'.1 - 1, hk_prev⟩
      have hr_succ : (⟨r.1 + 1, by omega⟩ : Fin (m_st + 1)) = k' := Fin.ext (by show k'.1 - 1 + 1 = k'.1; omega)
      have hprev := ih ⟨r.1, by omega⟩ (by show k'.1 - 1 = i.1 + 1 + d'; omega)
      have hst_r : stageTime τVal hExp ω J ⟨r.1, by omega⟩ = dyadicNode (hExp r) (J r) := by
        unfold stageTime; rw [dite_eq_left r.2]
      rw [hst_r] at hprev
      have hr_pos : 0 < hatWeight (hExp r) (stageTime τVal hExp ω J k') (J r) := by
        rw [← hr_succ]; exact hfac_pos r
      have hExp_le : hExp i ≤ hExp r := hExp_le_of_le i r (by show i.1 ≤ k'.1 - 1; omega)
      rw [← hatWeight_comp hExp_le (stageTime τVal hExp ω J k') (J i)]
      exact lt_of_lt_of_le (mul_pos hr_pos hprev)
        (Finset.single_le_sum
          (f := fun s => hatWeight (hExp r) (stageTime τVal hExp ω J k') s * hatWeight (hExp i) (dyadicNode (hExp r) s) (J i))
          (fun s _ => mul_nonneg (hatWeight_nonneg ..) (hatWeight_nonneg ..))
          (Finset.mem_univ (J r)))
  exact circDist_le_spacing_of_hatWeight_pos (hExp i) (stageTime τVal hExp ω J k) (J i)
    (hwt_pos (k.1 - (i.1 + 1)) k (by omega))

open Classical in
/-- Extended filtration `F_ext` on `Ω₀ × NodeTuple hExp` disclosing `(prefMap t ω, J_0..J_t)` at stage `t < m_st`
and the full outcome at stage `m_st`. -/
noncomputable def extHatFiltration {Ω₀ : Type*} [Fintype Ω₀]
    {m_st : ℕ} {Pref : Fin m_st → Type*}
    (ρ : Ω₀ → ℝ) (hρ : ρ ∈ ProbSimplex Ω₀)
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (prefMap : ∀ i : Fin m_st, Ω₀ → Pref i)
    (hpref_ref : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st) (ω₁ ω₂ : Ω₀),
      prefMap ⟨i.1 + 1, hi⟩ ω₂ = prefMap ⟨i.1 + 1, hi⟩ ω₁ → prefMap i ω₂ = prefMap i ω₁) :
    FiniteFiltration (Ω₀ × NodeTuple hExp) m_st where
  p := fun x => ρ x.1 * hatChainProb τVal hExp x.1 x.2
  hp_nn := fun x => mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg τVal hExp x.1 x.2)
  hp_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hatChainProb_sum_one, mul_one]
    exact hρ.2
  atom := fun t x =>
    if h : t.1 < m_st then
      Finset.univ.filter fun y : Ω₀ × NodeTuple hExp =>
        prefMap ⟨t.1, h⟩ y.1 = prefMap ⟨t.1, h⟩ x.1 ∧
        ∀ r : Fin (t.1 + 1), y.2 ⟨r.1, by omega⟩ = x.2 ⟨r.1, by omega⟩
    else {x}
  atom_mem := fun t x => by
    split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ => rfl⟩
    · exact Finset.mem_singleton_self x
  atom_eq := fun t x₁ x₂ hmem => by
    split_ifs at hmem ⊢ with h
    · obtain ⟨hP, hJ⟩ := (Finset.mem_filter.mp hmem).2
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hP]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun r => (h2 r).trans (by first | exact hJ r | exact (hJ r).symm)⟩
    · rw [Finset.mem_singleton.mp hmem]
  atom_refine := fun t x => by
    intro y hy
    have hlt1 : t.castSucc.1 < m_st := t.2
    rw [dite_eq_left hlt1]
    by_cases hlt2 : t.succ.1 < m_st
    · rw [dite_eq_left hlt2] at hy
      obtain ⟨hP, hJ⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hpref_ref t hlt2 x.1 y.1 hP,
        fun r => hJ ⟨r.1, by have := r.2; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega⟩⟩
    · rw [dite_eq_right hlt2, Finset.mem_singleton] at hy
      rw [hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ => rfl⟩

open Classical in
lemma mem_extHatFiltration_atom_lt {Ω₀ : Type*} [Fintype Ω₀] {m_st : ℕ} {Pref : Fin m_st → Type*}
    {ρ : Ω₀ → ℝ} {hρ : ρ ∈ ProbSimplex Ω₀} {τVal : Ω₀ → ℝ} {hExp : Fin m_st → ℕ}
    {prefMap : ∀ i : Fin m_st, Ω₀ → Pref i}
    {hpref_ref : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st) (ω₁ ω₂ : Ω₀),
      prefMap ⟨i.1 + 1, hi⟩ ω₂ = prefMap ⟨i.1 + 1, hi⟩ ω₁ → prefMap i ω₂ = prefMap i ω₁}
    {t : Fin (m_st + 1)} (ht : t.1 < m_st) {x y : Ω₀ × NodeTuple hExp}
    (hmem : y ∈ (extHatFiltration ρ hρ τVal hExp prefMap hpref_ref).atom t x) :
    prefMap ⟨t.1, ht⟩ y.1 = prefMap ⟨t.1, ht⟩ x.1 ∧
      ∀ r : Fin (t.1 + 1), y.2 ⟨r.1, by omega⟩ = x.2 ⟨r.1, by omega⟩ := by
  dsimp only [extHatFiltration] at hmem
  rw [dite_eq_left ht] at hmem
  exact (Finset.mem_filter.mp hmem).2

open Classical in
/-- Prescribed conditional node law `ν_i(p, s) = E[μTerm | prefMap i = p, J i = s]` (fallback `ν₀` at mass `0`). -/
noncomputable def prescNodeLaw {Ω₀ : Type*} [Fintype Ω₀] {m_st d : ℕ}
    {Pref : Fin m_st → Type*}
    (ρ : Ω₀ → ℝ) (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (prefMap : ∀ i : Fin m_st, Ω₀ → Pref i)
    (μTerm : Ω₀ → Fin d × Bool → ℝ) (ν₀ : Fin d × Bool → ℝ)
    (i : Fin m_st) (p : Pref i) (s : Fin (2 ^ hExp i)) : Fin d × Bool → ℝ :=
  let S := Finset.univ.filter fun x : Ω₀ × NodeTuple hExp => prefMap i x.1 = p ∧ x.2 i = s
  let mass := ∑ x ∈ S, ρ x.1 * hatChainProb τVal hExp x.1 x.2
  if mass = 0 then ν₀ else mass⁻¹ • ∑ x ∈ S, (ρ x.1 * hatChainProb τVal hExp x.1 x.2) • μTerm x.1

lemma isProbVec_prescNodeLaw {Ω₀ : Type*} [Fintype Ω₀] {m_st d : ℕ}
    {Pref : Fin m_st → Type*}
    {ρ : Ω₀ → ℝ} (hρ : ρ ∈ ProbSimplex Ω₀)
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (prefMap : ∀ i : Fin m_st, Ω₀ → Pref i)
    {μTerm : Ω₀ → Fin d × Bool → ℝ} (hμ : ∀ ω, IsProbVec (μTerm ω))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (i : Fin m_st) (p : Pref i) (s : Fin (2 ^ hExp i)) :
    IsProbVec (prescNodeLaw ρ τVal hExp prefMap μTerm ν₀ i p s) := by
  classical
  unfold prescNodeLaw
  dsimp only
  split_ifs with hm
  · exact hν₀
  · set S := Finset.univ.filter fun x : Ω₀ × NodeTuple hExp => prefMap i x.1 = p ∧ x.2 i = s
    set mass := ∑ x ∈ S, ρ x.1 * hatChainProb τVal hExp x.1 x.2
    have hnn : ∀ x ∈ S, 0 ≤ ρ x.1 * hatChainProb τVal hExp x.1 x.2 :=
      fun x _ => mul_nonneg (hρ.1 x.1) (hatChainProb_nonneg ..)
    have hmass_pos : 0 < mass := lt_of_le_of_ne (Finset.sum_nonneg hnn) (Ne.symm hm)
    constructor
    · intro a
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hmass_pos.le)
        (Finset.sum_nonneg fun x hx => mul_nonneg (hnn x hx) ((hμ x.1).1 a))
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∑ x ∈ S, ∑ a : Fin d × Bool, ρ x.1 * hatChainProb τVal hExp x.1 x.2 * μTerm x.1 a = mass := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, (hμ x.1).2, mul_one]
      rw [hinner, inv_mul_cancel₀ hm]

/-- Key Markov factorization: on any atom `F_ext.atom i (ω₀, J₀)`, the earlier-node product
`∏_{r < i} hatWeight (hExp r) ...` factors out identically, so the conditional expectation of `μTerm`
on `F_ext.atom i (ω₀, J₀)` equals `prescNodeLaw ... i (prefMap i ω₀) (J₀ i)`! -/
theorem isLawMartingale_extHat {Ω₀ : Type*} [Fintype Ω₀]
    {m_st d : ℕ} {Pref : Fin m_st → Type*}
    {ρ : Ω₀ → ℝ} (hρ : ρ ∈ ProbSimplex Ω₀)
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (prefMap : ∀ i : Fin m_st, Ω₀ → Pref i)
    (hpref_ref : ∀ (i : Fin m_st) (hi : i.1 + 1 < m_st) (ω₁ ω₂ : Ω₀),
      prefMap ⟨i.1 + 1, hi⟩ ω₂ = prefMap ⟨i.1 + 1, hi⟩ ω₁ → prefMap i ω₂ = prefMap i ω₁)
    {μTerm : Ω₀ → Fin d × Bool → ℝ} (hμ : ∀ ω, IsProbVec (μTerm ω))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) :
    let F_ext := extHatFiltration ρ hρ τVal hExp prefMap hpref_ref
    let extLaw : Fin (m_st + 1) → (Ω₀ × NodeTuple hExp) → (Fin d × Bool → ℝ) := fun t x =>
      if h : t.1 < m_st then prescNodeLaw ρ τVal hExp prefMap μTerm ν₀ ⟨t.1, h⟩ (prefMap ⟨t.1, h⟩ x.1) (x.2 ⟨t.1, h⟩)
      else μTerm x.1
    IsLawMartingale F_ext extLaw := by
  classical
  intro F_ext extLaw
  -- Helper: for any `i : Fin m_st`, split `NodeTuple hExp` into `(J_{< i}, J_i, J_{> i})` and prove
  -- `(∑_{x ∈ atom i x₀} F_ext.p x) * prescNodeLaw i (prefMap i x₀.1) (x₀.2 i) a = ∑_{x ∈ atom i x₀} F_ext.p x * μTerm x.1 a`!
  have hmart_term : ∀ (t : Fin (m_st + 1)) (x₀ : Ω₀ × NodeTuple hExp) (a : Fin d × Bool),
      (∑ x ∈ F_ext.atom t x₀, F_ext.p x) * extLaw t x₀ a =
        ∑ x ∈ F_ext.atom t x₀, F_ext.p x * μTerm x.1 a := by
    intro t x₀ a
    by_cases ht : t.1 < m_st
    · let i : Fin m_st := ⟨t.1, ht⟩
      have hlaw : extLaw t x₀ = prescNodeLaw ρ τVal hExp prefMap μTerm ν₀ i (prefMap i x₀.1) (x₀.2 i) := by
        dsimp only [extLaw]; rw [dite_eq_left ht]
      rw [hlaw]
      -- Define the prefix-factor `wPre (J_0..J_i)` and suffix-factor `wSuf (ω, J_i, J_{> i})`!
      let wPre : NodeTuple hExp → ℝ := fun J =>
        ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => r.1 < i.1),
          hatWeight (hExp r)
            (if h : r.1 + 1 < m_st then dyadicNode (hExp ⟨r.1 + 1, h⟩) (J ⟨r.1 + 1, h⟩) else 0) (J r)
      let wSuf : Ω₀ → NodeTuple hExp → ℝ := fun ω J =>
        ρ ω * ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => i.1 ≤ r.1),
          hatWeight (hExp r) (stageTime τVal hExp ω J ⟨r.1 + 1, by omega⟩) (J r)
      have hfac_p : ∀ ω J, F_ext.p (ω, J) = wPre J * wSuf ω J := fun ω J => by
        dsimp only [F_ext, extHatFiltration, hatChainProb]
        have hdisj : Disjoint (Finset.univ.filter fun r : Fin m_st => r.1 < i.1)
            (Finset.univ.filter fun r : Fin m_st => i.1 ≤ r.1) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : (Finset.univ.filter fun r : Fin m_st => r.1 < i.1) ∪
            (Finset.univ.filter fun r : Fin m_st => i.1 ≤ r.1) = Finset.univ := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (lt_or_ge r.1 i.1)
        have hpre_eq : ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => r.1 < i.1),
            hatWeight (hExp r) (stageTime τVal hExp ω J ⟨r.1 + 1, by omega⟩) (J r) = wPre J :=
          Finset.prod_congr rfl fun r hr => by
            have hlt : r.1 + 1 < m_st := by have := (Finset.mem_filter.mp hr).2; omega
            unfold stageTime; rw [dite_eq_left hlt, dite_eq_left hlt]
        conv_lhs => rw [← hunion, Finset.prod_union hdisj, hpre_eq]
        dsimp only [wSuf]; ring
      -- Bijection between `{J | J i = s}` and `(J_{< i}) × (J_{> i})`:
      -- summing `wPre J` over `J_{< i}` gives `1` (by `hatChainProb_sum_prefix`!) while `wSuf` depends only on `(ω, J_i, J_{> i})`!
      -- Thus for ANY function `g : Ω₀ → ℝ`:
      -- `∑_{x ∈ S} F_ext.p x * g x.1 = ∑_{x ∈ atom i x₀} wSuf x.1 x.2 * g x.1`!
      -- AND `∑_{x ∈ atom i x₀} F_ext.p x * g x.1 = wPre x₀.2 * ∑_{x ∈ atom i x₀} wSuf x.1 x.2 * g x.1`!
      let S := Finset.univ.filter fun x : Ω₀ × NodeTuple hExp => prefMap i x.1 = prefMap i x₀.1 ∧ x.2 i = x₀.2 i
      let A := F_ext.atom t x₀
      have hA_eq : A = Finset.univ.filter fun y : Ω₀ × NodeTuple hExp =>
          prefMap i y.1 = prefMap i x₀.1 ∧ ∀ r : Fin (i.1 + 1), y.2 ⟨r.1, by omega⟩ = x₀.2 ⟨r.1, by omega⟩ := by
        dsimp only [A, F_ext, extHatFiltration]; rw [dite_eq_left ht]
      have hfactor_sum : ∀ (g : Ω₀ → ℝ),
          ∑ x ∈ A, F_ext.p x * g x.1 = wPre x₀.2 * ∑ x ∈ S, F_ext.p x * g x.1 := by
        intro g
        -- Split `NodeTuple hExp` into `Jpre : ∀ r : Fin i.1, ...` and `Jsuf : ∀ r : {r : Fin m_st // i.1 ≤ r.1}, ...`!
        let Ptype := ∀ r : Fin i.1, Fin (2 ^ hExp ⟨r.1, by omega⟩)
        let Stype := ∀ r : {r : Fin m_st // i.1 ≤ r.1}, Fin (2 ^ hExp r.1)
        let splitEquiv : NodeTuple hExp ≃ Ptype × Stype :=
          { toFun := fun J => (fun r => J ⟨r.1, by omega⟩, fun r => J r.1)
            invFun := fun p r => if h : r.1 < i.1 then p.1 ⟨r.1, h⟩ else p.2 ⟨r, by omega⟩
            left_inv := fun J => funext fun r => by dsimp only; split_ifs <;> rfl
            right_inv := fun p => Prod.ext (funext fun r => by simp [r.2])
              (funext fun r => by dsimp only; rw [dite_eq_right (not_lt.mpr r.2)]) }
        let p0 : Ptype := fun r => x₀.2 ⟨r.1, by omega⟩
        have hwPre_eq : ∀ (p : Ptype) (q : Stype),
            wPre (splitEquiv.symm (p, q)) =
              ∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
                (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
                  else dyadicNode (hExp i) (q ⟨i, le_rfl⟩)) (p r) := fun p q => by
          dsimp only [wPre]
          refine Finset.prod_bij (fun (r : Fin m_st) hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin i.1))
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => Fin.ext (congrArg (Fin.val : Fin i.1 → ℕ) h))
            (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
            (fun r hr => ?_)
          have hr_lt : r.1 < i.1 := (Finset.mem_filter.mp hr).2
          have hr1_lt : r.1 + 1 < m_st := by have := i.2; omega
          rw [dite_eq_left hr1_lt]
          dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_eq_left hr_lt]
          by_cases h1 : r.1 + 1 < i.1
          · rw [dite_eq_left h1, dite_eq_left h1]
          · rw [dite_eq_right h1, dite_eq_right h1]
            have hq_eq : ∀ (j : Fin m_st) (hj : i.1 ≤ j.1), j = i →
                dyadicNode (hExp j) (q ⟨j, hj⟩) = dyadicNode (hExp i) (q ⟨i, le_rfl⟩) := by
              rintro _ _ rfl; rfl
            congr 1; exact hq_eq ⟨r.1 + 1, hr1_lt⟩ (by show i.1 ≤ r.1 + 1; omega) (Fin.ext (by show r.1 + 1 = i.1; omega))
        have hwSuf_indep : ∀ (ω : Ω₀) (p₁ p₂ : Ptype) (q : Stype),
            wSuf ω (splitEquiv.symm (p₁, q)) = wSuf ω (splitEquiv.symm (p₂, q)) := fun ω p₁ p₂ q => by
          dsimp only [wSuf]; congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          have hge : i.1 ≤ r.1 := (Finset.mem_filter.mp hr).2
          dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right (not_lt.mpr hge), dite_eq_right (not_lt.mpr hge)]
          congr 1; unfold stageTime
          split_ifs with hlt
          · dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          · rfl
        -- Compute BOTH `∑_{x ∈ A}` and `∑_{x ∈ S}` via `splitEquiv`!
        let fSuf : Ω₀ → Stype → ℝ := fun ω q =>
          if prefMap i ω = prefMap i x₀.1 ∧ q ⟨i, le_rfl⟩ = x₀.2 i then wSuf ω (splitEquiv.symm (p0, q)) * g ω else 0
        have hsumS : ∑ x ∈ S, F_ext.p x * g x.1 = ∑ ω : Ω₀, ∑ q : Stype, fSuf ω q := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [fSuf]
          have hqi : splitEquiv.symm (p0, q) i = q ⟨i, le_rfl⟩ := by
            dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (lt_irrefl _)]
          by_cases hc : prefMap i ω = prefMap i x₀.1 ∧ q ⟨i, le_rfl⟩ = x₀.2 i
          · rw [ite_eq_left hc]
            have hterm : ∀ p : Ptype, (if prefMap i ω = prefMap i x₀.1 ∧ splitEquiv.symm (p, q) i = x₀.2 i
                then F_ext.p (ω, splitEquiv.symm (p, q)) * g ω else 0) =
                wPre (splitEquiv.symm (p, q)) * (wSuf ω (splitEquiv.symm (p0, q)) * g ω) := fun p => by
              have hpq : splitEquiv.symm (p, q) i = q ⟨i, le_rfl⟩ := by
                dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (lt_irrefl _)]
              rw [hpq, ite_eq_left hc, hfac_p, hwSuf_indep ω p p0 q, mul_assoc]
            simp_rw [hterm, ← Finset.sum_mul, hwPre_eq]
            dsimp only [Ptype]
            rw [hatChainProb_sum_prefix τVal hExp ω i.1 i.2.le (dyadicNode (hExp i) (q ⟨i, le_rfl⟩)), one_mul]
          · rw [ite_eq_right hc]
            refine Finset.sum_eq_zero fun p _ => ?_
            have hpq : splitEquiv.symm (p, q) i = q ⟨i, le_rfl⟩ := by
              dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (lt_irrefl _)]
            simp only [hpq, ite_eq_right hc]
        have hsumA : ∑ x ∈ A, F_ext.p x * g x.1 = wPre x₀.2 * ∑ ω : Ω₀, ∑ q : Stype, fSuf ω q := by
          rw [hA_eq, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [fSuf]
          rw [Finset.sum_eq_single p0 (fun p _ hp => by
            rw [ite_eq_right]
            rintro ⟨_, hJ⟩
            apply hp; funext r
            have h := hJ ⟨r.1, by omega⟩
            dsimp only [splitEquiv, Equiv.coe_fn_symm_mk] at h
            rwa [dite_eq_left r.2] at h) (fun hp0 => (hp0 (Finset.mem_univ p0)).elim)]
          have hcond : (prefMap i ω = prefMap i x₀.1 ∧
              ∀ r : Fin (i.1 + 1), splitEquiv.symm (p0, q) ⟨r.1, by omega⟩ = x₀.2 ⟨r.1, by omega⟩) ↔
              (prefMap i ω = prefMap i x₀.1 ∧ q ⟨i, le_rfl⟩ = x₀.2 i) := by
            constructor
            · rintro ⟨h1, h2⟩
              have h := h2 (Fin.last i.1)
              dsimp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.val_last] at h
              rw [dite_eq_right (lt_irrefl _)] at h
              exact ⟨h1, h⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, fun r => ?_⟩
              dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
              by_cases hlt : r.1 < i.1
              · rw [dite_eq_left hlt]
              · rw [dite_eq_right hlt]
                have hq_eq : ∀ (j : Fin m_st) (hj : i.1 ≤ j.1), j = i → q ⟨j, hj⟩ = x₀.2 j := by
                  rintro _ _ rfl; exact h2
                exact hq_eq ⟨r.1, by have := r.2; have := i.2; omega⟩ (by show i.1 ≤ r.1; omega) (Fin.ext (by show r.1 = i.1; have := r.2; omega))
          by_cases hc : prefMap i ω = prefMap i x₀.1 ∧ q ⟨i, le_rfl⟩ = x₀.2 i
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hfac_p, mul_assoc]
            congr 1
            rw [hwPre_eq p0 q, show wPre x₀.2 = wPre (splitEquiv.symm (splitEquiv x₀.2)) by rw [Equiv.symm_apply_apply],
              hwPre_eq]
            refine Finset.prod_congr rfl fun r _ => ?_
            split_ifs
            · rfl
            · dsimp only [splitEquiv, Equiv.coe_fn_mk]; rw [hc.2]
          · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, mul_zero]
        rw [hsumA, hsumS]
      have hmassA := hfactor_sum (fun _ => 1)
      have hnumA := hfactor_sum (fun ω => μTerm ω a)
      simp only [mul_one] at hmassA
      change (∑ x ∈ A, F_ext.p x) * (if (∑ x ∈ S, F_ext.p x) = 0 then ν₀ else
          (∑ x ∈ S, F_ext.p x)⁻¹ • ∑ x ∈ S, F_ext.p x • μTerm x.1) a = ∑ x ∈ A, F_ext.p x * μTerm x.1 a
      by_cases hm : ∑ x ∈ S, F_ext.p x = 0
      · rw [ite_eq_left hm, hmassA, hm, mul_zero, zero_mul]
        have h0 : ∀ x ∈ S, F_ext.p x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => F_ext.hp_nn x).mp hm
        have hnumS : ∑ x ∈ S, F_ext.p x * μTerm x.1 a = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [h0 x hx, zero_mul]
        rw [hnumA, hnumS, mul_zero]
      · rw [ite_eq_right hm, hmassA, hnumA]
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [mul_assoc, mul_inv_cancel_left₀ hm]
    · -- Terminal stage `t = Fin.last m_st`: `atom = {x₀}` and `extLaw = μTerm`!
      have hA : F_ext.atom t x₀ = {x₀} := by dsimp only [F_ext, extHatFiltration]; rw [dite_eq_right ht]
      have hL : extLaw t x₀ = μTerm x₀.1 := by dsimp only [extLaw]; rw [dite_eq_right ht]
      rw [hA, hL, Finset.sum_singleton, Finset.sum_singleton]
  refine ⟨fun t x => ?_, fun t x₁ x₂ hmem => ?_, fun t x₀ a => ?_⟩
  · dsimp only [extLaw]; split_ifs
    · exact isProbVec_prescNodeLaw hρ τVal hExp prefMap hμ hν₀ ..
    · exact hμ x.1
  · dsimp only [extLaw]; split_ifs with ht
    · dsimp only [F_ext, extHatFiltration] at hmem; rw [dite_eq_left ht] at hmem
      obtain ⟨hP, hJ⟩ := (Finset.mem_filter.mp hmem).2
      have hJt := hJ (Fin.last t.1); simp only [Fin.val_last] at hJt
      rw [hP, hJt]
    · dsimp only [F_ext, extHatFiltration] at hmem; rw [dite_eq_right ht, Finset.mem_singleton] at hmem
      rw [hmem]
  · -- Prove 1-step martingale identity from `hmart_term` by partitioning `atom t.castSucc x₀` into `atom t.succ`-atoms!
    rw [hmart_term t.castSucc x₀ a]
    let A := F_ext.atom t.castSucc x₀
    let subAtoms : Finset (Finset (Ω₀ × NodeTuple hExp)) := A.image (F_ext.atom t.succ)
    have hsub_le : ∀ x ∈ A, F_ext.atom t.succ x ⊆ A := fun x hx => by
      have h1 := F_ext.atom_refine t x
      rwa [F_ext.atom_eq t.castSucc x₀ x hx] at h1
    have hpart : A = subAtoms.biUnion id := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, subAtoms, Finset.mem_image]
      constructor
      · intro hx; exact ⟨F_ext.atom t.succ x, ⟨x, hx, rfl⟩, F_ext.atom_mem t.succ x⟩
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, hx⟩; exact hsub_le x₁ hx₁ hx
    have hdisj : (subAtoms : Set (Finset (Ω₀ × NodeTuple hExp))).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp hB₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hB₂ with ⟨x₂, _, rfl⟩
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((F_ext.atom_eq t.succ x₁ x h1).symm.trans (F_ext.atom_eq t.succ x₂ x h2))
    change ∑ x ∈ A, F_ext.p x * μTerm x.1 a = ∑ x ∈ A, F_ext.p x * extLaw t.succ x a
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    simp only [id_eq]
    refine Finset.sum_congr rfl fun B hB => ?_
    rcases Finset.mem_image.mp hB with ⟨x₁, _, rfl⟩
    rw [← hmart_term t.succ x₁ a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have had : extLaw t.succ x = extLaw t.succ x₁ := by
      dsimp only [extLaw]; split_ifs with ht
      · dsimp only [F_ext, extHatFiltration] at hx; rw [dite_eq_left ht] at hx
        obtain ⟨hP, hJ⟩ := (Finset.mem_filter.mp hx).2
        have hJt := hJ (Fin.last t.succ.1); simp only [Fin.val_last] at hJt
        rw [hP, hJt]
      · dsimp only [F_ext, extHatFiltration] at hx; rw [dite_eq_right ht, Finset.mem_singleton] at hx
        rw [hx]
    rw [had]

/-- **Factor-3 nearest-prior comparison (`hatChainProb_factor3_nearest`, Section 2.2 & 8.5)**:
for ANY stage `i : Fin m_st`, ANY chosen node `sMap ω (stageTime (i+1)) : Fin (2 ^ hExp i)` with
`hExp i = 0 ∨ circDist (stageTime (i+1)) (dyadicNode (hExp i) (sMap ...)) ≤ (7/12) * 2^{-hExp i}`
whenever `extProb > 0`, and ANY nonnegative cost `g : Fin (2 ^ hExp i) → Ω₀ → ℝ` (independent of `J_0..J_i`):
`E[g (sMap ...) ω] ≤ 3 * E[g (J i) ω]` (and every visited `(prefMap i ω, sMap ...)` has positive mass)! -/
theorem hatChainProb_factor3_nearest {Ω₀ : Type*} [Fintype Ω₀] {m_st : ℕ}
    {ρ : Ω₀ → ℝ} (hρ : ρ ∈ ProbSimplex Ω₀)
    (τVal : Ω₀ → ℝ) (hExp : Fin m_st → ℕ)
    (i : Fin m_st)
    (sMap : Ω₀ → ℝ → Fin (2 ^ hExp i))
    (hsMap_near : ∀ (ω : Ω₀) (J : NodeTuple hExp),
      0 < ρ ω * hatChainProb τVal hExp ω J →
      hExp i = 0 ∨
        circDist (stageTime τVal hExp ω J ⟨i.1 + 1, by omega⟩)
          (dyadicNode (hExp i) (sMap ω (stageTime τVal hExp ω J ⟨i.1 + 1, by omega⟩))) ≤
        (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ)))
    (g : Ω₀ → ℝ → Fin (2 ^ hExp i) → ℝ)
    (hg_nn : ∀ ω t s, 0 ≤ g ω t s) :
    (∑ x : Ω₀ × NodeTuple hExp,
        ρ x.1 * hatChainProb τVal hExp x.1 x.2 *
          g x.1 (stageTime τVal hExp x.1 x.2 ⟨i.1 + 1, by omega⟩)
            (sMap x.1 (stageTime τVal hExp x.1 x.2 ⟨i.1 + 1, by omega⟩))) ≤
      3 * ∑ x : Ω₀ × NodeTuple hExp,
        ρ x.1 * hatChainProb τVal hExp x.1 x.2 *
          g x.1 (stageTime τVal hExp x.1 x.2 ⟨i.1 + 1, by omega⟩) (x.2 i) := by
  -- Split `NodeTuple hExp` into `(J_{< i}, J_i, J_{> i})`: for fixed `(ω, J_{> i})`,
  -- `tNext := stageTime (i+1)` is fixed, summing `J_{< i}` gives `1`, and `hatWeight (hExp i) tNext (sMap ω tNext) ≥ 1/3`!
  let Ptype := ∀ r : Fin i.1, Fin (2 ^ hExp ⟨r.1, by omega⟩)
  let Qtype := ∀ r : {r : Fin m_st // i.1 < r.1}, Fin (2 ^ hExp r.1)
  let split3 : NodeTuple hExp ≃ (Ptype × Fin (2 ^ hExp i)) × Qtype :=
    { toFun := fun J => ((fun r => J ⟨r.1, by omega⟩, J i), fun r => J r.1)
      invFun := fun p r =>
        if h1 : r.1 < i.1 then p.1.1 ⟨r.1, h1⟩
        else if h2 : r.1 = i.1 then cast (congrArg (fun x => Fin (2 ^ hExp x)) (Fin.ext h2.symm)) p.1.2
        else p.2 ⟨r, by omega⟩
      left_inv := fun J => funext fun r => by
        dsimp only; split_ifs with h1 h2
        · rfl
        · have : r = i := Fin.ext h2; subst this; rfl
        · rfl
      right_inv := fun p => Prod.ext
        (Prod.ext (funext fun r => by simp [r.2]) (by dsimp only; rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]; rfl))
        (funext fun r => by dsimp only; rw [dite_eq_right (not_lt.mpr r.2.le), dite_eq_right (ne_of_gt r.2)]) }
  -- Helper: `hatWeight (hExp i) t s ≥ 1 / 3` whenever `hExp i = 0 ∨ circDist t (dyadicNode (hExp i) s) ≤ (7/12) * 2^{-hExp i}`!
  have hwt_ge : ∀ (t : ℝ) (s : Fin (2 ^ hExp i)),
      (hExp i = 0 ∨ circDist t (dyadicNode (hExp i) s) ≤ (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ))) →
      (1 / 3 : ℝ) ≤ hatWeight (hExp i) t s := fun t s hnear => by
    rcases hnear with h0 | hcd
    · have h1 : hatWeight (hExp i) t s = 1 := by
        have hsum := hatWeight_sum_one (hExp i) t
        have huniq : ∀ s' : Fin (2 ^ hExp i), s' = s := fun s' => Fin.ext (by
          have hpow : 2 ^ hExp i = 1 := by rw [h0, pow_zero]
          have h1' := s'.2; have h2' := s.2; omega)
        rw [Finset.sum_eq_single s (fun s' _ hs' => (hs' (huniq s')).elim)
          (fun hs => (hs (Finset.mem_univ s)).elim)] at hsum
        exact hsum
      linarith
    · exact hatWeight_ge_one_third (hExp i) t s (hcd.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  conv_lhs => rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => arg 2; rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  -- Fix `(ω, q)`: `tNext` and `wQ` (product over `r > i`) depend ONLY on `(ω, q)`!
  let tNext : ℝ := if h : i.1 + 1 < m_st then dyadicNode (hExp ⟨i.1 + 1, h⟩) (q ⟨⟨i.1 + 1, h⟩, show i.1 < (⟨i.1 + 1, h⟩ : Fin m_st).1 by dsimp only; omega⟩) else τVal ω
  let wQ : ℝ := ρ ω * ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => i.1 < r.1),
    hatWeight (hExp r) (stageTime τVal hExp ω (split3.symm ((fun _ => ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩), q)) ⟨r.1 + 1, by omega⟩)
      (if hr : i.1 < r.1 then q ⟨r, hr⟩ else ⟨0, pow_pos (by decide) _⟩)
  have hst_eq : ∀ p s, stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨i.1 + 1, by omega⟩ = tNext := fun p s => by
    unfold stageTime tNext; split_ifs with h
    · dsimp only [split3, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    · rfl
  have hprod_eq : ∀ p s, ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) =
      (∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
        (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
          else dyadicNode (hExp i) s) (p r)) *
      hatWeight (hExp i) tNext s * wQ := fun p s => by
    dsimp only [hatChainProb, wQ]
    have hdisj1 : Disjoint (Finset.univ.filter fun r : Fin m_st => r.1 < i.1) ({i} ∪ Finset.univ.filter fun r : Fin m_st => i.1 < r.1) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hi | hgt
      · rw [Finset.mem_singleton.mp hi] at this; omega
      · have := (Finset.mem_filter.mp hgt).2; omega
    have hdisj2 : Disjoint ({i} : Finset (Fin m_st)) (Finset.univ.filter fun r : Fin m_st => i.1 < r.1) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hunion : (Finset.univ.filter fun r : Fin m_st => r.1 < i.1) ∪
        ({i} ∪ Finset.univ.filter fun r : Fin m_st => i.1 < r.1) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
      rcases lt_trichotomy r.1 i.1 with h | h | h
      · exact iff_true_intro (Or.inl h)
      · exact iff_true_intro (Or.inr (Or.inl (Fin.ext h)))
      · exact iff_true_intro (Or.inr (Or.inr h))
    conv_lhs => rw [← hunion, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton]
    have hP : ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => r.1 < i.1),
        hatWeight (hExp r) (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨r.1 + 1, by omega⟩) (split3.symm ((p, s), q) r) =
        ∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
          (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
            else dyadicNode (hExp i) s) (p r) := by
      refine Finset.prod_bij (fun (r : Fin m_st) hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin i.1))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.1, by have := r.2; have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
        (fun r hr => ?_)
      have hlt : r.1 < i.1 := (Finset.mem_filter.mp hr).2
      have hlt_m : r.1 + 1 < m_st := by have := i.2; omega
      dsimp only [split3, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hlt]
      unfold stageTime; rw [dite_eq_left hlt_m]; dsimp only
      by_cases h1 : r.1 + 1 < i.1
      · rw [dite_eq_left h1, dite_eq_left h1]
      · have hEq : r.1 + 1 = i.1 := by omega
        rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left hEq]
        have hdy : ∀ (a b : Fin m_st) (heq : b = a) (x : Fin (2 ^ hExp b)),
            dyadicNode (hExp a) (cast (congrArg (fun x => Fin (2 ^ hExp x)) heq) x) = dyadicNode (hExp b) x := by
          rintro a _ rfl x; rfl
        rw [hdy ⟨r.1 + 1, hlt_m⟩ i (Fin.ext hEq.symm) s]
    have hI : hatWeight (hExp i) (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨i.1 + 1, by omega⟩)
        (split3.symm ((p, s), q) i) = hatWeight (hExp i) tNext s := by
      rw [hst_eq p s]; dsimp only [split3, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]; rfl
    have hQ : ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => i.1 < r.1),
        hatWeight (hExp r) (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨r.1 + 1, by omega⟩) (split3.symm ((p, s), q) r) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin m_st => i.1 < r.1),
          hatWeight (hExp r) (stageTime τVal hExp ω (split3.symm ((fun _ => ⟨0, pow_pos (by decide) _⟩, ⟨0, pow_pos (by decide) _⟩), q)) ⟨r.1 + 1, by omega⟩)
            (if hr : i.1 < r.1 then q ⟨r, hr⟩ else ⟨0, pow_pos (by decide) _⟩) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hgt : i.1 < r.1 := (Finset.mem_filter.mp hr).2
      dsimp only [split3, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right (not_lt.mpr hgt.le), dite_eq_right (ne_of_gt hgt), dite_eq_left hgt]
      congr 1; unfold stageTime; split_ifs with hlt
      · have hgt1 : i.1 < (⟨r.1 + 1, hlt⟩ : Fin m_st).1 := by dsimp only; omega
        dsimp only
        rw [dite_eq_right (not_lt.mpr hgt1.le), dite_eq_right (ne_of_gt hgt1),
          dite_eq_right (not_lt.mpr hgt1.le), dite_eq_right (ne_of_gt hgt1)]
      · rfl
    rw [hP, hI, hQ]; ring
  have hwQ_nn : 0 ≤ wQ := mul_nonneg (hρ.1 ω) (Finset.prod_nonneg fun _ _ => hatWeight_nonneg ..)
  -- Collapse the `(p, s)` sums on both sides!
  have hLHS : ∑ ps : Ptype × Fin (2 ^ hExp i),
      ρ ω * hatChainProb τVal hExp ω (split3.symm (ps, q)) *
        g ω (stageTime τVal hExp ω (split3.symm (ps, q)) ⟨i.1 + 1, by omega⟩)
          (sMap ω (stageTime τVal hExp ω (split3.symm (ps, q)) ⟨i.1 + 1, by omega⟩)) =
      wQ * g ω tNext (sMap ω tNext) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ s : Fin (2 ^ hExp i), ∑ p : Ptype,
          ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) *
            g ω (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨i.1 + 1, by omega⟩)
              (sMap ω (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨i.1 + 1, by omega⟩))
        = ∑ s : Fin (2 ^ hExp i),
            (∑ p : Ptype, ∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
              (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
                else dyadicNode (hExp i) s) (p r)) *
            (hatWeight (hExp i) tNext s * wQ * g ω tNext (sMap ω tNext)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by rw [hst_eq p s, hprod_eq p s]; ring
      _ = ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) tNext s * (wQ * g ω tNext (sMap ω tNext)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hatChainProb_sum_prefix τVal hExp ω i.1 i.2.le (dyadicNode (hExp i) s), one_mul]; ring
      _ = wQ * g ω tNext (sMap ω tNext) := by
            rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
  have hRHS : ∑ ps : Ptype × Fin (2 ^ hExp i),
      ρ ω * hatChainProb τVal hExp ω (split3.symm (ps, q)) *
        g ω (stageTime τVal hExp ω (split3.symm (ps, q)) ⟨i.1 + 1, by omega⟩)
          (split3.symm (ps, q) i) =
      wQ * ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) tNext s * g ω tNext s := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsi : ∀ p, split3.symm ((p, s), q) i = s := fun p => by
      dsimp only [split3, Equiv.coe_fn_symm_mk]; rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]; rfl
    calc ∑ p : Ptype, ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) *
          g ω (stageTime τVal hExp ω (split3.symm ((p, s), q)) ⟨i.1 + 1, by omega⟩) (split3.symm ((p, s), q) i)
        = (∑ p : Ptype, ∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
            (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
              else dyadicNode (hExp i) s) (p r)) *
          (hatWeight (hExp i) tNext s * wQ * g ω tNext s) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by rw [hst_eq p s, hsi p, hprod_eq p s]; ring
      _ = wQ * (hatWeight (hExp i) tNext s * g ω tNext s) := by
          rw [hatChainProb_sum_prefix τVal hExp ω i.1 i.2.le (dyadicNode (hExp i) s), one_mul]; ring
  rw [hLHS, hRHS]
  by_cases hwQ0 : wQ = 0
  · rw [hwQ0, zero_mul, zero_mul, mul_zero]
  · have hwQ_pos : 0 < wQ := lt_of_le_of_ne hwQ_nn (Ne.symm hwQ0)
    -- Since `∑_{p, s} (prefix * hatWeight tNext s) = 1`, there exists `(p*, s*)` with positive chain weight!
    have hex_pos : ∃ (p : Ptype) (s : Fin (2 ^ hExp i)), 0 < ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) := by
      by_contra hall; push Not at hall
      have h0 : ∑ s : Fin (2 ^ hExp i), ∑ p : Ptype, ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) = 0 :=
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun p _ =>
          le_antisymm (hall p s) (mul_nonneg (hρ.1 ω) (hatChainProb_nonneg ..))
      have h1 : ∑ s : Fin (2 ^ hExp i), ∑ p : Ptype, ρ ω * hatChainProb τVal hExp ω (split3.symm ((p, s), q)) = wQ := by
        calc _ = ∑ s : Fin (2 ^ hExp i),
              (∑ p : Ptype, ∏ r : Fin i.1, hatWeight (hExp ⟨r.1, by omega⟩)
                (if h : r.1 + 1 < i.1 then dyadicNode (hExp ⟨r.1 + 1, by omega⟩) (p ⟨r.1 + 1, h⟩)
                  else dyadicNode (hExp i) s) (p r)) *
              (hatWeight (hExp i) tNext s * wQ) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by rw [hprod_eq p s]; ring
          _ = ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) tNext s * wQ :=
              Finset.sum_congr rfl fun s _ => by
                rw [hatChainProb_sum_prefix τVal hExp ω i.1 i.2.le (dyadicNode (hExp i) s), one_mul]
          _ = wQ := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
      linarith
    obtain ⟨p₀, s₀, hpos₀⟩ := hex_pos
    have hnear := hsMap_near ω (split3.symm ((p₀, s₀), q)) hpos₀
    rw [hst_eq p₀ s₀] at hnear
    have hwt3 := hwt_ge tNext (sMap ω tNext) hnear
    have hsingle : hatWeight (hExp i) tNext (sMap ω tNext) * g ω tNext (sMap ω tNext) ≤
        ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) tNext s * g ω tNext s :=
      Finset.single_le_sum (f := fun s => hatWeight (hExp i) tNext s * g ω tNext s)
        (fun s _ => mul_nonneg (hatWeight_nonneg ..) (hg_nn ω tNext s))
        (Finset.mem_univ (sMap ω tNext))
    have hstep : g ω tNext (sMap ω tNext) ≤
        3 * ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) tNext s * g ω tNext s := by
      have h1 := mul_le_mul_of_nonneg_right hwt3 (hg_nn ω tNext (sMap ω tNext))
      linarith only [h1, hsingle]
    have h2 := mul_le_mul_of_nonneg_left hstep hwQ_pos.le
    linarith only [h2]


/-! ### Part 3A: Single-List Game Types, Strategy Polytope, Circular Arc Variation, and Compactness -/

/-- Reply recorded at stage `i`: exact grid marks `idx` and quantized table `etaRec` on `Fin N_T`. -/
abbrev PriorReply (grpCard K N_T k M_net : ℕ) : Type :=
  (Fin grpCard → Fin K) × (Fin N_T → Fin k → Fin (2 * M_net + 1))

/-- Complete reply history across all `m_grp` groups of a single list. -/
abbrev PriorHist {m_grp : ℕ} (grpCard : Fin m_grp → ℕ) (K N_T k M_net : ℕ) : Type :=
  ∀ i : Fin m_grp, PriorReply (grpCard i) K N_T k M_net

/-- Prefix of replies strictly before group `i`. -/
abbrev PriorPrefix {m_grp : ℕ} (grpCard : Fin m_grp → ℕ) (K N_T k M_net : ℕ) (i : Fin m_grp) : Type :=
  ∀ r : Fin i.1, PriorReply (grpCard ⟨r.1, by omega⟩) K N_T k M_net

def priorPrefixOf {m_grp : ℕ} {grpCard : Fin m_grp → ℕ} {K N_T k M_net : ℕ}
    (h : PriorHist grpCard K N_T k M_net) (i : Fin m_grp) :
    PriorPrefix grpCard K N_T k M_net i :=
  fun r => h ⟨r.1, by omega⟩

/-- Decode a quantized table entry `Fin (2 * M_net + 1)` with mesh step `ε_net`. -/
noncomputable def decodeEta (M_net : ℕ) (ε_net : ℝ)
    {N_T k : ℕ} (rec : Fin N_T → Fin k → Fin (2 * M_net + 1)) (τ : Fin N_T) (a : Fin k) : ℝ :=
  (((rec τ a).1 : ℝ) - (M_net : ℝ)) * ε_net

/-- Quantize any real vector table with entries in `[-M_net * ε_net, M_net * ε_net]` within `ε_net`,
preserving exact `0` at `τ_0` and `τ_1`! -/
lemma exists_quantized_eta {N_T k : ℕ} (M_net : ℕ) {ε_net : ℝ} (hε : 0 < ε_net)
    (η : Fin N_T → Fin k → ℝ) (hη_bd : ∀ τ a, |η τ a| ≤ (M_net : ℝ) * ε_net)
    (τ_0 τ_1 : Fin N_T) (hη0 : ∀ a, η τ_0 a = 0) (hη1 : ∀ a, η τ_1 a = 0) :
    ∃ rec : Fin N_T → Fin k → Fin (2 * M_net + 1),
      (∀ a, decodeEta M_net ε_net rec τ_0 a = 0) ∧
      (∀ a, decodeEta M_net ε_net rec τ_1 a = 0) ∧
      ∀ τ a, |η τ a - decodeEta M_net ε_net rec τ a| ≤ ε_net := by
  let enc : Fin N_T → Fin k → Fin (2 * M_net + 1) := fun τ a =>
    if η τ a = 0 then ⟨M_net, by omega⟩
    else
      let z : ℤ := ⌊η τ a / ε_net⌋ + (M_net : ℤ)
      let n : ℕ := Int.toNat (max 0 (min (2 * (M_net : ℤ)) z))
      ⟨n, by
        have hle : max 0 (min (2 * (M_net : ℤ)) z) ≤ 2 * (M_net : ℤ) :=
          max_le (by omega) (min_le_left _ _)
        have hnn : (0 : ℤ) ≤ max 0 (min (2 * (M_net : ℤ)) z) := le_max_left _ _
        have : (n : ℤ) = max 0 (min (2 * (M_net : ℤ)) z) := Int.toNat_of_nonneg hnn
        omega⟩
  refine ⟨enc, fun a => by simp [enc, decodeEta, hη0 a], fun a => by simp [enc, decodeEta, hη1 a], fun τ a => ?_⟩
  dsimp only [enc, decodeEta]
  split_ifs with h0
  · rw [h0]; simp [hε.le]
  · set q := η τ a / ε_net
    have hq_lo : -(M_net : ℝ) ≤ q := by
      rw [le_div_iff₀ hε]; linarith [(abs_le.mp (hη_bd τ a)).1]
    have hq_hi : q ≤ (M_net : ℝ) := by
      rw [div_le_iff₀ hε]; linarith [(abs_le.mp (hη_bd τ a)).2]
    have hfl_lo : -(M_net : ℤ) ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hq_lo)
    have hfl_hi : ⌊q⌋ ≤ (M_net : ℤ) := by
      have : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
      have : (⌊q⌋ : ℝ) < ((M_net : ℤ) + 1 : ℤ) := by push_cast; linarith
      have : ⌊q⌋ < (M_net : ℤ) + 1 := by exact_mod_cast this
      omega
    have hz_nn : (0 : ℤ) ≤ ⌊q⌋ + (M_net : ℤ) := by omega
    have hz_hi : ⌊q⌋ + (M_net : ℤ) ≤ 2 * (M_net : ℤ) := by omega
    have hn_eq : (Int.toNat (max 0 (min (2 * (M_net : ℤ)) (⌊q⌋ + (M_net : ℤ)))) : ℝ) = (⌊q⌋ : ℝ) + (M_net : ℝ) := by
      rw [min_eq_right hz_hi, max_eq_right hz_nn]
      have hcast : ((Int.toNat (⌊q⌋ + (M_net : ℤ)) : ℕ) : ℤ) = ⌊q⌋ + (M_net : ℤ) := Int.toNat_of_nonneg hz_nn
      exact_mod_cast hcast
    rw [hn_eq]
    have hfl1 : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
    have hfl2 : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
    have hdiff : η τ a - ((⌊q⌋ : ℝ) + (M_net : ℝ) - (M_net : ℝ)) * ε_net = (q - (⌊q⌋ : ℝ)) * ε_net := by
      dsimp only [q]; field_simp [hε.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hε]
    have h1 : |q - (⌊q⌋ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_right h1 hε.le).trans_eq (one_mul ε_net)

/-- Strategy space for a single list: at each group `i`, prefix `pref`, and dyadic node `s`,
chooses a control vector `c i pref s : Fin k → ℝ` supported on blocks `≥ i` with `l2Norm ≤ R_ctrl`. -/
abbrev PriorStrat {m_grp : ℕ} (grpCard : Fin m_grp → ℕ) (K N_T k M_net : ℕ) (hExp : Fin m_grp → ℕ) : Type :=
  ∀ i : Fin m_grp, PriorPrefix grpCard K N_T k M_net i → Fin (2 ^ hExp i) → Fin k → ℝ

def priorStratBall {m_grp : ℕ} (grpCard : Fin m_grp → ℕ) (K N_T k M_net : ℕ)
    (hExp : Fin m_grp → ℕ) (blockOf : Fin k → Fin m_grp) (R_ctrl : ℝ) :
    Set (PriorStrat grpCard K N_T k M_net hExp) :=
  {c | ∀ i pref s, (∀ a : Fin k, (blockOf a).1 < i.1 → c i pref s a = 0) ∧ l2Norm (c i pref s) ≤ R_ctrl}

lemma priorStratBall_props {m_grp : ℕ} (grpCard : Fin m_grp → ℕ) (K N_T k M_net : ℕ)
    (hExp : Fin m_grp → ℕ) (blockOf : Fin k → Fin m_grp) {R_ctrl : ℝ} (hR : 0 ≤ R_ctrl) :
    (priorStratBall grpCard K N_T k M_net hExp blockOf R_ctrl).Nonempty ∧
    IsCompact (priorStratBall grpCard K N_T k M_net hExp blockOf R_ctrl) ∧
    Convex ℝ (priorStratBall grpCard K N_T k M_net hExp blockOf R_ctrl) := by
  let fiber (i : Fin m_grp) : Set (Fin k → ℝ) :=
    {u | (∀ a : Fin k, (blockOf a).1 < i.1 → u a = 0) ∧ l2Norm u ≤ R_ctrl}
  have hfib_comp : ∀ i : Fin m_grp, IsCompact (fiber i) := fun i => by
    have hcl1 : IsClosed {u : Fin k → ℝ | ∀ a : Fin k, (blockOf a).1 < i.1 → u a = 0} := by
      have heq : {u : Fin k → ℝ | ∀ a : Fin k, (blockOf a).1 < i.1 → u a = 0} =
          ⋂ a : {a : Fin k // (blockOf a).1 < i.1}, (fun u : Fin k → ℝ => u a.1) ⁻¹' {0} := by
        ext u; simp
      rw [heq]
      exact isClosed_iInter fun a => isClosed_singleton.preimage (continuous_apply a.1)
    have hl2_cont : Continuous (l2Norm : (Fin k → ℝ) → ℝ) := by
      unfold l2Norm l2NormSq
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
    have hcl2 : IsClosed {u : Fin k → ℝ | l2Norm u ≤ R_ctrl} := isClosed_le hl2_cont continuous_const
    have hbd : Bornology.IsBounded (fiber i) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R_ctrl, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
      intro a
      rw [Real.norm_eq_abs]
      have hsq : (u a) ^ 2 ≤ l2NormSq u :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs] at hrt
      exact hrt.trans hu.2
    exact Metric.isCompact_of_isClosed_isBounded (hcl1.inter hcl2) hbd
  refine ⟨⟨0, fun i _ _ => ⟨fun _ _ => rfl, by simp [l2Norm, l2NormSq, hR]⟩⟩, ?_, ?_⟩
  · have heq : priorStratBall grpCard K N_T k M_net hExp blockOf R_ctrl =
        Set.pi Set.univ fun i => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => fiber i := by
      ext c; simp [priorStratBall, fiber]
    rw [heq]
    exact isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hfib_comp i
  · intro c₁ hc₁ c₂ hc₂ α β hα hβ hαβ i pref s
    constructor
    · intro a hlt
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hc₁ i pref s).1 a hlt, (hc₂ i pref s).1 a hlt, mul_zero, add_zero]
    · have htri : l2Norm (α • c₁ i pref s + β • c₂ i pref s) ≤ α * l2Norm (c₁ i pref s) + β * l2Norm (c₂ i pref s) := by
        have hsq : l2NormSq (α • c₁ i pref s + β • c₂ i pref s) ≤
            (α * l2Norm (c₁ i pref s) + β * l2Norm (c₂ i pref s)) ^ 2 := by
          have hexp : l2NormSq (α • c₁ i pref s + β • c₂ i pref s) =
              α ^ 2 * l2NormSq (c₁ i pref s) + 2 * α * β * dotProd (c₁ i pref s) (c₂ i pref s) +
              β ^ 2 * l2NormSq (c₂ i pref s) := by
            unfold l2NormSq dotProd
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          have hcs := (abs_le.mp (abs_dotProd_le_l2 (c₁ i pref s) (c₂ i pref s))).2
          have h1 := l2Norm_sq (c₁ i pref s); have h2 := l2Norm_sq (c₂ i pref s)
          have hαβ_nn : 0 ≤ 2 * α * β := by positivity
          have hm := mul_le_mul_of_nonneg_left hcs hαβ_nn
          nlinarith only [hexp, hm, h1, h2]
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (add_nonneg (mul_nonneg hα (l2Norm_nonneg _)) (mul_nonneg hβ (l2Norm_nonneg _)))] at hrt
      calc l2Norm ((α • c₁ + β • c₂) i pref s)
          ≤ α * l2Norm (c₁ i pref s) + β * l2Norm (c₂ i pref s) := htri
        _ ≤ α * R_ctrl + β * R_ctrl :=
            add_le_add (mul_le_mul_of_nonneg_left (hc₁ i pref s).2 hα) (mul_le_mul_of_nonneg_left (hc₂ i pref s).2 hβ)
        _ = R_ctrl := by rw [← add_mul, hαβ, one_mul]

/-- Circular arc variation helper: if `eta : Fin N_T → Fin k → ℝ` vanishes at `τ_0` (`tVal = 0`) and
`τ_1` (`tVal = 1`) and obeys linear arc variation against marks `pts : Fin N → ℝ` (all in `(0, 1)`)
and columns `Z : Fin N → Fin k → ℝ`, then for ANY `τ₁ τ₂ : Fin N_T` with `circDist (tVal τ₁) (tVal τ₂) < 1 / 2`:
1. If NO mark lies within `circDist ≤ circDist (tVal τ₁) (tVal τ₂)` of `tVal τ₁` (or `tVal τ₂`), then
   `l2Norm (eta τ₂ - eta τ₁) ≤ L_lip * circDist (tVal τ₁) (tVal τ₂)`.
2. If AT MOST ONE mark lies in the short arc between `tVal τ₁` and `tVal τ₂`, then there exist
   `sgn : ℝ` (`sgn = 0 ∨ sgn = 1 ∨ sgn = -1`) and `u : Fin N` (if `N > 0`) such that
   `l2Norm ((eta τ₂ - eta τ₁) - sgn • Z u) ≤ L_lip * circDist (tVal τ₁) (tVal τ₂)`! -/
lemma circular_arc_variation_from_linear {N_T k N : ℕ}
    (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (pts : Fin N → ℝ) (hpts : ∀ u, 0 < pts u ∧ pts u < 1)
    (Z : Fin N → Fin k → ℝ) (eta : Fin N_T → Fin k → ℝ)
    (hη0 : eta τ_0 = 0) (hη1 : eta τ_1 = 0)
    {L_lip : ℝ} (_hL_nn : 0 ≤ L_lip)
    (hlin : ∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
      l2Norm (fun a => (eta τb a - eta τa a) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin N => tVal τa < pts u ∧ pts u ≤ tVal τb), Z u a) ≤
        L_lip * (tVal τb - tVal τa))
    (τ₁ τ₂ : Fin N_T) :
    let d := circDist (tVal τ₁) (tVal τ₂)
    -- (1) No mark within circular distance `d` of `tVal τ₁` implies pure continuous bound!
    ((∀ u : Fin N, d < circDist (tVal τ₁) (pts u)) → l2Norm (eta τ₂ - eta τ₁) ≤ L_lip * d) ∧
    -- (2) If all marks are mutually circularly separated by `> 2 * d` (and `d < 1 / 2`), at most 1 signed jump occurs!
    ((d < 1 / 2 ∧ ∀ u₁ u₂ : Fin N, u₁ ≠ u₂ → 2 * d < circDist (pts u₁) (pts u₂)) →
      l2Norm (eta τ₂ - eta τ₁) ≤ L_lip * d ∨
      ∃ (u : Fin N) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
        l2Norm ((eta τ₂ - eta τ₁) - sgn • Z u) ≤ L_lip * d) := by
  intro d
  -- Compute `circDist a b` explicitly for `a, b ∈ [0, 1]`: `min |a - b| (1 - |a - b|)`!
  have hcd_eq : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      circDist a b = min |a - b| (1 - |a - b|) := fun a b ha0 ha1 hb0 hb1 => by
    unfold circDist
    rcases le_or_gt b a with hba | hab_lt
    · have hab_eq : |a - b| = a - b := abs_of_nonneg (by linarith)
      rw [hab_eq]
      rcases eq_or_lt_of_le (show a - b ≤ 1 by linarith) with heq | hlt
      · rw [heq, Int.fract_one]; norm_num
      · rw [Int.fract_eq_self.mpr ⟨by linarith, hlt⟩]
    · have hab_eq : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [hab_eq]
      have hfr : Int.fract (a - b) = 1 - (b - a) := by
        rw [← Int.fract_add_one (a - b), Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
      rw [hfr, show 1 - (1 - (b - a)) = b - a by ring, min_comm]
  have hl2_neg : ∀ w : Fin k → ℝ, l2Norm (-w) = l2Norm w := fun w => by
    unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun a _ => by simp
  have hl2_tri : ∀ w₁ w₂ : Fin k → ℝ, l2Norm (w₁ + w₂) ≤ l2Norm w₁ + l2Norm w₂ := fun w₁ w₂ => by
    have hsq : l2NormSq (w₁ + w₂) ≤ (l2Norm w₁ + l2Norm w₂) ^ 2 := by
      have hexp : l2NormSq (w₁ + w₂) = l2NormSq w₁ + 2 * dotProd w₁ w₂ + l2NormSq w₂ := by
        unfold l2NormSq dotProd
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
      have hcs := (abs_le.mp (abs_dotProd_le_l2 w₁ w₂)).2
      have h1 := l2Norm_sq w₁; have h2 := l2Norm_sq w₂
      nlinarith only [hexp, hcs, h1, h2]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt
  -- Express `eta τ₂ - eta τ₁` as `sgn_arc * ∑_{u ∈ arcSet} Z u + rem` with `l2Norm rem ≤ L_lip * d`
  -- where EVERY `u ∈ arcSet` satisfies `circDist (tVal τ₁) (pts u) ≤ d`!
  have harc : ∃ (arcSet : Finset (Fin N)) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
      (∀ u ∈ arcSet, circDist (tVal τ₁) (pts u) ≤ d) ∧
      l2Norm (fun a => (eta τ₂ a - eta τ₁ a) - sgn * ∑ u ∈ arcSet, Z u a) ≤ L_lip * d := by
    have hd_eq := hcd_eq (tVal τ₁) (tVal τ₂) (ht01 τ₁).1 (ht01 τ₁).2 (ht01 τ₂).1 (ht01 τ₂).2
    by_cases hshort : |tVal τ₁ - tVal τ₂| ≤ 1 / 2
    · have hd_val : d = |tVal τ₁ - tVal τ₂| := by dsimp only [d]; rw [hd_eq, min_eq_left (by linarith)]
      rcases le_total (tVal τ₁) (tVal τ₂) with hle | hle
      · refine ⟨Finset.univ.filter fun u : Fin N => tVal τ₁ < pts u ∧ pts u ≤ tVal τ₂, 1, Or.inl rfl, fun u hu => ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          rw [hcd_eq (tVal τ₁) (pts u) (ht01 τ₁).1 (ht01 τ₁).2 (hpts u).1.le (hpts u).2.le]
          refine (min_le_left _ _).trans ?_
          rw [hd_val, abs_sub_comm (tVal τ₁), abs_of_nonneg (by linarith), abs_sub_comm (tVal τ₁), abs_of_nonneg (by linarith)]
          linarith
        · simp only [one_mul]
          have h := hlin τ₁ τ₂ hle
          rwa [hd_val, abs_sub_comm, abs_of_nonneg (by linarith)]
      · refine ⟨Finset.univ.filter fun u : Fin N => tVal τ₂ < pts u ∧ pts u ≤ tVal τ₁, -1, Or.inr rfl, fun u hu => ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          rw [hcd_eq (tVal τ₁) (pts u) (ht01 τ₁).1 (ht01 τ₁).2 (hpts u).1.le (hpts u).2.le]
          refine (min_le_left _ _).trans ?_
          rw [hd_val, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · have h := hlin τ₂ τ₁ hle
          have hrew : (fun a => (eta τ₂ a - eta τ₁ a) - -1 * ∑ u ∈ Finset.univ.filter (fun u : Fin N => tVal τ₂ < pts u ∧ pts u ≤ tVal τ₁), Z u a) =
              -(fun a => (eta τ₁ a - eta τ₂ a) - ∑ u ∈ Finset.univ.filter (fun u : Fin N => tVal τ₂ < pts u ∧ pts u ≤ tVal τ₁), Z u a) := by
            ext a; simp only [Pi.neg_apply]; ring
          rw [hrew, hl2_neg]
          rwa [hd_val, abs_of_nonneg (by linarith)]
    · -- Wrap-around short arc across `0 ≡ 1`!
      push Not at hshort
      have hd_val : d = 1 - |tVal τ₁ - tVal τ₂| := by dsimp only [d]; rw [hd_eq, min_eq_right (by linarith)]
      rcases le_or_gt (tVal τ₁) (tVal τ₂) with hle | hgt
      · -- `tVal τ₁ < tVal τ₂`, `d = tVal τ₁ + (1 - tVal τ₂)`!
        have hd_sum : d = tVal τ₁ + (1 - tVal τ₂) := by
          rw [hd_val, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
        let S1 := Finset.univ.filter fun u : Fin N => tVal τ_0 < pts u ∧ pts u ≤ tVal τ₁
        let S2 := Finset.univ.filter fun u : Fin N => tVal τ₂ < pts u ∧ pts u ≤ tVal τ_1
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; linarith
        refine ⟨S1 ∪ S2, -1, Or.inr rfl, fun u hu => ?_, ?_⟩
        · rw [hcd_eq (tVal τ₁) (pts u) (ht01 τ₁).1 (ht01 τ₁).2 (hpts u).1.le (hpts u).2.le]
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h1).2
            rw [ht0] at ha
            refine (min_le_left _ _).trans ?_
            rw [abs_of_nonneg (by linarith), hd_sum]; linarith [(ht01 τ₂).2]
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h2).2
            rw [ht1] at hb
            refine (min_le_right _ _).trans ?_
            rw [abs_sub_comm, abs_of_nonneg (by linarith), hd_sum]; linarith
        · have hL1 := hlin τ_0 τ₁ (by rw [ht0]; exact (ht01 τ₁).1)
          have hL2 := hlin τ₂ τ_1 (by rw [ht1]; exact (ht01 τ₂).2)
          rw [hη0] at hL1; rw [hη1] at hL2
          have hrew : (fun a => (eta τ₂ a - eta τ₁ a) - -1 * ∑ u ∈ S1 ∪ S2, Z u a) =
              (-(fun a => (eta τ₁ a - (0 : Fin k → ℝ) a) - ∑ u ∈ S1, Z u a)) +
              (-(fun a => ((0 : Fin k → ℝ) a - eta τ₂ a) - ∑ u ∈ S2, Z u a)) := by
            ext a
            simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Finset.sum_union hdisj]
            ring
          rw [hrew]
          calc l2Norm _ ≤ l2Norm (-(fun a => (eta τ₁ a - (0 : Fin k → ℝ) a) - ∑ u ∈ S1, Z u a)) +
                l2Norm (-(fun a => ((0 : Fin k → ℝ) a - eta τ₂ a) - ∑ u ∈ S2, Z u a)) := hl2_tri _ _
            _ = l2Norm (fun a => (eta τ₁ a - (0 : Fin k → ℝ) a) - ∑ u ∈ S1, Z u a) +
                l2Norm (fun a => ((0 : Fin k → ℝ) a - eta τ₂ a) - ∑ u ∈ S2, Z u a) := by rw [hl2_neg, hl2_neg]
            _ ≤ L_lip * (tVal τ₁ - tVal τ_0) + L_lip * (tVal τ_1 - tVal τ₂) := add_le_add hL1 hL2
            _ = L_lip * d := by rw [ht0, ht1, hd_sum]; ring
      · -- `tVal τ₂ < tVal τ₁`, `d = tVal τ₂ + (1 - tVal τ₁)`!
        have hd_sum : d = tVal τ₂ + (1 - tVal τ₁) := by
          rw [hd_val, abs_of_nonneg (by linarith)]; ring
        let S1 := Finset.univ.filter fun u : Fin N => tVal τ_0 < pts u ∧ pts u ≤ tVal τ₂
        let S2 := Finset.univ.filter fun u : Fin N => tVal τ₁ < pts u ∧ pts u ≤ tVal τ_1
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.1; linarith
        refine ⟨S1 ∪ S2, 1, Or.inl rfl, fun u hu => ?_, ?_⟩
        · rw [hcd_eq (tVal τ₁) (pts u) (ht01 τ₁).1 (ht01 τ₁).2 (hpts u).1.le (hpts u).2.le]
          rcases Finset.mem_union.mp hu with h1 | h2
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h1).2
            rw [ht0] at ha
            refine (min_le_right _ _).trans ?_
            rw [abs_of_nonneg (by linarith), hd_sum]; linarith
          · obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h2).2
            rw [ht1] at hb
            refine (min_le_left _ _).trans ?_
            rw [abs_sub_comm, abs_of_nonneg (by linarith), hd_sum]; linarith [(ht01 τ₂).1]
        · have hL1 := hlin τ_0 τ₂ (by rw [ht0]; exact (ht01 τ₂).1)
          have hL2 := hlin τ₁ τ_1 (by rw [ht1]; exact (ht01 τ₁).2)
          rw [hη0] at hL1; rw [hη1] at hL2
          have hrew : (fun a => (eta τ₂ a - eta τ₁ a) - 1 * ∑ u ∈ S1 ∪ S2, Z u a) =
              (fun a => (eta τ₂ a - (0 : Fin k → ℝ) a) - ∑ u ∈ S1, Z u a) +
              (fun a => ((0 : Fin k → ℝ) a - eta τ₁ a) - ∑ u ∈ S2, Z u a) := by
            ext a
            simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_union hdisj]
            ring
          rw [hrew]
          calc l2Norm _ ≤ l2Norm (fun a => (eta τ₂ a - (0 : Fin k → ℝ) a) - ∑ u ∈ S1, Z u a) +
                l2Norm (fun a => ((0 : Fin k → ℝ) a - eta τ₁ a) - ∑ u ∈ S2, Z u a) := hl2_tri _ _
            _ ≤ L_lip * (tVal τ₂ - tVal τ_0) + L_lip * (tVal τ_1 - tVal τ₁) := add_le_add hL1 hL2
            _ = L_lip * d := by rw [ht0, ht1, hd_sum]; ring
  obtain ⟨arcSet, sgn, hsgn, harc_cd, harc_bd⟩ := harc
  constructor
  · intro hnone
    have hemp : arcSet = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; linarith [hnone u, harc_cd u hu]
    rw [hemp] at harc_bd
    simp only [Finset.sum_empty, mul_zero, sub_zero] at harc_bd
    exact harc_bd
  · rintro ⟨_, hsep⟩
    have hcard : arcSet.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      by_contra hne
      have h1 := harc_cd u₁ hu₁
      have h2 := harc_cd u₂ hu₂
      have htri := circDist_triangle (pts u₁) (tVal τ₁) (pts u₂)
      have hsym : circDist (pts u₁) (tVal τ₁) = circDist (tVal τ₁) (pts u₁) := by
        rw [hcd_eq (pts u₁) (tVal τ₁) (hpts u₁).1.le (hpts u₁).2.le (ht01 τ₁).1 (ht01 τ₁).2,
          hcd_eq (tVal τ₁) (pts u₁) (ht01 τ₁).1 (ht01 τ₁).2 (hpts u₁).1.le (hpts u₁).2.le, abs_sub_comm]
      linarith [hsep u₁ u₂ hne]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · left
      rw [Finset.card_eq_zero.mp h0] at harc_bd
      simp only [Finset.sum_empty, mul_zero, sub_zero] at harc_bd
      exact harc_bd
    · right
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      rw [hu_eq] at harc_bd
      refine ⟨u, sgn, hsgn, ?_⟩
      simp only [Finset.sum_singleton] at harc_bd
      exact harc_bd

/-! ### Part 3B: Stage Admissibility (`PriorPassStage`) and Closed-Limit Compactness (`prior_passStage_closed_limit`) -/

/-- Exact stage-`i` admissibility test (`Section 8.4`): checks mark separation (`sep_end`, `sep_prev`,
`sep_mut`) AND the existence of a single exact witness table `etaExact : Fin N_T → Fin data.k → ℝ`
within `ε_net` of `etaRec`, supported on blocks `≥ i`, vanishing at `τ_0` and `τ_1`, obeying raw
norm `≤ q^{102000}`, linear arc variation with Lipschitz constant `data.nPre i * q^{100010}`, and
(when `0 < data.r i`) the structured 3-term + bounded-combination decomposition at EVERY `τ : Fin N_T`
with good representatives in `Hhat i` for ALL comparison laws `μ` (`IsProbVec μ`)! -/
def PriorPassStage {d m q nList K N_T M_net : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) (Ksub : Submodule ℝ (Fin m → ℝ)) (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (i : Fin data.m)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (τ_0 τ_1 : Fin N_T)
    (ε_net A_star : ℝ)
    (B_prev : Finset ℝ)
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (rep : PriorReply (data.grpCard i) K N_T data.k M_net) : Prop :=
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
  let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
  let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
  let idx := rep.1
  let etaRec := rep.2
  -- (1) Exact mark separation `≥ q^{-6000} / nPre i`:
  (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
    G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
  (∀ u, ∀ x ∈ B_prev, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - x|) ∧
  (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|) ∧
  -- (2) Recorded table vanishes at `τ_0` and `τ_1`:
  (∀ a, decodeEta M_net ε_net etaRec τ_0 a = 0) ∧
  (∀ a, decodeEta M_net ε_net etaRec τ_1 a = 0) ∧
  -- (3) Exact witness table + structured decomposition:
  ∃ etaExact : Fin N_T → Fin data.k → ℝ,
    (∀ τ a, |etaExact τ a - decodeEta M_net ε_net etaRec τ a| ≤ ε_net) ∧
    etaExact τ_0 = 0 ∧
    etaExact τ_1 = 0 ∧
    (∀ τ a, (data.blockOf a).1 < i.1 → etaExact τ a = 0) ∧
    (∀ τ, l2Norm (etaExact τ) ≤ (q : ℝ) ^ (102000 : ℕ)) ∧
    (∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
      l2Norm (fun a => (etaExact τb a - etaExact τa a) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
          data.Z a (eGrp u)) ≤
        (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa)) ∧
    (0 < data.r i →
      ∃ (node : Fin N_T → Fin 3 → Fin (2 ^ priorMeshExp q (data.nPre i)))
        (term : Fin N_T → Fin 3 → Fin data.k → ℝ)
        (α : Fin N_T → Fin (data.grpCard i) → ℝ),
        ∀ τ : Fin N_T,
          (∀ r : Fin 3, priorMeshExp q (data.nPre i) = 0 ∨
            circDist (tVal τ) (dyadicNode (priorMeshExp q (data.nPre i)) (node τ r)) ≤
              (7 / 12 : ℝ) * (2 : ℝ) ^ (-(priorMeshExp q (data.nPre i) : ℤ))) ∧
          (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term τ r a = 0) ∧
            l2Norm (term τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
          (∑ u : Fin (data.grpCard i), |α τ u| ≤ 4) ∧
          (∀ a : Fin data.k, data.blockOf a = i →
            etaExact τ a = (∑ r : Fin 3, term τ r a) + ∑ u : Fin (data.grpCard i), α τ u * data.Z a (eGrp u)) ∧
          (∀ r : Fin 3, ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
              augJoin w z' ∈ Hhat i.1 ∧
              (∀ a : Fin data.k, data.blockOf a = i → z' a = term τ r a) ∧
              extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
              |dotProduct (lawMean μ - lawMean (nodeLaw (node τ r))) (Ehat.V.mulVec (augJoin w z'))| ≤
                ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                  costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (node τ r)) μ))

/-- Compactness limit for a single augmented-space representative at fixed `(τ, r, μ)`. -/
private lemma prior_passStage_rep_limit {d m k m_grp : ℕ} (hd : 1 ≤ d)
    (Ehat : ExtSpace d (m + k)) (b : ℝ)
    (H0 H1 : Submodule ℝ (Fin (m + k) → ℝ))
    (A_star R_sem : ℝ)
    (hcomp_H : IsCompact {x : Fin (m + k) → ℝ | x ∈ H0 ∧ extSeminorm Ehat x ≤ R_sem})
    (blockOf : Fin k → Fin m_grp) (i : Fin m_grp)
    (lawSeq : ℕ → Fin d × Bool → ℝ) (lawLim : Fin d × Bool → ℝ)
    (hlawSeq_prob : ∀ n, IsProbVec (lawSeq n)) (hlawLim_prob : IsProbVec lawLim)
    (hlaw_lim : Filter.Tendsto lawSeq Filter.atTop (nhds lawLim))
    (termSeq : ℕ → Fin k → ℝ) (termLim : Fin k → ℝ)
    (hterm_lim : ∀ a, Filter.Tendsto (fun n => termSeq n a) Filter.atTop (nhds (termLim a)))
    {μ : Fin d × Bool → ℝ}
    (hex : ∀ n, ∃ (w : Fin m → ℝ) (z' : Fin k → ℝ),
      augJoin w z' ∈ H0 ∧
      (∀ a : Fin k, blockOf a = i → z' a = termSeq n a) ∧
      extSeminorm Ehat (augJoin w z') ≤ R_sem ∧
      |dotProduct (lawMean μ - lawMean (lawSeq n)) (Ehat.V.mulVec (augJoin w z'))| ≤
        ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b H0 H1 (lawSeq n) μ) :
    ∃ (w : Fin m → ℝ) (z' : Fin k → ℝ),
      augJoin w z' ∈ H0 ∧
      (∀ a : Fin k, blockOf a = i → z' a = termLim a) ∧
      extSeminorm Ehat (augJoin w z') ≤ R_sem ∧
      |dotProduct (lawMean μ - lawMean lawLim) (Ehat.V.mulVec (augJoin w z'))| ≤
        ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b H0 H1 lawLim μ := by
  have hex_n : ∀ n, ∃ x : Fin (m + k) → ℝ,
      x ∈ H0 ∧
      (∀ a : Fin k, blockOf a = i → augRight x a = termSeq n a) ∧
      extSeminorm Ehat x ≤ R_sem ∧
      |dotProduct (lawMean μ - lawMean (lawSeq n)) (Ehat.V.mulVec x)| ≤
        ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b H0 H1 (lawSeq n) μ := fun n => by
    obtain ⟨w, z', hmem, hblk, hsem, hpair⟩ := hex n
    exact ⟨augJoin w z', hmem, fun a ha => by rw [augRight_augJoin]; exact hblk a ha, hsem, hpair⟩
  choose xSeq hx_mem hx_blk hx_sem hx_pair using hex_n
  obtain ⟨xLim, hxLim_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp_H.tendsto_subseq (fun n => ⟨hx_mem n, hx_sem n⟩)
  refine ⟨augLeft xLim, augRight xLim, by rw [augJoin_augLeft_augRight]; exact hxLim_mem.1,
    fun a ha => ?_, by rw [augJoin_augLeft_augRight]; exact hxLim_mem.2, ?_⟩
  · have hcL : Filter.Tendsto (fun n => augRight (xSeq (ψ n)) a) Filter.atTop (nhds (augRight xLim a)) :=
      tendsto_pi_nhds.mp hψ_lim (Fin.natAdd m a)
    have hcR : Filter.Tendsto (fun n => termSeq (ψ n) a) Filter.atTop (nhds (termLim a)) :=
      (hterm_lim a).comp hψ_mono.tendsto_atTop
    have heq_n : (fun n => augRight (xSeq (ψ n)) a) = fun n => termSeq (ψ n) a :=
      funext fun n => hx_blk (ψ n) a ha
    rw [heq_n] at hcL
    exact tendsto_nhds_unique hcL hcR
  · rw [augJoin_augLeft_augRight]
    have hlaw_sub : Filter.Tendsto (fun n => lawSeq (ψ n)) Filter.atTop (nhds lawLim) :=
      hlaw_lim.comp hψ_mono.tendsto_atTop
    have hmean_cont : Continuous (lawMean : (Fin d × Bool → ℝ) → Fin d → ℝ) :=
      continuous_pi fun j => (continuous_apply (j, true)).sub (continuous_apply (j, false))
    have hV_cont : Continuous (fun x : Fin (m + k) → ℝ => Ehat.V.mulVec x) :=
      continuous_pi fun j => by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)
    have hmean_lim : Filter.Tendsto (fun n => lawMean μ - lawMean (lawSeq (ψ n))) Filter.atTop
        (nhds (lawMean μ - lawMean lawLim)) :=
      tendsto_const_nhds.sub ((hmean_cont.tendsto lawLim).comp hlaw_sub)
    have hV_lim : Filter.Tendsto (fun n => Ehat.V.mulVec (xSeq (ψ n))) Filter.atTop (nhds (Ehat.V.mulVec xLim)) :=
      (hV_cont.tendsto xLim).comp hψ_lim
    have hLHS_lim : Filter.Tendsto (fun n =>
        |dotProduct (lawMean μ - lawMean (lawSeq (ψ n))) (Ehat.V.mulVec (xSeq (ψ n)))|)
        Filter.atTop (nhds |dotProduct (lawMean μ - lawMean lawLim) (Ehat.V.mulVec xLim)|) :=
      (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_pi_nhds.mp hmean_lim j).mul (tendsto_pi_nhds.mp hV_lim j)).abs
    have hcost_cont := costCb_continuousOn_first hd Ehat b H0 H1 μ
    have hcost_lim : Filter.Tendsto (fun n =>
        ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b H0 H1 (lawSeq (ψ n)) μ) Filter.atTop
        (nhds (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b H0 H1 lawLim μ)) :=
      tendsto_const_nhds.mul
        ((hcost_cont _ hlawLim_prob).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlaw_sub
            (Filter.Eventually.of_forall fun n => hlawSeq_prob (ψ n))))
    exact le_of_tendsto_of_tendsto hLHS_lim hcost_lim (Filter.Eventually.of_forall fun n => hx_pair (ψ n))

/-- **Closedness of `PriorPassStage` on positive-mass nodes (`prior_passStage_closed_limit`, Section 8.4)**:
if a sequence of node-law tables `nodeLawSeq n` converges to `nodeLawLim` on a subset `PosNodes` of
positive-mass nodes, and a FIXED reply `rep` satisfies `PriorPassStage` under `nodeLawSeq n` for every `n`,
then there exist ONE limit witness `etaExact` (and for `0 < data.r i`, `(node, term, α)`) satisfying ALL
structural properties of `PriorPassStage`, with the representative inequality holding for EVERY `(τ, r)`
such that `node τ r ∈ PosNodes` and EVERY `μ` (`IsProbVec μ`)! -/
theorem prior_passStage_closed_limit {d m q nList K N_T M_net : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub : Submodule ℝ (Fin m → ℝ)} (hPosDef : PosDefOnΛ E Ksub) (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (i : Fin data.m)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (τ_0 τ_1 : Fin N_T)
    (ε_net A_star : ℝ) (B_prev : Finset ℝ)
    (rep : PriorReply (data.grpCard i) K N_T data.k M_net)
    (nodeLawSeq : ℕ → Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (nodeLawLim : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (PosNodes : Set (Fin (2 ^ priorMeshExp q (data.nPre i))))
    (hLawSeq_prob : ∀ n s, IsProbVec (nodeLawSeq n s))
    (hLawLim_prob : ∀ s, IsProbVec (nodeLawLim s))
    (hLaw_lim : ∀ s ∈ PosNodes, Filter.Tendsto (fun n => nodeLawSeq n s) Filter.atTop (nhds (nodeLawLim s)))
    (hpass : ∀ n, PriorPassStage hq E Ksub b S v coord data i eGrp G tVal τ_0 τ_1 ε_net A_star B_prev (nodeLawSeq n) rep) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let idx := rep.1
    let etaRec := rep.2
    (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
      G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
    (∀ u, ∀ x ∈ B_prev, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - x|) ∧
    (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|) ∧
    (∀ a, decodeEta M_net ε_net etaRec τ_0 a = 0) ∧
    (∀ a, decodeEta M_net ε_net etaRec τ_1 a = 0) ∧
    ∃ etaExact : Fin N_T → Fin data.k → ℝ,
      (∀ τ a, |etaExact τ a - decodeEta M_net ε_net etaRec τ a| ≤ ε_net) ∧
      etaExact τ_0 = 0 ∧
      etaExact τ_1 = 0 ∧
      (∀ τ a, (data.blockOf a).1 < i.1 → etaExact τ a = 0) ∧
      (∀ τ, l2Norm (etaExact τ) ≤ (q : ℝ) ^ (102000 : ℕ)) ∧
      (∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
        l2Norm (fun a => (etaExact τb a - etaExact τa a) -
          ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
            data.Z a (eGrp u)) ≤
          (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa)) ∧
      (0 < data.r i →
        ∃ (node : Fin N_T → Fin 3 → Fin (2 ^ priorMeshExp q (data.nPre i)))
          (term : Fin N_T → Fin 3 → Fin data.k → ℝ)
          (α : Fin N_T → Fin (data.grpCard i) → ℝ),
          ∀ τ : Fin N_T,
            (∀ r : Fin 3, priorMeshExp q (data.nPre i) = 0 ∨
              circDist (tVal τ) (dyadicNode (priorMeshExp q (data.nPre i)) (node τ r)) ≤
                (7 / 12 : ℝ) * (2 : ℝ) ^ (-(priorMeshExp q (data.nPre i) : ℤ))) ∧
            (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term τ r a = 0) ∧
              l2Norm (term τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
            (∑ u : Fin (data.grpCard i), |α τ u| ≤ 4) ∧
            (∀ a : Fin data.k, data.blockOf a = i →
              etaExact τ a = (∑ r : Fin 3, term τ r a) + ∑ u : Fin (data.grpCard i), α τ u * data.Z a (eGrp u)) ∧
            (∀ r : Fin 3, node τ r ∈ PosNodes → ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
              ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                augJoin w z' ∈ Hhat i.1 ∧
                (∀ a : Fin data.k, data.blockOf a = i → z' a = term τ r a) ∧
                extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                |dotProduct (lawMean μ - lawMean (nodeLawLim (node τ r))) (Ehat.V.mulVec (augJoin w z'))| ≤
                  ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                    costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLawLim (node τ r)) μ)) := by
  classical
  intro Ymat Ehat Hhat idx etaRec
  have hp0 := hpass 0
  refine ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, ?_⟩
  choose etaSeq heta_net heta0 heta1 heta_supp heta_norm heta_lin heta_dec using fun n => (hpass n).2.2.2.2.2
  have hl2_cont : Continuous (l2Norm : (Fin data.k → ℝ) → ℝ) := by
    unfold l2Norm l2NormSq
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2)
  have hcomp_l2 : ∀ R : ℝ, 0 ≤ R → IsCompact {x : Fin data.k → ℝ | l2Norm x ≤ R} := fun R hR => by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hl2_cont continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro a; rw [Real.norm_eq_abs]
    have hsq : (x a) ^ 2 ≤ l2NormSq x := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    exact hrt.trans hx
  -- Compactness for `etaSeq`:
  let K_eta : Set (Fin N_T → Fin data.k → ℝ) := Set.pi Set.univ fun _ => {x | l2Norm x ≤ (q : ℝ) ^ (102000 : ℕ)}
  have hK_eta : IsCompact K_eta := isCompact_univ_pi fun _ => hcomp_l2 _ (by positivity)
  by_cases hri : 0 < data.r i
  · choose nodeSeq termSeq αSeq hdecSeq using fun n => heta_dec n hri
    -- Step 1: Pass to constant subsequence for finite `nodeSeq : ℕ → Fin N_T → Fin 3 → Fin (2 ^ hExp)`!
    obtain ⟨nodeLim, φ₀, hφ₀_mono, hφ₀_eq⟩ := exists_const_subseq_of_finite nodeSeq
    -- Step 2: Compactness for `(etaSeq, termSeq, αSeq) ∘ φ₀`!
    let K_term : Set (Fin N_T → Fin 3 → Fin data.k → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => {x | l2Norm x ≤ (q : ℝ) ^ (200000 : ℕ)}
    have hK_term : IsCompact K_term := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hcomp_l2 _ (by positivity)
    let K_α : Set (Fin N_T → Fin (data.grpCard i) → ℝ) :=
      Set.pi Set.univ fun _ => {α | ∑ u : Fin (data.grpCard i), |α u| ≤ 4}
    have hK_α : IsCompact K_α := isCompact_univ_pi fun _ => by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_le (continuous_finsetSum _ fun u _ => continuous_abs.comp (continuous_apply u)) continuous_const) ?_
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨4, fun α hα => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro u; rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun u' => |α u'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans (Set.mem_ofPred_eq.mp hα)
    let triple : ℕ → (Fin N_T → Fin data.k → ℝ) × (Fin N_T → Fin 3 → Fin data.k → ℝ) × (Fin N_T → Fin (data.grpCard i) → ℝ) :=
      fun n => (etaSeq (φ₀ n), termSeq (φ₀ n), αSeq (φ₀ n))
    have htriple_mem : ∀ n, triple n ∈ K_eta ×ˢ (K_term ×ˢ K_α) := fun n =>
      ⟨fun τ _ => heta_norm (φ₀ n) τ,
       fun τ _ r _ => ((hdecSeq (φ₀ n) τ).2.1 r).2,
       fun τ _ => (hdecSeq (φ₀ n) τ).2.2.1⟩
    obtain ⟨⟨etaLim, termLim, αLim⟩, _, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
      (hK_eta.prod (hK_term.prod hK_α)).tendsto_subseq htriple_mem
    let φ : ℕ → ℕ := φ₀ ∘ φ₁
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hφ₁_mono
    have heta_lim : Filter.Tendsto (fun n => etaSeq (φ n)) Filter.atTop (nhds etaLim) :=
      (continuous_fst.tendsto _).comp hφ₁_lim
    have hterm_lim : Filter.Tendsto (fun n => termSeq (φ n)) Filter.atTop (nhds termLim) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hφ₁_lim
    have hα_lim : Filter.Tendsto (fun n => αSeq (φ n)) Filter.atTop (nhds αLim) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hφ₁_lim
    have heta_at : ∀ τ, Filter.Tendsto (fun n => etaSeq (φ n) τ) Filter.atTop (nhds (etaLim τ)) :=
      fun τ => tendsto_pi_nhds.mp heta_lim τ
    have heta_at_a : ∀ τ a, Filter.Tendsto (fun n => etaSeq (φ n) τ a) Filter.atTop (nhds (etaLim τ a)) :=
      fun τ a => tendsto_pi_nhds.mp (heta_at τ) a
    have hterm_at : ∀ τ r, Filter.Tendsto (fun n => termSeq (φ n) τ r) Filter.atTop (nhds (termLim τ r)) :=
      fun τ r => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hterm_lim τ) r
    have hterm_at_a : ∀ τ r a, Filter.Tendsto (fun n => termSeq (φ n) τ r a) Filter.atTop (nhds (termLim τ r a)) :=
      fun τ r a => tendsto_pi_nhds.mp (hterm_at τ r) a
    have hα_at_u : ∀ τ u, Filter.Tendsto (fun n => αSeq (φ n) τ u) Filter.atTop (nhds (αLim τ u)) :=
      fun τ u => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hα_lim τ) u
    have hnode_eq : ∀ n, nodeSeq (φ n) = nodeLim := fun n => hφ₀_eq (φ₁ n)
    refine ⟨etaLim, fun τ a => ?_, ?_, ?_, fun τ a hlt => ?_, fun τ => ?_, fun τa τb hle => ?_, fun _ => ?_⟩
    · have hc : Filter.Tendsto (fun n => |etaSeq (φ n) τ a - decodeEta M_net ε_net etaRec τ a|) Filter.atTop
          (nhds |etaLim τ a - decodeEta M_net ε_net etaRec τ a|) :=
        ((heta_at_a τ a).sub tendsto_const_nhds).abs
      exact le_of_tendsto hc (Filter.Eventually.of_forall fun n => heta_net (φ n) τ a)
    · have hc := heta_at τ_0
      have hev : (fun n => etaSeq (φ n) τ_0) = fun _ => 0 := funext fun n => heta0 (φ n)
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc := heta_at τ_1
      have hev : (fun n => etaSeq (φ n) τ_1) = fun _ => 0 := funext fun n => heta1 (φ n)
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc := heta_at_a τ a
      have hev : (fun n => etaSeq (φ n) τ a) = fun _ => 0 := funext fun n => heta_supp (φ n) τ a hlt
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc : Filter.Tendsto (fun n => l2Norm (etaSeq (φ n) τ)) Filter.atTop (nhds (l2Norm (etaLim τ))) :=
        (hl2_cont.tendsto (etaLim τ)).comp (heta_at τ)
      exact le_of_tendsto hc (Filter.Eventually.of_forall fun n => heta_norm (φ n) τ)
    · have hc_vec : Filter.Tendsto (fun n => fun a => (etaSeq (φ n) τb a - etaSeq (φ n) τa a) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
              data.Z a (eGrp u)) Filter.atTop
          (nhds (fun a => (etaLim τb a - etaLim τa a) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
              data.Z a (eGrp u))) :=
        tendsto_pi_nhds.mpr fun a => ((heta_at_a τb a).sub (heta_at_a τa a)).sub tendsto_const_nhds
      exact le_of_tendsto ((hl2_cont.tendsto _).comp hc_vec) (Filter.Eventually.of_forall fun n => heta_lin (φ n) τa τb hle)
    · refine ⟨nodeLim, termLim, αLim, fun τ => ⟨fun r => ?_, fun r => ⟨fun a hlt => ?_, ?_⟩, ?_, fun a ha => ?_, fun r hpos {μ} hμ => ?_⟩⟩
      · simpa only [hnode_eq 0] using (hdecSeq (φ 0) τ).1 r
      · have hc := hterm_at_a τ r a
        have hev : (fun n => termSeq (φ n) τ r a) = fun _ => 0 := funext fun n => ((hdecSeq (φ n) τ).2.1 r).1 a hlt
        rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
      · have hc : Filter.Tendsto (fun n => l2Norm (termSeq (φ n) τ r)) Filter.atTop (nhds (l2Norm (termLim τ r))) :=
          (hl2_cont.tendsto (termLim τ r)).comp (hterm_at τ r)
        exact le_of_tendsto hc (Filter.Eventually.of_forall fun n => ((hdecSeq (φ n) τ).2.1 r).2)
      · have hc : Filter.Tendsto (fun n => ∑ u : Fin (data.grpCard i), |αSeq (φ n) τ u|) Filter.atTop
            (nhds (∑ u : Fin (data.grpCard i), |αLim τ u|)) :=
          tendsto_finsetSum _ fun u _ => (hα_at_u τ u).abs
        exact le_of_tendsto hc (Filter.Eventually.of_forall fun n => (hdecSeq (φ n) τ).2.2.1)
      · have hcL := heta_at_a τ a
        have hcR : Filter.Tendsto (fun n => (∑ r : Fin 3, termSeq (φ n) τ r a) +
              ∑ u : Fin (data.grpCard i), αSeq (φ n) τ u * data.Z a (eGrp u)) Filter.atTop
            (nhds ((∑ r : Fin 3, termLim τ r a) + ∑ u : Fin (data.grpCard i), αLim τ u * data.Z a (eGrp u))) :=
          (tendsto_finsetSum _ fun r _ => hterm_at_a τ r a).add
            (tendsto_finsetSum _ fun u _ => (hα_at_u τ u).mul tendsto_const_nhds)
        have heq_n : (fun n => etaSeq (φ n) τ a) = fun n => (∑ r : Fin 3, termSeq (φ n) τ r a) +
            ∑ u : Fin (data.grpCard i), αSeq (φ n) τ u * data.Z a (eGrp u) :=
          funext fun n => (hdecSeq (φ n) τ).2.2.2.1 a ha
        rw [heq_n] at hcL
        exact tendsto_nhds_unique hcL hcR
      · exact prior_passStage_rep_limit hd Ehat b (Hhat i.1) (Hhat (i.1 + 1))
          A_star ((q : ℝ) ^ (400010 : ℕ))
          (isCompact_K_seminorm_ball (posDefOnΛ_aug E hPosDef _ S Ymat _ _) ((q : ℝ) ^ (400010 : ℕ)))
          data.blockOf i
          (fun n => nodeLawSeq (φ n) (nodeLim τ r)) (nodeLawLim (nodeLim τ r))
          (fun n => hLawSeq_prob (φ n) (nodeLim τ r)) (hLawLim_prob (nodeLim τ r))
          ((hLaw_lim (nodeLim τ r) hpos).comp hφ_mono.tendsto_atTop)
          (fun n => termSeq (φ n) τ r) (termLim τ r) (hterm_at_a τ r)
          (fun n => by
            obtain ⟨w, z', hmem, hblk, hsem, hpair⟩ := (hdecSeq (φ n) τ).2.2.2.2 r hμ
            rw [hnode_eq n] at hpair
            exact ⟨w, z', hmem, hblk, hsem, hpair⟩)
  · -- Rank-zero case (`data.r i = 0`): only `etaSeq` needs compactness!
    obtain ⟨etaLim, _, φ, _, heta_lim⟩ := hK_eta.tendsto_subseq (fun n τ _ => heta_norm n τ)
    have heta_at : ∀ τ, Filter.Tendsto (fun n => etaSeq (φ n) τ) Filter.atTop (nhds (etaLim τ)) :=
      fun τ => tendsto_pi_nhds.mp heta_lim τ
    have heta_at_a : ∀ τ a, Filter.Tendsto (fun n => etaSeq (φ n) τ a) Filter.atTop (nhds (etaLim τ a)) :=
      fun τ a => tendsto_pi_nhds.mp (heta_at τ) a
    refine ⟨etaLim, fun τ a => ?_, ?_, ?_, fun τ a hlt => ?_, fun τ => ?_, fun τa τb hle => ?_, fun hpos => (hri hpos).elim⟩
    · exact le_of_tendsto (((heta_at_a τ a).sub tendsto_const_nhds).abs)
        (Filter.Eventually.of_forall fun n => heta_net (φ n) τ a)
    · have hc := heta_at τ_0
      have hev : (fun n => etaSeq (φ n) τ_0) = fun _ => 0 := funext fun n => heta0 (φ n)
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc := heta_at τ_1
      have hev : (fun n => etaSeq (φ n) τ_1) = fun _ => 0 := funext fun n => heta1 (φ n)
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc := heta_at_a τ a
      have hev : (fun n => etaSeq (φ n) τ a) = fun _ => 0 := funext fun n => heta_supp (φ n) τ a hlt
      rw [hev] at hc; exact tendsto_nhds_unique hc tendsto_const_nhds
    · exact le_of_tendsto ((hl2_cont.tendsto (etaLim τ)).comp (heta_at τ))
        (Filter.Eventually.of_forall fun n => heta_norm (φ n) τ)
    · have hc_vec : Filter.Tendsto (fun n => fun a => (etaSeq (φ n) τb a - etaSeq (φ n) τa a) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
              data.Z a (eGrp u)) Filter.atTop
          (nhds (fun a => (etaLim τb a - etaLim τa a) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
              data.Z a (eGrp u))) :=
        tendsto_pi_nhds.mpr fun a => ((heta_at_a τb a).sub (heta_at_a τa a)).sub tendsto_const_nhds
      exact le_of_tendsto ((hl2_cont.tendsto _).comp hc_vec) (Filter.Eventually.of_forall fun n => heta_lin (φ n) τa τb hle)

/-! ### Part 3C: Single-List Dual Bound (`prior_single_list_dual_bound`, Sections 8.4–8.5) -/

/-- Stopping-time martingale orthogonality: for ANY stopping time `σ : Ω → Fin (T + 1)` on a
`FiniteFiltration Ω T` and law martingale `μ`, if `g : Ω → Fin d → ℝ` is `ℱ_σ`-measurable
(`∀ t ω₁ ω₂, σ ω₁ = t → ω₂ ∈ F.atom t ω₁ → g ω₂ = g ω₁`), then
`∑ ω, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω) = ∑ ω, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (g ω)`! -/
lemma martingale_stopped_dotProduct_eq {Ω : Type*} [Fintype Ω] {T d : ℕ}
    {F : FiniteFiltration Ω T} {μ : Fin (T + 1) → Ω → (Fin d × Bool → ℝ)}
    (hM : IsLawMartingale F μ)
    (σ : Ω → Fin (T + 1)) (hσ : IsStoppingTime F σ)
    (g : Ω → Fin d → ℝ)
    (hg : ∀ (t : Fin (T + 1)) (ω₁ ω₂ : Ω), σ ω₁ = t → ω₂ ∈ F.atom t ω₁ → g ω₂ = g ω₁) :
    ∑ ω : Ω, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω) =
      ∑ ω : Ω, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (g ω) := by
  classical
  have hsplit : ∀ f : Ω → ℝ, ∑ ω : Ω, F.p ω * f ω =
      ∑ t : Fin (T + 1), ∑ ω ∈ Finset.univ.filter (fun ω => σ ω = t), F.p ω * f ω := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun t _ => ?_
  let S : Finset Ω := Finset.univ.filter fun ω => σ ω = t
  let atomsS : Finset (Finset Ω) := S.image (F.atom t)
  have hpart : S = atomsS.biUnion id := by
    ext ω
    simp only [Finset.mem_biUnion, id_eq, atomsS, Finset.mem_image]
    constructor
    · intro hω; exact ⟨F.atom t ω, ⟨ω, hω, rfl⟩, F.atom_mem t ω⟩
    · rintro ⟨_, ⟨ω₀, hω₀, rfl⟩, hω⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (hσ t ω₀ ω hω).mp (Finset.mem_filter.mp hω₀).2⟩
  have hdisj : (atomsS : Set (Finset Ω)).PairwiseDisjoint id := by
    intro A₁ hA₁ A₂ hA₂ hne
    rcases Finset.mem_image.mp hA₁ with ⟨ω₁, _, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨ω₂, _, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]; intro ω h1 h2
    exact hne ((F.atom_eq t ω₁ ω h1).symm.trans (F.atom_eq t ω₂ ω h2))
  have hL : ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω) =
      ∑ A ∈ atomsS, ∑ ω ∈ A, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω) := by
    rw [hpart, Finset.sum_biUnion hdisj]; rfl
  have hR : ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (g ω) =
      ∑ A ∈ atomsS, ∑ ω ∈ A, F.p ω * dotProduct (lawMean (μ t ω)) (g ω) := by
    have hrew : ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ (σ ω) ω)) (g ω) =
        ∑ ω ∈ S, F.p ω * dotProduct (lawMean (μ t ω)) (g ω) :=
      Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
    rw [hrew, hpart, Finset.sum_biUnion hdisj]; rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun A hA => ?_
  rcases Finset.mem_image.mp hA with ⟨ω₀, hω₀, rfl⟩
  have hσ0 : σ ω₀ = t := (Finset.mem_filter.mp hω₀).2
  have hconst_g : ∀ ω ∈ F.atom t ω₀, g ω = g ω₀ := fun ω hω => hg t ω₀ ω hσ0 hω
  have hconst_μ : ∀ ω ∈ F.atom t ω₀, μ t ω = μ t ω₀ := fun ω hω => hM.adapted t ω₀ ω hω
  have hR_atom : ∑ ω ∈ F.atom t ω₀, F.p ω * dotProduct (lawMean (μ t ω)) (g ω) =
      (∑ ω ∈ F.atom t ω₀, F.p ω) * dotProduct (lawMean (μ t ω₀)) (g ω₀) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω hω => by rw [hconst_μ ω hω, hconst_g ω hω]
  rw [hR_atom]
  have hL_atom : ∑ ω ∈ F.atom t ω₀, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω) =
      ∑ ω ∈ F.atom t ω₀, F.p ω * dotProduct (lawMean (μ (Fin.last T) ω)) (g ω₀) :=
    Finset.sum_congr rfl fun ω hω => by rw [hconst_g ω hω]
  rw [hL_atom]
  unfold dotProduct lawMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := isLawMartingale_mart_last hM t ω₀ (j, true)
  have h2 := isLawMartingale_mart_last hM t ω₀ (j, false)
  have hsub : (∑ ω ∈ F.atom t ω₀, F.p ω) * (μ t ω₀ (j, true) - μ t ω₀ (j, false)) =
      ∑ ω ∈ F.atom t ω₀, F.p ω * (μ (Fin.last T) ω (j, true) - μ (Fin.last T) ω (j, false)) := by
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  calc ∑ ω ∈ F.atom t ω₀, F.p ω * ((μ (Fin.last T) ω (j, true) - μ (Fin.last T) ω (j, false)) * g ω₀ j)
      = (∑ ω ∈ F.atom t ω₀, F.p ω * (μ (Fin.last T) ω (j, true) - μ (Fin.last T) ω (j, false))) * g ω₀ j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => by ring
    _ = ((∑ ω ∈ F.atom t ω₀, F.p ω) * (μ t ω₀ (j, true) - μ t ω₀ (j, false))) * g ω₀ j := by rw [hsub]
    _ = (∑ ω ∈ F.atom t ω₀, F.p ω) * ((μ t ω₀ (j, true) - μ t ω₀ (j, false)) * g ω₀ j) := by ring

/-- Pointwise multiplicity bound for delayed stopping times: if at most ONE earlier interval `< j` is
open at every stage `j`, then for every `j : Fin m_int`, at most TWO `i : Fin m_int` can stop at `j`
(at most one `i < j - 1` plus possibly `i = j - 1`), so `∑ i, f (σ i) ≤ 2 * ∑ j, f j` for any `f ≥ 0`
with `f (Fin.last m_int) = 0`! -/
lemma sum_stopped_le_two_mul_sum {m_int : ℕ}
    (σ : Fin m_int → Fin (m_int + 1))
    (hσ_gt : ∀ i : Fin m_int, i.1 < (σ i).1)
    (hopen_le1 : ∀ j : Fin m_int,
      (Finset.univ.filter fun i : Fin m_int => i.1 < j.1 ∧ j.1 < (σ i).1).card ≤ 1)
    (f : Fin (m_int + 1) → ℝ) (hf_nn : ∀ t, 0 ≤ f t) (hf_last : f (Fin.last m_int) = 0) :
    ∑ i : Fin m_int, f (σ i) ≤ 2 * ∑ j : Fin m_int, f j.castSucc := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Fin.sum_univ_castSucc]
  have hlast0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m_int => σ i = Fin.last m_int), f (σ i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, hf_last]
  rw [hlast0, add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let S_j := Finset.univ.filter fun i : Fin m_int => σ i = j.castSucc
  have hcard : S_j.card ≤ 2 := by
    by_cases hj0 : j.1 = 0
    · have hemp : S_j = ∅ := by
        ext i; simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq; have := hσ_gt i; rw [hEq] at this; simp [hj0] at this
      rw [hemp]; simp
    · let jp : Fin m_int := ⟨j.1 - 1, by omega⟩
      let S_open := Finset.univ.filter fun i : Fin m_int => i.1 < jp.1 ∧ jp.1 < (σ i).1
      have hsub : S_j ⊆ S_open ∪ {jp} := by
        intro i hi
        have hEq : σ i = j.castSucc := (Finset.mem_filter.mp hi).2
        have hilt : i.1 < j.1 := by have := hσ_gt i; rw [hEq] at this; exact this
        rw [Finset.mem_union, Finset.mem_singleton]
        by_cases hlast : i.1 = j.1 - 1
        · exact Or.inr (Fin.ext hlast)
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [jp]; omega, ?_⟩
          rw [hEq]; dsimp only [jp]; simp; omega
      calc S_j.card ≤ (S_open ∪ {jp}).card := Finset.card_le_card hsub
        _ ≤ S_open.card + ({jp} : Finset (Fin m_int)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hopen_le1 jp) (by simp)
        _ = 2 := rfl
  have hconst : ∑ i ∈ S_j, f (σ i) = (S_j.card : ℝ) * f j.castSucc := by
    have hrew : ∑ i ∈ S_j, f (σ i) = ∑ _i ∈ S_j, f j.castSucc :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hrew, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf_nn j.castSucc)

/-- Pointwise positive-rank decomposition bound for a single outcome `x` in `prior_dual_coarse_step`. -/
private lemma prior_dual_coarse_pt {d m q nList : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri_pos : 0 < data.r i)
    (eGrp_i : Fin (data.grpCard i) ↪ Fin nList) (heGrp_i : ∀ u, data.groupOf (eGrp_i u) = i)
    {A_star : ℝ} (_hA1 : 1 ≤ A_star)
    (μ_i μ_next : Fin d × Bool → ℝ) (hμ_i : IsProbVec μ_i) (hμ_next : IsProbVec μ_next)
    (lam : Fin 3 → Fin d × Bool → ℝ)
    (etaVec : Fin data.k → ℝ)
    (heta_supp : ∀ a, (data.blockOf a).1 < i.1 → etaVec a = 0)
    (heta_norm : l2Norm etaVec ≤ (q : ℝ) ^ (102000 : ℕ))
    (term : Fin 3 → Fin data.k → ℝ) (α : Fin (data.grpCard i) → ℝ)
    (hterm_bd : ∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term r a = 0) ∧
      l2Norm (term r) ≤ (q : ℝ) ^ (200000 : ℕ))
    (hα_bd : ∑ u : Fin (data.grpCard i), |α u| ≤ 4)
    (hblk_eq : ∀ a : Fin data.k, data.blockOf a = i →
      etaVec a = (∑ r : Fin 3, term r a) + ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp_i u))
    (hrep_bd :
      let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
      let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
      let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
      ∀ r : Fin 3,
        ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
          augJoin w z' ∈ Hhat i.1 ∧
          (∀ a : Fin data.k, data.blockOf a = i → z' a = term r a) ∧
          extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
          |dotProduct (lawMean μ_next - lawMean (lam r)) (Ehat.V.mulVec (augJoin w z'))| ≤
            ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (lam r) μ_next) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let b_i := priorProjNorm E S Ymat data.blockOf i.1 (lawMean μ_i)
    let b_next := priorProjNorm E S Ymat data.blockOf (i.1 + 1) (lawMean μ_next)
    dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec etaVec))) ≤
      (∑ r : Fin 3,
        (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
            costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (lam r) μ_next +
          ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
            (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (lam r)) +
             dualNormK E Ksub (lawMean (lam r))))) +
      (4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))) *
        costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next +
      (9 * (q : ℝ) ^ (600000 : ℕ)) * (b_i + b_next +
        dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) := by
  classical
  intro Ymat Ehat Hhat b_i b_next
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hLH : Hhat (i.1 + 1) ≤ Hhat i.1 :=
    augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
  let rem : Fin data.k → ℝ := fun a =>
    etaVec a - (∑ r : Fin 3, term r a) - ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp_i u)
  have hsplit_vec : etaVec =
      (∑ r : Fin 3, term r) + (∑ u : Fin (data.grpCard i), α u • (fun a => data.Z a (eGrp_i u))) + rem := by
    ext a; simp only [rem, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrem_supp : ∀ a, (data.blockOf a).1 < i.1 + 1 → rem a = 0 := fun a hlt => by
    dsimp only [rem]
    by_cases hlt' : (data.blockOf a).1 < i.1
    · have h1 := heta_supp a hlt'
      have h2 : ∑ r : Fin 3, term r a = 0 := Finset.sum_eq_zero fun r _ => (hterm_bd r).1 a hlt'
      have h3 : ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp_i u) = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [data.Z_lower_tri a (eGrp_i u) (by rw [heGrp_i u]; exact hlt'), mul_zero]
      rw [h1, h2, h3]; ring
    · have heq : data.blockOf a = i := Fin.ext (by omega)
      rw [hblk_eq a heq]; ring
  have hZl_bd : ∀ u : Fin (data.grpCard i), l2Norm (fun a => data.Z a (eGrp_i u)) ≤ 4 * (q : ℝ) ^ (100001 : ℕ) := fun u => by
    have h1 := data.Z_full_norm (eGrp_i u)
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h2 : 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ≤ (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 := by
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1_r]
      have hq101 : (q : ℝ) ^ (100001 : ℕ) = (q : ℝ) ^ (100000 : ℕ) * (q : ℝ) := pow_succ (q : ℝ) 100000
      have hrew : (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ^ 2 := by
        rw [hq101, mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
        generalize ((q : ℝ) ^ (100000 : ℕ)) ^ 2 = Q0; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hq2 (by positivity)
    have hrt := Real.sqrt_le_sqrt (h1.trans h2)
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hrem_norm : l2Norm rem ≤ (q : ℝ) ^ (600000 : ℕ) := by
    have h1 : l2Norm (∑ r : Fin 3, term r) ≤ 3 * (q : ℝ) ^ (200000 : ℕ) := by
      calc l2Norm (∑ r : Fin 3, term r)
          ≤ ∑ r : Fin 3, l2Norm (term r) := l2Norm_sum_le _ _
        _ ≤ ∑ _r : Fin 3, (q : ℝ) ^ (200000 : ℕ) := Finset.sum_le_sum fun r _ => (hterm_bd r).2
        _ = 3 * (q : ℝ) ^ (200000 : ℕ) := by simp
    have h2 : l2Norm (∑ u : Fin (data.grpCard i), α u • (fun a => data.Z a (eGrp_i u))) ≤
        16 * (q : ℝ) ^ (100001 : ℕ) := by
      calc l2Norm _ ≤ ∑ u : Fin (data.grpCard i), l2Norm (α u • (fun a => data.Z a (eGrp_i u))) := l2Norm_sum_le _ _
        _ = ∑ u : Fin (data.grpCard i), |α u| * l2Norm (fun a => data.Z a (eGrp_i u)) :=
            Finset.sum_congr rfl fun u _ => l2Norm_smul_eq _ _
        _ ≤ ∑ u : Fin (data.grpCard i), |α u| * (4 * (q : ℝ) ^ (100001 : ℕ)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hZl_bd u) (abs_nonneg _)
        _ = (∑ u : Fin (data.grpCard i), |α u|) * (4 * (q : ℝ) ^ (100001 : ℕ)) := (Finset.sum_mul ..).symm
        _ ≤ 4 * (4 * (q : ℝ) ^ (100001 : ℕ)) := mul_le_mul_of_nonneg_right hα_bd (by positivity)
        _ = 16 * (q : ℝ) ^ (100001 : ℕ) := by generalize (q : ℝ) ^ (100001 : ℕ) = Q0; ring
    have h3 : l2Norm rem ≤ l2Norm etaVec + l2Norm (∑ r : Fin 3, term r) +
        l2Norm (∑ u : Fin (data.grpCard i), α u • (fun a => data.Z a (eGrp_i u))) := by
      have hrem_eq : rem = (etaVec - ∑ r : Fin 3, term r) -
          ∑ u : Fin (data.grpCard i), α u • (fun a => data.Z a (eGrp_i u)) := by
        ext a; simp only [rem, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrem_eq]
      exact (l2Norm_sub_le _ _).trans (add_le_add (l2Norm_sub_le _ _) le_rfl)
    have hpow1 : (q : ℝ) ^ (102000 : ℕ) ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hpow2 : (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hpow3 : 20 * (q : ℝ) ^ (200000 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
      calc 20 * (q : ℝ) ^ (200000 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (200000 : ℕ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (200001 : ℕ) := by rw [show (200001 : ℕ) = 200000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 200000).symm
        _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [h1, h2, h3, heta_norm, hpow1, hpow2, hpow3]
  have hlin_VSY : ∀ w₁ w₂ : Fin data.k → ℝ,
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (w₁ + w₂)))) =
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec w₁))) +
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec w₂))) := fun w₁ w₂ => by
    rw [Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add]
  have hlin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin data.k → ℝ),
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (∑ j ∈ s, f j)))) =
      ∑ j ∈ s, dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (f j)))) := fun s f => by
    induction s using Finset.induction with
    | empty => simp [Matrix.mulVec_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_VSY, ih]
  have hlin_smul : ∀ (c : ℝ) (w : Fin data.k → ℝ),
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (c • w)))) =
      c * dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec w))) := fun c w => by
    rw [Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [hsplit_vec, hlin_VSY, hlin_VSY, hlin_sum Finset.univ term, hlin_sum Finset.univ (fun u => α u • fun a => data.Z a (eGrp_i u))]
  have hP_rem : dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec rem))) ≤
      (q : ℝ) ^ (600000 : ℕ) * b_next :=
    (le_abs_self _).trans ((abs_dot_VSY_le_projNorm E S Ymat data.blockOf (i.1 + 1) _ rem hrem_supp).trans
      (mul_le_mul_of_nonneg_right hrem_norm (priorProjNorm_nonneg ..)))
  have hP_term : ∀ r : Fin 3,
      dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (term r)))) ≤
      ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (lam r) μ_next +
      ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
        (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (lam r)) +
         dualNormK E Ksub (lawMean (lam r))) +
      (q : ℝ) ^ (600000 : ℕ) * (b_next + dualNormK E Ksub (lawMean μ_next)) := fun r => by
    obtain ⟨w, z', hwz_mem, hz'_blk, hsem, hpair⟩ := hrep_bd r
    have hproj := prior_project_bound hq E hPosDef S hS_norm (fun l => coord (v l)) hX data hk_le i
      (term r) (hterm_bd r).1 (hterm_bd r).2 w z' hwz_mem hz'_blk hsem (lawMean μ_next - lawMean (lam r))
    have hstart := (abs_dot_VSY_le_projNorm E S Ymat data.blockOf i.1 (lawMean (lam r)) (term r) (hterm_bd r).1).trans
      (mul_le_mul_of_nonneg_right (hterm_bd r).2 (priorProjNorm_nonneg ..))
    have htri_p : priorProjNorm E S Ymat data.blockOf (i.1 + 1) (lawMean μ_next - lawMean (lam r)) ≤
        b_next + priorProjNorm E S Ymat data.blockOf i.1 (lawMean (lam r)) :=
      (priorProjNorm_sub_le ..).trans (add_le_add le_rfl (priorProjNorm_anti E S Ymat data.blockOf (Nat.le_succ i.1) _))
    have htri_N : dualNormK E Ksub (lawMean μ_next - lawMean (lam r)) ≤
        dualNormK E Ksub (lawMean μ_next) + dualNormK E Ksub (lawMean (lam r)) :=
      dualNormK_sub_le hPosDef _ _
    have hsub_eq : dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (term r)))) =
        dotProduct (lawMean μ_next - lawMean (lam r)) (E.V.mulVec (S (Ymat.mulVec (term r)))) +
        dotProduct (lawMean (lam r)) (E.V.mulVec (S (Ymat.mulVec (term r)))) := by
      rw [sub_dotProduct]; ring
    have h1 : dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (term r)))) ≤
        |dotProduct (lawMean μ_next - lawMean (lam r)) (E.V.mulVec (S (Ymat.mulVec (term r))))| +
        |dotProduct (lawMean (lam r)) (E.V.mulVec (S (Ymat.mulVec (term r))))| := by
      rw [hsub_eq]; exact add_le_add (le_abs_self _) (le_abs_self _)
    have hNlam_nn := dualNormK_nonneg hPosDef (lawMean (lam r))
    have hq6_nn : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ) := by positivity
    have hq2_nn : (0 : ℝ) ≤ (q : ℝ) ^ (200000 : ℕ) := by positivity
    have hmul_tri := mul_le_mul_of_nonneg_left (add_le_add htri_p htri_N) hq6_nn
    have hmul_N := mul_nonneg hq2_nn hNlam_nn
    linarith only [h1, hproj, hpair, hstart, hmul_tri, hmul_N]
  have hIb_le_Cb : costIb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next ≤
      costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next := by
    unfold costIb costCb extDelta extG
    have hfr1 := augSubspace_finrank Ksub (augSuffixSubspace data.blockOf i.1)
    have hfr2 := augSubspace_finrank Ksub (augSuffixSubspace data.blockOf (i.1 + 1))
    have hstep := augSuffixSubspace_finrank_step data.blockOf i
    rw [data.blockCard i] at hstep
    have hdiff : (Module.finrank ℝ (Hhat i.1) : ℝ) - (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) = (data.r i : ℝ) := by
      have hnat : Module.finrank ℝ (Hhat i.1) = Module.finrank ℝ (Hhat (i.1 + 1)) + data.r i := by
        dsimp only [Hhat]; omega
      have hcast : (Module.finrank ℝ (Hhat i.1) : ℝ) = (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) + (data.r i : ℝ) := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hr1 : (1 : ℝ) ≤ (data.r i : ℝ) := by exact_mod_cast hri_pos
    have hb2 : 0 ≤ b ^ (-2 : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hr1 hb2
    have hmul_b : 0 ≤ b * (data.r i : ℝ) := mul_nonneg hb0.le (by linarith only [hr1])
    have hrew : b * ((Module.finrank ℝ (Hhat i.1) : ℝ) + extGamma Ehat (Hhat i.1) (lawU μ_i) -
          ((Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) + extGamma Ehat (Hhat (i.1 + 1)) (lawU μ_i)) +
          priceEntropy μ_i μ_next) =
        b * (data.r i : ℝ) + b * ((extGamma Ehat (Hhat i.1) (lawU μ_i) - extGamma Ehat (Hhat (i.1 + 1)) (lawU μ_i)) +
          priceEntropy μ_i μ_next) := by
      rw [← hdiff]; ring
    rw [hrew, hdiff]
    linarith only [hmul, hmul_b]
  have hP_α : ∑ u : Fin (data.grpCard i),
        dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (α u • (fun a => data.Z a (eGrp_i u)))))) ≤
      (4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))) *
        costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next +
      (4 * (q : ℝ) ^ (600000 : ℕ) + 16 * (q : ℝ) ^ (100001 : ℕ)) *
        (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) := by
    have hsingle : ∀ u : Fin (data.grpCard i),
        |dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u)))))| ≤
        ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next +
        ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
          (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) := fun u => by
      have hsc := prior_single_col_project hd hq E hKH hPosDef hb_lo hb1 S hS_norm v hvH hv_norm
        coord hS_mod hX data hk_le i (eGrp_i u) (heGrp_i u) (i.1 + 1) (Nat.lt_succ_self i.1) hμ_i hμ_next
      have hstart := (abs_dot_VSY_le_projNorm E S Ymat data.blockOf i.1 (lawMean μ_i)
        (fun a => data.Z a (eGrp_i u)) (fun a hlt => data.Z_lower_tri a (eGrp_i u) (by rw [heGrp_i u]; exact hlt))).trans
        (mul_le_mul_of_nonneg_right (hZl_bd u) (priorProjNorm_nonneg ..))
      have htri_p : priorProjNorm E S Ymat data.blockOf (i.1 + 1) (lawMean μ_next - lawMean μ_i) ≤ b_next + b_i :=
        (priorProjNorm_sub_le ..).trans (add_le_add le_rfl (priorProjNorm_anti E S Ymat data.blockOf (Nat.le_succ i.1) _))
      have htri_N : dualNormK E Ksub (lawMean μ_next - lawMean μ_i) ≤
          dualNormK E Ksub (lawMean μ_next) + dualNormK E Ksub (lawMean μ_i) :=
        dualNormK_sub_le hPosDef _ _
      have hsub_eq : dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))) =
          dotProduct (lawMean μ_next - lawMean μ_i) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))) +
          dotProduct (lawMean μ_i) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))) := by
        rw [sub_dotProduct]; ring
      have htri_abs := hsub_eq ▸ abs_add_le
        (dotProduct (lawMean μ_next - lawMean μ_i) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))))
        (dotProduct (lawMean μ_i) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))))
      have hm1 := mul_le_mul_of_nonneg_left hIb_le_Cb (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left (add_le_add htri_p htri_N) (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ))
      have hnn_rest : 0 ≤ b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next) :=
        add_nonneg (add_nonneg (priorProjNorm_nonneg ..) (dualNormK_nonneg hPosDef _)) (dualNormK_nonneg hPosDef _)
      have hm3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) ^ (100001 : ℕ)) hnn_rest
      linarith only [htri_abs, hsc, hstart, hm1, hm2, hm3]
    set B_u := ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next +
        ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
          (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next))
    have hBu_nn : 0 ≤ B_u := by
      have hc := costCb_nonneg hd Ehat hb0 hLH hμ_i hμ_next
      have hp1 := priorProjNorm_nonneg E S Ymat data.blockOf i.1 (lawMean μ_i)
      have hp2 := priorProjNorm_nonneg E S Ymat data.blockOf (i.1 + 1) (lawMean μ_next)
      have hn1 := dualNormK_nonneg hPosDef (lawMean μ_i)
      have hn2 := dualNormK_nonneg hPosDef (lawMean μ_next)
      have h1 : 0 ≤ ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) μ_i μ_next :=
        mul_nonneg (by positivity) hc
      have h2 : 0 ≤ ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
          (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) :=
        mul_nonneg (by positivity) (by dsimp only [b_i, b_next]; linarith only [hp1, hp2, hn1, hn2])
      exact add_nonneg h1 h2
    calc ∑ u : Fin (data.grpCard i),
          dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (α u • (fun a => data.Z a (eGrp_i u))))))
        = ∑ u : Fin (data.grpCard i), α u *
            dotProduct (lawMean μ_next) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp_i u))))) :=
          Finset.sum_congr rfl fun u _ => hlin_smul _ _
      _ ≤ ∑ u : Fin (data.grpCard i), |α u| * B_u := Finset.sum_le_sum fun u _ =>
          (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hsingle u) (abs_nonneg _)))
      _ = (∑ u : Fin (data.grpCard i), |α u|) * B_u := (Finset.sum_mul ..).symm
      _ ≤ 4 * B_u := mul_le_mul_of_nonneg_right hα_bd hBu_nn
      _ = _ := by
        dsimp only [B_u]
        generalize (q : ℝ) ^ (600000 : ℕ) = Q6
        generalize (q : ℝ) ^ (100001 : ℕ) = Q1
        ring
  have hsum_term := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hP_term r
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((3 : ℕ) : ℝ) = 3 by norm_num] at hsum_term
  have h16 : 16 * (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := by
    calc 16 * (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (100001 : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
      _ = (q : ℝ) ^ (100002 : ℕ) := by rw [show (100002 : ℕ) = 100001 + 1 from rfl]; exact (pow_succ' (q : ℝ) 100001).symm
      _ ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
  have hnn_b1 : 0 ≤ b_i := priorProjNorm_nonneg ..
  have hnn_b2 : 0 ≤ b_next := priorProjNorm_nonneg ..
  have hnn_n1 := dualNormK_nonneg hPosDef (lawMean μ_i)
  have hnn_n2 := dualNormK_nonneg hPosDef (lawMean μ_next)
  have hnn_sum : 0 ≤ b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next) :=
    add_nonneg (add_nonneg (add_nonneg hnn_b1 hnn_b2) hnn_n1) hnn_n2
  have hq6_nn : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_right h16 hnn_sum
  have hm_term : 3 * ((q : ℝ) ^ (600000 : ℕ) * (b_next + dualNormK E Ksub (lawMean μ_next))) ≤
      3 * (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hnn_b1, hnn_n1]) (by positivity)
  have hm_rem : (q : ℝ) ^ (600000 : ℕ) * b_next ≤
      (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hnn_b1, hnn_n1, hnn_n2]) hq6_nn
  rw [add_mul] at hP_α
  have hrew_9 : (9 * (q : ℝ) ^ (600000 : ℕ)) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) =
      3 * (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) +
      4 * (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) +
      (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) +
      (q : ℝ) ^ (600000 : ℕ) * (b_i + b_next + dualNormK E Ksub (lawMean μ_i) + dualNormK E Ksub (lawMean μ_next)) := by
    generalize (q : ℝ) ^ (600000 : ℕ) = Q6; ring
  linarith only [hsum_term, hP_α, hP_rem, hm1, hm_term, hm_rem, hrew_9]

/-- **Coarse-test step bound (`prior_dual_coarse_step`, Section 8.5, `eq:coarse`)**:
for a single group `i : Fin data.m`, given the limit witnesses `etaExact` (and `(node, term, α)` when
`0 < data.r i`) from `prior_passStage_closed_limit` on all positive-mass histories, bounds
`E[M_{i+1} · V S Y (etaExact_i(J_{i+1}))]` cleanly in terms of `E[costCb(Hhat i, Hhat (i+1); ν_i, ν_{i+1})]`,
`E[b'_i]`, `E[b'_{i+1}]`, `E[N(M_i)]`, and `E[N(M_{i+1})]`! -/
lemma prior_dual_coarse_step {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ i u, data.groupOf (eGrp i u) = i)
    (tVal : Fin N_T → ℝ) (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) {A_star : ℝ} (hA1 : 1 ≤ A_star)
    (hExp : Fin data.m → ℕ) (_hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    -- Map `stageTime (i + 1)` into `Fin N_T` (since every dyadic node and every `τ` lies in `tVal`!):
    (i : Fin data.m)
    (tIdxNext : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T)
    (htIdxNext_val : ∀ ω J, tVal (tIdxNext ω J) =
      stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)
    (htIdxNext_indep : ∀ ω J₁ J₂,
      stageTime (fun ω' => tVal ω'.2.1) hExp ω J₁ ⟨i.1 + 1, by omega⟩ =
        stageTime (fun ω' => tVal ω'.2.1) hExp ω J₂ ⟨i.1 + 1, by omega⟩ →
      tIdxNext ω J₁ = tIdxNext ω J₂)
    -- Witness table `etaExact` for group `i` depending ONLY on `(prefixOf h i, h i)`:
    (etaExact : PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin data.k → ℝ)
    (heta_supp : ∀ h τ a, (data.blockOf a).1 < i.1 → etaExact h τ a = 0)
    (heta_norm : ∀ h τ, l2Norm (etaExact h τ) ≤ (q : ℝ) ^ (102000 : ℕ))
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r)
    (hdec_pos : 0 < data.r i →
      let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
      let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
      let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
      let nodeLaw := fun (pref : PriorPrefix data.grpCard K N_T data.k M_net i) (s : Fin (2 ^ hExp i)) =>
        prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ i pref s
      ∃ (node : PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin 3 → Fin (2 ^ hExp i))
        (term : PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin 3 → Fin data.k → ℝ)
        (α : PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin (data.grpCard i) → ℝ),
        ∀ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam), 0 < ρ ω →
          ∀ τ : Fin N_T,
            (∀ r : Fin 3, hExp i = 0 ∨
              circDist (tVal τ) (dyadicNode (hExp i) (node ω.1 τ r)) ≤
                (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ))) ∧
            (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term ω.1 τ r a = 0) ∧
              l2Norm (term ω.1 τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
            (∑ u : Fin (data.grpCard i), |α ω.1 τ u| ≤ 4) ∧
            (∀ a : Fin data.k, data.blockOf a = i →
              etaExact ω.1 τ a = (∑ r : Fin 3, term ω.1 τ r a) +
                ∑ u : Fin (data.grpCard i), α ω.1 τ u * data.Z a (eGrp i u)) ∧
            (∀ r : Fin 3,
              (0 < ∑ x ∈ Finset.univ.filter (fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
                  priorPrefixOf x.1.1 i = priorPrefixOf ω.1 i ∧ x.2 i = node ω.1 τ r),
                ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2) →
              ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
                ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                  augJoin w z' ∈ Hhat i.1 ∧
                  (∀ a : Fin data.k, data.blockOf a = i → z' a = term ω.1 τ r a) ∧
                  extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                  |dotProduct (lawMean μ - lawMean (nodeLaw (priorPrefixOf ω.1 i) (node ω.1 τ r)))
                      (Ehat.V.mulVec (augJoin w z'))| ≤
                    ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                      costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf ω.1 i) (node ω.1 τ r)) μ)) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    let extLaw : Fin (data.m + 1) → _ → (Fin d × Bool → ℝ) := fun t x =>
      if h : t.1 < data.m then
        prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ ⟨t.1, h⟩ (priorPrefixOf x.1.1 ⟨t.1, h⟩) (x.2 ⟨t.1, h⟩)
      else μFam x.1.2.2
    let b' : Fin (data.m + 1) → _ → ℝ := fun t x =>
      priorProjNorm E S Ymat data.blockOf t.1 (lawMean (extLaw t x))
    ∑ x, F_ext.p x *
        dotProduct (lawMean (extLaw ⟨i.1 + 1, by omega⟩ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) ≤
      ((10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
        (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) +
      (q : ℝ) ^ (610000 : ℕ) *
        (∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x)))) := by
  classical
  intro Ymat Ehat Hhat F_ext extLaw b'
  obtain ⟨hq1, _, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hLH : Hhat (i.1 + 1) ≤ Hhat i.1 :=
    augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
  have hM_ext := isLawMartingale_extHat hρ (fun ω' => tVal ω'.2.1) hExp
    (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref (fun ω' => hμFam ω'.2.2) hν₀
  have hlaw_prob : ∀ t x, IsProbVec (extLaw t x) := fun t x => hM_ext.prob t x
  by_cases hri : data.r i = 0
  · -- **Rank-zero group (`data.r i = 0`): `etaExact` vanishes on ALL blocks `≤ i`!**
    have hsupp_gt : ∀ h τ a, (data.blockOf a).1 < i.1 + 1 → etaExact h τ a = 0 := fun h τ a hlt => by
      by_cases hlt' : (data.blockOf a).1 < i.1
      · exact heta_supp h τ a hlt'
      · exfalso
        have heq : data.blockOf a = i := Fin.ext (by omega)
        have hmem : a ∈ Finset.univ.filter fun a' : Fin data.k => data.blockOf a' = i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hpos : 0 < (Finset.univ.filter fun a' : Fin data.k => data.blockOf a' = i).card :=
          Finset.card_pos.mpr ⟨a, hmem⟩
        rw [data.blockCard i, hri] at hpos; omega
    have hcb_nn : 0 ≤ ∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd Ehat hb0 hLH (hlaw_prob _ x) (hlaw_prob _ x))
    have hpt : ∀ x, dotProduct (lawMean (extLaw i.succ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) ≤
        (q : ℝ) ^ (610000 : ℕ) * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x))) := fun x => by
      have h1 := (le_abs_self _).trans (abs_dot_VSY_le_projNorm E S Ymat data.blockOf (i.1 + 1)
        (lawMean (extLaw i.succ x)) (etaExact x.1.1 (tIdxNext x.1 x.2)) (hsupp_gt _ _))
      have h2 : l2Norm (etaExact x.1.1 (tIdxNext x.1 x.2)) ≤ (q : ℝ) ^ (610000 : ℕ) :=
        (heta_norm _ _).trans (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num))
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (priorProjNorm_nonneg ..))
      have h4 : b' i.succ x ≤ b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x)) := by
        have := priorProjNorm_nonneg E S Ymat data.blockOf i.1 (lawMean (extLaw i.castSucc x))
        have := dualNormK_nonneg hPosDef (lawMean (extLaw i.castSucc x))
        have := dualNormK_nonneg hPosDef (lawMean (extLaw i.succ x))
        dsimp only [b']; simp only [Fin.val_castSucc, Fin.val_succ]; linarith
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => mul_le_mul_of_nonneg_left (hpt x) (F_ext.hp_nn x)
    have hrew : ∑ x, F_ext.p x * ((q : ℝ) ^ (610000 : ℕ) * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x)))) =
        (q : ℝ) ^ (610000 : ℕ) * ∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by generalize (q : ℝ) ^ (610000 : ℕ) = Q6; ring
    rw [hrew] at hsum
    have hterm0 : 0 ≤ ((10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
        (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) :=
      mul_nonneg (by positivity) hcb_nn
    have hgoal_eq : ∑ x, F_ext.p x * dotProduct (lawMean (extLaw ⟨i.1 + 1, by omega⟩ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) =
        ∑ x, F_ext.p x * dotProduct (lawMean (extLaw i.succ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) := rfl
    rw [hgoal_eq]
    linarith only [hsum, hterm0]
  · -- **Positive-rank group (`0 < data.r i`): decompose `etaExact = ∑ term r + ∑ α u Z u + rem_{> i}`!**
    have hri_pos : 0 < data.r i := Nat.pos_of_ne_zero hri
    obtain ⟨node, term, α, hdec⟩ := hdec_pos hri_pos
    let nodeLaw := fun (pref : PriorPrefix data.grpCard K N_T data.k M_net i) (s : Fin (2 ^ hExp i)) =>
      prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
        (fun ω' => μFam ω'.2.2) ν₀ i pref s
    -- Note `extLaw i.succ x` depends ONLY on `(x.1, stageTime (i + 1))` (independent of `J_0..J_i`!).
    -- Specifically, define `μNext ω tNext` = `extLaw i.succ` when `stageTime (i+1) = tNext`!
    -- Even better: for fixed `ω, tNext`, pick ANY canonical `J` with `stageTime (i+1) = tNext`!
    have hlaw_next_indep : ∀ ω J₁ J₂,
        stageTime (fun ω' => tVal ω'.2.1) hExp ω J₁ ⟨i.1 + 1, by omega⟩ =
          stageTime (fun ω' => tVal ω'.2.1) hExp ω J₂ ⟨i.1 + 1, by omega⟩ →
        extLaw i.succ (ω, J₁) = extLaw i.succ (ω, J₂) := fun ω J₁ J₂ hst => by
      dsimp only [extLaw]
      split_ifs with hlt
      · congr 1
        unfold stageTime at hst
        have hlt' : (⟨i.1 + 1, by omega⟩ : Fin (data.m + 1)).1 < data.m := hlt
        rw [dite_eq_left hlt', dite_eq_left hlt'] at hst
        unfold dyadicNode at hst
        have hpos : (0 : ℝ) < (2 ^ hExp ⟨i.1 + 1, hlt⟩ : ℝ) := by positivity
        have hcast : ((J₁ ⟨i.1 + 1, hlt⟩).1 : ℝ) = ((J₂ ⟨i.1 + 1, hlt⟩).1 : ℝ) := (div_left_inj' hpos.ne').mp hst
        exact Fin.ext (by exact_mod_cast hcast)
      · rfl
    -- Build canonical `tIdxOf ω t` and `lawNextOf ω t` depending ONLY on `(ω, t)`!
    let canonJ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) (t : ℝ) : NodeTuple hExp :=
      if h : ∃ J : NodeTuple hExp, stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩ = t then
        Classical.choose h
      else fun r => ⟨0, pow_pos (by decide) _⟩
    have hcanon_st : ∀ ω J,
        stageTime (fun ω' => tVal ω'.2.1) hExp ω (canonJ ω (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)) ⟨i.1 + 1, by omega⟩ =
          stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩ := fun ω J => by
      dsimp only [canonJ]
      have hex : ∃ J' : NodeTuple hExp, stageTime (fun ω' => tVal ω'.2.1) hExp ω J' ⟨i.1 + 1, by omega⟩ =
          stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩ := ⟨J, rfl⟩
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    let tIdxOf (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) (t : ℝ) : Fin N_T :=
      tIdxNext ω (canonJ ω t)
    let lawNextOf (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) (t : ℝ) : Fin d × Bool → ℝ :=
      extLaw i.succ (ω, canonJ ω t)
    have htIdxOf_eq : ∀ ω J, tIdxOf ω (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩) = tIdxNext ω J :=
      fun ω J => htIdxNext_indep ω _ J (hcanon_st ω J)
    have hlawNextOf_eq : ∀ ω J, lawNextOf ω (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩) = extLaw i.succ (ω, J) :=
      fun ω J => hlaw_next_indep ω _ J (hcanon_st ω J)
    -- Step 1: Show every visited `(priorPrefixOf x.1.1 i, node x.1.1 (tIdxNext x.1 x.2) r)` has POSITIVE MASS when `0 < F_ext.p x`!
    have hnode_pos_mass : ∀ x, 0 < F_ext.p x → ∀ r : Fin 3,
        0 < ∑ y ∈ Finset.univ.filter (fun y : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
            priorPrefixOf y.1.1 i = priorPrefixOf x.1.1 i ∧ y.2 i = node x.1.1 (tIdxNext x.1 x.2) r),
          ρ y.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp y.1 y.2 := by
      intro x hxpos r
      -- Apply `hatChainProb_factor3_nearest` to the indicator `g ω t s := 1` on `{(x.1, stageTime x (i+1), node x.1 (tIdxNext x) r)}`!
      let s0 := node x.1.1 (tIdxNext x.1 x.2) r
      let t0 := stageTime (fun ω' => tVal ω'.2.1) hExp x.1 x.2 ⟨i.1 + 1, by omega⟩
      have hρ_pos : 0 < ρ x.1 := by
        by_contra hle; push Not at hle
        have h0 : ρ x.1 = 0 := le_antisymm hle (hρ.1 x.1)
        have : F_ext.p x = 0 := by dsimp only [F_ext, extHatFiltration]; rw [h0, zero_mul]
        linarith only [hxpos, this]
      have hnear_all : ∀ ω J, 0 < ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J →
          hExp i = 0 ∨ circDist (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)
            (dyadicNode (hExp i) (node ω.1 (tIdxOf ω (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)) r)) ≤
            (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ)) := fun ω J hpos => by
        have hρω : 0 < ρ ω := by
          by_contra hle; push Not at hle
          have h0 : ρ ω = 0 := le_antisymm hle (hρ.1 ω)
          rw [h0, zero_mul] at hpos; linarith
        rw [htIdxOf_eq ω J, ← htIdxNext_val ω J]
        exact (hdec ω hρω (tIdxNext ω J)).1 r
      let gInd : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ → Fin (2 ^ hExp i) → ℝ :=
        fun ω t s => if priorPrefixOf ω.1 i = priorPrefixOf x.1.1 i ∧ s = s0 ∧ ω = x.1 ∧ t = t0 then 1 else 0
      have hf3 := hatChainProb_factor3_nearest hρ (fun ω' => tVal ω'.2.1) hExp i
        (fun ω t => node ω.1 (tIdxOf ω t) r) hnear_all gInd (fun _ _ _ => by dsimp only [gInd]; split_ifs <;> norm_num)
      have hLHS_pos : 0 < ∑ y : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp,
          ρ y.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp y.1 y.2 *
          gInd y.1 (stageTime (fun ω' => tVal ω'.2.1) hExp y.1 y.2 ⟨i.1 + 1, by omega⟩)
            (node y.1.1 (tIdxOf y.1 (stageTime (fun ω' => tVal ω'.2.1) hExp y.1 y.2 ⟨i.1 + 1, by omega⟩)) r) := by
        have hsingle := Finset.single_le_sum
          (f := fun y : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
            ρ y.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp y.1 y.2 *
              gInd y.1 (stageTime (fun ω' => tVal ω'.2.1) hExp y.1 y.2 ⟨i.1 + 1, by omega⟩)
                (node y.1.1 (tIdxOf y.1 (stageTime (fun ω' => tVal ω'.2.1) hExp y.1 y.2 ⟨i.1 + 1, by omega⟩)) r))
          (fun y _ => mul_nonneg (mul_nonneg (hρ.1 y.1) (hatChainProb_nonneg ..)) (by dsimp only [gInd]; split_ifs <;> norm_num))
          (Finset.mem_univ x)
        have hxval : gInd x.1 t0 (node x.1.1 (tIdxOf x.1 t0) r) = 1 := by
          dsimp only [gInd, s0, t0]; rw [htIdxOf_eq x.1 x.2]; simp
        have hterm_pos : 0 < ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 *
            gInd x.1 t0 (node x.1.1 (tIdxOf x.1 t0) r) := by
          rw [hxval, mul_one]; exact hxpos
        exact lt_of_lt_of_le hterm_pos hsingle
      have hRHS_le : ∑ y : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp,
          ρ y.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp y.1 y.2 *
          gInd y.1 (stageTime (fun ω' => tVal ω'.2.1) hExp y.1 y.2 ⟨i.1 + 1, by omega⟩) (y.2 i) ≤
          ∑ y ∈ Finset.univ.filter (fun y : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
              priorPrefixOf y.1.1 i = priorPrefixOf x.1.1 i ∧ y.2 i = s0),
            ρ y.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp y.1 y.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y _ => ?_
        dsimp only [gInd]
        by_cases hc : priorPrefixOf y.1.1 i = priorPrefixOf x.1.1 i ∧ y.2 i = s0
        · rw [ite_eq_left hc]
          split_ifs
          · linarith
          · rw [mul_zero]; exact mul_nonneg (hρ.1 y.1) (hatChainProb_nonneg ..)
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
      linarith only [hLHS_pos, hf3, hRHS_le]
    -- Step 2: Pointwise bound at every positive-mass `x`!
    have hpt : ∀ x, 0 < F_ext.p x →
        dotProduct (lawMean (extLaw i.succ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) ≤
        (∑ r : Fin 3,
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)))))) +
        (4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))) *
          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) +
        (9 * (q : ℝ) ^ (600000 : ℕ)) * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x))) := by
      intro x hxpos
      have hρ_pos : 0 < ρ x.1 := by
        by_contra hle; push Not at hle
        have h0 : ρ x.1 = 0 := le_antisymm hle (hρ.1 x.1)
        have : F_ext.p x = 0 := by dsimp only [F_ext, extHatFiltration]; rw [h0, zero_mul]
        linarith only [hxpos, this]
      set τ := tIdxNext x.1 x.2
      obtain ⟨_, hterm_bd, hα_bd, hblk_eq, hrep_bd⟩ := hdec x.1 hρ_pos τ
      exact prior_dual_coarse_pt hd hq E hKH hPosDef hb_lo hb1 S hS_norm v hvH hv_norm coord hS_mod hX
        data hk_le i hri_pos (eGrp i) (heGrp i) hA1
        (extLaw i.castSucc x) (extLaw i.succ x) (hlaw_prob i.castSucc x) (hlaw_prob i.succ x)
        (fun r => nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 τ r))
        (etaExact x.1.1 τ) (heta_supp x.1.1 τ) (heta_norm x.1.1 τ)
        (term x.1.1 τ) (α x.1.1 τ) hterm_bd hα_bd hblk_eq
        (fun r => hrep_bd r (hnode_pos_mass x hxpos r) (hlaw_prob i.succ x))
    -- Step 3: Sum `hpt` over `x`, apply `hatChainProb_factor3_nearest` to each `r : Fin 3`, and collect constants!
    have hsum_pt : ∑ x, F_ext.p x *
        dotProduct (lawMean (extLaw i.succ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) ≤
        (∑ r : Fin 3, ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)))))) +
        (4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))) *
          (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) +
        (9 * (q : ℝ) ^ (600000 : ℕ)) *
          (∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
            dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
            dualNormK E Ksub (lawMean (extLaw i.succ x)))) := by
      have h1 : ∑ x, F_ext.p x *
          dotProduct (lawMean (extLaw i.succ x))
            (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) ≤
          ∑ x, F_ext.p x *
            ((∑ r : Fin 3,
              (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                  costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
                ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
                  (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
                   dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)))))) +
            (4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) +
            (9 * (q : ℝ) ^ (600000 : ℕ)) * (b' i.castSucc x + b' i.succ x +
              dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
              dualNormK E Ksub (lawMean (extLaw i.succ x)))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hpx : F_ext.p x = 0
        · rw [hpx, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hpt x (lt_of_le_of_ne (F_ext.hp_nn x) (Ne.symm hpx))) (F_ext.hp_nn x)
      refine h1.trans_eq ?_
      symm
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      generalize (q : ℝ) ^ (600000 : ℕ) = Q6; ring
    -- Apply `hatChainProb_factor3_nearest` to each `r : Fin 3`!
    have hf3_r : ∀ r : Fin 3,
        ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))))) ≤
        3 * ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (b' i.castSucc x + dualNormK E Ksub (lawMean (extLaw i.castSucc x)))) := fun r => by
      let gCost : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ → Fin (2 ^ hExp i) → ℝ :=
        fun ω t s =>
          ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf ω.1 i) s) (lawNextOf ω t) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf ω.1 i) s)) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf ω.1 i) s)))
      have hg_nn : ∀ ω t s, 0 ≤ gCost ω t s := fun ω t s => by
        have h1 := costCb_nonneg hd Ehat hb0 hLH
          (isProbVec_prescNodeLaw hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => hμFam ω'.2.2) hν₀ i (priorPrefixOf ω.1 i) s)
          (hlaw_prob i.succ (ω, canonJ ω t))
        have h2 := priorProjNorm_nonneg E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf ω.1 i) s))
        have h3 := dualNormK_nonneg hPosDef (lawMean (nodeLaw (priorPrefixOf ω.1 i) s))
        have hm1 : 0 ≤ ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
            costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf ω.1 i) s) (lawNextOf ω t) :=
          mul_nonneg (by positivity) h1
        have hm2 : 0 ≤ ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
            (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf ω.1 i) s)) +
             dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf ω.1 i) s))) :=
          mul_nonneg (by positivity) (add_nonneg h2 h3)
        exact add_nonneg hm1 hm2
      have hnear_all : ∀ ω J, 0 < ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J →
          hExp i = 0 ∨ circDist (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)
            (dyadicNode (hExp i) (node ω.1 (tIdxOf ω (stageTime (fun ω' => tVal ω'.2.1) hExp ω J ⟨i.1 + 1, by omega⟩)) r)) ≤
            (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ)) := fun ω J hpos => by
        have hρω : 0 < ρ ω := by
          by_contra hle; push Not at hle
          have h0 : ρ ω = 0 := le_antisymm hle (hρ.1 ω)
          rw [h0, zero_mul] at hpos; linarith
        rw [htIdxOf_eq ω J, ← htIdxNext_val ω J]
        exact (hdec ω hρω (tIdxNext ω J)).1 r
      have hf3 := hatChainProb_factor3_nearest hρ (fun ω' => tVal ω'.2.1) hExp i
        (fun ω t => node ω.1 (tIdxOf ω t) r) hnear_all gCost hg_nn
      have hL_eq : ∑ x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))))) =
          ∑ x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp,
            ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 *
            gCost x.1 (stageTime (fun ω' => tVal ω'.2.1) hExp x.1 x.2 ⟨i.1 + 1, by omega⟩)
              (node x.1.1 (tIdxOf x.1 (stageTime (fun ω' => tVal ω'.2.1) hExp x.1 x.2 ⟨i.1 + 1, by omega⟩)) r) :=
        Finset.sum_congr rfl fun x _ => by dsimp only [F_ext, extHatFiltration, gCost]; rw [htIdxOf_eq x.1 x.2, hlawNextOf_eq x.1 x.2]
      have hR_eq : ∑ x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp,
            ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 *
            gCost x.1 (stageTime (fun ω' => tVal ω'.2.1) hExp x.1 x.2 ⟨i.1 + 1, by omega⟩) (x.2 i) =
          ∑ x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp, F_ext.p x *
            (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) +
              ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
                (b' i.castSucc x + dualNormK E Ksub (lawMean (extLaw i.castSucc x)))) :=
        Finset.sum_congr rfl fun x _ => by
          dsimp only [F_ext, extHatFiltration, gCost, b', extLaw, nodeLaw]
          simp only [Fin.val_castSucc]
          rw [hlawNextOf_eq x.1 x.2, dite_eq_left i.2]
      rw [hL_eq, ← hR_eq]; exact hf3
    have hsum3 : ∑ r : Fin 3, ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r)) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (priorProjNorm E S Ymat data.blockOf i.1 (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))) +
               dualNormK E Ksub (lawMean (nodeLaw (priorPrefixOf x.1.1 i) (node x.1.1 (tIdxNext x.1 x.2) r))))) ≤
        9 * ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
          (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) +
        9 * ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
          (∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
            dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
            dualNormK E Ksub (lawMean (extLaw i.succ x)))) := by
      have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hf3_r r
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ((3 : ℕ) : ℝ) = 3 by norm_num] at h1
      have hrew : (3 : ℝ) * (3 * ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) +
            ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
              (b' i.castSucc x + dualNormK E Ksub (lawMean (extLaw i.castSucc x))))) =
          9 * ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
            (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) +
          9 * ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) *
            (∑ x, F_ext.p x * (b' i.castSucc x + dualNormK E Ksub (lawMean (extLaw i.castSucc x)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        generalize (q : ℝ) ^ (600000 : ℕ) = Q6; generalize (q : ℝ) ^ (200000 : ℕ) = Q2; ring
      rw [hrew] at h1
      have hmono : ∑ x, F_ext.p x * (b' i.castSucc x + dualNormK E Ksub (lawMean (extLaw i.castSucc x))) ≤
          ∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
            dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
            dualNormK E Ksub (lawMean (extLaw i.succ x))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by have := priorProjNorm_nonneg E S Ymat data.blockOf (i.1 + 1) (lawMean (extLaw i.succ x))
              have := dualNormK_nonneg hPosDef (lawMean (extLaw i.succ x))
              dsimp only [b']; simp only [Fin.val_castSucc, Fin.val_succ]; linarith) (F_ext.hp_nn x)
      exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity)))
    -- Final constant absorption:
    have hcb_nn : 0 ≤ ∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd Ehat hb0 hLH (hlaw_prob _ x) (hlaw_prob _ x))
    have hproj_nn : 0 ≤ ∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
        dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
        dualNormK E Ksub (lawMean (extLaw i.succ x))) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x)
        (add_nonneg (add_nonneg (add_nonneg (priorProjNorm_nonneg ..) (priorProjNorm_nonneg ..))
          (dualNormK_nonneg hPosDef _)) (dualNormK_nonneg hPosDef _))
    have hC1 : 9 * ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) + 4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) ≤
        (10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ) := by
      have hnum : 9 * (10 : ℝ) ^ (55 : ℕ) * A_star + 4 * (10 : ℝ) ^ (31 : ℕ) ≤ (10 : ℝ) ^ (57 : ℕ) * A_star := by
        nlinarith only [hA1]
      have hrew : 9 * ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) + 4 * ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) =
          (9 * (10 : ℝ) ^ (55 : ℕ) * A_star + 4 * (10 : ℝ) ^ (31 : ℕ)) / Real.sqrt (d : ℝ) := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    have hC2 : 9 * ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) + 9 * (q : ℝ) ^ (600000 : ℕ) ≤
        (q : ℝ) ^ (610000 : ℕ) := by
      have hp1 : (q : ℝ) ^ (200000 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      calc 9 * ((q : ℝ) ^ (600000 : ℕ) + (q : ℝ) ^ (200000 : ℕ)) + 9 * (q : ℝ) ^ (600000 : ℕ)
          ≤ 27 * (q : ℝ) ^ (600000 : ℕ) := by linarith only [hp1]
        _ ≤ (q : ℝ) * (q : ℝ) ^ (600000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (600001 : ℕ) := by rw [show (600001 : ℕ) = 600000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 600000).symm
        _ ≤ (q : ℝ) ^ (610000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hm1 := mul_le_mul_of_nonneg_right hC1 hcb_nn
    have hm2 := mul_le_mul_of_nonneg_right hC2 hproj_nn
    rw [add_mul] at hm1 hm2
    have hgoal_eq : ∑ x, F_ext.p x * dotProduct (lawMean (extLaw ⟨i.1 + 1, by omega⟩ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) =
        ∑ x, F_ext.p x * dotProduct (lawMean (extLaw i.succ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact x.1.1 (tIdxNext x.1 x.2))))) := rfl
    rw [hgoal_eq]
    linarith only [hsum_pt, hsum3, hm1, hm2]

/-! ### Part 3D: Delayed Jumps (`prior_dual_delayed_jumps`) and Full Single-List Dual Bound (`prior_single_list_dual_bound`) -/

/-- Stopping-time construction and 2-coloring for `prior_dual_delayed_jumps`. -/
private lemma prior_delayed_stopping_times {q nList K N_T M_net M_fam : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    {X : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ)) X)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r)
    (hsep_valid : ∀ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam), 0 < ρ ω →
      ∀ i : Fin data.m,
        let idx := (ω.1 i).1
        (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
          G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
        (∀ r : Fin data.m, r.1 < i.1 → ∀ u u',
          (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - G ((ω.1 r).1 u')|) ∧
        (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|)) :
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    ∃ (σSafe : Fin data.m → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin (data.m + 1))
      (col : Fin data.m → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Bool),
      (∀ i x, i.1 < (σSafe i x).1) ∧
      (∀ i, IsStoppingTime F_ext (σSafe i)) ∧
      (∀ x (j : Fin data.m), (Finset.univ.filter fun i : Fin data.m => i.1 < j.1 ∧ j.1 < (σSafe i x).1).card ≤ 1) ∧
      (∀ i : Fin data.m, IsAdapted F_ext ⟨i.1, by omega⟩ (col i)) ∧
      (∀ (c : Bool) x (i₁ i₂ : Fin data.m), col i₁ x = c → col i₂ x = c → i₁.1 < i₂.1 → (σSafe i₁ x).1 ≤ i₂.1) ∧
      (∀ i x, 0 < ρ x.1 → ∀ (hj : (σSafe i x).1 < data.m) (u : Fin (data.grpCard i)),
        (2 : ℝ) ^ (-(hExp ⟨(σSafe i x).1, hj⟩ : ℤ)) <
          circDist (dyadicNode (hExp ⟨(σSafe i x).1, hj⟩) (x.2 ⟨(σSafe i x).1, hj⟩)) (G ((x.1.1 i).1 u))) := by
  classical
  intro F_ext
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hnPre_mono : ∀ a b : Fin data.m, a.1 ≤ b.1 → (data.nPre a : ℝ) ≤ (data.nPre b : ℝ) := by
    intro a b hab
    have hstep : ∀ (g : ℕ) (b' : Fin data.m), b'.1 = a.1 + g → (data.nPre a : ℝ) ≤ (data.nPre b' : ℝ) := by
      intro g
      induction g with
      | zero => intro b' hb'; have : b' = a := Fin.ext (by omega); rw [this]
      | succ g ih =>
        intro b' hb'
        have hb_prev : b'.1 - 1 < data.m := by have := b'.2; omega
        have h1 := ih ⟨b'.1 - 1, hb_prev⟩ (by show b'.1 - 1 = a.1 + g; omega)
        have h2 := hsep_nPre ⟨b'.1 - 1, hb_prev⟩ (by show b'.1 - 1 + 1 < data.m; have := b'.2; omega)
        have hEq : (⟨b'.1 - 1 + 1, by show b'.1 - 1 + 1 < data.m; have := b'.2; omega⟩ : Fin data.m) = b' :=
          Fin.ext (by show b'.1 - 1 + 1 = b'.1; omega)
        rw [hEq] at h2
        have hq_le1 : (q : ℝ) ^ (-10000000000 : ℤ) ≤ 1 := by
          rw [show (-10000000000 : ℤ) = -((10000000000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1))
        exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right hq_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _)))
    exact hstep (b.1 - a.1) b (by omega)
  have hh_ratio : ∀ (i j : Fin data.m), i.1 < j.1 →
      (2 : ℝ) ^ (-(hExp j : ℤ)) ≤ (q : ℝ) ^ (-8000000000 : ℤ) / (data.nPre i : ℝ) := by
    intro i j hij
    have hn_sep : (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre j : ℝ) := by
      have h1 := hsep_nPre i (by have := j.2; omega)
      have h2 := hnPre_mono ⟨i.1 + 1, by have := j.2; omega⟩ j (by show i.1 + 1 ≤ j.1; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hup := priorMeshExp_upper_uncond hq1 (data.nPre_pos j)
    rw [← hhExp j] at hup
    have hni_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
    have hnj_pos : (0 : ℝ) < (data.nPre j : ℝ) := by exact_mod_cast data.nPre_pos j
    have h1 : (data.nPre i : ℝ) * (2 : ℝ) ^ (-(hExp j : ℤ)) ≤
        ((q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre j : ℝ)) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre j : ℝ)) :=
      mul_le_mul hn_sep hup (by positivity) (by positivity)
    have hsimp : ((q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre j : ℝ)) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre j : ℝ)) =
        2 * (q : ℝ) ^ (-9000000000 : ℤ) := by
      have hmul : (q : ℝ) ^ (-10000000000 : ℤ) * (q : ℝ) ^ (1000000000 : ℕ) = (q : ℝ) ^ (-9000000000 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
      have hcancel : (data.nPre j : ℝ) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre j : ℝ)) = 2 * (q : ℝ) ^ (1000000000 : ℕ) :=
        mul_div_cancel₀ _ hnj_pos.ne'
      calc _ = (q : ℝ) ^ (-10000000000 : ℤ) * ((data.nPre j : ℝ) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre j : ℝ))) := by
            generalize (q : ℝ) ^ (-10000000000 : ℤ) = Qm; generalize (q : ℝ) ^ (1000000000 : ℕ) = Qp; ring
        _ = (q : ℝ) ^ (-10000000000 : ℤ) * (2 * (q : ℝ) ^ (1000000000 : ℕ)) := by rw [hcancel]
        _ = 2 * ((q : ℝ) ^ (-10000000000 : ℤ) * (q : ℝ) ^ (1000000000 : ℕ)) := by
            generalize (q : ℝ) ^ (-10000000000 : ℤ) = Qm; generalize (q : ℝ) ^ (1000000000 : ℕ) = Qp; ring
        _ = 2 * (q : ℝ) ^ (-9000000000 : ℤ) := by rw [hmul]
    have h2 : 2 * (q : ℝ) ^ (-9000000000 : ℤ) ≤ (q : ℝ) ^ (-8000000000 : ℤ) := by
      have hq_ge : (2 : ℝ) ≤ (q : ℝ) ^ (1000000000 : ℕ) :=
        (by linarith only [hq_ge100] : (2 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
          (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
      have hm := mul_le_mul_of_nonneg_right hq_ge (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-9000000000 : ℤ))
      have hrew : (q : ℝ) ^ (1000000000 : ℕ) * (q : ℝ) ^ (-9000000000 : ℤ) = (q : ℝ) ^ (-8000000000 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
      linarith only [hm, hrew]
    rw [le_div_iff₀' hni_pos]
    linarith only [h1, hsimp, h2]
  let sepOK (j : Fin data.m) (x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) : Prop :=
    ∀ r : Fin data.m, r.1 < j.1 →
      (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre r : ℝ) ≤ G ((x.1.1 r).1 u) ∧
        G ((x.1.1 r).1 u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre r : ℝ)) ∧
      (∀ r' : Fin data.m, r'.1 < r.1 → ∀ u u',
        (q : ℝ) ^ (-6000 : ℤ) / (data.nPre r : ℝ) ≤ |G ((x.1.1 r).1 u) - G ((x.1.1 r').1 u')|) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre r : ℝ) ≤ |G ((x.1.1 r).1 u₁) - G ((x.1.1 r).1 u₂)|)
  let σSafe : Fin data.m → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin (data.m + 1) :=
    fun i x =>
      let cand := Finset.univ.filter fun j : Fin data.m =>
        i.1 < j.1 ∧ (¬ sepOK j x ∨ ∀ u : Fin (data.grpCard i),
          (2 : ℝ) ^ (-(hExp j : ℤ)) < circDist (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 i).1 u)))
      if h : cand.Nonempty then (cand.min' h).castSucc else Fin.last data.m
  have hσS_gt : ∀ i x, i.1 < (σSafe i x).1 := fun i x => by
    dsimp only [σSafe]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
    · simp only [Fin.val_last]; exact i.2
  have hσS_nomark : ∀ i x, 0 < ρ x.1 → ∀ (hj : (σSafe i x).1 < data.m) (u : Fin (data.grpCard i)),
      (2 : ℝ) ^ (-(hExp ⟨(σSafe i x).1, hj⟩ : ℤ)) <
        circDist (dyadicNode (hExp ⟨(σSafe i x).1, hj⟩) (x.2 ⟨(σSafe i x).1, hj⟩)) (G ((x.1.1 i).1 u)) := by
    intro i x hpos hj u
    let jStop : Fin data.m := ⟨(σSafe i x).1, hj⟩
    have hok : sepOK jStop x := fun r _ => hsep_valid x.1 hpos r
    have hEq : σSafe i x = jStop.castSucc := Fin.ext rfl
    dsimp only [σSafe] at hEq
    split_ifs at hEq with hne
    · have hmin_eq : Finset.min' _ hne = jStop := Fin.ext (by simpa only [Fin.val_castSucc] using congrArg Fin.val hEq)
      have hmem := Finset.min'_mem _ hne
      rw [hmin_eq] at hmem
      rcases (Finset.mem_filter.mp hmem).2.2 with hbad | hgt
      · exact absurd hok hbad
      · exact hgt u
    · exfalso; have : data.m = jStop.1 := congrArg Fin.val hEq; omega
  have hσS_stop : ∀ i, IsStoppingTime F_ext (σSafe i) := by
    intro i t x₁ x₂ hmem
    by_cases ht : t.1 < data.m
    · obtain ⟨hP, hJ⟩ := mem_extHatFiltration_atom_lt ht hmem
      have hrep_eq : ∀ r : Fin data.m, r.1 < t.1 → x₂.1.1 r = x₁.1.1 r := fun r hr => congrFun hP ⟨r.1, hr⟩
      have hsep_iff : ∀ j : Fin data.m, j.1 ≤ t.1 → (sepOK j x₁ ↔ sepOK j x₂) := fun j hj => by
        dsimp only [sepOK]
        constructor <;> intro h r hr
        · rw [hrep_eq r (lt_of_lt_of_le hr hj)]
          refine ⟨(h r hr).1, fun r' hr' => ?_, (h r hr).2.2⟩
          rw [hrep_eq r' (lt_of_lt_of_le (hr'.trans hr) hj)]; exact (h r hr).2.1 r' hr'
        · have h1 := h r hr
          rw [hrep_eq r (lt_of_lt_of_le hr hj)] at h1
          refine ⟨h1.1, fun r' hr' => ?_, h1.2.2⟩
          have h2 := h1.2.1 r' hr'
          rwa [hrep_eq r' (lt_of_lt_of_le (hr'.trans hr) hj)] at h2
      have hdir : ∀ xA xB,
          (i.1 < t.1 → (xB.1.1 i).1 = (xA.1.1 i).1) →
          (∀ j : Fin data.m, j.1 ≤ t.1 → (sepOK j xA ↔ sepOK j xB)) →
          (∀ j : Fin data.m, j.1 ≤ t.1 → xB.2 j = xA.2 j) →
          σSafe i xA = t → σSafe i xB = t := fun xA xB hidx hsep hJeq hA => by
        have hilt : i.1 < t.1 := by rw [← hA]; exact hσS_gt i xA
        have hidx' := hidx hilt
        dsimp only [σSafe] at hA ⊢
        split_ifs at hA with hneA
        · have hminA : (Finset.min' _ hneA).1 = t.1 := congrArg Fin.val hA
          set j0 := Finset.min' _ hneA
          have hj0_memA := Finset.min'_mem _ hneA
          have hj0_memB : j0 ∈ Finset.univ.filter (fun j : Fin data.m =>
              i.1 < j.1 ∧ (¬ sepOK j xB ∨ ∀ u, (2 : ℝ) ^ (-(hExp j : ℤ)) < circDist (dyadicNode (hExp j) (xB.2 j)) (G ((xB.1.1 i).1 u)))) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj0_memA).2.1, ?_⟩
            rw [← hsep j0 hminA.le, hJeq j0 hminA.le, hidx']; exact (Finset.mem_filter.mp hj0_memA).2.2
          have hneB : (Finset.univ.filter fun j : Fin data.m =>
              i.1 < j.1 ∧ (¬ sepOK j xB ∨ ∀ u, (2 : ℝ) ^ (-(hExp j : ℤ)) < circDist (dyadicNode (hExp j) (xB.2 j)) (G ((xB.1.1 i).1 u)))).Nonempty := ⟨j0, hj0_memB⟩
          rw [dite_eq_left hneB]
          refine Fin.ext (le_antisymm ?_ ?_)
          · exact Nat.le_trans (Finset.min'_le _ j0 hj0_memB) hminA.le
          · set j1 := Finset.min' _ hneB
            have hj1_le : j1.1 ≤ t.1 := Nat.le_trans (Finset.min'_le _ j0 hj0_memB) hminA.le
            have hj1_memB := Finset.min'_mem _ hneB
            have hj1_memA : j1 ∈ Finset.univ.filter (fun j : Fin data.m =>
                i.1 < j.1 ∧ (¬ sepOK j xA ∨ ∀ u, (2 : ℝ) ^ (-(hExp j : ℤ)) < circDist (dyadicNode (hExp j) (xA.2 j)) (G ((xA.1.1 i).1 u)))) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj1_memB).2.1, ?_⟩
              rw [hsep j1 hj1_le, ← hJeq j1 hj1_le, ← hidx']; exact (Finset.mem_filter.mp hj1_memB).2.2
            rw [← hminA]; exact Finset.min'_le _ j1 hj1_memA
        · exfalso; have : t.1 = data.m := by rw [← hA]; simp
          omega
      exact ⟨hdir x₁ x₂ (fun hilt => congrArg Prod.fst (hrep_eq i hilt)) hsep_iff (fun j hj => hJ ⟨j.1, by omega⟩),
        hdir x₂ x₁ (fun hilt => (congrArg Prod.fst (hrep_eq i hilt)).symm) (fun j hj => (hsep_iff j hj).symm)
          (fun j hj => (hJ ⟨j.1, by omega⟩).symm)⟩
    · dsimp only [F_ext, extHatFiltration] at hmem; rw [dite_eq_right ht, Finset.mem_singleton] at hmem
      rw [hmem]
  have hopen_le1 : ∀ x (j : Fin data.m),
      (Finset.univ.filter fun i : Fin data.m => i.1 < j.1 ∧ j.1 < (σSafe i x).1).card ≤ 1 := by
    intro x j
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    by_contra hne
    obtain ⟨h1_lt, h1_open⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨h2_lt, h2_open⟩ := (Finset.mem_filter.mp hi₂).2
    have hnot_cand : ∀ i : Fin data.m, i.1 < j.1 → j.1 < (σSafe i x).1 →
        sepOK j x ∧ ∃ u : Fin (data.grpCard i),
          circDist (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 i).1 u)) ≤ (2 : ℝ) ^ (-(hExp j : ℤ)) := fun i hilt hopen => by
      have hnot : ¬ (¬ sepOK j x ∨ ∀ u : Fin (data.grpCard i),
          (2 : ℝ) ^ (-(hExp j : ℤ)) < circDist (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 i).1 u))) := by
        intro hc
        have hj_mem : j ∈ Finset.univ.filter (fun j' : Fin data.m =>
            i.1 < j'.1 ∧ (¬ sepOK j' x ∨ ∀ u, (2 : ℝ) ^ (-(hExp j' : ℤ)) < circDist (dyadicNode (hExp j') (x.2 j')) (G ((x.1.1 i).1 u)))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hc⟩
        have hle : (σSafe i x).1 ≤ j.1 := by
          dsimp only [σSafe]; rw [dite_eq_left ⟨j, hj_mem⟩]; exact Finset.min'_le _ j hj_mem
        omega
      push Not at hnot; exact hnot
    obtain ⟨hsep, u₁, hu₁⟩ := hnot_cand i₁ h1_lt h1_open
    obtain ⟨_, u₂, hu₂⟩ := hnot_cand i₂ h2_lt h2_open
    have hcontra : ∀ (a b : Fin data.m) (ha : a.1 < j.1) (hb : b.1 < j.1) (hab : a.1 < b.1)
        (ua : Fin (data.grpCard a)) (ub : Fin (data.grpCard b)),
        circDist (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 a).1 ua)) ≤ (2 : ℝ) ^ (-(hExp j : ℤ)) →
        circDist (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 b).1 ub)) ≤ (2 : ℝ) ^ (-(hExp j : ℤ)) → False := by
      intro a b ha hb hab ua ub hua hub
      have htri : circDist (G ((x.1.1 b).1 ub)) (G ((x.1.1 a).1 ua)) ≤ 2 * (2 : ℝ) ^ (-(hExp j : ℤ)) := by
        have h1 := circDist_triangle (G ((x.1.1 b).1 ub)) (dyadicNode (hExp j) (x.2 j)) (G ((x.1.1 a).1 ua))
        rw [circDist_symm (G ((x.1.1 b).1 ub)) (dyadicNode (hExp j) (x.2 j))] at h1
        linarith only [h1, hua, hub]
      have hsep_b := hsep b hb
      have hsep_a := hsep a ha
      have hnb_pos : (0 : ℝ) < (data.nPre b : ℝ) := by exact_mod_cast data.nPre_pos b
      have hna_pos : (0 : ℝ) < (data.nPre a : ℝ) := by exact_mod_cast data.nPre_pos a
      have hna_le_nb : (data.nPre a : ℝ) ≤ (data.nPre b : ℝ) := hnPre_mono a b hab.le
      have hδ_le : (q : ℝ) ^ (-6000 : ℤ) / (data.nPre b : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre a : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hna_pos hna_le_nb
      have hcd_lb := circDist_ge_of_sep (by positivity : (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre b : ℝ))
        (hsep_b.1 ub).1 (hsep_b.1 ub).2 (hδ_le.trans (hsep_a.1 ua).1) ((hsep_a.1 ua).2.trans (by linarith only [hδ_le]))
        (hsep_b.2.1 a hab ub ua)
      have hhj := hh_ratio b j hb
      have hlt_pow : 2 * (q : ℝ) ^ (-8000000000 : ℤ) < (q : ℝ) ^ (-6000 : ℤ) := by
        have hq_gt2 : (2 : ℝ) < (q : ℝ) ^ (7999994000 : ℕ) :=
          lt_of_lt_of_le (by linarith only [hq_ge100] : (2 : ℝ) < (q : ℝ)) ((pow_one (q : ℝ)).symm.trans_le
            (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
        have hm := mul_lt_mul_of_pos_right hq_gt2 (by positivity : (0 : ℝ) < (q : ℝ) ^ (-8000000000 : ℤ))
        have hrew : (q : ℝ) ^ (7999994000 : ℕ) * (q : ℝ) ^ (-8000000000 : ℤ) = (q : ℝ) ^ (-6000 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
        linarith only [hm, hrew]
      have hlt_div : 2 * ((q : ℝ) ^ (-8000000000 : ℤ) / (data.nPre b : ℝ)) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre b : ℝ) := by
        rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hlt_pow hnb_pos
      linarith only [htri, hcd_lb, hhj, hlt_div]
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hcontra i₁ i₂ h1_lt h2_lt hlt u₁ u₂ hu₁ hu₂
    · exact hcontra i₂ i₁ h2_lt h1_lt hgt u₂ u₁ hu₂ hu₁
  obtain ⟨col, hcol_ad, hcol_disj⟩ := two_color_stopping_intervals le_rfl F_ext σSafe hσS_stop hσS_gt hopen_le1
  exact ⟨σSafe, col, hσS_gt, hσS_stop, hopen_le1, hcol_ad, hcol_disj, hσS_nomark⟩

/-- Lightweight pointwise arc-variation decomposition for `prior_delayed_jump_split_i`. -/
private lemma prior_delayed_jump_pointwise {q n_grp k N_T : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (nPre : ℕ) (hnPre_pos : 1 ≤ nPre)
    (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (gPts : Fin n_grp → ℝ) (Z_grp : Fin n_grp → Fin k → ℝ)
    (eta : Fin N_T → Fin k → ℝ)
    (hsep_end : ∀ u, (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ) ≤ gPts u ∧ gPts u ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ))
    (hsep_mut : ∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ) ≤ |gPts u₁ - gPts u₂|)
    (hη0 : eta τ_0 = 0) (hη1 : eta τ_1 = 0)
    (hlin : ∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
      l2Norm (fun a => (eta τb a - eta τa a) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin n_grp => tVal τa < gPts u ∧ gPts u ≤ tVal τb), Z_grp u a) ≤
        (nPre : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa))
    (τ_start τ_stop τ_end : Fin N_T)
    (h_start h_stop : ℝ)
    (hh_start : h_start ≤ (q : ℝ) ^ (-8000000000 : ℤ) / (nPre : ℝ))
    (hh_le : h_stop ≤ h_start)
    (hcd1 : circDist (tVal τ_start) (tVal τ_stop) ≤ h_start)
    (hcd2 : τ_stop = τ_end ∨
      (circDist (tVal τ_stop) (tVal τ_end) ≤ h_stop ∧ ∀ u, h_stop < circDist (tVal τ_stop) (gPts u)))
    (candSet : Finset (Fin k → ℝ))
    (h0_mem : (0 : Fin k → ℝ) ∈ candSet)
    (hZ_mem : ∀ (u : Fin n_grp) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → sgn • Z_grp u ∈ candSet)
    (pick : Fin k → ℝ)
    (hpick_min : ∀ w ∈ candSet, l2Norm ((eta τ_stop - eta τ_start) - pick) ≤ l2Norm ((eta τ_stop - eta τ_start) - w)) :
    l2Norm ((eta τ_end - eta τ_start) - pick) ≤ (q : ℝ) ^ (-100000000 : ℤ) := by
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hni_pos : (0 : ℝ) < (nPre : ℝ) := by exact_mod_cast hnPre_pos
  have hpts01 : ∀ u, 0 < gPts u ∧ gPts u < 1 := fun u =>
    ⟨lt_of_lt_of_le (by positivity) (hsep_end u).1,
     lt_of_le_of_lt (hsep_end u).2 (by linarith only [show (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ) by positivity])⟩
  have hsep_circ : ∀ u₁ u₂, u₁ ≠ u₂ →
      2 * circDist (tVal τ_start) (tVal τ_stop) < circDist (gPts u₁) (gPts u₂) := fun u₁ u₂ hne => by
    have hlb := circDist_ge_of_sep (by positivity : (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ))
      (hsep_end u₁).1 (hsep_end u₁).2 (hsep_end u₂).1 (hsep_end u₂).2 (hsep_mut u₁ u₂ hne)
    have hlt_pow : 2 * (q : ℝ) ^ (-8000000000 : ℤ) < (q : ℝ) ^ (-6000 : ℤ) := by
      have hq_gt2 : (2 : ℝ) < (q : ℝ) ^ (7999994000 : ℕ) :=
        lt_of_lt_of_le (by linarith only [hq_ge100] : (2 : ℝ) < (q : ℝ)) ((pow_one (q : ℝ)).symm.trans_le
          (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
      have hm := mul_lt_mul_of_pos_right hq_gt2 (by positivity : (0 : ℝ) < (q : ℝ) ^ (-8000000000 : ℤ))
      have hrew : (q : ℝ) ^ (7999994000 : ℕ) * (q : ℝ) ^ (-8000000000 : ℤ) = (q : ℝ) ^ (-6000 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
      linarith only [hm, hrew]
    have hlt_div : 2 * ((q : ℝ) ^ (-8000000000 : ℤ) / (nPre : ℝ)) < (q : ℝ) ^ (-6000 : ℤ) / (nPre : ℝ) := by
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hlt_pow hni_pos
    linarith only [hcd1, hh_start, hlb, hlt_div]
  have hd1_lt_half : circDist (tVal τ_start) (tVal τ_stop) < 1 / 2 := by
    have hni1 : (1 : ℝ) ≤ (nPre : ℝ) := by exact_mod_cast hnPre_pos
    have h1 : (q : ℝ) ^ (-8000000000 : ℤ) / (nPre : ℝ) ≤ (q : ℝ) ^ (-8000000000 : ℤ) :=
      div_le_self (by positivity) hni1
    have h2 : (q : ℝ) ^ (-8000000000 : ℤ) < 1 / 2 := by
      rw [show (-8000000000 : ℤ) = -((8000000000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      have hq2' : (2 : ℝ) < (q : ℝ) ^ (8000000000 : ℕ) :=
        lt_of_lt_of_le (by linarith only [hq_ge100] : (2 : ℝ) < (q : ℝ)) ((pow_one (q : ℝ)).symm.trans_le
          (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
      rw [one_div]; exact inv_strictAnti₀ (by norm_num) hq2'
    linarith only [hcd1, hh_start, h1, h2]
  have harc1 := (circular_arc_variation_from_linear tVal ht01 τ_0 τ_1 ht0 ht1
    gPts hpts01 Z_grp eta hη0 hη1 (by positivity) hlin τ_start τ_stop).2 ⟨hd1_lt_half, hsep_circ⟩
  have hlip_bd : (nPre : ℝ) * (q : ℝ) ^ (100010 : ℕ) * h_start ≤ (q : ℝ) ^ (-1000000000 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hh_start (by positivity : (0 : ℝ) ≤ (nPre : ℝ) * (q : ℝ) ^ (100010 : ℕ))
    have hcancel : (nPre : ℝ) * (q : ℝ) ^ (100010 : ℕ) * ((q : ℝ) ^ (-8000000000 : ℤ) / (nPre : ℝ)) =
        (q : ℝ) ^ (-7999899990 : ℤ) := by
      have hmul : (q : ℝ) ^ (100010 : ℕ) * (q : ℝ) ^ (-8000000000 : ℤ) = (q : ℝ) ^ (-7999899990 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
      calc _ = ((nPre : ℝ) * ((q : ℝ) ^ (-8000000000 : ℤ) / (nPre : ℝ))) * (q : ℝ) ^ (100010 : ℕ) := by
            generalize (q : ℝ) ^ (100010 : ℕ) = Qp; generalize (q : ℝ) ^ (-8000000000 : ℤ) = Qm; ring
        _ = (q : ℝ) ^ (-8000000000 : ℤ) * (q : ℝ) ^ (100010 : ℕ) := by rw [mul_div_cancel₀ _ hni_pos.ne']
        _ = (q : ℝ) ^ (100010 : ℕ) * (q : ℝ) ^ (-8000000000 : ℤ) := mul_comm _ _
        _ = (q : ℝ) ^ (-7999899990 : ℤ) := hmul
    have hpow : (q : ℝ) ^ (-7999899990 : ℤ) ≤ (q : ℝ) ^ (-1000000000 : ℤ) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [h1, hcancel, hpow]
  have hcont1 : l2Norm ((eta τ_stop - eta τ_start) - pick) ≤ (q : ℝ) ^ (-1000000000 : ℤ) := by
    rcases harc1 with h0 | ⟨u, sgn, hsgn, hju⟩
    · have hmin := hpick_min 0 h0_mem
      rw [sub_zero] at hmin
      exact hmin.trans (h0.trans ((mul_le_mul_of_nonneg_left hcd1 (by positivity)).trans hlip_bd))
    · have hmin := hpick_min (sgn • Z_grp u) (hZ_mem u sgn hsgn)
      exact hmin.trans (hju.trans ((mul_le_mul_of_nonneg_left hcd1 (by positivity)).trans hlip_bd))
  have hcont2 : l2Norm (eta τ_end - eta τ_stop) ≤ (q : ℝ) ^ (-1000000000 : ℤ) := by
    rcases hcd2 with rfl | ⟨hcd2_le, hno_mark⟩
    · rw [sub_self, show l2Norm (0 : Fin k → ℝ) = 0 by simp [l2Norm, l2NormSq]]; positivity
    · have harc2 := (circular_arc_variation_from_linear tVal ht01 τ_0 τ_1 ht0 ht1
        gPts hpts01 Z_grp eta hη0 hη1 (by positivity) hlin τ_stop τ_end).1
        (fun u => lt_of_le_of_lt hcd2_le (hno_mark u))
      exact harc2.trans ((mul_le_mul_of_nonneg_left (hcd2_le.trans hh_le) (by positivity)).trans hlip_bd)
  have hdecomp : (eta τ_end - eta τ_start) - pick =
      (eta τ_end - eta τ_stop) + ((eta τ_stop - eta τ_start) - pick) := by abel
  rw [hdecomp]
  have h2q : 2 * (q : ℝ) ^ (-1000000000 : ℤ) ≤ (q : ℝ) ^ (-100000000 : ℤ) := by
    have hq_ge : (2 : ℝ) ≤ (q : ℝ) ^ (900000000 : ℕ) :=
      (by linarith only [hq_ge100] : (2 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
        (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
    have hm := mul_le_mul_of_nonneg_right hq_ge (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-1000000000 : ℤ))
    have hrew : (q : ℝ) ^ (900000000 : ℕ) * (q : ℝ) ^ (-1000000000 : ℤ) = (q : ℝ) ^ (-100000000 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
    linarith only [hm, hrew]
  exact (l2Norm_add_le _ _).trans (by linarith only [hcont1, hcont2, h2q])

/-- Per-group jump/continuous decomposition for `prior_dual_delayed_jumps`. -/
private lemma prior_delayed_jump_split_i {q nList K N_T M_net M_fam : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    {X : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ)) X)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    (hExp_mono : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r)
    (tIdxAt : Fin (data.m + 1) → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T)
    (htIdxAt_val : ∀ k ω J, tVal (tIdxAt k ω J) = stageTime (fun ω' => tVal ω'.2.1) hExp ω J k)
    (htIdxAt_last : ∀ ω J, tIdxAt (Fin.last data.m) ω J = ω.2.1)
    (htIdxAt_ad : ∀ (k : Fin data.m) (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
      (J₁ J₂ : NodeTuple hExp), J₂ k = J₁ k → tIdxAt k.castSucc ω₂ J₂ = tIdxAt k.castSucc ω₁ J₁)
    (i : Fin data.m)
    (σ_i : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin (data.m + 1))
    (hσ_gt : ∀ x, i.1 < (σ_i x).1)
    (hσ_stop : IsStoppingTime (extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref) σ_i)
    (hσ_nomark : ∀ x, 0 < ρ x.1 → ∀ (hj : (σ_i x).1 < data.m) (u : Fin (data.grpCard i)),
      (2 : ℝ) ^ (-(hExp ⟨(σ_i x).1, hj⟩ : ℤ)) <
        circDist (dyadicNode (hExp ⟨(σ_i x).1, hj⟩) (x.2 ⟨(σ_i x).1, hj⟩)) (G ((x.1.1 i).1 u)))
    (etaExact_i : PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin data.k → ℝ)
    (heta_ad : ∀ (h₁ h₂ : PriorHist data.grpCard K N_T data.k M_net),
      (∀ r : Fin data.m, r.1 ≤ i.1 → h₂ r = h₁ r) → etaExact_i h₂ = etaExact_i h₁)
    (heta_valid : ∀ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam), 0 < ρ ω →
      let idx := (ω.1 i).1
      (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
        G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|) ∧
      etaExact_i ω.1 τ_0 = 0 ∧
      etaExact_i ω.1 τ_1 = 0 ∧
      (∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
        l2Norm (fun a => (etaExact_i ω.1 τb a - etaExact_i ω.1 τa a) -
          ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
            data.Z a (eGrp i u)) ≤
          (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa))) :
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    ∃ (jumpVec : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin data.k → ℝ),
      (∀ t x₁ x₂, σ_i x₁ = t → x₂ ∈ F_ext.atom t x₁ → jumpVec x₂ = jumpVec x₁) ∧
      (∀ x, 0 < F_ext.p x →
        (jumpVec x = 0 ∨ ∃ (u : Fin (data.grpCard i)) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) ∧
          jumpVec x = sgn • (fun a => data.Z a (eGrp i u))) ∧
        l2Norm ((etaExact_i x.1.1 x.1.2.1 - etaExact_i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)) - jumpVec x) ≤
          (q : ℝ) ^ (-100000000 : ℤ)) := by
  classical
  intro F_ext
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  by_cases hlast : i.1 + 1 = data.m
  · refine ⟨fun _ => 0, fun _ _ _ _ _ => rfl, fun x _ => ⟨Or.inl rfl, ?_⟩⟩
    have hEq : (⟨i.1 + 1, by omega⟩ : Fin (data.m + 1)) = Fin.last data.m := Fin.ext hlast
    rw [hEq, htIdxAt_last, sub_self, sub_zero, show l2Norm (0 : Fin data.k → ℝ) = 0 by simp [l2Norm, l2NormSq]]
    positivity
  · have hi_succ : i.1 + 1 < data.m := by omega
    let i1 : Fin data.m := ⟨i.1 + 1, hi_succ⟩
    have hEq_i1 : (⟨i.1 + 1, by omega⟩ : Fin (data.m + 1)) = i1.castSucc := Fin.ext rfl
    have hh1 : (2 : ℝ) ^ (-(hExp i1 : ℤ)) ≤ (q : ℝ) ^ (-8000000000 : ℤ) / (data.nPre i : ℝ) := by
      have hn_sep : (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre i1 : ℝ) := hsep_nPre i hi_succ
      have hup := priorMeshExp_upper_uncond hq1 (data.nPre_pos i1)
      rw [← hhExp i1] at hup
      have hni_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
      have hnj_pos : (0 : ℝ) < (data.nPre i1 : ℝ) := by exact_mod_cast data.nPre_pos i1
      have h1 : (data.nPre i : ℝ) * (2 : ℝ) ^ (-(hExp i1 : ℤ)) ≤
          ((q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre i1 : ℝ)) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre i1 : ℝ)) :=
        mul_le_mul hn_sep hup (by positivity) (by positivity)
      have hsimp : ((q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre i1 : ℝ)) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre i1 : ℝ)) =
          2 * (q : ℝ) ^ (-9000000000 : ℤ) := by
        have hmul : (q : ℝ) ^ (-10000000000 : ℤ) * (q : ℝ) ^ (1000000000 : ℕ) = (q : ℝ) ^ (-9000000000 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
        have hcancel : (data.nPre i1 : ℝ) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre i1 : ℝ)) = 2 * (q : ℝ) ^ (1000000000 : ℕ) :=
          mul_div_cancel₀ _ hnj_pos.ne'
        calc _ = (q : ℝ) ^ (-10000000000 : ℤ) * ((data.nPre i1 : ℝ) * (2 * (q : ℝ) ^ (1000000000 : ℕ) / (data.nPre i1 : ℝ))) := by
              generalize (q : ℝ) ^ (-10000000000 : ℤ) = Qm; generalize (q : ℝ) ^ (1000000000 : ℕ) = Qp; ring
          _ = (q : ℝ) ^ (-10000000000 : ℤ) * (2 * (q : ℝ) ^ (1000000000 : ℕ)) := by rw [hcancel]
          _ = 2 * ((q : ℝ) ^ (-10000000000 : ℤ) * (q : ℝ) ^ (1000000000 : ℕ)) := by
              generalize (q : ℝ) ^ (-10000000000 : ℤ) = Qm; generalize (q : ℝ) ^ (1000000000 : ℕ) = Qp; ring
          _ = 2 * (q : ℝ) ^ (-9000000000 : ℤ) := by rw [hmul]
      have h2 : 2 * (q : ℝ) ^ (-9000000000 : ℤ) ≤ (q : ℝ) ^ (-8000000000 : ℤ) := by
        have hq_ge : (2 : ℝ) ≤ (q : ℝ) ^ (1000000000 : ℕ) :=
          (by linarith only [hq_ge100] : (2 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
            (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
        have hm := mul_le_mul_of_nonneg_right hq_ge (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-9000000000 : ℤ))
        have hrew : (q : ℝ) ^ (1000000000 : ℕ) * (q : ℝ) ^ (-9000000000 : ℤ) = (q : ℝ) ^ (-8000000000 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
        linarith only [hm, hrew]
      rw [le_div_iff₀' hni_pos]
      linarith only [h1, hsimp, h2]
    let candSet : Finset (Fin data.k → ℝ) :=
      {0} ∪ (Finset.univ.image fun p : Fin (data.grpCard i) × Bool =>
        (if p.2 then (1 : ℝ) else -1) • (fun a => data.Z a (eGrp i p.1)))
    have hcand_ne : candSet.Nonempty := ⟨0, Finset.mem_union_left _ (Finset.mem_singleton_self 0)⟩
    let Δ₁ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin data.k → ℝ :=
      fun x => etaExact_i x.1.1 (tIdxAt (σ_i x) x.1 x.2) - etaExact_i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)
    have hΔ₁_ad : ∀ t x₁ x₂, σ_i x₁ = t → x₂ ∈ F_ext.atom t x₁ → Δ₁ x₂ = Δ₁ x₁ := fun t x₁ x₂ hσ1 hmem => by
      have hσ2 : σ_i x₂ = t := (hσ_stop t x₁ x₂ hmem).mp hσ1
      by_cases ht : t.1 < data.m
      · obtain ⟨hP, hJ⟩ := mem_extHatFiltration_atom_lt ht hmem
        have hi_lt_t : i.1 < t.1 := by rw [← hσ1]; exact hσ_gt x₁
        have heta_eq : etaExact_i x₂.1.1 = etaExact_i x₁.1.1 :=
          heta_ad x₁.1.1 x₂.1.1 fun r hr => congrFun hP ⟨r.1, lt_of_le_of_lt hr hi_lt_t⟩
        have ht1 : tIdxAt t x₂.1 x₂.2 = tIdxAt t x₁.1 x₁.2 :=
          htIdxAt_ad ⟨t.1, ht⟩ x₁.1 x₂.1 x₁.2 x₂.2 (hJ (Fin.last t.1))
        have ht2 : tIdxAt ⟨i.1 + 1, by omega⟩ x₂.1 x₂.2 = tIdxAt ⟨i.1 + 1, by omega⟩ x₁.1 x₁.2 :=
          htIdxAt_ad i1 x₁.1 x₂.1 x₁.2 x₂.2 (hJ ⟨i.1 + 1, by omega⟩)
        dsimp only [Δ₁]; rw [hσ1, hσ2, heta_eq, ht1, ht2]
      · dsimp only [F_ext, extHatFiltration] at hmem; rw [dite_eq_right ht, Finset.mem_singleton] at hmem
        rw [hmem]
    let pickMin (v_in : Fin data.k → ℝ) : Fin data.k → ℝ :=
      Classical.choose (Finset.exists_min_image candSet (fun w => l2Norm (v_in - w)) hcand_ne)
    have hpick_spec : ∀ v_in, pickMin v_in ∈ candSet ∧ ∀ w ∈ candSet, l2Norm (v_in - pickMin v_in) ≤ l2Norm (v_in - w) :=
      fun v_in => Classical.choose_spec (Finset.exists_min_image candSet (fun w => l2Norm (v_in - w)) hcand_ne)
    have hExp_le_fn : ∀ (b' : Fin data.m), i1.1 ≤ b'.1 → hExp i1 ≤ hExp b' := by
      have hstep : ∀ (g : ℕ) (b' : Fin data.m), b'.1 = i1.1 + g → hExp i1 ≤ hExp b' := by
        intro g
        induction g with
        | zero => intro b' hb'; have : b' = i1 := Fin.ext (by omega); rw [this]
        | succ g ihg =>
          intro b' hb'
          have hb_prev : b'.1 - 1 < data.m := by have := b'.2; omega
          have h1 := ihg ⟨b'.1 - 1, hb_prev⟩ (by show b'.1 - 1 = i1.1 + g; omega)
          have h2 := hExp_mono ⟨b'.1 - 1, hb_prev⟩ (by show b'.1 - 1 + 1 < data.m; have := b'.2; omega)
          have hEq : (⟨b'.1 - 1 + 1, by show b'.1 - 1 + 1 < data.m; have := b'.2; omega⟩ : Fin data.m) = b' :=
            Fin.ext (by show b'.1 - 1 + 1 = b'.1; omega)
          rw [hEq] at h2; exact h1.trans h2
      intro b' hb'; exact hstep (b'.1 - i1.1) b' (by omega)
    refine ⟨fun x => pickMin (Δ₁ x), fun t x₁ x₂ hσ1 hmem => by dsimp only; rw [hΔ₁_ad t x₁ x₂ hσ1 hmem], fun x hxpos => ?_⟩
    have hρ_pos : 0 < ρ x.1 := by
      by_contra hle; push Not at hle
      have h0 : ρ x.1 = 0 := le_antisymm hle (hρ.1 x.1)
      have : F_ext.p x = 0 := by dsimp only [F_ext, extHatFiltration]; rw [h0, zero_mul]
      linarith only [hxpos, this]
    have hchain_pos : 0 < hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 := by
      by_contra hle; push Not at hle
      have h0 : hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 = 0 := le_antisymm hle (hatChainProb_nonneg ..)
      have : F_ext.p x = 0 := by dsimp only [F_ext, extHatFiltration]; rw [h0, mul_zero]
      linarith only [hxpos, this]
    constructor
    · rcases Finset.mem_union.mp (hpick_spec (Δ₁ x)).1 with h0 | himg
      · exact Or.inl (Finset.mem_singleton.mp h0)
      · rcases Finset.mem_image.mp himg with ⟨⟨u, sg⟩, _, heq⟩
        refine Or.inr ⟨u, if sg then 1 else -1, by cases sg <;> simp, heq.symm⟩
    · obtain ⟨hsep_end, hsep_mut, hη0, hη1, hlin⟩ := heta_valid x.1 hρ_pos
      let τVal : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ := fun ω' => tVal ω'.2.1
      have hcd1 : circDist (tVal (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)) (tVal (tIdxAt (σ_i x) x.1 x.2)) ≤
          (2 : ℝ) ^ (-(hExp i1 : ℤ)) := by
        rw [htIdxAt_val, htIdxAt_val, hEq_i1]
        by_cases hEq : i1.1 = (σ_i x).1
        · have hst : stageTime τVal hExp x.1 x.2 (σ_i x) = stageTime τVal hExp x.1 x.2 i1.castSucc := by
            congr 1; exact Fin.ext hEq.symm
          change circDist (stageTime τVal hExp x.1 x.2 i1.castSucc) (stageTime τVal hExp x.1 x.2 (σ_i x)) ≤ _
          rw [hst, show circDist (stageTime τVal hExp x.1 x.2 i1.castSucc)
              (stageTime τVal hExp x.1 x.2 i1.castSucc) = 0 by unfold circDist; simp]
          positivity
        · have hlt : i1.1 < (σ_i x).1 := lt_of_le_of_ne (hσ_gt x) hEq
          change circDist (stageTime τVal hExp x.1 x.2 i1.castSucc) (stageTime τVal hExp x.1 x.2 (σ_i x)) ≤ _
          rw [circDist_symm]
          have hst1 : stageTime τVal hExp x.1 x.2 i1.castSucc = dyadicNode (hExp i1) (x.2 i1) := by
            unfold stageTime; simp only [Fin.val_castSucc]; rw [dite_eq_left hi_succ]
          rw [hst1]
          exact hatChainProb_circDist_le τVal hExp hExp_mono x.1 x.2 hchain_pos i1 (σ_i x) hlt
      let hStopVal : ℝ := if hj : (σ_i x).1 < data.m then (2 : ℝ) ^ (-(hExp ⟨(σ_i x).1, hj⟩ : ℤ)) else (2 : ℝ) ^ (-(hExp i1 : ℤ))
      have hhStop_le : hStopVal ≤ (2 : ℝ) ^ (-(hExp i1 : ℤ)) := by
        dsimp only [hStopVal]; split_ifs with hj
        · exact zpow_le_zpow_right₀ (by norm_num) (by have := hExp_le_fn ⟨(σ_i x).1, hj⟩ (hσ_gt x); omega)
        · exact le_rfl
      have hcd2 : tIdxAt (σ_i x) x.1 x.2 = x.1.2.1 ∨
          (circDist (tVal (tIdxAt (σ_i x) x.1 x.2)) (tVal x.1.2.1) ≤ hStopVal ∧
           ∀ u : Fin (data.grpCard i), hStopVal < circDist (tVal (tIdxAt (σ_i x) x.1 x.2)) (G ((x.1.1 i).1 u))) := by
        by_cases hlastσ : (σ_i x).1 = data.m
        · left; rw [show σ_i x = Fin.last data.m from Fin.ext hlastσ, htIdxAt_last]
        · right
          have hj_lt : (σ_i x).1 < data.m := by have := (σ_i x).2; omega
          let jStop : Fin data.m := ⟨(σ_i x).1, hj_lt⟩
          have hstop_eq : hStopVal = (2 : ℝ) ^ (-(hExp jStop : ℤ)) := by
            dsimp only [hStopVal, jStop]; rw [dite_eq_left hj_lt]
          have hst_stop : stageTime τVal hExp x.1 x.2 (σ_i x) = dyadicNode (hExp jStop) (x.2 jStop) := by
            rw [show σ_i x = jStop.castSucc from Fin.ext rfl]; unfold stageTime
            simp only [Fin.val_castSucc]; rw [dite_eq_left jStop.2]
          rw [hstop_eq, htIdxAt_val]
          change circDist (stageTime τVal hExp x.1 x.2 (σ_i x)) (τVal x.1) ≤ _ ∧
            ∀ u : Fin (data.grpCard i), _ < circDist (stageTime τVal hExp x.1 x.2 (σ_i x)) (G ((x.1.1 i).1 u))
          rw [hst_stop]
          refine ⟨?_, fun u => hσ_nomark x hρ_pos hj_lt u⟩
          rw [show τVal x.1 = stageTime τVal hExp x.1 x.2 (Fin.last data.m) by
            unfold stageTime; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)], circDist_symm]
          exact hatChainProb_circDist_le τVal hExp hExp_mono x.1 x.2 hchain_pos jStop (Fin.last data.m) jStop.2
      exact prior_delayed_jump_pointwise hq (data.nPre i) (data.nPre_pos i) tVal ht01 τ_0 τ_1 ht0 ht1
        (fun u => G ((x.1.1 i).1 u)) (fun u a => data.Z a (eGrp i u)) (etaExact_i x.1.1)
        hsep_end hsep_mut hη0 hη1 hlin
        (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2) (tIdxAt (σ_i x) x.1 x.2) x.1.2.1
        ((2 : ℝ) ^ (-(hExp i1 : ℤ))) hStopVal hh1 hhStop_le hcd1 hcd2
        candSet (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
        (fun u sgn hsgn => Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u, decide (sgn = 1)), Finset.mem_univ _, by
            rcases hsgn with rfl | rfl
            · simp
            · have hf : decide ((-1 : ℝ) = 1) = false := decide_eq_false (by norm_num)
              simp [hf]⟩))
        (pickMin (Δ₁ x)) (hpick_spec (Δ₁ x)).2

/-- **Delayed-jump & continuous-residual bound (`prior_dual_delayed_jumps`, Section 8.5)**:
for a single list `data` with within-list geometric size separation `nPre i ≤ q^{-10^{10}} * nPre (i + 1)`,
bounds `E[m(μ) · V S Y ∑_i (etaExact_i(τ) - etaExact_i(J_{i+1}))]` via the 2-colored stopping times
`σ_i`, `prior_single_col_project`, `eq_filtration_stopped_intervals`, `dualNormK_martingale_stopped_le`,
`sum_stopped_le_two_mul_sum`, and `single_input_residual_bound` (`eq:residual`)! -/
lemma prior_dual_delayed_jumps {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    (hfr_eq : Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ i u, data.groupOf (eGrp i u) = i)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) (hν₀_mean : lawMean ν₀ = 0)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    (hExp_mono : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r)
    -- Map EVERY stage time `k : Fin (data.m + 1)` into `Fin N_T` (with `k = last` mapped to `ω.2.1`!):
    (tIdxAt : Fin (data.m + 1) → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T)
    (htIdxAt_val : ∀ k ω J, tVal (tIdxAt k ω J) = stageTime (fun ω' => tVal ω'.2.1) hExp ω J k)
    (htIdxAt_last : ∀ ω J, tIdxAt (Fin.last data.m) ω J = ω.2.1)
    (htIdxAt_ad : ∀ (k : Fin data.m) (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
      (J₁ J₂ : NodeTuple hExp), J₂ k = J₁ k → tIdxAt k.castSucc ω₂ J₂ = tIdxAt k.castSucc ω₁ J₁)
    -- Witness tables `etaExact i` for each group `i`, obeying separation + linear arc variation on `0 < ρ ω`!
    (etaExact : Fin data.m → PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin data.k → ℝ)
    (heta_ad : ∀ (i : Fin data.m) (h₁ h₂ : PriorHist data.grpCard K N_T data.k M_net),
      (∀ r : Fin data.m, r.1 ≤ i.1 → h₂ r = h₁ r) → etaExact i h₂ = etaExact i h₁)
    (heta_valid : ∀ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam), 0 < ρ ω →
      ∀ i : Fin data.m,
        let idx := (ω.1 i).1
        (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
          G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
        (∀ r : Fin data.m, r.1 < i.1 → ∀ u u',
          (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - G ((ω.1 r).1 u')|) ∧
        (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|) ∧
        etaExact i ω.1 τ_0 = 0 ∧
        etaExact i ω.1 τ_1 = 0 ∧
        (∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
          l2Norm (fun a => (etaExact i ω.1 τb a - etaExact i ω.1 τa a) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
              data.Z a (eGrp i u)) ≤
            (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa))) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    let extLaw : Fin (data.m + 1) → _ → (Fin d × Bool → ℝ) := fun t x =>
      if h : t.1 < data.m then
        prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ ⟨t.1, h⟩ (priorPrefixOf x.1.1 ⟨t.1, h⟩) (x.2 ⟨t.1, h⟩)
      else μFam x.1.2.2
    let b' : Fin (data.m + 1) → _ → ℝ := fun t x =>
      priorProjNorm E S Ymat data.blockOf t.1 (lawMean (extLaw t x))
    let B₀ : ℝ := ∑ x, F_ext.p x * costCb E b H Ksub ν₀ (μFam x.1.2.2)
    let N₀ : ℝ := ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (μFam x.1.2.2))
    ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) ≤
      ((10 : ℝ) ^ (42 : ℕ) / Real.sqrt (d : ℝ)) * B₀ +
      (q : ℝ) ^ (650000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) := by
  classical
  intro Ymat F_ext extLaw b' B₀ N₀
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
  let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
  have hM_ext := isLawMartingale_extHat hρ (fun ω' => tVal ω'.2.1) hExp
    (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref (fun ω' => hμFam ω'.2.2) hν₀
  have hlaw_prob : ∀ t x, IsProbVec (extLaw t x) := fun t x => hM_ext.prob t x
  obtain ⟨σSafe, col, hσS_gt, hσS_stop, hopen_le1, hcol_ad, hcol_disj, hσS_nomark⟩ :=
    prior_delayed_stopping_times hq data hsep_nPre G tVal hExp hhExp hρ hpref_ref
      (fun ω hpos i => ⟨(heta_valid ω hpos i).1, (heta_valid ω hpos i).2.1, (heta_valid ω hpos i).2.2.1⟩)
  choose jumpVec hjump_ad hjump_props using fun i : Fin data.m =>
    prior_delayed_jump_split_i hq data hsep_nPre eGrp G tVal ht01 τ_0 τ_1 ht0 ht1
      hExp hhExp hExp_mono hρ hpref_ref tIdxAt htIdxAt_val htIdxAt_last htIdxAt_ad i
      (σSafe i) (hσS_gt i) (hσS_stop i) (hσS_nomark i) (etaExact i) (heta_ad i)
      (fun ω hpos => ⟨(heta_valid ω hpos i).1, (heta_valid ω hpos i).2.2.1,
        (heta_valid ω hpos i).2.2.2.1, (heta_valid ω hpos i).2.2.2.2.1, (heta_valid ω hpos i).2.2.2.2.2⟩)
  -- Step 6: Split total delayed difference into `∑ jumpVec` + `contTot`!
  let contTot : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp → Fin data.k → ℝ :=
    fun x => ∑ i : Fin data.m,
      ((etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)) - jumpVec i x)
  have hsum_split : ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) =
      (∑ i : Fin data.m, ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x))))) +
      (∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (contTot x))))) := by
    have hpt_eq : ∀ x,
        dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) =
        (∑ i : Fin data.m, dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x))))) +
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (contTot x)))) := fun x => by
      have hvec : (∑ i : Fin data.m, (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))) =
          (∑ i : Fin data.m, jumpVec i x) + contTot x := by
        dsimp only [contTot]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by abel
      have hlin_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Fin data.k → ℝ),
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ j ∈ s, f j)))) =
          ∑ j ∈ s, dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (f j)))) := fun s f => by
        induction s using Finset.induction with
        | empty => simp [Matrix.mulVec_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add, ih]
      rw [hvec, Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add, hlin_sum Finset.univ (fun i => jumpVec i x)]
    simp_rw [hpt_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
  -- Step 7: Bound `contTot` pointwise by `single_input_residual_bound` (`eq:residual`)!
  have hcont_bound : ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (contTot x)))) ≤
      ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * B₀ + 51 * N₀ := by
    have hm_le : (data.m : ℝ) ≤ 5 * (q : ℝ) := by
      have h1 : data.m ≤ 2 * data.k + 1 := data.m_le
      have h2 : data.m ≤ 5 * q := by omega
      exact_mod_cast h2
    have hpt_cont : ∀ x, 0 < F_ext.p x →
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (contTot x)))) ≤
        ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam x.1.2.2) +
        51 * dualNormK E Ksub (lawMean (μFam x.1.2.2)) := fun x hxpos => by
      have hct_l2 : l2Norm (contTot x) ≤ 5 * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ) := by
        calc l2Norm (contTot x)
            ≤ ∑ i : Fin data.m, l2Norm ((etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)) - jumpVec i x) :=
              l2Norm_sum_le _ _
          _ ≤ ∑ _i : Fin data.m, (q : ℝ) ^ (-100000000 : ℤ) := Finset.sum_le_sum fun i _ => (hjump_props i x hxpos).2
          _ = (data.m : ℝ) * (q : ℝ) ^ (-100000000 : ℤ) := by simp
          _ ≤ 5 * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ) := mul_le_mul_of_nonneg_right hm_le (by positivity)
      have hstar1 : extStarNorm E (S (Ymat.mulVec (contTot x))) ≤ 1 := by
        have h1 := hS_norm (Ymat.mulVec (contTot x))
        have h2 := prior_Ymat_op_le hq1 hX data hk_le (contTot x)
        have hsq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
          have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1_r])
            _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
        have hprod : (q : ℝ) * (2 * (q : ℝ) * (5 * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ))) ≤ 1 := by
          have hrew : (q : ℝ) * (2 * (q : ℝ) * (5 * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ))) =
              10 * (q : ℝ) ^ (-99999997 : ℤ) := by
            have h3 : (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ) = (q : ℝ) ^ (-99999997 : ℤ) := by
              rw [show (q : ℝ) * (q : ℝ) * (q : ℝ) = (q : ℝ) ^ (3 : ℕ) by ring, ← zpow_natCast, ← zpow_add₀ hq_pos.ne']
              congr 1
            calc _ = 10 * ((q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ)) := by ring
              _ = 10 * (q : ℝ) ^ (-99999997 : ℤ) := by rw [h3]
          rw [hrew]
          have hq_ge10 : (10 : ℝ) ≤ (q : ℝ) ^ (99999997 : ℕ) :=
            (by linarith only [hq_ge100] : (10 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
              (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
          have hm := mul_le_mul_of_nonneg_right hq_ge10 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-99999997 : ℤ))
          have h1' : (q : ℝ) ^ (99999997 : ℕ) * (q : ℝ) ^ (-99999997 : ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; norm_num
          linarith only [hm, h1']
        calc extStarNorm E (S (Ymat.mulVec (contTot x)))
            ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm (contTot x)) := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
          _ ≤ (q : ℝ) * (2 * (q : ℝ) * (5 * (q : ℝ) * (q : ℝ) ^ (-100000000 : ℤ))) :=
              mul_le_mul hsq (mul_le_mul_of_nonneg_left hct_l2 (by positivity))
                (mul_nonneg (by positivity) (l2Norm_nonneg _)) hq_pos.le
          _ ≤ 1 := hprod
      have hres := single_input_residual_bound hd E hKH hPosDef hb_lo hb1 hν₀ hν₀_mean
        (hSH _) zero_le_one hstar1 (hμFam x.1.2.2)
      -- `costIb E b H Ksub ν₀ μ ≤ costCb E b H Ksub ν₀ μ` because `finrank H - finrank Ksub = q ≥ 1`!
      have hIb_le_Cb : costIb E b H Ksub ν₀ (μFam x.1.2.2) ≤ costCb E b H Ksub ν₀ (μFam x.1.2.2) := by
        unfold costIb costCb extDelta extG
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
          have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by
            rw [← hfr_eq]; exact_mod_cast hfr
          linarith only [this]
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hmul := mul_le_mul_of_nonneg_left hq1_r (by positivity : (0 : ℝ) ≤ b ^ (-2 : ℤ))
        have hmul_b : 0 ≤ b * (q : ℝ) := mul_nonneg hb0.le hq_pos.le
        have hrew : b * ((Module.finrank ℝ H : ℝ) + extGamma E H (lawU ν₀) -
              ((Module.finrank ℝ Ksub : ℝ) + extGamma E Ksub (lawU ν₀)) + priceEntropy ν₀ (μFam x.1.2.2)) =
            b * (q : ℝ) + b * ((extGamma E H (lawU ν₀) - extGamma E Ksub (lawU ν₀)) + priceEntropy ν₀ (μFam x.1.2.2)) := by
          have hbmul := congrArg (b * ·) hsub
          generalize (Module.finrank ℝ H : ℝ) = fH at hbmul ⊢
          generalize (Module.finrank ℝ Ksub : ℝ) = fK at hbmul ⊢
          generalize extGamma E H (lawU ν₀) = gH
          generalize extGamma E Ksub (lawU ν₀) = gK
          generalize priceEntropy ν₀ (μFam x.1.2.2) = pE
          have hlin : b * (fH + gH - (fK + gK) + pE) = b * (fH - fK) + b * (gH - gK + pE) := by ring
          rw [hlin, hbmul]
        rw [hrew, hsub]
        linarith only [hmul, hmul_b]
      have h1 := (le_abs_self _).trans hres
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hIb_le_Cb (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) * 1))
        (Real.sqrt_nonneg (d : ℝ))
      have hrew1 : (10 : ℝ) ^ (30 : ℕ) * 1 * costCb E b H Ksub ν₀ (μFam x.1.2.2) / Real.sqrt (d : ℝ) =
          ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam x.1.2.2) := by ring
      have hrew2 : 51 * 1 * dualNormK E Ksub (lawMean (μFam x.1.2.2)) =
          51 * dualNormK E Ksub (lawMean (μFam x.1.2.2)) := by ring
      linarith only [h1, hmul, hrew1, hrew2]
    have hsum_c : ∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (contTot x)))) ≤
        ∑ x, F_ext.p x *
          (((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam x.1.2.2) +
           51 * dualNormK E Ksub (lawMean (μFam x.1.2.2))) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hp0 : F_ext.p x = 0
      · rw [hp0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hpt_cont x (lt_of_le_of_ne (F_ext.hp_nn x) (Ne.symm hp0))) (F_ext.hp_nn x)
    refine hsum_c.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    dsimp only [B₀, N₀]
    congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring)
  -- Step 8: Bound `∑_i E[m(μ) · V S Y (jumpVec i)]` via martingale conditioning at `σSafe i` + 2-colored `eq_filtration_stopped_intervals`!
  have hjump_bound : ∑ i : Fin data.m, ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) ≤
      ((10 : ℝ) ^ (41 : ℕ) / Real.sqrt (d : ℝ)) * B₀ +
      (q : ℝ) ^ (640000 : ℕ) *
        ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) := by
    -- First replace `lawMean (μFam x.1.2.2)` by `lawMean (extLaw (σSafe i x) x)` via `martingale_stopped_dotProduct_eq`!
    have hmart_jump : ∀ i : Fin data.m,
        ∑ x, F_ext.p x * dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) =
        ∑ x, F_ext.p x * dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) := fun i => by
      have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
        dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
      simp_rw [← hterm_eq]
      exact martingale_stopped_dotProduct_eq hM_ext (σSafe i) (hσS_stop i)
        (fun x => E.V.mulVec (S (Ymat.mulVec (jumpVec i x))))
        (fun t x₁ x₂ hσ1 hmem => by rw [hjump_ad i t x₁ x₂ hσ1 hmem])
    simp_rw [hmart_jump]
    -- Pointwise bound for every `i` and positive-mass `x` using `prior_single_col_project`!
    have hZl_bd : ∀ (i : Fin data.m) (u : Fin (data.grpCard i)),
        l2Norm (fun a => data.Z a (eGrp i u)) ≤ 4 * (q : ℝ) ^ (100001 : ℕ) := fun i u => by
      have h1 := data.Z_full_norm (eGrp i u)
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have h2 : 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ≤ (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 := by
        have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1_r]
        have hq101 : (q : ℝ) ^ (100001 : ℕ) = (q : ℝ) ^ (100000 : ℕ) * (q : ℝ) := pow_succ (q : ℝ) 100000
        have hrew : (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ^ 2 := by
          rw [hq101, mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
          generalize ((q : ℝ) ^ (100000 : ℕ)) ^ 2 = Q0; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hq2 (by positivity)
      have hrt := Real.sqrt_le_sqrt (h1.trans h2)
      rwa [Real.sqrt_sq (by positivity)] at hrt
    have hpt_j : ∀ (i : Fin data.m) x, 0 < F_ext.p x →
        dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) ≤
        ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
          costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x) +
        ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) * (b' i.castSucc x + b' (σSafe i x) x) +
        (q : ℝ) ^ (600000 : ℕ) * (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw (σSafe i x) x))) := by
      intro i x hxpos
      have hLH_σ : Hhat (σSafe i x).1 ≤ Hhat i.1 :=
        augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (hσS_gt i x).le)
      rcases (hjump_props i x hxpos).1 with h0 | ⟨u, sgn, hsgn, hju⟩
      · rw [h0, Matrix.mulVec_zero, map_zero, Matrix.mulVec_zero, dotProduct_zero]
        have h1 : 0 ≤ ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
            costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x) :=
          mul_nonneg (by positivity) (costIb_nonneg hd Ehat hb0 hLH_σ (hlaw_prob _ x) (hlaw_prob _ x))
        have h2 : 0 ≤ ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) * (b' i.castSucc x + b' (σSafe i x) x) :=
          mul_nonneg (by positivity) (add_nonneg (priorProjNorm_nonneg ..) (priorProjNorm_nonneg ..))
        have h3 : 0 ≤ (q : ℝ) ^ (600000 : ℕ) * (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
            dualNormK E Ksub (lawMean (extLaw (σSafe i x) x))) :=
          mul_nonneg (by positivity) (add_nonneg (dualNormK_nonneg hPosDef _) (dualNormK_nonneg hPosDef _))
        linarith only [h1, h2, h3]
      · rw [hju, Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have h1 : sgn * dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))) ≤
            |dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u)))))| := by
          have h := le_abs_self (sgn * dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))))
          rwa [abs_mul, hsgn_abs, one_mul] at h
        have hsc := prior_single_col_project hd hq E hKH hPosDef hb_lo hb1 S hS_norm v hvH hv_norm
          coord hS_mod hX data hk_le i (eGrp i u) (heGrp i u) (σSafe i x).1 (hσS_gt i x)
          (hlaw_prob i.castSucc x) (hlaw_prob (σSafe i x) x)
        have hstart := (abs_dot_VSY_le_projNorm E S Ymat data.blockOf i.1 (lawMean (extLaw i.castSucc x))
          (fun a => data.Z a (eGrp i u)) (fun a hlt => data.Z_lower_tri a (eGrp i u) (by rw [heGrp i u]; exact hlt))).trans
          (mul_le_mul_of_nonneg_right (hZl_bd i u) (priorProjNorm_nonneg ..))
        have htri_p : priorProjNorm E S Ymat data.blockOf (σSafe i x).1
              (lawMean (extLaw (σSafe i x) x) - lawMean (extLaw i.castSucc x)) ≤
            b' (σSafe i x) x + b' i.castSucc x :=
          (priorProjNorm_sub_le ..).trans (add_le_add le_rfl (priorProjNorm_anti E S Ymat data.blockOf (hσS_gt i x).le _))
        have htri_N : dualNormK E Ksub (lawMean (extLaw (σSafe i x) x) - lawMean (extLaw i.castSucc x)) ≤
            dualNormK E Ksub (lawMean (extLaw (σSafe i x) x)) + dualNormK E Ksub (lawMean (extLaw i.castSucc x)) :=
          dualNormK_sub_le hPosDef _ _
        have hsub_eq : dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))) =
            dotProduct (lawMean (extLaw (σSafe i x) x) - lawMean (extLaw i.castSucc x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))) +
            dotProduct (lawMean (extLaw i.castSucc x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))) := by
          rw [sub_dotProduct]; ring
        have htri_abs := hsub_eq ▸ abs_add_le
          (dotProduct (lawMean (extLaw (σSafe i x) x) - lawMean (extLaw i.castSucc x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))))
          (dotProduct (lawMean (extLaw i.castSucc x)) (E.V.mulVec (S (Ymat.mulVec (fun a => data.Z a (eGrp i u))))))
        have hm2 := mul_le_mul_of_nonneg_left (add_le_add htri_p htri_N) (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ))
        have hm3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) ^ (100001 : ℕ)) (priorProjNorm_nonneg E S Ymat data.blockOf (σSafe i x).1 (lawMean (extLaw (σSafe i x) x)))
        dsimp only [b'] at hm2 hm3 ⊢
        simp only [Fin.val_castSucc] at hm2 hm3 ⊢
        linarith only [h1, htri_abs, hsc, hstart, hm2, hm3]
    -- Sum `hpt_j` over `i` and `x`:
    -- (A) `∑_i E[costIb(Hhat i, Hhat (σSafe i); ν_i, ν_{σSafe i})]`:
    --     Split by 2-coloring `col i x ∈ {false, true}` and apply `eq_filtration_stopped_intervals` to BOTH colors!
    have hcost_sum : ∑ i : Fin data.m, ∑ x, F_ext.p x *
          costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x) ≤
        (32000010 : ℝ) * B₀ := by
      -- Unfold `costIb = b^{-2} + b * ((extGamma H_i - extGamma H_{σ i}) + priceEntropy)`!
      let H_fin : Fin (data.m + 1) → Submodule ℝ (Fin (m + data.k) → ℝ) := fun t => Hhat t.1
      have hH_anti : ∀ t₁ t₂ : Fin (data.m + 1), t₁ ≤ t₂ → H_fin t₂ ≤ H_fin t₁ := fun t₁ t₂ hle =>
        augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf hle)
      have hcol_bound : ∀ c : Bool,
          ∑ x, F_ext.p x * ∑ i : Fin data.m,
            (if col i x = c then
              (extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (H_fin (σSafe i x)) (lawU (extLaw i.castSucc x))) +
              priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)
            else 0) ≤
          4 * (extGamma Ehat (H_fin 0) (lawU ν₀) - extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀)) +
          16000000 * ∑ x, F_ext.p x * priceEntropy ν₀ (extLaw (Fin.last data.m) x) := fun c => by
        let act : Fin data.m → _ → Bool := fun i x => decide (col i x = c)
        have hact_ad : ∀ i : Fin data.m, IsAdapted F_ext i.castSucc (act i) := fun i x₁ x₂ hmem => by
          dsimp only [act]; rw [hcol_ad i x₁ x₂ hmem]
        have hact_disj : ∀ x (i₁ i₂ : Fin data.m), act i₁ x = true → act i₂ x = true → i₁.1 < i₂.1 → (σSafe i₁ x).1 ≤ i₂.1 :=
          fun x i₁ i₂ h1 h2 hlt => hcol_disj c x i₁ i₂ (of_decide_eq_true h1) (of_decide_eq_true h2) hlt
        have hfilt := eq_filtration_stopped_intervals hd le_rfl Ehat hM_ext H_fin hH_anti act hact_ad
          σSafe hσS_stop hσS_gt hact_disj hν₀
        refine le_trans (le_of_eq ?_) hfilt
        refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        exact if_congr (decide_eq_true_iff).symm rfl rfl
      have hsum_both : ∑ i : Fin data.m, ∑ x, F_ext.p x *
            ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
              extGamma Ehat (Hhat (σSafe i x).1) (lawU (extLaw i.castSucc x))) +
             priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)) ≤
          8 * (extGamma Ehat (H_fin 0) (lawU ν₀) - extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀)) +
          32000000 * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := by
        have hsplit_c : ∀ x,
            ∑ i : Fin data.m, ((extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
              extGamma Ehat (H_fin (σSafe i x)) (lawU (extLaw i.castSucc x))) +
             priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)) =
            (∑ i : Fin data.m, if col i x = false then
              (extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (H_fin (σSafe i x)) (lawU (extLaw i.castSucc x))) +
              priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x) else 0) +
            (∑ i : Fin data.m, if col i x = true then
              (extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (H_fin (σSafe i x)) (lawU (extLaw i.castSucc x))) +
              priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x) else 0) := fun x => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by cases col i x <;> simp
        have hlhs : ∑ i : Fin data.m, ∑ x, F_ext.p x *
              ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (Hhat (σSafe i x).1) (lawU (extLaw i.castSucc x))) +
               priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)) =
            ∑ x, F_ext.p x * ∑ i : Fin data.m,
              ((extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (H_fin (σSafe i x)) (lawU (extLaw i.castSucc x))) +
               priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
        rw [hlhs]
        simp_rw [hsplit_c, mul_add, Finset.sum_add_distrib]
        have hlast_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
          dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
        have hf := hcol_bound false
        have ht := hcol_bound true
        simp_rw [hlast_eq] at hf ht
        linarith only [hf, ht]
      -- Compare `extGamma Ehat (H_fin 0) - extGamma Ehat (H_fin last)` with `extDelta E H Ksub` via `extGamma_aug_le_top` + `extGamma_aug_eq_bot`!
      have hu0 : ∀ j : Fin d, 1 ≤ lawU ν₀ j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg hd_pos.le (add_nonneg (hν₀.1 (j, true)) (hν₀.1 (j, false)))]
      have haug_top : extGamma Ehat (H_fin 0) (lawU ν₀) ≤ extGamma E H (lawU ν₀) := by
        have hEq : H_fin 0 = augSubspace Ksub ⊤ := by
          dsimp only [H_fin, Hhat]; simp only [Fin.val_zero]; rw [augSuffixSubspace_zero]
        rw [hEq]; exact extGamma_aug_le_top hd E hKH S hSH Ymat _ _ hu0
      have haug_bot : extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀) = extGamma E Ksub (lawU ν₀) := by
        have hEq : H_fin (Fin.last data.m) = augSubspace Ksub ⊥ := by
          dsimp only [H_fin, Hhat]; simp only [Fin.val_last]; rw [augSuffixSubspace_last]
        rw [hEq]; exact extGamma_aug_eq_bot hd E Ksub S Ymat _ _ hu0
      -- Unfold `B₀` and `costIb`:
      have hB₀_eq : B₀ = b ^ (-2 : ℤ) * (q : ℝ) +
          b * (extDelta E H Ksub (lawU ν₀) + ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2)) := by
        dsimp only [B₀]; unfold costCb
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
          have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by
            rw [← hfr_eq]; exact_mod_cast hfr
          linarith only [this]
        simp_rw [hsub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, F_ext.hp_sum, one_mul]
        have hent_sum : ∑ x, F_ext.p x * (b * priceEntropy ν₀ (μFam x.1.2.2)) =
            b * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [hent_sum]
      have hlhs_eq : ∑ i : Fin data.m, ∑ x, F_ext.p x *
            costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x) =
          (data.m : ℝ) * b ^ (-2 : ℤ) +
          b * ∑ i : Fin data.m, ∑ x, F_ext.p x *
            ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
              extGamma Ehat (Hhat (σSafe i x).1) (lawU (extLaw i.castSucc x))) +
             priceEntropy (extLaw i.castSucc x) (extLaw (σSafe i x) x)) := by
        symm
        have h1 : (data.m : ℝ) * b ^ (-2 : ℤ) = ∑ _i : Fin data.m, ∑ x, F_ext.p x * b ^ (-2 : ℤ) := by
          symm
          trans (∑ _i : Fin data.m, b ^ (-2 : ℤ))
          · refine Finset.sum_congr rfl fun _ _ => ?_
            rw [← Finset.sum_mul, F_ext.hp_sum, one_mul]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold costIb; ring
      rw [hlhs_eq, hB₀_eq]
      have hm_le_5q : (data.m : ℝ) ≤ 5 * (q : ℝ) := by
        have h1 : data.m ≤ 2 * data.k + 1 := data.m_le
        have h2 : data.m ≤ 5 * q := by omega
        exact_mod_cast h2
      have hΔ_nn : 0 ≤ extDelta E H Ksub (lawU ν₀) := (extGamma_mono_subspace hd E hKH hu0).2
      have hE_nn : 0 ≤ ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (priceEntropy_nonneg hν₀ (hμFam x.1.2.2))
      have hb_nn : 0 ≤ b := hb0.le
      have hb2_nn : 0 ≤ b ^ (-2 : ℤ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hm_le_5q hb2_nn
      have h2 := mul_le_mul_of_nonneg_left hsum_both hb_nn
      have h3 : extGamma Ehat (H_fin 0) (lawU ν₀) - extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀) ≤
          extDelta E H Ksub (lawU ν₀) := by
        unfold extDelta extG
        have hfr : (Module.finrank ℝ Ksub : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by
          exact_mod_cast Submodule.finrank_mono hKH
        linarith only [haug_top, haug_bot, hfr]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * b)
      have h5 : 0 ≤ b * extDelta E H Ksub (lawU ν₀) := mul_nonneg hb_nn hΔ_nn
      have h6 : 0 ≤ b * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := mul_nonneg hb_nn hE_nn
      have h7 : 0 ≤ b ^ (-2 : ℤ) * (q : ℝ) := mul_nonneg hb2_nn hq_pos.le
      linarith only [h1, h2, h4, h5, h6, h7]
    -- (B) `∑_i E[b'(σSafe i)] ≤ 2 * ∑_j E[b' j]` via `sum_stopped_le_two_mul_sum`!
    have hb'_stop_sum : ∑ i : Fin data.m, ∑ x, F_ext.p x * b' (σSafe i x) x ≤
        2 * ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm 2 (F_ext.p x)]
      refine mul_le_mul_of_nonneg_left ?_ (F_ext.hp_nn x)
      exact sum_stopped_le_two_mul_sum (fun i => σSafe i x) (fun i => hσS_gt i x) (hopen_le1 x)
        (fun t => b' t x) (fun t => priorProjNorm_nonneg ..)
        (by dsimp only [b']; simp only [Fin.val_last]; exact priorProjNorm_top ..)
    -- (C) `∑_i E[N(M_i)] ≤ m * N₀` and `∑_i E[N(M_{σSafe i})] ≤ m * N₀` via `dualNormK_martingale_stopped_le`!
    have hN_sum : ∑ i : Fin data.m, ∑ x, F_ext.p x *
          (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
           dualNormK E Ksub (lawMean (extLaw (σSafe i x) x))) ≤
        10 * (q : ℝ) * N₀ := by
      have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
        dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
      have h1 : ∀ i : Fin data.m,
          ∑ x, F_ext.p x * (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
            dualNormK E Ksub (lawMean (extLaw (σSafe i x) x))) ≤ 2 * N₀ := fun i => by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have ha : ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw i.castSucc x)) ≤
            ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw (Fin.last data.m) x)) :=
          dualNormK_martingale_le hPosDef hM_ext i.castSucc
        have hb : ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw (σSafe i x) x)) ≤
            ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw (Fin.last data.m) x)) :=
          dualNormK_martingale_stopped_le hPosDef hM_ext (σSafe i) (hσS_stop i)
        simp_rw [hterm_eq] at ha hb
        dsimp only [N₀]; linarith only [ha, hb]
      have hm_le_5q : (data.m : ℝ) ≤ 5 * (q : ℝ) := by
        have h1' : data.m ≤ 2 * data.k + 1 := data.m_le
        have h2' : data.m ≤ 5 * q := by omega
        exact_mod_cast h2'
      have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (dualNormK_nonneg hPosDef _)
      calc ∑ i : Fin data.m, _ ≤ ∑ _i : Fin data.m, (2 * N₀) := Finset.sum_le_sum fun i _ => h1 i
        _ = (data.m : ℝ) * (2 * N₀) := by simp
        _ ≤ (5 * (q : ℝ)) * (2 * N₀) := mul_le_mul_of_nonneg_right hm_le_5q (by linarith only [hN₀_nn])
        _ = 10 * (q : ℝ) * N₀ := by ring
    -- Combine (A), (B), (C)!
    have hsum_all : ∑ i : Fin data.m, ∑ x, F_ext.p x *
          dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) ≤
        ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
          (∑ i : Fin data.m, ∑ x, F_ext.p x *
            costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x)) +
        ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
          ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
           (∑ i : Fin data.m, ∑ x, F_ext.p x * b' (σSafe i x) x)) +
        (q : ℝ) ^ (600000 : ℕ) *
          (∑ i : Fin data.m, ∑ x, F_ext.p x *
            (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
             dualNormK E Ksub (lawMean (extLaw (σSafe i x) x)))) := by
      have h1 : ∑ i : Fin data.m, ∑ x, F_ext.p x *
            dotProduct (lawMean (extLaw (σSafe i x) x)) (E.V.mulVec (S (Ymat.mulVec (jumpVec i x)))) ≤
          ∑ i : Fin data.m, ∑ x, F_ext.p x *
            (((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) *
              costIb Ehat b (Hhat i.1) (Hhat (σSafe i x).1) (extLaw i.castSucc x) (extLaw (σSafe i x) x) +
            ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) * (b' i.castSucc x + b' (σSafe i x) x) +
            (q : ℝ) ^ (600000 : ℕ) * (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
              dualNormK E Ksub (lawMean (extLaw (σSafe i x) x)))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
        by_cases hp0 : F_ext.p x = 0
        · rw [hp0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hpt_j i x (lt_of_le_of_ne (F_ext.hp_nn x) (Ne.symm hp0))) (F_ext.hp_nn x)
      refine h1.trans_eq ?_
      symm
      rw [mul_add ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)),
        ← add_assoc (((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * _),
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      generalize (q : ℝ) ^ (600000 : ℕ) = Q6; generalize (q : ℝ) ^ (100001 : ℕ) = Q1; ring
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd E hb0 hKH hν₀ (hμFam x.1.2.2))
    have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (dualNormK_nonneg hPosDef _)
    have hb'_nn : 0 ≤ ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (priorProjNorm_nonneg ..)
    have hA_mul := mul_le_mul_of_nonneg_left hcost_sum (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ))
    have hB_mul := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x)) hb'_stop_sum)
      (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ))
    have hC_mul := mul_le_mul_of_nonneg_left hN_sum (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (600000 : ℕ))
    have hcA : ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * ((32000010 : ℝ) * B₀) ≤ ((10 : ℝ) ^ (41 : ℕ) / Real.sqrt (d : ℝ)) * B₀ := by
      have h1 : (10 : ℝ) ^ (31 : ℕ) * 32000010 ≤ (10 : ℝ) ^ (41 : ℕ) := by norm_num
      have hrew : ((10 : ℝ) ^ (31 : ℕ) / Real.sqrt (d : ℝ)) * ((32000010 : ℝ) * B₀) =
          ((10 : ℝ) ^ (31 : ℕ) * 32000010 / Real.sqrt (d : ℝ)) * B₀ := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)) hB₀_nn
    have hcB : ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
          ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
           2 * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x)) ≤
        (q : ℝ) ^ (640000 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) := by
      have hp1 : (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) ^ (600000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have hcoef : 3 * ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) ≤ (q : ℝ) ^ (640000 : ℕ) := by
        calc _ ≤ 15 * (q : ℝ) ^ (600000 : ℕ) := by linarith only [hp1]
          _ ≤ (q : ℝ) * (q : ℝ) ^ (600000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
          _ = (q : ℝ) ^ (600001 : ℕ) := by rw [show (600001 : ℕ) = 600000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 600000).symm
          _ ≤ (q : ℝ) ^ (640000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have hrew : ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ)) *
            ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
             2 * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x)) =
          (3 * ((q : ℝ) ^ (600000 : ℕ) + 4 * (q : ℝ) ^ (100001 : ℕ))) *
            (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) := by
        generalize (q : ℝ) ^ (600000 : ℕ) = Q6; generalize (q : ℝ) ^ (100001 : ℕ) = Q1; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hcoef hb'_nn
    have hcC : (q : ℝ) ^ (600000 : ℕ) * (10 * (q : ℝ) * N₀) ≤ (q : ℝ) ^ (640000 : ℕ) * N₀ := by
      have hcoef : 10 * (q : ℝ) ^ (600001 : ℕ) ≤ (q : ℝ) ^ (640000 : ℕ) := by
        calc 10 * (q : ℝ) ^ (600001 : ℕ)
            ≤ (q : ℝ) * (q : ℝ) ^ (600001 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
          _ = (q : ℝ) ^ (600002 : ℕ) := by rw [show (600002 : ℕ) = 600001 + 1 from rfl]; exact (pow_succ' (q : ℝ) 600001).symm
          _ ≤ (q : ℝ) ^ (640000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have hrew : (q : ℝ) ^ (600000 : ℕ) * (10 * (q : ℝ) * N₀) = (10 * (q : ℝ) ^ (600001 : ℕ)) * N₀ := by
        rw [show (600001 : ℕ) = 600000 + 1 from rfl, pow_succ']
        generalize (q : ℝ) ^ (600000 : ℕ) = Q6; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hcoef hN₀_nn
    have hmul_sum : (q : ℝ) ^ (640000 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
          (q : ℝ) ^ (640000 : ℕ) * N₀ =
        (q : ℝ) ^ (640000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) := by
      generalize (q : ℝ) ^ (640000 : ℕ) = Q6; ring
    linarith only [hsum_all, hA_mul, hB_mul, hC_mul, hcA, hcB, hcC, hmul_sum]
  -- Combine `hsum_split`, `hcont_bound`, `hjump_bound`!
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd E hb0 hKH hν₀ (hμFam x.1.2.2))
  have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (dualNormK_nonneg hPosDef _)
  have hb'_nn : 0 ≤ ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (priorProjNorm_nonneg ..)
  have h1 : ((10 : ℝ) ^ (41 : ℕ) / Real.sqrt (d : ℝ)) * B₀ + ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * B₀ ≤
      ((10 : ℝ) ^ (42 : ℕ) / Real.sqrt (d : ℝ)) * B₀ := by
    have hnum : (10 : ℝ) ^ (41 : ℕ) + (10 : ℝ) ^ (30 : ℕ) ≤ (10 : ℝ) ^ (42 : ℕ) := by norm_num
    have hrew : ((10 : ℝ) ^ (41 : ℕ) / Real.sqrt (d : ℝ)) * B₀ + ((10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * B₀ =
        (((10 : ℝ) ^ (41 : ℕ) + (10 : ℝ) ^ (30 : ℕ)) / Real.sqrt (d : ℝ)) * B₀ := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)) hB₀_nn
  have h2 : (q : ℝ) ^ (640000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) + 51 * N₀ ≤
      (q : ℝ) ^ (650000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) := by
    have h51 : (51 : ℝ) ≤ (q : ℝ) ^ (640000 : ℕ) :=
      (by linarith only [hq_ge100] : (51 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
    have hcoef : (q : ℝ) ^ (640000 : ℕ) + 51 ≤ (q : ℝ) ^ (650000 : ℕ) := by
      calc _ ≤ 2 * (q : ℝ) ^ (640000 : ℕ) := by linarith only [h51]
        _ ≤ (q : ℝ) * (q : ℝ) ^ (640000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (640001 : ℕ) := by rw [show (640001 : ℕ) = 640000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 640000).symm
        _ ≤ (q : ℝ) ^ (650000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hm1 := mul_le_mul_of_nonneg_right hcoef (add_nonneg hb'_nn hN₀_nn)
    have hm2 : 0 ≤ 51 * ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x := mul_nonneg (by norm_num) hb'_nn
    linarith only [hm1, hm2]
  linarith only [hsum_split, hcont_bound, hjump_bound, h1, h2]

/-! ### Part 3E: Single-List Payoff and Dual Bound (`prior_single_list_dual_bound`) -/

/-- Exact payoff function (`eq:allowance`, Section 8.4) for a single-list consistent-test game. -/
noncomputable def priorPayoff {d m q nList K N_T M_net M_fam : ℕ}
    (E : ExtSpace d m) (Ksub H : Submodule ℝ (Fin m → ℝ)) (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (tVal : Fin N_T → ℝ) (μFam : Fin M_fam → (Fin d × Bool → ℝ))
    (ν₀ : Fin d × Bool → ℝ) (ε_net A_dual : ℝ)
    (hExp : Fin data.m → ℕ)
    (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
    (c : PriorStrat data.grpCard K N_T data.k M_net hExp) : ℝ :=
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
  dotProduct (lawMean (μFam ω.2.2))
    (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
      (fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1) +
        decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a))))) -
  (A_dual / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2) -
  (q : ℝ) ^ (5000000 : ℕ) * dualNormK E Ksub (lawMean (μFam ω.2.2))

lemma priorPayoff_cont_conv {d m q nList K N_T M_net M_fam : ℕ}
    (E : ExtSpace d m) (Ksub H : Submodule ℝ (Fin m → ℝ)) (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (tVal : Fin N_T → ℝ) (μFam : Fin M_fam → (Fin d × Bool → ℝ))
    (ν₀ : Fin d × Bool → ℝ) (ε_net A_dual : ℝ)
    (hExp : Fin data.m → ℕ)
    (B : Set (PriorStrat data.grpCard K N_T data.k M_net hExp)) (hBconv : Convex ℝ B)
    (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) :
    ContinuousOn (priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp ω) B ∧
    ConvexOn ℝ B (priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp ω) := by
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
  -- Express `priorPayoff` explicitly as an affine functional `L c + const`!
  let L : PriorStrat data.grpCard K N_T data.k M_net hExp →ₗ[ℝ] ℝ :=
    { toFun := fun c =>
        dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)))))
      map_add' := fun c₁ c₂ => by
        have hsum : (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => (c₁ + c₂) i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) =
            (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c₁ i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) +
            (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c₂ i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => funext fun a => ?_
          simp only [hatControl, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hsum, Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r c => by
        have hsum : (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => (r • c) i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) =
            r • (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => funext fun a => ?_
          simp only [hatControl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [hsum, Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply] }
  let C₀ : ℝ :=
    dotProduct (lawMean (μFam ω.2.2))
      (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a)))) -
    (A_dual / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2) -
    (q : ℝ) ^ (5000000 : ℕ) * dualNormK E Ksub (lawMean (μFam ω.2.2))
  have heq : priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp ω = fun c => L c + C₀ := by
    funext c
    dsimp only [priorPayoff, L, C₀, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1) +
          decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a) =
        (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) +
        (∑ i : Fin data.m, fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a) := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsum, Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add]; ring
  rw [heq]
  have hL_cont : Continuous L := by
    have hcoeff : ∀ i (s : Fin (2 ^ hExp i)) a, Continuous (fun c : PriorStrat data.grpCard K N_T data.k M_net hExp =>
        c i (priorPrefixOf ω.1 i) s a) := fun i s a =>
      (continuous_apply a).comp ((continuous_apply s).comp ((continuous_apply (priorPrefixOf ω.1 i)).comp (continuous_apply i)))
    have hhat_cont : ∀ i a, Continuous (fun c : PriorStrat data.grpCard K N_T data.k M_net hExp =>
        hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) := fun i a =>
      continuous_finsetSum _ fun s _ => continuous_const.mul (hcoeff i s a)
    have hvec_cont : Continuous (fun c : PriorStrat data.grpCard K N_T data.k M_net hExp =>
        ∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) :=
      continuous_pi fun a => by
        have h : (fun c : PriorStrat data.grpCard K N_T data.k M_net hExp =>
            (∑ i : Fin data.m, fun a' => hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a') (tVal ω.2.1)) a) =
            fun c => ∑ i : Fin data.m, hatControl (hExp i) (fun s => c i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1) :=
          funext fun c => Finset.sum_apply a Finset.univ _
        rw [h]; exact continuous_finsetSum _ fun i _ => hhat_cont i a
    have hlin_cont : Continuous (fun z : Fin data.k → ℝ => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec z)))) := by
      have hlin : Continuous (fun z : Fin data.k → ℝ => S (Ymat.mulVec z)) :=
        LinearMap.continuous_of_finiteDimensional (S.comp (Matrix.toLin' Ymat))
      have hV : Continuous (fun w : Fin m → ℝ => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec w)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
      exact hV.comp hlin
    exact hlin_cont.comp hvec_cont
  refine ⟨(hL_cont.add continuous_const).continuousOn, hBconv, fun c₁ _ c₂ _ α β _ _ hαβ => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have h1 : α * (L c₁ + C₀) + β * (L c₂ + C₀) = α * L c₁ + β * L c₂ + (α + β) * C₀ := by ring
  rw [h1, hαβ, one_mul]

/-- Optimal control strategy `c_opt ∈ priorStratBall` and its exact expected value `-q^{10^7} ∑_i E[b'_i]`. -/
private lemma prior_single_list_opt_ctrl {d m q nList K N_T M_net M_fam : ℕ}
    (E : ExtSpace d m)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (tVal : Fin N_T → ℝ) (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (hExp : Fin data.m → ℕ)
    (hExp_mono : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    let extLaw : Fin (data.m + 1) →
        ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → (Fin d × Bool → ℝ) := fun t x =>
      if h : t.1 < data.m then
        prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ ⟨t.1, h⟩ (priorPrefixOf x.1.1 ⟨t.1, h⟩) (x.2 ⟨t.1, h⟩)
      else μFam x.1.2.2
    let b' : Fin (data.m + 1) →
        ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → ℝ := fun t x =>
      priorProjNorm E S Ymat data.blockOf t.1 (lawMean (extLaw t x))
    ∃ c_opt : PriorStrat data.grpCard K N_T data.k M_net hExp,
      c_opt ∈ priorStratBall data.grpCard K N_T data.k M_net hExp data.blockOf ((q : ℝ) ^ (10 ^ 7 : ℕ)) ∧
      ∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1))))) =
        -((q : ℝ) ^ (10 ^ 7 : ℕ)) * ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x := by
  classical
  intro Ymat F_ext extLaw b'
  have hM_ext := isLawMartingale_extHat hρ (fun ω' => tVal ω'.2.1) hExp
    (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref (fun ω' => hμFam ω'.2.2) hν₀
  have hc_opt_ex : ∀ (i : Fin data.m) (pref : PriorPrefix data.grpCard K N_T data.k M_net i) (s : Fin (2 ^ hExp i)),
      ∃ u : Fin data.k → ℝ,
        (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → u a = 0) ∧
        l2Norm u ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) ∧
        dotProduct (lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
          (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => μFam ω'.2.2) ν₀ i pref s))
          (E.V.mulVec (S (Ymat.mulVec u))) =
        -((q : ℝ) ^ (10 ^ 7 : ℕ)) * priorProjNorm E S Ymat data.blockOf i.1
          (lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
            (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => μFam ω'.2.2) ν₀ i pref s)) := by
    intro i pref s
    let z := lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
      (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => μFam ω'.2.2) ν₀ i pref s)
    let g : Fin data.k → ℝ := fun a =>
      if i.1 ≤ (data.blockOf a).1 then dotProduct z (E.V.mulVec (S (fun c' => Ymat c' a))) else 0
    have hg_norm : l2Norm g = priorProjNorm E S Ymat data.blockOf i.1 z := by
      unfold l2Norm l2NormSq priorProjNorm g
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a : Fin data.k => i.1 ≤ (data.blockOf a).1))
        (fun a _ ha => by
          have hnot : ¬(i.1 ≤ (data.blockOf a).1) := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [ite_eq_right hnot, zero_pow (by norm_num)])]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_filter.mp ha).2]
    by_cases hg0 : priorProjNorm E S Ymat data.blockOf i.1 z = 0
    · refine ⟨0, fun _ _ => rfl, by rw [show l2Norm (0 : Fin data.k → ℝ) = 0 by simp [l2Norm, l2NormSq]]; positivity, ?_⟩
      rw [Matrix.mulVec_zero, map_zero, Matrix.mulVec_zero, dotProduct_zero, hg0, mul_zero]
    · have hg_pos : 0 < l2Norm g := by rw [hg_norm]; exact lt_of_le_of_ne (priorProjNorm_nonneg ..) (Ne.symm hg0)
      let u : Fin data.k → ℝ := (-((q : ℝ) ^ (10 ^ 7 : ℕ)) / l2Norm g) • g
      refine ⟨u, fun a hlt => ?_, ?_, ?_⟩
      · dsimp only [u, g]; rw [Pi.smul_apply, smul_eq_mul, ite_eq_right (by omega), mul_zero]
      · dsimp only [u]
        rw [l2Norm_smul_eq, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ)),
          abs_of_pos hg_pos, div_mul_cancel₀ _ hg_pos.ne']
      · dsimp only [u]
        rw [Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have hdot_g : dotProduct z (E.V.mulVec (S (Ymat.mulVec g))) = l2NormSq g := by
          have hYg : Ymat.mulVec g = ∑ a : Fin data.k, g a • (fun c' => Ymat c' a) := by
            ext c'; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          have hVS : E.V.mulVec (S (Ymat.mulVec g)) = ∑ a : Fin data.k, g a • E.V.mulVec (S (fun c' => Ymat c' a)) := by
            rw [hYg, map_sum]
            ext j; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c' _ => by ring
          rw [hVS]
          have h1 : dotProduct z (∑ a : Fin data.k, g a • E.V.mulVec (S (fun c' => Ymat c' a))) =
              ∑ a : Fin data.k, g a * dotProduct z (E.V.mulVec (S (fun c' => Ymat c' a))) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1]; unfold l2NormSq
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [g]; split_ifs with h <;> ring
        rw [hdot_g, ← l2Norm_sq g, hg_norm, sq, ← mul_assoc, div_mul_cancel₀ _ hg0]
  choose c_opt hc_opt_supp hc_opt_norm hc_opt_dot using hc_opt_ex
  refine ⟨c_opt, fun i pref s => ⟨hc_opt_supp i pref s, hc_opt_norm i pref s⟩, ?_⟩
  have hsplit_i : ∀ (ω : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      dotProduct (lawMean (μFam ω.2.2))
        (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1))))) =
      ∑ i : Fin data.m, hatControl (hExp i)
        (fun s => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf ω.1 i) s)))))
        (tVal ω.2.1) := fun ω => by
    let L0 : (Fin data.k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec z)))
        map_add' := fun z₁ z₂ => by rw [Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun r z => by rw [Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply] }
    change L0 (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvec : (fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) =
        ∑ s : Fin (2 ^ hExp i), hatWeight (hExp i) (tVal ω.2.1) s • c_opt i (priorPrefixOf ω.1 i) s := by
      ext a; simp only [hatControl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvec, map_sum]; simp only [map_smul, smul_eq_mul]; rfl
  have hL_rew : ∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
        fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1))))) =
      ∑ i : Fin data.m, ∑ ω, ρ ω * hatControl (hExp i)
        (fun s => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf ω.1 i) s)))))
        (tVal ω.2.1) := by
    simp_rw [hsplit_i, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hL_rew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp := hatChainProb_expect_hatControl_scalar (fun ω' => tVal ω'.2.1) hExp hExp_mono ρ i
    (fun ω s => dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf ω.1 i) s)))))
  rw [← hexp]
  have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
    dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
  have hmart := martingale_stopped_dotProduct_eq hM_ext (fun _ => i.castSucc) (fun _ _ _ _ => Iff.rfl)
    (fun x => E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf x.1.1 i) (x.2 i)))))
    (fun t x₁ x₂ ht hmem => by
      subst ht
      obtain ⟨hP, hJ⟩ := mem_extHatFiltration_atom_lt (t := i.castSucc) i.2 hmem
      have hP' : priorPrefixOf x₂.1.1 i = priorPrefixOf x₁.1.1 i := hP
      have hJi : x₂.2 i = x₁.2 i := hJ (Fin.last i.1)
      rw [hP', hJi])
  have hrew1 : ∑ x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp,
        ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2 *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf x.1.1 i) (x.2 i))))) =
      ∑ x, F_ext.p x * dotProduct (lawMean (extLaw (Fin.last data.m) x))
        (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf x.1.1 i) (x.2 i))))) :=
    Finset.sum_congr rfl fun x _ => by dsimp only [F_ext, extHatFiltration]; rw [hterm_eq x]
  rw [hrew1, hmart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hext_i : extLaw i.castSucc x = prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
      (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => μFam ω'.2.2) ν₀ i (priorPrefixOf x.1.1 i) (x.2 i) := by
    dsimp only [extLaw]; simp only [Fin.val_castSucc]; rw [dite_eq_left i.2]
  change F_ext.p x * dotProduct (lawMean (extLaw i.castSucc x))
      (E.V.mulVec (S (Ymat.mulVec (c_opt i (priorPrefixOf x.1.1 i) (x.2 i))))) = _
  rw [hext_i, hc_opt_dot i (priorPrefixOf x.1.1 i) (x.2 i)]
  dsimp only [b']; simp only [Fin.val_castSucc]; rw [hext_i]; generalize (q : ℝ) ^ (10 ^ 7 : ℕ) = Q7; ring

open Classical in
/-- Limit witness extraction at every `(i, pref, rep)` from closure consistency `hcons`. -/
private lemma prior_single_list_witness_limit {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub : Submodule ℝ (Fin m → ℝ)} (hPosDef : PosDefOnΛ E Ksub)
    (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l)))
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (τ_0 τ_1 : Fin N_T)
    (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (ε_net A_star : ℝ)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hcons :
      let D_adm : ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ) →
          Finset (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) := fun σ =>
        Finset.univ.filter fun ω => ∀ i : Fin data.m,
          let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
            Finset.univ.image fun u : Fin (data.grpCard r) => G ((ω.1 r).1 u)
          let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
            prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
              (fun ω' => μFam ω'.2.2) ν₀ i (priorPrefixOf ω.1 i) (Fin.cast (by rw [hhExp i]) s)
          PriorPassStage hq E Ksub b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev nodeLaw (ω.1 i)
      ∀ ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex _ | ω ∈ D_adm σ}) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    ∀ (i : Fin data.m) (pref : PriorPrefix data.grpCard K N_T data.k M_net i)
      (rep : PriorReply (data.grpCard i) K N_T data.k M_net),
      ∃ eta : Fin N_T → Fin data.k → ℝ,
        (∀ τ a, (data.blockOf a).1 < i.1 → eta τ a = 0) ∧
        (∀ τ, l2Norm (eta τ) ≤ (q : ℝ) ^ (102000 : ℕ)) ∧
        ((∃ ω, 0 < ρ ω ∧ priorPrefixOf ω.1 i = pref ∧ ω.1 i = rep) →
          let idx := rep.1
          let etaRec := rep.2
          let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
            if hr : r.1 < i.1 then Finset.univ.image fun u : Fin (data.grpCard r) => G ((pref ⟨r.1, hr⟩).1 u) else ∅
          (∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
            G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)) ∧
          (∀ u, ∀ x ∈ B_prev, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - x|) ∧
          (∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|) ∧
          (∀ τ a, |eta τ a - decodeEta M_net ε_net etaRec τ a| ≤ ε_net) ∧
          eta τ_0 = 0 ∧
          eta τ_1 = 0 ∧
          (∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
            l2Norm (fun a => (eta τb a - eta τa a) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (idx u) ∧ G (idx u) ≤ tVal τb),
                data.Z a (eGrp i u)) ≤
              (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa)) ∧
          (0 < data.r i →
            ∃ (node : Fin N_T → Fin 3 → Fin (2 ^ hExp i))
              (term : Fin N_T → Fin 3 → Fin data.k → ℝ)
              (α : Fin N_T → Fin (data.grpCard i) → ℝ),
              ∀ τ : Fin N_T,
                (∀ r : Fin 3, hExp i = 0 ∨
                  circDist (tVal τ) (dyadicNode (hExp i) (node τ r)) ≤
                    (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ))) ∧
                (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term τ r a = 0) ∧
                  l2Norm (term τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
                (∑ u : Fin (data.grpCard i), |α τ u| ≤ 4) ∧
                (∀ a : Fin data.k, data.blockOf a = i →
                  eta τ a = (∑ r : Fin 3, term τ r a) + ∑ u : Fin (data.grpCard i), α τ u * data.Z a (eGrp i u)) ∧
                (∀ r : Fin 3,
                  (0 < ∑ x ∈ Finset.univ.filter (fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
                      priorPrefixOf x.1.1 i = pref ∧ x.2 i = node τ r),
                    ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2) →
                  ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
                    ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                      augJoin w z' ∈ Hhat i.1 ∧
                      (∀ a : Fin data.k, data.blockOf a = i → z' a = term τ r a) ∧
                      extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                      |dotProduct (lawMean μ - lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                          (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)))
                          (Ehat.V.mulVec (augJoin w z'))| ≤
                        ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1))
                            (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                              (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)) μ))) := by
  classical
  intro Ymat Ehat Hhat i pref rep
  by_cases hex : ∃ ω, 0 < ρ ω ∧ priorPrefixOf ω.1 i = pref ∧ ω.1 i = rep
  · obtain ⟨ω₀, hω₀_pos, hω₀_pref, hω₀_rep⟩ := hex
    have hcl := hcons ω₀ hω₀_pos
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨σSeq, hσ_mem, hσ_lim⟩ := hcl
    let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
      if hr : r.1 < i.1 then Finset.univ.image fun u : Fin (data.grpCard r) => G ((pref ⟨r.1, hr⟩).1 u) else ∅
    have hB_eq : ((Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
        Finset.univ.image fun u : Fin (data.grpCard r) => G ((ω₀.1 r).1 u)) = B_prev := by
      refine Finset.biUnion_congr rfl fun r hr => ?_
      have hlt : r.1 < i.1 := (Finset.mem_filter.mp hr).2
      rw [dite_eq_left hlt]
      have hEq : ω₀.1 r = pref ⟨r.1, hlt⟩ := congrFun hω₀_pref ⟨r.1, hlt⟩
      rw [hEq]
    let nodeLawSeq : ℕ → Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun n s =>
      prescNodeLaw (σSeq n) (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
        (fun ω' => μFam ω'.2.2) ν₀ i pref (Fin.cast (by rw [hhExp i]) s)
    let nodeLawLim : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
      prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
        (fun ω' => μFam ω'.2.2) ν₀ i pref (Fin.cast (by rw [hhExp i]) s)
    let PosNodes : Set (Fin (2 ^ priorMeshExp q (data.nPre i))) :=
      {s | 0 < ∑ x ∈ Finset.univ.filter (fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
          priorPrefixOf x.1.1 i = pref ∧ x.2 i = Fin.cast (by rw [hhExp i]) s),
        ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2}
    have hlaw_lim : ∀ s ∈ PosNodes, Filter.Tendsto (fun n => nodeLawSeq n s) Filter.atTop (nhds (nodeLawLim s)) := by
      intro s hs
      let s' : Fin (2 ^ hExp i) := Fin.cast (by rw [hhExp i]) s
      let S_s := Finset.univ.filter fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
        priorPrefixOf x.1.1 i = pref ∧ x.2 i = s'
      let massOf : ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ) → ℝ :=
        fun σ => ∑ x ∈ S_s, σ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2
      have hmass_cont : Continuous massOf :=
        continuous_finsetSum S_s fun x _ => ((continuous_apply x.1).mul continuous_const)
      have hmass_lim : Filter.Tendsto (fun n => massOf (σSeq n)) Filter.atTop (nhds (massOf ρ)) :=
        (hmass_cont.tendsto ρ).comp hσ_lim
      have hmass_pos : 0 < massOf ρ := hs
      have hev_pos : ∀ᶠ n in Filter.atTop, 0 < massOf (σSeq n) :=
        hmass_lim.eventually (Ioi_mem_nhds hmass_pos)
      let numOf : ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ) → (Fin d × Bool → ℝ) :=
        fun σ => ∑ x ∈ S_s, (σ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2) • μFam x.1.2.2
      have hnum_cont : Continuous numOf :=
        continuous_finsetSum S_s fun x _ => (((continuous_apply x.1).mul continuous_const).smul continuous_const)
      have hnum_lim : Filter.Tendsto (fun n => numOf (σSeq n)) Filter.atTop (nhds (numOf ρ)) :=
        (hnum_cont.tendsto ρ).comp hσ_lim
      have hquot_lim : Filter.Tendsto (fun n => (massOf (σSeq n))⁻¹ • numOf (σSeq n)) Filter.atTop
          (nhds ((massOf ρ)⁻¹ • numOf ρ)) :=
        (hmass_lim.inv₀ hmass_pos.ne').smul hnum_lim
      have hlim_eq : nodeLawLim s = (massOf ρ)⁻¹ • numOf ρ := by
        dsimp only [nodeLawLim, prescNodeLaw, massOf, numOf, S_s, s'] at hmass_pos ⊢
        split_ifs with h0
        · exfalso; exact hmass_pos.ne' (by convert h0 using 1; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))
        · congr 1
          · congr 1; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
          · exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
      rw [hlim_eq]
      refine hquot_lim.congr' (hev_pos.mono fun n hn => ?_)
      dsimp only [nodeLawSeq, prescNodeLaw, massOf, numOf, S_s, s'] at hn ⊢
      split_ifs with h0
      · exfalso; exact hn.ne' (by convert h0 using 1; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))
      · congr 1
        · congr 1; exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        · exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    have hpass_n : ∀ n, PriorPassStage hq E Ksub b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev
        (nodeLawSeq n) rep := fun n => by
      have h1 := (Finset.mem_filter.mp (hσ_mem n).2).2 i
      dsimp only at h1
      rw [hB_eq, hω₀_pref, hω₀_rep] at h1
      exact h1
    obtain ⟨hsep_end, hsep_prev, hsep_mut, _, _, eta, heta_net, heta0, heta1, heta_supp, heta_norm, heta_lin, heta_dec⟩ :=
      prior_passStage_closed_limit hd hq E hPosDef b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev rep
        nodeLawSeq nodeLawLim PosNodes
        (fun n s => isProbVec_prescNodeLaw (hσ_mem n).1 (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => hμFam ω'.2.2) hν₀ i pref _)
        (fun s => isProbVec_prescNodeLaw hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) (fun ω' => hμFam ω'.2.2) hν₀ i pref _)
        hlaw_lim hpass_n
    refine ⟨eta, heta_supp, heta_norm, fun _ =>
      ⟨hsep_end, hsep_prev, hsep_mut, heta_net, heta0, heta1, heta_lin, fun hri => ?_⟩⟩
    obtain ⟨node', term, α, hdec⟩ := heta_dec hri
    refine ⟨fun τ r => Fin.cast (by rw [hhExp i]) (node' τ r), term, α, fun τ => ?_⟩
    obtain ⟨hnear, hterm, hα, hblk, hrep⟩ := hdec τ
    refine ⟨fun r => ?_, hterm, hα, hblk, fun r hpos μ hμ => ?_⟩
    · rcases hnear r with h0 | hcd
      · left; rw [hhExp i]; exact h0
      · right
        have hdn : dyadicNode (hExp i) (Fin.cast (by rw [hhExp i]) (node' τ r)) =
            dyadicNode (priorMeshExp q (data.nPre i)) (node' τ r) := by
          unfold dyadicNode; simp only [Fin.val_cast]; rw [hhExp i]
        rw [hdn, hhExp i]; exact hcd
    · exact hrep r hpos hμ
  · refine ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ => by change l2Norm (0 : Fin data.k → ℝ) ≤ _; rw [show l2Norm (0 : Fin data.k → ℝ) = 0 by simp [l2Norm, l2NormSq]]; positivity, fun h => (hex h).elim⟩

/-- Summed coarse-test bound across all groups `i : Fin data.m` for `prior_single_list_dual_bound`. -/
private lemma prior_single_list_coarse_sum {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    (hfr_eq : Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ i u, data.groupOf (eGrp i u) = i)
    (tVal : Fin N_T → ℝ)
    (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    {A_star : ℝ} (hA1 : 1 ≤ A_star)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    (tIdxAt : Fin (data.m + 1) → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T)
    (htIdxAt_val : ∀ k ω J, tVal (tIdxAt k ω J) = stageTime (fun ω' => tVal ω'.2.1) hExp ω J k)
    (htIdxAt_last : ∀ ω J, tIdxAt (Fin.last data.m) ω J = ω.2.1)
    (htIdxAt_ad : ∀ (k : Fin data.m) (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
      (J₁ J₂ : NodeTuple hExp), J₂ k = J₁ k → tIdxAt k.castSucc ω₂ J₂ = tIdxAt k.castSucc ω₁ J₁)
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r)
    (etaPr : ∀ i : Fin data.m, PriorPrefix data.grpCard K N_T data.k M_net i →
      PriorReply (data.grpCard i) K N_T data.k M_net → Fin N_T → Fin data.k → ℝ)
    (hetaPr_supp : ∀ i pref rep τ a, (data.blockOf a).1 < i.1 → etaPr i pref rep τ a = 0)
    (hetaPr_norm : ∀ i pref rep τ, l2Norm (etaPr i pref rep τ) ≤ (q : ℝ) ^ (102000 : ℕ))
    (hetaPr_dec :
      let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
      let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
      let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
      ∀ (i : Fin data.m) (pref : PriorPrefix data.grpCard K N_T data.k M_net i)
        (rep : PriorReply (data.grpCard i) K N_T data.k M_net),
        (∃ ω, 0 < ρ ω ∧ priorPrefixOf ω.1 i = pref ∧ ω.1 i = rep) →
        0 < data.r i →
        ∃ (node : Fin N_T → Fin 3 → Fin (2 ^ hExp i))
          (term : Fin N_T → Fin 3 → Fin data.k → ℝ)
          (α : Fin N_T → Fin (data.grpCard i) → ℝ),
          ∀ τ : Fin N_T,
            (∀ r : Fin 3, hExp i = 0 ∨
              circDist (tVal τ) (dyadicNode (hExp i) (node τ r)) ≤
                (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ))) ∧
            (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term τ r a = 0) ∧
              l2Norm (term τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
            (∑ u : Fin (data.grpCard i), |α τ u| ≤ 4) ∧
            (∀ a : Fin data.k, data.blockOf a = i →
              etaPr i pref rep τ a = (∑ r : Fin 3, term τ r a) + ∑ u : Fin (data.grpCard i), α τ u * data.Z a (eGrp i u)) ∧
            (∀ r : Fin 3,
              (0 < ∑ x ∈ Finset.univ.filter (fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
                  priorPrefixOf x.1.1 i = pref ∧ x.2 i = node τ r),
                ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2) →
              ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
                ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                  augJoin w z' ∈ Hhat i.1 ∧
                  (∀ a : Fin data.k, data.blockOf a = i → z' a = term τ r a) ∧
                  extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                  |dotProduct (lawMean μ - lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                      (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)))
                      (Ehat.V.mulVec (augJoin w z'))| ≤
                    ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                      costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1))
                        (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                          (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)) μ)) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
    let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
    let extLaw : Fin (data.m + 1) →
        ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → (Fin d × Bool → ℝ) := fun t x =>
      if h : t.1 < data.m then
        prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ ⟨t.1, h⟩ (priorPrefixOf x.1.1 ⟨t.1, h⟩) (x.2 ⟨t.1, h⟩)
      else μFam x.1.2.2
    let b' : Fin (data.m + 1) →
        ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → ℝ := fun t x =>
      priorProjNorm E S Ymat data.blockOf t.1 (lawMean (extLaw t x))
    let B₀ : ℝ := ∑ x, F_ext.p x * costCb E b H Ksub ν₀ (μFam x.1.2.2)
    let N₀ : ℝ := ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (μFam x.1.2.2))
    ∑ i : Fin data.m, ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (etaPr i (priorPrefixOf x.1.1 i) (x.1.1 i) (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))) ≤
      ((10 : ℝ) ^ (65 : ℕ) * A_star / Real.sqrt (d : ℝ)) * B₀ +
      2 * (q : ℝ) ^ (610000 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
      10 * (q : ℝ) ^ (610001 : ℕ) * N₀ := by
  classical
  intro Ymat F_ext extLaw b' B₀ N₀
  obtain ⟨hq1, _, _, _, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
  let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
  have hM_ext := isLawMartingale_extHat hρ (fun ω' => tVal ω'.2.1) hExp
    (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref (fun ω' => hμFam ω'.2.2) hν₀
  let etaExact : ∀ i : Fin data.m, PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin data.k → ℝ :=
    fun i h => etaPr i (priorPrefixOf h i) (h i)
  have hstep_i : ∀ i : Fin data.m,
      ∑ x, F_ext.p x * dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))) ≤
      ((10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
        (∑ x, F_ext.p x * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x)) +
      (q : ℝ) ^ (610000 : ℕ) *
        (∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
          dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x)))) := fun i => by
    have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
      dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
    have hmart := martingale_stopped_dotProduct_eq hM_ext (fun _ => i.succ) (fun _ _ _ _ => Iff.rfl)
      (fun x => E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))
      (fun t x₁ x₂ ht hmem => by
        subst ht
        by_cases hlt : i.1 + 1 < data.m
        · obtain ⟨hP, hJ⟩ := mem_extHatFiltration_atom_lt (t := i.succ) hlt hmem
          have hpref_eq : priorPrefixOf x₂.1.1 i = priorPrefixOf x₁.1.1 i :=
            hpref_ref i hlt x₁.1 x₂.1 hP
          have hrep_eq : x₂.1.1 i = x₁.1.1 i := congrFun hP ⟨i.1, by simp only [Fin.val_succ]; omega⟩
          have ht_eq : tIdxAt ⟨i.1 + 1, by omega⟩ x₂.1 x₂.2 = tIdxAt ⟨i.1 + 1, by omega⟩ x₁.1 x₁.2 :=
            htIdxAt_ad ⟨i.1 + 1, hlt⟩ x₁.1 x₂.1 x₁.2 x₂.2 (hJ (Fin.last (i.1 + 1)))
          dsimp only [etaExact]; rw [hpref_eq, hrep_eq, ht_eq]
        · dsimp only [F_ext, extHatFiltration] at hmem; simp only [Fin.val_succ] at hmem
          rw [dite_eq_right hlt, Finset.mem_singleton] at hmem
          rw [hmem])
    have hrew : ∑ x, F_ext.p x * dotProduct (lawMean (μFam x.1.2.2))
          (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))) =
        ∑ x, F_ext.p x * dotProduct (lawMean (extLaw ⟨i.1 + 1, by omega⟩ x))
          (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))) := by
      simp_rw [← hterm_eq]; exact hmart
    rw [hrew]
    have ht_indep : ∀ ω J₁ J₂,
        stageTime (fun ω' => tVal ω'.2.1) hExp ω J₁ ⟨i.1 + 1, by omega⟩ =
          stageTime (fun ω' => tVal ω'.2.1) hExp ω J₂ ⟨i.1 + 1, by omega⟩ →
        tIdxAt ⟨i.1 + 1, by omega⟩ ω J₁ = tIdxAt ⟨i.1 + 1, by omega⟩ ω J₂ := fun ω J₁ J₂ hEq => by
      by_cases hlt : i.1 + 1 < data.m
      · unfold stageTime at hEq; rw [dite_eq_left hlt, dite_eq_left hlt] at hEq
        have hJ_eq : J₂ ⟨i.1 + 1, hlt⟩ = J₁ ⟨i.1 + 1, hlt⟩ := by
          unfold dyadicNode at hEq
          have h2pos : (0 : ℝ) < (2 ^ hExp ⟨i.1 + 1, hlt⟩ : ℝ) := by positivity
          have hcast : ((J₁ ⟨i.1 + 1, hlt⟩).1 : ℝ) = ((J₂ ⟨i.1 + 1, hlt⟩).1 : ℝ) := by
            have := congrArg (· * (2 ^ hExp ⟨i.1 + 1, hlt⟩ : ℝ)) hEq
            rwa [div_mul_cancel₀ _ h2pos.ne', div_mul_cancel₀ _ h2pos.ne'] at this
          exact Fin.ext (by exact_mod_cast hcast.symm)
        exact (htIdxAt_ad ⟨i.1 + 1, hlt⟩ ω ω J₁ J₂ hJ_eq).symm
      · have hEqL : (⟨i.1 + 1, by omega⟩ : Fin (data.m + 1)) = Fin.last data.m := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hEqL, htIdxAt_last, htIdxAt_last]
    refine prior_dual_coarse_step hd hq E hKH hPosDef hb_lo hb1 S hS_norm v hvH hv_norm coord hS_mod hX
      data hk_le eGrp heGrp tVal μFam hμFam hν₀ hA1 hExp hhExp hρ i
      (tIdxAt ⟨i.1 + 1, by omega⟩) (htIdxAt_val ⟨i.1 + 1, by omega⟩) ht_indep
      (etaExact i) (fun h => hetaPr_supp i (priorPrefixOf h i) (h i))
      (fun h => hetaPr_norm i (priorPrefixOf h i) (h i)) hpref_ref (fun hri => ?_)
    have hex_dec : ∀ (pref : PriorPrefix data.grpCard K N_T data.k M_net i)
        (rep : PriorReply (data.grpCard i) K N_T data.k M_net),
        ∃ (node : Fin N_T → Fin 3 → Fin (2 ^ hExp i))
          (term : Fin N_T → Fin 3 → Fin data.k → ℝ)
          (α : Fin N_T → Fin (data.grpCard i) → ℝ),
          (∃ ω, 0 < ρ ω ∧ priorPrefixOf ω.1 i = pref ∧ ω.1 i = rep) →
          ∀ τ : Fin N_T,
            (∀ r : Fin 3, hExp i = 0 ∨
              circDist (tVal τ) (dyadicNode (hExp i) (node τ r)) ≤
                (7 / 12 : ℝ) * (2 : ℝ) ^ (-(hExp i : ℤ))) ∧
            (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term τ r a = 0) ∧
              l2Norm (term τ r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
            (∑ u : Fin (data.grpCard i), |α τ u| ≤ 4) ∧
            (∀ a : Fin data.k, data.blockOf a = i →
              etaPr i pref rep τ a = (∑ r : Fin 3, term τ r a) + ∑ u : Fin (data.grpCard i), α τ u * data.Z a (eGrp i u)) ∧
            (∀ r : Fin 3,
              (0 < ∑ x ∈ Finset.univ.filter (fun x : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp =>
                  priorPrefixOf x.1.1 i = pref ∧ x.2 i = node τ r),
                ρ x.1 * hatChainProb (fun ω' => tVal ω'.2.1) hExp x.1 x.2) →
              ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
                ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                  augJoin w z' ∈ Hhat i.1 ∧
                  (∀ a : Fin data.k, data.blockOf a = i → z' a = term τ r a) ∧
                  extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                  |dotProduct (lawMean μ - lawMean (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                      (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)))
                      (Ehat.V.mulVec (augJoin w z'))| ≤
                    ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                      costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1))
                        (prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp
                          (fun r' ω' => priorPrefixOf ω'.1 r') (fun ω' => μFam ω'.2.2) ν₀ i pref (node τ r)) μ) := by
      intro pref rep
      by_cases hex : ∃ ω, 0 < ρ ω ∧ priorPrefixOf ω.1 i = pref ∧ ω.1 i = rep
      · obtain ⟨node, term, α, h⟩ := hetaPr_dec i pref rep hex hri
        exact ⟨node, term, α, fun _ => h⟩
      · exact ⟨fun _ _ => ⟨0, pow_pos (by norm_num) _⟩, fun _ _ _ => 0, fun _ _ => 0, fun h => (hex h).elim⟩
    choose nodePr termPr αPr hdecPr using hex_dec
    exact ⟨fun h => nodePr (priorPrefixOf h i) (h i), fun h => termPr (priorPrefixOf h i) (h i),
      fun h => αPr (priorPrefixOf h i) (h i), fun ω hωpos => hdecPr (priorPrefixOf ω.1 i) (ω.1 i) ⟨ω, hωpos, rfl, rfl⟩⟩
  have hcb_sum : ∑ i : Fin data.m, ∑ x, F_ext.p x *
        costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) ≤
      (16000010 : ℝ) * B₀ := by
    let H_fin : Fin (data.m + 1) → Submodule ℝ (Fin (m + data.k) → ℝ) := fun t => Hhat t.1
    have hH_anti : ∀ t₁ t₂ : Fin (data.m + 1), t₁ ≤ t₂ → H_fin t₂ ≤ H_fin t₁ := fun t₁ t₂ hle =>
      augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf hle)
    have hfilt := eq_filtration_stopped_intervals hd le_rfl Ehat hM_ext H_fin hH_anti
      (fun _ _ => true) (fun _ _ _ _ => rfl) (fun i _ => i.succ) (fun _ _ _ _ _ => Iff.rfl)
      (fun i _ => by simp) (fun _ _ _ _ _ hlt => by simp; omega) hν₀
    have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
      dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
    have hfilt' : ∑ i : Fin data.m, ∑ x, F_ext.p x *
          ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
            extGamma Ehat (Hhat (i.1 + 1)) (lawU (extLaw i.castSucc x))) +
           priceEntropy (extLaw i.castSucc x) (extLaw i.succ x)) ≤
        4 * (extGamma Ehat (H_fin 0) (lawU ν₀) - extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀)) +
        16000000 * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := by
      have h1 : ∑ i : Fin data.m, ∑ x, F_ext.p x *
            ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
              extGamma Ehat (Hhat (i.1 + 1)) (lawU (extLaw i.castSucc x))) +
             priceEntropy (extLaw i.castSucc x) (extLaw i.succ x)) =
          ∑ x, F_ext.p x * ∑ i : Fin data.m,
            (if (true : Bool) = true then
              (extGamma Ehat (H_fin i.castSucc) (lawU (extLaw i.castSucc x)) -
                extGamma Ehat (H_fin i.succ) (lawU (extLaw i.castSucc x))) +
              priceEntropy (extLaw i.castSucc x) (extLaw i.succ x) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [H_fin]
      rw [h1]; simp_rw [← hterm_eq]; exact hfilt
    have hrank_sum : ∑ i : Fin data.m, ((Module.finrank ℝ (Hhat i.1) : ℝ) - (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ)) =
        (data.k : ℝ) := by
      have hstep : ∀ i : Fin data.m, (Module.finrank ℝ (Hhat i.1) : ℝ) - (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) =
          (data.r i : ℝ) := fun i => by
        have h1 : Module.finrank ℝ (Hhat i.1) = Module.finrank ℝ (Hhat (i.1 + 1)) + data.r i := by
          dsimp only [Hhat]
          rw [augSubspace_finrank, augSubspace_finrank, augSuffixSubspace_finrank_step data.blockOf i, data.blockCard i]
          omega
        have h2 : (Module.finrank ℝ (Hhat i.1) : ℝ) = (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) + (data.r i : ℝ) := by
          exact_mod_cast h1
        linarith only [h2]
      simp_rw [hstep]; rw [← Nat.cast_sum, ← data.k_eq]
    have hlhs_eq : ∑ i : Fin data.m, ∑ x, F_ext.p x *
          costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (extLaw i.castSucc x) (extLaw i.succ x) =
        (b ^ (-2 : ℤ) + b) * (data.k : ℝ) +
        b * ∑ i : Fin data.m, ∑ x, F_ext.p x *
          ((extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) -
            extGamma Ehat (Hhat (i.1 + 1)) (lawU (extLaw i.castSucc x))) +
           priceEntropy (extLaw i.castSucc x) (extLaw i.succ x)) := by
      symm
      have h1 : (b ^ (-2 : ℤ) + b) * (data.k : ℝ) =
          ∑ i : Fin data.m, ∑ x, F_ext.p x *
            ((b ^ (-2 : ℤ) + b) * ((Module.finrank ℝ (Hhat i.1) : ℝ) - (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ))) := by
        simp_rw [← Finset.sum_mul, F_ext.hp_sum, one_mul, ← Finset.mul_sum, hrank_sum]
      rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold costCb extDelta extG
      generalize (Module.finrank ℝ (Hhat i.1) : ℝ) = f1; generalize (Module.finrank ℝ (Hhat (i.1 + 1)) : ℝ) = f2
      generalize extGamma Ehat (Hhat i.1) (lawU (extLaw i.castSucc x)) = g1
      generalize extGamma Ehat (Hhat (i.1 + 1)) (lawU (extLaw i.castSucc x)) = g2
      generalize priceEntropy (extLaw i.castSucc x) (extLaw i.succ x) = pE; ring
    have hu0 : ∀ j : Fin d, 1 ≤ lawU ν₀ j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg hd_pos.le (add_nonneg (hν₀.1 (j, true)) (hν₀.1 (j, false)))]
    have haug_top : extGamma Ehat (H_fin 0) (lawU ν₀) ≤ extGamma E H (lawU ν₀) := by
      have hEq : H_fin 0 = augSubspace Ksub ⊤ := by
        dsimp only [H_fin, Hhat]; simp only [Fin.val_zero]; rw [augSuffixSubspace_zero]
      rw [hEq]; exact extGamma_aug_le_top hd E hKH S hSH Ymat _ _ hu0
    have haug_bot : extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀) = extGamma E Ksub (lawU ν₀) := by
      have hEq : H_fin (Fin.last data.m) = augSubspace Ksub ⊥ := by
        dsimp only [H_fin, Hhat]; simp only [Fin.val_last]; rw [augSuffixSubspace_last]
      rw [hEq]; exact extGamma_aug_eq_bot hd E Ksub S Ymat _ _ hu0
    have hB₀_eq : B₀ = b ^ (-2 : ℤ) * (q : ℝ) +
        b * (extDelta E H Ksub (lawU ν₀) + ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2)) := by
      dsimp only [B₀]; unfold costCb
      have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
      have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
        have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by rw [← hfr_eq]; exact_mod_cast hfr
        linarith only [this]
      simp_rw [hsub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, F_ext.hp_sum, one_mul]
      have hent_sum : ∑ x, F_ext.p x * (b * priceEntropy ν₀ (μFam x.1.2.2)) =
          b * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [hent_sum]
    rw [hlhs_eq, hB₀_eq]
    have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
    have hΔ_nn : 0 ≤ extDelta E H Ksub (lawU ν₀) := (extGamma_mono_subspace hd E hKH hu0).2
    have hE_nn : 0 ≤ ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (priceEntropy_nonneg hν₀ (hμFam x.1.2.2))
    have hb2_nn : 0 ≤ b ^ (-2 : ℤ) := by positivity
    have hb_le_b2 : b ≤ b ^ (-2 : ℤ) := by
      have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
        rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
        exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
      linarith only [hb1, hb_inv]
    have h1 : (b ^ (-2 : ℤ) + b) * (data.k : ℝ) ≤ 4 * (b ^ (-2 : ℤ) * (q : ℝ)) := by
      calc (b ^ (-2 : ℤ) + b) * (data.k : ℝ)
          ≤ (2 * b ^ (-2 : ℤ)) * (2 * (q : ℝ)) :=
            mul_le_mul (by linarith only [hb_le_b2]) hk_r (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (b ^ (-2 : ℤ) * (q : ℝ)) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfilt' hb0.le
    have h3 : extGamma Ehat (H_fin 0) (lawU ν₀) - extGamma Ehat (H_fin (Fin.last data.m)) (lawU ν₀) ≤
        extDelta E H Ksub (lawU ν₀) := by
      unfold extDelta extG
      have hfr : (Module.finrank ℝ Ksub : ℝ) ≤ (Module.finrank ℝ H : ℝ) := by
        exact_mod_cast Submodule.finrank_mono hKH
      linarith only [haug_top, haug_bot, hfr]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * b)
    have h5 : 0 ≤ b * extDelta E H Ksub (lawU ν₀) := mul_nonneg hb0.le hΔ_nn
    have h6 : 0 ≤ b * ∑ x, F_ext.p x * priceEntropy ν₀ (μFam x.1.2.2) := mul_nonneg hb0.le hE_nn
    have h7 : 0 ≤ b ^ (-2 : ℤ) * (q : ℝ) := mul_nonneg hb2_nn hq_pos.le
    linarith only [h1, h2, h4, h5, h6, h7]
  have hb'_succ_le : ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.succ x ≤
      ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x := by
    have hpt_le : ∀ x, ∑ i : Fin data.m, b' i.succ x ≤ ∑ i : Fin data.m, b' i.castSucc x := fun x => by
      have h1 : (∑ i : Fin data.m, b' i.castSucc x) + b' (Fin.last data.m) x =
          b' 0 x + ∑ i : Fin data.m, b' i.succ x :=
        (Fin.sum_univ_castSucc (fun t => b' t x)).symm.trans (Fin.sum_univ_succ (fun t => b' t x))
      have hlast0 : b' (Fin.last data.m) x = 0 := by
        dsimp only [b']; simp only [Fin.val_last]; exact priorProjNorm_top ..
      have h0_nn : 0 ≤ b' 0 x := priorProjNorm_nonneg ..
      linarith only [h1, hlast0, h0_nn]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpt_le x) (F_ext.hp_nn x)
  have hN_sum : ∑ i : Fin data.m, ∑ x, F_ext.p x *
        (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) + dualNormK E Ksub (lawMean (extLaw i.succ x))) ≤
      10 * (q : ℝ) * N₀ := by
    have hterm_eq : ∀ x, extLaw (Fin.last data.m) x = μFam x.1.2.2 := fun x => by
      dsimp only [extLaw]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
    have h1 : ∀ i : Fin data.m,
        ∑ x, F_ext.p x * (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
          dualNormK E Ksub (lawMean (extLaw i.succ x))) ≤ 2 * N₀ := fun i => by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have ha : ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw i.castSucc x)) ≤
          ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw (Fin.last data.m) x)) :=
        dualNormK_martingale_le hPosDef hM_ext i.castSucc
      have hb : ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw i.succ x)) ≤
          ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (extLaw (Fin.last data.m) x)) :=
        dualNormK_martingale_le hPosDef hM_ext i.succ
      simp_rw [hterm_eq] at ha hb
      dsimp only [N₀]; linarith only [ha, hb]
    have hm_le_5q : (data.m : ℝ) ≤ 5 * (q : ℝ) := by
      have h1' : data.m ≤ 2 * data.k + 1 := data.m_le
      have h2' : data.m ≤ 5 * q := by omega
      exact_mod_cast h2'
    have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (dualNormK_nonneg hPosDef _)
    calc ∑ i : Fin data.m, _ ≤ ∑ _i : Fin data.m, (2 * N₀) := Finset.sum_le_sum fun i _ => h1 i
      _ = (data.m : ℝ) * (2 * N₀) := by simp
      _ ≤ (5 * (q : ℝ)) * (2 * N₀) := mul_le_mul_of_nonneg_right hm_le_5q (by linarith only [hN₀_nn])
      _ = 10 * (q : ℝ) * N₀ := by ring
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_i i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hsplit_p : ∑ i : Fin data.m, ∑ x, F_ext.p x * (b' i.castSucc x + b' i.succ x +
        dualNormK E Ksub (lawMean (extLaw i.castSucc x)) +
        dualNormK E Ksub (lawMean (extLaw i.succ x))) =
      (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
      (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.succ x) +
      (∑ i : Fin data.m, ∑ x, F_ext.p x *
        (dualNormK E Ksub (lawMean (extLaw i.castSucc x)) + dualNormK E Ksub (lawMean (extLaw i.succ x)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit_p] at hsum_all
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd E hb0 hKH hν₀ (hμFam x.1.2.2))
  have hA_mul := mul_le_mul_of_nonneg_left hcb_sum (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ))
  have hcA : ((10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ)) * ((16000010 : ℝ) * B₀) ≤
      ((10 : ℝ) ^ (65 : ℕ) * A_star / Real.sqrt (d : ℝ)) * B₀ := by
    have hnum : (10 : ℝ) ^ (57 : ℕ) * 16000010 * A_star ≤ (10 : ℝ) ^ (65 : ℕ) * A_star := by
      have h1 : (10 : ℝ) ^ (57 : ℕ) * 16000010 ≤ (10 : ℝ) ^ (65 : ℕ) := by norm_num
      exact mul_le_mul_of_nonneg_right h1 (by linarith only [hA1])
    have hrew : ((10 : ℝ) ^ (57 : ℕ) * A_star / Real.sqrt (d : ℝ)) * ((16000010 : ℝ) * B₀) =
        ((10 : ℝ) ^ (57 : ℕ) * 16000010 * A_star / Real.sqrt (d : ℝ)) * B₀ := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)) hB₀_nn
  have hB_mul := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x)) hb'_succ_le) hN_sum)
    (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (610000 : ℕ))
  have hrew_B : (q : ℝ) ^ (610000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
        (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + 10 * (q : ℝ) * N₀) =
      2 * (q : ℝ) ^ (610000 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
      10 * (q : ℝ) ^ (610001 : ℕ) * N₀ := by
    rw [show (610001 : ℕ) = 610000 + 1 from rfl, pow_succ']
    generalize (q : ℝ) ^ (610000 : ℕ) = Q6; ring
  linarith only [hsum_all, hA_mul, hcA, hB_mul, hrew_B]

open Classical in
/-- **Single-list consistent-law dual bound (`prior_single_list_dual_bound`, Section 8.5)**:
for any consistent probability law `ρ` on `(PriorHist × Fin N_T × Fin M_fam)` (every positive-mass `ω`
lies in the closure of distributions where every group `i` passes `PriorPassStage`),
`gameDual B_strat priorPayoff ρ ≤ 0` with `A_dual = 10^{66} * A_star`! -/
theorem prior_single_list_dual_bound {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    (hfr_eq : Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ i u, data.groupOf (eGrp i u) = i)
    (G : Fin K → ℝ) (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) (hν₀_mean : lawMean ν₀ = 0)
    {A_star : ℝ} (hA1 : 1 ≤ A_star)
    {ε_net : ℝ} (hε_pos : 0 < ε_net)
    (hε_small : (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) ≤
      1 / (100 * Real.sqrt (d : ℝ)))
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    (hExp_mono : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m), hExp i ≤ hExp ⟨i.1 + 1, hi⟩)
    (tIdxAt : Fin (data.m + 1) → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T)
    (htIdxAt_val : ∀ k ω J, tVal (tIdxAt k ω J) = stageTime (fun ω' => tVal ω'.2.1) hExp ω J k)
    (htIdxAt_last : ∀ ω J, tIdxAt (Fin.last data.m) ω J = ω.2.1)
    (htIdxAt_ad : ∀ (k : Fin data.m) (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
      (J₁ J₂ : NodeTuple hExp), J₂ k = J₁ k → tIdxAt k.castSucc ω₂ J₂ = tIdxAt k.castSucc ω₁ J₁)
    {ρ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hρ : ρ ∈ ProbSimplex _)
    (hcons :
      let D_adm : ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ) →
          Finset (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) := fun σ =>
        Finset.univ.filter fun ω => ∀ i : Fin data.m,
          let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
            Finset.univ.image fun u : Fin (data.grpCard r) => G ((ω.1 r).1 u)
          let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
            prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
              (fun ω' => μFam ω'.2.2) ν₀ i (priorPrefixOf ω.1 i) (Fin.cast (by rw [hhExp i]) s)
          PriorPassStage hq E Ksub b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev nodeLaw (ω.1 i)
      ∀ ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex _ | ω ∈ D_adm σ}) :
    gameDual (priorStratBall data.grpCard K N_T data.k M_net hExp data.blockOf ((q : ℝ) ^ (10 ^ 7 : ℕ)))
      (priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net ((10 : ℝ) ^ (66 : ℕ) * A_star) hExp) ρ ≤ 0 := by
  classical
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
  let B_strat := priorStratBall data.grpCard K N_T data.k M_net hExp data.blockOf ((q : ℝ) ^ (10 ^ 7 : ℕ))
  let A_dual : ℝ := (10 : ℝ) ^ (66 : ℕ) * A_star
  have hpref_ref : ∀ (r : Fin data.m) (hr : r.1 + 1 < data.m)
      (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam),
      priorPrefixOf ω₂.1 ⟨r.1 + 1, hr⟩ = priorPrefixOf ω₁.1 ⟨r.1 + 1, hr⟩ →
      priorPrefixOf ω₂.1 r = priorPrefixOf ω₁.1 r := fun r hr ω₁ ω₂ hEq =>
    funext fun s => congrFun hEq ⟨s.1, by have := s.2; show s.1 < r.1 + 1; omega⟩
  let F_ext := extHatFiltration ρ hρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r) hpref_ref
  let extLaw : Fin (data.m + 1) →
      ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → (Fin d × Bool → ℝ) := fun t x =>
    if h : t.1 < data.m then
      prescNodeLaw ρ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
        (fun ω' => μFam ω'.2.2) ν₀ ⟨t.1, h⟩ (priorPrefixOf x.1.1 ⟨t.1, h⟩) (x.2 ⟨t.1, h⟩)
    else μFam x.1.2.2
  let b' : Fin (data.m + 1) →
      ((PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) × NodeTuple hExp) → ℝ := fun t x =>
    priorProjNorm E S Ymat data.blockOf t.1 (lawMean (extLaw t x))
  let B₀ : ℝ := ∑ x, F_ext.p x * costCb E b H Ksub ν₀ (μFam x.1.2.2)
  let N₀ : ℝ := ∑ x, F_ext.p x * dualNormK E Ksub (lawMean (μFam x.1.2.2))
  -- Step 1+2: Construct optimal strategy `c_opt ∈ B_strat` achieving `-q^{10^7} ∑_i E[b'_i]`!
  obtain ⟨c_opt, hc_opt_mem, hctrl_val⟩ := prior_single_list_opt_ctrl E S v coord data tVal μFam hμFam hν₀ hExp hExp_mono hρ hpref_ref
  refine (gameDual_le (priorStratBall_props data.grpCard K N_T data.k M_net hExp data.blockOf (by positivity)).1
    (priorStratBall_props data.grpCard K N_T data.k M_net hExp data.blockOf (by positivity)).2.1
    (fun ω => (priorPayoff_cont_conv E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp B_strat
      (priorStratBall_props data.grpCard K N_T data.k M_net hExp data.blockOf (by positivity)).2.2 ω).1)
    ρ hc_opt_mem).trans ?_
  -- Step 3: Extract consistent limit witnesses `etaPr` via `prior_single_list_witness_limit`!
  choose etaPr hetaPr_supp hetaPr_norm hetaPr_pos using
    prior_single_list_witness_limit hd hq E hPosDef b S v coord data eGrp G tVal τ_0 τ_1 μFam hμFam hν₀ ε_net A_star hExp hhExp hρ hcons
  let etaExact : ∀ i : Fin data.m, PriorHist data.grpCard K N_T data.k M_net → Fin N_T → Fin data.k → ℝ :=
    fun i h => etaPr i (priorPrefixOf h i) (h i)
  -- Step 4: Bound the net-approximation difference `decodeEta - etaExact` uniformly by `1 / (100 √d) ≤ (1 / √d) * B₀`!
  have hnet_bound : ∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
        (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a)))) ≤
      (1 / Real.sqrt (d : ℝ)) * B₀ := by
    have hpt_net : ∀ ω, 0 < ρ ω →
        dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a)))) ≤
        (1 / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2) := fun ω hωpos => by
      have hdiff_i : ∀ i : Fin data.m,
          l2Norm (fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) ≤
            Real.sqrt (data.k : ℝ) * ε_net := fun i => by
        have hnet_i := (hetaPr_pos i (priorPrefixOf ω.1 i) (ω.1 i) ⟨ω, hωpos, rfl, rfl⟩).2.2.2.1
        unfold l2Norm l2NormSq
        have hsq : ∑ a : Fin data.k, (decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) ^ 2 ≤
            (data.k : ℝ) * ε_net ^ 2 := by
          calc ∑ a : Fin data.k, (decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) ^ 2
              ≤ ∑ _a : Fin data.k, ε_net ^ 2 := Finset.sum_le_sum fun a _ => by
                rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hnet_i ω.2.1 a) 2
            _ = (data.k : ℝ) * ε_net ^ 2 := by simp
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε_pos.le] at hrt
      have hl2_sum : l2Norm (∑ i : Fin data.m, fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) ≤
          (data.m : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net) := by
        calc _ ≤ ∑ i : Fin data.m, l2Norm (fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) :=
              l2Norm_sum_le _ _
          _ ≤ ∑ _i : Fin data.m, (Real.sqrt (data.k : ℝ) * ε_net) := Finset.sum_le_sum fun i _ => hdiff_i i
          _ = (data.m : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net) := by simp
      have hdot_le_star : ∀ w : Fin m → ℝ, dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec w) ≤ extStarNorm E w := fun w => by
        have hinf : ∀ j : Fin d, |E.V.mulVec w j| ≤ extStarNorm E w := fun j =>
          (extOutputInf_le_iff ((extStarNorm_props E).1 w)).mp
            (le_max_left (extOutputInf (E.V.mulVec w)) (extSeminorm E w)) j
        have hsum_abs : ∑ j : Fin d, |lawMean (μFam ω.2.2) j| ≤ 1 := by
          calc ∑ j : Fin d, |lawMean (μFam ω.2.2) j|
              ≤ ∑ j : Fin d, (μFam ω.2.2 (j, true) + μFam ω.2.2 (j, false)) := Finset.sum_le_sum fun j _ => by
                unfold lawMean; exact (abs_sub _ _).trans_eq (by
                  rw [abs_of_nonneg ((hμFam ω.2.2).1 _), abs_of_nonneg ((hμFam ω.2.2).1 _)])
            _ = ∑ s : Fin d × Bool, μFam ω.2.2 s := by
                rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => by simp
            _ = 1 := (hμFam ω.2.2).2
        calc dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec w)
            ≤ |dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec w)| := le_abs_self _
          _ ≤ ∑ j : Fin d, |lawMean (μFam ω.2.2) j| * |E.V.mulVec w j| := by
              unfold dotProduct; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
          _ ≤ ∑ j : Fin d, |lawMean (μFam ω.2.2) j| * extStarNorm E w :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hinf j) (abs_nonneg _)
          _ = (∑ j : Fin d, |lawMean (μFam ω.2.2) j|) * extStarNorm E w := (Finset.sum_mul ..).symm
          _ ≤ 1 * extStarNorm E w := mul_le_mul_of_nonneg_right hsum_abs ((extStarNorm_props E).1 w)
          _ = extStarNorm E w := one_mul _
      have hstar_bd : extStarNorm E (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a))) ≤
          1 / (100 * Real.sqrt (d : ℝ)) := by
        let vDiff : Fin data.k → ℝ := ∑ i : Fin data.m,
          fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a
        have h1 := hS_norm (Ymat.mulVec vDiff)
        have h2 := prior_Ymat_op_le hq1 hX data hk_le vDiff
        calc extStarNorm E (S (Ymat.mulVec vDiff))
            ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * ((data.m : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hl2_sum (by positivity))) (Real.sqrt_nonneg _))
          _ = (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) := by ring
          _ ≤ 1 / (100 * Real.sqrt (d : ℝ)) := hε_small
      have hcb_ge1 : 1 ≤ costCb E b H Ksub ν₀ (μFam ω.2.2) := by
        unfold costCb
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
          have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by rw [← hfr_eq]; exact_mod_cast hfr
          linarith only [this]
        rw [hsub]
        have hu0 : ∀ j : Fin d, 1 ≤ lawU ν₀ j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg hd_pos.le (add_nonneg (hν₀.1 (j, true)) (hν₀.1 (j, false)))]
        have hΔ_nn : 0 ≤ extDelta E H Ksub (lawU ν₀) := (extGamma_mono_subspace hd E hKH hu0).2
        have hE_nn : 0 ≤ priceEntropy ν₀ (μFam ω.2.2) := priceEntropy_nonneg hν₀ (hμFam ω.2.2)
        have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
          rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
          exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hm1 : 1 ≤ b ^ (-2 : ℤ) * (q : ℝ) := by nlinarith only [hb_inv, hq1_r]
        have hm2 : 0 ≤ b * (extDelta E H Ksub (lawU ν₀) + priceEntropy ν₀ (μFam ω.2.2)) :=
          mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)
        linarith only [hm1, hm2]
      have h100 : 1 / (100 * Real.sqrt (d : ℝ)) ≤ 1 / Real.sqrt (d : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd_pos) (by linarith only [Real.sqrt_pos.mpr hd_pos])
      exact (hdot_le_star _).trans (hstar_bd.trans (h100.trans
        (by have := mul_le_mul_of_nonneg_left hcb_ge1 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (d : ℝ)); linarith only [this])))
    have hB₀_marg : B₀ = ∑ ω, ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2) := by
      dsimp only [B₀, F_ext, extHatFiltration]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h1 : ∑ J : NodeTuple hExp, ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J * costCb E b H Ksub ν₀ (μFam ω.2.2) =
          (∑ J : NodeTuple hExp, hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J) * (ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ => by ring
      rw [h1, hatChainProb_sum_one, one_mul]
    rw [hB₀_marg, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : ρ ω = 0
    · rw [h0, zero_mul, zero_mul, mul_zero]
    · have hpos : 0 < ρ ω := lt_of_le_of_ne (hρ.1 ω) (Ne.symm h0)
      have h1 := mul_le_mul_of_nonneg_left (hpt_net ω hpos) hpos.le
      linarith only [h1, show ρ ω * ((1 / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2)) =
        (1 / Real.sqrt (d : ℝ)) * (ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2)) by ring]
  -- Step 5A: Coarse sum via `prior_single_list_coarse_sum`!
  have hcoarse_sum := prior_single_list_coarse_sum hd hq E hKH hPosDef hfr_eq hb_lo hb1 S hSH hS_norm
    v hvH hv_norm coord hS_mod hX data hk_le eGrp heGrp tVal μFam hμFam hν₀ hA1 hExp hhExp
    tIdxAt htIdxAt_val htIdxAt_last htIdxAt_ad hρ hpref_ref etaPr hetaPr_supp hetaPr_norm
    (fun i pref rep hex hri => (hetaPr_pos i pref rep hex).2.2.2.2.2.2.2 hri)
  -- Step 5B: Delayed-jump sum via `prior_dual_delayed_jumps`!
  have hdelay_sum := prior_dual_delayed_jumps hd hq E hKH hPosDef hfr_eq hb_lo hb1 S hSH hS_norm
    v hvH hv_norm coord hS_mod hX data hk_le hsep_nPre eGrp heGrp G tVal ht01 τ_0 τ_1 ht0 ht1
    μFam hμFam hν₀ hν₀_mean hExp hhExp hExp_mono hρ hpref_ref tIdxAt htIdxAt_val htIdxAt_last htIdxAt_ad
    etaExact (fun i h₁ h₂ h => by
      have hp : priorPrefixOf h₂ i = priorPrefixOf h₁ i := funext fun r => h ⟨r.1, by omega⟩ r.2.le
      dsimp only [etaExact]; rw [hp, h i le_rfl])
    (fun ω hωpos i => by
      have hpos := hetaPr_pos i (priorPrefixOf ω.1 i) (ω.1 i) ⟨ω, hωpos, rfl, rfl⟩
      refine ⟨hpos.1, fun r hr u u' => hpos.2.1 u _ ?_, hpos.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2.1, hpos.2.2.2.2.2.2.1⟩
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, ?_⟩
      rw [dite_eq_left hr]; exact Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩)
  -- Step 6: Combine everything (`hctrl_val`, `hnet_bound`, `hcoarse_sum`, `hdelay_sum`) to show `∑ ω, ρ ω * priorPayoff ... c_opt ≤ 0`!
  have hpayoff_decomp : ∑ ω, ρ ω * priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp ω c_opt =
      (∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
        (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)))))) +
      (∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
        (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a))))) +
      (∑ i : Fin data.m, ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) +
      (∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))))) -
      (A_dual / Real.sqrt (d : ℝ)) * B₀ -
      (q : ℝ) ^ (5000000 : ℕ) * N₀ := by
    have hB₀_marg : B₀ = ∑ ω, ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2) := by
      dsimp only [B₀, F_ext, extHatFiltration]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h1 : ∑ J : NodeTuple hExp, ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J * costCb E b H Ksub ν₀ (μFam ω.2.2) =
          (∑ J : NodeTuple hExp, hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J) * (ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ => by ring
      rw [h1, hatChainProb_sum_one, one_mul]
    have hN₀_marg : N₀ = ∑ ω, ρ ω * dualNormK E Ksub (lawMean (μFam ω.2.2)) := by
      dsimp only [N₀, F_ext, extHatFiltration]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h1 : ∑ J : NodeTuple hExp, ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J * dualNormK E Ksub (lawMean (μFam ω.2.2)) =
          (∑ J : NodeTuple hExp, hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J) * (ρ ω * dualNormK E Ksub (lawMean (μFam ω.2.2))) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ => by ring
      rw [h1, hatChainProb_sum_one, one_mul]
    have heta_marg : ∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i ω.1 ω.2.1)))) =
        (∑ i : Fin data.m, ∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) +
        (∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))))) := by
      have hlift : ∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
            (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i ω.1 ω.2.1)))) =
          ∑ x, F_ext.p x * dotProduct (lawMean (μFam x.1.2.2))
            (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i x.1.1 x.1.2.1)))) := by
        dsimp only [F_ext, extHatFiltration]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have h1 : ∑ J : NodeTuple hExp, ρ ω * hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J *
              dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i ω.1 ω.2.1)))) =
            (∑ J : NodeTuple hExp, hatChainProb (fun ω' => tVal ω'.2.1) hExp ω J) *
              (ρ ω * dotProduct (lawMean (μFam ω.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i ω.1 ω.2.1))))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ => by ring
        rw [h1, hatChainProb_sum_one, one_mul]
      rw [hlift, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, ← mul_add]; congr 1
      let L0 : (Fin data.k → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun z => dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec z)))
          map_add' := fun z₁ z₂ => by rw [Matrix.mulVec_add, map_add, Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun r z => by rw [Matrix.mulVec_smul, map_smul, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply] }
      change L0 (∑ i : Fin data.m, etaExact i x.1.1 x.1.2.1) =
        (∑ i : Fin data.m, L0 (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))) +
        L0 (∑ i : Fin data.m, (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))
      rw [← map_sum, ← map_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by abel
    rw [hB₀_marg, hN₀_marg, add_assoc ((∑ ω, _) + (∑ ω, _)), ← heta_marg]
    have hpt : ∀ ω, priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp ω c_opt =
        dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1))))) +
        dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a)))) +
        dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, etaExact i ω.1 ω.2.1)))) -
        (A_dual / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2) -
        (q : ℝ) ^ (5000000 : ℕ) * dualNormK E Ksub (lawMean (μFam ω.2.2)) := fun ω => by
      dsimp only [priorPayoff]
      have hvec : (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1) +
            decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a) =
          (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => c_opt i (priorPrefixOf ω.1 i) s a) (tVal ω.2.1)) +
          (∑ i : Fin data.m, fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a) +
          (∑ i : Fin data.m, etaExact i ω.1 ω.2.1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => funext fun a => by simp only [Pi.add_apply]; ring
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_add, map_add, map_add, Matrix.mulVec_add, Matrix.mulVec_add,
        dotProduct_add, dotProduct_add]
    simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmulB : ∑ ω, ρ ω * ((A_dual / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam ω.2.2)) =
        (A_dual / Real.sqrt (d : ℝ)) * ∑ ω, ρ ω * costCb E b H Ksub ν₀ (μFam ω.2.2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
    have hmulN : ∑ ω, ρ ω * ((q : ℝ) ^ (5000000 : ℕ) * dualNormK E Ksub (lawMean (μFam ω.2.2))) =
        (q : ℝ) ^ (5000000 : ℕ) * ∑ ω, ρ ω * dualNormK E Ksub (lawMean (μFam ω.2.2)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by generalize (q : ℝ) ^ (5000000 : ℕ) = Q5; ring
    rw [hmulB, hmulN]
  change _ = -(q : ℝ) ^ (10 ^ 7 : ℕ) * ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x at hctrl_val
  rw [hpayoff_decomp, hctrl_val]
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (costCb_nonneg hd E hb0 hKH hν₀ (hμFam x.1.2.2))
  have hN₀_nn : 0 ≤ N₀ := Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (dualNormK_nonneg hPosDef _)
  have hb'_nn : 0 ≤ ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (F_ext.hp_nn x) (priorProjNorm_nonneg ..)
  have hcoef_B : (1 + (10 : ℝ) ^ (65 : ℕ) * A_star + (10 : ℝ) ^ (42 : ℕ)) / Real.sqrt (d : ℝ) ≤ A_dual / Real.sqrt (d : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    dsimp only [A_dual]; nlinarith only [hA1]
  have hB_tot : (1 / Real.sqrt (d : ℝ)) * B₀ + ((10 : ℝ) ^ (65 : ℕ) * A_star / Real.sqrt (d : ℝ)) * B₀ +
        ((10 : ℝ) ^ (42 : ℕ) / Real.sqrt (d : ℝ)) * B₀ ≤ (A_dual / Real.sqrt (d : ℝ)) * B₀ := by
    have hrew : (1 / Real.sqrt (d : ℝ)) * B₀ + ((10 : ℝ) ^ (65 : ℕ) * A_star / Real.sqrt (d : ℝ)) * B₀ +
          ((10 : ℝ) ^ (42 : ℕ) / Real.sqrt (d : ℝ)) * B₀ =
        ((1 + (10 : ℝ) ^ (65 : ℕ) * A_star + (10 : ℝ) ^ (42 : ℕ)) / Real.sqrt (d : ℝ)) * B₀ := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hcoef_B hB₀_nn
  have hcoef_b' : 2 * (q : ℝ) ^ (610000 : ℕ) + (q : ℝ) ^ (650000 : ℕ) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) := by
    have hp1 : (q : ℝ) ^ (610000 : ℕ) ≤ (q : ℝ) ^ (650000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    calc 2 * (q : ℝ) ^ (610000 : ℕ) + (q : ℝ) ^ (650000 : ℕ)
        ≤ 3 * (q : ℝ) ^ (650000 : ℕ) := by linarith only [hp1]
      _ ≤ (q : ℝ) * (q : ℝ) ^ (650000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
      _ = (q : ℝ) ^ (650001 : ℕ) := by rw [show (650001 : ℕ) = 650000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 650000).symm
      _ ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
  have hcoef_N : 10 * (q : ℝ) ^ (610001 : ℕ) + (q : ℝ) ^ (650000 : ℕ) ≤ (q : ℝ) ^ (5000000 : ℕ) := by
    have hp1 : (q : ℝ) ^ (610001 : ℕ) ≤ (q : ℝ) ^ (650000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    calc 10 * (q : ℝ) ^ (610001 : ℕ) + (q : ℝ) ^ (650000 : ℕ)
        ≤ 11 * (q : ℝ) ^ (650000 : ℕ) := by linarith only [hp1]
      _ ≤ (q : ℝ) * (q : ℝ) ^ (650000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
      _ = (q : ℝ) ^ (650001 : ℕ) := by rw [show (650001 : ℕ) = 650000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 650000).symm
      _ ≤ (q : ℝ) ^ (5000000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
  have hb'_tot := mul_le_mul_of_nonneg_right hcoef_b' hb'_nn
  have hN_tot := mul_le_mul_of_nonneg_right hcoef_N hN₀_nn
  rw [add_mul] at hb'_tot hN_tot
  change ∑ i : Fin data.m, ∑ x, F_ext.p x *
      dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))) ≤
    ((10 : ℝ) ^ (65 : ℕ) * A_star / Real.sqrt (d : ℝ)) * B₀ +
    2 * (q : ℝ) ^ (610000 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
    10 * (q : ℝ) ^ (610001 : ℕ) * N₀ at hcoarse_sum
  change ∑ x, F_ext.p x *
      dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
        (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) ≤
    ((10 : ℝ) ^ (42 : ℕ) / Real.sqrt (d : ℝ)) * B₀ +
    (q : ℝ) ^ (650000 : ℕ) * ((∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) + N₀) at hdelay_sum
  rw [mul_add] at hdelay_sum
  have hsum3 :
      (∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
        (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a))))) +
      (∑ i : Fin data.m, ∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) +
      (∑ x, F_ext.p x *
        dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
          (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))))) ≤
      (A_dual / Real.sqrt (d : ℝ)) * B₀ +
      (q : ℝ) ^ (10 ^ 7 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
      (q : ℝ) ^ (5000000 : ℕ) * N₀ := by
    have hL := add_le_add (add_le_add hnet_bound hcoarse_sum) hdelay_sum
    have hR := add_le_add (add_le_add hB_tot hb'_tot) hN_tot
    refine hL.trans (le_trans (le_of_eq ?_) hR)
    ring
  rw [neg_mul]
  have hrearr :
      -((q : ℝ) ^ (10 ^ 7 : ℕ) * ∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
        (∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a))))) +
        (∑ i : Fin data.m, ∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) +
        (∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2))))))) -
        (A_dual / Real.sqrt (d : ℝ)) * B₀ -
        (q : ℝ) ^ (5000000 : ℕ) * N₀ =
      ((∑ ω, ρ ω * dotProduct (lawMean (μFam ω.2.2))
          (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => decodeEta M_net ε_net (ω.1 i).2 ω.2.1 a - etaExact i ω.1 ω.2.1 a))))) +
        (∑ i : Fin data.m, ∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))) +
        (∑ x, F_ext.p x *
          dotProduct (lawMean (μFam x.1.2.2)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            (etaExact i x.1.1 x.1.2.1 - etaExact i x.1.1 (tIdxAt ⟨i.1 + 1, by omega⟩ x.1 x.2)))))))) -
      ((A_dual / Real.sqrt (d : ℝ)) * B₀ +
        (q : ℝ) ^ (10 ^ 7 : ℕ) * (∑ i : Fin data.m, ∑ x, F_ext.p x * b' i.castSucc x) +
        (q : ℝ) ^ (5000000 : ℕ) * N₀) := by ring
  rw [hrearr]
  exact sub_nonpos.mpr hsum3

/-! ### Part 3F: Sequential History Realization (`prior_realize_history`) and Single-List Finite-Family Theorem (`prior_single_list_finite_M`) -/

/-- **Sequential history realization (`prior_realize_history`, Section 8.3–8.4)**:
given ANY law `σ ∈ ProbSimplex Ω` and ANY control strategy `c ∈ B_strat`, sequentially invokes
`action_modified_profiles` and `prior_group_realize` for `i = 0, ..., data.m - 1` to produce a complete
history `h : PriorHist` AND per-group `GroupWitness`es `W i` (for the action-modified profiles `qTilde i`)
such that EVERY group `i` satisfies `PriorPassStage` under `prescNodeLaw σ`! -/
private theorem prior_realize_history {d m q nList K N_T M_net M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (aRow : ℕ+ → Fin nList → ℝ) (haRow : ∀ p l, |aRow p l| ≤ 1) (haRow1 : ∀ l, aRow 1 l = 1)
    (z : ℕ+ → Fin nList → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin nList => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ i u, data.groupOf (eGrp i u) = i)
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : ∀ i : Fin data.m, 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    (tVal : Fin N_T → ℝ) (ht01 : ∀ τ, 0 ≤ tVal τ ∧ tVal τ ≤ 1)
    (τ_0 τ_1 : Fin N_T) (ht0 : tVal τ_0 = 0) (ht1 : tVal τ_1 = 1)
    (μFam : Fin M_fam → (Fin d × Bool → ℝ)) (hμFam : ∀ r, IsProbVec (μFam r))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀)
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star)
    {ε_net : ℝ} (hε_pos : 0 < ε_net)
    (hM_net : (q : ℝ) ^ (102000 : ℕ) ≤ (M_net : ℝ) * ε_net)
    (hExp : Fin data.m → ℕ) (hhExp : ∀ i, hExp i = priorMeshExp q (data.nPre i))
    {σ : (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → ℝ}
    (hσ : σ ∈ ProbSimplex _)
    {c : PriorStrat data.grpCard K N_T data.k M_net hExp}
    (hc_mem : c ∈ priorStratBall data.grpCard K N_T data.k M_net hExp data.blockOf ((q : ℝ) ^ (10 ^ 7 : ℕ))) :
    ∃ (h : PriorHist data.grpCard K N_T data.k M_net),
      (∀ i : Fin data.m,
        let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
          Finset.univ.image fun u : Fin (data.grpCard r) => G ((h r).1 u)
        let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
          prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
            (fun ω' => μFam ω'.2.2) ν₀ i (priorPrefixOf h i) (Fin.cast (by rw [hhExp i]) s)
        PriorPassStage hq E Ksub b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev nodeLaw (h i)) ∧
      (∀ i : Fin data.m,
        let actCtrl : Fin data.m → ℝ → Fin data.k → ℝ := fun l t a =>
          hatControl (priorMeshExp q (data.nPre l)) (fun s => c l (priorPrefixOf h l) (Fin.cast (by rw [hhExp l]) s) a) t -
          hatControl (priorMeshExp q (data.nPre l)) (fun s => c l (priorPrefixOf h l) (Fin.cast (by rw [hhExp l]) s) a) 0
        let qTilde : Fin (data.grpCard i) → ℝ → ℝ := fun u t =>
          t + (∑' l : ℕ+, z l (eGrp i u) * γ l t) +
          ∑ a : Fin data.k, data.R (eGrp i u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a)
        (∀ t, 0 ≤ t → t ≤ 1 → ∀ c' : Fin q,
          |∑ u : Fin (data.grpCard i), ((if G ((h i).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
            (data.E c' (eGrp i u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (1020 : ℕ)) ∧
        (∀ t, 0 ≤ t → t ≤ 1 → ∀ p : ℕ+,
          |∑ u : Fin (data.grpCard i), ((if G ((h i).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p (eGrp i u)| ≤
            (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
        (∀ τ a, |((∑ u : Fin (data.grpCard i), ((if G ((h i).1 u) ≤ tVal τ then (1 : ℝ) else 0) - qTilde u (tVal τ)) *
              data.Z a (eGrp i u))) - decodeEta M_net ε_net (h i).2 τ a| ≤ ε_net) ∧
        (∀ t, 0 ≤ t → t ≤ 1 →
          l2Norm (fun a : Fin data.k =>
            ∑ u : Fin (data.grpCard i), ((if G ((h i).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp i u)) ≤
            (q : ℝ) ^ (102000 : ℕ))) := by
  classical
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  -- Monotonicity of `data.nPre` from `hsep_nPre`:
  have hnPre_mono : ∀ i₁ i₂ : Fin data.m, i₁.1 ≤ i₂.1 → data.nPre i₁ ≤ data.nPre i₂ := by
    intro i₁ i₂ hle
    have hstep : ∀ (g : ℕ) (b' : Fin data.m), b'.1 = i₁.1 + g → data.nPre i₁ ≤ data.nPre b' := by
      intro g
      induction g with
      | zero => intro b' hb'; have : b' = i₁ := Fin.ext (by omega); rw [this]
      | succ g ih =>
        intro b' hb'
        have hi' : b'.1 - 1 < data.m := by have := b'.2; omega
        have h1 := ih ⟨b'.1 - 1, hi'⟩ (by show b'.1 - 1 = i₁.1 + g; omega)
        have h2 := hsep_nPre ⟨b'.1 - 1, hi'⟩ (by show b'.1 - 1 + 1 < data.m; have := b'.2; omega)
        have hEq : (⟨b'.1 - 1 + 1, by show b'.1 - 1 + 1 < data.m; have := b'.2; omega⟩ : Fin data.m) = b' :=
          Fin.ext (by show b'.1 - 1 + 1 = b'.1; omega)
        rw [hEq] at h2
        have hq_le1 : (q : ℝ) ^ (-10000000000 : ℤ) ≤ 1 := by
          rw [show (-10000000000 : ℤ) = -((10000000000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1))
        have h3 : (data.nPre ⟨b'.1 - 1, hi'⟩ : ℝ) ≤ (data.nPre b' : ℝ) :=
          h2.trans ((mul_le_mul_of_nonneg_right hq_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _))
        exact h1.trans (by exact_mod_cast h3)
    exact hstep (i₂.1 - i₁.1) i₂ (by omega)
  -- Helper: separation ratio `1 / nPre i < q^{-6000} / nPre r` for all `r < i`:
  have hsep_ratio : ∀ (r i : Fin data.m), r.1 < i.1 →
      1 / (data.nPre i : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre r : ℝ) := by
    intro r i hri
    have hn_sep : (data.nPre r : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre i : ℝ) := by
      have h1 := hsep_nPre r (by have := i.2; omega)
      have h2 : (data.nPre ⟨r.1 + 1, by have := i.2; omega⟩ : ℝ) ≤ (data.nPre i : ℝ) := by
        exact_mod_cast hnPre_mono ⟨r.1 + 1, by have := i.2; omega⟩ i (by show r.1 + 1 ≤ i.1; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hnr_pos : (0 : ℝ) < (data.nPre r : ℝ) := by exact_mod_cast data.nPre_pos r
    have hni_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
    rw [div_lt_div_iff₀ hni_pos hnr_pos, one_mul]
    have hlt_pow : (q : ℝ) ^ (-10000000000 : ℤ) < (q : ℝ) ^ (-6000 : ℤ) :=
      zpow_lt_zpow_right₀ (by exact_mod_cast hq2) (by norm_num)
    exact lt_of_le_of_lt hn_sep (mul_lt_mul_of_pos_right hlt_pow hni_pos)
  -- Recursive construction over prefix length `k ≤ data.m`!
  let StepProp (k : ℕ) (hk : k ≤ data.m) (pref : ∀ r : Fin k, PriorReply (data.grpCard ⟨r.1, by omega⟩) K N_T data.k M_net) : Prop :=
    ∀ r : Fin k,
      let rF : Fin data.m := ⟨r.1, by have := r.2; omega⟩
      let prefR : PriorPrefix data.grpCard K N_T data.k M_net rF := fun s => pref ⟨s.1, by have := r.2; have := s.2; dsimp only [rF] at *; omega⟩
      let B_prev : Finset ℝ := (Finset.univ.filter fun r' : Fin data.m => r'.1 < rF.1).biUnion fun r' =>
        if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅
      let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre rF)) → (Fin d × Bool → ℝ) := fun s =>
        prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun l ω' => priorPrefixOf ω'.1 l)
          (fun ω' => μFam ω'.2.2) ν₀ rF prefR (Fin.cast (by rw [hhExp rF]) s)
      let actCtrl : Fin (r.1 + 1) → ℝ → Fin data.k → ℝ := fun l t a =>
        let lF : Fin data.m := ⟨l.1, by have := r.2; have := l.2; omega⟩
        let prefL : PriorPrefix data.grpCard K N_T data.k M_net lF := fun s => pref ⟨s.1, by have := r.2; have := l.2; have := s.2; dsimp only [lF] at *; omega⟩
        hatControl (priorMeshExp q (data.nPre lF)) (fun s => c lF prefL (Fin.cast (by rw [hhExp lF]) s) a) t -
        hatControl (priorMeshExp q (data.nPre lF)) (fun s => c lF prefL (Fin.cast (by rw [hhExp lF]) s) a) 0
      let qTilde : Fin (data.grpCard rF) → ℝ → ℝ := fun u t =>
        t + (∑' l : ℕ+, z l (eGrp rF u) * γ l t) +
        ∑ a : Fin data.k, data.R (eGrp rF u) a * ∑ l : Fin (r.1 + 1), actCtrl l t a
      PriorPassStage hq E Ksub b S v coord data rF (eGrp rF) G tVal τ_0 τ_1 ε_net A_star B_prev nodeLaw (pref r) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ c' : Fin q,
        |∑ u : Fin (data.grpCard rF), ((if G ((pref r).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
          (data.E c' (eGrp rF u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (1020 : ℕ)) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ p : ℕ+,
        |∑ u : Fin (data.grpCard rF), ((if G ((pref r).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p (eGrp rF u)| ≤
          (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
      (∀ τ a, |((∑ u : Fin (data.grpCard rF), ((if G ((pref r).1 u) ≤ tVal τ then (1 : ℝ) else 0) - qTilde u (tVal τ)) *
            data.Z a (eGrp rF u))) - decodeEta M_net ε_net (pref r).2 τ a| ≤ ε_net) ∧
      (∀ t, 0 ≤ t → t ≤ 1 →
        l2Norm (fun a : Fin data.k =>
          ∑ u : Fin (data.grpCard rF), ((if G ((pref r).1 u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp rF u)) ≤
          (q : ℝ) ^ (102000 : ℕ))
  have hbuild : ∀ (k : ℕ) (hk : k ≤ data.m),
      ∃ pref : ∀ r : Fin k, PriorReply (data.grpCard ⟨r.1, by omega⟩) K N_T data.k M_net, StepProp k hk pref := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun r => r.elim0, fun r => r.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨pref, hpref⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin data.m := ⟨k, hk⟩
      let prefI : PriorPrefix data.grpCard K N_T data.k M_net i := fun s => pref s
      let B_prev : Finset ℝ := (Finset.univ.filter fun r' : Fin data.m => r'.1 < i.1).biUnion fun r' =>
        if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅
      -- Prove `hB_sparse`: each earlier group `r' < i` puts at most 1 mark in any `[a, b]` of length `≤ 1 / nPre i`!
      have hB_sparse : ∀ a b : ℝ, b - a ≤ 1 / (data.nPre i : ℝ) →
          (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ 4 * q + 1 := by
        intro a b hab
        have hsub : B_prev.filter (fun x => a ≤ x ∧ x ≤ b) ⊆
            (Finset.univ.filter fun r' : Fin data.m => r'.1 < i.1).biUnion fun r' =>
              (if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅).filter
                fun x => a ≤ x ∧ x ≤ b := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hax⟩
          rcases Finset.mem_biUnion.mp hxB with ⟨r', hr', hximg⟩
          exact Finset.mem_biUnion.mpr ⟨r', hr', Finset.mem_filter.mpr ⟨hximg, hax⟩⟩
        have hcard_each : ∀ r' ∈ Finset.univ.filter (fun r' : Fin data.m => r'.1 < i.1),
            ((if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅).filter
              fun x => a ≤ x ∧ x ≤ b).card ≤ 1 := fun r' hr' => by
          have hr_lt : r'.1 < k := (Finset.mem_filter.mp hr').2
          rw [dite_eq_left hr_lt, Finset.card_le_one]
          intro x₁ hx₁ x₂ hx₂
          rcases Finset.mem_filter.mp hx₁ with ⟨himg₁, ha₁, hb₁⟩
          rcases Finset.mem_filter.mp hx₂ with ⟨himg₂, ha₂, hb₂⟩
          rcases Finset.mem_image.mp himg₁ with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp himg₂ with ⟨u₂, _, rfl⟩
          by_contra hne
          have hu_ne : u₁ ≠ u₂ := fun h => hne (by rw [h])
          have hmut := (hpref ⟨r'.1, hr_lt⟩).1.2.2.1 u₁ u₂ hu_ne
          have hdist : |G ((pref ⟨r'.1, hr_lt⟩).1 u₁) - G ((pref ⟨r'.1, hr_lt⟩).1 u₂)| ≤ b - a :=
            abs_le.mpr ⟨by linarith only [ha₁, hb₂], by linarith only [ha₂, hb₁]⟩
          have hrat := hsep_ratio r' i hr_lt
          linarith only [hmut, hdist, hab, hrat]
        calc (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card
            ≤ ((Finset.univ.filter fun r' : Fin data.m => r'.1 < i.1).biUnion fun r' =>
                (if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅).filter
                  fun x => a ≤ x ∧ x ≤ b).card := Finset.card_le_card hsub
          _ ≤ ∑ r' ∈ Finset.univ.filter (fun r' : Fin data.m => r'.1 < i.1),
                ((if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅).filter
                  fun x => a ≤ x ∧ x ≤ b).card := Finset.card_biUnion_le
          _ ≤ ∑ _r' ∈ Finset.univ.filter (fun r' : Fin data.m => r'.1 < i.1), 1 := Finset.sum_le_sum hcard_each
          _ = (Finset.univ.filter fun r' : Fin data.m => r'.1 < i.1).card := by simp
          _ ≤ data.m := (Finset.card_filter_le _ _).trans_eq (by simp)
          _ ≤ 2 * data.k + 1 := data.m_le
          _ ≤ 4 * q + 1 := by omega
      -- Build controls `uCtrl` for `l ≤ i` from `c`:
      let uCtrl : ∀ l : Fin data.m, Fin (2 ^ priorMeshExp q (data.nPre l)) → Fin data.k → ℝ := fun l s =>
        if hl : l.1 ≤ k then
          c l (fun r => pref ⟨r.1, by have := r.2; omega⟩) (Fin.cast (by rw [hhExp l]) s)
        else 0
      have huCtrl_norm : ∀ l s, l2Norm (uCtrl l s) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) := fun l s => by
        dsimp only [uCtrl]; split_ifs with hl
        · exact (hc_mem l _ _).2
        · rw [show l2Norm (0 : Fin data.k → ℝ) = 0 by simp [l2Norm, l2NormSq]]; positivity
      have hm_sub : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => z l (eGrp i u) ≠ 0)).card : ℝ) ≤ m_l l := fun l => by
        refine (max_le_max_left 1 ?_).trans (hm_ge l)
        have hcard_le : (Finset.univ.filter (fun u : Fin (data.grpCard i) => z l (eGrp i u) ≠ 0)).card ≤
            (Finset.univ.filter (fun j : Fin nList => z l j ≠ 0)).card :=
          Finset.card_le_card_of_injOn (eGrp i)
            (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => (eGrp i).injective h)
        exact_mod_cast hcard_le
      obtain ⟨zNew, γNew, mNew, cNew, hzNew, hγNew0, hγNew1, hmNew, hcNew_nn, hγNew_bd, hcNew_sum, hcNew_le, hqT_eq, hqT_slope⟩ :=
        action_modified_profiles hq data hk_le hnPre_mono i (eGrp i) (heGrp i)
          (fun l u => z l (eGrp i u)) (fun l u => hz l (eGrp i u)) γ m_l c_l hγ0 hγ1 hm_sub hc_nn hγ_bound hc_sum hc_le
          uCtrl huCtrl_norm
      let actCtrl_fn : Fin data.m → ℝ → Fin data.k → ℝ := fun l t a =>
        hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) t -
        hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) 0
      let qTilde_fn : Fin (data.grpCard i) → ℝ → ℝ := fun u t =>
        t + (∑' l : ℕ+, z l (eGrp i u) * γ l t) +
        ∑ a : Fin data.k, data.R (eGrp i u) a *
          (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl_fn l t a)
      let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
        prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun l ω' => priorPrefixOf ω'.1 l)
          (fun ω' => μFam ω'.2.2) ν₀ i prefI (Fin.cast (by rw [hhExp i]) s)
      have hnodeLaw : ∀ s, IsProbVec (nodeLaw s) := fun s =>
        isProbVec_prescNodeLaw hσ _ _ _ (fun ω' => hμFam ω'.2.2) hν₀ i prefI _
      -- Apply `prior_group_realize` to obtain `W : GroupWitness`!
      obtain ⟨W⟩ := prior_group_realize hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm v hvH hv_norm coord hS_mod
        data hk_le i (eGrp i) (heGrp i) hK hG_pos (hK_fine i) B_prev hB_sparse
        (fun p u => aRow p (eGrp i u)) (fun p u => haRow p (eGrp i u)) (fun u => haRow1 (eGrp i u))
        zNew hzNew γNew mNew cNew hγNew0 hγNew1 hmNew hcNew_nn hγNew_bd hcNew_sum hcNew_le
        qTilde_fn hqT_eq hqT_slope nodeLaw hnodeLaw hIH hA1 hA_ge
      -- Build exact `eta : Fin N_T → Fin data.k → ℝ` and quantize via `exists_quantized_eta`!
      let eta : Fin N_T → Fin data.k → ℝ := fun τ a =>
        ∑ u : Fin (data.grpCard i), ((if G (W.idx u) ≤ tVal τ then (1 : ℝ) else 0) - qTilde_fn u (tVal τ)) * data.Z a (eGrp i u)
      have hni_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
      have heta0 : ∀ a, eta τ_0 a = 0 := fun a => by
        dsimp only [eta]; rw [ht0]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hpos_G : 0 < G (W.idx u) := lt_of_lt_of_le (by positivity) (W.sep_end u).1
        have hq0 : qTilde_fn u 0 = 0 := by
          have h := hqT_eq u 0 le_rfl zero_le_one
          dsimp only at h
          dsimp only [qTilde_fn, actCtrl_fn]; rw [h]; simp [hγNew0]
        rw [ite_eq_right (not_le.mpr hpos_G), hq0, sub_self, zero_mul]
      have heta1 : ∀ a, eta τ_1 a = 0 := fun a => by
        dsimp only [eta]; rw [ht1]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hle_G : G (W.idx u) ≤ 1 := (W.sep_end u).2.trans (by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) := by positivity
          linarith only [this])
        have hq1_t : qTilde_fn u 1 = 1 := by
          have h := hqT_eq u 1 zero_le_one le_rfl
          dsimp only at h
          dsimp only [qTilde_fn, actCtrl_fn]; rw [h]; simp [hγNew1]
        rw [ite_eq_left hle_G, hq1_t, sub_self, zero_mul]
      have heta_coord : ∀ τ a, |eta τ a| ≤ (M_net : ℝ) * ε_net := fun τ a => by
        have h1 : |eta τ a| ≤ l2Norm (eta τ) := by
          unfold l2Norm l2NormSq; rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
        exact h1.trans ((W.eta_norm (tVal τ) (ht01 τ).1 (ht01 τ).2).trans hM_net)
      obtain ⟨etaRec, hrec0, hrec1, hrec_net⟩ := exists_quantized_eta M_net hε_pos eta heta_coord τ_0 τ_1 heta0 heta1
      -- Extend `pref` by `(W.idx, etaRec)` at index `k`!
      let prefNext : ∀ r : Fin (k + 1), PriorReply (data.grpCard ⟨r.1, by omega⟩) K N_T data.k M_net :=
        fun r => if h : r.1 < k then pref ⟨r.1, h⟩
          else cast (congrArg (fun j => PriorReply (data.grpCard j) K N_T data.k M_net)
            (Fin.ext (by show k = r.1; have := r.2; omega))) (W.idx, etaRec)
      have hprefNext_lt : ∀ (j : ℕ) (hj : j < k),
          prefNext ⟨j, by omega⟩ = pref ⟨j, hj⟩ := fun j hj => by
        dsimp only [prefNext]; rw [dite_eq_left hj]
      have hprefNext_last : prefNext ⟨k, Nat.lt_succ_self k⟩ = (W.idx, etaRec) := by
        dsimp only [prefNext]; rw [dite_eq_right (lt_irrefl k)]; rfl
      refine ⟨prefNext, ?_⟩
      intro r
      rcases r with ⟨rv, hrv⟩
      by_cases hrv_lt : rv < k
      · -- At `rv < k`: unchanged from `hpref ⟨rv, hrv_lt⟩`!
        let r0 : Fin k := ⟨rv, hrv_lt⟩
        have hStep_r0 := hpref r0
        dsimp only [StepProp] at hStep_r0 ⊢
        have hprefR_eq : (fun s : Fin (⟨rv, by omega⟩ : Fin data.m).1 =>
              prefNext ⟨s.1, by have := s.2; dsimp only at *; omega⟩) =
            (fun s : Fin (⟨rv, by omega⟩ : Fin data.m).1 =>
              pref ⟨s.1, by have := s.2; dsimp only at *; omega⟩) :=
          funext fun s => hprefNext_lt s.1 (lt_trans s.2 hrv_lt)
        have hB_r0 : ((Finset.univ.filter fun r' : Fin data.m => r'.1 < rv).biUnion fun r' =>
            if hr' : r'.1 < k + 1 then Finset.univ.image fun u : Fin (data.grpCard r') => G ((prefNext ⟨r'.1, hr'⟩).1 u) else ∅) =
            ((Finset.univ.filter fun r' : Fin data.m => r'.1 < rv).biUnion fun r' =>
            if hr' : r'.1 < k then Finset.univ.image fun u : Fin (data.grpCard r') => G ((pref ⟨r'.1, hr'⟩).1 u) else ∅) := by
          refine Finset.biUnion_congr rfl fun r' hr' => ?_
          have hlt : r'.1 < k := lt_trans (Finset.mem_filter.mp hr').2 hrv_lt
          rw [dite_eq_left (by omega : r'.1 < k + 1), dite_eq_left hlt, hprefNext_lt r'.1 hlt]
        have hact_eq : ∀ (l : Fin (rv + 1)),
            (fun s : Fin (⟨l.1, by have := l.2; omega⟩ : Fin data.m).1 =>
              prefNext ⟨s.1, by have := l.2; have := s.2; dsimp only at *; omega⟩) =
            (fun s : Fin (⟨l.1, by have := l.2; omega⟩ : Fin data.m).1 =>
              pref ⟨s.1, by have := l.2; have := s.2; dsimp only at *; omega⟩) := fun l =>
          funext fun s => hprefNext_lt s.1 (by have := l.2; have := s.2; dsimp only at *; omega)
        have hrep_eq : prefNext ⟨rv, hrv⟩ = pref r0 := hprefNext_lt rv hrv_lt
        rw [hrep_eq, hprefR_eq, hB_r0]
        simp_rw [hact_eq]
        exact hStep_r0
      · -- At `rv = k` (the newly built group `i`):
        have hrv_eq : rv = k := by omega
        subst rv
        have hpref_sub : (fun s : Fin i.1 => prefNext ⟨s.1, by have := s.2; dsimp only [i] at *; omega⟩) = prefI := by
          funext s; exact hprefNext_lt s.1 s.2
        have hB_eq' : ((Finset.univ.filter fun r' : Fin data.m => r'.1 < i.1).biUnion fun r' =>
            if hr' : r'.1 < k + 1 then Finset.univ.image fun u : Fin (data.grpCard r') => G ((prefNext ⟨r'.1, hr'⟩).1 u) else ∅) = B_prev := by
          refine Finset.biUnion_congr rfl fun r' hr' => ?_
          have hlt : r'.1 < k := (Finset.mem_filter.mp hr').2
          have hlt1 : r'.1 < k + 1 := by omega
          rw [dite_eq_left hlt1, dite_eq_left hlt, hprefNext_lt r'.1 hlt]
        have hqT_eq' : ∀ u t,
            (t + (∑' l : ℕ+, z l (eGrp i u) * γ l t) +
              ∑ a : Fin data.k, data.R (eGrp i u) a * ∑ l : Fin (k + 1),
                (hatControl (priorMeshExp q (data.nPre ⟨l.1, by have := l.2; omega⟩))
                  (fun s => c ⟨l.1, by have := l.2; omega⟩
                    (fun r' => prefNext ⟨r'.1, by have hl := l.2; have hr : r'.1 < l.1 := r'.2; omega⟩)
                    (Fin.cast (by rw [hhExp ⟨l.1, by have := l.2; omega⟩]) s) a) t -
                 hatControl (priorMeshExp q (data.nPre ⟨l.1, by have := l.2; omega⟩))
                  (fun s => c ⟨l.1, by have := l.2; omega⟩
                    (fun r' => prefNext ⟨r'.1, by have hl := l.2; have hr : r'.1 < l.1 := r'.2; omega⟩)
                    (Fin.cast (by rw [hhExp ⟨l.1, by have := l.2; omega⟩]) s) a) 0)) =
            qTilde_fn u t := fun u t => by
          dsimp only [qTilde_fn, actCtrl_fn]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
          refine Finset.sum_bij (fun (l : Fin (k + 1)) _ => (⟨l.1, by have := l.2; omega⟩ : Fin data.m))
            (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := l.2; dsimp only [i]; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l hl => ⟨⟨l.1, by have := (Finset.mem_filter.mp hl).2; dsimp only [i] at this; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun l _ => ?_)
          have hl_le : l.1 ≤ k := by have := l.2; omega
          have huc : ∀ s, uCtrl ⟨l.1, by have := l.2; omega⟩ s a =
              c ⟨l.1, by have := l.2; omega⟩
                (fun r' => prefNext ⟨r'.1, by have hl := l.2; have hr : r'.1 < l.1 := r'.2; omega⟩)
                (Fin.cast (by rw [hhExp ⟨l.1, by have := l.2; omega⟩]) s) a := fun s => by
            dsimp only [uCtrl]; rw [dite_eq_left hl_le]
            congr 2; funext r'; exact (hprefNext_lt r'.1 (by have hl := l.2; have hr : r'.1 < l.1 := r'.2; omega)).symm
          simp_rw [huc]
        -- Linear arc variation for `eta`:
        have heta_lin : ∀ τa τb : Fin N_T, tVal τa ≤ tVal τb →
            l2Norm (fun a => (eta τb a - eta τa a) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb),
                data.Z a (eGrp i u)) ≤
            (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa) := by
          intro τa τb hab
          have hvec_eq : (fun a => (eta τb a - eta τa a) -
                ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb),
                  data.Z a (eGrp i u)) =
              ∑ u : Fin (data.grpCard i), (-(qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa))) • (fun a => data.Z a (eGrp i u)) := by
            ext a; dsimp only [eta]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.sum_sub_distrib]
            have hind : ∀ u : Fin (data.grpCard i),
                (if G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0) - (if G (W.idx u) ≤ tVal τa then (1 : ℝ) else 0) =
                if tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb then 1 else 0 := fun u => by
              by_cases ha : G (W.idx u) ≤ tVal τa
              · have hb : G (W.idx u) ≤ tVal τb := ha.trans hab
                simp [ha, hb, not_lt.mpr ha]
              · push Not at ha
                by_cases hb : G (W.idx u) ≤ tVal τb
                · simp [ha, hb, not_le.mpr ha]
                · simp [ha, hb, not_le.mpr ha]
            have hsum_ind : ∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb),
                  data.Z a (eGrp i u) =
                ∑ u : Fin (data.grpCard i), (if tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0) * data.Z a (eGrp i u) := by
              rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
                have : ¬(tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [this]]
              exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (Finset.mem_filter.mp hu).2, one_mul]
            rw [hsum_ind, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [show (((if G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0) - qTilde_fn u (tVal τb)) * data.Z a (eGrp i u) -
                ((if G (W.idx u) ≤ tVal τa then (1 : ℝ) else 0) - qTilde_fn u (tVal τa)) * data.Z a (eGrp i u)) -
                (if tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0) * data.Z a (eGrp i u) =
                (((if G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0) - (if G (W.idx u) ≤ tVal τa then (1 : ℝ) else 0)) -
                  (if tVal τa < G (W.idx u) ∧ G (W.idx u) ≤ tVal τb then (1 : ℝ) else 0)) * data.Z a (eGrp i u) +
                (-(qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa))) * data.Z a (eGrp i u) by ring,
              hind u, sub_self, zero_mul, zero_add]
          rw [hvec_eq]
          have hZ_bd : ∀ u, l2Norm (fun a => data.Z a (eGrp i u)) ≤ 4 * (q : ℝ) ^ (100001 : ℕ) := fun u => by
            have h1 := data.Z_full_norm (eGrp i u)
            have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have h2 : 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ≤ (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 := by
              have hq2' : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1_r]
              have hq101 : (q : ℝ) ^ (100001 : ℕ) = (q : ℝ) ^ (100000 : ℕ) * (q : ℝ) := pow_succ (q : ℝ) 100000
              have hrew : (4 * (q : ℝ) ^ (100001 : ℕ)) ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) ^ 2 := by
                rw [hq101, mul_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
                generalize ((q : ℝ) ^ (100000 : ℕ)) ^ 2 = Q0; ring
              rw [hrew]; exact mul_le_mul_of_nonneg_left hq2' (by positivity)
            have hrt := Real.sqrt_le_sqrt (h1.trans h2)
            rwa [Real.sqrt_sq (by positivity)] at hrt
          have hq_slope2 : ∀ u, |qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa)| ≤ 2 * (tVal τb - tVal τa) := fun u => by
            have hs : |qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa) - (tVal τb - tVal τa)| ≤
                (q : ℝ) ^ (-90000 : ℤ) * (tVal τb - tVal τa) :=
              hqT_slope u (tVal τa) (tVal τb) (ht01 τa).1 hab (ht01 τb).2
            have hq_le1 : (q : ℝ) ^ (-90000 : ℤ) ≤ 1 := by
              rw [show (-90000 : ℤ) = -((90000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1))
            have htri := abs_add_le (qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa) - (tVal τb - tVal τa)) (tVal τb - tVal τa)
            have hab_abs : |tVal τb - tVal τa| = tVal τb - tVal τa := abs_of_nonneg (by linarith only [hab])
            rw [sub_add_cancel, hab_abs] at htri
            have hm := mul_le_mul_of_nonneg_right hq_le1 (by linarith only [hab] : 0 ≤ tVal τb - tVal τa)
            linarith only [htri, hs, hm]
          calc l2Norm (∑ u : Fin (data.grpCard i), (-(qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa))) • (fun a => data.Z a (eGrp i u)))
              ≤ ∑ u : Fin (data.grpCard i), |qTilde_fn u (tVal τb) - qTilde_fn u (tVal τa)| * l2Norm (fun a => data.Z a (eGrp i u)) :=
                (l2Norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun u _ => by rw [l2Norm_smul_eq, abs_neg])
            _ ≤ ∑ _u : Fin (data.grpCard i), (2 * (tVal τb - tVal τa)) * (4 * (q : ℝ) ^ (100001 : ℕ)) :=
                Finset.sum_le_sum fun u _ => mul_le_mul (hq_slope2 u) (hZ_bd u) (l2Norm_nonneg _) (by linarith only [hab])
            _ = (data.grpCard i : ℝ) * (8 * (q : ℝ) ^ (100001 : ℕ) * (tVal τb - tVal τa)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                generalize (q : ℝ) ^ (100001 : ℕ) = Q1; ring
            _ ≤ (2 * (data.nPre i : ℝ)) * (8 * (q : ℝ) ^ (100001 : ℕ) * (tVal τb - tVal τa)) := by
                have hdiff_nn : 0 ≤ tVal τb - tVal τa := by linarith only [hab]
                exact mul_le_mul_of_nonneg_right (data.nPre_card_bounds i).2 (by positivity)
            _ = (data.nPre i : ℝ) * (16 * (q : ℝ) ^ (100001 : ℕ)) * (tVal τb - tVal τa) := by
                generalize (q : ℝ) ^ (100001 : ℕ) = Q1; ring
            _ ≤ (data.nPre i : ℝ) * (q : ℝ) ^ (100010 : ℕ) * (tVal τb - tVal τa) := by
                have h16 : 16 * (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) ^ (100010 : ℕ) := by
                  calc 16 * (q : ℝ) ^ (100001 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (100001 : ℕ) :=
                        mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
                    _ = (q : ℝ) ^ (100002 : ℕ) := by rw [show (100002 : ℕ) = 100001 + 1 from rfl]; exact (pow_succ' (q : ℝ) 100001).symm
                    _ ≤ (q : ℝ) ^ (100010 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
                have h1 := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) (data.nPre i))
                exact mul_le_mul_of_nonneg_right h1 (by linarith only [hab])
        -- Verify `StepProp (k + 1)` at `rv = k`!
        dsimp only [StepProp]
        rw [hprefNext_last, hpref_sub, hB_eq']
        refine ⟨?_, fun t ht0' ht1' c' => ?_, fun t ht0' ht1' p => ?_, fun τ a => ?_, fun t ht0' ht1' => ?_⟩
        · refine ⟨W.sep_end, W.sep_prev, W.sep_mut, hrec0, hrec1, eta, hrec_net, funext heta0, funext heta1,
            fun τ a hlt => Finset.sum_eq_zero fun u _ => by rw [data.Z_lower_tri a (eGrp i u) (by rw [heGrp i u]; exact hlt), mul_zero],
            fun τ => W.eta_norm (tVal τ) (ht01 τ).1 (ht01 τ).2, heta_lin, fun hri => ?_⟩
          have hdec_ex : ∀ τ : Fin N_T,
              ∃ (node : Fin 3 → Fin (2 ^ priorMeshExp q (data.nPre i)))
                (term : Fin 3 → Fin data.k → ℝ)
                (α : Fin (data.grpCard i) → ℝ),
                (∀ r : Fin 3, priorMeshExp q (data.nPre i) = 0 ∨
                  circDist (tVal τ) (dyadicNode (priorMeshExp q (data.nPre i)) (node r)) ≤
                    (7 / 12 : ℝ) * (2 : ℝ) ^ (-(priorMeshExp q (data.nPre i) : ℤ))) ∧
                (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term r a = 0) ∧
                  l2Norm (term r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
                (∑ u : Fin (data.grpCard i), |α u| ≤ 4) ∧
                (∀ a : Fin data.k, data.blockOf a = i →
                  eta τ a = (∑ r : Fin 3, term r a) + ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp i u)) ∧
                (∀ r : Fin 3, ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
                  ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
                    augJoin w z' ∈ augSubspace Ksub (augSuffixSubspace data.blockOf i.1) ∧
                    (∀ a : Fin data.k, data.blockOf a = i → z' a = term r a) ∧
                    extSeminorm (augExtSpace E S (Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a)
                      (priorAugWPen q) (priorAugWPen_pos hq1)) (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
                    |dotProduct (lawMean μ - lawMean (nodeLaw (node r)))
                        ((augExtSpace E S (Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a)
                          (priorAugWPen q) (priorAugWPen_pos hq1)).V.mulVec (augJoin w z'))| ≤
                      ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                        costCb (augExtSpace E S (Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a)
                          (priorAugWPen q) (priorAugWPen_pos hq1)) b
                          (augSubspace Ksub (augSuffixSubspace data.blockOf i.1))
                          (augSubspace Ksub (augSuffixSubspace data.blockOf (i.1 + 1))) (nodeLaw (node r)) μ) :=
            fun τ => W.decomp hri (tVal τ) (ht01 τ).1 (ht01 τ).2
          choose node term α hdec using hdec_ex
          exact ⟨node, term, α, hdec⟩
        · dsimp only [i] at hqT_eq'; simp_rw [hqT_eq']; exact W.E_row_bound t ht0' ht1' c'
        · dsimp only [i] at hqT_eq'; simp_rw [hqT_eq']; exact W.a_row_bound t ht0' ht1' p
        · dsimp only [i] at hqT_eq'; simp_rw [hqT_eq']; exact hrec_net τ a
        · dsimp only [i] at hqT_eq'; simp_rw [hqT_eq']; exact W.eta_norm t ht0' ht1'
  obtain ⟨h, hh⟩ := hbuild data.m le_rfl
  refine ⟨h, fun i => ?_, fun i => ?_⟩
  · rcases i with ⟨iv, hiv⟩
    have hB_eq : ((Finset.univ.filter fun r : Fin data.m => r.1 < iv).biUnion fun r =>
        if hr : r.1 < data.m then Finset.univ.image fun u : Fin (data.grpCard r) => G ((h ⟨r.1, hr⟩).1 u) else ∅) =
        ((Finset.univ.filter fun r : Fin data.m => r.1 < iv).biUnion fun r =>
        Finset.univ.image fun u : Fin (data.grpCard r) => G ((h r).1 u)) :=
      Finset.biUnion_congr rfl fun r _ => by rw [dite_eq_left r.2]
    have hi := (hh ⟨iv, hiv⟩).1
    dsimp only at hi
    rw [hB_eq] at hi
    exact hi
  · have hqT_eq : ∀ u t,
        (t + (∑' l : ℕ+, z l (eGrp i u) * γ l t) +
          ∑ a : Fin data.k, data.R (eGrp i u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1),
              (hatControl (priorMeshExp q (data.nPre l)) (fun s => c l (priorPrefixOf h l) (Fin.cast (by rw [hhExp l]) s) a) t -
               hatControl (priorMeshExp q (data.nPre l)) (fun s => c l (priorPrefixOf h l) (Fin.cast (by rw [hhExp l]) s) a) 0))) =
        (t + (∑' l : ℕ+, z l (eGrp i u) * γ l t) +
          ∑ a : Fin data.k, data.R (eGrp i u) a * ∑ l : Fin (i.1 + 1),
            (hatControl (priorMeshExp q (data.nPre ⟨l.1, by have := l.2; omega⟩))
              (fun s => c ⟨l.1, by have := l.2; omega⟩ (fun r' => h ⟨r'.1, by have hl := l.2; have hr := r'.2; dsimp only at hr; omega⟩) (Fin.cast (by rw [hhExp ⟨l.1, by have := l.2; omega⟩]) s) a) t -
             hatControl (priorMeshExp q (data.nPre ⟨l.1, by have := l.2; omega⟩))
              (fun s => c ⟨l.1, by have := l.2; omega⟩ (fun r' => h ⟨r'.1, by have hl := l.2; have hr := r'.2; dsimp only at hr; omega⟩) (Fin.cast (by rw [hhExp ⟨l.1, by have := l.2; omega⟩]) s) a) 0)) := fun u t => by
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_; congr 1
      exact (Finset.sum_bij (fun (l : Fin (i.1 + 1)) _ => (⟨l.1, by have := l.2; omega⟩ : Fin data.m))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := l.2; dsimp only; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun l hl => ⟨⟨l.1, by have := (Finset.mem_filter.mp hl).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun l _ => rfl)).symm
    obtain ⟨_, hE, ha, hnet, heta⟩ := hh i
    simp_rw [hqT_eq]
    exact ⟨hE, ha, hnet, heta⟩

/-! ### Part 3G: Single-List Finite-Family Theorem (`prior_single_list_finite_M`) and Full Single-List Theorem (`prior_single_list`) -/

/-- **Single-list finite-family tracking (`prior_single_list_finite_M`, Section 8.4–8.5)**:
for a single cyclic list `data` on a symmetric prior `ν₀` (`lawMean ν₀ = 0`, `lawNeg ν₀ = ν₀`) and ANY
nonempty finite family `μFam` closed under sign reversal `lawNeg`, produces injective grid marks
`idx : Fin nList → Fin K` satisfying `a`-row bounds `≤ q^{20000000} * p^{12}` AND good representatives
`e ∈ H` (modulo `Ksub`, `extSeminorm E e ≤ q^{20000000}`, mean pairing `≤ (10^{67} * A_star / √d) * costCb`)
for ALL `x ∈ [0, 1]` and ALL `μ ∈ μFam`! -/
private theorem prior_single_list_finite_M {d m q nList K M_fam : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    (hfr_eq : Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (aRow : ℕ+ → Fin nList → ℝ) (haRow : ∀ p l, |aRow p l| ≤ 1) (haRow1 : ∀ l, aRow 1 l = 1)
    (z : ℕ+ → Fin nList → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin nList => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : ∀ i : Fin data.m, 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) (hν₀_mean : lawMean ν₀ = 0)
    (hν₀_sym : lawNeg ν₀ = ν₀)
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star)
    (hM_pos : 1 ≤ M_fam) (μFam : Fin M_fam → (Fin d × Bool → ℝ))
    (hμFam : ∀ r, IsProbVec (μFam r))
    (hμNeg : ∀ r : Fin M_fam, ∃ r' : Fin M_fam, μFam r' = lawNeg (μFam r)) :
    let prof : Fin nList → ℝ → ℝ := fun l x => x + ∑' p : ℕ+, z p l * γ p x
    ∃ idx : Fin nList → Fin K,
      Function.Injective (fun l => G (idx l)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ p : ℕ+, |∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) * aRow p l| ≤
          (q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
        ∀ r_μ : Fin M_fam,
          ∃ e : Fin m → ℝ,
            e ∈ H ∧
            e - (∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) • v l) ∈ Ksub ∧
            extSeminorm E e ≤ (q : ℝ) ^ (20000000 : ℕ) ∧
            |dotProduct (lawMean (μFam r_μ)) (E.V.mulVec e)| ≤
              ((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam r_μ)) := by
  classical
  intro prof
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  -- Handle `nList = 0` directly:
  by_cases hn0 : nList = 0
  · subst hn0
    refine ⟨fun l => l.elim0, fun l => l.elim0, fun x _ _ => ⟨fun p => ?_, fun r_μ => ?_⟩⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]; positivity
    · refine ⟨0, H.zero_mem, by simp [Ksub.zero_mem], by rw [(extSeminorm_props E).2.1]; positivity, ?_⟩
      rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
      exact mul_nonneg (by positivity) (costCb_nonneg hd E hb0 hKH hν₀ (hμFam r_μ))
  have hn1 : 1 ≤ nList := Nat.pos_of_ne_zero hn0
  -- Build group enumerations `eGrp i : Fin (data.grpCard i) ↪ Fin nList` and inverse `toGrp l`!
  let Sgrp : Fin data.m → Finset (Fin nList) := fun i => Finset.univ.filter fun l => data.groupOf l = i
  have hSgrp_card : ∀ i, (Sgrp i).card = data.grpCard i := fun i => (data.grpCard_eq i).symm
  let eGrp : ∀ i : Fin data.m, Fin (data.grpCard i) ↪ Fin nList := fun i => ((Sgrp i).orderEmbOfFin (hSgrp_card i)).toEmbedding
  have heGrp : ∀ i u, data.groupOf (eGrp i u) = i := fun i u =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (Sgrp i) (hSgrp_card i) u)).2
  have heGrp_surj : ∀ l : Fin nList, ∃ u : Fin (data.grpCard (data.groupOf l)), eGrp (data.groupOf l) u = l := fun l => by
    have hl : l ∈ Sgrp (data.groupOf l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine ⟨((Sgrp (data.groupOf l)).orderIsoOfFin (hSgrp_card (data.groupOf l))).symm ⟨l, hl⟩, ?_⟩
    change (((Sgrp (data.groupOf l)).orderIsoOfFin (hSgrp_card (data.groupOf l)))
      (((Sgrp (data.groupOf l)).orderIsoOfFin (hSgrp_card (data.groupOf l))).symm ⟨l, hl⟩) : Fin nList) = l
    rw [OrderIso.apply_symm_apply]
  -- Helper: sum over `Fin nList` splits cleanly into `∑ i : Fin data.m, ∑ u : Fin (data.grpCard i)`!
  have hsum_by_grp : ∀ {β : Type} [AddCommMonoid β] (f : Fin nList → β),
      ∑ l : Fin nList, f l = ∑ i : Fin data.m, ∑ u : Fin (data.grpCard i), f (eGrp i u) := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := data.groupOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_bij (fun (u : Fin (data.grpCard i)) _ => eGrp i u)
      (fun u _ => Finset.orderEmbOfFin_mem (Sgrp i) (hSgrp_card i) u)
      (fun _ _ _ _ h => (eGrp i).injective h)
      (fun l hl => by
        have hgi : data.groupOf l = i := (Finset.mem_filter.mp hl).2
        obtain ⟨u, hu⟩ := heGrp_surj l
        exact ⟨Fin.cast (by rw [hgi]) u, Finset.mem_univ _, by cases hgi; exact hu⟩)
      (fun _ _ => rfl)).symm
  -- Dyadic exponents `hExp i = priorMeshExp q (data.nPre i)` and monotonicity `hExp_mono`:
  let hExp : Fin data.m → ℕ := fun i => priorMeshExp q (data.nPre i)
  have hExp_mono : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m), hExp i ≤ hExp ⟨i.1 + 1, hi⟩ := fun i hi => by
    have hn_le : data.nPre i ≤ data.nPre ⟨i.1 + 1, hi⟩ := by
      have h1 := hsep_nPre i hi
      have hq_le1 : (q : ℝ) ^ (-10000000000 : ℤ) ≤ 1 := by
        rw [show (-10000000000 : ℤ) = -((10000000000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1))
      exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_right hq_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _))
    dsimp only [hExp, priorMeshExp]
    by_cases h1 : (data.nPre i : ℝ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ)
    · rw [ite_eq_left h1]; exact Nat.zero_le _
    · by_cases h2 : (data.nPre ⟨i.1 + 1, hi⟩ : ℝ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ)
      · exfalso
        have hle_r : (data.nPre i : ℝ) ≤ (data.nPre ⟨i.1 + 1, hi⟩ : ℝ) := by exact_mod_cast hn_le
        exact h1 (hle_r.trans h2)
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact Nat.log_mono_right (Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) (by positivity)))
  -- Build finite time table `Fin N_T` containing `G`, all dyadic nodes, AND uniform `1 / (10 * nList)` grid (including `0, 1`)!
  let TType := Fin K ⊕ (Σ i : Fin data.m, Fin (2 ^ hExp i)) ⊕ Fin (10 * nList + 1)
  let N_T : ℕ := Fintype.card TType
  let eT : TType ≃ Fin N_T := Fintype.equivFin TType
  let tValRaw : TType → ℝ :=
    Sum.elim G (Sum.elim (fun p => dyadicNode (hExp p.1) p.2) (fun u => (u.1 : ℝ) / ((10 * nList : ℕ) : ℝ)))
  let tVal : Fin N_T → ℝ := fun τ => tValRaw (eT.symm τ)
  have ht01 : ∀ τ : Fin N_T, 0 ≤ tVal τ ∧ tVal τ ≤ 1 := fun τ => by
    dsimp only [tVal, tValRaw]
    rcases eT.symm τ with r | (⟨i, s⟩ | u)
    · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
      have hr1 : (r.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast r.2
      exact ⟨le_trans (div_nonneg (by linarith only [hr0]) hK_pos.le) (hG_pos r).1,
        (hG_pos r).2.trans ((div_le_one hK_pos).mpr (by linarith only [hr1]))⟩
    · have h2p : (0 : ℝ) < (2 ^ hExp i : ℝ) := by positivity
      have hs1 : (s.1 : ℝ) ≤ (2 ^ hExp i : ℝ) := by exact_mod_cast s.2.le
      exact ⟨div_nonneg (Nat.cast_nonneg _) h2p.le, (div_le_one h2p).mpr hs1⟩
    · have h10p : (0 : ℝ) < ((10 * nList : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * nList)
      have hu1 : (u.1 : ℝ) ≤ ((10 * nList : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp u.2)
      exact ⟨div_nonneg (Nat.cast_nonneg _) h10p.le, (div_le_one h10p).mpr hu1⟩
  let τ_0 : Fin N_T := eT (Sum.inr (Sum.inr ⟨0, by omega⟩))
  let τ_1 : Fin N_T := eT (Sum.inr (Sum.inr ⟨10 * nList, by omega⟩))
  have ht0 : tVal τ_0 = 0 := by simp [tVal, τ_0, tValRaw]
  have ht1 : tVal τ_1 = 1 := by
    simp only [tVal, τ_1, Equiv.symm_apply_apply, tValRaw, Sum.elim_inr]
    have hne : ((10 * nList : ℕ) : ℝ) ≠ 0 := by positivity
    exact div_self hne
  -- Choose `ε_net > 0` and `M_net : ℕ` so `hε_small` and `hM_net` hold!
  let denomEps : ℝ := 100 * Real.sqrt (d : ℝ) * ((data.m : ℝ) + 1) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) + 1)))
  have hden_pos : 0 < denomEps := by dsimp only [denomEps]; positivity
  let ε_net : ℝ := 1 / denomEps
  have hε_pos : 0 < ε_net := by dsimp only [ε_net]; positivity
  have hε_small : (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) ≤
      1 / (100 * Real.sqrt (d : ℝ)) := by
    have hm1 : (data.m : ℝ) ≤ (data.m : ℝ) + 1 := by linarith
    have hk1 : Real.sqrt (data.k : ℝ) ≤ Real.sqrt (data.k : ℝ) + 1 := by linarith
    have hnum_le : (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * Real.sqrt (data.k : ℝ))) ≤
        ((data.m : ℝ) + 1) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) + 1))) :=
      mul_le_mul hm1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1 (by positivity)) (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hnum_le hε_pos.le
    have hEqL : (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) =
        (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * Real.sqrt (data.k : ℝ))) * ε_net := by ring
    have hEqR : ((data.m : ℝ) + 1) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) + 1))) * ε_net =
        1 / (100 * Real.sqrt (d : ℝ)) := by
      dsimp only [ε_net, denomEps]
      have hne1 : 100 * Real.sqrt (d : ℝ) ≠ 0 := by positivity
      have hne2 : ((data.m : ℝ) + 1) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) + 1))) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hEqL]; exact h1.trans_eq hEqR
  let M_net : ℕ := Nat.ceil ((q : ℝ) ^ (102000 : ℕ) / ε_net) + 1
  have hM_net : (q : ℝ) ^ (102000 : ℕ) ≤ (M_net : ℝ) * ε_net := by
    have h1 : (q : ℝ) ^ (102000 : ℕ) / ε_net ≤ (M_net : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [M_net]; push_cast; linarith)
    exact (div_le_iff₀ hε_pos).mp h1
  -- Build canonical `tIdxAt` mapping every stage time into `Fin N_T`!
  let tIdxAt : Fin (data.m + 1) → (PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam) → NodeTuple hExp → Fin N_T :=
    fun k ω J => if h : k.1 < data.m then eT (Sum.inr (Sum.inl ⟨⟨k.1, h⟩, J ⟨k.1, h⟩⟩)) else ω.2.1
  have htIdxAt_val : ∀ k ω J, tVal (tIdxAt k ω J) = stageTime (fun ω' => tVal ω'.2.1) hExp ω J k := fun k ω J => by
    dsimp only [tIdxAt, stageTime]; split_ifs with h
    · simp [tVal, tValRaw]
    · rfl
  have htIdxAt_last : ∀ ω J, tIdxAt (Fin.last data.m) ω J = ω.2.1 := fun ω J => by
    dsimp only [tIdxAt]; simp only [Fin.val_last]; rw [dite_eq_right (lt_irrefl _)]
  have htIdxAt_ad : ∀ (k : Fin data.m) (ω₁ ω₂ : PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam)
      (J₁ J₂ : NodeTuple hExp), J₂ k = J₁ k → tIdxAt k.castSucc ω₂ J₂ = tIdxAt k.castSucc ω₁ J₁ := fun k ω₁ ω₂ J₁ J₂ hJ => by
    dsimp only [tIdxAt]; simp only [Fin.val_castSucc]; rw [dite_eq_left k.2, dite_eq_left k.2]
    congr 3; change (⟨k, J₂ k⟩ : Σ r : Fin data.m, Fin (2 ^ hExp r)) = ⟨k, J₁ k⟩; rw [hJ]
  -- Set up `lem_game`!
  let Ω := PriorHist data.grpCard K N_T data.k M_net × Fin N_T × Fin M_fam
  let B_strat := priorStratBall data.grpCard K N_T data.k M_net hExp data.blockOf ((q : ℝ) ^ (10 ^ 7 : ℕ))
  let A_dual : ℝ := (10 : ℝ) ^ (66 : ℕ) * A_star
  let D_adm : (Ω → ℝ) → Finset Ω := fun σ =>
    Finset.univ.filter fun ω => ∀ i : Fin data.m,
      let B_prev : Finset ℝ := (Finset.univ.filter fun r : Fin data.m => r.1 < i.1).biUnion fun r =>
        Finset.univ.image fun u : Fin (data.grpCard r) => G ((ω.1 r).1 u)
      let nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ) := fun s =>
        prescNodeLaw σ (fun ω' => tVal ω'.2.1) hExp (fun r ω' => priorPrefixOf ω'.1 r)
          (fun ω' => μFam ω'.2.2) ν₀ i (priorPrefixOf ω.1 i) s
      PriorPassStage hq E Ksub b S v coord data i (eGrp i) G tVal τ_0 τ_1 ε_net A_star B_prev nodeLaw (ω.1 i)
  have hΩ_ne : Nonempty Ω := by
    refine ⟨⟨fun i => (fun _ => ⟨0, hK⟩, fun _ _ => ⟨0, by omega⟩), τ_0, ⟨0, hM_pos⟩⟩⟩
  have hBprops := priorStratBall_props data.grpCard K N_T data.k M_net hExp data.blockOf (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ))
  have hDne : ∀ σ ∈ ProbSimplex Ω, (D_adm σ).Nonempty := fun σ hσ => by
    obtain ⟨h0, hpass0, _⟩ := prior_realize_history hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm
      v hvH hv_norm coord hS_mod aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le
      data hk_le hsep_nPre eGrp heGrp hK hG_pos hK_fine tVal ht01 τ_0 τ_1 ht0 ht1 μFam hμFam hν₀ hIH hA1 hA_ge
      hε_pos hM_net hExp (fun _ => rfl) hσ (show (0 : PriorStrat data.grpCard K N_T data.k M_net hExp) ∈ B_strat from
        fun _ _ _ => ⟨fun _ _ => rfl, by change l2Norm (0 : Fin data.k → ℝ) ≤ _; rw [show l2Norm (0 : Fin data.k → ℝ) = 0 by simp [l2Norm, l2NormSq]]; positivity⟩)
    exact ⟨(h0, τ_0, ⟨0, hM_pos⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass0⟩⟩
  have hcons_bound : ∀ ρ ∈ ProbSimplex Ω,
      (∀ ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex Ω | ω ∈ D_adm σ}) →
      gameDual B_strat (priorPayoff E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp) ρ ≤ 0 := fun ρ hρ hcons =>
    prior_single_list_dual_bound hd hq E hKH hPosDef hfr_eq hb_lo hb1 S hSH hS_norm v hvH hv_norm
      coord hS_mod hX data hk_le hsep_nPre eGrp heGrp G tVal ht01 τ_0 τ_1 ht0 ht1 μFam hμFam hν₀ hν₀_mean
      hA1 hε_pos hε_small hExp (fun _ => rfl) hExp_mono tIdxAt htIdxAt_val htIdxAt_last htIdxAt_ad hρ hcons
  -- Invoke `lem_game` with `δ = 1 / √d`!
  obtain ⟨ρ, cStar, hρ_mem, hcStar_mem, hgame⟩ :=
    lem_game (Ω := Ω) hBprops.1 hBprops.2.1 hBprops.2.2
      (fun ω => (priorPayoff_cont_conv E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp B_strat hBprops.2.2 ω).1)
      (fun ω => (priorPayoff_cont_conv E Ksub H b S v coord data tVal μFam ν₀ ε_net A_dual hExp B_strat hBprops.2.2 ω).2)
      D_adm hDne hcons_bound (show (0 : ℝ) < 1 / Real.sqrt (d : ℝ) by positivity)
  -- Realize the actual history `hStar` under `(ρ, cStar)`!
  obtain ⟨hStar, hpassStar, hrealStar⟩ := prior_realize_history hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm
    v hvH hv_norm coord hS_mod aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le
    data hk_le hsep_nPre eGrp heGrp hK hG_pos hK_fine tVal ht01 τ_0 τ_1 ht0 ht1 μFam hμFam hν₀ hIH hA1 hA_ge
    hε_pos hM_net hExp (fun _ => rfl) hρ_mem hcStar_mem
  have hStar_adm : ∀ τ r_μ, (hStar, τ, r_μ) ∈ D_adm ρ := fun τ r_μ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpassStar⟩
  -- Define list mark indices `idx : Fin nList → Fin K` from `hStar`!
  let toU : ∀ l : Fin nList, Fin (data.grpCard (data.groupOf l)) := fun l => Classical.choose (heGrp_surj l)
  have htoU_eq : ∀ l, eGrp (data.groupOf l) (toU l) = l := fun l => Classical.choose_spec (heGrp_surj l)
  let idx : Fin nList → Fin K := fun l => (hStar (data.groupOf l)).1 (toU l)
  have hidx_grp : ∀ (i : Fin data.m) (u : Fin (data.grpCard i)), idx (eGrp i u) = (hStar i).1 u := fun i u => by
    dsimp only [idx]
    have haux : ∀ (j : Fin data.m) (hgi : j = i) (u' : Fin (data.grpCard j)),
        eGrp j u' = eGrp i u → (hStar j).1 u' = (hStar i).1 u := by
      rintro j rfl u' h1; rw [(eGrp j).injective h1]
    exact haux (data.groupOf (eGrp i u)) (heGrp i u) (toU (eGrp i u)) (htoU_eq (eGrp i u))
  -- (1) Injectivity of `l ↦ G (idx l)` from `sep_prev` + `sep_mut`!
  have hinj : Function.Injective (fun l => G (idx l)) := by
    intro l₁ l₂ hEq
    dsimp only at hEq
    by_contra hne
    set i₁ := data.groupOf l₁; set i₂ := data.groupOf l₂
    by_cases hgi : i₁ = i₂
    · have hcast_e : ∀ (a b : Fin data.m) (h : a = b) (u : Fin (data.grpCard b)),
          eGrp a (Fin.cast (congrArg data.grpCard h.symm) u) = eGrp b u := by rintro _ b rfl u; rfl
      have hcast_h : ∀ (a b : Fin data.m) (h : a = b) (u : Fin (data.grpCard b)),
          (hStar a).1 (Fin.cast (congrArg data.grpCard h.symm) u) = (hStar b).1 u := by rintro _ b rfl u; rfl
      have hu_ne : toU l₁ ≠ Fin.cast (congrArg data.grpCard hgi.symm) (toU l₂) := by
        intro h; apply hne
        rw [← htoU_eq l₁, ← htoU_eq l₂, ← hcast_e i₁ i₂ hgi (toU l₂), ← h]
      have hmut := (hpassStar i₁).2.2.1 (toU l₁) (Fin.cast (congrArg data.grpCard hgi.symm) (toU l₂)) hu_ne
      have hG2 : G ((hStar i₁).1 (Fin.cast (congrArg data.grpCard hgi.symm) (toU l₂))) = G (idx l₂) :=
        congrArg G (hcast_h i₁ i₂ hgi (toU l₂))
      rw [hG2, ← hEq, sub_self, abs_zero] at hmut
      have hpos : (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i₁ : ℝ) := by
        have : (0 : ℝ) < (data.nPre i₁ : ℝ) := by exact_mod_cast data.nPre_pos i₁
        positivity
      linarith only [hmut, hpos]
    · have hne_val : i₁.1 ≠ i₂.1 := fun h => hgi (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hprev := (hpassStar i₂).2.1 (toU l₂) (G (idx l₁))
          (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            Finset.mem_image.mpr ⟨toU l₁, Finset.mem_univ _, rfl⟩⟩)
        change (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i₂ : ℝ) ≤ |G (idx l₂) - G (idx l₁)| at hprev
        rw [hEq, sub_self, abs_zero] at hprev
        have hpos : (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i₂ : ℝ) := by
          have : (0 : ℝ) < (data.nPre i₂ : ℝ) := by exact_mod_cast data.nPre_pos i₂
          positivity
        linarith only [hprev, hpos]
      · have hprev := (hpassStar i₁).2.1 (toU l₁) (G (idx l₂))
          (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
            Finset.mem_image.mpr ⟨toU l₂, Finset.mem_univ _, rfl⟩⟩)
        change (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i₁ : ℝ) ≤ |G (idx l₁) - G (idx l₂)| at hprev
        rw [hEq, sub_self, abs_zero] at hprev
        have hpos : (0 : ℝ) < (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i₁ : ℝ) := by
          have : (0 : ℝ) < (data.nPre i₁ : ℝ) := by exact_mod_cast data.nPre_pos i₁
          positivity
        linarith only [hprev, hpos]
  -- Useful shorthands for the realized controls, `qTilde`, and `Ymat`:
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c' a => ∑ l : Fin nList, coord (v l) c' * data.R l a
  let actCtrl : Fin data.m → ℝ → Fin data.k → ℝ := fun i t a =>
    hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) t -
    hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) 0
  let qTilde : ∀ i : Fin data.m, Fin (data.grpCard i) → ℝ → ℝ := fun i u t =>
    prof (eGrp i u) t + ∑ a : Fin data.k, data.R (eGrp i u) a *
      (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a)
  let etaReal : Fin data.m → ℝ → Fin data.k → ℝ := fun i t a =>
    ∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ t then (1 : ℝ) else 0) - qTilde i u t) * data.Z a (eGrp i u)
  -- Helper: `actCtrl l t` has `l2Norm ≤ 2 * q^{10^7}` and vanishes on blocks `< l`:
  have hact_supp : ∀ l t a, (data.blockOf a).1 < l.1 → actCtrl l t a = 0 := fun l t a hlt => by
    dsimp only [actCtrl, hatControl]
    have h0 : ∀ s, cStar l (priorPrefixOf hStar l) s a = 0 := fun s => (hcStar_mem l _ s).1 a hlt
    simp [h0]
  have hact_norm : ∀ l t, l2Norm (actCtrl l t) ≤ 2 * (q : ℝ) ^ (10 ^ 7 : ℕ) := fun l t => by
    have hhat_l2 : ∀ t', l2Norm (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t') ≤
        (q : ℝ) ^ (10 ^ 7 : ℕ) := fun t' => by
      have hvec : (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t') =
          ∑ s : Fin (2 ^ hExp l), hatWeight (hExp l) t' s • cStar l (priorPrefixOf hStar l) s := by
        ext a; simp only [hatControl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvec]
      calc l2Norm (∑ s : Fin (2 ^ hExp l), hatWeight (hExp l) t' s • cStar l (priorPrefixOf hStar l) s)
          ≤ ∑ s : Fin (2 ^ hExp l), hatWeight (hExp l) t' s * l2Norm (cStar l (priorPrefixOf hStar l) s) :=
            (l2Norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ => by rw [l2Norm_smul_eq, abs_of_nonneg (hatWeight_nonneg ..)])
        _ ≤ ∑ s : Fin (2 ^ hExp l), hatWeight (hExp l) t' s * (q : ℝ) ^ (10 ^ 7 : ℕ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcStar_mem l _ s).2 (hatWeight_nonneg ..)
        _ = (q : ℝ) ^ (10 ^ 7 : ℕ) := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
    have htri : l2Norm (actCtrl l t) ≤
        l2Norm (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t) +
        l2Norm (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0) := by
      have hsq : l2NormSq (actCtrl l t) ≤
          (l2Norm (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t) +
           l2Norm (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0)) ^ 2 := by
        have hexp : l2NormSq (actCtrl l t) =
            l2NormSq (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t) -
            2 * dotProd (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t)
              (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0) +
            l2NormSq (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0) := by
          unfold l2NormSq dotProd actCtrl
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        have hcs := (abs_le.mp (abs_dotProd_le_l2
          (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t)
          (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0))).1
        nlinarith only [hexp, hcs,
          l2Norm_sq (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) t),
          l2Norm_sq (fun a => hatControl (hExp l) (fun s => cStar l (priorPrefixOf hStar l) s a) 0)]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))] at hrt
    linarith only [htri, hhat_l2 t, hhat_l2 0]
  -- Helper: `prof` has slope ≤ 2 on `[0, 1]` (since `∑' c_l ≤ 10^{-9} ≤ 1`)!
  have hprof_lip : ∀ l x y, 0 ≤ x → x ≤ y → y ≤ 1 → |prof l y - prof l x| ≤ 2 * (y - x) := by
    intro l x y hx hxy hy
    have hγ_le_all : ∀ (p : ℕ+) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → |γ p b - γ p a| ≤ c_l p * (b - a) := fun p a b ha hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · exact (hγ_bound p a b ha hlt hb).trans
          ((mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hc_nn p) (by linarith only [hlt]))).trans_eq (mul_one _))
    have hγ_le : ∀ p : ℕ+, |γ p y - γ p x| ≤ c_l p * (y - x) := fun p => hγ_le_all p x y hx hxy hy
    have hc_plain : Summable c_l ∧ ∑' p : ℕ+, c_l p ≤ 1 := by
      have hle_c : ∀ p : ℕ+, c_l p ≤ (4 * (p.1 : ℝ)) ^ 24 * c_l p := fun p => by
        have hp_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
        have hp1 : (1 : ℝ) ≤ (4 * (p.1 : ℝ)) ^ 24 := one_le_pow₀ (by linarith only [hp_r])
        exact (one_mul (c_l p)).symm.trans_le (mul_le_mul_of_nonneg_right hp1 (hc_nn p))
      have hs := Summable.of_nonneg_of_le hc_nn hle_c hc_sum
      refine ⟨hs, (Summable.tsum_le_tsum hle_c hs hc_sum).trans (hc_le.trans ?_)⟩
      have hQ1 : (1 : ℝ) ≤ ((2 + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + q)
      have h1 : ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) ≤ 1 := by
        rw [show (-100000 : ℤ) = -((100000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)
      have h1_nn : (0 : ℝ) ≤ ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) := by positivity
      have h2 : (10 : ℝ) ^ (-9 : ℤ) ≤ 1 := by norm_num
      nlinarith only [h1, h1_nn, h2]
    have hsum_γ : ∀ t, 0 ≤ t → t ≤ 1 → Summable (fun p : ℕ+ => z p l * γ p t) := fun t ht0' ht1' => by
      refine Summable.of_norm_bounded (g := c_l) hc_plain.1 fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hγt : |γ p t| ≤ c_l p * t := by simpa [hγ0 p] using hγ_le_all p 0 t le_rfl ht0' ht1'
      exact (mul_le_mul (hz p l) (hγt.trans (by nlinarith only [ht1', hc_nn p])) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiff : prof l y - prof l x = (y - x) + ∑' p : ℕ+, z p l * (γ p y - γ p x) := by
      dsimp only [prof]
      rw [show (y + ∑' p : ℕ+, z p l * γ p y) - (x + ∑' p : ℕ+, z p l * γ p x) =
        (y - x) + ((∑' p : ℕ+, z p l * γ p y) - (∑' p : ℕ+, z p l * γ p x)) by ring]
      congr 1; rw [← (hsum_γ y (hx.trans hxy) hy).tsum_sub (hsum_γ x hx (hxy.trans hy))]
      exact tsum_congr fun p => by ring
    have htsum_bd : |∑' p : ℕ+, z p l * (γ p y - γ p x)| ≤ y - x := by
      have hterm : ∀ p : ℕ+, ‖z p l * (γ p y - γ p x)‖ ≤ c_l p * (y - x) := fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hz p l) (hγ_le p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hnorm : ‖∑' p : ℕ+, z p l * (γ p y - γ p x)‖ ≤ ∑' p : ℕ+, c_l p * (y - x) :=
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hc_plain.1.mul_right _))).trans
          (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hc_plain.1.mul_right _))
            (hc_plain.1.mul_right _))
      rw [Real.norm_eq_abs, tsum_mul_right] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_right hc_plain.2 (by linarith only [hxy])).trans_eq (one_mul _))
    rw [hdiff]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith only [hxy])]; linarith only [htsum_bd])
  -- Main claim for every `x ∈ [0, 1]`:
  refine ⟨idx, hinj, fun x hx0 hx1 => ?_⟩
  -- Pick `τ_x := argmax {tVal τ | τ : Fin N_T, tVal τ ≤ x}`!
  let S_le : Finset (Fin N_T) := Finset.univ.filter fun τ => tVal τ ≤ x
  have hSle_ne : S_le.Nonempty := ⟨τ_0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht0]; exact hx0⟩⟩
  obtain ⟨τ_x, hτx_mem, hτx_max⟩ := Finset.exists_max_image S_le tVal hSle_ne
  have hτx_le : tVal τ_x ≤ x := (Finset.mem_filter.mp hτx_mem).2
  -- (a) ZERO indicator change between `x` and `tVal τ_x` (because every `G r` is in `tVal`!):
  have hind_eq : ∀ l : Fin nList, (G (idx l) ≤ x) ↔ (G (idx l) ≤ tVal τ_x) := fun l => by
    constructor
    · intro hle
      let τ_l : Fin N_T := eT (Sum.inl (idx l))
      have htl_val : tVal τ_l = G (idx l) := by simp [tVal, τ_l, tValRaw]
      have htl_mem : τ_l ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [htl_val]; exact hle⟩
      rw [← htl_val]; exact hτx_max τ_l htl_mem
    · exact fun hle => hle.trans hτx_le
  -- (b) Gap `x - tVal τ_x ≤ 1 / (10 * nList)` (because the uniform `1 / (10 * nList)` grid is in `tVal`!):
  have hgap : x - tVal τ_x ≤ 1 / ((10 * nList : ℕ) : ℝ) := by
    let uNat : ℕ := min (10 * nList) (Nat.floor (x * ((10 * nList : ℕ) : ℝ)))
    have hu_lt : uNat < 10 * nList + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    let τ_u : Fin N_T := eT (Sum.inr (Sum.inr ⟨uNat, hu_lt⟩))
    have h10p : (0 : ℝ) < ((10 * nList : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 * nList)
    have htu_val : tVal τ_u = (uNat : ℝ) / ((10 * nList : ℕ) : ℝ) := by simp [tVal, τ_u, tValRaw]
    have htu_le : tVal τ_u ≤ x := by
      rw [htu_val, div_le_iff₀ h10p]
      have hfl : (Nat.floor (x * ((10 * nList : ℕ) : ℝ)) : ℝ) ≤ x * ((10 * nList : ℕ) : ℝ) := Nat.floor_le (by positivity)
      exact (show (uNat : ℝ) ≤ (Nat.floor (x * ((10 * nList : ℕ) : ℝ)) : ℝ) by exact_mod_cast min_le_right _ _).trans hfl
    have htu_le_τx : tVal τ_u ≤ tVal τ_x := hτx_max τ_u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu_le⟩)
    by_cases htop : 10 * nList ≤ Nat.floor (x * ((10 * nList : ℕ) : ℝ))
    · have hu_eq : uNat = 10 * nList := min_eq_left htop
      have h1 : tVal τ_u = 1 := by rw [htu_val, hu_eq, div_self h10p.ne']
      linarith only [h1, htu_le_τx, hx1, show (0 : ℝ) ≤ 1 / ((10 * nList : ℕ) : ℝ) by positivity]
    · push Not at htop
      have hu_eq : uNat = Nat.floor (x * ((10 * nList : ℕ) : ℝ)) := min_eq_right htop.le
      have hlt_fl : x * ((10 * nList : ℕ) : ℝ) < (uNat : ℝ) + 1 := by rw [hu_eq]; exact Nat.lt_floor_add_one _
      have hdiv : x < tVal τ_u + 1 / ((10 * nList : ℕ) : ℝ) := by
        rw [htu_val, ← add_div, lt_div_iff₀ h10p]; exact hlt_fl
      linarith only [hdiv, htu_le_τx]
  -- (c) Exact algebraic decomposition of `∑_l d_l(τ_x) * data.Z · l` and `∑_l d_l(τ_x) * data.E · l`!
  let dVal : Fin nList → ℝ → ℝ := fun l t => (if G (idx l) ≤ t then (1 : ℝ) else 0) - prof l t
  have hZ_total_eq : (fun a : Fin data.k => ∑ l : Fin nList, dVal l (tVal τ_x) * data.Z a l) =
      ∑ i : Fin data.m, (etaReal i (tVal τ_x) + actCtrl i (tVal τ_x)) := by
    ext a
    simp only [Finset.sum_apply, Pi.add_apply]
    rw [hsum_by_grp]
    have hsplit : ∀ i : Fin data.m,
        ∑ u : Fin (data.grpCard i), dVal (eGrp i u) (tVal τ_x) * data.Z a (eGrp i u) =
        etaReal i (tVal τ_x) a +
          ∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * data.Z a (eGrp i u) := fun i => by
      dsimp only [etaReal, dVal]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [hidx_grp i u]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    -- Show `∑_i ∑_u (qTilde - prof) * Z a = ∑_l actCtrl l (tVal τ_x) a` via `data.ZR_id` + `data.R_block_diag`!
    have hshift_i : ∀ i : Fin data.m,
        ∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * data.Z a (eGrp i u) =
        if data.blockOf a = i then ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) a else 0 := fun i => by
      have hdiff_u : ∀ u, qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x) =
          ∑ b' : Fin data.k, data.R (eGrp i u) b' * ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b' :=
        fun u => by dsimp only [qTilde]; ring
      simp_rw [hdiff_u, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcol_ZR : ∀ b' : Fin data.k,
          ∑ u : Fin (data.grpCard i), data.R (eGrp i u) b' * (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') *
              data.Z a (eGrp i u) =
          (if data.blockOf b' = i then (if a = b' then (1 : ℝ) else 0) else 0) *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') := fun b' => by
        have hfact : ∑ u : Fin (data.grpCard i), data.R (eGrp i u) b' * (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') *
              data.Z a (eGrp i u) =
            (∑ u : Fin (data.grpCard i), data.Z a (eGrp i u) * data.R (eGrp i u) b') *
              (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [hfact]; congr 1
        by_cases hbi : data.blockOf b' = i
        · rw [ite_eq_left hbi]
          have hfull : ∑ l : Fin nList, data.Z a l * data.R l b' = ∑ u : Fin (data.grpCard i), data.Z a (eGrp i u) * data.R (eGrp i u) b' := by
            rw [hsum_by_grp]
            rw [Finset.sum_eq_single i (fun i' _ hne => Finset.sum_eq_zero fun u _ => by
              rw [data.R_block_diag (eGrp i' u) b' (by rw [heGrp i' u, hbi]; exact hne.symm), mul_zero]) (by simp)]
          rw [← hfull]; exact data.ZR_id a b'
        · rw [ite_eq_right hbi]
          exact Finset.sum_eq_zero fun u _ => by rw [data.R_block_diag (eGrp i u) b' (by rw [heGrp i u]; exact hbi), mul_zero]
      simp_rw [hcol_ZR]
      by_cases hai : data.blockOf a = i
      · rw [ite_eq_left hai, Finset.sum_eq_single a (fun b' _ hne => by
            split_ifs with h1 h2
            · exact absurd h2.symm hne
            · simp
            · simp) (by simp)]
        simp [hai]
      · rw [ite_eq_right hai]; exact Finset.sum_eq_zero fun b' _ => by
          by_cases hEq : a = b'
          · subst hEq; simp [hai]
          · simp [hEq]
    simp_rw [hshift_i]
    rw [Finset.sum_ite_eq Finset.univ (data.blockOf a), ite_eq_left (Finset.mem_univ _)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l : Fin data.m => l.1 ≤ (data.blockOf a).1))
      fun l _ hl => by
        have hlt : (data.blockOf a).1 < l.1 := by
          by_contra hge; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
        exact hact_supp l (tVal τ_x) a hlt]
  -- (d) Exact `E`-row cancellation (`∑_l d_l(τ_x) * E c l = ∑_i ∑_u (1 - qTilde) * E c (eGrp i u)`)!
  have hE_total_eq : ∀ c' : Fin q,
      ∑ l : Fin nList, dVal l (tVal τ_x) * data.E c' l =
      ∑ i : Fin data.m, ∑ u : Fin (data.grpCard i),
        ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * data.E c' (eGrp i u) := fun c' => by
    rw [hsum_by_grp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ u : Fin (data.grpCard i), dVal (eGrp i u) (tVal τ_x) * data.E c' (eGrp i u) =
        (∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * data.E c' (eGrp i u)) +
        (∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * data.E c' (eGrp i u)) := by
      dsimp only [dVal]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [hidx_grp i u]; ring
    rw [hsplit]
    have hzero : ∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * data.E c' (eGrp i u) = 0 := by
      have hdiff_u : ∀ u, qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x) =
          ∑ b' : Fin data.k, data.R (eGrp i u) b' * ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b' :=
        fun u => by dsimp only [qTilde]; ring
      simp_rw [hdiff_u, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b' _ => ?_
      have hfact : ∑ u : Fin (data.grpCard i), data.R (eGrp i u) b' *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') * data.E c' (eGrp i u) =
          (∑ u : Fin (data.grpCard i), data.E c' (eGrp i u) * data.R (eGrp i u) b') *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) b') := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
      rw [hfact]
      by_cases hbi : data.blockOf b' = i
      · have hfull : ∑ l : Fin nList, data.E c' l * data.R l b' = ∑ u : Fin (data.grpCard i), data.E c' (eGrp i u) * data.R (eGrp i u) b' := by
          rw [hsum_by_grp]
          rw [Finset.sum_eq_single i (fun i' _ hne => Finset.sum_eq_zero fun u _ => by
            rw [data.R_block_diag (eGrp i' u) b' (by rw [heGrp i' u, hbi]; exact hne.symm), mul_zero]) (by simp)]
        rw [← hfull, data.ER_zero c' b', zero_mul]
      · have h0 : ∑ u : Fin (data.grpCard i), data.E c' (eGrp i u) * data.R (eGrp i u) b' = 0 :=
          Finset.sum_eq_zero fun u _ => by rw [data.R_block_diag (eGrp i u) b' (by rw [heGrp i u]; exact hbi), mul_zero]
        rw [h0, zero_mul]
    rw [hzero, add_zero]
  -- (e) Prove BOTH conclusions (`a`-row bound and `e ∈ H` representative for every `r_μ : Fin M_fam`)!
  constructor
  · -- **(1) Auxiliary `a`-row bound `≤ q^{20000000} * p^{12}` at `x`!**
    intro p
    have hsplit_x : ∑ l : Fin nList, dVal l x * aRow p l =
        (∑ l : Fin nList, dVal l (tVal τ_x) * aRow p l) +
        (∑ l : Fin nList, (prof l (tVal τ_x) - prof l x) * aRow p l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [dVal]; rw [show (if G (idx l) ≤ x then (1 : ℝ) else 0) = if G (idx l) ≤ tVal τ_x then (1 : ℝ) else 0 by
        by_cases h : G (idx l) ≤ tVal τ_x
        · rw [ite_eq_left ((hind_eq l).mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h ((hind_eq l).mp h')), ite_eq_right h]]; ring
    have hinterp_a : |∑ l : Fin nList, (prof l (tVal τ_x) - prof l x) * aRow p l| ≤ 1 := by
      calc _ ≤ ∑ l : Fin nList, |(prof l (tVal τ_x) - prof l x) * aRow p l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin nList, (2 * (1 / ((10 * nList : ℕ) : ℝ))) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul, abs_sub_comm]
            have h1 := (hprof_lip l (tVal τ_x) x (ht01 τ_x).1 hτx_le hx1).trans (mul_le_mul_of_nonneg_left hgap (by norm_num))
            exact (mul_le_mul h1 (haRow p l) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        _ = (nList : ℝ) * (2 * (1 / ((10 * nList : ℕ) : ℝ))) := by simp
        _ ≤ 1 := by
            have h1 : (nList : ℝ) * (2 * (1 / ((10 * nList : ℕ) : ℝ))) = 1 / 5 := by
              push_cast; field_simp [show (nList : ℝ) ≠ 0 by positivity]; ring
            linarith only [h1]
    have hτx_a : |∑ l : Fin nList, dVal l (tVal τ_x) * aRow p l| ≤ (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) +
        10 * (q : ℝ) ^ (10000001 : ℕ)) := by
      rw [hsum_by_grp]
      have hgrp_a : ∀ i : Fin data.m,
          |∑ u : Fin (data.grpCard i), dVal (eGrp i u) (tVal τ_x) * aRow p (eGrp i u)| ≤
          (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ) := fun i => by
        have hsp : ∑ u : Fin (data.grpCard i), dVal (eGrp i u) (tVal τ_x) * aRow p (eGrp i u) =
            (∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * aRow p (eGrp i u)) +
            (∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * aRow p (eGrp i u)) := by
          dsimp only [dVal]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [hidx_grp i u]; ring
        rw [hsp]
        have h1 := (hrealStar i).2.1 (tVal τ_x) (ht01 τ_x).1 (ht01 τ_x).2 p
        -- Bound shift via `data.R_l1`:
        let uAct : Fin data.k → ℝ := fun a =>
          if data.blockOf a = i then ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x) a else 0
        have huAct_l2 : l2Norm uAct ≤ 10 * (q : ℝ) ^ (10000001 : ℕ) := by
          have hl2_le : l2Norm uAct ≤ l2Norm (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l (tVal τ_x)) := by
            unfold l2Norm l2NormSq; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
            dsimp only [uAct]; split_ifs
            · simp only [Finset.sum_apply, le_refl]
            · simp [sq_nonneg]
          have hcard_le : ((Finset.univ.filter fun l : Fin data.m => l.1 ≤ i.1).card : ℝ) ≤ 5 * (q : ℝ) := by
            have h1' : (Finset.univ.filter fun l : Fin data.m => l.1 ≤ i.1).card ≤ data.m :=
              (Finset.card_filter_le _ _).trans_eq (by simp)
            have h2' : data.m ≤ 2 * data.k + 1 := data.m_le
            exact_mod_cast (show (Finset.univ.filter fun l : Fin data.m => l.1 ≤ i.1).card ≤ 5 * q by omega)
          calc l2Norm uAct ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), l2Norm (actCtrl l (tVal τ_x)) :=
                hl2_le.trans (l2Norm_sum_le _ _)
            _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) :=
                Finset.sum_le_sum fun l _ => hact_norm l (tVal τ_x)
            _ = ((Finset.univ.filter fun l : Fin data.m => l.1 ≤ i.1).card : ℝ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by simp
            _ ≤ (5 * (q : ℝ)) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = 10 * (q : ℝ) ^ (10000001 : ℕ) := by
                have hq_succ : (q : ℝ) ^ (10000001 : ℕ) = (q : ℝ) * (q : ℝ) ^ (10 ^ 7 : ℕ) := pow_succ' (q : ℝ) (10 ^ 7)
                rw [hq_succ]; generalize (q : ℝ) ^ (10 ^ 7 : ℕ) = Q7; ring
        have h2 : |∑ u : Fin (data.grpCard i), (qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)) * aRow p (eGrp i u)| ≤
            10 * (q : ℝ) ^ (10000001 : ℕ) := by
          have hdiff_u : ∀ u, qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x) = ∑ a : Fin data.k, data.R (eGrp i u) a * uAct a := fun u => by
            dsimp only [qTilde, uAct]; rw [add_sub_cancel_left]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hbi : data.blockOf a = i
            · rw [ite_eq_left hbi]
            · rw [ite_eq_right hbi, data.R_block_diag (eGrp i u) a (by rw [heGrp i u]; exact hbi), zero_mul, mul_zero]
          calc _ ≤ ∑ u : Fin (data.grpCard i), |qTilde i u (tVal τ_x) - prof (eGrp i u) (tVal τ_x)| * |aRow p (eGrp i u)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ => abs_mul _ _)
            _ ≤ ∑ u : Fin (data.grpCard i), |∑ a : Fin data.k, data.R (eGrp i u) a * uAct a| :=
                Finset.sum_le_sum fun u _ => by rw [hdiff_u u]; exact (mul_le_mul_of_nonneg_left (haRow p _) (abs_nonneg _)).trans_eq (mul_one _)
            _ ≤ ∑ l : Fin nList, |∑ a : Fin data.k, data.R l a * uAct a| := by
                rw [hsum_by_grp]
                exact Finset.single_le_sum
                  (f := fun i' => ∑ u : Fin (data.grpCard i'), |∑ a : Fin data.k, data.R (eGrp i' u) a * uAct a|)
                  (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            _ ≤ l2Norm uAct := data.R_l1 i uAct (fun a ha => by dsimp only [uAct]; rw [ite_eq_right ha])
            _ ≤ 10 * (q : ℝ) ^ (10000001 : ℕ) := huAct_l2
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hm_le : (data.m : ℝ) ≤ 5 * (q : ℝ) := by
        have h1' : data.m ≤ 2 * data.k + 1 := data.m_le
        exact_mod_cast (show data.m ≤ 5 * q by omega)
      calc _ ≤ ∑ i : Fin data.m, |∑ u : Fin (data.grpCard i), dVal (eGrp i u) (tVal τ_x) * aRow p (eGrp i u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin data.m, ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) :=
            Finset.sum_le_sum fun i _ => hgrp_a i
        _ = (data.m : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
    rw [hsplit_x]
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
    have hq_abs : (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1 ≤ (q : ℝ) ^ (20000000 : ℕ) := by
      have h1 : (q : ℝ) ^ (1020 : ℕ) ≤ (q : ℝ) ^ (10000001 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (10000002 : ℕ) := one_le_pow₀ (by exact_mod_cast hq1)
      have h3 : (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1 ≤ 56 * (q : ℝ) ^ (10000002 : ℕ) := by
        have hm := mul_le_mul_of_nonneg_left (show (q : ℝ) ^ (1020 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ) ≤ 11 * (q : ℝ) ^ (10000001 : ℕ) by linarith only [h1])
          (by positivity : (0 : ℝ) ≤ 5 * (q : ℝ))
        have hrew : (5 * (q : ℝ)) * (11 * (q : ℝ) ^ (10000001 : ℕ)) = 55 * (q : ℝ) ^ (10000002 : ℕ) := by
          rw [show (10000002 : ℕ) = 10000001 + 1 from rfl, pow_succ']
          generalize (q : ℝ) ^ (10000001 : ℕ) = Q7; ring
        linarith only [hm, h2, hrew]
      calc _ ≤ 56 * (q : ℝ) ^ (10000002 : ℕ) := h3
        _ ≤ (q : ℝ) * (q : ℝ) ^ (10000002 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (10000003 : ℕ) := by rw [show (10000003 : ℕ) = 10000002 + 1 from rfl]; exact (pow_succ' (q : ℝ) 10000002).symm
        _ ≤ (q : ℝ) ^ (20000000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have hfin : (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1 ≤
        ((5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1) * (p.1 : ℝ) ^ (12 : ℕ) := by
      have hm1 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ 50 * (q : ℝ) ^ (10000002 : ℕ))
      have hq1021 : (q : ℝ) ^ (1021 : ℕ) = (q : ℝ) * (q : ℝ) ^ (1020 : ℕ) := pow_succ' (q : ℝ) 1020
      have hq10000002 : (q : ℝ) ^ (10000002 : ℕ) = (q : ℝ) * (q : ℝ) ^ (10000001 : ℕ) := pow_succ' (q : ℝ) 10000001
      have hrew1 : (5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1 =
          5 * (q : ℝ) ^ (1021 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 50 * (q : ℝ) ^ (10000002 : ℕ) + 1 := by
        rw [hq1021, hq10000002]
        generalize (q : ℝ) ^ (1020 : ℕ) = Qa; generalize (q : ℝ) ^ (10000001 : ℕ) = Qb; ring
      have hrew2 : ((5 * (q : ℝ)) * ((q : ℝ) ^ (1020 : ℕ) + 10 * (q : ℝ) ^ (10000001 : ℕ)) + 1) * (p.1 : ℝ) ^ (12 : ℕ) =
          5 * (q : ℝ) ^ (1021 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + 50 * (q : ℝ) ^ (10000002 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) + (p.1 : ℝ) ^ (12 : ℕ) := by
        rw [hq1021, hq10000002]
        generalize (q : ℝ) ^ (1020 : ℕ) = Qa; generalize (q : ℝ) ^ (10000001 : ℕ) = Qb; ring
      linarith only [hm1, hp1, hrew1, hrew2]
    exact (abs_add_le _ _).trans ((add_le_add hτx_a hinterp_a).trans (hfin.trans (mul_le_mul_of_nonneg_right hq_abs (by positivity))))
  · -- **(2) Representative `e ∈ H` for every `r_μ : Fin M_fam`!**
    intro r_μ
    let μ := μFam r_μ
    have hμ : IsProbVec μ := hμFam r_μ
    -- (i) Interpolation piece `dVec(x) - dVec(τ_x) ∈ H` with `extStarNorm ≤ 1` → `e_interp` via `prop_local_single`!
    let vInterp : Fin m → ℝ := ∑ l : Fin nList, (prof l (tVal τ_x) - prof l x) • v l
    have hvInterp_H : vInterp ∈ H := Submodule.sum_mem H fun l _ => H.smul_mem _ (hvH l)
    have hvInterp_norm : extStarNorm E vInterp ≤ 1 := by
      have hstar_sum : ∀ (S : Finset (Fin nList)) (f : Fin nList → Fin m → ℝ),
          extStarNorm E (∑ l ∈ S, f l) ≤ ∑ l ∈ S, extStarNorm E (f l) := fun S f => by
        induction S using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact le_of_eq (by rw [show (0 : Fin m → ℝ) = (0 : ℝ) • 0 by simp, (extStarNorm_props E).2.1, abs_zero, zero_mul])
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact ((extStarNorm_props E).2.2.1 _ _).trans (add_le_add le_rfl ih)
      calc extStarNorm E vInterp
          ≤ ∑ l : Fin nList, |prof l (tVal τ_x) - prof l x| * extStarNorm E (v l) :=
            (hstar_sum _ _).trans_eq (Finset.sum_congr rfl fun l _ => (extStarNorm_props E).2.1 _ _)
        _ ≤ ∑ _l : Fin nList, (2 * (1 / ((10 * nList : ℕ) : ℝ))) := Finset.sum_le_sum fun l _ => by
            rw [abs_sub_comm]
            have h1 := (hprof_lip l (tVal τ_x) x (ht01 τ_x).1 hτx_le hx1).trans (mul_le_mul_of_nonneg_left hgap (by norm_num))
            exact (mul_le_mul h1 (hv_norm l) ((extStarNorm_props E).1 (v l)) (by positivity)).trans_eq (mul_one _)
        _ = (nList : ℝ) * (2 * (1 / ((10 * nList : ℕ) : ℝ))) := by simp
        _ ≤ 1 := by
            have h1 : (nList : ℝ) * (2 * (1 / ((10 * nList : ℕ) : ℝ))) = 1 / 5 := by
              push_cast; field_simp [show (nList : ℝ) ≠ 0 by positivity]; ring
            linarith only [h1]
    obtain ⟨e_int, he_intH, he_intK, he_intΛ, he_intPair⟩ := prop_local_single hd E hKH hb_lo hb1 hν₀ hvInterp_H hvInterp_norm
    -- (ii) `E`-residual piece `vE := S (∑_l d_l(τ_x) • data.E · l) ∈ H` with `extStarNorm ≤ 1` → `e_E` via `prop_local_single`!
    let eVec : Fin q → ℝ := fun c' => ∑ l : Fin nList, dVal l (tVal τ_x) * data.E c' l
    let vE : Fin m → ℝ := S eVec
    have hvE_H : vE ∈ H := hSH eVec
    have hvE_norm : extStarNorm E vE ≤ 1 := by
      have he_coord : ∀ c' : Fin q, |eVec c'| ≤ 5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))) := fun c' => by
        dsimp only [eVec]; rw [hE_total_eq c']
        have hscale_pos : (0 : ℝ) < 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by positivity
        have hi_bd : ∀ i : Fin data.m,
            |∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * data.E c' (eGrp i u)| ≤
            (q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) := fun i => by
          have h1 : |∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) *
                (data.E c' (eGrp i u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (1020 : ℕ) :=
            (hrealStar i).1 (tVal τ_x) (ht01 τ_x).1 (ht01 τ_x).2 c'
          have hmul := mul_le_mul_of_nonneg_right h1 hscale_pos.le
          have hrew : |∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) *
                (data.E c' (eGrp i u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| *
              (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) =
              |∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * data.E c' (eGrp i u)| := by
            conv_lhs => arg 2; rw [← abs_of_pos hscale_pos]
            rw [← abs_mul, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun u _ => by rw [mul_assoc, div_mul_cancel₀ _ hscale_pos.ne']
          rwa [hrew] at hmul
        have hm_le : (data.m : ℝ) ≤ 5 * (q : ℝ) := by have := data.m_le; exact_mod_cast (show data.m ≤ 5 * q by omega)
        calc _ ≤ ∑ i : Fin data.m, |∑ u : Fin (data.grpCard i), ((if G ((hStar i).1 u) ≤ tVal τ_x then (1 : ℝ) else 0) - qTilde i u (tVal τ_x)) * data.E c' (eGrp i u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin data.m, ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))) :=
              Finset.sum_le_sum fun i _ => hi_bd i
          _ = (data.m : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))) := by simp
          _ ≤ 5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
      have hl2_e : l2Norm eVec ≤ Real.sqrt (q : ℝ) * (5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))) := by
        unfold l2Norm l2NormSq
        have hsq : ∑ c' : Fin q, (eVec c') ^ 2 ≤ (q : ℝ) * (5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))) ^ 2 := by
          calc _ ≤ ∑ _c' : Fin q, (5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))) ^ 2 :=
                Finset.sum_le_sum fun c' _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (he_coord c') 2
            _ = _ := by simp
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul hq_pos.le, Real.sqrt_sq (by positivity)] at hrt
      calc extStarNorm E vE ≤ Real.sqrt (q : ℝ) * l2Norm eVec := hS_norm eVec
        _ ≤ Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))))) :=
            mul_le_mul_of_nonneg_left hl2_e (Real.sqrt_nonneg _)
        _ ≤ 1 := by
            have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
            have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
              have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1_r])
                _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
            have hrew : Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (5 * (q : ℝ) * ((q : ℝ) ^ (1020 : ℕ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))))) =
                10 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (1021 : ℕ) * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by
              rw [show (1021 : ℕ) = 1020 + 1 from rfl, pow_succ']
              generalize (q : ℝ) ^ (1020 : ℕ) = Qa; generalize (q : ℝ) ^ (-10000 : ℤ) = Qb; ring
            rw [hrew, hsq]
            calc 10 * (q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)
                ≤ 10 * (q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity)
              _ = 10 * (q : ℝ) ^ (-8977 : ℤ) := by
                  have h1 : (q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) = (q : ℝ) ^ (-8977 : ℤ) := by
                    have hq23 : (q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * (q : ℝ) = (q : ℝ) ^ (1023 : ℕ) := by
                      rw [show (1023 : ℕ) = 1022 + 1 from rfl, show (1022 : ℕ) = 1021 + 1 from rfl, pow_succ', pow_succ']
                      generalize (q : ℝ) ^ (1021 : ℕ) = Q0; ring
                    rw [hq23, ← zpow_natCast, ← zpow_add₀ hq_pos.ne']; congr 1
                  have h10rew : 10 * (q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) =
                      10 * ((q : ℝ) * (q : ℝ) ^ (1021 : ℕ) * (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) := by
                    generalize (q : ℝ) ^ (1021 : ℕ) = Qa; generalize (q : ℝ) ^ (-10000 : ℤ) = Qb; ring
                  linarith only [h1, h10rew]
              _ ≤ 1 := by
                  have h10 : (10 : ℝ) ≤ (q : ℝ) ^ (8977 : ℕ) :=
                    (by linarith only [hq_ge100] : (10 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
                      (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
                  have hm := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-8977 : ℤ))
                  have hinv : (q : ℝ) ^ (8977 : ℕ) * (q : ℝ) ^ (-8977 : ℤ) = 1 := by
                    rw [← zpow_natCast, ← zpow_add₀ hq_pos.ne']; norm_num
                  linarith only [hm, hinv]
    obtain ⟨e_E, he_EH, he_EK, he_EΛ, he_EPair⟩ := prop_local_single hd E hKH hb_lo hb1 hν₀ hvE_H hvE_norm
    -- (iii) Main `Z`-part `xZ := S (Ymat.mulVec (∑_i (etaReal i (tVal τ_x) + actCtrl i (tVal τ_x)))) ∈ H`:
    let zTot : Fin data.k → ℝ := ∑ i : Fin data.m, (etaReal i (tVal τ_x) + actCtrl i (tVal τ_x))
    let xZ : Fin m → ℝ := S (Ymat.mulVec zTot)
    have hxZ_H : xZ ∈ H := hSH _
    -- Bound `extSeminorm E xZ ≤ q^{15000000}`:
    have hxZ_Λ : extSeminorm E xZ ≤ (q : ℝ) ^ (15000000 : ℕ) := by
      have hzTot_l2 : l2Norm zTot ≤ (5 * (q : ℝ)) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by
        have hm_le : (data.m : ℝ) ≤ 5 * (q : ℝ) := by have := data.m_le; exact_mod_cast (show data.m ≤ 5 * q by omega)
        calc l2Norm zTot ≤ ∑ i : Fin data.m, (l2Norm (etaReal i (tVal τ_x)) + l2Norm (actCtrl i (tVal τ_x))) :=
              (l2Norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => l2Norm_add_le _ _)
          _ ≤ ∑ _i : Fin data.m, ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) :=
              Finset.sum_le_sum fun i _ => add_le_add ((hrealStar i).2.2.2 (tVal τ_x) (ht01 τ_x).1 (ht01 τ_x).2) (hact_norm i (tVal τ_x))
          _ = (data.m : ℝ) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (5 * (q : ℝ)) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
      have h1 := (le_max_right _ _).trans (hS_norm (Ymat.mulVec zTot))
      have h2 := prior_Ymat_op_le hq1 hX data hk_le zTot
      have hsq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1_r])
          _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
      calc extSeminorm E xZ ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm zTot) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ ≤ (q : ℝ) * (2 * (q : ℝ) * ((5 * (q : ℝ)) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)))) :=
            mul_le_mul hsq (mul_le_mul_of_nonneg_left hzTot_l2 (by positivity))
              (mul_nonneg (by positivity) (l2Norm_nonneg _)) hq_pos.le
        _ ≤ (q : ℝ) ^ (15000000 : ℕ) := by
            have hp1 : (q : ℝ) ^ (102000 : ℕ) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
            have h3 : (q : ℝ) * (2 * (q : ℝ) * ((5 * (q : ℝ)) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)))) ≤
                30 * (q : ℝ) ^ (10000003 : ℕ) := by
              have hm := mul_le_mul_of_nonneg_left (show (q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ) ≤ 3 * (q : ℝ) ^ (10 ^ 7 : ℕ) by linarith only [hp1])
                (by positivity : (0 : ℝ) ≤ 10 * (q : ℝ) ^ (3 : ℕ))
              have hrew1 : (q : ℝ) * (2 * (q : ℝ) * ((5 * (q : ℝ)) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)))) =
                  10 * (q : ℝ) ^ (3 : ℕ) * ((q : ℝ) ^ (102000 : ℕ) + 2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by
                generalize (q : ℝ) ^ (102000 : ℕ) = Qa; generalize (q : ℝ) ^ (10 ^ 7 : ℕ) = Qb; ring
              have hrew2 : 10 * (q : ℝ) ^ (3 : ℕ) * (3 * (q : ℝ) ^ (10 ^ 7 : ℕ)) = 30 * (q : ℝ) ^ (10000003 : ℕ) := by
                rw [show (10000003 : ℕ) = 3 + 10 ^ 7 by norm_num, pow_add]
                generalize (q : ℝ) ^ (10 ^ 7 : ℕ) = Qb; ring
              linarith only [hm, hrew1, hrew2]
            calc _ ≤ 30 * (q : ℝ) ^ (10000003 : ℕ) := h3
              _ ≤ (q : ℝ) * (q : ℝ) ^ (10000003 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
              _ = (q : ℝ) ^ (10000004 : ℕ) := by rw [show (10000004 : ℕ) = 10000003 + 1 from rfl]; exact (pow_succ' (q : ℝ) 10000003).symm
              _ ≤ (q : ℝ) ^ (15000000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    -- Bound `|m(μ) · V xZ|` from `hgame` at `(hStar, τ_x, r_μ)` + `(hStar, τ_0, r_neg)` (and the negated pair)!
    have hcb_ge1 : 1 ≤ costCb E b H Ksub ν₀ μ := by
      unfold costCb
      have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
      have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
        have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by rw [← hfr_eq]; exact_mod_cast hfr
        linarith only [this]
      rw [hsub]
      have hu0 : ∀ j : Fin d, 1 ≤ lawU ν₀ j := fun j => by
        unfold lawU lawUnsigned
        linarith [mul_nonneg hd_pos.le (add_nonneg (hν₀.1 (j, true)) (hν₀.1 (j, false)))]
      have hΔ_nn : 0 ≤ extDelta E H Ksub (lawU ν₀) := (extGamma_mono_subspace hd E hKH hu0).2
      have hE_nn : 0 ≤ priceEntropy ν₀ μ := priceEntropy_nonneg hν₀ hμ
      have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
        rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
        exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hm1 : 1 ≤ b ^ (-2 : ℤ) * (q : ℝ) := by nlinarith only [hb_inv, hq1_r]
      have hm2 : 0 ≤ b * (extDelta E H Ksub (lawU ν₀) + priceEntropy ν₀ μ) := mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)
      linarith only [hm1, hm2]
    have hcb_neg : ∀ μ' : Fin d × Bool → ℝ, costCb E b H Ksub ν₀ (lawNeg μ') = costCb E b H Ksub ν₀ μ' := fun μ' => by
      have h1 : symAvgLaw ν₀ = ν₀ := by ext s; dsimp only [symAvgLaw]; rw [congrFun hν₀_sym s]; ring
      simpa only [h1] using costCb_sym_lawNeg E b H Ksub ν₀ μ'
    have hside : ∀ rA rB : Fin M_fam, μFam rB = lawNeg (μFam rA) →
        dotProduct (lawMean (μFam rA)) (E.V.mulVec xZ) ≤
        ((2 * A_dual + 3) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam rA) +
        (2 * (q : ℝ) ^ (5000000 : ℕ)) * dualNormK E Ksub (lawMean (μFam rA)) := by
      intro rA rB hrB
      have hA_g := hgame (hStar, τ_x, rA) (hStar_adm τ_x rA)
      have hB_g := hgame (hStar, τ_0, rB) (hStar_adm τ_0 rB)
      rw [zero_add] at hA_g hB_g
      have hmean_neg : lawMean (μFam rB) = -lawMean (μFam rA) := by
        rw [hrB]; ext j; simp [lawMean, lawNeg]
      have hcb_B : costCb E b H Ksub ν₀ (μFam rB) = costCb E b H Ksub ν₀ (μFam rA) := by
        rw [hrB, hcb_neg]
      have hN_B : dualNormK E Ksub (lawMean (μFam rB)) = dualNormK E Ksub (lawMean (μFam rA)) := by
        rw [hmean_neg, dualNormK_neg hPosDef]
      -- At `τ_0`: `decodeEta ... τ_0 = 0`, and `tVal τ_0 = 0`!
      have hdec0 : ∀ i a, decodeEta M_net ε_net (hStar i).2 τ_0 a = 0 := fun i a => (hpassStar i).2.2.2.1 a
      -- Net error between `etaReal i (tVal τ_x)` and `decodeEta ... τ_x`:
      have hnet_err : dotProduct (lawMean (μFam rA))
            (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m, fun a => etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a)))) ≤
          1 / (100 * Real.sqrt (d : ℝ)) := by
        have hdot_star : ∀ w : Fin m → ℝ, dotProduct (lawMean (μFam rA)) (E.V.mulVec w) ≤ extStarNorm E w := fun w => by
          have hinf : ∀ j : Fin d, |E.V.mulVec w j| ≤ extStarNorm E w := fun j =>
            (extOutputInf_le_iff ((extStarNorm_props E).1 w)).mp
              (le_max_left (extOutputInf (E.V.mulVec w)) (extSeminorm E w)) j
          have hsum_abs : ∑ j : Fin d, |lawMean (μFam rA) j| ≤ 1 := by
            calc ∑ j : Fin d, |lawMean (μFam rA) j|
                ≤ ∑ j : Fin d, (μFam rA (j, true) + μFam rA (j, false)) := Finset.sum_le_sum fun j _ => by
                  unfold lawMean; exact (abs_sub _ _).trans_eq (by
                    rw [abs_of_nonneg ((hμFam rA).1 _), abs_of_nonneg ((hμFam rA).1 _)])
              _ = ∑ s : Fin d × Bool, μFam rA s := by
                  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => by simp
              _ = 1 := (hμFam rA).2
          calc _ ≤ |dotProduct (lawMean (μFam rA)) (E.V.mulVec w)| := le_abs_self _
            _ ≤ ∑ j : Fin d, |lawMean (μFam rA) j| * extStarNorm E w :=
                ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)).trans
                  (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hinf j) (abs_nonneg _))
            _ = (∑ j : Fin d, |lawMean (μFam rA) j|) * extStarNorm E w := (Finset.sum_mul ..).symm
            _ ≤ extStarNorm E w := (mul_le_mul_of_nonneg_right hsum_abs ((extStarNorm_props E).1 w)).trans_eq (one_mul _)
        have hl2_i : ∀ i : Fin data.m, l2Norm (fun a => etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a) ≤
            Real.sqrt (data.k : ℝ) * ε_net := fun i => by
          unfold l2Norm l2NormSq
          have hsq : ∑ a : Fin data.k, (etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a) ^ 2 ≤
              (data.k : ℝ) * ε_net ^ 2 := by
            calc _ ≤ ∑ _a : Fin data.k, ε_net ^ 2 := Finset.sum_le_sum fun a _ => by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hrealStar i).2.2.1 τ_x a) 2
              _ = _ := by simp
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε_pos.le] at hrt
        have hl2_tot : l2Norm (∑ i : Fin data.m, fun a => etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a) ≤
            (data.m : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net) := by
          calc _ ≤ ∑ i : Fin data.m, (Real.sqrt (data.k : ℝ) * ε_net) := (l2Norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hl2_i i)
            _ = _ := by simp
        calc _ ≤ extStarNorm E (S (Ymat.mulVec _)) := hdot_star _
          _ ≤ Real.sqrt (q : ℝ) * (2 * (q : ℝ) * ((data.m : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) :=
              (hS_norm _).trans (mul_le_mul_of_nonneg_left ((prior_Ymat_op_le hq1 hX data hk_le _).trans
                (mul_le_mul_of_nonneg_left hl2_tot (by positivity))) (Real.sqrt_nonneg _))
          _ = (data.m : ℝ) * (Real.sqrt (q : ℝ) * (2 * (q : ℝ) * (Real.sqrt (data.k : ℝ) * ε_net))) := by ring
          _ ≤ 1 / (100 * Real.sqrt (d : ℝ)) := hε_small
      -- Exact algebraic identity: `dot(m(rA), V xZ) = payoffTerm(τ_x, rA) + payoffTerm(τ_0, rB) + netErr`!
      have hid : dotProduct (lawMean (μFam rA)) (E.V.mulVec xZ) =
          dotProduct (lawMean (μFam rA)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) (tVal τ_x) +
              decodeEta M_net ε_net (hStar i).2 τ_x a)))) +
          dotProduct (lawMean (μFam rB)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) (tVal τ_0) +
              decodeEta M_net ε_net (hStar i).2 τ_0 a)))) +
          dotProduct (lawMean (μFam rA)) (E.V.mulVec (S (Ymat.mulVec (∑ i : Fin data.m,
            fun a => etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a)))) := by
        rw [hmean_neg, neg_dotProduct]
        have hvec : zTot =
            (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) (tVal τ_x) +
              decodeEta M_net ε_net (hStar i).2 τ_x a) -
            (∑ i : Fin data.m, fun a => hatControl (hExp i) (fun s => cStar i (priorPrefixOf hStar i) s a) (tVal τ_0) +
              decodeEta M_net ε_net (hStar i).2 τ_0 a) +
            (∑ i : Fin data.m, fun a => etaReal i (tVal τ_x) a - decodeEta M_net ε_net (hStar i).2 τ_x a) := by
          ext a; dsimp only [zTot, actCtrl]; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, ht0, hdec0, add_zero]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        dsimp only [xZ]
        rw [hvec, Matrix.mulVec_add, Matrix.mulVec_sub, map_add, map_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
          dotProduct_add, dotProduct_sub]; ring
      -- Combine `hA_g`, `hB_g`, `hnet_err`, and `1 ≤ costCb`!
      have hcb_A_ge1 : 1 ≤ costCb E b H Ksub ν₀ (μFam rA) := by
        unfold costCb
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
          have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by rw [← hfr_eq]; exact_mod_cast hfr
          linarith only [this]
        rw [hsub]
        have hu0 : ∀ j : Fin d, 1 ≤ lawU ν₀ j := fun j => by
          unfold lawU lawUnsigned
          linarith [mul_nonneg hd_pos.le (add_nonneg (hν₀.1 (j, true)) (hν₀.1 (j, false)))]
        have hΔ_nn : 0 ≤ extDelta E H Ksub (lawU ν₀) := (extGamma_mono_subspace hd E hKH hu0).2
        have hE_nn : 0 ≤ priceEntropy ν₀ (μFam rA) := priceEntropy_nonneg hν₀ (hμFam rA)
        have hb_inv : 1 ≤ b ^ (-2 : ℤ) := by
          rw [zpow_neg, show b ^ (2 : ℤ) = b ^ 2 by rfl]
          exact (one_le_inv₀ (sq_pos_of_pos hb0)).mpr (by nlinarith only [hb0, hb1])
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hm1 : 1 ≤ b ^ (-2 : ℤ) * (q : ℝ) := by nlinarith only [hb_inv, hq1_r]
        have hm2 : 0 ≤ b * (extDelta E H Ksub (lawU ν₀) + priceEntropy ν₀ (μFam rA)) := mul_nonneg hb0.le (add_nonneg hΔ_nn hE_nn)
        linarith only [hm1, hm2]
      dsimp only [priorPayoff] at hA_g hB_g
      rw [hcb_B, hN_B] at hB_g
      have h100 : 1 / (100 * Real.sqrt (d : ℝ)) ≤ 1 / Real.sqrt (d : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd_pos) (by linarith only [Real.sqrt_pos.mpr hd_pos])
      have h3_le : 3 / Real.sqrt (d : ℝ) ≤ (3 / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam rA) :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hcb_A_ge1 (by positivity))
      linarith only [hid, hA_g, hB_g, hnet_err, h100, h3_le,
        show 3 / Real.sqrt (d : ℝ) = 1 / Real.sqrt (d : ℝ) + 1 / Real.sqrt (d : ℝ) + 1 / Real.sqrt (d : ℝ) by ring,
        show (2 * A_dual + 3) / Real.sqrt (d : ℝ) * costCb E b H Ksub ν₀ (μFam rA) =
          2 * ((A_dual / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam rA)) +
          (3 / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ (μFam rA) by ring]
    obtain ⟨r_neg, hr_neg⟩ := hμNeg r_μ
    have hr_neg_back : μFam r_μ = lawNeg (μFam r_neg) := by
      rw [hr_neg]; ext ⟨j, sg⟩; cases sg <;> simp [lawNeg]
    have hpos_side := hside r_μ r_neg hr_neg
    have hneg_side := hside r_neg r_μ hr_neg_back
    rw [hr_neg, show lawMean (lawNeg μ) = -lawMean μ by ext j; simp [lawMean, lawNeg],
      neg_dotProduct, hcb_neg, dualNormK_neg hPosDef] at hneg_side
    have hxZ_pair : |dotProduct (lawMean μ) (E.V.mulVec xZ)| ≤
        ((2 * A_dual + 3) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ +
        (2 * (q : ℝ) ^ (5000000 : ℕ)) * dualNormK E Ksub (lawMean μ) :=
      abs_le.mpr ⟨by linarith only [hneg_side], hpos_side⟩
    -- Apply `terminal_allowance_adjust` on `Ksub` to absorb `2 * q^{5000000} * dualNormK`!
    obtain ⟨wK, hwK_mem, hwK_Λ, hxZw_pair⟩ := terminal_allowance_adjust hPosDef (lawMean μ) xZ
      (mul_nonneg (by positivity) (costCb_nonneg hd E hb0 hKH hν₀ hμ)) (by positivity) hxZ_pair
    -- Assemble `e := (xZ + wK) + e_E + e_int ∈ H`!
    let e : Fin m → ℝ := (xZ + wK) + e_E + e_int
    refine ⟨e, H.add_mem (H.add_mem (H.add_mem hxZ_H (hKH hwK_mem)) he_EH) he_intH, ?_, ?_, ?_⟩
    · -- `e - dVec(x) ∈ Ksub`!
      have hcoord_eq : ∑ l : Fin nList, dVal l (tVal τ_x) • v l - (xZ + vE) ∈ Ksub := by
        have hS_tot : xZ + vE = S (∑ l : Fin nList, dVal l (tVal τ_x) • coord (v l)) := by
          dsimp only [xZ, vE]
          rw [← map_add]; congr 1
          ext c'
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec]
          have hz_a : ∀ a : Fin data.k, zTot a = ∑ l : Fin nList, dVal l (tVal τ_x) * data.Z a l :=
            fun a => (congrFun hZ_total_eq a).symm
          simp_rw [hz_a]
          simp only [Ymat, Matrix.of_apply]
          have h1 : ∑ a : Fin data.k, (∑ l : Fin nList, coord (v l) c' * data.R l a) * (∑ l' : Fin nList, dVal l' (tVal τ_x) * data.Z a l') =
              ∑ l' : Fin nList, dVal l' (tVal τ_x) * (∑ a : Fin data.k, (∑ l : Fin nList, coord (v l) c' * data.R l a) * data.Z a l') := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun a _ => by ring
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [data.factor l' c']; ring
        rw [hS_tot]
        have hsum_K : ∑ l : Fin nList, dVal l (tVal τ_x) • (v l - S (coord (v l))) ∈ Ksub :=
          Submodule.sum_mem Ksub fun l _ => Ksub.smul_mem _ (by
            have := Ksub.neg_mem (hS_mod (v l) (hvH l)); simpa [neg_sub] using this)
        have heq_vec : ∑ l : Fin nList, dVal l (tVal τ_x) • v l - S (∑ l : Fin nList, dVal l (tVal τ_x) • coord (v l)) =
            ∑ l : Fin nList, dVal l (tVal τ_x) • (v l - S (coord (v l))) := by
          rw [map_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_sub]
        rwa [heq_vec]
      have hd_split : ∑ l : Fin nList, dVal l x • v l = (∑ l : Fin nList, dVal l (tVal τ_x) • v l) + vInterp := by
        dsimp only [vInterp, dVal]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show (if G (idx l) ≤ x then (1 : ℝ) else 0) = if G (idx l) ≤ tVal τ_x then (1 : ℝ) else 0 by
          by_cases h : G (idx l) ≤ tVal τ_x
          · rw [ite_eq_left ((hind_eq l).mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h ((hind_eq l).mp h')), ite_eq_right h]]
        rw [← add_smul]; congr 1; ring
      have he_sub : e - ∑ l : Fin nList, dVal l x • v l =
          wK + (e_E - vE) + (e_int - vInterp) - (∑ l : Fin nList, dVal l (tVal τ_x) • v l - (xZ + vE)) := by
        dsimp only [e]; rw [hd_split]; abel
      rw [he_sub]
      exact Ksub.sub_mem (Ksub.add_mem (Ksub.add_mem hwK_mem he_EK) he_intK) hcoord_eq
    · -- `extSeminorm E e ≤ q^{20000000}`!
      have htri1 := (extSeminorm_props E).2.2.2.2.1 ((xZ + wK) + e_E) e_int
      have htri2 := (extSeminorm_props E).2.2.2.2.1 (xZ + wK) e_E
      have htri3 := (extSeminorm_props E).2.2.2.2.1 xZ wK
      have h50E : extSeminorm E e_E ≤ 50 := he_EΛ
      have h50I : extSeminorm E e_int ≤ 50 := he_intΛ
      have hsum_le : (q : ℝ) ^ (15000000 : ℕ) + 2 * (q : ℝ) ^ (5000000 : ℕ) + 50 + 50 ≤ (q : ℝ) ^ (20000000 : ℕ) := by
        have hp1 : (q : ℝ) ^ (5000000 : ℕ) ≤ (q : ℝ) ^ (15000000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        have h100 : (100 : ℝ) ≤ (q : ℝ) ^ (15000000 : ℕ) :=
          (by linarith only [hq_ge100] : (100 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le
            (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
        calc _ ≤ 4 * (q : ℝ) ^ (15000000 : ℕ) := by linarith only [hp1, h100]
          _ ≤ (q : ℝ) * (q : ℝ) ^ (15000000 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
          _ = (q : ℝ) ^ (15000001 : ℕ) := by rw [show (15000001 : ℕ) = 15000000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 15000000).symm
          _ ≤ (q : ℝ) ^ (20000000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      dsimp only [e]; linarith only [htri1, htri2, htri3, hxZ_Λ, hwK_Λ, h50E, h50I, hsum_le]
    · -- `|m(μ) · V e| ≤ (10^{67} * A_star / √d) * costCb E b H Ksub ν₀ μ`!
      have hIb_le_Cb : costIb E b H Ksub ν₀ μ ≤ costCb E b H Ksub ν₀ μ := by
        unfold costIb costCb extDelta extG
        have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
        have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
          have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by rw [← hfr_eq]; exact_mod_cast hfr
          linarith only [this]
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hm := mul_le_mul_of_nonneg_left hq1_r (by positivity : (0 : ℝ) ≤ b ^ (-2 : ℤ))
        have hmul_b : 0 ≤ b * (q : ℝ) := mul_nonneg hb0.le hq_pos.le
        have hrew : b * ((Module.finrank ℝ H : ℝ) + extGamma E H (lawU ν₀) -
              ((Module.finrank ℝ Ksub : ℝ) + extGamma E Ksub (lawU ν₀)) + priceEntropy ν₀ μ) =
            b * (q : ℝ) + b * ((extGamma E H (lawU ν₀) - extGamma E Ksub (lawU ν₀)) + priceEntropy ν₀ μ) := by
          rw [← hsub]; ring
        rw [hrew, hsub]
        linarith only [hm, hmul_b]
      have hsplit_dot : dotProduct (lawMean μ) (E.V.mulVec e) =
          dotProduct (lawMean μ) (E.V.mulVec (xZ + wK)) +
          dotProduct (lawMean μ - lawMean ν₀) (E.V.mulVec e_E) +
          dotProduct (lawMean μ - lawMean ν₀) (E.V.mulVec e_int) := by
        dsimp only [e]; rw [hν₀_mean, sub_zero, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
      rw [hsplit_dot]
      have h1 := (he_EPair hμ).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hIb_le_Cb (by positivity)) (Real.sqrt_nonneg _))
      have h2 := (he_intPair hμ).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hIb_le_Cb (by positivity)) (Real.sqrt_nonneg _))
      have hcb_nn : 0 ≤ costCb E b H Ksub ν₀ μ := costCb_nonneg hd E hb0 hKH hν₀ hμ
      have hcoef : ((2 * A_dual + 3) + 2 * (10 : ℝ) ^ (30 : ℕ)) / Real.sqrt (d : ℝ) ≤
          (10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        dsimp only [A_dual]; nlinarith only [hA1]
      have htri :=
        (abs_add_le
          (dotProduct (lawMean μ) (E.V.mulVec (xZ + wK)) + dotProduct (lawMean μ - lawMean ν₀) (E.V.mulVec e_E))
          (dotProduct (lawMean μ - lawMean ν₀) (E.V.mulVec e_int))).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      have htot := mul_le_mul_of_nonneg_right hcoef hcb_nn
      linarith only [htri, hxZw_pair, h1, h2, htot,
        show ((2 * A_dual + 3) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ +
          (10 : ℝ) ^ (30 : ℕ) * costCb E b H Ksub ν₀ μ / Real.sqrt (d : ℝ) +
          (10 : ℝ) ^ (30 : ℕ) * costCb E b H Ksub ν₀ μ / Real.sqrt (d : ℝ) =
          (((2 * A_dual + 3) + 2 * (10 : ℝ) ^ (30 : ℕ)) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ by ring]

/-- **Full single-list theorem (`prior_single_list`, Section 8.5)**:
removes the finite family `μFam` via finite-set contradiction over the finite type `Fin nList → Fin K`! -/
private theorem prior_single_list {d m q nList K : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    (hfr_eq : Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hSH : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ l, v l ∈ H) (hv_norm : ∀ l, extStarNorm E (v l) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hX : ∀ l, l2NormSq (coord (v l)) ≤ (q : ℝ))
    (aRow : ℕ+ → Fin nList → ℝ) (haRow : ∀ p l, |aRow p l| ≤ 1) (haRow1 : ∀ l, aRow 1 l = 1)
    (z : ℕ+ → Fin nList → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin nList => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun l => coord (v l))) (hk_le : data.k ≤ 2 * q)
    (hsep_nPre : ∀ (i : Fin data.m) (hi : i.1 + 1 < data.m),
      (data.nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * (data.nPre ⟨i.1 + 1, hi⟩ : ℝ))
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : ∀ i : Fin data.m, 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    {ν₀ : Fin d × Bool → ℝ} (hν₀ : IsProbVec ν₀) (hν₀_mean : lawMean ν₀ = 0)
    (hν₀_sym : lawNeg ν₀ = ν₀)
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star) :
    let prof : Fin nList → ℝ → ℝ := fun l x => x + ∑' p : ℕ+, z p l * γ p x
    ∃ idx : Fin nList → Fin K,
      Function.Injective (fun l => G (idx l)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ p : ℕ+, |∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) * aRow p l| ≤
          (q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
        ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          ∃ e : Fin m → ℝ,
            e ∈ H ∧
            e - (∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) • v l) ∈ Ksub ∧
            extSeminorm E e ≤ (q : ℝ) ^ (20000000 : ℕ) ∧
            |dotProduct (lawMean μ) (E.V.mulVec e)| ≤
              ((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ) := by
  classical
  intro prof
  by_contra hnone
  push Not at hnone
  -- Every `idx : Fin nList → Fin K` that is injective and passes `aRow` fails at some `(x, μ)`!
  let GoodBase : Finset (Fin nList → Fin K) := Finset.univ.filter fun idx =>
    Function.Injective (fun l => G (idx l)) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) * aRow p l| ≤
        (q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)
  have hfail : ∀ idx ∈ GoodBase, ∃ (x : ℝ) (_ : 0 ≤ x ∧ x ≤ 1) (μ : Fin d × Bool → ℝ),
      IsProbVec μ ∧ ∀ e : Fin m → ℝ,
        e ∈ H → e - (∑ l : Fin nList, ((if G (idx l) ≤ x then (1 : ℝ) else 0) - prof l x) • v l) ∈ Ksub →
        extSeminorm E e ≤ (q : ℝ) ^ (20000000 : ℕ) →
        ((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ <
          |dotProduct (lawMean μ) (E.V.mulVec e)| := fun idx hidx => by
    obtain ⟨hinj, ha_ok⟩ := (Finset.mem_filter.mp hidx).2
    obtain ⟨x, hx0, hx1, hbad⟩ := hnone idx hinj
    obtain ⟨μ, hμ, hbadμ⟩ := hbad (ha_ok x hx0 hx1)
    exact ⟨x, ⟨hx0, hx1⟩, μ, hμ, hbadμ⟩
  -- Build a finite `lawNeg`-closed family `μFam` containing `ν₀` and every witness `μ` (and `lawNeg μ`) for `idx ∈ GoodBase`!
  let MType := Unit ⊕ (Σ _idx : {idx : Fin nList → Fin K // idx ∈ GoodBase}, Bool)
  let M_fam : ℕ := Fintype.card MType
  have hM_pos : 1 ≤ M_fam := Fintype.card_pos_iff.mpr ⟨Sum.inl ()⟩
  let eM : MType ≃ Fin M_fam := Fintype.equivFin MType
  let μRaw : MType → (Fin d × Bool → ℝ) := fun t =>
    match t with
    | Sum.inl () => ν₀
    | Sum.inr ⟨idx, false⟩ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hfail idx.1 idx.2)))
    | Sum.inr ⟨idx, true⟩ => lawNeg (Classical.choose (Classical.choose_spec (Classical.choose_spec (hfail idx.1 idx.2))))
  let μFam : Fin M_fam → (Fin d × Bool → ℝ) := fun r => μRaw (eM.symm r)
  have hμFam : ∀ r, IsProbVec (μFam r) := fun r => by
    dsimp only [μFam, μRaw]
    rcases eM.symm r with ⟨⟩ | ⟨idx, sg⟩
    · exact hν₀
    · cases sg
      · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfail idx.1 idx.2)))).1
      · exact isProbVec_lawNeg (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfail idx.1 idx.2)))).1
  have hμNeg : ∀ r : Fin M_fam, ∃ r' : Fin M_fam, μFam r' = lawNeg (μFam r) := fun r => by
    rcases h : eM.symm r with ⟨⟩ | ⟨idx, sg⟩
    · refine ⟨eM (Sum.inl ()), ?_⟩
      simp [μFam, μRaw, h, hν₀_sym]
    · cases sg
      · refine ⟨eM (Sum.inr ⟨idx, true⟩), ?_⟩
        simp [μFam, μRaw, h]
      · refine ⟨eM (Sum.inr ⟨idx, false⟩), ?_⟩
        simp only [μFam, Equiv.symm_apply_apply, μRaw, h]
        ext ⟨j, b'⟩; cases b' <;> simp [lawNeg]
  -- Apply `prior_single_list_finite_M` to `μFam` → contradiction!
  obtain ⟨idx, hinj, hok⟩ := prior_single_list_finite_M hd hq E hKH hPosDef hfr_eq hb_lo hb1 h2q S hSH hS_norm
    v hvH hv_norm coord hS_mod hX aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le
    data hk_le hsep_nPre hK hG_pos hK_fine hν₀ hν₀_mean hν₀_sym hIH hA1 hA_ge hM_pos μFam hμFam hμNeg
  have hidx_mem : idx ∈ GoodBase := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, fun x hx0 hx1 => (hok x hx0 hx1).1⟩
  let xBad := Classical.choose (hfail idx hidx_mem)
  have hxBad := Classical.choose_spec (hfail idx hidx_mem)
  let h01 := Classical.choose hxBad
  have hμBad_spec := Classical.choose_spec (Classical.choose_spec hxBad)
  let rBad : Fin M_fam := eM (Sum.inr ⟨⟨idx, hidx_mem⟩, false⟩)
  have hrBad_eq : μFam rBad = Classical.choose (Classical.choose_spec hxBad) := by
    simp [μFam, rBad, μRaw]
  obtain ⟨e, heH, heK, heΛ, hePair⟩ := (hok xBad h01.1 h01.2).2 rBad
  rw [hrBad_eq] at hePair
  have hlt := hμBad_spec.2 e heH heK heΛ
  linarith only [hePair, hlt]

/-! ### Part 3H: Inductive Step (`prop_prior_ind_step`) and Proposition 9 (`prop_prior`) -/

/-- The grid is chosen from rank, length and forbidden set alone. In particular,
the adversary can vary every profile after the grid is fixed. -/
def PriorUniformGrid (r : ℕ) (A : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Finset ℝ), ∃ Cand : Finset ℝ, (∀ x ∈ Cand, x ∉ F) ∧
  ∀ {d m : ℕ}, 1 ≤ d →
    ∀ (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)}, Ksub ≤ H → PosDefOnΛ E Ksub →
    Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) = r →
    ∀ {b : ℝ}, (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b → b ≤ 1 →
    2 * (r : ℝ) ≤ b ^ 6 * (d : ℝ) →
    ∀ (v : Fin n → (Fin m → ℝ)), (∀ j, v j ∈ H) → (∀ j, extStarNorm E (v j) ≤ 1) →
    ∀ (a : ℕ+ → Fin n → ℝ), (∀ p j, |a p j| ≤ 1) → (∀ j, a 1 j = 1) →
    ∀ (z : ℕ+ → Fin n → ℝ), (∀ l j, |z l j| ≤ 1) →
    ∀ (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ),
    (∀ l, γ l 0 = 0) → (∀ l, γ l 1 = 0) →
    (∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin n => z l j ≠ 0)).card : ℝ) ≤ m_l l) →
    (∀ l : ℕ+, 0 ≤ c_l l) →
    (∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ))) →
    Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l) →
    (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + r : ℕ) : ℝ) ^ (-100000 : ℤ)) →
      ∀ {ν : Fin d × Bool → ℝ}, IsProbVec ν →
        let Q : ℝ := ((2 + r : ℕ) : ℝ)
        let prof : Fin n → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l j * γ l x
        ∃ t : Fin n → ℝ,
          (∀ j, t j ∈ Cand) ∧
          Function.Injective t ∧
          (∀ j, Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ t j ∧ t j ≤ 1 - Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ |t j₁ - t j₂|) ∧
          (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
            (∀ p : ℕ+, |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j| ≤
              Q ^ (C_prior_exp : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
            ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
              ∃ e : Fin m → ℝ,
                e ∈ H ∧
                e - (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) • v j) ∈ Ksub ∧
                extSeminorm E e ≤ Q ^ (C_prior_exp : ℕ) ∧
                |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
                  (A / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ)

lemma PriorUniformGrid.toInd {q : ℕ} (h : PriorUniformGrid q (priorA q)) : PriorIndHyp q := by
  intro d m n hd E Ksub H hKH hPosDef hfr_eq b hb_lo hb1 h2q v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le F
  obtain ⟨Cand, hCand, hgrid⟩ := h n F
  exact ⟨Cand, hCand, hgrid hd E hKH hPosDef hfr_eq hb_lo hb1 h2q v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le⟩

/-- **Inductive step of Proposition 9 (`prop_prior_ind_step`, Section 8.1–8.6)**:
for `2^30 ≤ Nat.log 2 q`, assuming `PriorIndHyp r'` for all `r' ≤ priorR q`, proves `PriorUniformGrid q (priorA q)`
via `eq_basis_extSpace`, `lem_extract_cyclic` (`L = 10^{10}` lists), universal interleaved subgrids
`G_ℓ` from `exists_finite_grid_avoiding`, `prior_single_list` on each list with `ν₀ = symAvgLaw ν`,
and symmetric-law contraction `costCb_sym_le` (`eq:sym`)! -/
private theorem prop_prior_ind_step {q : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r') :
    PriorUniformGrid q (priorA q) := by
  classical
  intro n F
  obtain ⟨hq1, hq2, hq_r, hq10, hQ_le⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  -- Handle `n = 0` directly:
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
    intro d m hd E Ksub H hKH hPosDef hfr_eq b hb_lo hb1 h2q v hvH hv_norm
      aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ν hν
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun x _ _ => ⟨fun p => ?_, fun {μ} hμ => ?_⟩⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]; positivity
    · refine ⟨0, H.zero_mem, by simp [Ksub.zero_mem], by rw [(extSeminorm_props E).2.1]; positivity, ?_⟩
      rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
      exact mul_nonneg (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _)) (costCb_nonneg hd E hb0 hKH hν hμ)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let Q : ℝ := ((2 + q : ℕ) : ℝ)
  have hQ_ge2 : (2 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast (by omega : 2 ≤ 2 + q)
  have hq_le_Q : (q : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast (by omega : q ≤ 2 + q)
  -- Step 1: Universal interleaved candidate grid `G_tot : Fin (4 * L * K_sub) → ℝ` avoiding `F`!
  let L : ℕ := 10 ^ 10
  have hL1 : 1 ≤ L := by dsimp only [L]; norm_num
  let K_sub : ℕ := max (priorGridRes n q) (Nat.ceil ((q : ℝ) ^ (7000 : ℕ) * (n : ℝ)))
  have hK_sub_pos : 1 ≤ K_sub := (priorGridRes_pos n q).trans (le_max_left _ _)
  let K_tot : ℕ := 4 * L * K_sub
  have hK_tot_pos : 1 ≤ K_tot := by dsimp only [K_tot, L]; omega
  obtain ⟨G_tot, hG_avoid, hG_end, hG_pos_tot, hG_sep_tot⟩ := exists_finite_grid_avoiding K_tot hK_tot_pos F
  let Cand : Finset ℝ := Finset.univ.image G_tot
  -- Check spacing lower bound `Q^{-C_prior_exp} / n ≤ 1 / (4 * K_tot)`!
  have hsep_tot_ge : Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ 1 / (4 * (K_tot : ℝ)) := by
    have hK_sub_le : (K_sub : ℝ) ≤ 2 * (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
      have h1 : (priorGridRes n q : ℝ) ≤ 2 * (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
        unfold priorGridRes
        have hval_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hQ1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ (by linarith only [hQ_ge2])
          have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
          nlinarith only [hn1', hQ1, h10]
        have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) by positivity)
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le (by linarith only [hval_ge1]) (by linarith only [hceil_lt, hval_ge1])
      have h2 : (Nat.ceil ((q : ℝ) ^ (7000 : ℕ) * (n : ℝ)) : ℝ) ≤ 2 * (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
        have hval : (q : ℝ) ^ (7000 : ℕ) * (n : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
          have hqQ : (q : ℝ) ^ (7000 : ℕ) ≤ Q ^ (10000 : ℕ) :=
            (pow_le_pow_left₀ hq_pos.le hq_le_Q 7000).trans (pow_le_pow_right₀ (by linarith only [hQ_ge2]) (by norm_num))
          have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
          have h1' := mul_le_mul_of_nonneg_right hqQ hn_pos.le
          have h2' := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℝ) ≤ (n : ℝ) * Q ^ (10000 : ℕ))
          have hrewA : (10 : ℝ) ^ (7 : ℕ) * ((n : ℝ) * Q ^ (10000 : ℕ)) = (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
            generalize Q ^ (10000 : ℕ) = Q0; ring
          have hrewB : Q ^ (10000 : ℕ) * (n : ℝ) = (n : ℝ) * Q ^ (10000 : ℕ) := mul_comm _ _
          linarith only [h1', h2', hrewA, hrewB]
        have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q : ℝ) ^ (7000 : ℕ) * (n : ℝ) by positivity)
        have hge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hQ1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ (by linarith only [hQ_ge2])
          have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
          nlinarith only [hn1', hQ1, h10]
        linarith only [hceil_lt, hval, hge1]
      dsimp only [K_sub]; rw [Nat.cast_max]; exact max_le h1 h2
    have h4K_le : 4 * (K_tot : ℝ) ≤ (n : ℝ) * Q ^ (C_prior_exp : ℕ) := by
      have hcast : (K_tot : ℝ) = 4 * (10 : ℝ) ^ (10 : ℕ) * (K_sub : ℝ) := by
        dsimp only [K_tot, L]; push_cast; ring
      rw [hcast]
      have hcoef : 32 * (10 : ℝ) ^ (17 : ℕ) ≤ Q ^ (70 : ℕ) :=
        (by norm_num : 32 * (10 : ℝ) ^ (17 : ℕ) ≤ (2 : ℝ) ^ (70 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hQ_ge2 70)
      have hpow : Q ^ (70 : ℕ) * Q ^ (10000 : ℕ) ≤ Q ^ (C_prior_exp : ℕ) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hQ_ge2]) (by unfold C_prior_exp; omega)
      have h1 : 4 * (4 * (10 : ℝ) ^ (10 : ℕ) * (K_sub : ℝ)) ≤ (n : ℝ) * (32 * (10 : ℝ) ^ (17 : ℕ) * Q ^ (10000 : ℕ)) := by
        have hm := mul_le_mul_of_nonneg_left hK_sub_le (by positivity : (0 : ℝ) ≤ 16 * (10 : ℝ) ^ (10 : ℕ))
        have hrew2 : 16 * (10 : ℝ) ^ (10 : ℕ) * (2 * (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) =
            (n : ℝ) * (32 * (10 : ℝ) ^ (17 : ℕ) * Q ^ (10000 : ℕ)) := by
          generalize Q ^ (10000 : ℕ) = Q0; ring
        linarith only [hm,
          show 4 * (4 * (10 : ℝ) ^ (10 : ℕ) * (K_sub : ℝ)) = 16 * (10 : ℝ) ^ (10 : ℕ) * (K_sub : ℝ) by ring, hrew2]
      exact h1.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hpow) hn_pos.le)
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_inv, ← one_div, mul_comm (Q ^ C_prior_exp) (n : ℝ)]
    exact one_div_le_one_div_of_le (by positivity) h4K_le
  -- Return `Cand` (independent of `ν`!) and prove the claim for any `ν` (`IsProbVec ν`)!
  refine ⟨Cand, fun x hx => by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hG_avoid r, ?_⟩
  intro d m hd E Ksub H hKH hPosDef hfr_eq b hb_lo hb1 h2q v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ν hν
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  -- Step 2: Build quotient basis `(coord, S)` via `eq_basis_extSpace` (`a₀ = 1`) and extract `L = 10^{10}` cyclic lists!
  have hfr_pos : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) := hfr_eq.symm ▸ hq1
  obtain ⟨coord', S', _, hS'H, _, hS'_mod, hcoord'_bd, hS'_norm⟩ := eq_basis_extSpace E hKH hfr_pos zero_lt_one
  let coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr_eq.symm)).toLinearMap.comp coord'
  let S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ) := S'.comp (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr_eq)).toLinearMap
  have hSH : ∀ c, S c ∈ H := fun c => hS'H _
  have hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub := fun x hx => by
    have hcomp : S (coord x) = S' (coord' x) := by
      dsimp only [S, coord]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      congr 1
    rw [hcomp]; exact hS'_mod x hx
  have hS_norm : ∀ c, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c := fun c => by
    have h1 := hS'_norm ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr_eq)) c)
    have hsq_eq : Real.sqrt (Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) : ℝ) = Real.sqrt (q : ℝ) := by rw [hfr_eq]
    rw [one_mul, hsq_eq] at h1
    have hl2_eq : l2Norm ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hfr_eq)) c) = l2Norm c := by
      unfold l2Norm l2NormSq; congr 1
      exact Equiv.sum_comp (finCongr hfr_eq) (fun i => (c i) ^ 2)
    rwa [hl2_eq] at h1
  have hX : ∀ j : Fin n, l2NormSq (coord (v j)) ≤ (q : ℝ) := fun j => by
    have h1 := (hcoord'_bd (v j) (hvH j) ⟨0, Ksub.zero_mem, by simpa using hv_norm j⟩).2
    have hsq_eq : Real.sqrt (Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) : ℝ) = Real.sqrt (q : ℝ) := by rw [hfr_eq]
    rw [hsq_eq] at h1
    have hl2_eq : l2Norm (coord (v j)) = l2Norm (coord' (v j)) := by
      unfold l2Norm l2NormSq; congr 1
      exact Equiv.sum_comp (finCongr hfr_eq.symm) (fun i => (coord' (v j) i) ^ 2)
    rw [← hl2_eq] at h1
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
    rwa [l2Norm_sq, Real.sq_sqrt hq_pos.le] at hsq
  -- Verify `lem_extract_cyclic` parameters `ε = q^{-10000}`, `T = q^{100000}`, `P = q^{10}`:
  have hε_pos : (0 : ℝ) < (q : ℝ) ^ (-10000 : ℤ) := by positivity
  have hε_le1 : (q : ℝ) ^ (-10000 : ℤ) ≤ 1 := by
    rw [show (-10000 : ℤ) = -((10000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1))
  have hT_ge2 : (2 : ℝ) ≤ (q : ℝ) ^ (100000 : ℕ) :=
    (by exact_mod_cast hq2 : (2 : ℝ) ≤ (q : ℝ)).trans ((pow_one (q : ℝ)).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
  have hD0_le : Real.log (1 + (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) ≤ 20002 * (q : ℝ) := by
    have hdiv : (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 = (q : ℝ) ^ (20001 : ℕ) := by
      rw [show (-10000 : ℤ) = -((10000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow, div_inv_eq_mul, ← pow_mul, show 10000 * 2 = 20000 by norm_num, ← pow_succ', show 20000 + 1 = 20001 by norm_num]
    rw [hdiv]
    have h1 : 1 + (q : ℝ) ^ (20001 : ℕ) ≤ (q : ℝ) ^ (20002 : ℕ) := by
      have hge1 : (1 : ℝ) ≤ (q : ℝ) ^ (20001 : ℕ) := one_le_pow₀ (by exact_mod_cast hq1)
      have h2q' : 2 * (q : ℝ) ^ (20001 : ℕ) ≤ (q : ℝ) ^ (20002 : ℕ) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hq2 : (2 : ℝ) ≤ (q : ℝ)) (by positivity)).trans_eq
          (by rw [show (20002 : ℕ) = 20001 + 1 from rfl]; exact (pow_succ' (q : ℝ) 20001).symm)
      linarith only [hge1, h2q']
    calc Real.log (1 + (q : ℝ) ^ (20001 : ℕ)) ≤ Real.log ((q : ℝ) ^ (20002 : ℕ)) := Real.log_le_log (by positivity) h1
      _ = 20002 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 20002 * (q : ℝ) := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)) (by norm_num)
  have hP_ge : 4 * (1 + Real.log (1 + (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2)) ≤ (q : ℝ) ^ (10 : ℕ) := by
    have h1 : 4 * (1 + 20002 * (q : ℝ)) ≤ (q : ℝ) ^ (2 : ℕ) := by
      have hq100 : (100000 : ℝ) ≤ (q : ℝ) := ((by norm_num : (100000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 1000))).trans hq10
      nlinarith only [hq100]
    have h2 : (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    linarith only [hD0_le, h1, h2]
  obtain ⟨listOf, nList, colOf, data, hcol_list, hcol_surj, hstep_inc, hstep_geom, _⟩ :=
    lem_extract_cyclic hq2 hL1 hε_pos hε_le1 hT_ge2 hP_ge (fun j => coord (v j)) hX
  -- Step 3: Set up `ν₀ := symAvgLaw ν` and `A_star := priorA (priorR q)` and solve EACH list `ℓ : Fin L`!
  let ν₀ := symAvgLaw ν
  have hν₀ : IsProbVec ν₀ := isProbVec_symAvgLaw hν
  have hν₀_mean : lawMean ν₀ = 0 := lawMean_symAvgLaw ν
  have hν₀_sym : lawNeg ν₀ = ν₀ := lawNeg_symAvgLaw ν
  let A_star : ℝ := priorA (priorR q)
  have hA1 : 1 ≤ A_star := by
    dsimp only [A_star, priorA]
    have hb1' : 1 ≤ C_prior_base := Real.one_le_rpow (by norm_num) (by positivity)
    have hs1 : 1 ≤ C_prior_step ^ (priorDepth (priorR q)) := one_le_pow₀ C_prior_step_ge_one
    nlinarith only [hb1', hs1]
  have hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star := fun r' hr' => priorA_mono hr'
  let subGrid : Fin L → Fin K_sub → ℝ := fun ℓ r =>
    G_tot ⟨4 * L * r.1 + 2 * L + ℓ.1, by have := r.2; have := ℓ.2; dsimp only [K_tot]; omega⟩
  have hsubGrid_pos : ∀ (ℓ : Fin L) (r : Fin K_sub),
      ((r.1 : ℝ) + 1 / 2) / (K_sub : ℝ) ≤ subGrid ℓ r ∧ subGrid ℓ r ≤ ((r.1 : ℝ) + 3 / 4) / (K_sub : ℝ) := fun ℓ r => by
    have hp := hG_pos_tot ⟨4 * L * r.1 + 2 * L + ℓ.1, by have := r.2; have := ℓ.2; dsimp only [K_tot]; omega⟩
    have hK_tot_eq : (K_tot : ℝ) = (4 * (L : ℝ)) * (K_sub : ℝ) := by dsimp only [K_tot]; push_cast; ring
    have hK_sub_posR : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast hK_sub_pos
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hℓ0 : (0 : ℝ) ≤ (ℓ.1 : ℝ) := Nat.cast_nonneg _
    have hℓ1 : (ℓ.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast ℓ.2
    constructor
    · refine le_trans ?_ hp.1
      rw [hK_tot_eq, div_le_div_iff₀ hK_sub_posR (by positivity)]; push_cast; nlinarith only [hK_sub_posR, hL_posR, hℓ0]
    · refine hp.2.trans ?_
      rw [hK_tot_eq, div_le_div_iff₀ (by positivity) hK_sub_posR]; push_cast
      have hℓ_sub : (ℓ.1 : ℝ) + 3 / 4 ≤ (L : ℝ) :=
        (add_le_add (le_refl (ℓ.1 : ℝ)) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans hℓ1
      nlinarith only [hK_sub_posR, hL_posR, hℓ_sub]
  -- Helper: within-list separation ratio `data ℓ.nPre i ≤ q^{-10^{10}} * data ℓ.nPre (i + 1)`!
  have hsep_list : ∀ (ℓ : Fin L) (i : Fin (data ℓ).m) (hi : i.1 + 1 < (data ℓ).m),
      ((data ℓ).nPre i : ℝ) ≤ (q : ℝ) ^ (-10000000000 : ℤ) * ((data ℓ).nPre ⟨i.1 + 1, hi⟩ : ℝ) := fun ℓ i hi => by
    have hg := hstep_geom ℓ ℓ i ⟨i.1 + 1, hi⟩ (by have := hstep_inc ℓ i hi; dsimp only [L] at this; omega)
    have hgap_ge : L ≤ (data ℓ).globStep ⟨i.1 + 1, hi⟩ - (data ℓ).globStep i := by
      have := hstep_inc ℓ i hi; omega
    have hrat_le : Real.log (1 + (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) / (q : ℝ) ^ (10 : ℕ) ≤ (q : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_neg_one, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hq_pos]
      have h1 : 20002 * (q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ (3 : ℕ) := by
        have hq100 : (100000 : ℝ) ≤ (q : ℝ) := ((by norm_num : (100000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 1000))).trans hq10
        nlinarith only [hq100, show (q : ℝ) ^ (3 : ℕ) = (q : ℝ) * (q : ℝ) * (q : ℝ) by ring]
      have h2 : (q : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hD0_le hq_pos.le
      linarith only [hm, h1, h2]
    have hD0_nn : 0 ≤ Real.log (1 + (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hpow_le : (Real.log (1 + (q : ℝ) / ((q : ℝ) ^ (-10000 : ℤ)) ^ 2) / (q : ℝ) ^ (10 : ℕ)) ^
          ((data ℓ).globStep ⟨i.1 + 1, hi⟩ - (data ℓ).globStep i) ≤ (q : ℝ) ^ (-10000000000 : ℤ) := by
      calc _ ≤ ((q : ℝ) ^ (-1 : ℤ)) ^ ((data ℓ).globStep ⟨i.1 + 1, hi⟩ - (data ℓ).globStep i) :=
            pow_le_pow_left₀ (div_nonneg hD0_nn (by positivity)) hrat_le _
        _ ≤ ((q : ℝ) ^ (-1 : ℤ)) ^ L :=
            pow_le_pow_of_le_one (by positivity) (by rw [zpow_neg_one]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hq1)) hgap_ge
        _ = (q : ℝ) ^ (-10000000000 : ℤ) := by
            rw [← zpow_natCast ((q : ℝ) ^ (-1 : ℤ)) L, ← zpow_mul]; dsimp only [L]; congr 1
    exact hg.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  -- Solve each list `ℓ : Fin L` via `prior_single_list`!
  have hlist_sol : ∀ ℓ : Fin L,
      ∃ idx_ℓ : Fin (nList ℓ) → Fin K_sub,
        Function.Injective (fun t => subGrid ℓ (idx_ℓ t)) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          (∀ p : ℕ+, |∑ t : Fin (nList ℓ), ((if subGrid ℓ (idx_ℓ t) ≤ x then (1 : ℝ) else 0) -
              (x + ∑' l' : ℕ+, z l' (colOf ℓ t) * γ l' x)) * aRow p (colOf ℓ t)| ≤
            (q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
          ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ e : Fin m → ℝ,
              e ∈ H ∧
              e - (∑ t : Fin (nList ℓ), ((if subGrid ℓ (idx_ℓ t) ≤ x then (1 : ℝ) else 0) -
                (x + ∑' l' : ℕ+, z l' (colOf ℓ t) * γ l' x)) • v (colOf ℓ t)) ∈ Ksub ∧
              extSeminorm E e ≤ (q : ℝ) ^ (20000000 : ℕ) ∧
              |dotProduct (lawMean μ) (E.V.mulVec e)| ≤
                ((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μ) := fun ℓ => by
    have hk_le : (data ℓ).k ≤ 2 * q := rank_le_two_q_of_det_bound hq (data ℓ).rank_bound
    have hm_sub : ∀ l' : ℕ+, max 1 ((Finset.univ.filter (fun t : Fin (nList ℓ) => z l' (colOf ℓ t) ≠ 0)).card : ℝ) ≤ m_l l' := fun l' => by
      refine (max_le_max_left 1 ?_).trans (hm_ge l')
      have hcard_le : (Finset.univ.filter (fun t : Fin (nList ℓ) => z l' (colOf ℓ t) ≠ 0)).card ≤
          (Finset.univ.filter (fun j : Fin n => z l' j ≠ 0)).card :=
        Finset.card_le_card_of_injOn (colOf ℓ)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h => (colOf ℓ).injective h)
      exact_mod_cast hcard_le
    have hK_fine_ℓ : ∀ i : Fin (data ℓ).m, 1 / (K_sub : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / ((data ℓ).nPre i : ℝ) := fun i => by
      have hnPre_le_2n : ((data ℓ).nPre i : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 := ((data ℓ).nPre_card_bounds i).1
        have h2 : (data ℓ).grpCard i ≤ nList ℓ := by
          rw [(data ℓ).grpCard_eq i]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
        have h3 : nList ℓ ≤ n := by
          have := Fintype.card_le_of_injective (colOf ℓ) (colOf ℓ).injective
          simpa using this
        have h4 : ((data ℓ).grpCard i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h2.trans h3)
        linarith only [h1, h4]
      have hK_ge : (q : ℝ) ^ (7000 : ℕ) * (n : ℝ) ≤ (K_sub : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (priorGridRes n q) _))
      have hni_pos : (0 : ℝ) < ((data ℓ).nPre i : ℝ) := by exact_mod_cast (data ℓ).nPre_pos i
      rw [show (-6000 : ℤ) = -((6000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hq6000 : (q : ℝ) ^ (6000 : ℕ) * (2 * (n : ℝ)) ≤ (q : ℝ) ^ (7000 : ℕ) * (n : ℝ) := by
        have h2q' : 2 * (q : ℝ) ^ (6000 : ℕ) ≤ (q : ℝ) ^ (7000 : ℕ) :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq2 : (2 : ℝ) ≤ (q : ℝ)) (by positivity)).trans
            ((show (q : ℝ) * (q : ℝ) ^ (6000 : ℕ) = (q : ℝ) ^ (6001 : ℕ) by
                rw [show (6001 : ℕ) = 6000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 6000).symm).trans_le
              (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)))
        have hm := mul_le_mul_of_nonneg_right h2q' hn_pos.le
        have hrew : (q : ℝ) ^ (6000 : ℕ) * (2 * (n : ℝ)) = 2 * (q : ℝ) ^ (6000 : ℕ) * (n : ℝ) := by
          generalize (q : ℝ) ^ (6000 : ℕ) = Q6; ring
        linarith only [hm, hrew]
      exact (mul_le_mul_of_nonneg_left hnPre_le_2n (by positivity)).trans (hq6000.trans hK_ge)
    exact prior_single_list hd hq E hKH hPosDef hfr_eq hb_lo hb1 h2q S hSH hS_norm
      (fun t => v (colOf ℓ t)) (fun t => hvH _) (fun t => hv_norm _) coord hS_mod (fun t => hX _)
      (fun p t => aRow p (colOf ℓ t)) (fun p t => haRow p _) (fun t => haRow1 _)
      (fun l' t => z l' (colOf ℓ t)) (fun l' t => hz l' _) γ m_l c_l hγ0 hγ1 hm_sub hc_nn hγ_bound hc_sum hc_le
      (data ℓ) hk_le (hsep_list ℓ) hK_sub_pos (hsubGrid_pos ℓ) hK_fine_ℓ hν₀ hν₀_mean hν₀_sym hIH hA1 hA_ge
  choose idxList hidx_inj hidx_ok using hlist_sol
  -- Step 4: Stitch all `L` lists into `t : Fin n → ℝ`!
  let toT : ∀ j : Fin n, Fin (nList (listOf j)) := fun j => Classical.choose (hcol_surj j)
  have htoT_eq : ∀ j, colOf (listOf j) (toT j) = j := fun j => Classical.choose_spec (hcol_surj j)
  let totIdx : Fin n → Fin K_tot := fun j =>
    ⟨4 * L * (idxList (listOf j) (toT j)).1 + 2 * L + (listOf j).1,
      by have := (idxList (listOf j) (toT j)).2; have := (listOf j).2; dsimp only [K_tot]; omega⟩
  let t : Fin n → ℝ := fun j => G_tot (totIdx j)
  have ht_list : ∀ (ℓ : Fin L) (u : Fin (nList ℓ)), t (colOf ℓ u) = subGrid ℓ (idxList ℓ u) := fun ℓ u => by
    dsimp only [t, totIdx, subGrid]
    have haux : ∀ (ℓ' : Fin L) (hℓ : ℓ' = ℓ) (u' : Fin (nList ℓ')),
        colOf ℓ' u' = colOf ℓ u →
        G_tot ⟨4 * L * (idxList ℓ' u').1 + 2 * L + ℓ'.1, by have := (idxList ℓ' u').2; have := ℓ'.2; dsimp only [K_tot]; omega⟩ =
        G_tot ⟨4 * L * (idxList ℓ u).1 + 2 * L + ℓ.1, by have := (idxList ℓ u).2; have := ℓ.2; dsimp only [K_tot]; omega⟩ := by
      rintro ℓ' rfl u' h1; rw [(colOf ℓ').injective h1]
    exact haux (listOf (colOf ℓ u)) (hcol_list ℓ u) (toT (colOf ℓ u)) (htoT_eq (colOf ℓ u))
  -- Helper: sum over `Fin n` splits across the `L` lists!
  have hsum_by_list : ∀ {β : Type} [AddCommMonoid β] (f : Fin n → β),
      ∑ j : Fin n, f j = ∑ ℓ : Fin L, ∑ u : Fin (nList ℓ), f (colOf ℓ u) := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := listOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact (Finset.sum_bij (fun (u : Fin (nList ℓ)) _ => colOf ℓ u)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_list ℓ u⟩)
      (fun _ _ _ _ h => (colOf ℓ).injective h)
      (fun j hj => by
        have hjℓ : listOf j = ℓ := (Finset.mem_filter.mp hj).2
        obtain ⟨u, hu⟩ := hcol_surj j
        exact ⟨Fin.cast (by rw [hjℓ]) u, Finset.mem_univ _, by cases hjℓ; exact hu⟩)
      (fun _ _ => rfl)).symm
  -- Injectivity of `totIdx`:
  have htotIdx_inj : Function.Injective totIdx := by
    intro j₁ j₂ hEq
    have hval := congrArg Fin.val hEq
    dsimp only [totIdx] at hval
    have hℓ_val : (listOf j₁).1 = (listOf j₂).1 := by
      have h1 : (4 * L * (idxList (listOf j₁) (toT j₁)).1 + 2 * L + (listOf j₁).1) % L = (listOf j₁).1 := by
        rw [show 4 * L * (idxList (listOf j₁) (toT j₁)).1 + 2 * L + (listOf j₁).1 =
          L * (4 * (idxList (listOf j₁) (toT j₁)).1 + 2) + (listOf j₁).1 by ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (listOf j₁).2]
      have h2 : (4 * L * (idxList (listOf j₂) (toT j₂)).1 + 2 * L + (listOf j₂).1) % L = (listOf j₂).1 := by
        rw [show 4 * L * (idxList (listOf j₂) (toT j₂)).1 + 2 * L + (listOf j₂).1 =
          L * (4 * (idxList (listOf j₂) (toT j₂)).1 + 2) + (listOf j₂).1 by ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (listOf j₂).2]
      rw [← h1, hval, h2]
    have hℓ_eq : listOf j₁ = listOf j₂ := Fin.ext hℓ_val
    have hidx_cast : ∀ (ℓ₁ ℓ₂ : Fin L) (h : ℓ₁ = ℓ₂) (u : Fin (nList ℓ₂)),
        (idxList ℓ₁ (Fin.cast (congrArg nList h.symm) u)).1 = (idxList ℓ₂ u).1 := by rintro _ ℓ₂ rfl u; rfl
    have hcol_cast : ∀ (ℓ₁ ℓ₂ : Fin L) (h : ℓ₁ = ℓ₂) (u : Fin (nList ℓ₂)),
        colOf ℓ₁ (Fin.cast (congrArg nList h.symm) u) = colOf ℓ₂ u := by rintro _ ℓ₂ rfl u; rfl
    have hG_eq : subGrid (listOf j₁) (idxList (listOf j₁) (toT j₁)) =
        subGrid (listOf j₁) (idxList (listOf j₁) (Fin.cast (congrArg nList hℓ_eq.symm) (toT j₂))) := by
      dsimp only [subGrid]; congr 1; apply Fin.ext; dsimp only
      rw [hidx_cast (listOf j₁) (listOf j₂) hℓ_eq (toT j₂)]; omega
    have hu_eq := hidx_inj (listOf j₁) hG_eq
    rw [← htoT_eq j₁, ← htoT_eq j₂, ← hcol_cast (listOf j₁) (listOf j₂) hℓ_eq (toT j₂), ← hu_eq]
  have h1_4K_le : 1 / (4 * (K_tot : ℝ)) ≤ 1 / (K_tot : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hK_tot_pos) (by
      have : (0 : ℝ) < (K_tot : ℝ) := by exact_mod_cast hK_tot_pos
      linarith only [this])
  -- Verify ALL conclusions of `PriorIndHyp q`!
  refine ⟨t, fun j => Finset.mem_image.mpr ⟨totIdx j, Finset.mem_univ _, rfl⟩,
    fun j₁ j₂ hEq => by
      by_contra hne
      have hsep := hG_sep_tot (totIdx j₁) (totIdx j₂) (fun h => hne (htotIdx_inj h))
      change 1 / (K_tot : ℝ) ≤ |t j₁ - t j₂| at hsep
      rw [hEq, sub_self, abs_zero] at hsep
      have hpos : (0 : ℝ) < 1 / (K_tot : ℝ) := by positivity
      linarith only [hsep, hpos],
    fun j => ⟨hsep_tot_ge.trans (hG_end (totIdx j)).1, (hG_end (totIdx j)).2.trans (by linarith only [hsep_tot_ge])⟩,
    fun j₁ j₂ hne => (hsep_tot_ge.trans h1_4K_le).trans (hG_sep_tot (totIdx j₁) (totIdx j₂) (fun h => hne (htotIdx_inj h))),
    fun x hx0 hx1 => ⟨fun p => ?_, fun {μ} hμ => ?_⟩⟩
  · -- (1) `a`-row sum across `L = 10^{10}` lists:
    rw [hsum_by_list]
    have hsum_le : |∑ ℓ : Fin L, ∑ u : Fin (nList ℓ), ((if t (colOf ℓ u) ≤ x then (1 : ℝ) else 0) -
          (x + ∑' l' : ℕ+, z l' (colOf ℓ u) * γ l' x)) * aRow p (colOf ℓ u)| ≤
        (L : ℝ) * ((q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) := by
      calc _ ≤ ∑ ℓ : Fin L, |∑ u : Fin (nList ℓ), ((if subGrid ℓ (idxList ℓ u) ≤ x then (1 : ℝ) else 0) -
              (x + ∑' l' : ℕ+, z l' (colOf ℓ u) * γ l' x)) * aRow p (colOf ℓ u)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun ℓ _ => by simp_rw [ht_list])
        _ ≤ ∑ _ℓ : Fin L, ((q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) :=
            Finset.sum_le_sum fun ℓ _ => (hidx_ok ℓ x hx0 hx1).1 p
        _ = (L : ℝ) * ((q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) := by simp
    have hLq : (L : ℝ) * (q : ℝ) ^ (20000000 : ℕ) ≤ Q ^ (C_prior_exp : ℕ) := by
      have hL_le : (L : ℝ) ≤ Q := by
        have h1 : (L : ℝ) ≤ (10 : ℝ) ^ (1000 : ℕ) := by
          dsimp only [L]; exact_mod_cast pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 10 ≤ 1000)
        exact h1.trans (hq10.trans hq_le_Q)
      calc (L : ℝ) * (q : ℝ) ^ (20000000 : ℕ) ≤ Q * Q ^ (20000000 : ℕ) :=
            mul_le_mul hL_le (pow_le_pow_left₀ hq_pos.le hq_le_Q _) (by positivity) (by positivity)
        _ = Q ^ (20000001 : ℕ) := by rw [show (20000001 : ℕ) = 20000000 + 1 from rfl]; exact (pow_succ' Q 20000000).symm
        _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith only [hQ_ge2]) (by unfold C_prior_exp; omega)
    exact hsum_le.trans (by
      have hm := mul_le_mul_of_nonneg_right hLq (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ))
      have hrew : (L : ℝ) * ((q : ℝ) ^ (20000000 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) =
          ((L : ℝ) * (q : ℝ) ^ (20000000 : ℕ)) * (p.1 : ℝ) ^ (12 : ℕ) := by
        generalize (q : ℝ) ^ (20000000 : ℕ) = Q20; ring
      linarith only [hm, hrew])
  · -- (2) Representative `e = ∑ ℓ, e_ℓ ∈ H` evaluated at `μMix = symMixLaw ν μ`!
    let μMix := symMixLaw ν μ
    have hμMix : IsProbVec μMix := isProbVec_symMixLaw hν hμ
    have hex_ℓ : ∀ ℓ : Fin L, ∃ e_ℓ : Fin m → ℝ,
        e_ℓ ∈ H ∧
        e_ℓ - (∑ u : Fin (nList ℓ), ((if t (colOf ℓ u) ≤ x then (1 : ℝ) else 0) -
          (x + ∑' l' : ℕ+, z l' (colOf ℓ u) * γ l' x)) • v (colOf ℓ u)) ∈ Ksub ∧
        extSeminorm E e_ℓ ≤ (q : ℝ) ^ (20000000 : ℕ) ∧
        |dotProduct (lawMean μMix) (E.V.mulVec e_ℓ)| ≤
          ((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μMix := fun ℓ => by
      simpa only [ht_list] using (hidx_ok ℓ x hx0 hx1).2 hμMix
    choose eList heH heK heΛ hePair using hex_ℓ
    let e : Fin m → ℝ := ∑ ℓ : Fin L, eList ℓ
    refine ⟨e, Submodule.sum_mem H fun ℓ _ => heH ℓ, ?_, ?_, ?_⟩
    · -- `e - dVec ∈ Ksub`:
      rw [hsum_by_list]
      have hsub : e - ∑ ℓ : Fin L, ∑ u : Fin (nList ℓ), ((if t (colOf ℓ u) ≤ x then (1 : ℝ) else 0) -
            (x + ∑' l' : ℕ+, z l' (colOf ℓ u) * γ l' x)) • v (colOf ℓ u) =
          ∑ ℓ : Fin L, (eList ℓ - ∑ u : Fin (nList ℓ), ((if t (colOf ℓ u) ≤ x then (1 : ℝ) else 0) -
            (x + ∑' l' : ℕ+, z l' (colOf ℓ u) * γ l' x)) • v (colOf ℓ u)) := by
        dsimp only [e]; rw [Finset.sum_sub_distrib]
      rw [hsub]; exact Submodule.sum_mem Ksub fun ℓ _ => heK ℓ
    · -- `extSeminorm E e ≤ Q^{C_prior_exp}`:
      have hL_le : (L : ℝ) ≤ Q :=
        (show (L : ℝ) ≤ (10 : ℝ) ^ (1000 : ℕ) by dsimp only [L]; exact_mod_cast pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 10 ≤ 1000)).trans
          (hq10.trans hq_le_Q)
      calc extSeminorm E e ≤ ∑ ℓ : Fin L, extSeminorm E (eList ℓ) := extSeminorm_sum_le E Finset.univ eList
        _ ≤ ∑ _ℓ : Fin L, (q : ℝ) ^ (20000000 : ℕ) := Finset.sum_le_sum fun ℓ _ => heΛ ℓ
        _ = (L : ℝ) * (q : ℝ) ^ (20000000 : ℕ) := by simp
        _ ≤ Q * Q ^ (20000000 : ℕ) := mul_le_mul hL_le (pow_le_pow_left₀ hq_pos.le hq_le_Q _) (by positivity) (by positivity)
        _ = Q ^ (20000001 : ℕ) := by rw [show (20000001 : ℕ) = 20000000 + 1 from rfl]; exact (pow_succ' Q 20000000).symm
        _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith only [hQ_ge2]) (by unfold C_prior_exp; omega)
    · -- `|(lawMean μ - lawMean ν) · V e| ≤ (priorA q / √d) * costCb E b H Ksub ν μ` via `lawMean_symMixLaw` + `costCb_sym_le`!
      have hmean_eq : lawMean μ - lawMean ν = (2 : ℝ) • lawMean μMix := by
        dsimp only [μMix]; rw [lawMean_symMixLaw, smul_smul]; norm_num
      have hdot_sum : dotProduct (lawMean μMix) (E.V.mulVec e) = ∑ ℓ : Fin L, dotProduct (lawMean μMix) (E.V.mulVec (eList ℓ)) := by
        let L0 : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun w => dotProduct (lawMean μMix) (E.V.mulVec w)
            map_add' := fun w₁ w₂ => by rw [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun r w => by rw [Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply] }
        exact map_sum L0 eList Finset.univ
      have hsym_cost : costCb E b H Ksub ν₀ μMix ≤ costCb E b H Ksub ν μ := costCb_sym_le E hb0.le H Ksub hν hμ
      have hA_eq : priorA q = C_prior_step * A_star := by
        dsimp only [A_star, priorA]
        rw [priorDepth_eq_succ hq, pow_add, pow_one]; ring
      have hcoef : 2 * (L : ℝ) * ((10 : ℝ) ^ (67 : ℕ) * A_star) ≤ priorA q := by
        rw [hA_eq]; unfold C_prior_step
        have h1 : 2 * (L : ℝ) * (10 : ℝ) ^ (67 : ℕ) ≤ (10 : ℝ) ^ (80 : ℕ) := by dsimp only [L]; norm_num
        have hm := mul_le_mul_of_nonneg_right h1 (by linarith only [hA1])
        linarith only [hm, show 2 * (L : ℝ) * ((10 : ℝ) ^ (67 : ℕ) * A_star) = (2 * (L : ℝ) * (10 : ℝ) ^ (67 : ℕ)) * A_star by ring]
      rw [hmean_eq, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdot_sum]
      calc 2 * |∑ ℓ : Fin L, dotProduct (lawMean μMix) (E.V.mulVec (eList ℓ))|
          ≤ 2 * ∑ ℓ : Fin L, |dotProduct (lawMean μMix) (E.V.mulVec (eList ℓ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ _ℓ : Fin L, (((10 : ℝ) ^ (67 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μMix) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hePair ℓ) (by norm_num)
        _ = (2 * (L : ℝ) * ((10 : ℝ) ^ (67 : ℕ) * A_star) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν₀ μMix := by simp; ring
        _ ≤ (priorA q / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ :=
            mul_le_mul (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hsym_cost
              (costCb_nonneg hd E hb0 hKH hν₀ hμMix) (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _))

/-- Base case of `prop_prior_ind` (`Nat.log 2 q < 2^30`) via `prop_prior_base`. -/
private theorem prop_prior_base_step {q : ℕ} (hq_base : Nat.log 2 q < 2 ^ 30) :
    PriorUniformGrid q (priorA q) := by
  intro n F
  let K : ℕ := priorGridRes n q
  obtain ⟨G, hG_avoid, _, hG_pos, _⟩ := exists_finite_grid_avoiding K (priorGridRes_pos n q) F
  refine ⟨Finset.univ.image G, fun x hx => by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hG_avoid r, ?_⟩
  intro d m hd E Ksub H hKH _ hfr_eq b hb_lo hb1 _ v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ν hν
  -- Relax `hc_le` from `10^{-9} * Q^{-100000}` to `10^{-9}` for `prop_prior_base`!
  have hc_le' : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    refine hc_le.trans ?_
    have hQ1 : (1 : ℝ) ≤ ((2 + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + q)
    have h1 : ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) ≤ 1 := by
      rw [show (-100000 : ℤ) = -((100000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
  obtain ⟨idx, hinj, hend, hsep, hall⟩ := prop_prior_base hd E hKH hb_lo hb1 (hfr_eq.symm ▸ hq_base)
    (hfr_eq.symm ▸ le_rfl) hG_pos v hvH hv_norm aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le' hν
  refine ⟨fun j => G (idx j), fun j => Finset.mem_image.mpr ⟨idx j, Finset.mem_univ _, rfl⟩,
    hinj, by simpa only [hfr_eq] using hend, by simpa only [hfr_eq] using hsep,
    fun x hx0 hx1 => ⟨by simpa only [hfr_eq] using (hall x hx0 hx1).1, fun {μ} hμ => by
      simpa only [hfr_eq] using (hall x hx0 hx1).2 μ hμ⟩⟩

/-- The stronger grid property is preserved at every induction depth. -/
theorem prior_uniform_ind (q : ℕ) : PriorUniformGrid q (priorA q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq_base : Nat.log 2 q < 2 ^ 30
    · exact prop_prior_base_step hq_base
    · have hq := not_lt.mp hq_base
      exact prop_prior_ind_step hq fun r hr => (ih r (lt_of_le_of_lt hr (priorR_lt_self hq))).toInd

/-- Fixed-rank ordering in the form used by the recursive calls. -/
theorem prop_prior_ind (q : ℕ) : PriorIndHyp q := (prior_uniform_ind q).toInd

/-- Proposition 9, including uniformity of the candidate grid across profiles and laws. -/
theorem prop_prior_uniform (q : ℕ) :
    PriorUniformGrid q (C_prior_final ^ (1 + logStar (2 + q))) := by
  intro n F
  obtain ⟨Cand, hCand, hgrid⟩ := prior_uniform_ind q n F
  refine ⟨Cand, hCand, ?_⟩
  intro d m hd E Ksub H hKH hPosDef hfr_eq b hb_lo hb1 h2q v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ν hν
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  obtain ⟨t, htC, hinj, hend, hsep, hall⟩ := hgrid hd E hKH hPosDef hfr_eq hb_lo hb1 h2q v hvH hv_norm
    aRow haRow haRow1 z hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le hν
  refine ⟨t, htC, hinj, hend, hsep, fun x hx0 hx1 => ⟨(hall x hx0 hx1).1, fun {μ} hμ => ?_⟩⟩
  obtain ⟨e, heH, heK, heΛ, hePair⟩ := (hall x hx0 hx1).2 hμ
  exact ⟨e, heH, heK, heΛ, hePair.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (priorA_le_logStar q) (Real.sqrt_nonneg _))
    (costCb_nonneg hd E hb0 hKH hν hμ))⟩

/-- **Proposition 9 (`prop:prior`, One reference law — Section 8 headline theorem)**:
for any extended space `E` with `E.Λ` positive definite on `Ksub ≤ H`, quotient dimension `q = finrank (H ⊓ Ksubᗮ)`,
`Q = 2 + q`, `2 q ≤ b^6 d`, `d^{-1/32} ≤ b ≤ 1`, unit-`‖·‖_*` list `v_1, ..., v_n ∈ H`, bounded auxiliary rows `a`
(`a 1 = 1`), arbitrary profiles `q_j` with `∑' (4 l)^24 c_l ≤ 10^{-9} Q^{-100000}`, and any forbidden set `F : Finset ℝ`,
there exists a finite candidate set `Cand` avoiding `F` (independent of `ν`, see `prop_prior_uniform` for joint uniformity) such that for EVERY
prior `ν` (`IsProbVec ν`), there exist injective marks `t : Fin n → ℝ` in `Cand` with endpoint and mutual separation
`≥ Q^{-10^9} / n` satisfying `eq:prior` at ALL `x ∈ [0, 1]` and ALL comparison laws `μ` (`IsProbVec μ`), with
mean-test numerator `C_prior_final ^ (1 + logStar (2 + q)) / √d`! -/
theorem prop_prior {d m n : ℕ} (hd : 1 ≤ d)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H) (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) : ℝ) ≤ b ^ 6 * (d : ℝ))
    (v : Fin n → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (a : ℕ+ → Fin n → ℝ) (ha : ∀ p j, |a p j| ≤ 1) (ha1 : ∀ j, a 1 j = 1)
    (z : ℕ+ → Fin n → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin n => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤
      (10 : ℝ) ^ (-9 : ℤ) * ((2 + Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) : ℕ) : ℝ) ^ (-100000 : ℤ))
    (F : Finset ℝ) :
    let q := Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub)
    let Q : ℝ := ((2 + q : ℕ) : ℝ)
    ∃ (Cand : Finset ℝ), (∀ x ∈ Cand, x ∉ F) ∧
      ∀ {ν : Fin d × Bool → ℝ}, IsProbVec ν →
        let prof : Fin n → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l j * γ l x
        ∃ t : Fin n → ℝ,
          (∀ j, t j ∈ Cand) ∧
          Function.Injective t ∧
          (∀ j, Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ t j ∧ t j ≤ 1 - Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ |t j₁ - t j₂|) ∧
          (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
            (∀ p : ℕ+, |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j| ≤
              Q ^ (C_prior_exp : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
            ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
              ∃ e : Fin m → ℝ,
                e ∈ H ∧
                e - (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) • v j) ∈ Ksub ∧
                extSeminorm E e ≤ Q ^ (C_prior_exp : ℕ) ∧
                |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
                  (C_prior_final ^ (1 + logStar (2 + q)) / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ) := by
  intro q Q
  obtain ⟨Cand, hCand, hgrid⟩ := prop_prior_uniform q n F
  exact ⟨Cand, hCand, hgrid hd E hKH hPosDef rfl hb_lo hb1 h2q v hvH hv_norm a ha ha1 z hz γ m_l c_l
    hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le⟩

end SharpSteinitz
