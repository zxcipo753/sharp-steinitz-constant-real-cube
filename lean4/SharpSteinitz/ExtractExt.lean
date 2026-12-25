module

public import SharpSteinitz.Extract
public import SharpSteinitz.Price
public import SharpSteinitz.Transport

@[expose] public section

/-!
# Section 6 Extensions: `ExtSpace` Max-Det Coordinates, Cyclic Multi-List Extraction (Section 8.2), and Two-Class Extraction + Zero-Rank Coalescing (Section 9.1)

Clean extensions built directly on `eq_basis`, `extract_one_group`, and `eq_rank_of_det_bound` from
`SharpSteinitz.Extract`:
- `eq_basis_extSpace`: Auerbach maximum-determinant coordinate map `coord` and linear section `S`
  on `H / K` for `extStarNorm E` at any radius `a₀ > 0` (`a₀ = 1` in Section 8.2, `a₀ = 2` in
  Section 10).
- `lem_extract_cyclic`: `L`-list cyclic extraction (`L = 10^{10}` in Section 8.2) where each step
  uses `extract_one_group` on ALL remaining columns with `Y_+` restricted to the current list,
  followed by within-list coalescing of consecutive zero-rank groups (`m_ℓ ≤ 2 k_ℓ + 1`).
- `lem_extract_two_class`: Two-class extraction with shared `Y_+` (Section 9.1), always trimming
  the larger remaining class, reversed into nondecreasing size-parameter order, followed by
  per-class coalescing of consecutive zero-rank runs (`≤ 3 k + 2` groups, `n_i / 2 ≤ m_i ≤ 2 n_i`,
  `∑_{n_i ≤ N} m_i ≤ 4 N`).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Maximum-Determinant Coordinates on `ExtSpace` (`eq_basis_extSpace`) -/

/-- Norm equivalence `c₁ ‖x‖ ≤ extStarNorm E x ≤ c₂ ‖x‖` on `Fin m → ℝ` for any `E : ExtSpace d m`. -/
lemma extStarNorm_equiv_norm {d m : ℕ} (E : ExtSpace d m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : Fin m → ℝ, c₁ * ‖x‖ ≤ extStarNorm E x ∧ extStarNorm E x ≤ c₂ * ‖x‖ := by
  have hQ_nn : ∀ x : Fin m → ℝ, 0 ≤ dotProduct x (E.Λ.mulVec x) := fun x => by
    simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg x
  -- Upper bound `extStarNorm E x ≤ c₂ * ‖x‖` directly from finite sums of matrix entries!
  let M_V : ℝ := ∑ j : Fin d, ∑ i : Fin m, |E.V j i|
  let M_Λ : ℝ := ∑ i : Fin m, ∑ j : Fin m, |E.Λ i j|
  let c₂ : ℝ := M_V + Real.sqrt M_Λ + 1
  have hM_V_nn : 0 ≤ M_V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM_Λ_nn : 0 ≤ M_Λ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hupper : ∀ x : Fin m → ℝ, extStarNorm E x ≤ c₂ * ‖x‖ := fun x => by
    have hx_le : ∀ i : Fin m, |x i| ≤ ‖x‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hV_bd : extOutputInf (E.V.mulVec x) ≤ M_V * ‖x‖ := by
      rw [extOutputInf_le_iff (mul_nonneg hM_V_nn (norm_nonneg x))]
      intro j
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ i : Fin m, E.V j i * x i|
          ≤ ∑ i : Fin m, |E.V j i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, |E.V j i| * ‖x‖ := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_le i) (abs_nonneg _)
        _ = (∑ i : Fin m, |E.V j i|) * ‖x‖ := (Finset.sum_mul ..).symm
        _ ≤ M_V * ‖x‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun j' => ∑ i : Fin m, |E.V j' i|)
              (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
            (norm_nonneg x)
    have hΛ_bd : extSeminorm E x ≤ Real.sqrt M_Λ * ‖x‖ := by
      unfold extSeminorm
      have hsq : dotProduct x (E.Λ.mulVec x) ≤ (Real.sqrt M_Λ * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_Λ_nn]
        calc dotProduct x (E.Λ.mulVec x)
            ≤ |dotProduct x (E.Λ.mulVec x)| := le_abs_self _
          _ = |∑ i : Fin m, ∑ j : Fin m, x i * (E.Λ i j * x j)| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, |x i * (E.Λ i j * x j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, |E.Λ i j| * ‖x‖ ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]
                have h1 : |x i| * (|E.Λ i j| * |x j|) = |E.Λ i j| * (|x i| * |x j|) := by ring
                rw [h1, sq]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hx_le i) (hx_le j) (abs_nonneg _) (norm_nonneg x)) (abs_nonneg _)
          _ = M_Λ * ‖x‖ ^ 2 := by
              dsimp only [M_Λ]; simp_rw [← Finset.sum_mul]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))] at hrt
    unfold extStarNorm
    exact max_le (hV_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [c₂]; linarith [Real.sqrt_nonneg M_Λ]) (norm_nonneg x)))
      (hΛ_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [c₂]; linarith) (norm_nonneg x)))
  -- Lower bound `c₁ * ‖x‖ ≤ extStarNorm E x` via compactness of `sphere 0 1`!
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, c₂, zero_lt_one, hc₂_pos, fun x => ⟨?_, hupper x⟩⟩
    have hx0 : x = 0 := funext fun i => i.elim0
    rw [hx0, norm_zero, mul_zero]
    exact (Real.sqrt_nonneg _).trans (le_max_right _ _)
  · let f : (Fin m → ℝ) → ℝ := fun e => max ‖E.V.mulVec e‖ (extSeminorm E e)
    have hf_le_star : ∀ e : Fin m → ℝ, f e ≤ extStarNorm E e := fun e => by
      dsimp only [f, extStarNorm]
      refine max_le ?_ (le_max_right _ _)
      have hV_nn : 0 ≤ extOutputInf (E.V.mulVec e) := by unfold extOutputInf; exact NNReal.coe_nonneg _
      have hnorm_le : ‖E.V.mulVec e‖ ≤ extOutputInf (E.V.mulVec e) := by
        rw [pi_norm_le_iff_of_nonneg hV_nn]
        intro j; rw [Real.norm_eq_abs]; exact (extOutputInf_le_iff hV_nn).mp le_rfl j
      exact hnorm_le.trans (le_max_left _ _)
    have hS_cont : Continuous (extSeminorm E) := by
      unfold extSeminorm; refine Real.continuous_sqrt.comp ?_
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
    have hf_cont : Continuous f := by
      have hVnorm : Continuous (fun e : Fin m → ℝ => ‖E.V.mulVec e‖) := by
        refine continuous_norm.comp (continuous_pi fun j => ?_)
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact hVnorm.max hS_cont
    have hne : (Metric.sphere (0 : Fin m → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hm0⟩ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single]; simp
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hne hf_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx₀_mem; norm_num at hx₀_mem
    have hc₁_pos : 0 < f x₀ := by
      dsimp only [f]
      rcases E.hNorm x₀ hx₀_ne with hVne | hΛpos
      · exact lt_of_lt_of_le (norm_pos_iff.mpr hVne) (le_max_left _ _)
      · exact lt_of_lt_of_le (Real.sqrt_pos.mpr hΛpos) (le_max_right _ _)
    refine ⟨f x₀, c₂, hc₁_pos, hc₂_pos, fun x => ⟨?_, hupper x⟩⟩
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero, mul_zero]; exact (Real.sqrt_nonneg _).trans (le_max_right _ _)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hf_hom : f (‖x‖⁻¹ • x) = ‖x‖⁻¹ * f x := by
        dsimp only [f, extSeminorm]
        rw [Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          show ‖x‖⁻¹ * (‖x‖⁻¹ * dotProduct x (E.Λ.mulVec x)) = (‖x‖⁻¹) ^ 2 * dotProduct x (E.Λ.mulVec x) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hx_pos.le),
          mul_max_of_nonneg _ _ (inv_nonneg.mpr hx_pos.le)]
      have hmin : f x₀ ≤ ‖x‖⁻¹ * f x := by rw [← hf_hom]; exact hx₀_min hu_mem
      have hle : f x₀ * ‖x‖ ≤ f x := by
        have := mul_le_mul_of_nonneg_right hmin hx_pos.le
        rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hx_pos.ne'] at this
      exact hle.trans (hf_le_star x)

/-- Auerbach maximum-determinant coordinates `coord` and linear section `S` on `H / K` directly
for `(E : ExtSpace d m)` and `extStarNorm E` at any radius `a₀ > 0` (`a₀ = 1` in Section 8.2,
`a₀ = 2` in Section 10). -/
theorem eq_basis_extSpace {d m : ℕ} (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (hq : 1 ≤ Module.finrank ℝ ↥(H ⊓ euclidOrthComp K))
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    let q := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    ∃ (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      (∀ w ∈ K, coord w = 0) ∧
      (∀ c, S c ∈ H) ∧
      (∀ c, coord (S c) = c) ∧
      (∀ x ∈ H, S (coord x) - x ∈ K) ∧
      (∀ x ∈ H, (∃ w ∈ K, extStarNorm E (x + w) ≤ a₀) →
        (∀ j : Fin q, |coord x j| ≤ 1) ∧ l2Norm (coord x) ≤ Real.sqrt (q : ℝ)) ∧
      (∀ c : Fin q → ℝ, extStarNorm E (S c) ≤ a₀ * Real.sqrt (q : ℝ) * l2Norm c) := by
  intro q
  -- Establish `finrank (H ⧸ K.submoduleOf H) = q` from `subspace_orth_split` + rank-nullity!
  have hdim : Module.finrank ℝ (H ⧸ K.submoduleOf H) = q := by
    have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
    have hq_add := Submodule.finrank_quotient_add_finrank (K.submoduleOf H)
    have hsub_eq : Module.finrank ℝ (K.submoduleOf H) = Module.finrank ℝ K := by
      let eK : K.submoduleOf H ≃ₗ[ℝ] K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hKH x.2⟩, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact eK.finrank_eq
    omega
  -- Prove basic norm axioms for `extStarNorm E`!
  have hQ_nn : ∀ x : Fin m → ℝ, 0 ≤ dotProduct x (E.Λ.mulVec x) := fun x => by
    simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg x
  have hQ_sym : ∀ x y : Fin m → ℝ, dotProduct x (E.Λ.mulVec y) = dotProduct y (E.Λ.mulVec x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
      E.hΛ.isHermitian.eq, dotProduct_comm]
  have hS_smul : ∀ (t : ℝ) (x : Fin m → ℝ), extSeminorm E (t • x) = |t| * extSeminorm E x := fun t x => by
    unfold extSeminorm
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      show t * (t * dotProduct x (E.Λ.mulVec x)) = t ^ 2 * dotProduct x (E.Λ.mulVec x) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  have hS_tri : ∀ x y : Fin m → ℝ, extSeminorm E (x + y) ≤ extSeminorm E x + extSeminorm E y := fun x y => by
    unfold extSeminorm
    set a := dotProduct x (E.Λ.mulVec x)
    set b := dotProduct x (E.Λ.mulVec y)
    set c := dotProduct y (E.Λ.mulVec y)
    have hcs : b ≤ Real.sqrt a * Real.sqrt c := by
      have hdisc : b ^ 2 ≤ a * c := by
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero]; by_contra hpos; push Not at hpos
          have hb_ne : b ≠ 0 := by intro hb0; rw [hb0] at hpos; norm_num at hpos
          have hq0 := hQ_nn (x + (-(a + 1) / (2 * b)) • y)
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hQ_sym y x] at hq0
          simp only [smul_eq_mul] at hq0
          have hq' : 0 ≤ a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * c := by
            dsimp only [a, b, c]; linarith
          rw [hc0, mul_zero, add_zero] at hq'
          have hcan : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hb_ne]
          linarith
        · have hc_pos : 0 < c := lt_of_le_of_ne (hQ_nn y) (Ne.symm hc0)
          have hq0 := hQ_nn (x + (-b / c) • y)
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, hQ_sym y x] at hq0
          simp only [smul_eq_mul] at hq0
          have hq' : 0 ≤ a + 2 * (-b / c) * b + (-b / c) ^ 2 * c := by dsimp only [a, b, c]; linarith
          have hmul := mul_nonneg hq' hc_pos.le
          have hrew : (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
            field_simp [hc_pos.ne']; ring
          linarith
      rcases le_or_gt b 0 with hb0 | hb0
      · exact hb0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · have hrt := Real.sqrt_le_sqrt hdisc
        rw [Real.sqrt_sq hb0.le, Real.sqrt_mul (hQ_nn x)] at hrt; exact hrt
    have hsq : dotProduct (x + y) (E.Λ.mulVec (x + y)) ≤ (Real.sqrt a + Real.sqrt c) ^ 2 := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ_sym y x,
        add_sq, Real.sq_sqrt (hQ_nn x), Real.sq_sqrt (hQ_nn y)]
      dsimp only [a, b, c] at hcs ⊢; linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt
  have hV_nn : ∀ y : Fin d → ℝ, 0 ≤ extOutputInf y := fun y => by unfold extOutputInf; exact NNReal.coe_nonneg _
  have hV_smul : ∀ (t : ℝ) (y : Fin d → ℝ), extOutputInf (t • y) = |t| * extOutputInf y := fun t y => by
    apply le_antisymm
    · rw [extOutputInf_le_iff (mul_nonneg (abs_nonneg t) (hV_nn y))]
      intro j; rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left ((extOutputInf_le_iff (hV_nn y)).mp le_rfl j) (abs_nonneg t)
    · by_cases ht : t = 0
      · subst ht; simp [hV_nn]
      · have htp : 0 < |t| := abs_pos.mpr ht
        rw [← le_div_iff₀' htp, extOutputInf_le_iff (div_nonneg (hV_nn _) htp.le)]
        intro j; rw [le_div_iff₀' htp, ← abs_mul]
        simpa [Pi.smul_apply, smul_eq_mul] using (extOutputInf_le_iff (hV_nn (t • y))).mp le_rfl j
  have hV_tri : ∀ y₁ y₂ : Fin d → ℝ, extOutputInf (y₁ + y₂) ≤ extOutputInf y₁ + extOutputInf y₂ := fun y₁ y₂ => by
    rw [extOutputInf_le_iff (add_nonneg (hV_nn y₁) (hV_nn y₂))]
    intro j; rw [Pi.add_apply]
    exact (abs_add_le _ _).trans
      (add_le_add ((extOutputInf_le_iff (hV_nn y₁)).mp le_rfl j) ((extOutputInf_le_iff (hV_nn y₂)).mp le_rfl j))
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := extStarNorm_equiv_norm E
  exact eq_basis hq H K hKH hdim (extStarNorm E)
    (fun x => (Real.sqrt_nonneg _).trans (le_max_right _ _))
    (fun x y => by
      unfold extStarNorm; rw [Matrix.mulVec_add]
      exact max_le ((hV_tri _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((hS_tri _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
    (fun t x => by
      unfold extStarNorm
      rw [Matrix.mulVec_smul, hV_smul, hS_smul, mul_max_of_nonneg _ _ (abs_nonneg t)])
    ⟨c₁, c₂, hc₁, hc₂, fun x _ => heq x⟩ ha₀

/-! ### Part 2: General Zero-Rank Run Coalescing Helper (Shared by Sections 8.2 and 9.1) -/

/-- Given a sequence of `m` groups with ranks `r : Fin m → ℕ` and positive class labels
`cls : Fin m → Fin C` (`C = 1` for cyclic single-list coalescing in Section 8.2; `C = 2` for
two-class coalescing in Section 9.1), merges every maximal contiguous run of zero-rank groups
separately by class, placing each coalesced zero-rank group at the position of the LARGEST
index of that class in the run (so no positive-rank group is ever crossed and relative order of
retained indices is preserved!). -/
theorem coalesce_zero_runs {m C : ℕ} (r : Fin m → ℕ) (cls : Fin m → Fin C) :
    ∃ (m' : ℕ) (rep : Fin m' ↪o Fin m) (mergeTo : Fin m → Fin m'),
      -- (1) Count bound: `m' ≤ (C + 1) * #{i | 0 < r i} + C`!
      m' ≤ (C + 1) * (Finset.univ.filter fun i : Fin m => 0 < r i).card + C ∧
      -- (2) Every positive-rank group is kept verbatim as a representative!
      (∀ i : Fin m, 0 < r i → ∃ i' : Fin m', rep i' = i ∧ mergeTo i = i') ∧
      -- (3) Every representative maps to itself, and `mergeTo i` has the same class as `i`!
      (∀ i' : Fin m', mergeTo (rep i') = i') ∧
      (∀ i : Fin m, cls (rep (mergeTo i)) = cls i) ∧
      -- (4) Every non-representative has `r i = 0`, `i ≤ rep (mergeTo i)`, and NO positive-rank
      --     group lies strictly between `i` and `rep (mergeTo i)` (so block-triangular order on
      --     positive-rank blocks is 100% preserved!)
      (∀ i : Fin m, i ≤ rep (mergeTo i)) ∧
      (∀ i : Fin m, rep (mergeTo i) ≠ i → r i = 0 ∧ r (rep (mergeTo i)) = 0) ∧
      (∀ i j : Fin m, i ≤ j → j ≤ rep (mergeTo i) → 0 < r j → j = i) ∧
      -- (5) Monotonicity of `mergeTo` on positive-rank blocks: if `r a > 0`, `a < i ↔ mergeTo a < mergeTo i`!
      (∀ a i : Fin m, 0 < r a → ((a.1 < i.1) ↔ (mergeTo a).1 < (mergeTo i).1)) ∧
      -- (6) No two zero-rank representatives of the same class occur without a positive-rank representative between them!
      (∀ i₁ i₂ : Fin m', i₁ < i₂ → cls (rep i₁) = cls (rep i₂) → r (rep i₁) = 0 → r (rep i₂) = 0 →
        ∃ t : Fin m', i₁ < t ∧ t < i₂ ∧ 0 < r (rep t)) := by
  classical
  -- A group `i` is a representative iff EITHER `r i > 0` OR `i` is the LAST index of its class `cls i`
  -- before the next positive-rank group (or before `m`)!
  let isRep : Fin m → Prop := fun i =>
    0 < r i ∨ ∀ j : Fin m, i < j → (∀ t : Fin m, i < t → t ≤ j → r t = 0) → cls j ≠ cls i
  let reps : Finset (Fin m) := Finset.univ.filter isRep
  let m' : ℕ := reps.card
  let rep : Fin m' ↪o Fin m := reps.orderEmbOfFin rfl
  -- For any `i : Fin m`, define `target i : Fin m` as the largest `j ≥ i` with `cls j = cls i` and
  -- no positive-rank group in `(i, j]` (if `r i = 0`), or `i` itself (if `r i > 0`)!
  have htarget_ex : ∀ i : Fin m, ∃ j ∈ reps,
      i ≤ j ∧ cls j = cls i ∧ (j ≠ i → r i = 0 ∧ r j = 0) ∧
      (∀ t : Fin m, i < t → t ≤ j → r t = 0) := fun i => by
    by_cases hri : 0 < r i
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hri⟩, le_rfl, rfl,
        fun h => (h rfl).elim, fun t h1 h2 => (not_lt.mpr h2 h1).elim⟩
    · have hri0 : r i = 0 := Nat.eq_zero_of_not_pos hri
      let S : Finset (Fin m) := Finset.univ.filter fun j =>
        i ≤ j ∧ cls j = cls i ∧ ∀ t : Fin m, i < t → t ≤ j → r t = 0
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, rfl,
        fun t h1 h2 => (not_lt.mpr h2 h1).elim⟩
      let j := S.max' ⟨i, hiS⟩
      have hjS : j ∈ S := Finset.max'_mem S ⟨i, hiS⟩
      obtain ⟨hij, hcls, hzero⟩ := (Finset.mem_filter.mp hjS).2
      have hj_rep : j ∈ reps := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr fun j' hjj' hzero' hcls' => ?_⟩
        have hj'S : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hij.trans hjj'.le,
          hcls'.trans hcls, fun t hit htj' => by
            by_cases htj : t ≤ j
            · exact hzero t hit htj
            · exact hzero' t (not_le.mp htj) htj'⟩
        exact not_lt.mpr (Finset.le_max' S j' hj'S) hjj'
      refine ⟨j, hj_rep, hij, hcls, fun hne => ⟨hri0, hzero j (lt_of_le_of_ne hij hne.symm) le_rfl⟩, hzero⟩
  choose target htarget_mem htarget_le htarget_cls htarget_zero htarget_between using htarget_ex
  let mergeTo : Fin m → Fin m' := fun i => (Finset.orderIsoOfFin reps rfl).symm ⟨target i, htarget_mem i⟩
  have hrep_merge : ∀ i : Fin m, rep (mergeTo i) = target i := fun i => by
    change ((Finset.orderIsoOfFin reps rfl) ((Finset.orderIsoOfFin reps rfl).symm ⟨target i, htarget_mem i⟩) : Fin m) = target i
    rw [OrderIso.apply_symm_apply]
  have htarget_rep : ∀ i ∈ reps, target i = i := fun i hi => by
    rcases (Finset.mem_filter.mp hi).2 with hpos | hlast
    · by_contra hne
      have := (htarget_zero i hne).1; omega
    · by_contra hne
      have hlt : i < target i := lt_of_le_of_ne (htarget_le i) (Ne.symm hne)
      exact hlast (target i) hlt (htarget_between i) (htarget_cls i)
  -- Bound `m' = reps.card ≤ (C + 1) * pos.card + C`:
  -- Every zero-rank rep `i ∈ reps` is UNIQUELY determined by `(nextPos i, cls i)` where `nextPos i : Option pos`
  -- is the first positive-rank index `> i` (or `none` if no positive-rank index exceeds `i`)!
  let posSet : Finset (Fin m) := Finset.univ.filter fun i => 0 < r i
  let zeroReps : Finset (Fin m) := reps.filter fun i => r i = 0
  have hreps_card : reps.card ≤ posSet.card + zeroReps.card := by
    have hsub : reps ⊆ posSet ∪ zeroReps := fun i hi => by
      by_cases h0 : r i = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hzero_card : zeroReps.card ≤ (posSet.card + 1) * C := by
    let nextP : Fin m → Option {p : Fin m // p ∈ posSet} := fun i =>
      if h : (posSet.filter fun p => i < p).Nonempty then
        let p := (posSet.filter fun p => i < p).min' h
        some ⟨p, (Finset.mem_filter.mp (Finset.min'_mem _ h)).1⟩
      else none
    let tag : Fin m → Option {p : Fin m // p ∈ posSet} × Fin C := fun i => (nextP i, cls i)
    have htag_inj : Set.InjOn tag (zeroReps : Set (Fin m)) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁_rep := (Finset.mem_filter.mp hi₁).1
      have hi₁_0 := (Finset.mem_filter.mp hi₁).2
      have hi₂_rep := (Finset.mem_filter.mp hi₂).1
      have hi₂_0 := (Finset.mem_filter.mp hi₂).2
      have hnp : nextP i₁ = nextP i₂ := congrArg Prod.fst hEq
      have hcl : cls i₁ = cls i₂ := congrArg Prod.snd hEq
      -- Helper: if `i₁ < i₂` and `nextP i₁ = nextP i₂`, then NO positive-rank index lies in `(i₁, i₂]`!
      have hno_pos : ∀ a b : Fin m, a ∈ zeroReps → b ∈ zeroReps → a < b → nextP a = nextP b → cls a = cls b → False :=
        fun a b ha hb hab hnp_eq hcl_eq => by
          have ha_last : ∀ j : Fin m, a < j → (∀ t : Fin m, a < t → t ≤ j → r t = 0) → cls j ≠ cls a := by
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 with hpos | hlast
            · have := (Finset.mem_filter.mp ha).2; omega
            · exact hlast
          refine ha_last b hab (fun t hat htb => ?_) hcl_eq.symm
          by_contra ht0
          have ht_pos : t ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ t, Nat.pos_of_ne_zero ht0⟩
          have ht_mem : t ∈ posSet.filter (fun p => a < p) := Finset.mem_filter.mpr ⟨ht_pos, hat⟩
          have hne_a : (posSet.filter fun p => a < p).Nonempty := ⟨t, ht_mem⟩
          have hmin_le : (posSet.filter fun p => a < p).min' hne_a ≤ t := Finset.min'_le _ t ht_mem
          have hne_b : (posSet.filter fun p => b < p).Nonempty := by
            by_contra hemp
            dsimp only [nextP] at hnp_eq
            rw [dite_eq_left hne_a, dite_eq_right hemp] at hnp_eq
            exact absurd hnp_eq (by simp)
          dsimp only [nextP] at hnp_eq
          rw [dite_eq_left hne_a, dite_eq_left hne_b] at hnp_eq
          have hmin_eq : (posSet.filter fun p => a < p).min' hne_a = (posSet.filter fun p => b < p).min' hne_b :=
            congrArg Subtype.val (Option.some.inj hnp_eq)
          have hb_lt : b < (posSet.filter fun p => b < p).min' hne_b :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hne_b)).2
          rw [← hmin_eq] at hb_lt
          exact not_le.mpr hb_lt (hmin_le.trans htb)
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact (hno_pos i₁ i₂ hi₁ hi₂ hlt hnp hcl).elim
      · rfl
      · exact (hno_pos i₂ i₁ hi₂ hi₁ hgt hnp.symm hcl.symm).elim
    calc zeroReps.card = (zeroReps.image tag).card := (Finset.card_image_of_injOn htag_inj).symm
      _ ≤ (Finset.univ : Finset (Option {p : Fin m // p ∈ posSet} × Fin C)).card :=
          Finset.card_le_univ _
      _ = (posSet.card + 1) * C := by simp [Fintype.card_prod, Fintype.card_option, Fintype.card_coe]
  refine ⟨m', rep, mergeTo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle := hreps_card.trans (Nat.add_le_add_left hzero_card posSet.card)
    have hring : posSet.card + (posSet.card + 1) * C = (C + 1) * posSet.card + C := by ring
    exact hle.trans_eq hring
  · intro i hi
    have hmem : i ∈ reps := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hi⟩
    refine ⟨mergeTo i, ?_, rfl⟩
    rw [hrep_merge i, htarget_rep i hmem]
  · intro i'
    apply rep.injective
    rw [hrep_merge (rep i'), htarget_rep (rep i') (Finset.orderEmbOfFin_mem reps rfl i')]
  · intro i; rw [hrep_merge i]; exact htarget_cls i
  · intro i; rw [hrep_merge i]; exact htarget_le i
  · intro i hne; rw [hrep_merge i] at hne ⊢; exact htarget_zero i hne
  · intro i j hij hjle hpos
    rw [hrep_merge i] at hjle
    by_contra hne
    have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hne)
    have h0 := htarget_between i j hlt hjle
    omega
  · intro a i ha
    have ha_mem : a ∈ reps := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl ha⟩
    have hrep_a : rep (mergeTo a) = a := by rw [hrep_merge a, htarget_rep a ha_mem]
    have hord : ((mergeTo a).1 < (mergeTo i).1) ↔ rep (mergeTo a) < rep (mergeTo i) :=
      ⟨fun h => rep.strictMono h, fun h => rep.strictMono.lt_iff_lt.mp h⟩
    rw [hord, hrep_a, hrep_merge i]
    constructor
    · intro hlt; exact lt_of_lt_of_le hlt (htarget_le i)
    · intro hlt
      by_contra hle; push Not at hle
      have hia : i ≤ a := hle
      rcases eq_or_lt_of_le hia with rfl | hilt
      · exact not_lt.mpr (le_of_eq (htarget_rep i ha_mem)) hlt
      · have h0 := htarget_between i a hilt hlt.le
        omega
  · intro i₁ i₂ h12 hcls hr1 hr2
    have hrep1_mem : rep i₁ ∈ reps := Finset.orderEmbOfFin_mem reps rfl i₁
    have hlast : ∀ j : Fin m, rep i₁ < j → (∀ s : Fin m, rep i₁ < s → s ≤ j → r s = 0) → cls j ≠ cls (rep i₁) := by
      rcases (Finset.mem_filter.mp hrep1_mem).2 with hpos | hlast
      · omega
      · exact hlast
    have hex_s : ∃ s : Fin m, rep i₁ < s ∧ s ≤ rep i₂ ∧ 0 < r s := by
      by_contra hnone; push Not at hnone
      exact hlast (rep i₂) (rep.strictMono h12) (fun s hs1 hs2 => Nat.eq_zero_of_le_zero (hnone s hs1 hs2)) hcls.symm
    obtain ⟨s, hs1, hs2, hs_pos⟩ := hex_s
    have hs_lt : s < rep i₂ := lt_of_le_of_ne hs2 fun h => by rw [h] at hs_pos; omega
    have hs_mem : s ∈ reps := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Or.inl hs_pos⟩
    let t : Fin m' := (reps.orderIsoOfFin rfl).symm ⟨s, hs_mem⟩
    have ht_eq : rep t = s := by
      change ((reps.orderIsoOfFin rfl) ((reps.orderIsoOfFin rfl).symm ⟨s, hs_mem⟩) : Fin m) = s
      exact congrArg Subtype.val ((reps.orderIsoOfFin rfl).apply_symm_apply ⟨s, hs_mem⟩)
    exact ⟨t, rep.lt_iff_lt.mp (ht_eq.symm ▸ hs1), rep.lt_iff_lt.mp (ht_eq.symm ▸ hs_lt), ht_eq.symm ▸ hs_pos⟩

/-! ### Part 3: Cyclic `L`-List Extraction + Zero-Rank Coalescing (Section 8.2) -/

/-- One list inside a cyclic `L`-list extraction (`Section 8.2`), AFTER within-list zero-rank
coalescing. Every algebraic identity (`eq:factor`, `ZR = I`, `ER = 0`), norm/operator estimate
(`eq:coefficients`), rank bound (`eq:rank`), and group-count bound (`m ≤ 2 k + 1`) holds! -/
structure CyclicListExtraction (q nList : ℕ) (ε T P : ℝ) (X : Fin nList → Fin q → ℝ) where
  m : ℕ
  groupOf : Fin nList → Fin m
  grpCard : Fin m → ℕ
  grpCard_eq : ∀ i : Fin m, grpCard i = (Finset.univ.filter fun j => groupOf j = i).card
  grpCard_pos : ∀ i : Fin m, 1 ≤ grpCard i
  /-- Pre-trim size parameter `nPre i` (largest extraction size in coalesced group `i`). -/
  nPre : Fin m → ℕ
  nPre_pos : ∀ i : Fin m, 1 ≤ nPre i
  nPre_card_bounds : ∀ i : Fin m, (nPre i : ℝ) / 2 ≤ (grpCard i : ℝ) ∧ (grpCard i : ℝ) ≤ 2 * (nPre i : ℝ)
  /-- Global extraction-step index of each group's retained parameter (strictly increasing in `i`,
  so `nPre i` increases geometrically across groups!). -/
  globStep : Fin m → ℕ
  globStep_strict : StrictMono globStep
  r : Fin m → ℕ
  k : ℕ
  k_eq : k = ∑ i : Fin m, r i
  m_le : m ≤ 2 * k + 1
  blockOf : Fin k → Fin m
  blockCard : ∀ i : Fin m, (Finset.univ.filter fun a : Fin k => blockOf a = i).card = r i
  R : Fin nList → Fin k → ℝ
  Z : Fin k → Fin nList → ℝ
  E : Fin q → Fin nList → ℝ
  R_block_diag : ∀ (j : Fin nList) (a : Fin k), blockOf a ≠ groupOf j → R j a = 0
  Z_lower_tri : ∀ (a : Fin k) (j : Fin nList), (blockOf a).1 < (groupOf j).1 → Z a j = 0
  factor : ∀ (j : Fin nList) (c : Fin q),
    X j c = (∑ a : Fin k, (∑ l : Fin nList, X l c * R l a) * Z a j) + E c j
  ZR_id : ∀ a b : Fin k, ∑ j : Fin nList, Z a j * R j b = if a = b then 1 else 0
  ER_zero : ∀ (c : Fin q) (a : Fin k), ∑ j : Fin nList, E c j * R j a = 0
  Z_diag_norm : ∀ j : Fin nList,
    (∑ a ∈ Finset.univ.filter (fun a : Fin k => blockOf a = groupOf j), (Z a j) ^ 2) ≤ 4 * (q : ℝ)
  Z_full_norm : ∀ j : Fin nList, l2NormSq (fun a => Z a j) ≤ 16 * T ^ 2 * (q : ℝ)
  E_norm : ∀ j : Fin nList, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2
  R_l1 : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin nList, |∑ a : Fin k, R j a * u a|) ≤ l2Norm u
  R_linf : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    ∀ j : Fin nList, |∑ a : Fin k, R j a * u a| ≤
      (2 * Real.sqrt (q : ℝ) * P / (nPre i : ℝ)) * l2Norm u
  R_op : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin nList, (∑ a : Fin k, R j a * u a) ^ 2) ≤ (P / (nPre i : ℝ)) * l2NormSq u
  rank_bound : (1 + T ^ 2) ^ k ≤ (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q

private lemma cast_matrix_cols {q a b : ℕ} (h : a = b) (M : Matrix (Fin q) (Fin a) ℝ)
    (c : Fin q) (i : Fin b) :
    (cast (by rw [h]) M : Matrix (Fin q) (Fin b) ℝ) c i = M c (Fin.cast h.symm i) := by
  subst h; rfl

/-- Recursive core of `lem_extract_cyclic` (factored out for clean heartbeat budget):
extracts cyclic groups from largest to smallest on `s` remaining columns starting at `slot`. -/
private theorem lem_extract_cyclic_rec {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P) :
    let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
    ∀ (s : ℕ) (Xrem : Fin s → Fin q → ℝ), (∀ j, l2NormSq (Xrem j) ≤ (q : ℝ)) →
      ∀ (slot : ℕ)
        (kPrev : Fin L → ℕ)
        (Yplus : ∀ ℓ : Fin L, Matrix (Fin q) (Fin (kPrev ℓ)) ℝ),
        (∀ (ℓ : Fin L) (a : Fin (kPrev ℓ)), l2NormSq (fun c => Yplus ℓ c a) ≤ (q : ℝ)) →
      ∃ (totalSteps : ℕ)
        (listOf : Fin s → Fin L)
        (stepOf : Fin s → Fin totalSteps)
        (nStep : Fin totalSteps → ℕ)
        (listStep : Fin totalSteps → Fin L)
        (kNew : Fin L → ℕ)
        (blockOf : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin totalSteps)
        (R : ∀ ℓ : Fin L, Fin s → Fin (kNew ℓ) → ℝ)
        (Z : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin s → ℝ)
        (Zprev : ∀ ℓ : Fin L, Fin (kPrev ℓ) → Fin s → ℝ)
        (E : Fin q → Fin s → ℝ),
        -- (1) Cyclic list schedule: `listStep t = (slot + (totalSteps - 1 - t)) % L` (step `totalSteps - 1` gets `slot % L`!):
        (∀ t : Fin totalSteps, listStep t = ⟨(slot + (totalSteps - 1 - t.1)) % L, Nat.mod_lt _ hL⟩) ∧
        -- (2) `listOf j = listStep (stepOf j)`:
        (∀ j : Fin s, listOf j = listStep (stepOf j)) ∧
        -- (3) Step parameter `nStep t ≥ 1` and exact occupancy `(1 - D₀ / P) * nStep t ≤ card ≤ nStep t`:
        (∀ t : Fin totalSteps, 1 ≤ nStep t ∧
          (1 - D₀ / P) * (nStep t : ℝ) ≤ ((Finset.univ.filter fun j : Fin s => stepOf j = t).card : ℝ) ∧
          ((Finset.univ.filter fun j : Fin s => stepOf j = t).card : ℝ) ≤ (nStep t : ℝ)) ∧
        -- (4) Strict geometric decay across consecutive global steps: `nStep t ≤ (D₀ / P) * nStep (t + 1)`!
        (∀ (t : Fin totalSteps) (ht : t.1 + 1 < totalSteps),
          (nStep t : ℝ) ≤ (D₀ / P) * (nStep ⟨t.1 + 1, ht⟩ : ℝ)) ∧
        -- (5) Upper bound `nStep t ≤ s`:
        (∀ t : Fin totalSteps, (nStep t : ℝ) ≤ (s : ℝ)) ∧
        -- (6) Every block coordinate `a : Fin (kNew ℓ)` belongs to a step of list `ℓ`:
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)), listStep (blockOf ℓ a) = ℓ) ∧
        -- (7) `R ℓ j a = 0` unless `listOf j = ℓ` AND `blockOf ℓ a = stepOf j`:
        (∀ (ℓ : Fin L) (j : Fin s) (a : Fin (kNew ℓ)), listOf j ≠ ℓ → R ℓ j a = 0) ∧
        (∀ (ℓ : Fin L) (j : Fin s) (a : Fin (kNew ℓ)), blockOf ℓ a ≠ stepOf j → R ℓ j a = 0) ∧
        -- (8) Upper-triangular `Z`: for `listOf j = ℓ`, `Z ℓ a j = 0` whenever `blockOf ℓ a < stepOf j`:
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)) (j : Fin s), listOf j = ℓ → (blockOf ℓ a).1 < (stepOf j).1 → Z ℓ a j = 0) ∧
        -- (9) Exact column factorization: `Xrem j = Ynew (listOf j) * Z (listOf j) · j + Yplus (listOf j) * Zprev (listOf j) · j + E · j`:
        (∀ (j : Fin s) (c : Fin q),
          let ℓ := listOf j
          Xrem j c = (∑ a : Fin (kNew ℓ), (∑ l : Fin s, Xrem l c * R ℓ l a) * Z ℓ a j) +
            (∑ b : Fin (kPrev ℓ), Yplus ℓ c b * Zprev ℓ b j) + E c j) ∧
        -- (10) Exact biorthogonality `Z ℓ * R ℓ = I`, `Zprev ℓ * R ℓ = 0`, `E * R ℓ = 0`:
        (∀ (ℓ : Fin L) (a b : Fin (kNew ℓ)), ∑ j : Fin s, Z ℓ a j * R ℓ j b = if a = b then 1 else 0) ∧
        (∀ (ℓ : Fin L) (b : Fin (kPrev ℓ)) (a : Fin (kNew ℓ)), ∑ j : Fin s, Zprev ℓ b j * R ℓ j a = 0) ∧
        (∀ (ℓ : Fin L) (c : Fin q) (a : Fin (kNew ℓ)), ∑ j : Fin s, E c j * R ℓ j a = 0) ∧
        -- (11) Coefficient & residual norms (`Z_diag ≤ 4 q`, `Z_full + Zprev ≤ 16 T^2 q`, `E ≤ 4 q ε^2`):
        (∀ j : Fin s, let ℓ := listOf j
          ∑ a ∈ Finset.univ.filter (fun a : Fin (kNew ℓ) => blockOf ℓ a = stepOf j), (Z ℓ a j) ^ 2 ≤ 4 * (q : ℝ)) ∧
        (∀ j : Fin s, let ℓ := listOf j
          l2NormSq (fun a : Fin (kNew ℓ) => Z ℓ a j) + l2NormSq (fun b : Fin (kPrev ℓ) => Zprev ℓ b j) ≤ 16 * T ^ 2 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun c : Fin q => E c j) ≤ 4 * (q : ℝ) * ε ^ 2) ∧
        -- (12) Block-localized `R ℓ` norm bounds (`ℓ_1 ≤ ‖u‖_2`, `ℓ_∞ ≤ 2√q (P / nStep t) ‖u‖_2`, `ℓ_2^2 ≤ (P / nStep t) ‖u‖_2^2`):
        (∀ (ℓ : Fin L) (t : Fin totalSteps) (u : Fin (kNew ℓ) → ℝ),
          (∀ a : Fin (kNew ℓ), blockOf ℓ a ≠ t → u a = 0) →
          (∑ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| ≤ l2Norm u) ∧
          (∀ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| ≤ 2 * Real.sqrt (q : ℝ) * P / (nStep t : ℝ) * l2Norm u) ∧
          (∑ j : Fin s, (∑ a : Fin (kNew ℓ), R ℓ j a * u a) ^ 2 ≤ P / (nStep t : ℝ) * l2NormSq u)) ∧
        -- (13) Extracted column norms `‖(Xrem R ℓ) · a‖_2^2 ≤ q`:
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)), l2NormSq (fun c : Fin q => ∑ l : Fin s, Xrem l c * R ℓ l a) ≤ (q : ℝ)) ∧
        -- (14) Per-list determinant potential:
        (∀ ℓ : Fin L,
          let Ynew : Matrix (Fin q) (Fin (kNew ℓ)) ℝ := Matrix.of fun c a => ∑ l : Fin s, Xrem l c * R ℓ l a
          let B0 : Matrix (Fin q) (Fin q) ℝ := (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus ℓ * (Yplus ℓ)ᵀ)
          (1 + T ^ 2) ^ (kNew ℓ) * B0.det ≤ (B0 + (T ^ 2) • (Ynew * Ynewᵀ)).det) := by
  classical
  intro D₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD₀_pos : 0 < D₀ := Real.log_pos (by
    have : 0 < (q : ℝ) / ε ^ 2 := by positivity
    linarith)
  have hP_pos : 0 < P := by linarith
  have hratio_le : D₀ / P ≤ 1 / 4 := by
    rw [div_le_iff₀ hP_pos]; linarith
  have hrec : ∀ (s : ℕ) (Xrem : Fin s → Fin q → ℝ), (∀ j, l2NormSq (Xrem j) ≤ (q : ℝ)) →
      ∀ (slot : ℕ)
        (kPrev : Fin L → ℕ)
        (Yplus : ∀ ℓ : Fin L, Matrix (Fin q) (Fin (kPrev ℓ)) ℝ),
        (∀ (ℓ : Fin L) (a : Fin (kPrev ℓ)), l2NormSq (fun c => Yplus ℓ c a) ≤ (q : ℝ)) →
      ∃ (totalSteps : ℕ)
        (listOf : Fin s → Fin L)
        (stepOf : Fin s → Fin totalSteps)
        (nStep : Fin totalSteps → ℕ)
        (listStep : Fin totalSteps → Fin L)
        (kNew : Fin L → ℕ)
        (blockOf : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin totalSteps)
        (R : ∀ ℓ : Fin L, Fin s → Fin (kNew ℓ) → ℝ)
        (Z : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin s → ℝ)
        (Zprev : ∀ ℓ : Fin L, Fin (kPrev ℓ) → Fin s → ℝ)
        (E : Fin q → Fin s → ℝ),
        -- Step invariants:
        (∀ t : Fin totalSteps, listStep t = ⟨(slot + (totalSteps - 1 - t.1)) % L, Nat.mod_lt _ hL⟩) ∧
        (∀ j : Fin s, listOf j = listStep (stepOf j)) ∧
        (∀ t : Fin totalSteps, 1 ≤ nStep t ∧
          (1 - D₀ / P) * (nStep t : ℝ) ≤ ((Finset.univ.filter fun j => stepOf j = t).card : ℝ) ∧
          ((Finset.univ.filter fun j => stepOf j = t).card : ℝ) ≤ (nStep t : ℝ)) ∧
        (∀ t : Fin totalSteps, (ht : t.1 + 1 < totalSteps) →
          (nStep t : ℝ) ≤ (D₀ / P) * (nStep ⟨t.1 + 1, ht⟩ : ℝ)) ∧
        (∀ t : Fin totalSteps, (nStep t : ℝ) ≤ (s : ℝ)) ∧
        -- Per-list block and factorization invariants:
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)), listStep (blockOf ℓ a) = ℓ) ∧
        (∀ (ℓ : Fin L) (j : Fin s) (a : Fin (kNew ℓ)), listOf j ≠ ℓ → R ℓ j a = 0) ∧
        (∀ (ℓ : Fin L) (j : Fin s) (a : Fin (kNew ℓ)), blockOf ℓ a ≠ stepOf j → R ℓ j a = 0) ∧
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)) (j : Fin s), listOf j = ℓ → (blockOf ℓ a).1 < (stepOf j).1 → Z ℓ a j = 0) ∧
        (∀ (j : Fin s) (c : Fin q),
          let ℓ := listOf j
          Xrem j c = (∑ a : Fin (kNew ℓ), (∑ l : Fin s, Xrem l c * R ℓ l a) * Z ℓ a j) +
            (∑ b : Fin (kPrev ℓ), Yplus ℓ c b * Zprev ℓ b j) + E c j) ∧
        (∀ (ℓ : Fin L) (a b : Fin (kNew ℓ)), ∑ j : Fin s, Z ℓ a j * R ℓ j b = if a = b then 1 else 0) ∧
        (∀ (ℓ : Fin L) (b : Fin (kPrev ℓ)) (a : Fin (kNew ℓ)), ∑ j : Fin s, Zprev ℓ b j * R ℓ j a = 0) ∧
        (∀ (ℓ : Fin L) (c : Fin q) (a : Fin (kNew ℓ)), ∑ j : Fin s, E c j * R ℓ j a = 0) ∧
        (∀ j : Fin s, let ℓ := listOf j
          (∑ a ∈ Finset.univ.filter (fun a : Fin (kNew ℓ) => blockOf ℓ a = stepOf j), (Z ℓ a j) ^ 2) ≤ 4 * (q : ℝ)) ∧
        (∀ j : Fin s, let ℓ := listOf j
          l2NormSq (fun a => Z ℓ a j) + l2NormSq (fun b => Zprev ℓ b j) ≤ 16 * T ^ 2 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2) ∧
        (∀ (ℓ : Fin L) (t : Fin totalSteps) (u : Fin (kNew ℓ) → ℝ),
          (∀ a, blockOf ℓ a ≠ t → u a = 0) →
          (∑ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a|) ≤ l2Norm u ∧
          (∀ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| ≤
            (2 * Real.sqrt (q : ℝ) * P / (nStep t : ℝ)) * l2Norm u) ∧
          (∑ j : Fin s, (∑ a : Fin (kNew ℓ), R ℓ j a * u a) ^ 2) ≤ (P / (nStep t : ℝ)) * l2NormSq u) ∧
        (∀ (ℓ : Fin L) (a : Fin (kNew ℓ)), l2NormSq (fun c => ∑ l : Fin s, Xrem l c * R ℓ l a) ≤ (q : ℝ)) ∧
        (∀ ℓ : Fin L,
          let Ynew : Matrix (Fin q) (Fin (kNew ℓ)) ℝ := Matrix.of fun c a => ∑ l : Fin s, Xrem l c * R ℓ l a
          let B0 : Matrix (Fin q) (Fin q) ℝ := (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus ℓ * (Yplus ℓ)ᵀ)
          (1 + T ^ 2) ^ (kNew ℓ) * B0.det ≤ (B0 + (T ^ 2) • (Ynew * Ynewᵀ)).det) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro Xrem hXrem slot kPrev Yplus hYp
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨0, fun j => j.elim0, fun j => j.elim0, fun t => t.elim0, fun t => t.elim0,
          fun _ => 0, fun _ a => a.elim0, fun _ j => j.elim0, fun _ a => a.elim0,
          fun _ _ j => j.elim0, fun _ j => j.elim0,
          fun t => t.elim0, fun j => j.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
          fun _ a => a.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ a => a.elim0,
          fun j => j.elim0, fun _ a => a.elim0, fun _ _ a => a.elim0, fun _ _ a => a.elim0,
          fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
          fun _ t => t.elim0, fun _ a => a.elim0, fun ℓ => ?_⟩
        dsimp only
        have hY0 : (Matrix.of (fun (c : Fin q) (a : Fin 0) => ∑ l : Fin 0, Xrem l c * (l.elim0 : Fin 0 → ℝ) a)) *
            (Matrix.of (fun (c : Fin q) (a : Fin 0) => ∑ l : Fin 0, Xrem l c * (l.elim0 : Fin 0 → ℝ) a))ᵀ = 0 := by
          ext i j; simp [Matrix.mul_apply]
        rw [hY0, smul_zero, add_zero, pow_zero, one_mul]
      · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
        let ℓ₀ : Fin L := ⟨slot % L, Nat.mod_lt slot hL⟩
        obtain ⟨keep, r_top, R_top, Zdiag_top, Zlater_top, E_top,
          htrim_card, hkeep_all, hRtop_off, hfac_top, hZR_top, hZlat_R_top, hER_top,
          hZdiag_norm, hZlatE_norm, hRtop_b, hYtop_op, hdet_top⟩ :=
          extract_one_group hq hs_pos hε0 hε1 hT hP (Yplus ℓ₀) Xrem hXrem
        let trim : Finset (Fin s) := Finset.univ \ keep
        let s' : ℕ := trim.card
        have hs'_lt : s' < s := by
          have h1 : (s' : ℝ) ≤ (s : ℝ) * D₀ / P := htrim_card
          have h2 : (s : ℝ) * D₀ / P < (s : ℝ) := by
            have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            have : (s : ℝ) * D₀ / P = (s : ℝ) * (D₀ / P) := by ring
            rw [this]; nlinarith
          exact_mod_cast lt_of_le_of_lt h1 h2
        have hkeep_card_ge : (1 - D₀ / P) * (s : ℝ) ≤ (keep.card : ℝ) := by
          have hsum : keep.card + s' = s := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keep)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            dsimp only [s', trim]; omega
          have hcast : (keep.card : ℝ) + (s' : ℝ) = (s : ℝ) := by exact_mod_cast hsum
          have h1 : (s' : ℝ) ≤ (s : ℝ) * (D₀ / P) := by simpa [mul_div_assoc] using htrim_card
          linarith
        have hkeep_card_le : (keep.card : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Finset.card_le_univ keep).trans_eq (Fintype.card_fin s)
        -- Update `Yplus` ONLY at `ℓ₀` by prepending `Ytop`!
        let Ytop : Matrix (Fin q) (Fin r_top) ℝ := Matrix.of fun c a => ∑ j ∈ keep, Xrem j c * R_top j a
        let kPrev' : Fin L → ℕ := fun ℓ => if ℓ = ℓ₀ then r_top + kPrev ℓ₀ else kPrev ℓ
        let Yplus' : ∀ ℓ : Fin L, Matrix (Fin q) (Fin (kPrev' ℓ)) ℝ := fun ℓ =>
          if h : ℓ = ℓ₀ then
            cast (by rw [show kPrev' ℓ = r_top + kPrev ℓ₀ by simp [kPrev', h]])
              (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b))
          else
            cast (by rw [show kPrev' ℓ = kPrev ℓ by simp [kPrev', h]]) (Yplus ℓ)
        have hYp' : ∀ (ℓ : Fin L) (a : Fin (kPrev' ℓ)), l2NormSq (fun c => Yplus' ℓ c a) ≤ (q : ℝ) := fun ℓ a => by
          dsimp only [Yplus']
          split_ifs with h
          · subst h
            have hcol : ∀ a' : Fin (r_top + kPrev ℓ₀),
                l2NormSq (fun c => (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b)) c a') ≤ (q : ℝ) :=
              Fin.addCases
                (fun a₁ => by
                  have hvec : (fun c => Ytop c a₁) = Ytop.mulVec (Pi.single a₁ 1) := by
                    ext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
                  have h1 := hYtop_op (Pi.single a₁ 1)
                  have hunit : l2NormSq (Pi.single a₁ (1 : ℝ)) = 1 := by
                    unfold l2NormSq; simp [Pi.single_apply]
                  simpa [hvec, hunit] using h1)
                (fun b₁ => by simpa using hYp ℓ₀ b₁)
            have heq : r_top + kPrev ℓ₀ = kPrev' ℓ₀ := by simp [kPrev']
            rw [show (cast (by rw [show kPrev' ℓ₀ = r_top + kPrev ℓ₀ by simp [kPrev']])
                (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b)) : Matrix (Fin q) (Fin (kPrev' ℓ₀)) ℝ) =
                cast (by rw [heq]) (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b)) from rfl]
            have hce : (fun c => (cast (by rw [heq])
                (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b)) : Matrix (Fin q) (Fin (kPrev' ℓ₀)) ℝ) c a) =
                fun c => (Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b)) c (Fin.cast heq.symm a) :=
              funext fun c => cast_matrix_cols heq _ c a
            rw [hce]
            exact hcol (Fin.cast heq.symm a)
          · have heq : kPrev ℓ = kPrev' ℓ := by simp [kPrev', h]
            have hce : (fun c => (cast (by rw [show kPrev' ℓ = kPrev ℓ by simp [kPrev', h]]) (Yplus ℓ) : Matrix (Fin q) (Fin (kPrev' ℓ)) ℝ) c a) =
                fun c => Yplus ℓ c (Fin.cast heq.symm a) :=
              funext fun c => cast_matrix_cols heq (Yplus ℓ) c a
            rw [hce]
            exact hYp ℓ (Fin.cast heq.symm a)
        -- Recurse on `trim` (`s' < s`) at slot `slot + 1`!
        let eTrim : Fin s' ↪o Fin s := trim.orderEmbOfFin rfl
        have heTrim_mem : ∀ v : Fin s', eTrim v ∈ trim := fun v => Finset.orderEmbOfFin_mem trim rfl v
        let toTrim : ∀ j : Fin s, j ∈ trim → Fin s' := fun j hj => (Finset.orderIsoOfFin trim rfl).symm ⟨j, hj⟩
        have htoTrim_eq : ∀ j hj, eTrim (toTrim j hj) = j := fun j hj => by
          change ((Finset.orderIsoOfFin trim rfl) ((Finset.orderIsoOfFin trim rfl).symm ⟨j, hj⟩) : Fin s) = j
          rw [OrderIso.apply_symm_apply]
        have htoTrim_eTrim : ∀ v, toTrim (eTrim v) (heTrim_mem v) = v := fun v => by
          apply eTrim.injective; rw [htoTrim_eq]
        let Xtrim : Fin s' → Fin q → ℝ := fun v => Xrem (eTrim v)
        obtain ⟨ts_low, list_low, step_low, nStep_low, listStep_low, k_low, block_low,
          R_low, Z_low, Zprev_low, E_low,
          hlistStep_low, hlist_low, hnStep_low, hratio_low, hnStep_le_s',
          hblock_list_low, hR_list_low, hR_bd_low, hZ_lt_low, hfac_low, hZR_low, hZprevR_low, hER_low,
          hZd_low, hZfull_low, hE_low, hRb_low, hYcol_low, hdet_low⟩ :=
          ih s' hs'_lt Xtrim (fun v => hXrem (eTrim v)) (slot + 1) kPrev' Yplus' hYp'
        -- Helper projections out of `Zprev_low ℓ₀` (splits into `r_top` new coordinates and `kPrev ℓ₀` old coordinates!):
        have hkPrev'_0 : kPrev' ℓ₀ = r_top + kPrev ℓ₀ := by simp [kPrev']
        have hkPrev'_ne : ∀ ℓ, ℓ ≠ ℓ₀ → kPrev' ℓ = kPrev ℓ := fun ℓ h => by simp [kPrev', h]
        let Zprev0_top : Fin r_top → Fin s' → ℝ := fun a v =>
          Zprev_low ℓ₀ (Fin.cast hkPrev'_0.symm (Fin.castAdd (kPrev ℓ₀) a)) v
        let Zprev0_old : Fin (kPrev ℓ₀) → Fin s' → ℝ := fun b v =>
          Zprev_low ℓ₀ (Fin.cast hkPrev'_0.symm (Fin.natAdd r_top b)) v
        have hYplus'_0_split : ∀ (v : Fin s') (c : Fin q),
            ∑ b : Fin (kPrev' ℓ₀), Yplus' ℓ₀ c b * Zprev_low ℓ₀ b v =
              (∑ a : Fin r_top, Ytop c a * Zprev0_top a v) +
              (∑ b : Fin (kPrev ℓ₀), Yplus ℓ₀ c b * Zprev0_old b v) := fun v c => by
          rw [← Equiv.sum_comp (finCongr hkPrev'_0.symm), Fin.sum_univ_add]
          have hYeq : ∀ i : Fin (r_top + kPrev ℓ₀),
              Yplus' ℓ₀ c (Fin.cast hkPrev'_0.symm i) =
                Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b) i := fun i => by
            dsimp only [Yplus']; rw [dite_eq_left rfl]
            rw [cast_matrix_cols hkPrev'_0.symm _ c (Fin.cast hkPrev'_0.symm i)]
            simp
          congr 1
          · refine Finset.sum_congr rfl fun a _ => by
              simp only [finCongr_apply, hYeq, Fin.addCases_left, Zprev0_top]
          · refine Finset.sum_congr rfl fun b _ => by
              simp only [finCongr_apply, hYeq, Fin.addCases_right, Zprev0_old]
        have hYplus'_ne_eq : ∀ (ℓ : Fin L) (h : ℓ ≠ ℓ₀) (v : Fin s') (c : Fin q),
            ∑ b : Fin (kPrev' ℓ), Yplus' ℓ c b * Zprev_low ℓ b v =
              ∑ b : Fin (kPrev ℓ), Yplus ℓ c b * Zprev_low ℓ (Fin.cast (hkPrev'_ne ℓ h).symm b) v := fun ℓ h v c => by
          rw [← Equiv.sum_comp (finCongr (hkPrev'_ne ℓ h).symm)]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hYeq : Yplus' ℓ c (Fin.cast (hkPrev'_ne ℓ h).symm b) = Yplus ℓ c b := by
            dsimp only [Yplus']; rw [dite_eq_right h]
            rw [cast_matrix_cols (hkPrev'_ne ℓ h).symm (Yplus ℓ) c (Fin.cast (hkPrev'_ne ℓ h).symm b)]
            simp
          simp only [finCongr_apply, hYeq]
        -- Assemble combined objects with `totalSteps = ts_low + 1`, new top step `Fin.last ts_low` at list `ℓ₀`!
        let ts : ℕ := ts_low + 1
        let listStep : Fin ts → Fin L := Fin.lastCases ℓ₀ listStep_low
        let nStep : Fin ts → ℕ := Fin.lastCases s nStep_low
        let stepOf : Fin s → Fin ts := fun j =>
          if hj : j ∈ trim then (step_low (toTrim j hj)).castSucc else Fin.last ts_low
        let listOf : Fin s → Fin L := fun j => listStep (stepOf j)
        let kNew : Fin L → ℕ := fun ℓ => if ℓ = ℓ₀ then k_low ℓ₀ + r_top else k_low ℓ
        let blockOf : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin ts := fun ℓ =>
          if h : ℓ = ℓ₀ then
            fun idx =>
              Fin.addCases (fun a => (block_low ℓ₀ a).castSucc) (fun (_ : Fin r_top) => Fin.last ts_low)
                (Fin.cast (by subst h; simp only [kNew, ↓reduceIte]) idx)
          else
            fun idx => (block_low ℓ (Fin.cast (by simp only [kNew, ite_eq_right h]) idx)).castSucc
        let R : ∀ ℓ : Fin L, Fin s → Fin (kNew ℓ) → ℝ := fun ℓ j =>
          if h : ℓ = ℓ₀ then
            fun idx =>
              Fin.addCases
                (fun a => if hj : j ∈ trim then R_low ℓ₀ (toTrim j hj) a else 0)
                (fun a => if j ∈ keep then R_top j a else 0)
                (Fin.cast (by subst h; simp only [kNew, ↓reduceIte]) idx)
          else
            fun idx => if hj : j ∈ trim then R_low ℓ (toTrim j hj) (Fin.cast (by simp only [kNew, ite_eq_right h]) idx) else 0
        let Z : ∀ ℓ : Fin L, Fin (kNew ℓ) → Fin s → ℝ := fun ℓ =>
          if h : ℓ = ℓ₀ then
            fun idx j =>
              Fin.addCases
                (fun a => if hj : j ∈ trim then Z_low ℓ₀ a (toTrim j hj) else 0)
                (fun a => if hj : j ∈ trim then Zprev0_top a (toTrim j hj) else Zdiag_top a j)
                (Fin.cast (by subst h; simp only [kNew, ↓reduceIte]) idx)
          else
            fun idx j => if hj : j ∈ trim then Z_low ℓ (Fin.cast (by simp only [kNew, ite_eq_right h]) idx) (toTrim j hj) else 0
        let Zprev : ∀ ℓ : Fin L, Fin (kPrev ℓ) → Fin s → ℝ := fun ℓ b j =>
          if h : ℓ = ℓ₀ then
            if hj : j ∈ trim then Zprev0_old (h ▸ b) (toTrim j hj) else Zlater_top (h ▸ b) j
          else
            if hj : j ∈ trim then Zprev_low ℓ (Fin.cast (hkPrev'_ne ℓ h).symm b) (toTrim j hj) else 0
        let E : Fin q → Fin s → ℝ := fun c j =>
          if hj : j ∈ trim then E_low c (toTrim j hj) else E_top c j
        -- Verify the exact column-sum identities for `Y_new` on every list `ℓ`!
        have hY_0_left : ∀ (c : Fin q) (a : Fin (k_low ℓ₀)),
            ∑ l : Fin s, Xrem l c * R ℓ₀ l (Fin.cast (by simp [kNew]) (Fin.castAdd r_top a)) =
              ∑ v : Fin s', Xtrim v c * R_low ℓ₀ v a := fun c a => by
          have hterm : ∀ l : Fin s, R ℓ₀ l (Fin.cast (by simp [kNew]) (Fin.castAdd r_top a)) =
              if hl : l ∈ trim then R_low ℓ₀ (toTrim l hl) a else 0 := fun l => by
            dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_left]
          simp_rw [hterm]
          rw [← Finset.sum_subset (Finset.subset_univ trim) (fun l _ hl => by rw [dite_eq_right hl, mul_zero])]
          exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
            (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
            (fun l hl => ⟨toTrim l hl, Finset.mem_univ _, htoTrim_eq l hl⟩)
            (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
        have hY_0_right : ∀ (c : Fin q) (a : Fin r_top),
            ∑ l : Fin s, Xrem l c * R ℓ₀ l (Fin.cast (by simp [kNew]) (Fin.natAdd (k_low ℓ₀) a)) = Ytop c a := fun c a => by
          have hterm : ∀ l : Fin s, R ℓ₀ l (Fin.cast (by simp [kNew]) (Fin.natAdd (k_low ℓ₀) a)) =
              if l ∈ keep then R_top l a else 0 := fun l => by
            dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_right]
          simp_rw [hterm]
          rw [← Finset.sum_subset (Finset.subset_univ keep) (fun l _ hl => by rw [ite_eq_right hl, mul_zero])]
          exact Finset.sum_congr rfl fun l hl => by rw [ite_eq_left hl]
        have hY_ne_eq : ∀ (ℓ : Fin L) (h : ℓ ≠ ℓ₀) (c : Fin q) (a : Fin (k_low ℓ)),
            ∑ l : Fin s, Xrem l c * R ℓ l (Fin.cast (by simp [kNew, h]) a) =
              ∑ v : Fin s', Xtrim v c * R_low ℓ v a := fun ℓ h c a => by
          have hterm : ∀ l : Fin s, R ℓ l (Fin.cast (by simp [kNew, h]) a) =
              if hl : l ∈ trim then R_low ℓ (toTrim l hl) a else 0 := fun l => by
            dsimp only [R]; rw [dite_eq_right h]; simp
          simp_rw [hterm]
          rw [← Finset.sum_subset (Finset.subset_univ trim) (fun l _ hl => by rw [dite_eq_right hl, mul_zero])]
          exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
            (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
            (fun l hl => ⟨toTrim l hl, Finset.mem_univ _, htoTrim_eq l hl⟩)
            (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
        have hmem_trim_iff : ∀ j : Fin s, j ∈ trim ↔ j ∉ keep := fun j => by
          simp [trim]
        have hlist_trim : ∀ (j : Fin s) (hj : j ∈ trim), listOf j = list_low (toTrim j hj) := fun j hj => by
          dsimp only [listOf, stepOf, listStep]
          rw [dite_eq_left hj, Fin.lastCases_castSucc, ← hlist_low]
        have hlist_keep : ∀ j : Fin s, j ∉ trim → listOf j = ℓ₀ := fun j hj => by
          dsimp only [listOf, stepOf, listStep]
          rw [dite_eq_right hj, Fin.lastCases_last]
        -- Verify ALL 19 invariants!
        refine ⟨ts, listOf, stepOf, nStep, listStep, kNew, blockOf, R, Z, Zprev, E,
          ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- (1) `listStep t = (slot + (ts - 1 - t)) % L`!
          intro t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [listStep, Fin.lastCases_last, Fin.val_last, ts, Nat.add_sub_cancel, Nat.sub_self, add_zero, ℓ₀]
          · simp only [listStep, Fin.lastCases_castSucc, hlistStep_low t', Fin.val_castSucc, ts]
            congr 1; congr 1; omega
        · -- (2) `nStep t` and retained-card bounds!
          intro t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · have hfilt : (Finset.univ.filter fun j : Fin s => stepOf j = Fin.last ts_low) = keep := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepOf]
              split_ifs with hj
              · constructor
                · intro h; exact (Fin.castSucc_ne_last _ h).elim
                · intro h; exact ((hmem_trim_iff j).mp hj h).elim
              · exact ⟨fun _ => not_not.mp ((not_iff_not.mpr (hmem_trim_iff j)).mp hj), fun _ => rfl⟩
            simp only [nStep, Fin.lastCases_last, hfilt]
            exact ⟨hs_pos, hkeep_card_ge, hkeep_card_le⟩
          · have hcard : (Finset.univ.filter fun j : Fin s => stepOf j = t'.castSucc).card =
                (Finset.univ.filter fun v : Fin s' => step_low v = t').card := by
              refine Finset.card_bij (fun j hj => toTrim j (by
                by_contra hnt
                have h := (Finset.mem_filter.mp hj).2
                dsimp only [stepOf] at h; rw [dite_eq_right hnt] at h
                exact Fin.castSucc_ne_last t' h.symm)) ?_ ?_ ?_
              · intro j hj
                have h := (Finset.mem_filter.mp hj).2
                have hjt : j ∈ trim := by
                  by_contra hnt; dsimp only [stepOf] at h; rw [dite_eq_right hnt] at h
                  exact Fin.castSucc_ne_last t' h.symm
                dsimp only [stepOf] at h; rw [dite_eq_left hjt] at h
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_inj.mp h⟩
              · intro j₁ hj₁ j₂ hj₂ hEq
                have h1 : j₁ ∈ trim := by
                  by_contra hnt; have h := (Finset.mem_filter.mp hj₁).2
                  dsimp only [stepOf] at h; rw [dite_eq_right hnt] at h; exact Fin.castSucc_ne_last t' h.symm
                have h2 : j₂ ∈ trim := by
                  by_contra hnt; have h := (Finset.mem_filter.mp hj₂).2
                  dsimp only [stepOf] at h; rw [dite_eq_right hnt] at h; exact Fin.castSucc_ne_last t' h.symm
                have := congrArg eTrim hEq
                rwa [htoTrim_eq j₁ h1, htoTrim_eq j₂ h2] at this
              · intro v hv
                refine ⟨eTrim v, ?_, htoTrim_eTrim v⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepOf, dite_eq_left (heTrim_mem v), htoTrim_eTrim]
                exact congrArg Fin.castSucc (Finset.mem_filter.mp hv).2
            simp only [nStep, Fin.lastCases_castSucc, hcard]
            exact hnStep_low t'
        · -- (3) Ratio `nStep t ≤ (D₀ / P) * nStep (t + 1)`!
          intro t ht
          by_cases hlt : t.1 + 1 < ts_low
          · have hn1 : nStep t = nStep_low ⟨t.1, by omega⟩ := by
              have h1 : t = (⟨t.1, by omega⟩ : Fin ts_low).castSucc := Fin.ext rfl
              exact (congrArg (Fin.lastCases s nStep_low) h1).trans (Fin.lastCases_castSucc _)
            have hn2 : nStep ⟨t.1 + 1, ht⟩ = nStep_low ⟨t.1 + 1, hlt⟩ := by
              have h2 : (⟨t.1 + 1, ht⟩ : Fin ts) = (⟨t.1 + 1, hlt⟩ : Fin ts_low).castSucc := Fin.ext rfl
              exact (congrArg (Fin.lastCases s nStep_low) h2).trans (Fin.lastCases_castSucc _)
            rw [hn1, hn2]
            exact hratio_low ⟨t.1, by omega⟩ hlt
          · have hn1 : nStep t = nStep_low ⟨t.1, by omega⟩ := by
              have h1 : t = (⟨t.1, by omega⟩ : Fin ts_low).castSucc := Fin.ext rfl
              exact (congrArg (Fin.lastCases s nStep_low) h1).trans (Fin.lastCases_castSucc _)
            have hn2 : nStep ⟨t.1 + 1, ht⟩ = s := by
              have h2 : (⟨t.1 + 1, ht⟩ : Fin ts) = Fin.last ts_low := Fin.ext (by simp [ts]; omega)
              exact (congrArg (Fin.lastCases s nStep_low) h2).trans Fin.lastCases_last
            rw [hn1, hn2]
            have hs'_le : (s' : ℝ) ≤ (D₀ / P) * (s : ℝ) :=
              htrim_card.trans_eq (by dsimp only [D₀]; ring)
            exact (hnStep_le_s' ⟨t.1, by omega⟩).trans hs'_le
        · -- (4) `nStep t ≤ s`!
          intro t
          refine Fin.lastCases (by simp [nStep]) (fun t' => ?_) t
          simp only [nStep, Fin.lastCases_castSucc]
          exact (hnStep_le_s' t').trans (by exact_mod_cast hs'_lt.le)
        · -- (5) `listStep (blockOf ℓ a) = ℓ`!
          intro ℓ a
          dsimp only [blockOf]
          by_cases h : ℓ = ℓ₀
          · subst h; rw [dite_eq_left rfl]
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) (Fin.cast (by simp [kNew] : kNew ℓ₀ = k_low ℓ₀ + r_top) a)
            · simp [listStep, hblock_list_low]
            · simp [listStep]
          · rw [dite_eq_right h]; simp [listStep, hblock_list_low]
        · -- (6) `R ℓ j a = 0` if `listOf j ≠ ℓ`!
          intro ℓ j a hne
          dsimp only [R]
          by_cases h : ℓ = ℓ₀
          · subst h; rw [dite_eq_left rfl]
            generalize Fin.cast (by simp [kNew] : kNew ℓ₀ = k_low ℓ₀ + r_top) a = idx
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) idx
            · simp only [Fin.addCases_left]
              by_cases hj : j ∈ trim
              · rw [dite_eq_left hj]; rw [hlist_trim j hj] at hne; exact hR_list_low ℓ₀ (toTrim j hj) a₁ hne
              · rw [dite_eq_right hj]
            · simp only [Fin.addCases_right]
              by_cases hjk : j ∈ keep
              · exfalso; exact hne (hlist_keep j ((not_iff_not.mpr (hmem_trim_iff j)).mpr (not_not.mpr hjk)))
              · rw [ite_eq_right hjk]
          · rw [dite_eq_right h]
            by_cases hj : j ∈ trim
            · rw [dite_eq_left hj]; rw [hlist_trim j hj] at hne; exact hR_list_low ℓ (toTrim j hj) _ hne
            · rw [dite_eq_right hj]
        · -- (7) `R ℓ j a = 0` if `blockOf ℓ a ≠ stepOf j`!
          intro ℓ j a hne
          dsimp only [R, blockOf] at hne ⊢
          by_cases h : ℓ = ℓ₀
          · subst h; rw [dite_eq_left rfl] at hne ⊢
            generalize Fin.cast (by simp [kNew] : kNew ℓ₀ = k_low ℓ₀ + r_top) a = idx at hne ⊢
            revert hne
            refine Fin.addCases (fun a₁ hne => ?_) (fun a₂ hne => ?_) idx
            · simp only [Fin.addCases_left] at hne ⊢
              by_cases hj : j ∈ trim
              · rw [dite_eq_left hj]
                dsimp only [stepOf] at hne; rw [dite_eq_left hj] at hne
                exact hR_bd_low ℓ₀ (toTrim j hj) a₁ fun heq => hne (congrArg Fin.castSucc heq)
              · rw [dite_eq_right hj]
            · simp only [Fin.addCases_right] at hne ⊢
              by_cases hjk : j ∈ keep
              · exfalso; dsimp only [stepOf] at hne
                rw [dite_eq_right ((not_iff_not.mpr (hmem_trim_iff j)).mpr (not_not.mpr hjk))] at hne
                exact hne rfl
              · rw [ite_eq_right hjk]
          · rw [dite_eq_right h] at hne ⊢
            by_cases hj : j ∈ trim
            · rw [dite_eq_left hj]
              dsimp only [stepOf] at hne; rw [dite_eq_left hj] at hne
              exact hR_bd_low ℓ (toTrim j hj) _ fun heq => hne (congrArg Fin.castSucc heq)
            · rw [dite_eq_right hj]
        · -- (8) `Z ℓ a j = 0` if `listOf j = ℓ` and `blockOf ℓ a < stepOf j`!
          intro ℓ a j hlist hlt
          dsimp only [Z, blockOf] at hlt ⊢
          by_cases h : ℓ = ℓ₀
          · subst h; rw [dite_eq_left rfl] at hlt ⊢
            generalize Fin.cast (by simp [kNew] : kNew ℓ₀ = k_low ℓ₀ + r_top) a = idx at hlt ⊢
            revert hlt
            refine Fin.addCases (fun a₁ hlt => ?_) (fun a₂ hlt => ?_) idx
            · simp only [Fin.addCases_left] at hlt ⊢
              by_cases hj : j ∈ trim
              · rw [dite_eq_left hj]
                dsimp only [stepOf] at hlt; rw [dite_eq_left hj] at hlt
                rw [hlist_trim j hj] at hlist
                exact hZ_lt_low ℓ₀ a₁ (toTrim j hj) hlist hlt
              · rw [dite_eq_right hj]
            · simp only [Fin.addCases_right, Fin.val_last] at hlt
              exfalso; have := (stepOf j).2; dsimp only [ts] at this; omega
          · rw [dite_eq_right h] at hlt ⊢
            by_cases hj : j ∈ trim
            · rw [dite_eq_left hj]
              dsimp only [stepOf] at hlt; rw [dite_eq_left hj] at hlt
              rw [hlist_trim j hj] at hlist
              exact hZ_lt_low ℓ _ (toTrim j hj) hlist hlt
            · rw [dite_eq_right hj]
        · -- (9) Exact factorization `X = Y Z + Yplus Zprev + E`!
          intro j c
          dsimp only
          by_cases hj : j ∈ trim
          · have hℓ_eq : listOf j = list_low (toTrim j hj) := hlist_trim j hj
            have hlow := hfac_low (toTrim j hj) c
            dsimp only at hlow
            rw [show Xtrim (toTrim j hj) c = Xrem j c by simp [Xtrim, htoTrim_eq j hj]] at hlow
            by_cases h0 : listOf j = ℓ₀
            · rw [h0] at hℓ_eq ⊢
              rw [← hℓ_eq] at hlow
              have hsumZ : ∑ a : Fin (kNew ℓ₀), (∑ l : Fin s, Xrem l c * R ℓ₀ l a) * Z ℓ₀ a j =
                  (∑ a : Fin (k_low ℓ₀), (∑ v : Fin s', Xtrim v c * R_low ℓ₀ v a) * Z_low ℓ₀ a (toTrim j hj)) +
                  (∑ a : Fin r_top, Ytop c a * Zprev0_top a (toTrim j hj)) := by
                have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
                rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                congr 1
                · refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [finCongr_apply]
                  rw [hY_0_left c a]
                  congr 1; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [finCongr_apply]
                  rw [hY_0_right c a]
                  congr 1; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hj]
              have hsumZp : ∑ b : Fin (kPrev ℓ₀), Yplus ℓ₀ c b * Zprev ℓ₀ b j =
                  ∑ b : Fin (kPrev ℓ₀), Yplus ℓ₀ c b * Zprev0_old b (toTrim j hj) :=
                Finset.sum_congr rfl fun b _ => by dsimp only [Zprev]; rw [dite_eq_left rfl, dite_eq_left hj]
              have hE_eq : E c j = E_low c (toTrim j hj) := by dsimp only [E]; rw [dite_eq_left hj]
              rw [hsumZ, hsumZp, hE_eq, add_assoc]
              rw [hYplus'_0_split (toTrim j hj) c] at hlow
              linarith
            · set ℓ := listOf j
              rw [← hℓ_eq] at hlow
              have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
              have hsumZ : ∑ a : Fin (kNew ℓ), (∑ l : Fin s, Xrem l c * R ℓ l a) * Z ℓ a j =
                  ∑ a : Fin (k_low ℓ), (∑ v : Fin s', Xtrim v c * R_low ℓ v a) * Z_low ℓ a (toTrim j hj) := by
                rw [← Equiv.sum_comp (finCongr hk_eq.symm)]
                refine Finset.sum_congr rfl fun a _ => ?_
                simp only [finCongr_apply]
                rw [hY_ne_eq ℓ h0 c a]
                congr 1; dsimp only [Z]; rw [dite_eq_right h0, dite_eq_left hj]; simp
              have hsumZp : ∑ b : Fin (kPrev ℓ), Yplus ℓ c b * Zprev ℓ b j =
                  ∑ b : Fin (kPrev' ℓ), Yplus' ℓ c b * Zprev_low ℓ b (toTrim j hj) := by
                rw [hYplus'_ne_eq ℓ h0 (toTrim j hj) c]
                refine Finset.sum_congr rfl fun b _ => by dsimp only [Zprev]; rw [dite_eq_right h0, dite_eq_left hj]
              have hE_eq : E c j = E_low c (toTrim j hj) := by dsimp only [E]; rw [dite_eq_left hj]
              rw [hsumZ, hsumZp, hE_eq]; exact hlow
          · -- `j ∈ keep`: `listOf j = ℓ₀`!
            have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_trim_iff j)).mp hj)
            have hℓ_eq : listOf j = ℓ₀ := hlist_keep j hj
            rw [hℓ_eq]
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have hsumZ : ∑ a : Fin (kNew ℓ₀), (∑ l : Fin s, Xrem l c * R ℓ₀ l a) * Z ℓ₀ a j =
                ∑ a : Fin r_top, Ytop c a * Zdiag_top a j := by
              rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
              have h0 : ∑ a : Fin (k_low ℓ₀),
                  (∑ l : Fin s, Xrem l c * R ℓ₀ l (finCongr hk_eq.symm (Fin.castAdd r_top a))) *
                    Z ℓ₀ (finCongr hk_eq.symm (Fin.castAdd r_top a)) j = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  have hz0 : Z ℓ₀ (finCongr hk_eq.symm (Fin.castAdd r_top a)) j = 0 := by
                    dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                  rw [hz0, mul_zero]
              rw [h0, zero_add]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [finCongr_apply]
              rw [hY_0_right c a]
              congr 1; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hj]
            have hsumZp : ∑ b : Fin (kPrev ℓ₀), Yplus ℓ₀ c b * Zprev ℓ₀ b j =
                ∑ b : Fin (kPrev ℓ₀), Yplus ℓ₀ c b * Zlater_top b j :=
              Finset.sum_congr rfl fun b _ => by dsimp only [Zprev]; rw [dite_eq_left rfl, dite_eq_right hj]
            have hE_eq : E c j = E_top c j := by dsimp only [E]; rw [dite_eq_right hj]
            rw [hsumZ, hsumZp, hE_eq]
            exact hfac_top j hjk c
        · -- (10) `Z R = I` on every list `ℓ`!
          intro ℓ a b
          by_cases h0 : ℓ = ℓ₀
          · subst h0
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have ha' : a = Fin.cast hk_eq.symm (Fin.cast hk_eq a) := by simp
            have hb' : b = Fin.cast hk_eq.symm (Fin.cast hk_eq b) := by simp
            rw [ha', hb']
            generalize Fin.cast hk_eq a = ia; generalize Fin.cast hk_eq b = ib
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) ia <;>
            refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) ib
            · have hterm : ∀ j : Fin s,
                  Z ℓ₀ (Fin.cast hk_eq.symm (Fin.castAdd r_top a₁)) j *
                    R ℓ₀ j (Fin.cast hk_eq.symm (Fin.castAdd r_top b₁)) =
                  if hj : j ∈ trim then Z_low ℓ₀ a₁ (toTrim j hj) * R_low ℓ₀ (toTrim j hj) b₁ else 0 := fun j => by
                dsimp only [Z, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_left]
                split_ifs <;> ring
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
              have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then Z_low ℓ₀ a₁ (toTrim j hj) * R_low ℓ₀ (toTrim j hj) b₁ else 0) =
                  ∑ v : Fin s', Z_low ℓ₀ a₁ v * R_low ℓ₀ v b₁ :=
                (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              rw [hbij, hZR_low ℓ₀ a₁ b₁]
              by_cases hab : a₁ = b₁
              · subst hab; simp
              · have hne : Fin.cast hk_eq.symm (Fin.castAdd r_top a₁) ≠ Fin.cast hk_eq.symm (Fin.castAdd r_top b₁) := by
                  intro h; exact hab (Fin.ext (by have := congrArg Fin.val h; simpa using this))
                rw [ite_eq_right hab, ite_eq_right hne]
            · have hne : Fin.cast hk_eq.symm (Fin.castAdd r_top a₁) ≠ Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) b₂) := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [ite_eq_right hne]
              refine Finset.sum_eq_zero fun j _ => ?_
              dsimp only [Z, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_left, Fin.addCases_right]
              by_cases hj : j ∈ trim
              · have hnk : j ∉ keep := (hmem_trim_iff j).mp hj
                simp [hj, hnk]
              · simp [hj]
            · have hne : Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂) ≠ Fin.cast hk_eq.symm (Fin.castAdd r_top b₁) := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [ite_eq_right hne]
              have hterm : ∀ j : Fin s,
                  Z ℓ₀ (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂)) j *
                    R ℓ₀ j (Fin.cast hk_eq.symm (Fin.castAdd r_top b₁)) =
                  if hj : j ∈ trim then Zprev0_top a₂ (toTrim j hj) * R_low ℓ₀ (toTrim j hj) b₁ else 0 := fun j => by
                dsimp only [Z, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_left, Fin.addCases_right]
                split_ifs <;> ring
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
              have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then Zprev0_top a₂ (toTrim j hj) * R_low ℓ₀ (toTrim j hj) b₁ else 0) =
                  ∑ v : Fin s', Zprev0_top a₂ v * R_low ℓ₀ v b₁ :=
                (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              rw [hbij]
              exact hZprevR_low ℓ₀ (Fin.cast hkPrev'_0.symm (Fin.castAdd (kPrev ℓ₀) a₂)) b₁
            · have hterm : ∀ j : Fin s,
                  Z ℓ₀ (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂)) j *
                    R ℓ₀ j (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) b₂)) =
                  if j ∈ keep then Zdiag_top a₂ j * R_top j b₂ else 0 := fun j => by
                dsimp only [Z, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_right]
                by_cases hjk : j ∈ keep
                · have hnt : j ∉ trim := fun h => (hmem_trim_iff j).mp h hjk
                  simp [hjk, hnt]
                · simp [hjk]
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [ite_eq_right hj])]
              have hsum : ∑ j ∈ keep, (if j ∈ keep then Zdiag_top a₂ j * R_top j b₂ else 0) =
                  ∑ j ∈ keep, Zdiag_top a₂ j * R_top j b₂ := Finset.sum_congr rfl fun j hj => ite_eq_left hj
              rw [hsum, hZR_top a₂ b₂]
              by_cases hab : a₂ = b₂
              · subst hab; simp
              · have hne : Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂) ≠ Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) b₂) := by
                  intro h; exact hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                rw [ite_eq_right hab, ite_eq_right hne]
          · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
            have hterm : ∀ j : Fin s, Z ℓ a j * R ℓ j b =
                if hj : j ∈ trim then Z_low ℓ (Fin.cast hk_eq a) (toTrim j hj) *
                  R_low ℓ (toTrim j hj) (Fin.cast hk_eq b) else 0 := fun j => by
              dsimp only [Z, R]; rw [dite_eq_right h0, dite_eq_right h0]; split_ifs <;> ring
            simp_rw [hterm]
            rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
            have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then
                  Z_low ℓ (Fin.cast hk_eq a) (toTrim j hj) * R_low ℓ (toTrim j hj) (Fin.cast hk_eq b) else 0) =
                ∑ v : Fin s', Z_low ℓ (Fin.cast hk_eq a) v * R_low ℓ v (Fin.cast hk_eq b) :=
              (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
            rw [hbij, hZR_low ℓ (Fin.cast hk_eq a) (Fin.cast hk_eq b)]
            have hiff : Fin.cast hk_eq a = Fin.cast hk_eq b ↔ a = b :=
              ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
            by_cases hab : a = b
            · rw [ite_eq_left (hiff.mpr hab), ite_eq_left hab]
            · rw [ite_eq_right (mt hiff.mp hab), ite_eq_right hab]
        · -- (11) `Zprev R = 0`!
          intro ℓ b a
          by_cases h0 : ℓ = ℓ₀
          · subst h0
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have ha' : a = Fin.cast hk_eq.symm (Fin.cast hk_eq a) := by simp
            rw [ha']; generalize Fin.cast hk_eq a = ia
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) ia
            · have hterm : ∀ j : Fin s, Zprev ℓ₀ b j * R ℓ₀ j (Fin.cast hk_eq.symm (Fin.castAdd r_top a₁)) =
                  if hj : j ∈ trim then Zprev0_old b (toTrim j hj) * R_low ℓ₀ (toTrim j hj) a₁ else 0 := fun j => by
                dsimp only [Zprev, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_left]
                split_ifs <;> ring
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
              have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then Zprev0_old b (toTrim j hj) * R_low ℓ₀ (toTrim j hj) a₁ else 0) =
                  ∑ v : Fin s', Zprev0_old b v * R_low ℓ₀ v a₁ :=
                (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              rw [hbij]; exact hZprevR_low ℓ₀ (Fin.cast hkPrev'_0.symm (Fin.natAdd r_top b)) a₁
            · have hterm : ∀ j : Fin s, Zprev ℓ₀ b j * R ℓ₀ j (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂)) =
                  if j ∈ keep then Zlater_top b j * R_top j a₂ else 0 := fun j => by
                dsimp only [Zprev, R]; rw [dite_eq_left rfl, dite_eq_left rfl]; simp [Fin.addCases_right]
                by_cases hjk : j ∈ keep
                · have hnt : j ∉ trim := fun h => (hmem_trim_iff j).mp h hjk
                  simp [hjk, hnt]
                · simp [hjk]
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [ite_eq_right hj])]
              exact (Finset.sum_congr rfl fun j hj => ite_eq_left hj).trans (hZlat_R_top b a₂)
          · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
            have hterm : ∀ j : Fin s, Zprev ℓ b j * R ℓ j a =
                if hj : j ∈ trim then Zprev_low ℓ (Fin.cast (hkPrev'_ne ℓ h0).symm b) (toTrim j hj) *
                  R_low ℓ (toTrim j hj) (Fin.cast hk_eq a) else 0 := fun j => by
              dsimp only [Zprev, R]; rw [dite_eq_right h0, dite_eq_right h0]; split_ifs <;> ring
            simp_rw [hterm]
            rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
            have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then
                  Zprev_low ℓ (Fin.cast (hkPrev'_ne ℓ h0).symm b) (toTrim j hj) *
                    R_low ℓ (toTrim j hj) (Fin.cast hk_eq a) else 0) =
                ∑ v : Fin s', Zprev_low ℓ (Fin.cast (hkPrev'_ne ℓ h0).symm b) v *
                  R_low ℓ v (Fin.cast hk_eq a) :=
              (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
            rw [hbij]; exact hZprevR_low ℓ _ _
        · -- (12) `E R = 0`!
          intro ℓ c a
          by_cases h0 : ℓ = ℓ₀
          · subst h0
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have ha' : a = Fin.cast hk_eq.symm (Fin.cast hk_eq a) := by simp
            rw [ha']; generalize Fin.cast hk_eq a = ia
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) ia
            · have hterm : ∀ j : Fin s, E c j * R ℓ₀ j (Fin.cast hk_eq.symm (Fin.castAdd r_top a₁)) =
                  if hj : j ∈ trim then E_low c (toTrim j hj) * R_low ℓ₀ (toTrim j hj) a₁ else 0 := fun j => by
                dsimp only [E, R]; rw [dite_eq_left rfl]; simp [Fin.addCases_left]; split_ifs <;> ring
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
              have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then E_low c (toTrim j hj) * R_low ℓ₀ (toTrim j hj) a₁ else 0) =
                  ∑ v : Fin s', E_low c v * R_low ℓ₀ v a₁ :=
                (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              rw [hbij]; exact hER_low ℓ₀ c a₁
            · have hterm : ∀ j : Fin s, E c j * R ℓ₀ j (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂)) =
                  if j ∈ keep then E_top c j * R_top j a₂ else 0 := fun j => by
                dsimp only [E, R]; rw [dite_eq_left rfl]; simp [Fin.addCases_right]
                by_cases hjk : j ∈ keep
                · have hnt : j ∉ trim := fun h => (hmem_trim_iff j).mp h hjk
                  simp [hjk, hnt]
                · simp [hjk]
              simp_rw [hterm]
              rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [ite_eq_right hj])]
              exact (Finset.sum_congr rfl fun j hj => ite_eq_left hj).trans (hER_top c a₂)
          · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
            have hterm : ∀ j : Fin s, E c j * R ℓ j a =
                if hj : j ∈ trim then E_low c (toTrim j hj) * R_low ℓ (toTrim j hj) (Fin.cast hk_eq a) else 0 := fun j => by
              dsimp only [E, R]; rw [dite_eq_right h0]; split_ifs <;> ring
            simp_rw [hterm]
            rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj])]
            have hbij : ∑ j ∈ trim, (if hj : j ∈ trim then
                  E_low c (toTrim j hj) * R_low ℓ (toTrim j hj) (Fin.cast hk_eq a) else 0) =
                ∑ v : Fin s', E_low c v * R_low ℓ v (Fin.cast hk_eq a) :=
              (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
            rw [hbij]; exact hER_low ℓ c (Fin.cast hk_eq a)
        · -- (13) `Z_diag_norm`!
          intro j; dsimp only
          by_cases hj : j ∈ trim
          · have hℓ := hlist_trim j hj
            have hlow := hZd_low (toTrim j hj); dsimp only at hlow
            by_cases h0 : listOf j = ℓ₀
            · rw [h0] at hℓ ⊢; rw [← hℓ] at hlow
              have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
              have hrew : (∑ a ∈ Finset.univ.filter (fun a : Fin (kNew ℓ₀) => blockOf ℓ₀ a = stepOf j), (Z ℓ₀ a j) ^ 2) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin (k_low ℓ₀) => block_low ℓ₀ a = step_low (toTrim j hj)),
                    (Z_low ℓ₀ a (toTrim j hj)) ^ 2 := by
                refine (Finset.sum_bij (fun (a : Fin (k_low ℓ₀)) _ => Fin.cast hk_eq.symm (Fin.castAdd r_top a))
                  (fun a ha => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                    dsimp only [blockOf, stepOf]; rw [dite_eq_left rfl, dite_eq_left hj]; simp [Fin.addCases_left, ha])
                  (fun a₁ _ a₂ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
                  (fun idx hidx => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
                    have hidx' : idx = Fin.cast hk_eq.symm (Fin.cast hk_eq idx) := by simp
                    rw [hidx'] at hidx
                    rcases Fin.addCases (motive := fun x => blockOf ℓ₀ (Fin.cast hk_eq.symm x) = stepOf j →
                        ∃ a ∈ Finset.univ.filter (fun a : Fin (k_low ℓ₀) => block_low ℓ₀ a = step_low (toTrim j hj)),
                          Fin.cast hk_eq.symm (Fin.castAdd r_top a) = Fin.cast hk_eq.symm x)
                      (fun a₁ h1 => ⟨a₁, by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        dsimp only [blockOf, stepOf] at h1; rw [dite_eq_left rfl, dite_eq_left hj] at h1
                        simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left] at h1
                        exact Fin.castSucc_inj.mp h1, rfl⟩)
                      (fun a₂ h2 => by
                        exfalso; dsimp only [blockOf, stepOf] at h2; rw [dite_eq_left rfl, dite_eq_left hj] at h2
                        simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right] at h2
                        exact Fin.castSucc_ne_last _ h2.symm)
                      (Fin.cast hk_eq idx) hidx with ⟨a₁, ha₁, heq⟩
                    exact ⟨a₁, ha₁, heq.trans hidx'.symm⟩)
                  (fun a _ => by
                    congr 1; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj])).symm
              rw [hrew]; exact hlow
            · set ℓ := listOf j; rw [← hℓ] at hlow
              have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
              have hrew : (∑ a ∈ Finset.univ.filter (fun a : Fin (kNew ℓ) => blockOf ℓ a = stepOf j), (Z ℓ a j) ^ 2) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin (k_low ℓ) => block_low ℓ a = step_low (toTrim j hj)),
                    (Z_low ℓ a (toTrim j hj)) ^ 2 := by
                refine (Finset.sum_bij (fun (a : Fin (k_low ℓ)) _ => Fin.cast hk_eq.symm a)
                  (fun a ha => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                    dsimp only [blockOf, stepOf]; rw [dite_eq_right h0, dite_eq_left hj]; simp [ha])
                  (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun idx hidx => ⟨Fin.cast hk_eq idx, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
                    dsimp only [blockOf, stepOf] at hidx; rw [dite_eq_right h0, dite_eq_left hj] at hidx
                    exact Fin.castSucc_inj.mp hidx, by simp⟩)
                  (fun a _ => by congr 1; dsimp only [Z]; rw [dite_eq_right h0, dite_eq_left hj]; simp)).symm
              rw [hrew]; exact hlow
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_trim_iff j)).mp hj)
            rw [hlist_keep j hj]
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have hrew : (∑ a ∈ Finset.univ.filter (fun a : Fin (kNew ℓ₀) => blockOf ℓ₀ a = stepOf j), (Z ℓ₀ a j) ^ 2) =
                l2NormSq (fun a => Zdiag_top a j) := by
              unfold l2NormSq
              refine (Finset.sum_bij (fun (a : Fin r_top) _ => Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a))
                (fun a _ => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  dsimp only [blockOf, stepOf]; rw [dite_eq_left rfl, dite_eq_right hj]; simp [Fin.addCases_right])
                (fun a₁ _ a₂ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                (fun idx hidx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
                  have hidx' : idx = Fin.cast hk_eq.symm (Fin.cast hk_eq idx) := by simp
                  rw [hidx'] at hidx
                  rcases Fin.addCases (motive := fun x => blockOf ℓ₀ (Fin.cast hk_eq.symm x) = stepOf j →
                      ∃ a ∈ (Finset.univ : Finset (Fin r_top)),
                        Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a) = Fin.cast hk_eq.symm x)
                    (fun a₁ h1 => by
                      exfalso; dsimp only [blockOf, stepOf] at h1; rw [dite_eq_left rfl, dite_eq_right hj] at h1
                      simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left] at h1
                      exact Fin.castSucc_ne_last _ h1)
                    (fun a₂ _ => ⟨a₂, Finset.mem_univ _, rfl⟩)
                    (Fin.cast hk_eq idx) hidx with ⟨a₂, ha₂, heq⟩
                  exact ⟨a₂, ha₂, heq.trans hidx'.symm⟩)
                (fun a _ => by congr 1; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hj])).symm
            rw [hrew]; exact hZdiag_norm j hjk
        · -- (14) `l2NormSq Z + l2NormSq Zprev ≤ 16 T^2 q`!
          intro j; dsimp only
          by_cases hj : j ∈ trim
          · have hℓ := hlist_trim j hj
            have hlow := hZfull_low (toTrim j hj); dsimp only at hlow
            by_cases h0 : listOf j = ℓ₀
            · rw [h0] at hℓ ⊢; rw [← hℓ] at hlow
              have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
              have hZ_split : l2NormSq (fun a => Z ℓ₀ a j) =
                  l2NormSq (fun a => Z_low ℓ₀ a (toTrim j hj)) + l2NormSq (fun a => Zprev0_top a (toTrim j hj)) := by
                unfold l2NormSq
                rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                congr 1
                · refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1; simp only [finCongr_apply]; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1; simp only [finCongr_apply]; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hj]
              have hZp_split : l2NormSq (fun b => Zprev_low ℓ₀ b (toTrim j hj)) =
                  l2NormSq (fun a => Zprev0_top a (toTrim j hj)) + l2NormSq (fun b => Zprev ℓ₀ b j) := by
                unfold l2NormSq
                rw [← Equiv.sum_comp (finCongr hkPrev'_0.symm), Fin.sum_univ_add]
                congr 1
                · refine Finset.sum_congr rfl fun b _ => ?_
                  congr 1; dsimp only [Zprev, Zprev0_old]; rw [dite_eq_left rfl, dite_eq_left hj]; rfl
              linarith
            · set ℓ := listOf j; rw [← hℓ] at hlow
              have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
              have hZ_eq : l2NormSq (fun a => Z ℓ a j) = l2NormSq (fun a => Z_low ℓ a (toTrim j hj)) := by
                unfold l2NormSq; rw [← Equiv.sum_comp (finCongr hk_eq.symm)]
                refine Finset.sum_congr rfl fun a _ => ?_
                congr 1; simp only [finCongr_apply]; dsimp only [Z]; rw [dite_eq_right h0, dite_eq_left hj]; simp
              have hZp_eq : l2NormSq (fun b => Zprev ℓ b j) = l2NormSq (fun b => Zprev_low ℓ b (toTrim j hj)) := by
                unfold l2NormSq; rw [← Equiv.sum_comp (finCongr (hkPrev'_ne ℓ h0))]
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 1; simp only [finCongr_apply]; dsimp only [Zprev]; rw [dite_eq_right h0, dite_eq_left hj]; simp
              rw [hZ_eq, hZp_eq]; exact hlow
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_trim_iff j)).mp hj)
            rw [hlist_keep j hj]
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have hZ_eq : l2NormSq (fun a => Z ℓ₀ a j) = l2NormSq (fun a => Zdiag_top a j) := by
              unfold l2NormSq; rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
              have h0 : ∑ a : Fin (k_low ℓ₀), (Z ℓ₀ (finCongr hk_eq.symm (Fin.castAdd r_top a)) j) ^ 2 = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  have hz : Z ℓ₀ (finCongr hk_eq.symm (Fin.castAdd r_top a)) j = 0 := by
                    dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                  rw [hz, zero_pow (by norm_num)]
              rw [h0, zero_add]
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1; simp only [finCongr_apply]; dsimp only [Z]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hj]
            have hZp_eq : l2NormSq (fun b => Zprev ℓ₀ b j) = l2NormSq (fun b => Zlater_top b j) := by
              unfold l2NormSq; refine Finset.sum_congr rfl fun b _ => ?_
              congr 1; dsimp only [Zprev]; rw [dite_eq_left rfl, dite_eq_right hj]
            have h1 : l2NormSq (fun a => Zdiag_top a j) ≤ 4 * (q : ℝ) := hZdiag_norm j hjk
            have h2 : l2NormSq (fun b => Zlater_top b j) ≤ 4 * T ^ 2 * (q : ℝ) := by
              have hle := hZlatE_norm j hjk
              have hE_nn : 0 ≤ l2NormSq (fun i => E_top i j) / ε ^ 2 := div_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
              have hdiv : l2NormSq (fun b => Zlater_top b j) / T ^ 2 ≤ 4 * (q : ℝ) := by linarith
              have := (div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2)).mp hdiv
              linarith
            rw [hZ_eq, hZp_eq]
            have hT2 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
            nlinarith
        · -- (15) `E_norm ≤ 4 q ε^2`!
          intro j
          by_cases hj : j ∈ trim
          · have hE_eq : (fun c => E c j) = fun c => E_low c (toTrim j hj) := funext fun c => by
              dsimp only [E]; rw [dite_eq_left hj]
            rw [hE_eq]; exact hE_low (toTrim j hj)
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_trim_iff j)).mp hj)
            have hE_eq : (fun c => E c j) = fun c => E_top c j := funext fun c => by
              dsimp only [E]; rw [dite_eq_right hj]
            rw [hE_eq]
            have hle := hZlatE_norm j hjk
            have hZ_nn : 0 ≤ l2NormSq (fun b => Zlater_top b j) / T ^ 2 := div_nonneg (l2NormSq_nonneg _) (sq_nonneg _)
            have hdiv : l2NormSq (fun i => E_top i j) / ε ^ 2 ≤ 4 * (q : ℝ) := by linarith
            exact (div_le_iff₀ (sq_pos_of_pos hε0)).mp hdiv
        · -- (16) `R_b` (`ℓ_1`, `ℓ_∞`, `ℓ_2`)!
          intro ℓ t
          refine Fin.lastCases (fun u hu => ?_) (fun t' u hu => ?_) t
          · -- `t = Fin.last ts_low`: only `ℓ = ℓ₀` has blocks at `Fin.last ts_low`!
            by_cases h0 : ℓ = ℓ₀
            · subst h0
              have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
              let u_top : Fin r_top → ℝ := fun a => u (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a))
              have hu_left : ∀ a : Fin (k_low ℓ₀), u (Fin.cast hk_eq.symm (Fin.castAdd r_top a)) = 0 := fun a => by
                apply hu; dsimp only [blockOf]; rw [dite_eq_left rfl]
                simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
                exact Fin.castSucc_ne_last _
              have hu_norm : l2NormSq u = l2NormSq u_top := by
                unfold l2NormSq; rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                have h0' : ∑ a : Fin (k_low ℓ₀), (u (finCongr hk_eq.symm (Fin.castAdd r_top a))) ^ 2 = 0 :=
                  Finset.sum_eq_zero fun a _ => by simp [hu_left a]
                rw [h0', zero_add]; rfl
              have hRu : ∀ j : Fin s, ∑ a : Fin (kNew ℓ₀), R ℓ₀ j a * u a =
                  if j ∈ keep then ∑ a : Fin r_top, R_top j a * u_top a else 0 := fun j => by
                rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                have h0' : ∑ a : Fin (k_low ℓ₀), R ℓ₀ j (finCongr hk_eq.symm (Fin.castAdd r_top a)) *
                    u (finCongr hk_eq.symm (Fin.castAdd r_top a)) = 0 :=
                  Finset.sum_eq_zero fun a _ => by simp [hu_left a]
                rw [h0', zero_add]
                by_cases hjk : j ∈ keep
                · rw [ite_eq_left hjk]; refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1; simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hjk]
                · rw [ite_eq_right hjk]; refine Finset.sum_eq_zero fun a _ => ?_
                  have hr0 : R ℓ₀ j (finCongr hk_eq.symm (Fin.natAdd (k_low ℓ₀) a)) = 0 := by
                    simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_right, hjk]
                  rw [hr0, zero_mul]
              obtain ⟨hb1, hb2, hb3⟩ := hRtop_b u_top
              have hρ_le : min (1 : ℝ) (P / (s : ℝ)) ≤ P / (s : ℝ) := min_le_right _ _
              simp only [nStep, Fin.lastCases_last, hRu]
              refine ⟨?_, fun j => ?_, ?_⟩
              · rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [ite_eq_right hj, abs_zero])]
                have h1 : ∑ j ∈ keep, |if j ∈ keep then ∑ a, R_top j a * u_top a else 0| =
                    ∑ j ∈ keep, |∑ a, R_top j a * u_top a| := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
                rw [h1]; simpa [l2Norm, hu_norm] using hb1
              · by_cases hjk : j ∈ keep
                · rw [ite_eq_left hjk]
                  refine (hb2 j hjk).trans ?_
                  rw [show l2Norm u_top = l2Norm u by simp [l2Norm, hu_norm]]
                  have h1 : 2 * Real.sqrt (q : ℝ) * min 1 (P / (s : ℝ)) * l2Norm u ≤
                      2 * Real.sqrt (q : ℝ) * (P / (s : ℝ)) * l2Norm u :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le (by positivity)) (l2Norm_nonneg u)
                  linarith [show 2 * Real.sqrt (q : ℝ) * (P / (s : ℝ)) * l2Norm u =
                    2 * Real.sqrt (q : ℝ) * P / (s : ℝ) * l2Norm u by ring]
                · rw [ite_eq_right hjk, abs_zero]; exact mul_nonneg (by positivity) (l2Norm_nonneg u)
              · rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [ite_eq_right hj, zero_pow (by norm_num)])]
                have h1 : ∑ j ∈ keep, (if j ∈ keep then ∑ a, R_top j a * u_top a else 0) ^ 2 =
                    ∑ j ∈ keep, (∑ a, R_top j a * u_top a) ^ 2 := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
                rw [h1, hu_norm]
                exact hb3.trans (mul_le_mul_of_nonneg_right hρ_le (l2NormSq_nonneg u_top))
            · have hu0 : ∀ a, u a = 0 := fun a => by
                apply hu; dsimp only [blockOf]; rw [dite_eq_right h0]; exact Fin.castSucc_ne_last _
              simp_rw [hu0, mul_zero, Finset.sum_const_zero, abs_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
              exact ⟨l2Norm_nonneg _, fun _ => mul_nonneg (by positivity) (l2Norm_nonneg _),
                mul_nonneg (by positivity) (l2NormSq_nonneg _)⟩
          · -- `t = t'.castSucc`: supported on `k_low ℓ` (`R_low`)!
            have hcase_low : ∀ (u_low : Fin (k_low ℓ) → ℝ),
                (∀ a, block_low ℓ a ≠ t' → u_low a = 0) →
                l2NormSq u = l2NormSq u_low →
                (∀ j : Fin s, ∑ a : Fin (kNew ℓ), R ℓ j a * u a =
                  if hj : j ∈ trim then ∑ a : Fin (k_low ℓ), R_low ℓ (toTrim j hj) a * u_low a else 0) →
                (∑ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a|) ≤ l2Norm u ∧
                (∀ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| ≤
                  (2 * Real.sqrt (q : ℝ) * P / (nStep t'.castSucc : ℝ)) * l2Norm u) ∧
                (∑ j : Fin s, (∑ a : Fin (kNew ℓ), R ℓ j a * u a) ^ 2) ≤
                  (P / (nStep t'.castSucc : ℝ)) * l2NormSq u := by
              intro u_low hu_low hu_norm hRu
              obtain ⟨hb1, hb2, hb3⟩ := hRb_low ℓ t' u_low hu_low
              simp only [nStep, Fin.lastCases_castSucc]
              have hsum_abs : ∑ j : Fin s, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| =
                  ∑ v : Fin s', |∑ a : Fin (k_low ℓ), R_low ℓ v a * u_low a| := by
                simp_rw [hRu]
                rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj, abs_zero])]
                exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              have hsum_sq : ∑ j : Fin s, (∑ a : Fin (kNew ℓ), R ℓ j a * u a) ^ 2 =
                  ∑ v : Fin s', (∑ a : Fin (k_low ℓ), R_low ℓ v a * u_low a) ^ 2 := by
                simp_rw [hRu]
                rw [← Finset.sum_subset (Finset.subset_univ trim) (fun j _ hj => by rw [dite_eq_right hj, zero_pow (by norm_num)])]
                exact (Finset.sum_bij (fun (v : Fin s') _ => eTrim v)
                  (fun v _ => heTrim_mem v) (fun v₁ _ v₂ _ h => eTrim.injective h)
                  (fun j hj => ⟨toTrim j hj, Finset.mem_univ _, htoTrim_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heTrim_mem v), htoTrim_eTrim])).symm
              rw [hsum_abs, hsum_sq, show l2Norm u = l2Norm u_low by simp [l2Norm, hu_norm], hu_norm]
              refine ⟨hb1, fun j => ?_, hb3⟩
              rw [hRu j]
              split_ifs with hj
              · exact hb2 (toTrim j hj)
              · rw [abs_zero]; exact mul_nonneg (by positivity) (l2Norm_nonneg u_low)
            by_cases h0 : ℓ = ℓ₀
            · subst h0
              have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
              let u_low : Fin (k_low ℓ₀) → ℝ := fun a => u (Fin.cast hk_eq.symm (Fin.castAdd r_top a))
              have hu_right : ∀ a : Fin r_top, u (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a)) = 0 := fun a => by
                apply hu; dsimp only [blockOf]; rw [dite_eq_left rfl]
                simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
                exact (Fin.castSucc_ne_last _).symm
              refine hcase_low u_low (fun a ha => by
                apply hu; dsimp only [blockOf]; rw [dite_eq_left rfl]
                simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
                exact fun h => ha (Fin.castSucc_inj.mp h)) ?_ (fun j => ?_)
              · unfold l2NormSq; rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                have h0' : ∑ a : Fin r_top, (u (finCongr hk_eq.symm (Fin.natAdd (k_low ℓ₀) a))) ^ 2 = 0 :=
                  Finset.sum_eq_zero fun a _ => by simp [hu_right a]
                rw [h0', add_zero]; rfl
              · rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
                have h0' : ∑ a : Fin r_top, R ℓ₀ j (finCongr hk_eq.symm (Fin.natAdd (k_low ℓ₀) a)) *
                    u (finCongr hk_eq.symm (Fin.natAdd (k_low ℓ₀) a)) = 0 :=
                  Finset.sum_eq_zero fun a _ => by simp [hu_right a]
                rw [h0', add_zero]
                split_ifs with hj
                · refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1; simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                · refine Finset.sum_eq_zero fun a _ => ?_
                  have hr0 : R ℓ₀ j (finCongr hk_eq.symm (Fin.castAdd r_top a)) = 0 := by
                    simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_left rfl]; simp [Fin.addCases_left, hj]
                  rw [hr0, zero_mul]
            · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
              let u_low : Fin (k_low ℓ) → ℝ := fun a => u (Fin.cast hk_eq.symm a)
              refine hcase_low u_low (fun a ha => by
                apply hu; dsimp only [blockOf]; rw [dite_eq_right h0]
                simp only [Fin.cast_cast, Fin.cast_eq_self]
                exact fun h => ha (Fin.castSucc_inj.mp h)) ?_ (fun j => ?_)
              · unfold l2NormSq; rw [← Equiv.sum_comp (finCongr hk_eq.symm)]; rfl
              · rw [← Equiv.sum_comp (finCongr hk_eq.symm)]
                split_ifs with hj
                · refine Finset.sum_congr rfl fun a _ => ?_
                  congr 1; simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_right h0, dite_eq_left hj]; simp
                · refine Finset.sum_eq_zero fun a _ => ?_
                  have hr0 : R ℓ j (finCongr hk_eq.symm a) = 0 := by
                    simp only [finCongr_apply]; dsimp only [R]; rw [dite_eq_right h0, dite_eq_right hj]
                  rw [hr0, zero_mul]
        · -- (17) Column norms of `Ynew` ≤ `q`!
          intro ℓ a
          by_cases h0 : ℓ = ℓ₀
          · subst h0
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            have ha' : a = Fin.cast hk_eq.symm (Fin.cast hk_eq a) := by simp
            rw [ha']; generalize Fin.cast hk_eq a = ia
            refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) ia
            · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R ℓ₀ l (Fin.cast hk_eq.symm (Fin.castAdd r_top a₁))) =
                  fun c => ∑ v : Fin s', Xtrim v c * R_low ℓ₀ v a₁ := funext fun c => hY_0_left c a₁
              rw [hcol]; exact hYcol_low ℓ₀ a₁
            · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R ℓ₀ l (Fin.cast hk_eq.symm (Fin.natAdd (k_low ℓ₀) a₂))) =
                  Ytop.mulVec (Pi.single a₂ 1) := by
                ext c; rw [hY_0_right c a₂]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              rw [hcol]
              have hunit : l2NormSq (Pi.single a₂ (1 : ℝ)) = 1 := by unfold l2NormSq; simp [Pi.single_apply]
              simpa [hunit] using hYtop_op (Pi.single a₂ 1)
          · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
            have ha' : a = Fin.cast hk_eq.symm (Fin.cast hk_eq a) := by simp
            rw [ha']
            have hcol : (fun c => ∑ l : Fin s, Xrem l c * R ℓ l (Fin.cast hk_eq.symm (Fin.cast hk_eq a))) =
                fun c => ∑ v : Fin s', Xtrim v c * R_low ℓ v (Fin.cast hk_eq a) := funext fun c => hY_ne_eq ℓ h0 c _
            rw [hcol]; exact hYcol_low ℓ _
        · -- (18) Determinant growth on EVERY list `ℓ`!
          intro ℓ; dsimp only
          by_cases h0 : ℓ = ℓ₀
          · subst h0
            have hk_eq : kNew ℓ₀ = k_low ℓ₀ + r_top := by simp [kNew]
            let Ylow : Matrix (Fin q) (Fin (k_low ℓ₀)) ℝ := Matrix.of fun c a => ∑ v : Fin s', Xtrim v c * R_low ℓ₀ v a
            have hYY_split : (Matrix.of fun c (a : Fin (kNew ℓ₀)) => ∑ l : Fin s, Xrem l c * R ℓ₀ l a) *
                (Matrix.of fun c (a : Fin (kNew ℓ₀)) => ∑ l : Fin s, Xrem l c * R ℓ₀ l a)ᵀ =
                Ylow * Ylowᵀ + Ytop * Ytopᵀ := by
              ext c₁ c₂
              simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Ylow]
              rw [← Equiv.sum_comp (finCongr hk_eq.symm), Fin.sum_univ_add]
              congr 1
              · refine Finset.sum_congr rfl fun a _ => by simp only [finCongr_apply, hY_0_left]
              · refine Finset.sum_congr rfl fun a _ => by simp only [finCongr_apply, hY_0_right]
            have hYp_split : Yplus' ℓ₀ * (Yplus' ℓ₀)ᵀ = Ytop * Ytopᵀ + Yplus ℓ₀ * (Yplus ℓ₀)ᵀ := by
              ext c₁ c₂
              simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply]
              rw [← Equiv.sum_comp (finCongr hkPrev'_0.symm), Fin.sum_univ_add]
              have hYeq : ∀ c i, Yplus' ℓ₀ c (Fin.cast hkPrev'_0.symm i) =
                  Fin.addCases (fun a => Ytop c a) (fun b => Yplus ℓ₀ c b) i := fun c i => by
                dsimp only [Yplus']; rw [dite_eq_left rfl]
                rw [cast_matrix_cols hkPrev'_0.symm _ c (Fin.cast hkPrev'_0.symm i)]
                simp
              congr 1
              · refine Finset.sum_congr rfl fun a _ => by simp only [finCongr_apply, hYeq, Fin.addCases_left]
              · refine Finset.sum_congr rfl fun b _ => by simp only [finCongr_apply, hYeq, Fin.addCases_right]
            have hdet_l := hdet_low ℓ₀; dsimp only at hdet_l
            rw [hYp_split, smul_add] at hdet_l
            have hcomm : (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ) +
                (T ^ 2) • (Ylow * Ylowᵀ + Ytop * Ytopᵀ) =
                (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ)) +
                (T ^ 2) • (Ylow * Ylowᵀ) := by rw [smul_add]; abel
            have hB1 : (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) +
                ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ)) =
                (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ) +
                (T ^ 2) • (Ytop * Ytopᵀ) := by abel
            rw [hYY_split, hk_eq, pow_add, hcomm]
            have hmul := mul_le_mul_of_nonneg_left hdet_top (by positivity : (0 : ℝ) ≤ (1 + T ^ 2) ^ k_low ℓ₀)
            rw [← hB1] at hmul
            exact (by nlinarith : (1 + T ^ 2) ^ k_low ℓ₀ * (1 + T ^ 2) ^ r_top *
                ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ)).det ≤
                (1 + T ^ 2) ^ k_low ℓ₀ *
                ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus ℓ₀ * (Yplus ℓ₀)ᵀ))).det).trans hdet_l
          · have hk_eq : kNew ℓ = k_low ℓ := by simp [kNew, h0]
            have hYY_eq : (Matrix.of fun c (a : Fin (kNew ℓ)) => ∑ l : Fin s, Xrem l c * R ℓ l a) *
                (Matrix.of fun c (a : Fin (kNew ℓ)) => ∑ l : Fin s, Xrem l c * R ℓ l a)ᵀ =
                (Matrix.of fun c (a : Fin (k_low ℓ)) => ∑ v : Fin s', Xtrim v c * R_low ℓ v a) *
                (Matrix.of fun c (a : Fin (k_low ℓ)) => ∑ v : Fin s', Xtrim v c * R_low ℓ v a)ᵀ := by
              ext c₁ c₂
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
              rw [← Equiv.sum_comp (finCongr hk_eq.symm)]
              exact Finset.sum_congr rfl fun a _ => by simp only [finCongr_apply, hY_ne_eq ℓ h0]
            have hYp_eq : Yplus' ℓ * (Yplus' ℓ)ᵀ = Yplus ℓ * (Yplus ℓ)ᵀ := by
              ext c₁ c₂
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
              rw [← Equiv.sum_comp (finCongr (hkPrev'_ne ℓ h0).symm)]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hYeq : ∀ c, Yplus' ℓ c (Fin.cast (hkPrev'_ne ℓ h0).symm b) = Yplus ℓ c b := fun c => by
                dsimp only [Yplus']; rw [dite_eq_right h0]
                rw [cast_matrix_cols (hkPrev'_ne ℓ h0).symm (Yplus ℓ) c (Fin.cast (hkPrev'_ne ℓ h0).symm b)]
                simp
              simp only [finCongr_apply, hYeq]
            have hdet_l := hdet_low ℓ; dsimp only at hdet_l
            rw [hYY_eq, hk_eq, ← hYp_eq]; exact hdet_l
  exact hrec

/-- **Cyclic `L`-List Extraction with Within-List Zero-Rank Coalescing (Section 8.2)**:
partitions `n` columns `X : Fin n → Fin q → ℝ` (`l2NormSq (X j) ≤ q`) into `L ≥ 1` lists
(indexed by `ℓ : Fin L`) via cyclic `extract_one_group` calls from largest to smallest (each step
using ALL remaining columns and `Y_+` of its own list ONLY), followed by coalescing consecutive
zero-rank groups within each list!
Every pair of groups `(ℓ₁, i₁)` and `(ℓ₂, i₂)` with `globStep ℓ₁ i₁ < globStep ℓ₂ i₂` satisfies
`nPre ℓ₁ i₁ ≤ (D₀ / P) ^ (globStep ℓ₂ i₂ - globStep ℓ₁ i₁) * nPre ℓ₂ i₂`, and within the same list
`globStep` increases by at least `L` at each step! -/
theorem lem_extract_cyclic {q n L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (X : Fin n → Fin q → ℝ) (hX : ∀ j : Fin n, l2NormSq (X j) ≤ (q : ℝ)) :
    let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
    ∃ (listOf : Fin n → Fin L)
      (nList : Fin L → ℕ)
      (colOf : ∀ ℓ : Fin L, Fin (nList ℓ) ↪ Fin n)
      (data : ∀ ℓ : Fin L, CyclicListExtraction q (nList ℓ) ε T P (fun j => X (colOf ℓ j))),
      -- Exact partition of `Fin n` across the `L` lists:
      (∀ (ℓ : Fin L) (j : Fin (nList ℓ)), listOf (colOf ℓ j) = ℓ) ∧
      (∀ j : Fin n, ∃ t : Fin (nList (listOf j)), colOf (listOf j) t = j) ∧
      -- Within-list `globStep` increases by at least `L` (modulo `L` congruence + strict monotonicity):
      (∀ (ℓ : Fin L) (i : Fin (data ℓ).m) (hi : i.1 + 1 < (data ℓ).m),
        (data ℓ).globStep i + L ≤ (data ℓ).globStep ⟨i.1 + 1, hi⟩) ∧
      -- Cross-list geometric size separation via `globStep` (all groups across all lists have distinct steps):
      (∀ (ℓ₁ ℓ₂ : Fin L) (i₁ : Fin (data ℓ₁).m) (i₂ : Fin (data ℓ₂).m),
        (data ℓ₁).globStep i₁ < (data ℓ₂).globStep i₂ →
          ((data ℓ₁).nPre i₁ : ℝ) ≤
            (D₀ / P) ^ ((data ℓ₂).globStep i₂ - (data ℓ₁).globStep i₁) * ((data ℓ₂).nPre i₂ : ℝ)) ∧
      (∀ (ℓ₁ ℓ₂ : Fin L) (i₁ : Fin (data ℓ₁).m) (i₂ : Fin (data ℓ₂).m),
        (data ℓ₁).globStep i₁ = (data ℓ₂).globStep i₂ → ℓ₁ = ℓ₂) := by
  classical
  intro D₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD₀_pos : 0 < D₀ := Real.log_pos (by
    have : 0 < (q : ℝ) / ε ^ 2 := by positivity
    linarith)
  have hP_pos : 0 < P := by linarith
  have hratio_le : D₀ / P ≤ 1 / 4 := by
    rw [div_le_iff₀ hP_pos]; linarith
  -- Apply `lem_extract_cyclic_rec` at top level (`kPrev = 0`, `slot = 0`), then coalesce zero-rank runs within each list!
  let Y0 : ∀ _ℓ : Fin L, Matrix (Fin q) (Fin 0) ℝ := fun _ => Matrix.of fun _ a => a.elim0
  obtain ⟨totalSteps, listOf, stepOf, nStep, listStep, kNew, blockOf, R, Z, Zprev, E,
    hlistStep, hlistOf, hnStep, hratio, _, hblock_list, hR_list, hR_bd, hZ_lt, hfac, hZR, _, hER,
    hZd, hZfull, hE, hRb, hYcol, hdet⟩ :=
    lem_extract_cyclic_rec hq hL hε0 hε1 hT hP n X hX 0 (fun _ => 0) Y0 (fun _ a => a.elim0)
  -- Helper: geometric step bound across any `t₁ < t₂ : Fin totalSteps`!
  have hstep_geom : ∀ t₁ t₂ : Fin totalSteps, t₁.1 ≤ t₂.1 →
      (nStep t₁ : ℝ) ≤ (D₀ / P) ^ (t₂.1 - t₁.1) * (nStep t₂ : ℝ) := by
    intro t₁ t₂ hle
    obtain ⟨d_gap, hd_gap⟩ := Nat.exists_eq_add_of_le hle
    induction d_gap generalizing t₂ with
    | zero =>
      have heq : t₁ = t₂ := Fin.ext (by omega)
      subst heq; simp
    | succ d' ih =>
      have hlt : t₁.1 + d' < totalSteps := by have := t₂.2; omega
      let tm : Fin totalSteps := ⟨t₁.1 + d', hlt⟩
      have h1 := ih tm (by dsimp only [tm]; omega) (by dsimp only [tm])
      have h2 := hratio tm (by dsimp only [tm]; omega)
      have htm_succ : (⟨tm.1 + 1, by dsimp only [tm]; omega⟩ : Fin totalSteps) = t₂ :=
        Fin.ext (by dsimp only [tm]; omega)
      rw [htm_succ] at h2
      have hdiff : t₂.1 - t₁.1 = d' + 1 := by omega
      have hdiff_m : tm.1 - t₁.1 = d' := by dsimp only [tm]; omega
      rw [hdiff, pow_succ]
      rw [hdiff_m] at h1
      calc (nStep t₁ : ℝ) ≤ (D₀ / P) ^ d' * (nStep tm : ℝ) := h1
        _ ≤ (D₀ / P) ^ d' * ((D₀ / P) * (nStep t₂ : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (D₀ / P) ^ d' * (D₀ / P) * (nStep t₂ : ℝ) := by ring
  -- Build per-list embeddings `colOf ℓ` and coalesced `CyclicListExtraction` for each `ℓ : Fin L`!
  let Slist : Fin L → Finset (Fin n) := fun ℓ => Finset.univ.filter fun j => listOf j = ℓ
  let nList : Fin L → ℕ := fun ℓ => (Slist ℓ).card
  let colOf : ∀ ℓ : Fin L, Fin (nList ℓ) ↪ Fin n := fun ℓ => ((Slist ℓ).orderEmbOfFin rfl).toEmbedding
  have hcol_list : ∀ (ℓ : Fin L) (j : Fin (nList ℓ)), listOf (colOf ℓ j) = ℓ := fun ℓ j =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (Slist ℓ) rfl j)).2
  have hcol_surj : ∀ j : Fin n, ∃ t : Fin (nList (listOf j)), colOf (listOf j) t = j := fun j => by
    have hj : j ∈ Slist (listOf j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
    refine ⟨(Finset.orderIsoOfFin (Slist (listOf j)) rfl).symm ⟨j, hj⟩, ?_⟩
    change ((Finset.orderIsoOfFin (Slist (listOf j)) rfl)
      ((Finset.orderIsoOfFin (Slist (listOf j)) rfl).symm ⟨j, hj⟩) : Fin n) = j
    rw [OrderIso.apply_symm_apply]
  -- Construct coalesced `CyclicListExtraction` for each `ℓ : Fin L`!
  have hdata_ex : ∀ ℓ : Fin L, ∃ data : CyclicListExtraction q (nList ℓ) ε T P (fun j => X (colOf ℓ j)),
      (∀ i : Fin data.m, ∃ t : Fin totalSteps, listStep t = ℓ ∧ data.globStep i = t.1 ∧ data.nPre i = nStep t) := by
    intro ℓ
    let stepsL : Finset (Fin totalSteps) := Finset.univ.filter fun t => listStep t = ℓ
    let m_raw : ℕ := stepsL.card
    let stepEmb : Fin m_raw ↪o Fin totalSteps := stepsL.orderEmbOfFin rfl
    let toStepL : ∀ t : Fin totalSteps, listStep t = ℓ → Fin m_raw := fun t ht =>
      (Finset.orderIsoOfFin stepsL rfl).symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    have hstepEmb_to : ∀ t ht, stepEmb (toStepL t ht) = t := fun t ht => by
      change ((Finset.orderIsoOfFin stepsL rfl) ((Finset.orderIsoOfFin stepsL rfl).symm ⟨t, _⟩) : Fin totalSteps) = t
      rw [OrderIso.apply_symm_apply]
    have hto_stepEmb : ∀ i : Fin m_raw, toStepL (stepEmb i)
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem stepsL rfl i)).2 = i := fun i =>
      stepEmb.injective (hstepEmb_to (stepEmb i) (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem stepsL rfl i)).2)
    let r_raw : Fin m_raw → ℕ := fun i => (Finset.univ.filter fun a : Fin (kNew ℓ) => blockOf ℓ a = stepEmb i).card
    obtain ⟨m', rep, mergeTo, hm'_le, hpos_rep, hrep_self, _, hle_rep, hzero_nonrep, _, hmono_pos, _⟩ :=
      coalesce_zero_runs r_raw (fun _ => (0 : Fin 1))
    let rawGrpOf : Fin (nList ℓ) → Fin m_raw := fun j =>
      toStepL (stepOf (colOf ℓ j)) ((hlistOf _).symm.trans (hcol_list ℓ j))
    let groupOf : Fin (nList ℓ) → Fin m' := fun j => mergeTo (rawGrpOf j)
    let rawBlockOf : Fin (kNew ℓ) → Fin m_raw := fun a => toStepL (blockOf ℓ a) (hblock_list ℓ a)
    let blockOf' : Fin (kNew ℓ) → Fin m' := fun a => mergeTo (rawBlockOf a)
    have hrawBlock_pos : ∀ a : Fin (kNew ℓ), 0 < r_raw (rawBlockOf a) := fun a =>
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        by dsimp only [rawBlockOf]; exact (hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)).symm⟩⟩
    have hrep_block : ∀ a : Fin (kNew ℓ), rep (blockOf' a) = rawBlockOf a := fun a => by
      obtain ⟨i', hi'1, hi'2⟩ := hpos_rep (rawBlockOf a) (hrawBlock_pos a)
      dsimp only [blockOf']; rw [hi'2, hi'1]
    have hr_raw_eq : ∀ i' : Fin m',
        (Finset.univ.filter fun a : Fin (kNew ℓ) => blockOf' a = i').card = r_raw (rep i') := fun i' => by
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [← h, hrep_block a]; dsimp only [rawBlockOf]; exact (hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)).symm
      · intro h
        have hrb : rawBlockOf a = rep i' := by
          apply stepEmb.injective; dsimp only [rawBlockOf]; exact (hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)).trans h
        dsimp only [blockOf']; rw [hrb, hrep_self]
    have hraw_card_eq : ∀ i : Fin m_raw,
        (Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i).card =
        (Finset.univ.filter fun j : Fin n => stepOf j = stepEmb i).card := by
      intro i
      refine Finset.card_bij (fun j _ => colOf ℓ j) ?_ (fun _ _ _ _ h => (colOf ℓ).injective h) ?_
      · intro j hj
        have h : rawGrpOf j = i := (Finset.mem_filter.mp hj).2
        have hstep : stepOf (colOf ℓ j) = stepEmb i := by
          rw [← h]
          exact (hstepEmb_to (stepOf (colOf ℓ j)) ((hlistOf _).symm.trans (hcol_list ℓ j))).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩
      · intro j hj
        have hstep : stepOf j = stepEmb i := (Finset.mem_filter.mp hj).2
        have hjℓ : listOf j = ℓ := by
          rw [hlistOf j, hstep]
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem stepsL rfl i)).2
        obtain ⟨t, ht⟩ := hcol_surj j
        have ht' : colOf ℓ (Fin.cast (by rw [hjℓ]) t) = j := by cases hjℓ; exact ht
        refine ⟨Fin.cast (by rw [hjℓ]) t, ?_, ht'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawGrpOf, ht']
        exact stepEmb.injective ((hstepEmb_to (stepOf j) ((hlistOf j).symm.trans hjℓ)).trans hstep)
    -- Bounds on coalesced group cardinality `nStep (stepEmb (rep i')) / 2 ≤ grpCard i' ≤ 2 * nStep (stepEmb (rep i'))`!
    have hcard_bounds : ∀ i' : Fin m',
        (nStep (stepEmb (rep i')) : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i').card : ℝ) ∧
        ((Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i').card : ℝ) ≤ 2 * (nStep (stepEmb (rep i')) : ℝ) := fun i' => by
      let S_i' : Finset (Fin m_raw) := Finset.univ.filter fun i => mergeTo i = i'
      have hrep_in : rep i' ∈ S_i' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_self i'⟩
      have hcard_sum : (Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i').card =
          ∑ i ∈ S_i', (Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i).card := by
        have hpart : (Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i') =
            S_i'.biUnion fun i => Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_i', groupOf]
          exact ⟨fun h => ⟨rawGrpOf j, h, rfl⟩, fun ⟨i, hi, hj⟩ => hj ▸ hi⟩
        rw [hpart, Finset.card_biUnion]
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      constructor
      · have hle_single : (Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = rep i').card ≤
            (Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i').card := by
          rw [hcard_sum]
          exact Finset.single_le_sum (f := fun i => (Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i).card)
            (fun _ _ => Nat.zero_le _) hrep_in
        have h1 := (hnStep (stepEmb (rep i'))).2.1
        rw [← hraw_card_eq (rep i')] at h1
        have h2 : (nStep (stepEmb (rep i')) : ℝ) / 2 ≤ (1 - D₀ / P) * (nStep (stepEmb (rep i')) : ℝ) := by
          have : (0 : ℝ) ≤ (nStep (stepEmb (rep i')) : ℝ) := Nat.cast_nonneg _
          nlinarith
        exact (h2.trans h1).trans (by exact_mod_cast hle_single)
      · rw [hcard_sum, Nat.cast_sum]
        have hbound_each : ∀ i ∈ S_i',
            ((Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i).card : ℝ) ≤
              (1 / 4 : ℝ) ^ ((stepEmb (rep i')).1 - (stepEmb i).1) * (nStep (stepEmb (rep i')) : ℝ) := fun i hi => by
          have hmi : mergeTo i = i' := (Finset.mem_filter.mp hi).2
          have hle_i : i ≤ rep i' := hmi ▸ hle_rep i
          have hle_step : (stepEmb i).1 ≤ (stepEmb (rep i')).1 := stepEmb.monotone hle_i
          have h1 := (hnStep (stepEmb i)).2.2
          rw [← hraw_card_eq i] at h1
          have h2 := hstep_geom (stepEmb i) (stepEmb (rep i')) hle_step
          have hpow : (D₀ / P) ^ ((stepEmb (rep i')).1 - (stepEmb i).1) ≤ (1 / 4 : ℝ) ^ ((stepEmb (rep i')).1 - (stepEmb i).1) :=
            pow_le_pow_left₀ (by positivity) hratio_le _
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)))
        have hsum_geom : ∑ i ∈ S_i', (1 / 4 : ℝ) ^ ((stepEmb (rep i')).1 - (stepEmb i).1) ≤ 2 := by
          let M := (stepEmb (rep i')).1
          have hinj : Set.InjOn (fun i : Fin m_raw => M - (stepEmb i).1) (S_i' : Set (Fin m_raw)) := by
            intro i₁ hi₁ i₂ hi₂ hEq
            have h1 : (stepEmb i₁).1 ≤ M := stepEmb.monotone ((Finset.mem_filter.mp hi₁).2 ▸ hle_rep i₁)
            have h2 : (stepEmb i₂).1 ≤ M := stepEmb.monotone ((Finset.mem_filter.mp hi₂).2 ▸ hle_rep i₂)
            exact stepEmb.injective (Fin.ext (by dsimp only [M] at h1 h2 hEq; omega))
          have hrew : ∑ i ∈ S_i', (1 / 4 : ℝ) ^ (M - (stepEmb i).1) =
              ∑ k ∈ S_i'.image (fun i => M - (stepEmb i).1), (1 / 4 : ℝ) ^ k :=
            (Finset.sum_image fun a ha b hb h => hinj ha hb h).symm
          rw [hrew]
          have hsub : S_i'.image (fun i => M - (stepEmb i).1) ⊆ Finset.range (M + 1) := fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
            exact Finset.mem_range.mpr (by omega)
          have hle_rng := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 / 4 : ℝ) ^ k)
            hsub (fun _ _ _ => by positivity)
          have hgeom : ∑ k ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ k ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 4 : ℝ) ^ (M + 1) := by positivity
            linarith [show ((1 / 4 : ℝ) ^ (M + 1) - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (M + 1)) by ring]
          exact hle_rng.trans hgeom
        calc ∑ i ∈ S_i', ((Finset.univ.filter fun j : Fin (nList ℓ) => rawGrpOf j = i).card : ℝ)
            ≤ ∑ i ∈ S_i', (1 / 4 : ℝ) ^ ((stepEmb (rep i')).1 - (stepEmb i).1) * (nStep (stepEmb (rep i')) : ℝ) :=
              Finset.sum_le_sum hbound_each
          _ = (∑ i ∈ S_i', (1 / 4 : ℝ) ^ ((stepEmb (rep i')).1 - (stepEmb i).1)) * (nStep (stepEmb (rep i')) : ℝ) :=
              (Finset.sum_mul ..).symm
          _ ≤ 2 * (nStep (stepEmb (rep i')) : ℝ) := mul_le_mul_of_nonneg_right hsum_geom (Nat.cast_nonneg _)
    -- Helper relating sums over `Fin n` against `R ℓ` with sums over `Fin (nList ℓ)`!
    have hsum_R_list : ∀ (f : Fin n → ℝ) (a : Fin (kNew ℓ)),
        ∑ j : Fin n, f j * R ℓ j a = ∑ j : Fin (nList ℓ), f (colOf ℓ j) * R ℓ (colOf ℓ j) a := fun f a => by
      rw [← Finset.sum_subset (Finset.subset_univ (Slist ℓ)) (fun j _ hj => by
        have hne : listOf j ≠ ℓ := by simpa [Slist] using hj
        rw [hR_list ℓ j a hne, mul_zero])]
      exact (Finset.sum_bij (fun (j : Fin (nList ℓ)) _ => colOf ℓ j)
        (fun j _ => Finset.orderEmbOfFin_mem (Slist ℓ) rfl j)
        (fun j₁ _ j₂ _ h => (colOf ℓ).injective h)
        (fun j hj => by
          have hjℓ : listOf j = ℓ := (Finset.mem_filter.mp hj).2
          obtain ⟨t, ht⟩ := hcol_surj j
          exact ⟨Fin.cast (by rw [hjℓ]) t, Finset.mem_univ _, by cases hjℓ; exact ht⟩)
        (fun _ _ => rfl)).symm
    have hsum_abs_R : ∀ (u : Fin (kNew ℓ) → ℝ),
        ∑ j : Fin (nList ℓ), |∑ a : Fin (kNew ℓ), R ℓ (colOf ℓ j) a * u a| =
        ∑ j : Fin n, |∑ a : Fin (kNew ℓ), R ℓ j a * u a| := fun u => by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Slist ℓ)) (fun j _ hj => by
        have hne : listOf j ≠ ℓ := by simpa [Slist] using hj
        have h0 : ∑ a : Fin (kNew ℓ), R ℓ j a * u a = 0 := Finset.sum_eq_zero fun a _ => by rw [hR_list ℓ j a hne, zero_mul]
        rw [h0, abs_zero])]
      exact (Finset.sum_bij (fun (j : Fin (nList ℓ)) _ => colOf ℓ j)
        (fun j _ => Finset.orderEmbOfFin_mem (Slist ℓ) rfl j)
        (fun j₁ _ j₂ _ h => (colOf ℓ).injective h)
        (fun j hj => by
          have hjℓ : listOf j = ℓ := (Finset.mem_filter.mp hj).2
          obtain ⟨t, ht⟩ := hcol_surj j
          exact ⟨Fin.cast (by rw [hjℓ]) t, Finset.mem_univ _, by cases hjℓ; exact ht⟩)
        (fun _ _ => rfl)).symm
    have hsum_sq_R : ∀ (u : Fin (kNew ℓ) → ℝ),
        ∑ j : Fin (nList ℓ), (∑ a : Fin (kNew ℓ), R ℓ (colOf ℓ j) a * u a) ^ 2 =
        ∑ j : Fin n, (∑ a : Fin (kNew ℓ), R ℓ j a * u a) ^ 2 := fun u => by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Slist ℓ)) (fun j _ hj => by
        have hne : listOf j ≠ ℓ := by simpa [Slist] using hj
        have h0 : ∑ a : Fin (kNew ℓ), R ℓ j a * u a = 0 := Finset.sum_eq_zero fun a _ => by rw [hR_list ℓ j a hne, zero_mul]
        rw [h0, zero_pow (by norm_num)])]
      exact (Finset.sum_bij (fun (j : Fin (nList ℓ)) _ => colOf ℓ j)
        (fun j _ => Finset.orderEmbOfFin_mem (Slist ℓ) rfl j)
        (fun j₁ _ j₂ _ h => (colOf ℓ).injective h)
        (fun j hj => by
          have hjℓ : listOf j = ℓ := (Finset.mem_filter.mp hj).2
          obtain ⟨t, ht⟩ := hcol_surj j
          exact ⟨Fin.cast (by rw [hjℓ]) t, Finset.mem_univ _, by cases hjℓ; exact ht⟩)
        (fun _ _ => rfl)).symm
    -- Package `CyclicListExtraction`!
    let Ymat : Matrix (Fin q) (Fin (kNew ℓ)) ℝ := Matrix.of fun c a => ∑ l : Fin n, X l c * R ℓ l a
    have hY0_zero : Y0 ℓ * (Y0 ℓ)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hB0_det : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Y0 ℓ * (Y0 ℓ)ᵀ)).det = (ε ^ 2) ^ q := by
      rw [hY0_zero, smul_zero, add_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hdet' : (1 + T ^ 2) ^ (kNew ℓ) * (ε ^ 2) ^ q ≤
        ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Ymat * Ymatᵀ)).det := by
      rw [← hB0_det]; simpa [Ymat, hY0_zero] using hdet ℓ
    have hk_eq_sum : kNew ℓ = ∑ i' : Fin m', r_raw (rep i') := by
      have h := Finset.card_eq_sum_card_fiberwise (f := blockOf') (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, hr_raw_eq] using h
    have hpos_le_k : (Finset.univ.filter fun i : Fin m_raw => 0 < r_raw i).card ≤ kNew ℓ := by
      have h1 : (Finset.univ.filter fun i : Fin m_raw => 0 < r_raw i).card ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m_raw => 0 < r_raw i), r_raw i := by
        calc (Finset.univ.filter fun i : Fin m_raw => 0 < r_raw i).card
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin m_raw => 0 < r_raw i), 1 := by simp
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m_raw => 0 < r_raw i), r_raw i :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m_raw => 0 < r_raw i), r_raw i ≤ ∑ i : Fin m_raw, r_raw i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h3 : ∑ i : Fin m_raw, r_raw i = kNew ℓ := by
        have h := Finset.card_eq_sum_card_fiberwise (f := rawBlockOf) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
        have hcard_i : ∀ i : Fin m_raw, (Finset.univ.filter fun a : Fin (kNew ℓ) => rawBlockOf a = i).card = r_raw i := fun i => by
          congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawBlockOf]
          exact ⟨fun h => by rw [← h]; exact (hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)).symm,
            fun h => by apply stepEmb.injective; exact (hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)).trans h⟩
        simpa only [Finset.card_univ, Fintype.card_fin, hcard_i] using h.symm
      omega
    refine ⟨{
      m := m'
      groupOf := groupOf
      grpCard := fun i' => (Finset.univ.filter fun j => groupOf j = i').card
      grpCard_eq := fun _ => rfl
      grpCard_pos := fun i' => by
        have h1 := (hcard_bounds i').1
        have h2 : (1 : ℝ) ≤ (nStep (stepEmb (rep i')) : ℝ) := by exact_mod_cast (hnStep (stepEmb (rep i'))).1
        have hpos : (0 : ℝ) < ((Finset.univ.filter fun j : Fin (nList ℓ) => groupOf j = i').card : ℝ) := by linarith
        exact_mod_cast hpos
      nPre := fun i' => nStep (stepEmb (rep i'))
      nPre_pos := fun i' => (hnStep (stepEmb (rep i'))).1
      nPre_card_bounds := hcard_bounds
      globStep := fun i' => (stepEmb (rep i')).1
      globStep_strict := fun i₁ i₂ hlt => stepEmb.strictMono (rep.strictMono hlt)
      r := fun i' => r_raw (rep i')
      k := kNew ℓ
      k_eq := hk_eq_sum
      m_le := by omega
      blockOf := blockOf'
      blockCard := hr_raw_eq
      R := fun j a => R ℓ (colOf ℓ j) a
      Z := fun a j => Z ℓ a (colOf ℓ j)
      E := fun c j => E c (colOf ℓ j)
      R_block_diag := fun j a hne => by
        apply hR_bd ℓ (colOf ℓ j) a
        intro hEq; apply hne
        dsimp only [blockOf', groupOf, rawBlockOf, rawGrpOf]
        congr 1; apply stepEmb.injective
        rw [hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a),
            hstepEmb_to (stepOf (colOf ℓ j)) ((hlistOf (colOf ℓ j)).symm.trans (hcol_list ℓ j)), hEq]
      Z_lower_tri := fun a j hlt => by
        apply hZ_lt ℓ a (colOf ℓ j) (hcol_list ℓ j)
        have h1 : (rawBlockOf a).1 < (rawGrpOf j).1 := (hmono_pos (rawBlockOf a) (rawGrpOf j) (hrawBlock_pos a)).mpr hlt
        have h2 := stepEmb.strictMono (show rawBlockOf a < rawGrpOf j from h1)
        exact Fin.lt_def.mp (by simpa only [rawBlockOf, rawGrpOf, hstepEmb_to] using h2)
      factor := fun j c => by
        have h := hfac (colOf ℓ j) c
        dsimp only at h
        rw [hcol_list ℓ j] at h
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
        rw [h]; congr 1
        refine Finset.sum_congr rfl fun a _ => by rw [hsum_R_list (fun l => X l c) a]
      ZR_id := fun a b => by rw [← hsum_R_list (fun j => Z ℓ a j) b]; exact hZR ℓ a b
      ER_zero := fun c a => by rw [← hsum_R_list (fun j => E c j) a]; exact hER ℓ c a
      Z_diag_norm := fun j => by
        have h := hZd (colOf ℓ j); dsimp only at h; rw [hcol_list ℓ j] at h
        have hsub : (Finset.univ.filter fun a : Fin (kNew ℓ) => blockOf' a = groupOf j) ⊆
            (Finset.univ.filter fun a : Fin (kNew ℓ) => blockOf ℓ a = stepOf (colOf ℓ j)) := by
          intro a ha
          have h1 : blockOf' a = groupOf j := (Finset.mem_filter.mp ha).2
          have h2 : rawBlockOf a = rep (groupOf j) := by rw [← hrep_block a, h1]
          have h3 : rep (mergeTo (rawGrpOf j)) = rawGrpOf j := by
            by_contra hne
            have h0 := (hzero_nonrep (rawGrpOf j) hne).2
            have hpos := hrawBlock_pos a
            rw [← h2] at h0; omega
          have h4 : rawBlockOf a = rawGrpOf j := h2.trans h3
          have h5 : blockOf ℓ a = stepOf (colOf ℓ j) := by
            have := congrArg stepEmb h4; simpa only [rawBlockOf, rawGrpOf, hstepEmb_to] using this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h5⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans h
      Z_full_norm := fun j => by
        have h := hZfull (colOf ℓ j); dsimp only at h; rw [hcol_list ℓ j] at h
        have h0 : l2NormSq (fun b : Fin 0 => Zprev ℓ b (colOf ℓ j)) = 0 := by unfold l2NormSq; simp
        linarith
      E_norm := fun j => hE (colOf ℓ j)
      R_l1 := fun i' u hu => by
        rw [hsum_abs_R u]
        exact (hRb ℓ (stepEmb (rep i')) u fun a ha => hu a fun h => by
          apply ha; rw [← hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)]
          exact congrArg stepEmb (show rawBlockOf a = rep i' by rw [← hrep_block a, h])).1
      R_linf := fun i' u hu j =>
        (hRb ℓ (stepEmb (rep i')) u fun a ha => hu a fun h => by
          apply ha; rw [← hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)]
          exact congrArg stepEmb (show rawBlockOf a = rep i' by rw [← hrep_block a, h])).2.1 (colOf ℓ j)
      R_op := fun i' u hu => by
        rw [hsum_sq_R u]
        exact (hRb ℓ (stepEmb (rep i')) u fun a ha => hu a fun h => by
          apply ha; rw [← hstepEmb_to (blockOf ℓ a) (hblock_list ℓ a)]
          exact congrArg stepEmb (show rawBlockOf a = rep i' by rw [← hrep_block a, h])).2.2
      rank_bound := eq_rank_of_det_bound hε0 (by linarith) Ymat (hYcol ℓ) hdet' },
      fun i' => ⟨stepEmb (rep i'), (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem stepsL rfl (rep i'))).2, rfl, rfl⟩⟩
  choose data hdata_step using hdata_ex
  refine ⟨listOf, nList, colOf, data, hcol_list, hcol_surj, ?_, ?_, ?_⟩
  · -- Within-list `globStep` increases by at least `L`:
    intro ℓ i hi
    obtain ⟨t₁, ht₁_l, ht₁_g, _⟩ := hdata_step ℓ i
    obtain ⟨t₂, ht₂_l, ht₂_g, _⟩ := hdata_step ℓ ⟨i.1 + 1, hi⟩
    have hlt : t₁.1 < t₂.1 := by
      have := (data ℓ).globStep_strict (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1)
      omega
    have hmod1 : (totalSteps - 1 - t₁.1) % L = ℓ.1 := by
      have := congrArg Fin.val (ht₁_l.symm.trans (hlistStep t₁)); simpa using this.symm
    have hmod2 : (totalSteps - 1 - t₂.1) % L = ℓ.1 := by
      have := congrArg Fin.val (ht₂_l.symm.trans (hlistStep t₂)); simpa using this.symm
    have hdvd : L ∣ (t₂.1 - t₁.1) := by
      have hdiff_eq : (totalSteps - 1 - t₁.1) = (totalSteps - 1 - t₂.1) + (t₂.1 - t₁.1) := by
        have := t₂.2; omega
      have hmod_eq : ((totalSteps - 1 - t₂.1) + (t₂.1 - t₁.1)) % L = (totalSteps - 1 - t₂.1) % L := by
        rw [← hdiff_eq, hmod1, hmod2]
      have h0 : (t₂.1 - t₁.1) % L = 0 := by
        have hadd := Nat.add_mod (totalSteps - 1 - t₂.1) (t₂.1 - t₁.1) L
        rw [hmod_eq] at hadd
        have hltL1 : (totalSteps - 1 - t₂.1) % L < L := Nat.mod_lt _ hL
        have hltL2 : (t₂.1 - t₁.1) % L < L := Nat.mod_lt _ hL
        by_contra hne
        rcases lt_or_ge ((totalSteps - 1 - t₂.1) % L + (t₂.1 - t₁.1) % L) L with hsmall | hbig
        · rw [Nat.mod_eq_of_lt hsmall] at hadd; omega
        · have hsub : ((totalSteps - 1 - t₂.1) % L + (t₂.1 - t₁.1) % L) % L =
              (totalSteps - 1 - t₂.1) % L + (t₂.1 - t₁.1) % L - L := by
            rw [Nat.mod_eq_sub_mod hbig, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hadd; omega
      exact Nat.dvd_of_mod_eq_zero h0
    have hpos : 0 < t₂.1 - t₁.1 := by omega
    have hleL : L ≤ t₂.1 - t₁.1 := Nat.le_of_dvd hpos hdvd
    omega
  · -- Cross-list geometric size separation via `globStep`:
    intro ℓ₁ ℓ₂ i₁ i₂ hlt
    obtain ⟨t₁, _, ht₁_g, ht₁_n⟩ := hdata_step ℓ₁ i₁
    obtain ⟨t₂, _, ht₂_g, ht₂_n⟩ := hdata_step ℓ₂ i₂
    rw [ht₁_g, ht₂_g] at hlt ⊢; rw [ht₁_n, ht₂_n]
    exact hstep_geom t₁ t₂ hlt.le
  · -- Distinct `globStep` across lists:
    intro ℓ₁ ℓ₂ i₁ i₂ hEq
    obtain ⟨t₁, ht₁_l, ht₁_g, _⟩ := hdata_step ℓ₁ i₁
    obtain ⟨t₂, ht₂_l, ht₂_g, _⟩ := hdata_step ℓ₂ i₂
    have ht_eq : t₁ = t₂ := Fin.ext (by omega)
    rw [← ht₁_l, ht_eq, ht₂_l]

/-! ### Part 4: Two-Class Extraction + Per-Class Zero-Rank Coalescing (Section 9.1) -/

/-- Structured output of two-class extraction with shared `Y_+` and per-class zero-rank coalescing
(Section 9.1, `eq:ranktree`). -/
structure TwoClassExtraction (q n : ℕ) (ε T P : ℝ) (X : Fin n → Fin q → ℝ)
    (colClass : Fin n → Fin 2) where
  m : ℕ
  groupOf : Fin n → Fin m
  grpCard : Fin m → ℕ
  grpCard_eq : ∀ i : Fin m, grpCard i = (Finset.univ.filter fun j => groupOf j = i).card
  grpCard_pos : ∀ i : Fin m, 1 ≤ grpCard i
  grpClass : Fin m → Fin 2
  colClass_eq : ∀ j : Fin n, colClass j = grpClass (groupOf j)
  nPre : Fin m → ℕ
  nPre_pos : ∀ i : Fin m, 1 ≤ nPre i
  nPre_mono : Monotone nPre
  nPre_le_classCard : ∀ i : Fin m,
    nPre i ≤ 2 * (Finset.univ.filter fun j : Fin n => colClass j = grpClass i).card
  nPre_sameClass_ratio : ∀ i₁ i₂ : Fin m, i₁ < i₂ → grpClass i₁ = grpClass i₂ →
    (nPre i₁ : ℝ) ≤ (Real.log (1 + (q : ℝ) / ε ^ 2) / P) * (nPre i₂ : ℝ)
  nPre_card_bounds : ∀ i : Fin m, (nPre i : ℝ) / 2 ≤ (grpCard i : ℝ) ∧ (grpCard i : ℝ) ≤ 2 * (nPre i : ℝ)
  sum_card_le_four : ∀ N : ℕ,
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => nPre i ≤ N), (grpCard i : ℝ)) ≤ 4 * (N : ℝ)
  r : Fin m → ℕ
  no_adj_zero : ∀ i₁ i₂ : Fin m, i₁ < i₂ → grpClass i₁ = grpClass i₂ → r i₁ = 0 → r i₂ = 0 →
    ∃ t : Fin m, i₁ < t ∧ t < i₂ ∧ 0 < r t
  k : ℕ
  k_eq : k = ∑ i : Fin m, r i
  m_le : m ≤ 3 * k + 2
  blockOf : Fin k → Fin m
  blockCard : ∀ i : Fin m, (Finset.univ.filter fun a : Fin k => blockOf a = i).card = r i
  R : Fin n → Fin k → ℝ
  Z : Fin k → Fin n → ℝ
  E : Fin q → Fin n → ℝ
  R_block_diag : ∀ (j : Fin n) (a : Fin k), blockOf a ≠ groupOf j → R j a = 0
  Z_lower_tri : ∀ (a : Fin k) (j : Fin n), (blockOf a).1 < (groupOf j).1 → Z a j = 0
  factor : ∀ (j : Fin n) (c : Fin q),
    X j c = (∑ a : Fin k, (∑ l : Fin n, X l c * R l a) * Z a j) + E c j
  ZR_id : ∀ a b : Fin k, ∑ j : Fin n, Z a j * R j b = if a = b then 1 else 0
  ER_zero : ∀ (c : Fin q) (a : Fin k), ∑ j : Fin n, E c j * R j a = 0
  Z_diag_norm : ∀ j : Fin n,
    (∑ a ∈ Finset.univ.filter (fun a : Fin k => blockOf a = groupOf j), (Z a j) ^ 2) ≤ 4 * (q : ℝ)
  Z_full_norm : ∀ j : Fin n, l2NormSq (fun a => Z a j) ≤ 16 * T ^ 2 * (q : ℝ)
  E_norm : ∀ j : Fin n, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2
  R_l1 : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin n, |∑ a : Fin k, R j a * u a|) ≤ l2Norm u
  R_linf : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    ∀ j : Fin n, |∑ a : Fin k, R j a * u a| ≤
      (2 * Real.sqrt (q : ℝ) * P / (nPre i : ℝ)) * l2Norm u
  R_op : ∀ (i : Fin m) (u : Fin k → ℝ), (∀ a, blockOf a ≠ i → u a = 0) →
    (∑ j : Fin n, (∑ a : Fin k, R j a * u a) ^ 2) ≤ (P / (nPre i : ℝ)) * l2NormSq u
  rank_bound : (1 + T ^ 2) ^ k ≤ (1 + (k : ℝ) * (q : ℝ) * T ^ 2 / ε ^ 2) ^ q

/-- **Two-Class Extraction + Per-Class Zero-Rank Coalescing (Section 9.1)**:
always trims the larger remaining class using shared `Y_+` across both classes, reverses into
nondecreasing size-parameter order, and coalesces consecutive zero-rank runs separately by class! -/
theorem lem_extract_two_class {q n : ℕ} (hq : 2 ≤ q)
    {ε T P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 2 ≤ T)
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (X : Fin n → Fin q → ℝ) (hX : ∀ j : Fin n, l2NormSq (X j) ≤ (q : ℝ))
    (colClass : Fin n → Fin 2) :
    Nonempty (TwoClassExtraction q n ε T P X colClass) := by
  classical
  let D₀ : ℝ := Real.log (1 + (q : ℝ) / ε ^ 2)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD₀_pos : 0 < D₀ := Real.log_pos (by
    have : 0 < (q : ℝ) / ε ^ 2 := by positivity
    linarith)
  have hP_pos : 0 < P := by linarith
  have hratio_le : D₀ / P ≤ 1 / 4 := by rw [div_le_iff₀ hP_pos]; linarith
  -- Strong induction on total remaining columns `s` with shared `Yplus`!
  have hrec : ∀ (s : ℕ) (Xrem : Fin s → Fin q → ℝ) (clsRem : Fin s → Fin 2),
      (∀ j, l2NormSq (Xrem j) ≤ (q : ℝ)) →
      ∀ (kPrev : ℕ) (Yplus : Matrix (Fin q) (Fin kPrev) ℝ),
        (∀ a : Fin kPrev, l2NormSq (fun c => Yplus c a) ≤ (q : ℝ)) →
      ∃ (mRaw : ℕ)
        (grpOf : Fin s → Fin mRaw)
        (gCls : Fin mRaw → Fin 2)
        (nStep : Fin mRaw → ℕ)
        (kNew : ℕ)
        (blkOf : Fin kNew → Fin mRaw)
        (R : Fin s → Fin kNew → ℝ)
        (Z : Fin kNew → Fin s → ℝ)
        (Zprev : Fin kPrev → Fin s → ℝ)
        (E : Fin q → Fin s → ℝ),
        (∀ j : Fin s, clsRem j = gCls (grpOf j)) ∧
        (∀ i : Fin mRaw, 1 ≤ nStep i ∧
          (1 - D₀ / P) * (nStep i : ℝ) ≤ ((Finset.univ.filter fun j => grpOf j = i).card : ℝ) ∧
          ((Finset.univ.filter fun j => grpOf j = i).card : ℝ) ≤ (nStep i : ℝ)) ∧
        (∀ i : Fin mRaw, nStep i ≤ (Finset.univ.filter fun j : Fin s => clsRem j = gCls i).card) ∧
        Monotone nStep ∧
        (∀ i₁ i₂ : Fin mRaw, i₁ < i₂ → gCls i₁ = gCls i₂ → (nStep i₁ : ℝ) ≤ (D₀ / P) * (nStep i₂ : ℝ)) ∧
        (∀ (j : Fin s) (a : Fin kNew), blkOf a ≠ grpOf j → R j a = 0) ∧
        (∀ (a : Fin kNew) (j : Fin s), (blkOf a).1 < (grpOf j).1 → Z a j = 0) ∧
        (∀ (j : Fin s) (c : Fin q),
          Xrem j c = (∑ a : Fin kNew, (∑ l : Fin s, Xrem l c * R l a) * Z a j) +
            (∑ b : Fin kPrev, Yplus c b * Zprev b j) + E c j) ∧
        (∀ a b : Fin kNew, ∑ j : Fin s, Z a j * R j b = if a = b then 1 else 0) ∧
        (∀ (b : Fin kPrev) (a : Fin kNew), ∑ j : Fin s, Zprev b j * R j a = 0) ∧
        (∀ (c : Fin q) (a : Fin kNew), ∑ j : Fin s, E c j * R j a = 0) ∧
        (∀ j : Fin s, (∑ a ∈ Finset.univ.filter (fun a : Fin kNew => blkOf a = grpOf j), (Z a j) ^ 2) ≤ 4 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun a => Z a j) + l2NormSq (fun b => Zprev b j) ≤ 16 * T ^ 2 * (q : ℝ)) ∧
        (∀ j : Fin s, l2NormSq (fun c => E c j) ≤ 4 * (q : ℝ) * ε ^ 2) ∧
        (∀ (i : Fin mRaw) (u : Fin kNew → ℝ), (∀ a, blkOf a ≠ i → u a = 0) →
          (∑ j : Fin s, |∑ a : Fin kNew, R j a * u a|) ≤ l2Norm u ∧
          (∀ j : Fin s, |∑ a : Fin kNew, R j a * u a| ≤ (2 * Real.sqrt (q : ℝ) * P / (nStep i : ℝ)) * l2Norm u) ∧
          (∑ j : Fin s, (∑ a : Fin kNew, R j a * u a) ^ 2) ≤ (P / (nStep i : ℝ)) * l2NormSq u) ∧
        (∀ a : Fin kNew, l2NormSq (fun c => ∑ l : Fin s, Xrem l c * R l a) ≤ (q : ℝ)) ∧
        (let Ynew : Matrix (Fin q) (Fin kNew) ℝ := Matrix.of fun c a => ∑ l : Fin s, Xrem l c * R l a
         let B0 : Matrix (Fin q) (Fin q) ℝ := (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ)
         (1 + T ^ 2) ^ kNew * B0.det ≤ (B0 + (T ^ 2) • (Ynew * Ynewᵀ)).det) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro Xrem clsRem hXrem kPrev Yplus hYp
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, 0, fun a => a.elim0,
          fun j => j.elim0, fun a => a.elim0, fun _ j => j.elim0, fun _ j => j.elim0,
          fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun j => j.elim0, fun a => a.elim0, fun j => j.elim0, fun a => a.elim0, fun _ a => a.elim0,
          fun _ a => a.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
          fun i => i.elim0, fun a => a.elim0, ?_⟩
        dsimp only
        have hY0 : (Matrix.of (fun (c : Fin q) (a : Fin 0) => ∑ l : Fin 0, Xrem l c * (l.elim0 : Fin 0 → ℝ) a)) *
            (Matrix.of (fun (c : Fin q) (a : Fin 0) => ∑ l : Fin 0, Xrem l c * (l.elim0 : Fin 0 → ℝ) a))ᵀ = 0 := by
          ext i j; simp [Matrix.mul_apply]
        rw [hY0, smul_zero, add_zero, pow_zero, one_mul]
      · -- Pick the larger remaining class `c₀ : Fin 2`!
        let S0 : Finset (Fin s) := Finset.univ.filter fun j => clsRem j = 0
        let S1 : Finset (Fin s) := Finset.univ.filter fun j => clsRem j = 1
        let c₀ : Fin 2 := if S1.card ≤ S0.card then 0 else 1
        let Sc : Finset (Fin s) := Finset.univ.filter fun j => clsRem j = c₀
        have hS01 : S0.card + S1.card = s := by
          have hdisj : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]; intro j h0 h1
            have h0' := (Finset.mem_filter.mp h0).2
            have h1' := (Finset.mem_filter.mp h1).2
            rw [h0'] at h1'; exact absurd h1' (by decide)
          have hunion : S0 ∪ S1 = Finset.univ := by
            ext j; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            generalize hc : clsRem j = c; fin_cases c <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hSc_max : ∀ c : Fin 2, (Finset.univ.filter fun j : Fin s => clsRem j = c).card ≤ Sc.card := fun c => by
          dsimp only [Sc, c₀]; split_ifs with h
          · fin_cases c
            · exact le_rfl
            · exact h
          · fin_cases c
            · change S0.card ≤ S1.card; omega
            · exact le_rfl
        have hSc_pos : 1 ≤ Sc.card := by
          have h0 : S0.card ≤ Sc.card := hSc_max 0
          have h1 : S1.card ≤ Sc.card := hSc_max 1
          omega
        let n₀ : ℕ := Sc.card
        let eC : Fin n₀ ↪o Fin s := Sc.orderEmbOfFin rfl
        have heC_mem : ∀ u : Fin n₀, eC u ∈ Sc := fun u => Finset.orderEmbOfFin_mem Sc rfl u
        let toC : ∀ j : Fin s, j ∈ Sc → Fin n₀ := fun j hj => (Finset.orderIsoOfFin Sc rfl).symm ⟨j, hj⟩
        have htoC_eq : ∀ j hj, eC (toC j hj) = j := fun j hj => by
          change ((Finset.orderIsoOfFin Sc rfl) ((Finset.orderIsoOfFin Sc rfl).symm ⟨j, hj⟩) : Fin s) = j
          rw [OrderIso.apply_symm_apply]
        have htoC_eC : ∀ u, toC (eC u) (heC_mem u) = u := fun u => by apply eC.injective; rw [htoC_eq]
        -- Extract one group from the chosen class `Sc` with `Yplus`!
        obtain ⟨keepC, r_top, R_top, Zdiag_top, Zlater_top, E_top,
          htrim_card, _, _, hfac_top, hZR_top, hZlat_R_top, hER_top,
          hZdiag_norm, hZlatE_norm, hRtop_b, hYtop_op, hdet_top⟩ :=
          extract_one_group hq hSc_pos hε0 hε1 hT hP Yplus (fun u => Xrem (eC u)) (fun u => hXrem (eC u))
        let keep : Finset (Fin s) := keepC.image eC
        have hkeep_sub : keep ⊆ Sc := fun j hj => by
          rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩; exact heC_mem u
        have hkeep_card : keep.card = keepC.card := Finset.card_image_of_injective _ eC.injective
        have hkeepC_ge : (1 - D₀ / P) * (n₀ : ℝ) ≤ (keepC.card : ℝ) := by
          have hsum : keepC.card + (Finset.univ \ keepC).card = n₀ := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keepC)
            simp only [Finset.card_univ, Fintype.card_fin] at this; omega
          have hcast : (keepC.card : ℝ) + ((Finset.univ \ keepC).card : ℝ) = (n₀ : ℝ) := by exact_mod_cast hsum
          have h1 : ((Finset.univ \ keepC).card : ℝ) ≤ (n₀ : ℝ) * (D₀ / P) := by
            simpa [mul_div_assoc] using htrim_card
          linarith
        have hkeepC_pos : 1 ≤ keepC.card := by
          have hpos : (0 : ℝ) < (keepC.card : ℝ) := by
            have hn₀_r : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hSc_pos
            nlinarith
          exact_mod_cast hpos
        let remSet : Finset (Fin s) := Finset.univ \ keep
        let s' : ℕ := remSet.card
        have hs'_lt : s' < s := by
          have hsum : keep.card + s' = s := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ keep)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            dsimp only [s', remSet]; omega
          omega
        let eRem : Fin s' ↪o Fin s := remSet.orderEmbOfFin rfl
        have heRem_mem : ∀ v : Fin s', eRem v ∈ remSet := fun v => Finset.orderEmbOfFin_mem remSet rfl v
        let toRem : ∀ j : Fin s, j ∈ remSet → Fin s' := fun j hj => (Finset.orderIsoOfFin remSet rfl).symm ⟨j, hj⟩
        have htoRem_eq : ∀ j hj, eRem (toRem j hj) = j := fun j hj => by
          change ((Finset.orderIsoOfFin remSet rfl) ((Finset.orderIsoOfFin remSet rfl).symm ⟨j, hj⟩) : Fin s) = j
          rw [OrderIso.apply_symm_apply]
        have htoRem_eRem : ∀ v, toRem (eRem v) (heRem_mem v) = v := fun v => by apply eRem.injective; rw [htoRem_eq]
        -- Remaining count in class `c₀` after removing `keep` is `(univ \ keepC).card ≤ n₀ * D₀ / P`!
        have hrem_c₀_card : (Finset.univ.filter fun v : Fin s' => clsRem (eRem v) = c₀).card =
            (Finset.univ \ keepC).card := by
          refine Finset.card_bij (fun v hv => toC (eRem v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩))
            ?_ ?_ ?_
          · intro v hv
            have hsc : eRem v ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have hjk : eRem v ∈ keep := Finset.mem_image.mpr ⟨toC (eRem v) hsc, hmem, htoC_eq _ hsc⟩
            exact (Finset.mem_sdiff.mp (heRem_mem v)).2 hjk
          · intro v₁ hv₁ v₂ hv₂ hEq
            have h1 : eRem v₁ ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv₁).2⟩
            have h2 : eRem v₂ ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv₂).2⟩
            have := congrArg eC hEq
            rw [htoC_eq _ h1, htoC_eq _ h2] at this
            exact eRem.injective this
          · intro u hu
            have hnotk : eC u ∉ keep := fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨u', hu', hEq⟩
              rw [eC.injective hEq] at hu'
              exact (Finset.mem_sdiff.mp hu).2 hu'
            have hrem : eC u ∈ remSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotk⟩
            refine ⟨toRem (eC u) hrem, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, htoRem_eq]
              exact (Finset.mem_filter.mp (heC_mem u)).2
            · apply eC.injective; rw [htoC_eq, htoRem_eq]
        -- Remaining count in any class `c` is at most `Finset.univ.filter (clsRem = c)`!
        have hrem_cls_le : ∀ c : Fin 2,
            (Finset.univ.filter fun v : Fin s' => clsRem (eRem v) = c).card ≤
              (Finset.univ.filter fun j : Fin s => clsRem j = c).card := fun c => by
          refine Finset.card_le_card_of_injOn eRem ?_ (fun _ _ _ _ h => eRem.injective h)
          intro v hv
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv
        -- Form `Yplus' = [Ytop | Yplus]` and recurse on `remSet` (`s' < s`)!
        let Ytop : Matrix (Fin q) (Fin r_top) ℝ := Matrix.of fun c a => ∑ u ∈ keepC, Xrem (eC u) c * R_top u a
        let Yplus' : Matrix (Fin q) (Fin (r_top + kPrev)) ℝ :=
          Matrix.of fun c => Fin.addCases (fun a => Ytop c a) (fun b => Yplus c b)
        have hYp' : ∀ a : Fin (r_top + kPrev), l2NormSq (fun c => Yplus' c a) ≤ (q : ℝ) :=
          Fin.addCases
            (fun a => by
              have hvec : (fun c => Ytop c a) = Ytop.mulVec (Pi.single a 1) := by
                ext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              have hunit : l2NormSq (Pi.single a (1 : ℝ)) = 1 := by unfold l2NormSq; simp [Pi.single_apply]
              simpa [Yplus', hvec, hunit] using hYtop_op (Pi.single a 1))
            (fun b => by simpa [Yplus'] using hYp b)
        obtain ⟨m_low, grp_low, gCls_low, nStep_low, k_low, blk_low, R_low, Z_low, Zprev_low, E_low,
          hcls_low, hnStep_low, hnLe_low, hmono_low, hrat_low, hRbd_low, hZlt_low, hfac_low,
          hZR_low, hZprevR_low, hER_low, hZd_low, hZfull_low, hE_low, hRb_low, hYcol_low, hdet_low⟩ :=
          ih s' hs'_lt (fun v => Xrem (eRem v)) (fun v => clsRem (eRem v)) (fun v => hXrem (eRem v))
            (r_top + kPrev) Yplus' hYp'
        -- Assemble combined objects with `mRaw = m_low + 1`, `kNew = k_low + r_top`!
        let mRaw : ℕ := m_low + 1
        let gCls : Fin mRaw → Fin 2 := Fin.lastCases c₀ gCls_low
        let nStep : Fin mRaw → ℕ := Fin.lastCases n₀ nStep_low
        let grpOf : Fin s → Fin mRaw := fun j =>
          if hj : j ∈ remSet then (grp_low (toRem j hj)).castSucc else Fin.last m_low
        let blkOf : Fin (k_low + r_top) → Fin mRaw :=
          Fin.addCases (fun a => (blk_low a).castSucc) (fun _ => Fin.last m_low)
        let R : Fin s → Fin (k_low + r_top) → ℝ := fun j =>
          Fin.addCases
            (fun a => if hj : j ∈ remSet then R_low (toRem j hj) a else 0)
            (fun a => if hj : j ∈ keep then R_top (toC j (hkeep_sub hj)) a else 0)
        let Z : Fin (k_low + r_top) → Fin s → ℝ :=
          Fin.addCases
            (fun a j => if hj : j ∈ remSet then Z_low a (toRem j hj) else 0)
            (fun a j => if hj : j ∈ remSet then Zprev_low (Fin.castAdd kPrev a) (toRem j hj)
              else Zdiag_top a (toC j (hkeep_sub (by
                by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩)))))
        let Zprev : Fin kPrev → Fin s → ℝ := fun b j =>
          if hj : j ∈ remSet then Zprev_low (Fin.natAdd r_top b) (toRem j hj)
          else Zlater_top b (toC j (hkeep_sub (by
            by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))
        let E : Fin q → Fin s → ℝ := fun c j =>
          if hj : j ∈ remSet then E_low c (toRem j hj)
          else E_top c (toC j (hkeep_sub (by
            by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))
        have hmem_rem_iff : ∀ j : Fin s, j ∈ remSet ↔ j ∉ keep := fun j => by simp [remSet]
        have htoC_keep_mem : ∀ (j : Fin s) (hj : j ∈ keep), toC j (hkeep_sub hj) ∈ keepC := fun j hj => by
          rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
          rwa [htoC_eC u]
        have hY_left : ∀ (c : Fin q) (a : Fin k_low),
            ∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a) =
              ∑ v : Fin s', Xrem (eRem v) c * R_low v a := fun c a => by
          simp only [R, Fin.addCases_left]
          rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun l _ hl => by rw [dite_eq_right hl, mul_zero])]
          exact (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
            (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
            (fun l hl => ⟨toRem l hl, Finset.mem_univ _, htoRem_eq l hl⟩)
            (fun v _ => by rw [dite_eq_left (heRem_mem v), htoRem_eRem])).symm
        have hY_right : ∀ (c : Fin q) (a : Fin r_top),
            ∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a) = Ytop c a := fun c a => by
          simp only [R, Fin.addCases_right]
          rw [← Finset.sum_subset (Finset.subset_univ keep) (fun l _ hl => by rw [dite_eq_right hl, mul_zero])]
          exact (Finset.sum_bij (fun (u : Fin n₀) _ => eC u)
            (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)
            (fun _ _ _ _ h => eC.injective h)
            (fun l hl => ⟨toC l (hkeep_sub hl), htoC_keep_mem l hl, htoC_eq l (hkeep_sub hl)⟩)
            (fun u hu => by
              have hmem : eC u ∈ keep := Finset.mem_image.mpr ⟨u, hu, rfl⟩
              rw [dite_eq_left hmem, htoC_eC])).symm
        -- Verify ALL 17 invariants cleanly!
        refine ⟨mRaw, grpOf, gCls, nStep, k_low + r_top, blkOf, R, Z, Zprev, E,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- (1) `clsRem j = gCls (grpOf j)`!
          intro j; dsimp only [grpOf, gCls]; split_ifs with hj
          · rw [Fin.lastCases_castSucc, ← hcls_low, htoRem_eq]
          · rw [Fin.lastCases_last]
            have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj)
            exact (Finset.mem_filter.mp (hkeep_sub hjk)).2
        · -- (2) `nStep i` and retained card bounds!
          intro i; refine Fin.lastCases ?_ (fun i' => ?_) i
          · have hfilt : (Finset.univ.filter fun j : Fin s => grpOf j = Fin.last m_low) = keep := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf]
              split_ifs with hj
              · exact ⟨fun h => (Fin.castSucc_ne_last _ h).elim, fun h => ((hmem_rem_iff j).mp hj h).elim⟩
              · exact ⟨fun _ => not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj), fun _ => rfl⟩
            simp only [nStep, Fin.lastCases_last, hfilt, hkeep_card]
            exact ⟨hSc_pos, hkeepC_ge, by exact_mod_cast (Finset.card_le_univ keepC).trans_eq (Fintype.card_fin n₀)⟩
          · have hcard : (Finset.univ.filter fun j : Fin s => grpOf j = i'.castSucc).card =
                (Finset.univ.filter fun v : Fin s' => grp_low v = i').card := by
              refine Finset.card_bij (fun j hj => toRem j (by
                by_contra hnr; have h := (Finset.mem_filter.mp hj).2
                dsimp only [grpOf] at h; rw [dite_eq_right hnr] at h; exact Fin.castSucc_ne_last i' h.symm)) ?_ ?_ ?_
              · intro j hj
                have h := (Finset.mem_filter.mp hj).2
                have hjr : j ∈ remSet := by
                  by_contra hnr; dsimp only [grpOf] at h; rw [dite_eq_right hnr] at h; exact Fin.castSucc_ne_last i' h.symm
                dsimp only [grpOf] at h; rw [dite_eq_left hjr] at h
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_inj.mp h⟩
              · intro j₁ hj₁ j₂ hj₂ hEq
                have h1 : j₁ ∈ remSet := by
                  by_contra hnr; have h := (Finset.mem_filter.mp hj₁).2
                  dsimp only [grpOf] at h; rw [dite_eq_right hnr] at h; exact Fin.castSucc_ne_last i' h.symm
                have h2 : j₂ ∈ remSet := by
                  by_contra hnr; have h := (Finset.mem_filter.mp hj₂).2
                  dsimp only [grpOf] at h; rw [dite_eq_right hnr] at h; exact Fin.castSucc_ne_last i' h.symm
                have := congrArg eRem hEq; rwa [htoRem_eq j₁ h1, htoRem_eq j₂ h2] at this
              · intro v hv
                refine ⟨eRem v, ?_, htoRem_eRem v⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, grpOf, dite_eq_left (heRem_mem v), htoRem_eRem]
                exact congrArg Fin.castSucc (Finset.mem_filter.mp hv).2
            simp only [nStep, Fin.lastCases_castSucc, hcard]; exact hnStep_low i'
        · -- (3) `nStep i ≤ classCard (gCls i)`!
          intro i; refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp [nStep, gCls, n₀, Sc]
          · simp only [nStep, gCls, Fin.lastCases_castSucc]
            exact (hnLe_low i').trans (hrem_cls_le (gCls_low i'))
        · -- (4) `Monotone nStep`!
          intro i₁ i₂
          refine Fin.lastCases (fun i₂ => ?_) (fun a₁ i₂ => ?_) i₁ i₂
          · refine Fin.lastCases (fun _ => le_rfl) (fun a₂ hle => ?_) i₂
            exfalso; exact not_lt.mpr hle (Fin.castSucc_lt_last a₂)
          · refine Fin.lastCases (fun _ => ?_) (fun a₂ hle => ?_) i₂
            · simp only [nStep, Fin.lastCases_castSucc, Fin.lastCases_last]
              exact ((hnLe_low a₁).trans (hrem_cls_le (gCls_low a₁))).trans (hSc_max (gCls_low a₁))
            · simp only [nStep, Fin.lastCases_castSucc]
              exact hmono_low (Fin.castSucc_le_castSucc_iff.mp hle)
        · -- (5) Same-class ratio `nStep i₁ ≤ (D₀ / P) * nStep i₂`!
          intro i₁ i₂
          refine Fin.lastCases (fun i₂ => ?_) (fun a₁ i₂ => ?_) i₁ i₂
          · refine Fin.lastCases (fun hlt _ => (lt_irrefl _ hlt).elim)
              (fun a₂ hlt _ => (not_lt.mpr (Fin.castSucc_lt_last a₂).le hlt).elim) i₂
          · refine Fin.lastCases (fun _ hcls => ?_) (fun a₂ hlt hcls => ?_) i₂
            · simp only [gCls, Fin.lastCases_castSucc, Fin.lastCases_last] at hcls
              simp only [nStep, Fin.lastCases_castSucc, Fin.lastCases_last]
              have h1 : (nStep_low a₁ : ℝ) ≤ ((Finset.univ.filter fun v : Fin s' => clsRem (eRem v) = c₀).card : ℝ) := by
                have := hnLe_low a₁; rw [hcls] at this; exact_mod_cast this
              rw [hrem_c₀_card] at h1
              have htrim' : ((Finset.univ \ keepC).card : ℝ) ≤ (D₀ / P) * (n₀ : ℝ) := by
                have : (n₀ : ℝ) * D₀ / P = (D₀ / P) * (n₀ : ℝ) := by ring
                linarith [htrim_card]
              exact h1.trans htrim'
            · simp only [gCls, Fin.lastCases_castSucc] at hcls
              simp only [nStep, Fin.lastCases_castSucc]
              exact hrat_low a₁ a₂ (Fin.castSucc_lt_castSucc_iff.mp hlt) hcls
        · -- (6) `R_block_diag`!
          intro j a
          refine Fin.addCases (fun a₁ hne => ?_) (fun a₂ hne => ?_) a
          · simp only [R, Fin.addCases_left]
            split_ifs with hj
            · apply hRbd_low (toRem j hj) a₁
              intro hEq; apply hne; dsimp only [blkOf, grpOf]
              rw [Fin.addCases_left, dite_eq_left hj, hEq]
            · rfl
          · simp only [R, Fin.addCases_right]
            split_ifs with hjk
            · exfalso; apply hne; dsimp only [blkOf, grpOf]
              rw [Fin.addCases_right, dite_eq_right ((not_iff_not.mpr (hmem_rem_iff j)).mpr (not_not.mpr hjk))]
            · rfl
        · -- (7) `Z_lower_tri`!
          intro a j
          refine Fin.addCases (fun a₁ hlt => ?_) (fun a₂ hlt => ?_) a
          · simp only [Z, Fin.addCases_left]
            split_ifs with hj
            · dsimp only [blkOf, grpOf] at hlt; rw [Fin.addCases_left, dite_eq_left hj] at hlt
              exact hZlt_low a₁ (toRem j hj) hlt
            · rfl
          · exfalso; dsimp only [blkOf] at hlt; rw [Fin.addCases_right, Fin.val_last] at hlt
            have := (grpOf j).2; dsimp only [mRaw] at this; omega
        · -- (8) Exact factorization `X = Y Z + Yplus Zprev + E`!
          intro j c
          by_cases hj : j ∈ remSet
          · have hlow := hfac_low (toRem j hj) c
            rw [htoRem_eq j hj] at hlow
            rw [Fin.sum_univ_add]
            have hL1 : ∑ a : Fin k_low, (∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a)) * Z (Fin.castAdd r_top a) j =
                ∑ a : Fin k_low, (∑ v : Fin s', Xrem (eRem v) c * R_low v a) * Z_low a (toRem j hj) :=
              Finset.sum_congr rfl fun a _ => by rw [hY_left c a]; simp [Z, Fin.addCases_left, hj]
            have hL2 : ∑ a : Fin r_top, (∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a)) * Z (Fin.natAdd k_low a) j =
                ∑ a : Fin r_top, Ytop c a * Zprev_low (Fin.castAdd kPrev a) (toRem j hj) :=
              Finset.sum_congr rfl fun a _ => by rw [hY_right c a]; simp [Z, Fin.addCases_right, hj]
            have hL3 : ∑ b : Fin kPrev, Yplus c b * Zprev b j =
                ∑ b : Fin kPrev, Yplus c b * Zprev_low (Fin.natAdd r_top b) (toRem j hj) :=
              Finset.sum_congr rfl fun b _ => by dsimp only [Zprev]; rw [dite_eq_left hj]
            have hE_eq : E c j = E_low c (toRem j hj) := by dsimp only [E]; rw [dite_eq_left hj]
            rw [hL1, hL2, hL3, hE_eq]
            rw [Fin.sum_univ_add] at hlow
            simp only [Yplus', Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] at hlow
            linarith
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj)
            let u := toC j (hkeep_sub hjk)
            have hu_mem : u ∈ keepC := htoC_keep_mem j hjk
            have htop := hfac_top u hu_mem c
            rw [htoC_eq j (hkeep_sub hjk)] at htop
            rw [Fin.sum_univ_add]
            have hL1 : ∑ a : Fin k_low, (∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a)) * Z (Fin.castAdd r_top a) j = 0 :=
              Finset.sum_eq_zero fun a _ => by simp [Z, Fin.addCases_left, hj]
            have hL2 : ∑ a : Fin r_top, (∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a)) * Z (Fin.natAdd k_low a) j =
                ∑ a : Fin r_top, Ytop c a * Zdiag_top a u :=
              Finset.sum_congr rfl fun a _ => by rw [hY_right c a]; simp [Z, Fin.addCases_right, hj, u]
            have hL3 : ∑ b : Fin kPrev, Yplus c b * Zprev b j = ∑ b : Fin kPrev, Yplus c b * Zlater_top b u :=
              Finset.sum_congr rfl fun b _ => by dsimp only [Zprev]; rw [dite_eq_right hj]
            have hE_eq : E c j = E_top c u := by dsimp only [E]; rw [dite_eq_right hj]
            rw [hL1, zero_add, hL2, hL3, hE_eq]; exact htop
        · -- (9) `Z R = I`!
          intro a b
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a <;>
          refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b
          · simp only [Z, R, Fin.addCases_left]
            rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by simp [hj])]
            have hbij : ∑ j ∈ remSet, (if hj : j ∈ remSet then Z_low a₁ (toRem j hj) else 0) *
                  (if hj : j ∈ remSet then R_low (toRem j hj) b₁ else 0) =
                ∑ v : Fin s', Z_low a₁ v * R_low v b₁ :=
              (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                (fun v _ => by simp [heRem_mem v, htoRem_eRem])).symm
            rw [hbij, hZR_low a₁ b₁]
            by_cases hab : a₁ = b₁
            · subst hab; simp
            · have hne : Fin.castAdd r_top a₁ ≠ Fin.castAdd r_top b₁ := fun h =>
                hab (Fin.ext (by simpa using congrArg Fin.val h))
              rw [ite_eq_right hab, ite_eq_right hne]
          · have hne : Fin.castAdd r_top a₁ ≠ Fin.natAdd k_low b₂ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [ite_eq_right hne]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp only [Z, R, Fin.addCases_left, Fin.addCases_right]
            split_ifs with hj hjk
            · exfalso; exact (hmem_rem_iff j).mp hj hjk
            · ring
            · ring
            · ring
          · have hne : Fin.natAdd k_low a₂ ≠ Fin.castAdd r_top b₁ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [ite_eq_right hne]
            simp only [Z, R, Fin.addCases_left, Fin.addCases_right]
            rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by simp [hj])]
            have hbij : ∑ j ∈ remSet, (if hj : j ∈ remSet then Zprev_low (Fin.castAdd kPrev a₂) (toRem j hj)
                  else Zdiag_top a₂ (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ remSet then R_low (toRem j hj) b₁ else 0) =
                ∑ v : Fin s', Zprev_low (Fin.castAdd kPrev a₂) v * R_low v b₁ :=
              (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                (fun v _ => by simp [heRem_mem v, htoRem_eRem])).symm
            rw [hbij]; exact hZprevR_low (Fin.castAdd kPrev a₂) b₁
          · simp only [Z, R, Fin.addCases_right]
            rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [dite_eq_right hj, mul_zero])]
            have hbij : ∑ j ∈ keep, (if hj : j ∈ remSet then Zprev_low (Fin.castAdd kPrev a₂) (toRem j hj)
                  else Zdiag_top a₂ (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ keep then R_top (toC j (hkeep_sub hj)) b₂ else 0) =
                ∑ u ∈ keepC, Zdiag_top a₂ u * R_top u b₂ :=
              (Finset.sum_bij (fun (u : Fin n₀) _ => eC u)
                (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)
                (fun _ _ _ _ h => eC.injective h)
                (fun j hj => ⟨toC j (hkeep_sub hj), htoC_keep_mem j hj, htoC_eq j (hkeep_sub hj)⟩)
                (fun u hu => by
                  have hjk : eC u ∈ keep := Finset.mem_image.mpr ⟨u, hu, rfl⟩
                  have hnr : eC u ∉ remSet := fun h => (hmem_rem_iff _).mp h hjk
                  rw [dite_eq_right hnr, dite_eq_left hjk, htoC_eC])).symm
            rw [hbij, hZR_top a₂ b₂]
            by_cases hab : a₂ = b₂
            · subst hab; simp
            · have hne : Fin.natAdd k_low a₂ ≠ Fin.natAdd k_low b₂ := fun h =>
                hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              rw [ite_eq_right hab, ite_eq_right hne]
        · -- (10) `Zprev R = 0`!
          intro b a
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
          · simp only [Zprev, R, Fin.addCases_left]
            rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by simp [hj])]
            have hbij : ∑ j ∈ remSet, (if hj : j ∈ remSet then Zprev_low (Fin.natAdd r_top b) (toRem j hj)
                  else Zlater_top b (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ remSet then R_low (toRem j hj) a₁ else 0) =
                ∑ v : Fin s', Zprev_low (Fin.natAdd r_top b) v * R_low v a₁ :=
              (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                (fun v _ => by simp [heRem_mem v, htoRem_eRem])).symm
            rw [hbij]; exact hZprevR_low (Fin.natAdd r_top b) a₁
          · simp only [Zprev, R, Fin.addCases_right]
            rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [dite_eq_right hj, mul_zero])]
            have hbij : ∑ j ∈ keep, (if hj : j ∈ remSet then Zprev_low (Fin.natAdd r_top b) (toRem j hj)
                  else Zlater_top b (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ keep then R_top (toC j (hkeep_sub hj)) a₂ else 0) =
                ∑ u ∈ keepC, Zlater_top b u * R_top u a₂ :=
              (Finset.sum_bij (fun (u : Fin n₀) _ => eC u)
                (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)
                (fun _ _ _ _ h => eC.injective h)
                (fun j hj => ⟨toC j (hkeep_sub hj), htoC_keep_mem j hj, htoC_eq j (hkeep_sub hj)⟩)
                (fun u hu => by
                  have hjk : eC u ∈ keep := Finset.mem_image.mpr ⟨u, hu, rfl⟩
                  have hnr : eC u ∉ remSet := fun h => (hmem_rem_iff _).mp h hjk
                  rw [dite_eq_right hnr, dite_eq_left hjk, htoC_eC])).symm
            rw [hbij]; exact hZlat_R_top b a₂
        · -- (11) `E R = 0`!
          intro c a
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
          · simp only [E, R, Fin.addCases_left]
            rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by simp [hj])]
            have hbij : ∑ j ∈ remSet, (if hj : j ∈ remSet then E_low c (toRem j hj)
                  else E_top c (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ remSet then R_low (toRem j hj) a₁ else 0) =
                ∑ v : Fin s', E_low c v * R_low v a₁ :=
              (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                (fun v _ => by simp [heRem_mem v, htoRem_eRem])).symm
            rw [hbij]; exact hER_low c a₁
          · simp only [E, R, Fin.addCases_right]
            rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [dite_eq_right hj, mul_zero])]
            have hbij : ∑ j ∈ keep, (if hj : j ∈ remSet then E_low c (toRem j hj)
                  else E_top c (toC j (hkeep_sub (by
                    by_contra hnk; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnk⟩))))) *
                  (if hj : j ∈ keep then R_top (toC j (hkeep_sub hj)) a₂ else 0) =
                ∑ u ∈ keepC, E_top c u * R_top u a₂ :=
              (Finset.sum_bij (fun (u : Fin n₀) _ => eC u)
                (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩)
                (fun _ _ _ _ h => eC.injective h)
                (fun j hj => ⟨toC j (hkeep_sub hj), htoC_keep_mem j hj, htoC_eq j (hkeep_sub hj)⟩)
                (fun u hu => by
                  have hjk : eC u ∈ keep := Finset.mem_image.mpr ⟨u, hu, rfl⟩
                  have hnr : eC u ∉ remSet := fun h => (hmem_rem_iff _).mp h hjk
                  rw [dite_eq_right hnr, dite_eq_left hjk, htoC_eC])).symm
            rw [hbij]; exact hER_top c a₂
        · -- (12) `Z_diag_norm`!
          intro j
          by_cases hj : j ∈ remSet
          · have hsurj : ∀ idx ∈ Finset.univ.filter (fun a : Fin (k_low + r_top) => blkOf a = grpOf j),
                ∃ a ∈ Finset.univ.filter (fun a : Fin k_low => blk_low a = grp_low (toRem j hj)),
                  Fin.castAdd r_top a = idx := fun idx hidx => by
              have hidx' : blkOf idx = grpOf j := (Finset.mem_filter.mp hidx).2
              refine Fin.addCases (motive := fun x => blkOf x = grpOf j →
                  ∃ a ∈ Finset.univ.filter (fun a : Fin k_low => blk_low a = grp_low (toRem j hj)),
                    Fin.castAdd r_top a = x)
                (fun a₁ h1 => ⟨a₁, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  dsimp only [blkOf, grpOf] at h1; rw [Fin.addCases_left, dite_eq_left hj] at h1
                  exact Fin.castSucc_inj.mp h1, rfl⟩)
                (fun a₂ h2 => by
                  exfalso; dsimp only [blkOf, grpOf] at h2; rw [Fin.addCases_right, dite_eq_left hj] at h2
                  exact Fin.castSucc_ne_last _ h2.symm)
                idx hidx'
            have hrew : (∑ a ∈ Finset.univ.filter (fun a : Fin (k_low + r_top) => blkOf a = grpOf j), (Z a j) ^ 2) =
                ∑ a ∈ Finset.univ.filter (fun a : Fin k_low => blk_low a = grp_low (toRem j hj)),
                  (Z_low a (toRem j hj)) ^ 2 := by
              refine (Finset.sum_bij (fun (a : Fin k_low) _ => Fin.castAdd r_top a)
                (fun a ha => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                  dsimp only [blkOf, grpOf]; rw [Fin.addCases_left, dite_eq_left hj, ha])
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun b hb => let ⟨a, ha, h⟩ := hsurj b hb; ⟨a, ha, h⟩)
                (fun a _ => by simp [Z, Fin.addCases_left, hj])).symm
            rw [hrew]; exact hZd_low (toRem j hj)
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj)
            have hsurj : ∀ idx ∈ Finset.univ.filter (fun a : Fin (k_low + r_top) => blkOf a = grpOf j),
                ∃ a ∈ (Finset.univ : Finset (Fin r_top)), Fin.natAdd k_low a = idx := fun idx hidx => by
              have hidx' : blkOf idx = grpOf j := (Finset.mem_filter.mp hidx).2
              refine Fin.addCases (motive := fun x => blkOf x = grpOf j →
                  ∃ a ∈ (Finset.univ : Finset (Fin r_top)), Fin.natAdd k_low a = x)
                (fun a₁ h1 => by
                  exfalso; dsimp only [blkOf, grpOf] at h1; rw [Fin.addCases_left, dite_eq_right hj] at h1
                  exact Fin.castSucc_ne_last _ h1)
                (fun a₂ _ => ⟨a₂, Finset.mem_univ _, rfl⟩)
                idx hidx'
            have hrew : (∑ a ∈ Finset.univ.filter (fun a : Fin (k_low + r_top) => blkOf a = grpOf j), (Z a j) ^ 2) =
                l2NormSq (fun a => Zdiag_top a (toC j (hkeep_sub hjk))) := by
              unfold l2NormSq
              refine (Finset.sum_bij (fun (a : Fin r_top) _ => Fin.natAdd k_low a)
                (fun a _ => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  dsimp only [blkOf, grpOf]; rw [Fin.addCases_right, dite_eq_right hj])
                (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
                (fun b hb => let ⟨a, ha, h⟩ := hsurj b hb; ⟨a, ha, h⟩)
                (fun a _ => by simp [Z, Fin.addCases_right, hj])).symm
            rw [hrew]; exact hZdiag_norm (toC j (hkeep_sub hjk)) (htoC_keep_mem j hjk)
        · -- (13) `l2NormSq Z + l2NormSq Zprev ≤ 16 T^2 q`!
          intro j
          by_cases hj : j ∈ remSet
          · have hZ_split : l2NormSq (fun a => Z a j) =
                l2NormSq (fun a => Z_low a (toRem j hj)) +
                l2NormSq (fun a => Zprev_low (Fin.castAdd kPrev a) (toRem j hj)) := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              simp only [Z, Fin.addCases_left, Fin.addCases_right, dite_eq_left hj]
            have hZp_split : l2NormSq (fun b => Zprev_low b (toRem j hj)) =
                l2NormSq (fun a => Zprev_low (Fin.castAdd kPrev a) (toRem j hj)) +
                l2NormSq (fun b => Zprev b j) := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              simp only [Zprev, dite_eq_left hj]
            linarith [hZfull_low (toRem j hj)]
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj)
            let u := toC j (hkeep_sub hjk)
            have hZ_eq : l2NormSq (fun a => Z a j) = l2NormSq (fun a => Zdiag_top a u) := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              simp only [Z, Fin.addCases_left, Fin.addCases_right, dite_eq_right hj, zero_pow (by norm_num : 2 ≠ 0),
                Finset.sum_const_zero, zero_add]; rfl
            have hZp_eq : l2NormSq (fun b => Zprev b j) = l2NormSq (fun b => Zlater_top b u) := by
              unfold l2NormSq; simp only [Zprev, dite_eq_right hj]; rfl
            have h1 := hZdiag_norm u (htoC_keep_mem j hjk)
            have h2 : l2NormSq (fun b => Zlater_top b u) ≤ 4 * T ^ 2 * (q : ℝ) := by
              have hle := hZlatE_norm u (htoC_keep_mem j hjk)
              have hdiv : l2NormSq (fun b => Zlater_top b u) / T ^ 2 ≤ 4 * (q : ℝ) := by
                linarith [div_nonneg (l2NormSq_nonneg (fun i => E_top i u)) (sq_nonneg ε)]
              linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2)).mp hdiv]
            rw [hZ_eq, hZp_eq]; nlinarith [show (4 : ℝ) ≤ T ^ 2 by nlinarith]
        · -- (14) `E_norm ≤ 4 q ε^2`!
          intro j
          by_cases hj : j ∈ remSet
          · have : (fun c => E c j) = fun c => E_low c (toRem j hj) := funext fun c => by dsimp only [E]; rw [dite_eq_left hj]
            rw [this]; exact hE_low (toRem j hj)
          · have hjk : j ∈ keep := not_not.mp ((not_iff_not.mpr (hmem_rem_iff j)).mp hj)
            let u := toC j (hkeep_sub hjk)
            have : (fun c => E c j) = fun c => E_top c u := funext fun c => by dsimp only [E]; rw [dite_eq_right hj]
            rw [this]
            have hle := hZlatE_norm u (htoC_keep_mem j hjk)
            have hdiv : l2NormSq (fun i => E_top i u) / ε ^ 2 ≤ 4 * (q : ℝ) := by
              linarith [div_nonneg (l2NormSq_nonneg (fun b => Zlater_top b u)) (sq_nonneg T)]
            exact (div_le_iff₀ (sq_pos_of_pos hε0)).mp hdiv
        · -- (15) `R_b` (`ℓ_1`, `ℓ_∞`, `ℓ_2`)!
          intro i
          refine Fin.lastCases (fun u hu => ?_) (fun i' u hu => ?_) i
          · let u_top : Fin r_top → ℝ := fun a => u (Fin.natAdd k_low a)
            have hu_left : ∀ a : Fin k_low, u (Fin.castAdd r_top a) = 0 := fun a =>
              hu (Fin.castAdd r_top a) (by dsimp only [blkOf]; rw [Fin.addCases_left]; exact Fin.castSucc_ne_last _)
            have hu_norm : l2NormSq u = l2NormSq u_top := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              simp only [hu_left, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]; rfl
            have hRu : ∀ j : Fin s, ∑ a : Fin (k_low + r_top), R j a * u a =
                if hj : j ∈ keep then ∑ a : Fin r_top, R_top (toC j (hkeep_sub hj)) a * u_top a else 0 := fun j => by
              rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin k_low, R j (Fin.castAdd r_top a) * u (Fin.castAdd r_top a) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_left a, mul_zero]
              rw [h0, zero_add]; simp only [R, Fin.addCases_right]
              split_ifs with hj
              · rfl
              · simp
            obtain ⟨hb1, hb2, hb3⟩ := hRtop_b u_top
            have hρ_le : min (1 : ℝ) (P / (n₀ : ℝ)) ≤ P / (n₀ : ℝ) := min_le_right _ _
            simp only [nStep, Fin.lastCases_last, hRu]
            refine ⟨?_, fun j => ?_, ?_⟩
            · rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [dite_eq_right hj, abs_zero])]
              have hbij : ∑ j ∈ keep, |if hj : j ∈ keep then ∑ a : Fin r_top, R_top (toC j (hkeep_sub hj)) a * u_top a else 0| =
                  ∑ u' ∈ keepC, |∑ a : Fin r_top, R_top u' a * u_top a| :=
                (Finset.sum_bij (fun (u' : Fin n₀) _ => eC u')
                  (fun u' hu' => Finset.mem_image.mpr ⟨u', hu', rfl⟩)
                  (fun _ _ _ _ h => eC.injective h)
                  (fun j hj => ⟨toC j (hkeep_sub hj), htoC_keep_mem j hj, htoC_eq j (hkeep_sub hj)⟩)
                  (fun u' hu' => by
                    have hmem : eC u' ∈ keep := Finset.mem_image.mpr ⟨u', hu', rfl⟩
                    rw [dite_eq_left hmem, htoC_eC])).symm
              rw [hbij]; simpa [l2Norm, hu_norm] using hb1
            · split_ifs with hjk
              · refine (hb2 (toC j (hkeep_sub hjk)) (htoC_keep_mem j hjk)).trans ?_
                rw [show l2Norm u_top = l2Norm u by simp [l2Norm, hu_norm]]
                have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ))) (l2Norm_nonneg u)
                linarith [show 2 * Real.sqrt (q : ℝ) * (P / (n₀ : ℝ)) * l2Norm u = 2 * Real.sqrt (q : ℝ) * P / (n₀ : ℝ) * l2Norm u by ring]
              · rw [abs_zero]
                exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) (l2Norm_nonneg u)
            · rw [← Finset.sum_subset (Finset.subset_univ keep) (fun j _ hj => by rw [dite_eq_right hj, zero_pow (by norm_num)])]
              have hbij : ∑ j ∈ keep, (if hj : j ∈ keep then ∑ a : Fin r_top, R_top (toC j (hkeep_sub hj)) a * u_top a else 0) ^ 2 =
                  ∑ u' ∈ keepC, (∑ a : Fin r_top, R_top u' a * u_top a) ^ 2 :=
                (Finset.sum_bij (fun (u' : Fin n₀) _ => eC u')
                  (fun u' hu' => Finset.mem_image.mpr ⟨u', hu', rfl⟩)
                  (fun _ _ _ _ h => eC.injective h)
                  (fun j hj => ⟨toC j (hkeep_sub hj), htoC_keep_mem j hj, htoC_eq j (hkeep_sub hj)⟩)
                  (fun u' hu' => by
                    have hmem : eC u' ∈ keep := Finset.mem_image.mpr ⟨u', hu', rfl⟩
                    rw [dite_eq_left hmem, htoC_eC])).symm
              rw [hbij, hu_norm]; exact hb3.trans (mul_le_mul_of_nonneg_right hρ_le (l2NormSq_nonneg u_top))
          · let u_low : Fin k_low → ℝ := fun a => u (Fin.castAdd r_top a)
            have hu_right : ∀ a : Fin r_top, u (Fin.natAdd k_low a) = 0 := fun a =>
              hu (Fin.natAdd k_low a) (by dsimp only [blkOf]; rw [Fin.addCases_right]; exact (Fin.castSucc_ne_last _).symm)
            have hu_low : ∀ a, blk_low a ≠ i' → u_low a = 0 := fun a ha =>
              hu (Fin.castAdd r_top a) (by dsimp only [blkOf]; rw [Fin.addCases_left]; exact fun h => ha (Fin.castSucc_inj.mp h))
            have hu_norm : l2NormSq u = l2NormSq u_low := by
              unfold l2NormSq; rw [Fin.sum_univ_add]
              simp only [hu_right, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]; rfl
            have hRu : ∀ j : Fin s, ∑ a : Fin (k_low + r_top), R j a * u a =
                if hj : j ∈ remSet then ∑ a : Fin k_low, R_low (toRem j hj) a * u_low a else 0 := fun j => by
              rw [Fin.sum_univ_add]
              have h0 : ∑ a : Fin r_top, R j (Fin.natAdd k_low a) * u (Fin.natAdd k_low a) = 0 :=
                Finset.sum_eq_zero fun a _ => by rw [hu_right a, mul_zero]
              rw [h0, add_zero]; simp only [R, Fin.addCases_left]
              split_ifs with hj
              · rfl
              · simp
            obtain ⟨hb1, hb2, hb3⟩ := hRb_low i' u_low hu_low
            simp only [nStep, Fin.lastCases_castSucc, hRu]
            refine ⟨?_, fun j => ?_, ?_⟩
            · rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by rw [dite_eq_right hj, abs_zero])]
              have hbij : ∑ j ∈ remSet, |if hj : j ∈ remSet then ∑ a : Fin k_low, R_low (toRem j hj) a * u_low a else 0| =
                  ∑ v : Fin s', |∑ a : Fin k_low, R_low v a * u_low a| :=
                (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                  (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                  (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heRem_mem v), htoRem_eRem])).symm
              rw [hbij]; simpa [l2Norm, hu_norm] using hb1
            · split_ifs with hj
              · simpa [l2Norm, hu_norm] using hb2 (toRem j hj)
              · rw [abs_zero]
                exact mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)) (l2Norm_nonneg u)
            · rw [← Finset.sum_subset (Finset.subset_univ remSet) (fun j _ hj => by rw [dite_eq_right hj, zero_pow (by norm_num)])]
              have hbij : ∑ j ∈ remSet, (if hj : j ∈ remSet then ∑ a : Fin k_low, R_low (toRem j hj) a * u_low a else 0) ^ 2 =
                  ∑ v : Fin s', (∑ a : Fin k_low, R_low v a * u_low a) ^ 2 :=
                (Finset.sum_bij (fun (v : Fin s') _ => eRem v)
                  (fun v _ => heRem_mem v) (fun _ _ _ _ h => eRem.injective h)
                  (fun j hj => ⟨toRem j hj, Finset.mem_univ _, htoRem_eq j hj⟩)
                  (fun v _ => by rw [dite_eq_left (heRem_mem v), htoRem_eRem])).symm
              rw [hbij, hu_norm]; exact hb3
        · -- (16) Column norms of `Ynew` ≤ `q`!
          intro a
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
          · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R l (Fin.castAdd r_top a₁)) =
                fun c => ∑ v : Fin s', Xrem (eRem v) c * R_low v a₁ := funext fun c => hY_left c a₁
            rw [hcol]; exact hYcol_low a₁
          · have hcol : (fun c => ∑ l : Fin s, Xrem l c * R l (Fin.natAdd k_low a₂)) =
                Ytop.mulVec (Pi.single a₂ 1) := by
              ext c; rw [hY_right c a₂]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [hcol]
            have hunit : l2NormSq (Pi.single a₂ (1 : ℝ)) = 1 := by unfold l2NormSq; simp [Pi.single_apply]
            simpa [hunit] using hYtop_op (Pi.single a₂ 1)
        · -- (17) Determinant growth!
          dsimp only
          let Ylow : Matrix (Fin q) (Fin k_low) ℝ := Matrix.of fun c a => ∑ v : Fin s', Xrem (eRem v) c * R_low v a
          have hYY_split : (Matrix.of fun c (a : Fin (k_low + r_top)) => ∑ l : Fin s, Xrem l c * R l a) *
              (Matrix.of fun c (a : Fin (k_low + r_top)) => ∑ l : Fin s, Xrem l c * R l a)ᵀ =
              Ylow * Ylowᵀ + Ytop * Ytopᵀ := by
            ext c₁ c₂; simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Ylow]
            rw [Fin.sum_univ_add]
            congr 1
            · exact Finset.sum_congr rfl fun a _ => by rw [hY_left, hY_left]
            · exact Finset.sum_congr rfl fun a _ => by rw [hY_right, hY_right]
          have hYp_split : Yplus' * Yplus'ᵀ = Ytop * Ytopᵀ + Yplus * Yplusᵀ := by
            ext c₁ c₂; simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Yplus', Matrix.of_apply]
            rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]
          dsimp only at hdet_low
          rw [hYp_split, smul_add] at hdet_low
          have hcomm : (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ) +
              (T ^ 2) • (Ylow * Ylowᵀ + Ytop * Ytopᵀ) =
              (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus * Yplusᵀ)) +
              (T ^ 2) • (Ylow * Ylowᵀ) := by rw [smul_add]; abel
          have hB1 : (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) +
              ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus * Yplusᵀ)) =
              (ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ) + (T ^ 2) • (Ytop * Ytopᵀ) := by abel
          rw [pow_add, hYY_split, hcomm]
          have hmul := mul_le_mul_of_nonneg_left hdet_top (by positivity : (0 : ℝ) ≤ (1 + T ^ 2) ^ k_low)
          rw [← hB1] at hmul
          exact (by nlinarith : (1 + T ^ 2) ^ k_low * (1 + T ^ 2) ^ r_top *
              ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Yplus * Yplusᵀ)).det ≤
              (1 + T ^ 2) ^ k_low *
              ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + ((T ^ 2) • (Ytop * Ytopᵀ) + (T ^ 2) • (Yplus * Yplusᵀ))).det).trans hdet_low
  -- Apply `hrec` at top level (`kPrev = 0`), then coalesce zero-rank runs separately by class (`C = 2`)!
  let Y0 : Matrix (Fin q) (Fin 0) ℝ := Matrix.of fun _ a => a.elim0
  obtain ⟨mRaw, grpOf, gCls, nStep, kNew, blkOf, R, Z, Zprev, E,
    hcolCls, hnStep, hnLe, hmono, hrat, hRbd, hZlt, hfac, hZR, _, hER,
    hZd, hZfull, hE, hRb, hYcol, hdet⟩ :=
    hrec n X colClass hX 0 Y0 (fun a => a.elim0)
  let r_raw : Fin mRaw → ℕ := fun i => (Finset.univ.filter fun a : Fin kNew => blkOf a = i).card
  obtain ⟨m', rep, mergeTo, hm'_le, hpos_rep, hrep_self, hcls_merge, hle_rep, hzero_nonrep, _, hmono_pos, hno_adj⟩ :=
    coalesce_zero_runs r_raw gCls
  let groupOf : Fin n → Fin m' := fun j => mergeTo (grpOf j)
  let blockOf : Fin kNew → Fin m' := fun a => mergeTo (blkOf a)
  have hrawBlock_pos : ∀ a : Fin kNew, 0 < r_raw (blkOf a) := fun a =>
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  have hrep_block : ∀ a : Fin kNew, rep (blockOf a) = blkOf a := fun a => by
    obtain ⟨i', hi'1, hi'2⟩ := hpos_rep (blkOf a) (hrawBlock_pos a)
    dsimp only [blockOf]; rw [hi'2, hi'1]
  have hr_raw_eq : ∀ i' : Fin m',
      (Finset.univ.filter fun a : Fin kNew => blockOf a = i').card = r_raw (rep i') := fun i' => by
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => by rw [← h, hrep_block a], fun h => by dsimp only [blockOf]; rw [h, hrep_self]⟩
  -- Helper: same-class geometric series bound for ANY finite subset of same-class raw groups `S` with `nStep ≤ M`!
  have hsame_class_geom : ∀ (c : Fin 2) (S : Finset (Fin mRaw)) (M : ℕ),
      (∀ i ∈ S, gCls i = c ∧ nStep i ≤ M) →
      (∑ i ∈ S, (nStep i : ℝ)) ≤ 2 * (M : ℝ) := by
    intro c S M hS
    -- Order `S` via `eS : Fin S.card ↪o Fin mRaw`: each step shrinks `nStep` by `D₀ / P ≤ 1/4`!
    by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty]; positivity
    · let dS := S.card
      let eS : Fin dS ↪o Fin mRaw := S.orderEmbOfFin rfl
      have heS_mem : ∀ u : Fin dS, eS u ∈ S := fun u => Finset.orderEmbOfFin_mem S rfl u
      have hdecay : ∀ u : Fin dS, (nStep (eS u) : ℝ) ≤ (1 / 4 : ℝ) ^ (dS - 1 - u.1) * (M : ℝ) := by
        intro u
        -- Induct on `gap = dS - 1 - u.1`!
        have hgap_ex : ∀ (gap : ℕ) (u : Fin dS), dS - 1 - u.1 = gap →
            (nStep (eS u) : ℝ) ≤ (1 / 4 : ℝ) ^ gap * (M : ℝ) := by
          intro gap
          induction gap with
          | zero =>
            intro u hu
            rw [pow_zero, one_mul]; exact_mod_cast (hS (eS u) (heS_mem u)).2
          | succ g ih =>
            intro u hu
            have hu1 : u.1 + 1 < dS := by have := u.2; omega
            let u' : Fin dS := ⟨u.1 + 1, hu1⟩
            have h1 := hrat (eS u) (eS u') (eS.strictMono (show u < u' from Nat.lt_succ_self u.1))
              ((hS _ (heS_mem u)).1.trans (hS _ (heS_mem u')).1.symm)
            have h2 := ih u' (by dsimp only [u']; omega)
            rw [pow_succ]
            calc (nStep (eS u) : ℝ) ≤ (D₀ / P) * (nStep (eS u') : ℝ) := h1
              _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ g * (M : ℝ)) :=
                  mul_le_mul hratio_le h2 (Nat.cast_nonneg _) (by norm_num)
              _ = (1 / 4 : ℝ) ^ g * (1 / 4 : ℝ) * (M : ℝ) := by ring
        exact hgap_ex (dS - 1 - u.1) u rfl
      have hbij : ∑ i ∈ S, (nStep i : ℝ) = ∑ u : Fin dS, (nStep (eS u) : ℝ) :=
        (Finset.sum_bij (fun (u : Fin dS) _ => eS u) (fun u _ => heS_mem u)
          (fun _ _ _ _ h => eS.injective h)
          (fun i hi => ⟨(Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
            change ((Finset.orderIsoOfFin S rfl) ((Finset.orderIsoOfFin S rfl).symm ⟨i, hi⟩) : Fin mRaw) = i
            rw [OrderIso.apply_symm_apply]⟩)
          (fun _ _ => rfl)).symm
      rw [hbij]
      have hgeom : ∑ u : Fin dS, (1 / 4 : ℝ) ^ (dS - 1 - u.1) ≤ 2 := by
        have hrew : ∑ u : Fin dS, (1 / 4 : ℝ) ^ (dS - 1 - u.1) = ∑ k ∈ Finset.range dS, (1 / 4 : ℝ) ^ k :=
          Finset.sum_bij (fun (u : Fin dS) _ => dS - 1 - u.1)
            (fun u _ => Finset.mem_range.mpr (by have := u.2; omega))
            (fun u₁ _ u₂ _ h => Fin.ext (by have := u₁.2; have := u₂.2; omega))
            (fun k hk => ⟨⟨dS - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _,
              by have := Finset.mem_range.mp hk; dsimp only; omega⟩)
            (fun _ _ => rfl)
        rw [hrew, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ dS := by positivity
        linarith [show ((1 / 4 : ℝ) ^ dS - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ dS) by ring]
      calc ∑ u : Fin dS, (nStep (eS u) : ℝ)
          ≤ ∑ u : Fin dS, (1 / 4 : ℝ) ^ (dS - 1 - u.1) * (M : ℝ) := Finset.sum_le_sum fun u _ => hdecay u
        _ = (∑ u : Fin dS, (1 / 4 : ℝ) ^ (dS - 1 - u.1)) * (M : ℝ) := (Finset.sum_mul ..).symm
        _ ≤ 2 * (M : ℝ) := mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg M)
  -- Cardinality bounds on every coalesced group `i'`!
  have hcard_bounds : ∀ i' : Fin m',
      (nStep (rep i') : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin n => groupOf j = i').card : ℝ) ∧
      ((Finset.univ.filter fun j : Fin n => groupOf j = i').card : ℝ) ≤ 2 * (nStep (rep i') : ℝ) := fun i' => by
    let S_i' : Finset (Fin mRaw) := Finset.univ.filter fun i => mergeTo i = i'
    have hrep_in : rep i' ∈ S_i' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_self i'⟩
    have hcard_sum : (Finset.univ.filter fun j : Fin n => groupOf j = i').card =
        ∑ i ∈ S_i', (Finset.univ.filter fun j : Fin n => grpOf j = i).card := by
      have hpart : (Finset.univ.filter fun j : Fin n => groupOf j = i') =
          S_i'.biUnion fun i => Finset.univ.filter fun j : Fin n => grpOf j = i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_i', groupOf]
        exact ⟨fun h => ⟨grpOf j, h, rfl⟩, fun ⟨i, hi, hj⟩ => hj ▸ hi⟩
      rw [hpart, Finset.card_biUnion]
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro j hj₁ hj₂
      exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    constructor
    · have hle_single : (Finset.univ.filter fun j : Fin n => grpOf j = rep i').card ≤
          (Finset.univ.filter fun j : Fin n => groupOf j = i').card := by
        rw [hcard_sum]
        exact Finset.single_le_sum (f := fun i => (Finset.univ.filter fun j : Fin n => grpOf j = i).card)
          (fun _ _ => Nat.zero_le _) hrep_in
      have h1 := (hnStep (rep i')).2.1
      have h2 : (nStep (rep i') : ℝ) / 2 ≤ (1 - D₀ / P) * (nStep (rep i') : ℝ) := by
        have : (0 : ℝ) ≤ (nStep (rep i') : ℝ) := Nat.cast_nonneg _; nlinarith
      exact (h2.trans h1).trans (by exact_mod_cast hle_single)
    · rw [hcard_sum, Nat.cast_sum]
      calc ∑ i ∈ S_i', ((Finset.univ.filter fun j : Fin n => grpOf j = i).card : ℝ)
          ≤ ∑ i ∈ S_i', (nStep i : ℝ) := Finset.sum_le_sum fun i _ => (hnStep i).2.2
        _ ≤ 2 * (nStep (rep i') : ℝ) := hsame_class_geom (gCls (rep i')) S_i' (nStep (rep i')) fun i hi => by
            have hmi : mergeTo i = i' := (Finset.mem_filter.mp hi).2
            exact ⟨(hcls_merge i).symm.trans (by rw [hmi]), hmono (hmi ▸ hle_rep i)⟩
  -- Sum of sizes of all groups with `nPre ≤ N` is `≤ 4 * N` (sum over both classes `0` and `1`!)
  have hsum4 : ∀ N : ℕ,
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin m' => nStep (rep i') ≤ N),
        ((Finset.univ.filter fun j : Fin n => groupOf j = i').card : ℝ)) ≤ 4 * (N : ℝ) := fun N => by
    let T_raw : Finset (Fin mRaw) := Finset.univ.filter fun i => nStep (rep (mergeTo i)) ≤ N
    have hsum_raw : ∑ i' ∈ Finset.univ.filter (fun i' : Fin m' => nStep (rep i') ≤ N),
          (Finset.univ.filter fun j : Fin n => groupOf j = i').card =
        ∑ i ∈ T_raw, (Finset.univ.filter fun j : Fin n => grpOf j = i).card := by
      have h1 : ∀ i' : Fin m', (Finset.univ.filter fun j : Fin n => groupOf j = i').card =
          ∑ i ∈ Finset.univ.filter (fun i : Fin mRaw => mergeTo i = i'),
            (Finset.univ.filter fun j : Fin n => grpOf j = i).card := fun i' => by
        have hpart : (Finset.univ.filter fun j : Fin n => groupOf j = i') =
            (Finset.univ.filter fun i : Fin mRaw => mergeTo i = i').biUnion
              fun i => Finset.univ.filter fun j : Fin n => grpOf j = i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, groupOf]
          exact ⟨fun h => ⟨grpOf j, h, rfl⟩, fun ⟨i, hi, hj⟩ => hj ▸ hi⟩
        rw [hpart, Finset.card_biUnion]
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j hj₁ hj₂
        exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      simp_rw [h1]
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, T_raw]
        exact ⟨fun ⟨i', hi', hm⟩ => hm ▸ hi', fun h => ⟨mergeTo i, h, rfl⟩⟩
      · intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
        exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    rw [← Nat.cast_sum, hsum_raw, Nat.cast_sum]
    let T0 : Finset (Fin mRaw) := T_raw.filter fun i => gCls i = 0
    let T1 : Finset (Fin mRaw) := T_raw.filter fun i => gCls i = 1
    have hT01 : T0 ∪ T1 = T_raw := by
      ext i; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hi => by generalize hc : gCls i = c; fin_cases c <;> simp [hi]⟩
    have hdisj : Disjoint T0 T1 := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
      rw [h0'] at h1'; exact absurd h1' (by decide)
    have hle_n : ∀ i ∈ T_raw, nStep i ≤ N := fun i hi =>
      (hmono (hle_rep i)).trans (Finset.mem_filter.mp hi).2
    calc ∑ i ∈ T_raw, ((Finset.univ.filter fun j : Fin n => grpOf j = i).card : ℝ)
        ≤ ∑ i ∈ T_raw, (nStep i : ℝ) := Finset.sum_le_sum fun i _ => (hnStep i).2.2
      _ = (∑ i ∈ T0, (nStep i : ℝ)) + (∑ i ∈ T1, (nStep i : ℝ)) := by rw [← hT01, Finset.sum_union hdisj]
      _ ≤ 2 * (N : ℝ) + 2 * (N : ℝ) := add_le_add
          (hsame_class_geom 0 T0 N fun i hi => ⟨(Finset.mem_filter.mp hi).2, hle_n i (Finset.mem_filter.mp hi).1⟩)
          (hsame_class_geom 1 T1 N fun i hi => ⟨(Finset.mem_filter.mp hi).2, hle_n i (Finset.mem_filter.mp hi).1⟩)
      _ = 4 * (N : ℝ) := by ring
  -- Package `TwoClassExtraction`!
  let Ymat : Matrix (Fin q) (Fin kNew) ℝ := Matrix.of fun c a => ∑ l : Fin n, X l c * R l a
  have hY0_zero : Y0 * Y0ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  have hB0_det : ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Y0 * Y0ᵀ)).det = (ε ^ 2) ^ q := by
    rw [hY0_zero, smul_zero, add_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdet' : (1 + T ^ 2) ^ kNew * (ε ^ 2) ^ q ≤
      ((ε ^ 2) • (1 : Matrix (Fin q) (Fin q) ℝ) + (T ^ 2) • (Ymat * Ymatᵀ)).det := by
    rw [← hB0_det]; simpa [Ymat, hY0_zero] using hdet
  have hk_eq_sum : kNew = ∑ i' : Fin m', r_raw (rep i') := by
    have h := Finset.card_eq_sum_card_fiberwise (f := blockOf) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin, hr_raw_eq] using h
  have hpos_le_k : (Finset.univ.filter fun i : Fin mRaw => 0 < r_raw i).card ≤ kNew := by
    have h1 : (Finset.univ.filter fun i : Fin mRaw => 0 < r_raw i).card ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin mRaw => 0 < r_raw i), r_raw i :=
      calc (Finset.univ.filter fun i : Fin mRaw => 0 < r_raw i).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin mRaw => 0 < r_raw i), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin mRaw => 0 < r_raw i), r_raw i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin mRaw => 0 < r_raw i), r_raw i ≤ ∑ i : Fin mRaw, r_raw i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : ∑ i : Fin mRaw, r_raw i = kNew := by
      have h := Finset.card_eq_sum_card_fiberwise (f := blkOf) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, r_raw] using h.symm
    omega
  exact ⟨{
    m := m'
    groupOf := groupOf
    grpCard := fun i' => (Finset.univ.filter fun j => groupOf j = i').card
    grpCard_eq := fun _ => rfl
    grpCard_pos := fun i' => by
      have h1 := (hcard_bounds i').1
      have h2 : (1 : ℝ) ≤ (nStep (rep i') : ℝ) := by exact_mod_cast (hnStep (rep i')).1
      have hpos : (0 : ℝ) < ((Finset.univ.filter fun j : Fin n => groupOf j = i').card : ℝ) := by linarith
      exact_mod_cast hpos
    grpClass := fun i' => gCls (rep i')
    colClass_eq := fun j => (hcolCls j).trans (hcls_merge (grpOf j)).symm
    nPre := fun i' => nStep (rep i')
    nPre_pos := fun i' => (hnStep (rep i')).1
    nPre_mono := fun i₁ i₂ hle => hmono (rep.monotone hle)
    nPre_le_classCard := fun i' => le_trans (hnLe (rep i')) (Nat.le_mul_of_pos_left _ (by decide))
    nPre_sameClass_ratio := fun i₁ i₂ hlt hcls => hrat (rep i₁) (rep i₂) (rep.strictMono hlt) hcls
    nPre_card_bounds := hcard_bounds
    sum_card_le_four := hsum4
    r := fun i' => r_raw (rep i')
    no_adj_zero := hno_adj
    k := kNew
    k_eq := hk_eq_sum
    m_le := by omega
    blockOf := blockOf
    blockCard := hr_raw_eq
    R := R
    Z := Z
    E := E
    R_block_diag := fun j a hne => hRbd j a fun hEq => hne (congrArg mergeTo hEq)
    Z_lower_tri := fun a j hlt => hZlt a j ((hmono_pos (blkOf a) (grpOf j) (hrawBlock_pos a)).mpr hlt)
    factor := fun j c => by simpa [Finset.sum_empty] using hfac j c
    ZR_id := hZR
    ER_zero := hER
    Z_diag_norm := fun j => by
      have hsub : (Finset.univ.filter fun a : Fin kNew => blockOf a = groupOf j) ⊆
          (Finset.univ.filter fun a : Fin kNew => blkOf a = grpOf j) := fun a ha => by
        have h1 : blockOf a = groupOf j := (Finset.mem_filter.mp ha).2
        have h2 : blkOf a = rep (groupOf j) := by rw [← hrep_block a, h1]
        have h3 : rep (mergeTo (grpOf j)) = grpOf j := by
          by_contra hne
          have h0 := (hzero_nonrep (grpOf j) hne).2
          have hpos := hrawBlock_pos a
          rw [← h2] at h0; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2.trans h3⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans (hZd j)
    Z_full_norm := fun j => by
      have h := hZfull j
      have h0 : l2NormSq (fun b : Fin 0 => Zprev b j) = 0 := by unfold l2NormSq; simp
      linarith
    E_norm := hE
    R_l1 := fun i' u hu => (hRb (rep i') u fun a ha => hu a fun h => ha (by rw [← hrep_block a, h])).1
    R_linf := fun i' u hu j => (hRb (rep i') u fun a ha => hu a fun h => ha (by rw [← hrep_block a, h])).2.1 j
    R_op := fun i' u hu => (hRb (rep i') u fun a ha => hu a fun h => ha (by rw [← hrep_block a, h])).2.2
    rank_bound := eq_rank_of_det_bound hε0 (by linarith) Ymat hYcol hdet' }⟩

end SharpSteinitz
