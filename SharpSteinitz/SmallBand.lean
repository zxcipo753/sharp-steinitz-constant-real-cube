module

public import SharpSteinitz.LargeBand

@[expose] public section

/-!
# Section 11 (`SmallBand`): Direct Assignment, Slow-End Clipping (`eq:clipped`–`eq:clipping`), Fast-Part Refilling via Proposition 9 (`eq:difference`–`eq:variation`), and Rough & Residual Bounds

Formalizes ALL of Section 11 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
1. **Part 1 (`direct_band_assign`)**: Direct assignment at bounded or zero rank via `eq_basis_extSpace`
   (radius 2) + `lem_support`, proving all three rough bounds and a quotient error lift of norm
   `≤ C_direct * (2 + r)^{15}` (and `0` at rank zero).
2. **Part 2 (`small_band_clip`)**: Slow-end clipping before a child subdivision (`eq:clipped`,
   `eq:reassign`, `eq:omitted`, `eq:clipping`), showing `m_F lam_a ≤ 4 M^{-50}`, verifying `eq:incoming`
   (`D(r)^{-100}`) for the child's adjusted profiles `q'`, bounding omitted `Z` and `E^0` errors by
   `M^{-500}`, and proving the exact bounded-1-norm clipping quotient identity `eq:clipping`.
3. **Part 3 (`band_fill_and_perturb`)**: Fast-part refilling on `h_e`-cells via `prop_prior` on
   `(H_f, H_g)` (`b = classB l`) and deterministic `T^{-21}/n` grid perturbation avoiding earlier bands
   with separation `≥ T^{-25}/n`, proving `eq:difference`, `eq:cell`, `eq:variation`
   (`T^{15}(n + 1/h_e)`), and final raw error bounds (`T^{14}`, `q^{2 C_0 + 120}`, `T^{14} j^{12}`).
4. **Part 4 (`subdivision_rough_and_residual`)**: Inductive verification of the three rough bounds
   and the whole-subdivision `E` residual (`≤ q^{-A/2}`) and `extStarNorm E (d_v t) ≤ 1` needed for
   `eq:nodeidentity` in Section 12.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

private lemma l2Norm_zero {k : ℕ} : l2Norm (0 : Fin k → ℝ) = 0 := by
  unfold l2Norm l2NormSq; simp

private lemma pnat_one_val_real : ((1 : ℕ+).1 : ℝ) = 1 := Nat.cast_one

private lemma pnat_two_val_real : ((2 : ℕ+).1 : ℝ) = 2 := Nat.cast_ofNat

private lemma l2Norm_neg {k : ℕ} (x : Fin k → ℝ) : l2Norm (-x) = l2Norm x := by
  unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun i _ => by simp

private lemma l2Norm_smul {k : ℕ} (c : ℝ) (x : Fin k → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  unfold l2Norm l2NormSq
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma sqrt_le_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_sqrt (by nlinarith only [hx])).trans_eq (Real.sqrt_sq (by linarith only [hx]))

private lemma l2Norm_add_le {k : ℕ} (x y : Fin k → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hsq : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hdot := (abs_le.mp (abs_dotProd_le_l2 x y)).2
    have hexp : l2NormSq (x + y) = l2NormSq x + 2 * dotProd x y + l2NormSq y := by
      unfold l2NormSq dotProd
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [hexp, add_sq, l2Norm_sq, l2Norm_sq]; linarith only [hdot]
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)))

private lemma l2Norm_sum_le {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Fin k → ℝ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add le_rfl ih)

/-! ### Part 1: Direct Assignment at Bounded or Zero Dimension (Section 11 intro) -/

/-- Absolute constant for direct-assignment row errors (`30004 * 2^{12}`). -/
def C_direct_row : ℝ := 30004 * (2 ^ 12 : ℝ)

/-- Absolute constant for direct-assignment distinguished-subset interval count (`2 * 30004 * 2^{24} + 3`). -/
def C_direct_dist : ℝ := 2 * C_direct_row * (2 ^ 12 : ℝ) + 3

/-- Absolute constant for direct-assignment quotient error lift (`2 * C_direct_row`). -/
def C_direct_lift : ℝ := 2 * C_direct_row

/-- **Direct assignment at bounded or zero rank (`direct_band_assign`, Section 11 intro)**:
given `n ≥ 1`, `E : ExtSpace d m`, `K ≤ H` of quotient rank `r = finrank (H ⊓ K^⊥)`, inputs
`v j ∈ H` with `extStarNorm E (v j) ≤ 2`, incoming profiles `q_in : ProfilePackage n ((10 : ℝ) ^ (-9 : ℤ))`,
distinguished subset `isDist : Fin n → Bool` (size `m_dist`), and auxiliary rows `a_aux` (`|a_aux| ≤ 1`,
`a_aux 1 = 1`), assigns marks `t : Fin n → ℝ` from `profileCandidateSet n ∅` with:
1. Mutual and endpoint separation `≥ 1 / (150000 * n)`;
2. Auxiliary row `p` error `≤ C_direct_row * (2 + r + p)^{12}` for all `x ∈ [0, 1]`;
3. Distinguished-subset count on every closed interval `[u, u + w]` with `m_dist * w ≤ 1` is `≤ C_direct_dist`;
4. Quotient error lift `w : ℝ → Fin m → ℝ` with `w x ∈ H`, `w x - ∑ (1_{t_j ≤ x} - q_in j x) • v j ∈ K`,
   `extStarNorm E (w x) ≤ C_direct_lift * (2 + r)^{15}` (and `w x = 0` when `r = 0`)! -/
theorem direct_band_assign {d m n : ℕ} (hn : 1 ≤ n)
    (E : ExtSpace d m) {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    (v : Fin n → Fin m → ℝ) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 2)
    (q_in : ProfilePackage n ((10 : ℝ) ^ (-9 : ℤ)))
    (isDist : Fin n → Bool)
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1) :
    let r : ℕ := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    let m_dist : ℕ := (Finset.univ.filter fun j : Fin n => isDist j = true).card
    ∃ (t : Fin n → ℝ) (w : ℝ → Fin m → ℝ),
      Function.Injective t ∧
      (∀ j : Fin n, t j ∈ profileCandidateSet n ∅) ∧
      (∀ j : Fin n, 1 / (150000 * (n : ℝ)) ≤ t j ∧ t j ≤ 1 - 1 / (150000 * (n : ℝ))) ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → 1 / (150000 * (n : ℝ)) ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * a_aux p j| ≤
          C_direct_row * ((2 + r + p.1 : ℕ) : ℝ) ^ (12 : ℕ)) ∧
      (∀ (u w_len : ℝ), 0 ≤ w_len → (m_dist : ℝ) * w_len ≤ 1 →
        ((Finset.univ.filter fun j : Fin n => isDist j = true ∧ u ≤ t j ∧ t j ≤ u + w_len).card : ℝ) ≤ C_direct_dist) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        w x ∈ H ∧
        w x - (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) • v j) ∈ K ∧
        extStarNorm E (w x) ≤ C_direct_lift * ((2 + r : ℕ) : ℝ) ^ (15 : ℕ) ∧
        (r = 0 → w x = 0)) := by
  classical
  intro r m_dist
  -- Obtain radius-2 basis `(coord, S)` on `H / K` (trivial `0` when `r = 0`)!
  have hbasis : ∃ (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (S : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      (∀ c, S c ∈ H) ∧
      (∀ x ∈ H, S (coord x) - x ∈ K) ∧
      (∀ j : Fin n, ∀ c : Fin r, |coord (v j) c| ≤ 1) ∧
      (∀ c : Fin r → ℝ, extStarNorm E (S c) ≤ 2 * Real.sqrt (r : ℝ) * l2Norm c) ∧
      (r = 0 → ∀ c, S c = 0) := by
    by_cases hr0 : r = 0
    · refine ⟨0, 0, fun _ => H.zero_mem, fun x hx => ?_, fun _ _ => by simp,
        fun _ => by
          have h0 : extStarNorm E 0 = 0 := by simpa using (extStarNorm_props E).2.1 (0 : ℝ) 0
          rw [LinearMap.zero_apply, h0]; exact mul_nonneg (by positivity) (l2Norm_nonneg _),
        fun _ _ => rfl⟩
      -- When `r = finrank (H ⊓ K^⊥) = 0`, `H ≤ K` by `subspace_orth_split`!
      obtain ⟨y, w, hxyw⟩ := (subspace_orth_split hKH).2.2.2.2.2.1 x hx
      have hy0 : y = 0 := by ext i; exact Fin.elim0 (hr0 ▸ i)
      rw [hy0, Matrix.mulVec_zero, zero_add] at hxyw
      have hxK : x ∈ K := hxyw ▸ (subspace_orth_split hKH).2.2.2.2.1 w
      simpa using K.neg_mem hxK
    · obtain ⟨coord, S, _, hSH, _, hSmod, hcoord_bd, hS_norm⟩ :=
        eq_basis_extSpace E hKH (Nat.pos_of_ne_zero hr0) (a₀ := 2) (by norm_num)
      refine ⟨coord, S, hSH, hSmod, fun j c => ?_, hS_norm, fun h => absurd h hr0⟩
      exact (hcoord_bd (v j) (hvH j) ⟨0, K.zero_mem, by simpa using hv_norm j⟩).1 c
  obtain ⟨coord, S, hSH, hSmod, hcoord_bd, hS_norm, hS0⟩ := hbasis
  -- Pack test rows: `1` = count, `2` = distinguished count, `3..2+r` = `coord (v j)`, `3+r..` = `a_aux`!
  let vRow : ℕ+ → Fin n → ℝ := fun p j =>
    if h1 : p.1 = 1 then 1
    else if h2 : p.1 = 2 then if isDist j = true then 1 else 0
    else if h : p.1 - 3 < r then coord (v j) ⟨p.1 - 3, h⟩
    else a_aux ⟨p.1 - 2 - r, by have := p.2; omega⟩ j
  have hvRow_bd : ∀ p j, |vRow p j| ≤ 1 := fun p j => by
    dsimp only [vRow]; split_ifs
    · norm_num
    · norm_num
    · norm_num
    · exact hcoord_bd j _
    · exact ha_aux _ j
  have hvRow_1 : ∀ j, vRow 1 j = 1 := fun j => by dsimp only [vRow]; rw [dite_eq_left (by decide)]
  obtain ⟨t, ht_inj, ht_cand, ht_end, ht_sep, ht_err⟩ :=
    lem_support hn vRow q_in.z hvRow_bd hvRow_1 q_in.hz q_in.γ q_in.m_l q_in.c_l
      q_in.hγ0 q_in.hγ1 q_in.hm_ge q_in.hc_nn q_in.hγ_bound q_in.hc_sum q_in.hc_le ∅
  let w : ℝ → Fin m → ℝ := fun x =>
    S (fun c : Fin r => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * coord (v j) c)
  refine ⟨t, w, ht_inj, fun j => (ht_cand j).1, ht_end, ht_sep, ?_, ?_, ?_⟩
  · -- (1) Auxiliary rows
    intro x hx0 hx1 p
    let p' : ℕ+ := ⟨2 + r + p.1, by have := p.2; omega⟩
    have h1 := ht_err x hx0 hx1 p'
    have heq : ∀ j, vRow p' j = a_aux p j := fun j => by
      dsimp only [vRow, p']
      have hne1 : 2 + r + p.1 ≠ 1 := by have := p.2; omega
      have hne2 : 2 + r + p.1 ≠ 2 := by have := p.2; omega
      have hnot : ¬(2 + r + p.1 - 3 < r) := by have := p.2; omega
      rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_right hnot]
      congr 1; exact Subtype.ext (by have := p.2; dsimp only; omega)
    simp_rw [heq] at h1
    simpa [C_direct_row, p', ProfilePackage.eval] using h1
  · -- (2) Distinguished subset count on `[u, u + w_len]` with `m_dist * w_len ≤ 1`!
    intro u w_len hw0 hmw
    let S_hit := Finset.univ.filter fun j : Fin n => isDist j = true ∧ u ≤ t j ∧ t j ≤ u + w_len
    by_cases hhit : S_hit = ∅
    · simp only [S_hit] at hhit; rw [hhit, Finset.card_empty, Nat.cast_zero]
      unfold C_direct_dist C_direct_row; positivity
    · -- Clip `[u, u + w_len]` to `[lo, hi] ⊆ [0, 1]` containing all `t j ∈ (0, 1)`!
      let lo : ℝ := max 0 (min 1 u)
      let hi : ℝ := max 0 (min 1 (u + w_len))
      have hlo0 : 0 ≤ lo := le_max_left _ _
      have hhi1 : hi ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hlohi : lo ≤ hi := max_le_max_left 0 (min_le_min_left 1 (by linarith only [hw0]))
      have hlen : hi - lo ≤ w_len := by
        have hhi_le : hi ≤ lo + w_len := by
          refine max_le (by linarith only [hlo0, hw0]) ?_
          by_cases hu1 : 1 ≤ u
          · have hlo1 : lo = 1 := by dsimp only [lo]; rw [min_eq_left hu1, max_eq_right zero_le_one]
            exact (min_le_left _ _).trans (by linarith only [hlo1, hw0])
          · push Not at hu1
            by_cases hu0 : u ≤ 0
            · exact (min_le_right _ _).trans (by linarith only [hu0, hlo0])
            · push Not at hu0
              have hlou : lo = u := by dsimp only [lo]; rw [min_eq_right hu1.le, max_eq_right hu0.le]
              exact (min_le_right _ _).trans (by linarith only [hlou])
        linarith only [hhi_le]
      have ht_01 : ∀ j : Fin n, 0 < t j ∧ t j < 1 := fun j =>
        ⟨lt_of_lt_of_le (by positivity) (ht_end j).1,
          lt_of_le_of_lt (ht_end j).2 (by linarith only [show (0 : ℝ) < 1 / (150000 * (n : ℝ)) by positivity])⟩
      -- Note: `S_hit` could include a point at `t j = u`! At most ONE point can equal `lo` since `t` is injective!
      have hcard_le : (S_hit.card : ℝ) ≤
          ((∑ j : Fin n, (if t j ≤ hi then (1 : ℝ) else 0) * vRow 2 j) -
            (∑ j : Fin n, (if t j ≤ lo then (1 : ℝ) else 0) * vRow 2 j)) + 1 := by
        let S_strict := Finset.univ.filter fun j : Fin n => isDist j = true ∧ lo < t j ∧ t j ≤ hi
        let S_eq := Finset.univ.filter fun j : Fin n => t j = lo
        have hsub : S_hit ⊆ S_strict ∪ S_eq := fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨_, hdj, hu_le, h_uw⟩
          have h01 := ht_01 j
          have hlo_le : lo ≤ t j := max_le h01.1.le (min_le_of_right_le hu_le)
          have h_hi : t j ≤ hi := le_max_of_le_right (le_min h01.2.le h_uw)
          rcases eq_or_lt_of_le hlo_le with heq | hlt
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj, hlt, h_hi⟩)
        have hEq_le1 : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          ht_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hS_strict_eq : (S_strict.card : ℝ) =
            (∑ j : Fin n, (if t j ≤ hi then (1 : ℝ) else 0) * vRow 2 j) -
            (∑ j : Fin n, (if t j ≤ lo then (1 : ℝ) else 0) * vRow 2 j) := by
          rw [← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hv2 : vRow 2 j = if isDist j = true then 1 else 0 := by
            dsimp only [vRow]; rw [dite_eq_right (by decide), dite_eq_left (by decide)]
          rw [hv2]
          by_cases h1 : t j ≤ hi <;> by_cases h2 : t j ≤ lo <;> by_cases hd : isDist j = true
          · simp [h1, h2, hd, not_lt.mpr h2]
          · simp [h1, h2, hd]
          · simp [h1, h2, hd, lt_of_not_ge h2]
          · simp [h1, h2, hd]
          · exfalso; exact h1 (h2.trans hlohi)
          · simp [h1, h2, hd]
          · simp [h1, h2, hd]
          · simp [h1, h2, hd]
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcr : (S_hit.card : ℝ) ≤ (S_strict.card : ℝ) + (S_eq.card : ℝ) := by exact_mod_cast hc
        have heqr : (S_eq.card : ℝ) ≤ 1 := by exact_mod_cast hEq_le1
        linarith only [hcr, heqr, hS_strict_eq]
      have h1 := ht_err hi (hlo0.trans hlohi) hhi1 2
      have h2 := ht_err lo hlo0 (hlohi.trans hhi1) 2
      have hq_diff : ∑ j : Fin n, (q_in.eval j hi - q_in.eval j lo) * vRow 2 j ≤ 2 := by
        have h9 : (10 : ℝ) ^ (-9 : ℤ) ≤ 1 := by norm_num
        calc ∑ j : Fin n, (q_in.eval j hi - q_in.eval j lo) * vRow 2 j
            ≤ ∑ j : Fin n, (2 * w_len) * (if isDist j = true then (1 : ℝ) else 0) := Finset.sum_le_sum fun j _ => by
              have hv2 : vRow 2 j = if isDist j = true then 1 else 0 := by
                dsimp only [vRow]; rw [dite_eq_right (by decide), dite_eq_left (by decide)]
              rw [hv2]
              have hs := (abs_le.mp (q_in.slope_diff_le j hlo0 hlohi hhi1)).2
              have hle : q_in.eval j hi - q_in.eval j lo ≤ 2 * w_len := by nlinarith only [hs, h9, hlen, hlohi]
              by_cases hd : isDist j = true <;> simp [hd, hle]
          _ = 2 * ((m_dist : ℝ) * w_len) := by
              rw [← Finset.mul_sum]; dsimp only [m_dist]; rw [Finset.card_filter, Nat.cast_sum]
              have : ∑ j : Fin n, (if isDist j = true then (1 : ℝ) else 0) = ∑ j : Fin n, ((if isDist j = true then (1 : ℕ) else 0 : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              rw [this]; ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hmw (by norm_num)
          _ = 2 := by ring
      have hdiff_rew : ((∑ j : Fin n, (if t j ≤ hi then (1 : ℝ) else 0) * vRow 2 j) -
            (∑ j : Fin n, (if t j ≤ lo then (1 : ℝ) else 0) * vRow 2 j)) -
          ∑ j : Fin n, (q_in.eval j hi - q_in.eval j lo) * vRow 2 j =
          (∑ j : Fin n, ((if t j ≤ hi then (1 : ℝ) else 0) - q_in.eval j hi) * vRow 2 j) -
          (∑ j : Fin n, ((if t j ≤ lo then (1 : ℝ) else 0) - q_in.eval j lo) * vRow 2 j) := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have hcomb := (abs_le.mp ((abs_sub _ _).trans (add_le_add h1 h2))).2
      change (∑ j : Fin n, ((if t j ≤ hi then (1 : ℝ) else 0) - q_in.eval j hi) * vRow 2 j) -
        (∑ j : Fin n, ((if t j ≤ lo then (1 : ℝ) else 0) - q_in.eval j lo) * vRow 2 j) ≤ _ at hcomb
      rw [← hdiff_rew] at hcomb
      have h212 : ((2 : ℕ+).1 : ℝ) ^ (12 : ℕ) = (2 : ℝ) ^ (12 : ℕ) :=
        congrArg (· ^ (12 : ℕ)) pnat_two_val_real
      rw [h212] at hcomb
      dsimp only [S_hit] at hcard_le
      unfold C_direct_dist C_direct_row at *
      linarith only [hcard_le, hcomb, hq_diff]
  · -- (3) Quotient error lift `w x`!
    intro x hx0 hx1
    refine ⟨hSH _, ?_, ?_, fun hr0 => hS0 hr0 _⟩
    · -- `w x - ∑ (1_{t_j ≤ x} - q_in j x) • v j ∈ K`:
      have hlin : w x = S (coord (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) • v j)) := by
        dsimp only [w]; congr 1; rw [map_sum]; ext c; simp [map_smul, Finset.sum_apply, smul_eq_mul]
      rw [hlin]
      exact hSmod _ (H.sum_mem fun j _ => H.smul_mem _ (hvH j))
    · -- `extStarNorm E (w x) ≤ C_direct_lift * (2 + r)^{15}`!
      have hcoord_err : ∀ c : Fin r,
          |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * coord (v j) c| ≤
            C_direct_row * ((2 + r : ℕ) : ℝ) ^ (12 : ℕ) := fun c => by
        let p' : ℕ+ := ⟨3 + c.1, by omega⟩
        have h1 := ht_err x hx0 hx1 p'
        have heq : ∀ j, vRow p' j = coord (v j) c := fun j => by
          dsimp only [vRow, p']
          have hne1 : 3 + c.1 ≠ 1 := by omega
          have hne2 : 3 + c.1 ≠ 2 := by omega
          have hlt : 3 + c.1 - 3 < r := by have := c.2; omega
          rw [dite_eq_right hne1, dite_eq_right hne2, dite_eq_left hlt]
          exact congrArg (coord (v j)) (Fin.ext (by dsimp only; omega))
        simp_rw [heq] at h1
        have hp_le : (p'.1 : ℝ) ≤ ((2 + r : ℕ) : ℝ) := by dsimp only [p']; have := c.2; exact_mod_cast (show 3 + c.1 ≤ 2 + r by omega)
        calc _ ≤ C_direct_row * (p'.1 : ℝ) ^ 12 := by simpa [C_direct_row, ProfilePackage.eval] using h1
          _ ≤ C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12) (by unfold C_direct_row; positivity)
      have hl2 : l2Norm (fun c : Fin r => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * coord (v j) c) ≤
          Real.sqrt (r : ℝ) * (C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12) := by
        unfold l2Norm l2NormSq
        have hsq : ∑ c : Fin r, (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * coord (v j) c) ^ 2 ≤
            (Real.sqrt (r : ℝ) * (C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12)) ^ 2 := by
          calc _ ≤ ∑ _c : Fin r, (C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12) ^ 2 :=
                Finset.sum_le_sum fun c _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_err c) 2
            _ = (r : ℝ) * (C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = _ := by rw [mul_pow (Real.sqrt (r : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by unfold C_direct_row; positivity))
      have hr_le : (r : ℝ) ≤ ((2 + r : ℕ) : ℝ) ^ (3 : ℕ) := by
        have h1 : (r : ℝ) ≤ ((2 + r : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 + r by omega)
        have h2 : (1 : ℝ) ≤ ((2 + r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 + r by omega)
        exact h1.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ h2 (by norm_num)))
      calc extStarNorm E (w x)
          ≤ 2 * Real.sqrt (r : ℝ) * l2Norm (fun c : Fin r => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in.eval j x) * coord (v j) c) := hS_norm _
        _ ≤ 2 * Real.sqrt (r : ℝ) * (Real.sqrt (r : ℝ) * (C_direct_row * ((2 + r : ℕ) : ℝ) ^ 12)) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = (2 * C_direct_row) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * ((2 + r : ℕ) : ℝ) ^ 12 := by ring
        _ = C_direct_lift * (r : ℝ) * ((2 + r : ℕ) : ℝ) ^ 12 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; rfl
        _ ≤ C_direct_lift * ((2 + r : ℕ) : ℝ) ^ 3 * ((2 + r : ℕ) : ℝ) ^ 12 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by unfold C_direct_lift C_direct_row; positivity)) (by positivity)
        _ = C_direct_lift * ((2 + r : ℕ) : ℝ) ^ 15 := by ring

/-! ### Part 2: Slow-End Clipping Before a Subdivision (`eq:clipped`–`eq:clipping`, Section 11.1) -/

/-- Absolute constant for clipping cell count (`4 * C_direct_row + 4`). -/
def C_clip_l1 : ℝ := 4 * C_direct_row + 4

/-- Helper for `small_band_clip` branch (F): bounded-1-norm quotient identity `eq:clipping` in `currBlk`. -/
private lemma small_band_clip_quotient {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (bandCols F : Finset (Fin n))
    (hband_eq : bandCols = Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups)
    (hF_sub : F ⊆ bandCols)
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (tF : Fin n → ℝ)
    (htF_01 : ∀ j ∈ F, 0 < tF j ∧ tF j < 1)
    (htF_cnt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |∑ j ∈ F, ((if tF j ≤ t then (1 : ℝ) else 0) - qTilde.eval j t)| ≤ C_direct_row)
    (a : ℤ) (hclipped : (F.card : ℝ) * bandMeshLam q a ≤ 4 * (bandM q) ^ (-50 : ℝ))
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hF_Ru_l1 :
      let currBlk : Finset (Fin data.k) := Finset.univ.filter fun b => data.blockOf b ∈ (D.bands β).groups
      let j_lam : ℕ := bandMeshExpLam q a
      let zF : ℝ → Fin data.k → ℝ := fun t b => ∑ j ∈ F, ((if tF j ≤ t then (1 : ℝ) else 0) - qTilde.eval j t) * data.Z b j
      let uClip : ℝ → Fin data.k → ℝ := fun t b =>
        if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) t else 0
      ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'| ≤ (bandM q) ^ (-550 : ℝ)) :
    let currBlk : Finset (Fin data.k) := Finset.univ.filter fun b => data.blockOf b ∈ (D.bands β).groups
    let j_lam : ℕ := bandMeshExpLam q a
    let zF : ℝ → Fin data.k → ℝ := fun t b => ∑ j ∈ F, ((if tF j ≤ t then (1 : ℝ) else 0) - qTilde.eval j t) * data.Z b j
    let uClip : ℝ → Fin data.k → ℝ := fun t b =>
      if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) t else 0
    ∃ cClip : Fin n → ℝ,
      (∀ j, j ∉ F → cClip j = 0) ∧
      (∑ j ∈ F, |cClip j| ≤ C_clip_l1) ∧
      ∀ b ∈ currBlk,
        zF x b - ∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j =
          ∑ j ∈ F, cClip j * data.Z b j := by
  classical
  intro currBlk j_lam zF uClip
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  let lam_a : ℝ := bandMeshLam q a
  have hlam_pos : 0 < lam_a := by dsimp only [lam_a]; rw [bandMeshLam_eq_dyadic]; positivity
  have hM1_200 : (bandM q) ^ (-200 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (-200 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
  have hZR_band : ∀ b ∈ currBlk, ∑ j ∈ bandCols, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j = uClip x b := fun b hb => by
    have hfull : ∑ j ∈ bandCols, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j =
        ∑ j : Fin n, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j := by
      refine Finset.sum_subset (Finset.subset_univ bandCols) fun j _ hj => ?_
      have h0 : ∑ b' ∈ currBlk, data.R j b' * uClip x b' = 0 := Finset.sum_eq_zero fun b' hb' => by
        have hne : data.blockOf b' ≠ data.groupOf j := fun h => hj (by rw [hband_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp hb').2⟩)
        rw [data.R_block_diag j b' hne, zero_mul]
      rw [h0, zero_mul]
    rw [hfull]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hterm : ∀ b' ∈ currBlk, ∑ j : Fin n, data.R j b' * uClip x b' * data.Z b j = (if b = b' then 1 else 0) * uClip x b' := fun b' _ => by
      rw [← data.ZR_id b b', Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hterm]; simp [hb]
  let cCell : Fin n → ℝ := fun j =>
    if j ∈ F then
      ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) -
      ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * ((if tF j ≤ dyadicNode j_lam k then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam k))
    else 0
  let cClip : Fin n → ℝ := fun j =>
    if j ∈ F then cCell j + ∑ b' ∈ currBlk, data.R j b' * uClip x b' else 0
  have hzF0 : ∀ j ∈ F, ((if tF j ≤ 0 then (1 : ℝ) else 0) - qTilde.eval j 0) = 0 := fun j hj => by
    rw [qTilde.eval_zero, ite_eq_right (not_le.mpr (htF_01 j hj).1), sub_self]
  have hzF1 : ∀ j ∈ F, ((if tF j ≤ 1 then (1 : ℝ) else 0) - qTilde.eval j 1) = 0 := fun j hj => by
    rw [qTilde.eval_one, ite_eq_left (htF_01 j hj).2.le, sub_self]
  have hcCell_l1 : ∑ j ∈ F, |cCell j| ≤ 4 * C_direct_row + 3 := by
    have hcell : ∃ (u_c v_c θ : ℝ), 0 ≤ u_c ∧ u_c ≤ x ∧ x ≤ v_c ∧ v_c ≤ 1 ∧ v_c - u_c = lam_a ∧
        0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * u_c + θ * v_c = x ∧
        ∀ j ∈ F, cCell j = ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) -
          ((1 - θ) * ((if tF j ≤ u_c then (1 : ℝ) else 0) - qTilde.eval j u_c) +
            θ * ((if tF j ≤ v_c then (1 : ℝ) else 0) - qTilde.eval j v_c)) := by
      have hlam_eq2 : lam_a = 1 / (2 ^ j_lam : ℝ) := by dsimp only [lam_a, j_lam]; rw [bandMeshLam_eq_dyadic, zpow_neg, zpow_natCast, one_div]
      have hm_pos : (0 : ℝ) < (2 ^ j_lam : ℝ) := by positivity
      rcases eq_or_lt_of_le hx1 with rfl | hlt1
      · have h1_2j : (1 : ℝ) ≤ (2 ^ j_lam : ℝ) := by exact_mod_cast Nat.one_le_pow j_lam 2 (by decide)
        refine ⟨1 - lam_a, 1, 1, by rw [hlam_eq2, sub_nonneg, div_le_one hm_pos]; exact h1_2j,
          by linarith only [hlam_pos], le_rfl, le_rfl, by ring, zero_le_one, le_rfl, by ring, fun j hj => ?_⟩
        dsimp only [cCell]; rw [ite_eq_left hj, hzF1 j hj]
        have hwt1 : ∑ k : Fin (2 ^ j_lam), hatWeight j_lam 1 k * ((if tF j ≤ dyadicNode j_lam k then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam k)) = 0 := by
          unfold hatWeight; have hl : leftCellIdx j_lam 1 = ⟨0, pow_pos (by decide) j_lam⟩ := by ext; simp [leftCellIdx]
          have hf : cellFrac j_lam 1 = 0 := by simp [cellFrac]
          simp [hl, hf, dyadicNode, hzF0 j hj]
        rw [hwt1]; ring
      · let kl := leftCellIdx j_lam x
        let u_c := (kl.1 : ℝ) / (2 ^ j_lam : ℝ)
        let v_c := ((kl.1 + 1 : ℕ) : ℝ) / (2 ^ j_lam : ℝ)
        let θ := cellFrac j_lam x
        have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hlt1⟩
        have hk_eq : (kl.1 : ℝ) + θ = x * (2 ^ j_lam : ℝ) := by
          dsimp only [kl, θ, leftCellIdx, cellFrac]; rw [hfr]
          have hcast : ((Int.toNat ⌊x * ((2 ^ j_lam : ℕ) : ℝ)⌋ : ℕ) : ℝ) = (⌊x * ((2 ^ j_lam : ℕ) : ℝ)⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hx0 (by positivity)))
          rw [hcast]; have := Int.fract_add_floor (x * ((2 ^ j_lam : ℕ) : ℝ)); push_cast at this ⊢; linarith only [this]
        refine ⟨u_c, v_c, θ, div_nonneg (Nat.cast_nonneg _) hm_pos.le,
          by dsimp only [u_c]; rw [div_le_iff₀ hm_pos]; linarith only [hk_eq, cellFrac_nonneg j_lam x],
          by dsimp only [v_c]; rw [le_div_iff₀ hm_pos]; push_cast; linarith only [hk_eq, cellFrac_lt_one j_lam x],
          by dsimp only [v_c]; exact (div_le_one hm_pos).mpr (by exact_mod_cast kl.2),
          by dsimp only [u_c, v_c]; rw [hlam_eq2]; push_cast; field_simp [hm_pos.ne']; ring,
          cellFrac_nonneg j_lam x, (cellFrac_lt_one j_lam x).le,
          by dsimp only [u_c, v_c]; push_cast; field_simp [hm_pos.ne']; linarith only [hk_eq],
          fun j hj => ?_⟩
        dsimp only [cCell]; rw [ite_eq_left hj]
        have hhat : ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * ((if tF j ≤ dyadicNode j_lam k then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam k)) =
            (1 - θ) * ((if tF j ≤ dyadicNode j_lam kl then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam kl)) +
            θ * ((if tF j ≤ dyadicNode j_lam (rightCellIdx j_lam x) then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam (rightCellIdx j_lam x))) := by
          unfold hatWeight; simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
        rw [hhat]
        have hu_eq : dyadicNode j_lam kl = u_c := rfl
        rw [hu_eq]
        congr 2; congr 1
        by_cases htop : kl.1 + 1 < 2 ^ j_lam
        · have hv_eq : dyadicNode j_lam (rightCellIdx j_lam x) = v_c := by
            unfold dyadicNode rightCellIdx; dsimp only [v_c, kl]; rw [Nat.mod_eq_of_lt htop]
          rw [hv_eq]
        · have htop_eq : kl.1 + 1 = 2 ^ j_lam := by have := kl.2; omega
          have hv1 : v_c = 1 := by dsimp only [v_c]; rw [htop_eq]; push_cast; exact div_self hm_pos.ne'
          have hr0 : dyadicNode j_lam (rightCellIdx j_lam x) = 0 := by
            unfold dyadicNode rightCellIdx; dsimp only [kl]; rw [htop_eq, Nat.mod_self]; simp
          rw [hv1, hr0, hzF0 j hj, hzF1 j hj]
    obtain ⟨u_c, v_c, θ, hu0, hux, hxv, hv1, hlen, hθ0, hθ1, _, hcCell_eq⟩ := hcell
    have hind_bd : ∀ j ∈ F,
        |(if tF j ≤ x then (1 : ℝ) else 0) - ((1 - θ) * (if tF j ≤ u_c then (1 : ℝ) else 0) + θ * (if tF j ≤ v_c then (1 : ℝ) else 0))| ≤
        if u_c < tF j ∧ tF j ≤ v_c then (1 : ℝ) else 0 := fun j _ => by
      by_cases hu : tF j ≤ u_c
      · have hx : tF j ≤ x := hu.trans hux
        have hv : tF j ≤ v_c := hx.trans hxv
        simp [hu, hx, hv, not_lt.mpr hu]
      · by_cases hv : tF j ≤ v_c
        · have hgt : u_c < tF j := lt_of_not_ge hu
          rw [ite_eq_right hu, ite_eq_left hv, mul_zero, zero_add, mul_one,
            ite_eq_left (⟨hgt, hv⟩ : u_c < tF j ∧ tF j ≤ v_c)]
          by_cases hx : tF j ≤ x
          · rw [ite_eq_left hx, abs_of_nonneg (by linarith only [hθ1])]; linarith only [hθ0]
          · rw [ite_eq_right hx, zero_sub, abs_neg, abs_of_nonneg hθ0]; exact hθ1
        · have hx : ¬(tF j ≤ x) := fun h => hv (h.trans hxv)
          simp [hu, hx, hv]
    have hq_bd : ∀ j ∈ F,
        |(1 - θ) * qTilde.eval j u_c + θ * qTilde.eval j v_c - qTilde.eval j x| ≤ 4 * lam_a := fun j _ => by
      have hs1 := qTilde.slope_diff_le j hu0 hux (hxv.trans hv1)
      have hs2 := qTilde.slope_diff_le j (hu0.trans hux) hxv hv1
      have hrew : (1 - θ) * qTilde.eval j u_c + θ * qTilde.eval j v_c - qTilde.eval j x =
          -(1 - θ) * (qTilde.eval j x - qTilde.eval j u_c) + θ * (qTilde.eval j v_c - qTilde.eval j x) := by ring
      rw [hrew]
      have hd1 : |qTilde.eval j x - qTilde.eval j u_c| ≤ 2 * lam_a := by
        have h1a := (abs_le.mp hs1).1; have h1b := (abs_le.mp hs1).2
        rw [abs_le]; constructor <;> nlinarith only [h1a, h1b, hM1_200, hux, hxv, hlen]
      have hd2 : |qTilde.eval j v_c - qTilde.eval j x| ≤ 2 * lam_a := by
        have h2a := (abs_le.mp hs2).1; have h2b := (abs_le.mp hs2).2
        rw [abs_le]; constructor <;> nlinarith only [h2a, h2b, hM1_200, hux, hxv, hlen]
      calc |-(1 - θ) * (qTilde.eval j x - qTilde.eval j u_c) + θ * (qTilde.eval j v_c - qTilde.eval j x)|
          ≤ (1 - θ) * |qTilde.eval j x - qTilde.eval j u_c| + θ * |qTilde.eval j v_c - qTilde.eval j x| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [hθ1]), abs_mul, abs_of_nonneg hθ0])
        _ ≤ (1 - θ) * (2 * lam_a) + θ * (2 * lam_a) := add_le_add (mul_le_mul_of_nonneg_left hd1 (by linarith only [hθ1])) (mul_le_mul_of_nonneg_left hd2 hθ0)
        _ = 2 * lam_a := by ring
        _ ≤ 4 * lam_a := by linarith only [hlam_pos]
    have hcell_cnt : ((F.filter fun j => u_c < tF j ∧ tF j ≤ v_c).card : ℝ) ≤ 2 * C_direct_row + 2 := by
      have h1 := htF_cnt v_c (hu0.trans (hux.trans hxv)) hv1
      have h2 := htF_cnt u_c hu0 (hux.trans (hxv.trans hv1))
      have hcnt_eq : ((F.filter fun j => u_c < tF j ∧ tF j ≤ v_c).card : ℝ) =
          (∑ j ∈ F, if tF j ≤ v_c then (1 : ℝ) else 0) - (∑ j ∈ F, if tF j ≤ u_c then (1 : ℝ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases ha : tF j ≤ u_c <;> by_cases hb : tF j ≤ v_c
        · simp [ha, hb, not_lt.mpr ha]
        · exfalso; exact hb (ha.trans (hux.trans hxv))
        · simp [ha, hb, lt_of_not_ge ha]
        · simp [ha, hb]
      have hq_tot : ∑ j ∈ F, (qTilde.eval j v_c - qTilde.eval j u_c) ≤ 1 := by
        have hM50 : 8 * (bandM q) ^ (-50 : ℝ) ≤ 1 := by
          have hM8 : (8 : ℝ) ≤ (bandM q) ^ (50 : ℝ) := by
            have hM2 : (2 : ℝ) ≤ bandM q := by
              unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
            calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              _ ≤ (bandM q) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 3
              _ = (bandM q) ^ (3 : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (bandM q) ^ (50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
          rw [Real.rpow_neg hM_pos.le, mul_inv_le_iff₀ (by positivity), one_mul]; exact hM8
        calc ∑ j ∈ F, (qTilde.eval j v_c - qTilde.eval j u_c) ≤ ∑ _j ∈ F, 2 * lam_a :=
              Finset.sum_le_sum fun j _ => by
                have hs := (abs_le.mp (qTilde.slope_diff_le j hu0 (hux.trans hxv) hv1)).2
                nlinarith only [hs, hM1_200, hlen, hlam_pos]
          _ = 2 * ((F.card : ℝ) * lam_a) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * (4 * (bandM q) ^ (-50 : ℝ)) := mul_le_mul_of_nonneg_left hclipped (by norm_num)
          _ = 8 * (bandM q) ^ (-50 : ℝ) := by ring
          _ ≤ 1 := hM50
      have hrew : ((∑ j ∈ F, if tF j ≤ v_c then (1 : ℝ) else 0) - (∑ j ∈ F, if tF j ≤ u_c then (1 : ℝ) else 0)) -
          ∑ j ∈ F, (qTilde.eval j v_c - qTilde.eval j u_c) =
          (∑ j ∈ F, ((if tF j ≤ v_c then (1 : ℝ) else 0) - qTilde.eval j v_c)) -
          (∑ j ∈ F, ((if tF j ≤ u_c then (1 : ℝ) else 0) - qTilde.eval j u_c)) := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have hcomb := (abs_le.mp ((abs_sub _ _).trans (add_le_add h1 h2))).2
      rw [← hrew] at hcomb
      rw [hcnt_eq]; linarith only [hcomb, hq_tot]
    have h4mF : 4 * ((F.card : ℝ) * lam_a) ≤ 1 := by
      have hM16 : 16 * (bandM q) ^ (-50 : ℝ) ≤ 1 := by
        have hM2 : (2 : ℝ) ≤ bandM q := by
          unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
        rw [Real.rpow_neg hM_pos.le, mul_inv_le_iff₀ (by positivity), one_mul]
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (bandM q) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 4
          _ = (bandM q) ^ (4 : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (bandM q) ^ (50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hclipped (by norm_num : (0 : ℝ) ≤ 4), hM16]
    calc ∑ j ∈ F, |cCell j|
        ≤ ∑ j ∈ F, ((if u_c < tF j ∧ tF j ≤ v_c then (1 : ℝ) else 0) + 4 * lam_a) := Finset.sum_le_sum fun j hj => by
          rw [hcCell_eq j hj]
          have hrew : ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) -
                ((1 - θ) * ((if tF j ≤ u_c then (1 : ℝ) else 0) - qTilde.eval j u_c) + θ * ((if tF j ≤ v_c then (1 : ℝ) else 0) - qTilde.eval j v_c)) =
              ((if tF j ≤ x then (1 : ℝ) else 0) - ((1 - θ) * (if tF j ≤ u_c then (1 : ℝ) else 0) + θ * (if tF j ≤ v_c then (1 : ℝ) else 0))) +
              ((1 - θ) * qTilde.eval j u_c + θ * qTilde.eval j v_c - qTilde.eval j x) := by ring
          rw [hrew]; exact (abs_add_le _ _).trans (add_le_add (hind_bd j hj) (hq_bd j hj))
      _ = ((F.filter fun j => u_c < tF j ∧ tF j ≤ v_c).card : ℝ) + 4 * ((F.card : ℝ) * lam_a) := by
          rw [Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum, Finset.sum_const, nsmul_eq_mul]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          · ring
      _ ≤ (2 * C_direct_row + 2) + 1 := add_le_add hcell_cnt h4mF
      _ ≤ 4 * C_direct_row + 3 := by unfold C_direct_row; linarith only []
  refine ⟨cClip, fun j hj => by simp [cClip, hj], ?_, ?_⟩
  · have hM1 : (bandM q) ^ (-550 : ℝ) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (-550 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
    calc ∑ j ∈ F, |cClip j| ≤ (∑ j ∈ F, |cCell j|) + ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'| := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j hj => by dsimp only [cClip]; rw [ite_eq_left hj]; exact abs_add_le _ _
      _ ≤ (4 * C_direct_row + 3) + 1 := add_le_add hcCell_l1 (hF_Ru_l1.trans hM1)
      _ = C_clip_l1 := by unfold C_clip_l1; ring
  · intro b hb
    have hdiff_F : ∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j =
        uClip x b - ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j := by
      have h1 := Finset.sum_sdiff hF_sub (f := fun j => (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j)
      rw [hZR_band b hb] at h1; linarith only [h1]
    have hcCell_Z : ∑ j ∈ F, cCell j * data.Z b j = zF x b - uClip x b := by
      have h0_eq : zF (dyadicNode j_lam ⟨0, pow_pos (by decide) j_lam⟩) b = 0 := by
        have h0 : dyadicNode j_lam ⟨0, pow_pos (by decide) j_lam⟩ = 0 := by simp [dyadicNode]
        rw [h0]; dsimp only [zF]; exact Finset.sum_eq_zero fun j hj => by rw [hzF0 j hj, zero_mul]
      dsimp only [uClip]; rw [ite_eq_left hb]
      unfold hatCtrlScalar; simp_rw [h0_eq, sub_zero, zF]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [cCell]; rw [ite_eq_left hj, sub_mul]; congr 1
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff_F, sub_sub_eq_add_sub, add_sub_right_comm, ← hcCell_Z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [cClip]; rw [ite_eq_left hj, add_mul]

/-- Helper for `small_band_clip` branch (E): `eq:omitted` (`Z` and `E^0` norms `≤ M^{-500}`) and
auxiliary row shift `≤ T^5` on `bandCols \ F`. -/
private lemma small_band_clip_omitted {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (currBlk : Finset (Fin data.k)) (bandCols F : Finset (Fin n))
    (uClipX : Fin data.k → ℝ)
    (huClip_l2 : l2Norm uClipX ≤ 2 * (bandT q) ^ (3 : ℝ))
    (hF_Ru_l1 : ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| ≤ (bandM q) ^ (-550 : ℝ)) :
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    l2Norm (fun b : Fin data.k => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * data.Z b j) +
    l2Norm (fun c : Fin q => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * E0 c j) ≤ (bandM q) ^ (-500 : ℝ) ∧
    (∀ f : Fin n → ℝ, (∀ j, |f j| ≤ 1) →
      |∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * f j| ≤ (bandT q) ^ (5 : ℝ)) := by
  classical
  intro E0
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h2 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    exact (by norm_num : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hZ_abs : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ Zsc := fun b j => by
    have h1 := Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hsq : (data.Z b j) ^ 2 ≤ Zsc ^ 2 :=
      h1.trans ((data.Z_full_norm j).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
  have hE0_abs : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hε_pos : 0 < bandEps q := (eq_ranktree_preconds hq).1
    have hd_p : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hd_p, div_le_one hd_p]
    have h1 := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have hsq : (data.E c j) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 :=
      h1.trans ((data.E_norm j).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd_p.le] at hrt
  constructor
  · have hZ_om : l2Norm (fun b : Fin data.k => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * data.Z b j) ≤
        Real.sqrt (data.k : ℝ) * Zsc * (bandM q) ^ (-550 : ℝ) := by
      have hcoord : ∀ b : Fin data.k, |∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * data.Z b j| ≤ Zsc * (bandM q) ^ (-550 : ℝ) := fun b => by
        calc _ ≤ ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| * Zsc :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ_abs b j) (abs_nonneg _))
          _ = Zsc * ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ Zsc * (bandM q) ^ (-550 : ℝ) := mul_le_mul_of_nonneg_left hF_Ru_l1 hZsc_pos.le
      unfold l2Norm l2NormSq
      have hsq : ∑ b : Fin data.k, (∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * data.Z b j) ^ 2 ≤
          (Real.sqrt (data.k : ℝ) * Zsc * (bandM q) ^ (-550 : ℝ)) ^ 2 := by
        calc _ ≤ ∑ _b : Fin data.k, (Zsc * (bandM q) ^ (-550 : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
          _ = (data.k : ℝ) * (Zsc * (bandM q) ^ (-550 : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = _ := by dsimp only [Zsc]; simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hZsc_pos.le) (by positivity)))
    have hE_om : l2Norm (fun c : Fin q => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * E0 c j) ≤
        Real.sqrt (q : ℝ) * (bandM q) ^ (-550 : ℝ) := by
      have hcoord : ∀ c : Fin q, |∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * E0 c j| ≤ (bandM q) ^ (-550 : ℝ) := fun c =>
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hE0_abs c j) (abs_nonneg _)).trans_eq (mul_one _))).trans hF_Ru_l1
      unfold l2Norm l2NormSq
      have hsq : ∑ c : Fin q, (∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * E0 c j) ^ 2 ≤
          (Real.sqrt (q : ℝ) * (bandM q) ^ (-550 : ℝ)) ^ 2 := by
        calc _ ≤ ∑ _c : Fin q, ((bandM q) ^ (-550 : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun c _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord c) 2
          _ = (q : ℝ) * ((bandM q) ^ (-550 : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = _ := by rw [mul_pow (Real.sqrt (q : ℝ)), Real.sq_sqrt hq_pos.le]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hcoef : Real.sqrt (data.k : ℝ) * Zsc + Real.sqrt (q : ℝ) ≤ (bandM q) ^ (50 : ℝ) := by
      have hrtk : Real.sqrt (data.k : ℝ) ≤ 2 * (q : ℝ) := by
        have hkr : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
        exact (Real.sqrt_le_sqrt (by nlinarith only [hkr, hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      have h16 : (16 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      have h1 : Real.sqrt (data.k : ℝ) * Zsc + Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ (3 : ℝ) * bandT q := by
        have hZ1 : 1 ≤ bandT q := (by norm_num : (1 : ℝ) ≤ 2).trans (eq_ranktree_preconds hq).2.2.1
        have h1' : Real.sqrt (data.k : ℝ) * Zsc ≤ 8 * (q : ℝ) * (q : ℝ) * bandT q := by
          have := mul_le_mul hrtk (by dsimp only [Zsc]; exact mul_le_mul_of_nonneg_left hrtq (by positivity) : Zsc ≤ 4 * bandT q * (q : ℝ)) hZsc_pos.le (by positivity)
          linarith only [this]
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hq3 : (q : ℝ) ^ (3 : ℕ) = (q : ℝ) * (q : ℝ) * (q : ℝ) := by ring
        rw [hq3]
        have h16' : 8 * (q : ℝ) * (q : ℝ) * bandT q + (q : ℝ) ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * bandT q := by
          have hq2_ge : (q : ℝ) ≤ (q : ℝ) * (q : ℝ) * bandT q := by nlinarith only [hq_big, hZ1]
          have h9 : 9 * ((q : ℝ) * (q : ℝ) * bandT q) ≤ (q : ℝ) * ((q : ℝ) * (q : ℝ) * bandT q) :=
            mul_le_mul_of_nonneg_right (by linarith only [hq_big]) (by positivity)
          linarith only [hq2_ge, h9]
        linarith only [h1', hrtq, h16']
      exact h1.trans ((mul_le_mul_of_nonneg_right (hHier.1 3 (by norm_num) (by norm_num)) hT_pos.le).trans
        ((by rw [← sq, ← Real.rpow_natCast]; exact hHier.2.1 2 (by norm_num) (by norm_num) : bandT q * bandT q ≤ bandM q).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
    calc _ ≤ (Real.sqrt (data.k : ℝ) * Zsc + Real.sqrt (q : ℝ)) * (bandM q) ^ (-550 : ℝ) := by linarith only [hZ_om, hE_om]
      _ ≤ (bandM q) ^ (50 : ℝ) * (bandM q) ^ (-550 : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (bandM q) ^ (-500 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
  · intro f hf1
    have htot_l1 : ∑ j : Fin n, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| ≤ (data.m : ℝ) * (2 * (bandT q) ^ (3 : ℝ)) := by
      have hpart : ∑ j : Fin n, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| =
          ∑ g : Fin data.m, ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j = g), |∑ b' ∈ currBlk, data.R j b' * uClipX b'| := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := data.groupOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hpart]
      calc _ ≤ ∑ _g : Fin data.m, 2 * (bandT q) ^ (3 : ℝ) := Finset.sum_le_sum fun g _ => by
            let ug : Fin data.k → ℝ := fun b' => if b' ∈ currBlk ∧ data.blockOf b' = g then uClipX b' else 0
            have hl2_ug : l2Norm ug ≤ 2 * (bandT q) ^ (3 : ℝ) :=
              (by unfold l2Norm l2NormSq; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun b' _ => by dsimp only [ug]; split_ifs; exact le_rfl; simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _) : l2Norm ug ≤ l2Norm uClipX).trans huClip_l2
            have h1 := (data.R_l1 g ug (fun b' hb' => by simp [ug, hb'])).trans hl2_ug
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j = g), |∑ b' ∈ currBlk, data.R j b' * uClipX b'|
                = ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j = g), |∑ b' : Fin data.k, data.R j b' * ug b'| :=
                  Finset.sum_congr rfl fun j hj => by
                    congr 1; rw [← Finset.sum_subset (Finset.subset_univ currBlk) fun b' _ hb' => by simp [ug, hb']]
                    refine Finset.sum_congr rfl fun b' hb' => ?_
                    by_cases hbg : data.blockOf b' = g
                    · simp [ug, hb', hbg]
                    · dsimp only [ug]; rw [ite_eq_right (by tauto), mul_zero, data.R_block_diag j b' (by rw [(Finset.mem_filter.mp hj).2]; exact hbg), zero_mul]
              _ ≤ ∑ j : Fin n, |∑ b' : Fin data.k, data.R j b' * ug b'| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
              _ ≤ 2 * (bandT q) ^ (3 : ℝ) := h1
        _ = (data.m : ℝ) * (2 * (bandT q) ^ (3 : ℝ)) := by simp
    have hm_le : (data.m : ℝ) * 2 ≤ (bandT q) ^ (2 : ℝ) := by
      have h1 : data.m ≤ 3 * data.k + 2 := data.m_le
      have h2 : (data.m : ℝ) * 2 ≤ (q : ℝ) ^ (2 : ℝ) := by
        have : (data.m : ℝ) ≤ 6 * (q : ℝ) + 2 := by exact_mod_cast (show data.m ≤ 6 * q + 2 by omega)
        rw [Real.rpow_two]; nlinarith only [this, hq_big]
      exact h2.trans ((hHier.1 2 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num))))
    calc |∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClipX b') * f j|
        ≤ ∑ j ∈ bandCols \ F, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hf1 j) (abs_nonneg _)).trans_eq (mul_one _))
      _ ≤ ∑ j : Fin n, |∑ b' ∈ currBlk, data.R j b' * uClipX b'| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ ((data.m : ℝ) * 2) * (bandT q) ^ (3 : ℝ) := by linarith only [htot_l1]
      _ ≤ (bandT q) ^ (2 : ℝ) * (bandT q) ^ (3 : ℝ) := mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (bandT q) ^ (5 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num

/-- **Slow-End Clipping Before a Child Subdivision (`small_band_clip`, Section 11.1, `eq:clipped`–`eq:clipping`)**:
on a small band `β` (dimension `r < 2 * bandB q`, `IsLargeBandDim r`, columns `bandCols`) of a parent
at `IsLargeBandDim q`, given `childData` (a `TwoClassExtraction` at dimension `r` on `bandCols`),
parent matrices `(data.Z, data.R, data.E)` and profiles `qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ))`
(whose slow-end mesh is `lam_a = bandMeshLam q a` and `h_a = bandMeshH q a`, with every parent group `i` in `β`
having `(data.nPre i : ℝ) * lam_a ≥ M(q)^{600}` when `h_a < 1`!):
1. Discards `F := if h_a = 1 then ∅ else {j ∈ bandCols | childData.nPre (childData.groupOf j) < M(q)^{-50} / lam_a}`:
   proves **`(F.card : ℝ) * lam_a ≤ 4 * M(q)^{-50}` (`eq:clipped`)** and that every retained column `j ∈ bandCols \ F`
   has child first spacing `M(r)^{1001 + W(r)} / childData.nPre (childData.groupOf j) ≤ h_a`!
2. Assigns `F` via `lem_support` against `qTilde` (with count, parent slow count, `Z/(4 T √q)`, `E^0`, `a_aux`),
   getting `t_F` with `l2Norm (z_F x) ≤ T(q)^3`, `E^0` errors `≤ q^{30}`, aux error `≤ q^{30} p^{12}`,
   and slow count on `[u, u + w]` (`m_slow_F * w ≤ 1`) `≤ C_direct_dist`.
3. Forms `u(x) := Π_{currBlk} (hatInterpDyadic (bandMeshExpLam q a) z_F x)` and adjusted profiles
   `q'_j(x) := qTilde_j(x) - ∑_{b ∈ currBlk} data.R j b * u_b(x)` (`eq:reassign`) on `bandCols \ F`:
   - `q'` forms a valid child **`ProfilePackage n_ret ((bandD r) ^ (-100 : ℝ))`** (`eq:incoming` at dimension `r`!)!
   - Omitted effect on `F` (`eq:omitted`):
     `l2Norm (∑_{j ∈ F} (R u)_j • Z_j) + l2Norm (∑_{j ∈ F} (R u)_j • E^0_j) ≤ (bandM q) ^ (-500 : ℝ)`
     and `|∑_{j ∈ bandCols \ F} (R u)_j * f j| ≤ (bandT q) ^ 5` for any `|f| ≤ 1`!
   - **Clipping quotient identity (`eq:clipping`)**: at EVERY `x ∈ [0, 1]`, for every `b ∈ currBlk`,
     `z_F b x + ∑_{j ∈ bandCols \ F} (q'_j(x) - qTilde_j(x)) * Z b j = ∑_{j ∈ F} cClip j * Z b j`
     with **`∑_{j ∈ F} |cClip j| ≤ C_clip_l1`** (a bounded-1-norm linear combination of actual columns of `F`!)! -/

theorem small_band_clip {q r n n_b : ℕ} (hq : IsLargeBandDim q) (hr : IsLargeBandDim r) (hr_lt : r < 2 * bandB q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (bandCols : Finset (Fin n)) (hband_eq : bandCols = Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups)
    (hnb_eq : bandCols.card = n_b) (eBand : Fin n_b ↪ Fin n) (heBand_img : Finset.univ.image eBand = bandCols)
    {X_child : Fin n_b → Fin r → ℝ} {cls_child : Fin n_b → Fin 2}
    (childData : TwoClassExtraction r n_b (bandEps r) (bandT r) (bandP r) X_child cls_child)
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (isSlow : Fin n → Bool) (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1) :
    let a : ℤ := (D.bands β).winStart
    let h_a : ℝ := bandMeshH q a
    let lam_a : ℝ := bandMeshLam q a
    let j_lam : ℕ := bandMeshExpLam q a
    let currBlk : Finset (Fin data.k) := Finset.univ.filter fun b => data.blockOf b ∈ (D.bands β).groups
    let F_idx : Finset (Fin n_b) :=
      if h_a = 1 then ∅
      else Finset.univ.filter fun u : Fin n_b => (childData.nPre (childData.groupOf u) : ℝ) < (bandM q) ^ (-50 : ℝ) / lam_a
    let F : Finset (Fin n) := F_idx.image eBand
    let retIdx : Finset (Fin n_b) := Finset.univ \ F_idx
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    -- (1) `eq:clipped` and child first-spacing `≤ h_a`:
    (F.card : ℝ) * lam_a ≤ 4 * (bandM q) ^ (-50 : ℝ) ∧
    (∀ u ∈ retIdx, (bandM r) ^ ((1001 + bandW r : ℕ) : ℝ) / (childData.nPre (childData.groupOf u) : ℝ) ≤ h_a ∨ h_a = 1) ∧
    -- (2) Assignment of `F`, adjusted child profiles `q'` (`eq:reassign`), `eq:omitted`, and `eq:clipping`:
    ∃ (tF : Fin n → ℝ) (qPrime : ProfilePackage retIdx.card ((bandD r) ^ (-100 : ℝ))),
      let eRet : Fin retIdx.card ↪ Fin n_b := (retIdx.orderEmbOfFin rfl).toEmbedding
      let zF : ℝ → Fin data.k → ℝ := fun x b => ∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j
      let uClip : ℝ → Fin data.k → ℝ := fun x b =>
        if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) x else 0
      -- `tF` spacing & candidate set on `F`:
      (F.Nonempty →
        (∀ j ∈ F, tF j ∈ profileCandidateSet F.card ∅) ∧
        (∀ j ∈ F, 1 / (150000 * (F.card : ℝ)) ≤ tF j ∧ tF j ≤ 1 - 1 / (150000 * (F.card : ℝ))) ∧
        (∀ j₁ ∈ F, ∀ j₂ ∈ F, j₁ ≠ j₂ → 1 / (150000 * (F.card : ℝ)) ≤ |tF j₁ - tF j₂|)) ∧
      -- `tF` raw bounds (`|z_F|_2 ≤ T^3`, `E^0 ≤ q^{30}`, aux `≤ q^{30} p^{12}`, slow count):
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (zF x) ≤ (bandT q) ^ (3 : ℝ) ∧
        (∀ c : Fin q, |∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j| ≤ (q : ℝ) ^ (30 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j| ≤ (q : ℝ) ^ (30 : ℕ) * (p.1 : ℝ) ^ 12)) ∧
      (∀ u w_len : ℝ, 0 ≤ w_len → ((F.filter fun j => isSlow j = true).card : ℝ) * w_len ≤ 1 →
        ((F.filter fun j => isSlow j = true ∧ u ≤ tF j ∧ tF j ≤ u + w_len).card : ℝ) ≤ C_direct_dist) ∧
      -- `qPrime` formula (`eq:reassign`):
      (∀ (i : Fin retIdx.card) (x : ℝ), 0 ≤ x → x ≤ 1 →
        qPrime.eval i x = qTilde.eval (eBand (eRet i)) x - ∑ b ∈ currBlk, data.R (eBand (eRet i)) b * uClip x b) ∧
      -- `eq:omitted` & auxiliary shift `≤ T^5`:
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (fun b : Fin data.k => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j) +
        l2Norm (fun c : Fin q => ∑ j ∈ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * E0 c j) ≤ (bandM q) ^ (-500 : ℝ) ∧
        (∀ f : Fin n → ℝ, (∀ j, |f j| ≤ 1) →
          |∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * f j| ≤ (bandT q) ^ (5 : ℝ))) ∧
      -- `eq:clipping` bounded-1-norm quotient identity in `currBlk`!
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ∃ cClip : Fin n → ℝ,
          (∀ j, j ∉ F → cClip j = 0) ∧
          (∑ j ∈ F, |cClip j| ≤ C_clip_l1) ∧
          (∀ b ∈ currBlk, zF x b - ∑ j ∈ bandCols \ F, (∑ b' ∈ currBlk, data.R j b' * uClip x b') * data.Z b j =
            ∑ j ∈ F, cClip j * data.Z b j)) := by
  classical
  intro a h_a lam_a j_lam currBlk F_idx F retIdx E0
  have hq2 := q_pos_of_largeBandDim hq
  have hr2 := q_pos_of_largeBandDim hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hlam_pos : 0 < lam_a := by dsimp only [lam_a]; rw [bandMeshLam_eq_dyadic]; positivity
  have hha_pos : 0 < h_a := by dsimp only [h_a]; rw [bandMeshH_eq_dyadic]; positivity
  have hF_card_eq : F.card = F_idx.card := Finset.card_image_of_injective _ eBand.injective
  -- Note: when `h_a < 1`, we have `a > 1000`, so `lam_a = M^{600 - a}`, `h_a = M^{1000 - a}`, and EVERY `i ∈ bands β`
  -- has `bin i ≥ a`, hence `nPre i ≥ M^a`, so `nPre i * lam_a ≥ M^{600}`!
  have hha_lt1_props : h_a ≠ 1 →
      1000 < a ∧ h_a = (bandM q) ^ (1000 - a : ℝ) ∧ lam_a = (bandM q) ^ (600 - a : ℝ) ∧
      ∀ i ∈ (D.bands β).groups, (bandM q) ^ (600 : ℝ) ≤ (data.nPre i : ℝ) * lam_a := fun hne1 => by
    have hha_lt1 : h_a < 1 := lt_of_le_of_ne (min_le_left _ _) hne1
    have h1000 : (bandM q) ^ (1000 - a : ℝ) < 1 := by
      dsimp only [h_a, bandMeshH] at hha_lt1; exact (min_lt_iff.mp hha_lt1).resolve_left (lt_irrefl _)
    have ha_gt : 1000 < a := by
      by_contra hle; push Not at hle
      have ha_r : (a : ℝ) ≤ 1000 := by exact_mod_cast hle
      have hge1 : 1 ≤ (bandM q) ^ (1000 - a : ℝ) :=
        (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [ha_r]))
      linarith only [h1000, hge1]
    have hha_eq : h_a = (bandM q) ^ (1000 - a : ℝ) := min_eq_right h1000.le
    have hlam_eq : lam_a = (bandM q) ^ (600 - a : ℝ) := by
      dsimp only [lam_a, bandMeshLam]
      have ha_r : (1000 : ℝ) < (a : ℝ) := by exact_mod_cast ha_gt
      exact min_eq_right ((Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [ha_r])).trans_eq (Real.rpow_zero _))
    refine ⟨ha_gt, hha_eq, hlam_eq, fun i hi => ?_⟩
    have hbin_ge := D.bin_ge_start β i hi
    have hni_ge : (bandM q) ^ (a : ℝ) ≤ (data.nPre i : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast hbin_ge)).trans (bandBin_bounds hq (data.nPre_pos i)).1
    rw [hlam_eq]
    calc (bandM q) ^ (600 : ℝ) = (bandM q) ^ (a : ℝ) * (bandM q) ^ (600 - a : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
      _ ≤ (data.nPre i : ℝ) * (bandM q) ^ (600 - a : ℝ) := mul_le_mul_of_nonneg_right hni_ge (by positivity)
  -- (1A) `eq:clipped`: `(F.card : ℝ) * lam_a ≤ 4 * M^{-50}`!
  have hclipped : (F.card : ℝ) * lam_a ≤ 4 * (bandM q) ^ (-50 : ℝ) := by
    rw [hF_card_eq]
    by_cases h1 : h_a = 1
    · simp [F_idx, h1]; positivity
    · dsimp only [F_idx]; rw [ite_eq_right h1]
      let T_thr : ℝ := (bandM q) ^ (-50 : ℝ) / lam_a
      by_cases hT0 : T_thr < 1
      · -- Every `childData.nPre i ≥ 1 > T_thr`, so `F_idx = ∅`!
        have hemp : Finset.univ.filter (fun u : Fin n_b => (childData.nPre (childData.groupOf u) : ℝ) < T_thr) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
          have h1u : (1 : ℝ) ≤ (childData.nPre (childData.groupOf u) : ℝ) := by exact_mod_cast childData.nPre_pos _
          linarith only [h1u, hT0]
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
      · push Not at hT0
        let N_cut : ℕ := Int.toNat ⌊T_thr⌋
        have hN_le : (N_cut : ℝ) ≤ T_thr := by
          have hnn : (0 : ℤ) ≤ ⌊T_thr⌋ := Int.floor_nonneg.mpr (by linarith only [hT0])
          dsimp only [N_cut]; rw [show ((Int.toNat ⌊T_thr⌋ : ℕ) : ℝ) = (⌊T_thr⌋ : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnn]
          exact Int.floor_le _
        have hcard_sum : ((Finset.univ.filter fun u : Fin n_b => (childData.nPre (childData.groupOf u) : ℝ) < T_thr).card : ℝ) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin childData.m => childData.nPre i ≤ N_cut), (childData.grpCard i : ℝ) := by
          rw [← Nat.cast_sum]; apply Nat.cast_le.mpr
          have hsub : (Finset.univ.filter fun u : Fin n_b => (childData.nPre (childData.groupOf u) : ℝ) < T_thr) ⊆
              (Finset.univ.filter fun i : Fin childData.m => childData.nPre i ≤ N_cut).biUnion fun i =>
                Finset.univ.filter fun u : Fin n_b => childData.groupOf u = i := by
            intro u hu; have hlt := (Finset.mem_filter.mp hu).2
            refine Finset.mem_biUnion.mpr ⟨childData.groupOf u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            have hfl : (childData.nPre (childData.groupOf u) : ℤ) ≤ ⌊T_thr⌋ := Int.le_floor.mpr (by exact_mod_cast hlt.le)
            have hnn : (0 : ℤ) ≤ ⌊T_thr⌋ := Int.floor_nonneg.mpr (by linarith only [hT0])
            dsimp only [N_cut]; omega
          calc _ ≤ ((Finset.univ.filter fun i : Fin childData.m => childData.nPre i ≤ N_cut).biUnion fun i =>
                Finset.univ.filter fun u : Fin n_b => childData.groupOf u = i).card := Finset.card_le_card hsub
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin childData.m => childData.nPre i ≤ N_cut),
                (Finset.univ.filter fun u : Fin n_b => childData.groupOf u = i).card := Finset.card_biUnion_le
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin childData.m => childData.nPre i ≤ N_cut), childData.grpCard i :=
                Finset.sum_congr rfl fun i _ => (childData.grpCard_eq i).symm
        have h4N := childData.sum_card_le_four N_cut
        have hF_le : ((Finset.univ.filter fun u : Fin n_b => (childData.nPre (childData.groupOf u) : ℝ) < T_thr).card : ℝ) ≤ 4 * T_thr :=
          hcard_sum.trans (h4N.trans (mul_le_mul_of_nonneg_left hN_le (by norm_num)))
        calc _ ≤ (4 * T_thr) * lam_a := mul_le_mul_of_nonneg_right hF_le hlam_pos.le
          _ = 4 * (bandM q) ^ (-50 : ℝ) := by dsimp only [T_thr]; field_simp [hlam_pos.ne']
  -- (1B) Retained columns have child first spacing `M(r)^{1001 + W(r)} / nPre ≤ h_a`!
  have hret_spacing : ∀ u ∈ retIdx,
      (bandM r) ^ ((1001 + bandW r : ℕ) : ℝ) / (childData.nPre (childData.groupOf u) : ℝ) ≤ h_a ∨ h_a = 1 := fun u hu => by
    by_cases h1 : h_a = 1
    · exact Or.inr h1
    · left
      obtain ⟨_, hha_eq, hlam_eq, _⟩ := hha_lt1_props h1
      have hnotF : u ∉ F_idx := (Finset.mem_sdiff.mp hu).2
      dsimp only [F_idx] at hnotF; rw [ite_eq_right h1, Finset.mem_filter] at hnotF
      have hge : (bandM q) ^ (-50 : ℝ) / lam_a ≤ (childData.nPre (childData.groupOf u) : ℝ) := by
        by_contra hlt; push Not at hlt; exact hnotF ⟨Finset.mem_univ _, hlt⟩
      have hMr_le_Mq : (bandM r) ^ ((1001 + bandW r : ℕ) : ℝ) ≤ bandM q := by
        have h1001 : ((1001 + bandW r : ℕ) : ℝ) ≤ 2 * (bandW r : ℝ) := by
          have hW_ge : 1001 ≤ bandW r := by
            have hL30 := bandL_ge_two_pow_30 hr
            have h1001_L : 1001 ≤ bandL r := (by norm_num : 1001 ≤ 2 ^ 30).trans hL30
            unfold bandW
            exact h1001_L.trans ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
          have : (1001 : ℝ) ≤ (bandW r : ℝ) := by exact_mod_cast hW_ge
          push_cast; linarith only [this]
        have hMr_gt1 : 1 < bandM r := by
          unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (by have := bandL_ge_10_pow_100 hr; positivity : (0 : ℝ) < (bandL r : ℝ) ^ (8 : ℕ))
        have hDr_q : bandD r ≤ (q : ℝ) := by
          have hr1 : 1 ≤ r := by have := q_pos_of_largeBandDim hr; omega
          simpa using (hHier.2.2.2.2 r hr1 hr_lt.le).2 1 (by norm_num) (by norm_num)
        have hq_Mq : (q : ℝ) ≤ bandM q :=
          (by simpa using hHier.1 1 (by norm_num) (by norm_num) : (q : ℝ) ≤ bandT q).trans
            (by simpa using hHier.2.1 1 (by norm_num) (by norm_num))
        calc (bandM r) ^ ((1001 + bandW r : ℕ) : ℝ)
            ≤ (bandM r) ^ (2 * (bandW r : ℝ)) := Real.rpow_le_rpow_of_exponent_le hMr_gt1.le h1001
          _ ≤ bandD r := (eq_hierarchy hr).2.2.1 2 (by norm_num) (by norm_num)
          _ ≤ (q : ℝ) := hDr_q
          _ ≤ bandM q := hq_Mq
      calc (bandM r) ^ ((1001 + bandW r : ℕ) : ℝ) / (childData.nPre (childData.groupOf u) : ℝ)
          ≤ bandM q / ((bandM q) ^ (-50 : ℝ) / lam_a) := div_le_div₀ (by positivity) hMr_le_Mq (by positivity) hge
        _ = (bandM q) ^ (51 : ℝ) * lam_a := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, neg_neg]
            conv_lhs => lhs; lhs; rw [← Real.rpow_one (bandM q)]
            rw [mul_right_comm, ← Real.rpow_add hM_pos]; norm_num
        _ = (bandM q) ^ (651 - a : ℝ) := by rw [hlam_eq, ← Real.rpow_add hM_pos]; congr 1; ring
        _ ≤ (bandM q) ^ (1000 - a : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [])
        _ = h_a := hha_eq.symm
  refine ⟨hclipped, hret_spacing, ?_⟩
  -- Handle `F = ∅` (which includes `h_a = 1`!) in 10 clean lines!
  by_cases hF0 : F = ∅
  · -- When `F = ∅`: `uClip = 0`, `qPrime = qTilde.restrict (eBand ∘ eRet)` (with `M(q)^{-200} ≤ D(r)^{-100}`!)!
    let eRet : Fin retIdx.card ↪ Fin n_b := (retIdx.orderEmbOfFin rfl).toEmbedding
    have hM200_Dr : (bandM q) ^ (-200 : ℝ) ≤ (bandD r) ^ (-100 : ℝ) := by
      have hr1 : 1 ≤ r := by have := q_pos_of_largeBandDim hr; omega
      have hDr_q : bandD r ≤ (q : ℝ) := by simpa using (hHier.2.2.2.2 r hr1 hr_lt.le).2 1 (by norm_num) (by norm_num)
      have hq_Mq : (q : ℝ) ≤ bandM q :=
        (by simpa using hHier.1 1 (by norm_num) (by norm_num) : (q : ℝ) ≤ bandT q).trans
          (by simpa using hHier.2.1 1 (by norm_num) (by norm_num))
      have hDr_pos : 0 < bandD r := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hDr_pos.le]
      exact inv_anti₀ (by positivity) (by
        calc (bandD r) ^ (100 : ℝ) ≤ (bandM q) ^ (100 : ℝ) := Real.rpow_le_rpow hDr_pos.le (hDr_q.trans hq_Mq) (by norm_num)
          _ ≤ (bandM q) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))
    let qR := qTilde.restrict (eRet.trans eBand)
    let qPrime : ProfilePackage retIdx.card ((bandD r) ^ (-100 : ℝ)) :=
      { z := qR.z, γ := qR.γ, m_l := qR.m_l, c_l := qR.c_l, hz := qR.hz, hγ0 := qR.hγ0, hγ1 := qR.hγ1,
        hm_ge := qR.hm_ge, hc_nn := qR.hc_nn, hγ_bound := qR.hγ_bound, hc_sum := qR.hc_sum,
        hc_le := qR.hc_le.trans hM200_Dr }
    refine ⟨fun _ => 0, qPrime, fun hne => absurd hF0 (Finset.nonempty_iff_ne_empty.mp hne),
      fun x _ _ => ⟨by simp [hF0, l2Norm, l2NormSq]; positivity, fun _ => by simp [hF0],
        fun _ => by simp [hF0]; positivity⟩,
      fun _ _ _ _ => by simp [hF0]; unfold C_direct_dist C_direct_row; positivity,
      fun i x _ _ => by
        have hsum0 : ∑ b ∈ currBlk, data.R (eBand (eRet i)) b *
            (if b ∈ currBlk then hatCtrlScalar j_lam (fun k => ∑ j ∈ F, ((if (0 : ℝ) ≤ dyadicNode j_lam k then (1 : ℝ) else 0) - qTilde.eval j (dyadicNode j_lam k)) * data.Z b j) x else 0) = 0 := by
          simp [hF0, hatCtrlScalar]
        rw [hsum0, sub_zero]; rfl,
      fun x _ _ => ⟨by simp [hF0, hatCtrlScalar, l2Norm, l2NormSq]; positivity, fun _ _ => by simp [hF0, hatCtrlScalar]; positivity⟩,
      fun x _ _ => ⟨fun _ => 0, fun _ _ => rfl, by simp [hF0]; unfold C_clip_l1 C_direct_row; positivity,
        fun b _ => by simp [hF0, hatCtrlScalar]⟩⟩
  -- **Main Case (`F.Nonempty`, hence `h_a ≠ 1`!)**:
  have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF0
  have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr hF_ne
  have hha_ne1 : h_a ≠ 1 := fun h1 => by dsimp only [F, F_idx] at hF0; simp [h1] at hF0
  obtain ⟨ha_gt, hha_eq, hlam_eq, hni_lam⟩ := hha_lt1_props hha_ne1
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h2 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    exact (by norm_num : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  -- Assign `F` via `lem_support` with rows: `1` = count, `2` = slow count, `3..2+k` = `Z/Zsc`, `3+k..2+k+q` = `E0`, rest = `a_aux`!
  let eF : Fin F.card ↪ Fin n := (F.orderEmbOfFin rfl).toEmbedding
  have heF_mem : ∀ i : Fin F.card, eF i ∈ F := fun i => Finset.orderEmbOfFin_mem F rfl i
  have hsum_F : ∀ {E : Type} [AddCommMonoid E] (f : Fin n → E), ∑ j ∈ F, f j = ∑ i : Fin F.card, f (eF i) := fun f =>
    (Finset.sum_bij (fun (i : Fin F.card) _ => eF i) (fun i _ => heF_mem i) (fun _ _ _ _ h => eF.injective h)
      (fun j hj => ⟨(F.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
        rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hZ_abs : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ Zsc := fun b j => by
    have h1 := Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have hsq : (data.Z b j) ^ 2 ≤ Zsc ^ 2 :=
      h1.trans ((data.Z_full_norm j).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
  have hE0_abs : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hε_pos : 0 < bandEps q := (eq_ranktree_preconds hq).1
    have hd_p : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hd_p, div_le_one hd_p]
    have h1 := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have hsq : (data.E c j) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 :=
      h1.trans ((data.E_norm j).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd_p.le] at hrt
  let vF : ℕ+ → Fin F.card → ℝ := fun p i =>
    if h0 : p.1 = 1 then 1
    else if h02 : p.1 = 2 then if isSlow (eF i) = true then 1 else 0
    else if h1 : p.1 - 3 < data.k then data.Z ⟨p.1 - 3, h1⟩ (eF i) / Zsc
    else if h2 : p.1 - 3 - data.k < q then E0 ⟨p.1 - 3 - data.k, h2⟩ (eF i)
    else a_aux ⟨p.1 - 2 - data.k - q, by have := p.2; omega⟩ (eF i)
  have hvF_bd : ∀ p i, |vF p i| ≤ 1 := fun p i => by
    dsimp only [vF]; split_ifs
    · norm_num
    · norm_num
    · norm_num
    · rw [abs_div, abs_of_pos hZsc_pos, div_le_one hZsc_pos]; exact hZ_abs _ _
    · exact hE0_abs _ _
    · exact ha_aux _ _
  have hM200_le9 : (bandM q) ^ (-200 : ℝ) ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    have hM10 : (10 : ℝ) ≤ bandM q := by
      unfold bandM; have hL4 : (4 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := by
        have h4 : (4 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
        exact h4.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [h4]) (by norm_num)))
      exact (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL4)
    rw [Real.rpow_neg hM_pos.le, zpow_neg, show (10 : ℝ) ^ (9 : ℤ) = (10 : ℝ) ^ (9 : ℕ) by rfl]
    exact inv_anti₀ (by positivity) (by
      calc (10 : ℝ) ^ (9 : ℕ) ≤ (bandM q) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hM10 9
        _ = (bandM q) ^ (9 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (bandM q) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))
  let qF := qTilde.restrict eF
  obtain ⟨tF_idx, htF_inj, htF_cand, htF_end, htF_sep, htF_err⟩ :=
    lem_support hF_pos vF qF.z hvF_bd (fun _ => by dsimp only [vF]; rw [dite_eq_left (by decide)]) qF.hz qF.γ qF.m_l qF.c_l
      qF.hγ0 qF.hγ1 qF.hm_ge qF.hc_nn qF.hγ_bound qF.hc_sum (qF.hc_le.trans hM200_le9) ∅
  let tF : Fin n → ℝ := fun j => if hj : j ∈ F then tF_idx ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0
  have htF_eF : ∀ i : Fin F.card, tF (eF i) = tF_idx i := fun i => by
    dsimp only [tF]; rw [dite_eq_left (heF_mem i)]; congr 1; exact (F.orderIsoOfFin rfl).symm_apply_apply i
  let zF : ℝ → Fin data.k → ℝ := fun x b => ∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j
  let uClip : ℝ → Fin data.k → ℝ := fun x b =>
    if b ∈ currBlk then hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) x else 0
  -- Check `l2Norm (zF x) ≤ T^3` and `E0 ≤ q^{30}` and `a_aux p ≤ q^{30} * p^{12}`!
  have hrow_q30 : ∀ p : ℕ+, p.1 ≤ 2 + data.k + q → C_direct_row * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (30 : ℕ) := fun p hp => by
    have h1 : (p.1 : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show p.1 ≤ 4 * q by omega)
    have h4 : 4 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
    have hconst : C_direct_row ≤ (q : ℝ) ^ 6 := by
      unfold C_direct_row; exact (by norm_num : 30004 * (2 ^ 12 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num) hq_big 6)
    calc C_direct_row * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 6 * ((q : ℝ) ^ 2) ^ 12 := mul_le_mul hconst (pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h4) 12) (by positivity) (by positivity)
      _ = (q : ℝ) ^ 30 := by ring
  have hzF_l2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → l2Norm (zF x) ≤ (bandT q) ^ (3 : ℝ) := fun x hx0 hx1 => by
    have hcoord : ∀ b : Fin data.k, |zF x b| ≤ Zsc * (q : ℝ) ^ (30 : ℕ) := fun b => by
      let rowZ : ℕ+ := ⟨3 + b.1, by omega⟩
      have h1 := (htF_err x hx0 hx1 rowZ).trans (by simpa [C_direct_row] using hrow_q30 rowZ (by dsimp only [rowZ]; have := b.2; omega))
      have heq : ∀ i, vF rowZ i = data.Z b (eF i) / Zsc := fun i => by
        dsimp only [vF, rowZ]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by have := b.2; omega)]
        congr 2; exact Fin.ext (by simp)
      simp_rw [heq] at h1
      have hrew : zF x b = Zsc * ∑ i : Fin F.card, ((if tF_idx i ≤ x then (1 : ℝ) else 0) - qF.eval i x) * (data.Z b (eF i) / Zsc) := by
        dsimp only [zF]; rw [hsum_F, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [htF_eF i]; change _ = Zsc * (((if tF_idx i ≤ x then (1 : ℝ) else 0) - qTilde.eval (eF i) x) * (data.Z b (eF i) / Zsc))
        field_simp [hZsc_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hZsc_pos]; exact mul_le_mul_of_nonneg_left (by simpa [ProfilePackage.eval] using h1) hZsc_pos.le
    have hT3 : Real.sqrt (data.k : ℝ) * (Zsc * (q : ℝ) ^ (30 : ℕ)) ≤ (bandT q) ^ (3 : ℝ) := by
      have hrtk : Real.sqrt (data.k : ℝ) ≤ 2 * (q : ℝ) := by
        have : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
        exact (Real.sqrt_le_sqrt (by nlinarith only [this, hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      have h8 : (8 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      calc Real.sqrt (data.k : ℝ) * (Zsc * (q : ℝ) ^ (30 : ℕ))
          ≤ (2 * (q : ℝ)) * (4 * bandT q * (q : ℝ) * (q : ℝ) ^ (30 : ℕ)) :=
            mul_le_mul hrtk (mul_le_mul_of_nonneg_right (by dsimp only [Zsc]; exact mul_le_mul_of_nonneg_left hrtq (by positivity)) (by positivity)) (by positivity) (by positivity)
        _ = 8 * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (30 : ℕ) * bandT q := by ring
        _ ≤ (q : ℝ) ^ (33 : ℝ) * bandT q := by
            rw [show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have : 8 * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (30 : ℕ) ≤ (q : ℝ) ^ (33 : ℕ) := by
              have h1 := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (30 : ℕ))
              have h2 := mul_le_mul_of_nonneg_right h1 hq_pos.le
              linarith only [h2, show (q : ℝ) * ((q : ℝ) * (q : ℝ) ^ (30 : ℕ)) * (q : ℝ) = (q : ℝ) ^ (33 : ℕ) by ring,
                show 8 * ((q : ℝ) * (q : ℝ) ^ (30 : ℕ)) * (q : ℝ) = 8 * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (30 : ℕ) by ring]
            exact mul_le_mul_of_nonneg_right this hT_pos.le
        _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right (hHier.1 33 (by norm_num) (by norm_num)) hT_pos.le
        _ = (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ (bandT q) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num)
    unfold l2Norm l2NormSq
    have hsq : ∑ b : Fin data.k, (zF x b) ^ 2 ≤ (Real.sqrt (data.k : ℝ) * (Zsc * (q : ℝ) ^ (30 : ℕ))) ^ 2 := by
      calc _ ≤ ∑ _b : Fin data.k, (Zsc * (q : ℝ) ^ (30 : ℕ)) ^ 2 :=
            Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
        _ = (data.k : ℝ) * (Zsc * (q : ℝ) ^ (30 : ℕ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := by rw [mul_pow (Real.sqrt (data.k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hZsc_pos.le (by positivity))))).trans hT3
  have hzF_node_bd : ∀ (k : Fin (2 ^ j_lam)) (b : Fin data.k), |zF (dyadicNode j_lam k) b| ≤ (bandT q) ^ (3 : ℝ) := fun k b => by
    have hnode01 : 0 ≤ dyadicNode j_lam k ∧ dyadicNode j_lam k ≤ 1 := by
      unfold dyadicNode
      exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr (by exact_mod_cast k.2.le)⟩
    have h1 := hzF_l2 _ hnode01.1 hnode01.2
    have hsq : (zF (dyadicNode j_lam k) b) ^ 2 ≤ ((bandT q) ^ (3 : ℝ)) ^ 2 := by
      have hle := Finset.single_le_sum (f := fun b' : Fin data.k => (zF (dyadicNode j_lam k) b') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have hn2 := pow_le_pow_left₀ (l2Norm_nonneg _) h1 2; rw [l2Norm_sq] at hn2; exact hle.trans hn2
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
  -- Build `qPrime : ProfilePackage retIdx.card ((bandD r) ^ (-100 : ℝ))` via `ProfilePackage.prepend`!
  let eRet : Fin retIdx.card ↪ Fin n_b := (retIdx.orderEmbOfFin rfl).toEmbedding
  let embRet : Fin retIdx.card ↪ Fin n := eRet.trans eBand
  have hembRet_band : ∀ i : Fin retIdx.card, embRet i ∈ bandCols := fun i => by
    rw [← heBand_img]; exact Finset.mem_image.mpr ⟨eRet i, Finset.mem_univ _, rfl⟩
  let qRetBase := qTilde.restrict embRet
  let scaleR : Fin data.k → ℝ := fun b => 4 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ)
  have hscaleR_pos : ∀ b, 0 < scaleR b := fun b => by
    have hni : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    dsimp only [scaleR, bandP]; positivity
  have hR_entry : ∀ (j : Fin n) (b : Fin data.k), |data.R j b| ≤ scaleR b := fun j b => by
    have h1 := data.R_linf (data.blockOf b) (Pi.single b 1) (fun b' hb' => by
      have hne : b' ≠ b := fun h => hb' (h ▸ rfl); simp [hne]) j
    have hn1 : l2Norm (Pi.single b (1 : ℝ)) = 1 := by unfold l2Norm l2NormSq; simp [Pi.single_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hn1, mul_one] at h1
    have hn_pos_b : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    have hnn_b : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ) := by
      dsimp only [bandP]; positivity
    have hsc_eq : scaleR b = 2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ) +
        2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ) := by dsimp only [scaleR]; ring
    rw [hsc_eq]; linarith only [h1, hnn_b]
  let zNew : Fin data.k → Fin retIdx.card → ℝ := fun b i => -(data.R (embRet i) b) / scaleR b
  let γNew : Fin data.k → ℝ → ℝ := fun b x => scaleR b * uClip x b
  let mNew : Fin data.k → ℝ := fun b => 2 * (data.nPre (data.blockOf b) : ℝ)
  let L_clip : ℝ := (bandM q) ^ (-590 : ℝ)
  let cNew : Fin data.k → ℝ := fun b =>
    max L_clip ((L_clip * (mNew b) ^ 3 * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ^ 3) ^ (1 / 4 : ℝ))
  have hfac_M4 : 4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ)) ≤ (bandM q) ^ (4 : ℝ) := by
    have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
    have h8 : (8 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
    calc 4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))
        = 8 * Real.sqrt (q : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := by dsimp only [bandP]; ring
      _ ≤ (q : ℝ) * (q : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h8 hrt (Real.sqrt_nonneg _) hq_pos.le) (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (2 : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := by rw [Real.rpow_two]; ring
      _ ≤ bandT q * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hHier.1 2 (by norm_num) (by norm_num)) (by positivity)) (by positivity)
      _ = (bandT q) ^ (4 : ℝ) * (bandM q) ^ (2 : ℕ) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one (bandT q)]
          rw [← Real.rpow_add hT_pos]; congr 2; norm_num
      _ ≤ bandM q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (hHier.2.1 4 (by norm_num) (by norm_num)) (by positivity)
      _ = (bandM q) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (bandM q) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
  have hγNew_bd : ∀ (b : Fin data.k) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew b y - γNew b x| ≤ cNew b * (y - x) * min 1 ((mNew b * (y - x)) ^ (-3 / 4 : ℝ)) := fun b x y hx hxy hy => by
    by_cases hb : b ∈ currBlk
    · have hni_pos : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
      have h2j : (2 ^ j_lam : ℝ) = lam_a⁻¹ := by
        dsimp only [j_lam, lam_a]; rw [bandMeshLam_eq_dyadic, zpow_neg, zpow_natCast, inv_inv]
      have hLip : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → |γNew b b₁ - γNew b a₁| ≤ L_clip * (b₁ - a₁) := fun a₁ b₁ ha₁ hab₁ hb₁ => by
        simp only [γNew, uClip, hb, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos (hscaleR_pos b)]
        have h1 := (hatCtrlScalar_osc_lip j_lam (fun k => zF (dyadicNode j_lam k) b) (by positivity) (fun k => hzF_node_bd k b)).2 a₁ b₁ ha₁ hab₁ hb₁
        rw [h2j] at h1
        have hnil := hni_lam (data.blockOf b) (Finset.mem_filter.mp hb).2
        calc scaleR b * |hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) b₁ - hatCtrlScalar j_lam (fun k => zF (dyadicNode j_lam k) b) a₁|
            ≤ scaleR b * (2 * lam_a⁻¹ * (bandT q) ^ (3 : ℝ) * (b₁ - a₁)) := mul_le_mul_of_nonneg_left h1 (hscaleR_pos b).le
          _ = (4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) / ((data.nPre (data.blockOf b) : ℝ) * lam_a) * (b₁ - a₁) := by
              dsimp only [scaleR]; field_simp [hni_pos.ne', hlam_pos.ne']
          _ ≤ ((bandM q) ^ (4 : ℝ) / (bandM q) ^ (600 : ℝ)) * (b₁ - a₁) :=
              mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hfac_M4 (by positivity) hnil) (by linarith only [hab₁])
          _ = (bandM q) ^ (-596 : ℝ) * (b₁ - a₁) := by rw [← Real.rpow_sub hM_pos]; congr 2; norm_num
          _ ≤ L_clip * (b₁ - a₁) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)) (by linarith only [hab₁])
      have hOsc : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → |γNew b b₁ - γNew b a₁| ≤ scaleR b * (2 * (bandT q) ^ (3 : ℝ)) := fun a₁ b₁ ha₁ hab₁ hb₁ => by
        simp only [γNew, uClip, hb, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos (hscaleR_pos b)]
        exact mul_le_mul_of_nonneg_left ((hatCtrlScalar_osc_lip j_lam (fun k => zF (dyadicNode j_lam k) b) (by positivity) (fun k => hzF_node_bd k b)).1 a₁ b₁ ha₁ hab₁ hb₁) (hscaleR_pos b).le
      have hm1 : 1 ≤ mNew b := by
        have hni1 : (1 : ℝ) ≤ (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
        dsimp only [mNew]; linarith only [hni1]
      exact eq_oscillation (by dsimp only [L_clip]; positivity) (by have := hscaleR_pos b; positivity) hm1 hLip hOsc x y hx hxy hy
    · simp only [γNew, uClip, hb, ↓reduceIte, mul_zero, sub_self, abs_zero]
      have hL_nn : 0 ≤ cNew b := le_trans (Real.rpow_nonneg hM_pos.le _) (le_max_left _ _)
      have hxy_nn : 0 ≤ y - x := by linarith only [hxy]
      have hm_nn : 0 ≤ mNew b := by dsimp only [mNew]; positivity
      exact mul_nonneg (mul_nonneg hL_nn hxy_nn) (le_min zero_le_one (Real.rpow_nonneg (mul_nonneg hm_nn hxy_nn) _))
  have hcNew_le : ∀ b : Fin data.k, cNew b ≤ (bandM q) ^ (-140 : ℝ) := fun b => by
    have hni_pos : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    have hmo : mNew b * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ≤ (bandM q) ^ (5 : ℝ) := by
      have hrew : mNew b * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) = 2 * (4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) := by
        dsimp only [mNew, scaleR]; field_simp [hni_pos.ne']
      rw [hrew]
      have hM2 : (2 : ℝ) ≤ bandM q := by
        unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
      calc 2 * (4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ)))
          ≤ bandM q * (bandM q) ^ (4 : ℝ) := mul_le_mul hM2 hfac_M4 (by dsimp only [bandP]; positivity) hM_pos.le
        _ = (bandM q) ^ (5 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandM q)]
            rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    dsimp only [cNew]
    refine max_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)) ?_
    have hprod : L_clip * (mNew b) ^ 3 * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ^ 3 ≤ (bandM q) ^ (-575 : ℝ) := by
      have hcube : (mNew b) ^ 3 * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ^ 3 ≤ (bandM q) ^ (15 : ℝ) := by
        rw [← mul_pow]
        calc _ ≤ ((bandM q) ^ (5 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by have := hscaleR_pos b; dsimp only [mNew]; positivity) hmo 3
          _ = (bandM q) ^ (15 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; norm_num
      calc L_clip * (mNew b) ^ 3 * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ^ 3
          = (bandM q) ^ (-590 : ℝ) * ((mNew b) ^ 3 * (scaleR b * (2 * (bandT q) ^ (3 : ℝ))) ^ 3) := by dsimp only [L_clip]; ring
        _ ≤ (bandM q) ^ (-590 : ℝ) * (bandM q) ^ (15 : ℝ) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = (bandM q) ^ (-575 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    calc _ ≤ ((bandM q) ^ (-575 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by have := hscaleR_pos b; dsimp only [L_clip, mNew]; positivity) hprod (by norm_num)
      _ = (bandM q) ^ (-575 / 4 : ℝ) := by rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
      _ ≤ (bandM q) ^ (-140 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
  have hbudget : (∑ b : Fin data.k, (4 * ((b.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew b) +
      ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandM q) ^ (-200 : ℝ) ≤ (bandD r) ^ (-100 : ℝ) := by
    have hM100_Dr : (bandM q) ^ (-100 : ℝ) ≤ (bandD r) ^ (-100 : ℝ) := by
      have hr1 : 1 ≤ r := by have := q_pos_of_largeBandDim hr; omega
      have hDr_q : bandD r ≤ (q : ℝ) := by simpa using (hHier.2.2.2.2 r hr1 hr_lt.le).2 1 (by norm_num) (by norm_num)
      have hq_Mq : (q : ℝ) ≤ bandM q :=
        (by simpa using hHier.1 1 (by norm_num) (by norm_num) : (q : ℝ) ≤ bandT q).trans
          (by simpa using hHier.2.1 1 (by norm_num) (by norm_num))
      have hDr_pos : 0 < bandD r := Real.rpow_pos_of_pos (by norm_num) _
      rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hDr_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hDr_pos.le (hDr_q.trans hq_Mq) (by norm_num))
    have hhead : ∑ b : Fin data.k, (4 * ((b.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew b ≤ (1 / 2 : ℝ) * (bandM q) ^ (-100 : ℝ) := by
      have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
      have h4qM : 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24 ≤ (bandM q) ^ (40 : ℝ) := by
        have h16 : 16 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
        have h4 : 4 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
        have h1 : 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24 ≤ (q : ℝ) ^ (50 : ℝ) := by
          calc 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24 ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ 24 := mul_le_mul h4 (pow_le_pow_left₀ (by positivity) h16 24) (by positivity) (by positivity)
            _ = (q : ℝ) ^ (50 : ℕ) := by rw [← pow_mul, ← pow_add]
            _ = (q : ℝ) ^ (50 : ℝ) := (Real.rpow_natCast _ _).symm
        exact h1.trans ((hHier.1 50 (by norm_num) (by norm_num)).trans
          ((by simpa using hHier.2.1 1 (by norm_num) (by norm_num) : bandT q ≤ bandM q).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
      calc _ ≤ ∑ _b : Fin data.k, (16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-140 : ℝ) := Finset.sum_le_sum fun b _ => by
            have hb : 4 * ((b.1 + 1 : ℕ) : ℝ) ≤ 16 * (q : ℝ) := by
              have : ((b.1 + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (show b.1 + 1 ≤ 2 * q by omega)
              linarith only [this, hq_pos]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb 24) (hcNew_le b)
              (le_trans (by dsimp only [L_clip]; positivity) (le_max_left _ _)) (by positivity)
        _ = (data.k : ℝ) * ((16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-140 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * (4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24) * (bandM q) ^ (-140 : ℝ) := by
            have hk2 : (data.k : ℝ) ≤ (1 / 2 : ℝ) * (4 * (q : ℝ)) := by linarith only [hk_r]
            calc (data.k : ℝ) * ((16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-140 : ℝ))
                ≤ ((1 / 2 : ℝ) * (4 * (q : ℝ))) * ((16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-140 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hk2 (by positivity)
              _ = (1 / 2 : ℝ) * (4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24) * (bandM q) ^ (-140 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (bandM q) ^ (40 : ℝ) * (bandM q) ^ (-140 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4qM (by norm_num)) (by positivity)
        _ = (1 / 2 : ℝ) * (bandM q) ^ (-100 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
    have htail : ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandM q) ^ (-200 : ℝ) ≤ (1 / 2 : ℝ) * (bandM q) ^ (-100 : ℝ) := by
      have hk1 : ((data.k + 1 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show data.k + 1 ≤ 4 * q by omega)
      have hpow : 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (bandM q) ^ (100 : ℝ) := by
        have h4q : 4 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
        have h1 : 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (q : ℝ) ^ (50 : ℝ) := by
          calc 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ 24 :=
                mul_le_mul (by nlinarith only [hq_big]) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hk1.trans h4q) 24) (by positivity) (by positivity)
            _ = (q : ℝ) ^ (50 : ℝ) := by rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]; norm_num
        exact h1.trans ((hHier.1 50 (by norm_num) (by norm_num)).trans
          ((by simpa using hHier.2.1 1 (by norm_num) (by norm_num) : bandT q ≤ bandM q).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
      calc ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandM q) ^ (-200 : ℝ)
          = (1 / 2 : ℝ) * (2 * ((data.k + 1 : ℕ) : ℝ) ^ 24) * (bandM q) ^ (-200 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (bandM q) ^ (100 : ℝ) * (bandM q) ^ (-200 : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
        _ = (1 / 2 : ℝ) * (bandM q) ^ (-100 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
    linarith only [hhead, htail, hM100_Dr]
  let qPrime : ProfilePackage retIdx.card ((bandD r) ^ (-100 : ℝ)) :=
    qRetBase.prepend zNew γNew mNew cNew
      (fun b i => by dsimp only [zNew]; rw [abs_div, abs_neg, abs_of_pos (hscaleR_pos b), div_le_one (hscaleR_pos b)]; exact hR_entry _ b)
      (fun b => by dsimp only [γNew, uClip]; split_ifs; simp [hatCtrlScalar_zero]; simp)
      (fun b => by dsimp only [γNew, uClip]; split_ifs; simp [hatCtrlScalar_one]; simp)
      (fun b => by
        have hni1 : (1 : ℝ) ≤ (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
        refine max_le (by dsimp only [mNew]; linarith only [hni1]) ?_
        have hcard : (Finset.univ.filter fun i : Fin retIdx.card => zNew b i ≠ 0).card ≤
            (Finset.univ.filter fun j : Fin n => data.groupOf j = data.blockOf b).card := by
          have h1 := (Finset.card_image_of_injective (Finset.univ.filter fun i : Fin retIdx.card => zNew b i ≠ 0) embRet.injective).symm
          rw [h1]; refine Finset.card_le_card fun j hj => ?_
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hne; exact (Finset.mem_filter.mp hi).2 (by dsimp only [zNew]; rw [data.R_block_diag (embRet i) b (Ne.symm hne), neg_zero, zero_div])
        have hbd := (data.nPre_card_bounds (data.blockOf b)).2; rw [data.grpCard_eq] at hbd
        exact (by exact_mod_cast hcard : ((Finset.univ.filter fun i : Fin retIdx.card => zNew b i ≠ 0).card : ℝ) ≤ _).trans hbd)
      (fun b => le_trans (by dsimp only [L_clip]; positivity) (le_max_left _ _))
      hγNew_bd hbudget
  -- Helper: bound `∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'| ≤ M^{-550}` (proves BOTH `eq:omitted` AND 1-norm of second term in `eq:clipping`!)
  have huClip_l2 : ∀ x : ℝ, l2Norm (uClip x) ≤ 2 * (bandT q) ^ (3 : ℝ) := fun x => by
    have hcoord : ∀ b : Fin data.k, |uClip x b| ≤ 2 * (bandT q) ^ (3 : ℝ) := fun b => by
      dsimp only [uClip]; split_ifs with hb
      · have h1 := (hatCtrlScalar_osc_lip j_lam (fun k => zF (dyadicNode j_lam k) b) (by positivity) (fun k => hzF_node_bd k b)).1 0 1 le_rfl zero_le_one le_rfl
        -- Even cleaner: `|hatCtrlScalar j c x| ≤ 2 * P` directly since `hatCtrlScalar = ∑ hatWeight * (c r - c 0)`!
        unfold hatCtrlScalar
        calc |∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (zF (dyadicNode j_lam k) b - zF (dyadicNode j_lam ⟨0, pow_pos (by decide) j_lam⟩) b)|
            ≤ ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (2 * (bandT q) ^ (3 : ℝ)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
                rw [abs_mul, abs_of_nonneg (hatWeight_nonneg j_lam x k)]
                exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hzF_node_bd k b, hzF_node_bd ⟨0, pow_pos (by decide) j_lam⟩ b])) (hatWeight_nonneg j_lam x k))
          _ = 2 * (bandT q) ^ (3 : ℝ) := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
      · simp; positivity
    -- Even sharper: `uClip x = hatInterpDyadic j_lam zF x - zF 0` (`zF 0 = 0`!), so `uClip x` is a convex combination of `zF(node)` which each have `l2Norm ≤ T^3`!
    -- Wait: let's prove `zF 0 = 0` directly (`htF_end` gives `0 < tF j`, and `qTilde.eval j 0 = 0`!) so `l2Norm (uClip x) ≤ T^3` directly!!
    have hzF0 : ∀ b, zF 0 b = 0 := fun b => by
      dsimp only [zF]; rw [hsum_F]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [htF_eF i, qTilde.eval_zero, ite_eq_right (not_le.mpr (lt_of_lt_of_le (by positivity) (htF_end i).1)), sub_self, zero_mul]
    have hu_conv : ∀ b ∈ currBlk, uClip x b = ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * zF (dyadicNode j_lam k) b := fun b hb => by
      dsimp only [uClip, hatCtrlScalar]; rw [ite_eq_left hb]
      have h0 : dyadicNode j_lam ⟨0, pow_pos (by decide) j_lam⟩ = 0 := by simp [dyadicNode]
      simp_rw [h0, hzF0 b, sub_zero]
    -- By Jensen / convexity of `l2NormSq`: `(∑ w_k z_k)^2 ≤ ∑ w_k z_k^2`!
    unfold l2Norm l2NormSq
    have hsq : ∑ b : Fin data.k, (uClip x b) ^ 2 ≤ ((bandT q) ^ (3 : ℝ)) ^ 2 := by
      have hterm : ∀ b : Fin data.k, (uClip x b) ^ 2 ≤ ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (zF (dyadicNode j_lam k) b) ^ 2 := fun b => by
        by_cases hb : b ∈ currBlk
        · rw [hu_conv b hb]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun k : Fin (2 ^ j_lam) => Real.sqrt (hatWeight j_lam x k))
            (fun k : Fin (2 ^ j_lam) => Real.sqrt (hatWeight j_lam x k) * zF (dyadicNode j_lam k) b)
          have hL : ∑ k : Fin (2 ^ j_lam), Real.sqrt (hatWeight j_lam x k) * (Real.sqrt (hatWeight j_lam x k) * zF (dyadicNode j_lam k) b) =
              ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * zF (dyadicNode j_lam k) b :=
            Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (hatWeight_nonneg _ _ _)]
          have hR1 : ∑ k : Fin (2 ^ j_lam), (Real.sqrt (hatWeight j_lam x k)) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt (hatWeight_nonneg _ _ _)]; exact hatWeight_sum_one _ _
          have hR2 : ∑ k : Fin (2 ^ j_lam), (Real.sqrt (hatWeight j_lam x k) * zF (dyadicNode j_lam k) b) ^ 2 =
              ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (zF (dyadicNode j_lam k) b) ^ 2 :=
            Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hatWeight_nonneg _ _ _)]
          rw [hL, hR1, hR2, one_mul] at hcs; exact hcs
        · dsimp only [uClip]; rw [ite_eq_right hb, zero_pow (by norm_num)]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (hatWeight_nonneg _ _ _) (sq_nonneg _)
      calc ∑ b : Fin data.k, (uClip x b) ^ 2
          ≤ ∑ b : Fin data.k, ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * (zF (dyadicNode j_lam k) b) ^ 2 := Finset.sum_le_sum fun b _ => hterm b
        _ = ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * ∑ b : Fin data.k, (zF (dyadicNode j_lam k) b) ^ 2 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
        _ ≤ ∑ k : Fin (2 ^ j_lam), hatWeight j_lam x k * ((bandT q) ^ (3 : ℝ)) ^ 2 := Finset.sum_le_sum fun k _ => by
            have h01 : 0 ≤ dyadicNode j_lam k ∧ dyadicNode j_lam k ≤ 1 := by unfold dyadicNode; exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr (by exact_mod_cast k.2.le)⟩
            have hn2 := pow_le_pow_left₀ (l2Norm_nonneg _) (hzF_l2 _ h01.1 h01.2) 2; rw [l2Norm_sq] at hn2
            exact mul_le_mul_of_nonneg_left hn2 (hatWeight_nonneg _ _ _)
        _ = ((bandT q) ^ (3 : ℝ)) ^ 2 := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    linarith only [h1, show (0 : ℝ) ≤ (bandT q) ^ (3 : ℝ) by positivity]
  have hF_Ru_l1 : ∀ x : ℝ, ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'| ≤ (bandM q) ^ (-550 : ℝ) := fun x => by
    have hterm : ∀ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'| ≤
        (2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf j) : ℝ)) * (2 * (bandT q) ^ (3 : ℝ)) := fun j _ => by
      have h1 := data.R_linf (data.groupOf j) (fun b' => if b' ∈ currBlk ∧ data.blockOf b' = data.groupOf j then uClip x b' else 0)
        (fun b' hb' => by simp [hb']) j
      have heq : ∑ b' ∈ currBlk, data.R j b' * uClip x b' =
          ∑ b' : Fin data.k, data.R j b' * (if b' ∈ currBlk ∧ data.blockOf b' = data.groupOf j then uClip x b' else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ currBlk) fun b' _ hb' => by simp [hb']]
        refine Finset.sum_congr rfl fun b' hb' => ?_
        by_cases hg : data.blockOf b' = data.groupOf j
        · simp [hb', hg]
        · rw [ite_eq_right (by tauto), mul_zero, data.R_block_diag j b' hg, zero_mul]
      have hl2_le : l2Norm (fun b' => if b' ∈ currBlk ∧ data.blockOf b' = data.groupOf j then uClip x b' else 0) ≤ l2Norm (uClip x) := by
        unfold l2Norm l2NormSq
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun b' _ => by dsimp only; split_ifs; exact le_rfl; simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _)
      have hnn_r : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf j) : ℝ) := by
        have : (0 : ℝ) < (data.nPre (data.groupOf j) : ℝ) := by exact_mod_cast data.nPre_pos _
        dsimp only [bandP]; positivity
      rw [heq]; exact h1.trans (mul_le_mul_of_nonneg_left (hl2_le.trans (huClip_l2 x)) hnn_r)
    have hF_band : ∀ j ∈ F, data.groupOf j ∈ (D.bands β).groups := fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      have hm : eBand u ∈ bandCols := by rw [← heBand_img]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      rw [hband_eq] at hm; exact (Finset.mem_filter.mp hm).2
    have hfac_M5 : 4 * (2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) ≤ (bandM q) ^ (100 : ℝ) := by
      have hM5 : 4 * (bandM q) ^ (4 : ℝ) ≤ (bandM q) ^ (100 : ℝ) := by
        have hM2 : (2 : ℝ) ≤ bandM q := by
          unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
        calc 4 * (bandM q) ^ (4 : ℝ) ≤ (bandM q) ^ (2 : ℕ) * (bandM q) ^ (4 : ℝ) := mul_le_mul_of_nonneg_right (by calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (bandM q) ^ 2 := pow_le_pow_left₀ (by norm_num) hM2 2) (by positivity)
          _ = (bandM q) ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add hM_pos]; congr 1; norm_num
          _ ≤ (bandM q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      have hfac2 : 4 * (2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) =
          2 * (4 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) := by ring
      have hM4_nn : 0 ≤ (bandM q) ^ (4 : ℝ) := by positivity
      linarith only [hfac2, hfac_M4, hM5, hM4_nn]
    calc ∑ j ∈ F, |∑ b' ∈ currBlk, data.R j b' * uClip x b'|
        ≤ ∑ j ∈ F, ((2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) * lam_a) / (bandM q) ^ (600 : ℝ) :=
          Finset.sum_le_sum fun j hj => (hterm j hj).trans (by
            have hnil := hni_lam (data.groupOf j) (hF_band j hj)
            have hni_pos : (0 : ℝ) < (data.nPre (data.groupOf j) : ℝ) := by exact_mod_cast data.nPre_pos _
            have hrew : (2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf j) : ℝ)) * (2 * (bandT q) ^ (3 : ℝ)) =
                ((2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) * lam_a) / ((data.nPre (data.groupOf j) : ℝ) * lam_a) := by
              field_simp [hni_pos.ne', hlam_pos.ne']
            rw [hrew]; exact div_le_div_of_nonneg_left (by dsimp only [bandP]; positivity) (by positivity) hnil)
      _ = ((F.card : ℝ) * lam_a) * (2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) / (bandM q) ^ (600 : ℝ) := by simp; ring
      _ ≤ (4 * (bandM q) ^ (-50 : ℝ)) * (2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ))) / (bandM q) ^ (600 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hclipped (by dsimp only [bandP]; positivity)) (by positivity)
      _ = (4 * (2 * Real.sqrt (q : ℝ) * bandP q * (2 * (bandT q) ^ (3 : ℝ)))) * (bandM q) ^ (-650 : ℝ) := by
          have hexp : (bandM q) ^ (-50 : ℝ) / (bandM q) ^ (600 : ℝ) = (bandM q) ^ (-650 : ℝ) := by
            rw [← Real.rpow_sub hM_pos]; norm_num
          rw [← hexp]; ring
      _ ≤ (bandM q) ^ (100 : ℝ) * (bandM q) ^ (-650 : ℝ) := mul_le_mul_of_nonneg_right hfac_M5 (by positivity)
      _ = (bandM q) ^ (-550 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
  -- Now return ALL witnesses!
  refine ⟨tF, qPrime, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (A) `tF` candidate set & spacing on `F`
    intro _; refine ⟨fun j hj => ?_, fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
    · let i := (F.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have hEq : eF i = j := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
      rw [← hEq, htF_eF i]; exact (htF_cand i).1
    · let i := (F.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have hEq : eF i = j := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
      rw [← hEq, htF_eF i]; exact htF_end i
    · let i₁ := (F.orderIsoOfFin rfl).symm ⟨j₁, hj₁⟩
      let i₂ := (F.orderIsoOfFin rfl).symm ⟨j₂, hj₂⟩
      have h1 : eF i₁ = j₁ := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j₁, hj₁⟩) : Fin n) = j₁; rw [OrderIso.apply_symm_apply]
      have h2 : eF i₂ = j₂ := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j₂, hj₂⟩) : Fin n) = j₂; rw [OrderIso.apply_symm_apply]
      rw [← h1, ← h2, htF_eF i₁, htF_eF i₂]; exact htF_sep i₁ i₂ (fun h => hne (by rw [← h1, ← h2, h]))
  · -- (B) `tF` raw bounds (`|z_F|_2 ≤ T^3`, `E^0 ≤ q^{30}`, `a_aux p ≤ q^{30} p^{12}`)
    intro x hx0 hx1
    refine ⟨hzF_l2 x hx0 hx1, fun c => ?_, fun p => ?_⟩
    · let rowE : ℕ+ := ⟨3 + data.k + c.1, by omega⟩
      have h1 := (htF_err x hx0 hx1 rowE).trans (by simpa [C_direct_row] using hrow_q30 rowE (by dsimp only [rowE]; have := c.2; omega))
      have heq : ∀ i, vF rowE i = E0 c (eF i) := fun i => by
        dsimp only [vF, rowE]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by have := c.2; omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      simp_rw [heq] at h1
      rw [hsum_F]; convert h1 using 2; exact Finset.sum_congr rfl fun i _ => by rw [htF_eF i]; rfl
    · let rowA : ℕ+ := ⟨2 + data.k + q + p.1, by have := p.2; omega⟩
      have h1 := htF_err x hx0 hx1 rowA
      have heq : ∀ i, vF rowA i = a_aux p (eF i) := fun i => by
        dsimp only [vF, rowA]; rw [dite_eq_right (by have := p.2; omega), dite_eq_right (by have := p.2; omega), dite_eq_right (by have := p.2; omega), dite_eq_right (by have := p.2; omega)]
        congr 1; exact Subtype.ext (by have := p.2; dsimp only; omega)
      simp_rw [heq] at h1
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
      have hrow_le : (rowA.1 : ℝ) ≤ 4 * (q : ℝ) * (p.1 : ℝ) := by
        have hkr : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
        have : (2 + data.k + q : ℝ) ≤ 3 * (q : ℝ) + 2 := by linarith only [hkr]
        dsimp only [rowA]; push_cast; nlinarith only [this, hp1, hq_big]
      have h4q : 4 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
      have hconst : 30004 * (2 ^ 12 : ℝ) ≤ (q : ℝ) ^ 6 :=
        (by norm_num : 30004 * (2 ^ 12 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 6).trans (pow_le_pow_left₀ (by norm_num) hq_big 6)
      have hbd : 30004 * (2 ^ 12 : ℝ) * (rowA.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (30 : ℕ) * (p.1 : ℝ) ^ 12 := by
        calc _ ≤ (q : ℝ) ^ 6 * ((q : ℝ) ^ 2 * (p.1 : ℝ)) ^ 12 := mul_le_mul hconst (pow_le_pow_left₀ (Nat.cast_nonneg _) (hrow_le.trans (mul_le_mul_of_nonneg_right h4q (Nat.cast_nonneg _))) 12) (by positivity) (by positivity)
          _ = (q : ℝ) ^ 30 * (p.1 : ℝ) ^ 12 := by ring
      have h1' : |∑ j ∈ F, ((if tF j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux p j| ≤
          30004 * (2 ^ 12 : ℝ) * (rowA.1 : ℝ) ^ 12 := by
        rw [hsum_F]; convert h1 using 2; exact Finset.sum_congr rfl fun i _ => by rw [htF_eF i]; rfl
      exact h1'.trans hbd
  · -- (C) Slow count in `F` on `[u, u + w_len]` with `m_slow_F * w_len ≤ 1`: `≤ C_direct_dist`!
    intro u w_len hw0 hmw
    let S_hit := F.filter fun j => isSlow j = true ∧ u ≤ tF j ∧ tF j ≤ u + w_len
    by_cases hhit : S_hit = ∅
    · simp only [S_hit] at hhit; rw [hhit, Finset.card_empty, Nat.cast_zero]; unfold C_direct_dist C_direct_row; positivity
    · let lo : ℝ := max 0 (min 1 u)
      let hi : ℝ := max 0 (min 1 (u + w_len))
      have hlo0 : 0 ≤ lo := le_max_left _ _
      have hhi1 : hi ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hlohi : lo ≤ hi := max_le_max_left 0 (min_le_min_left 1 (by linarith only [hw0]))
      have hlen : hi - lo ≤ w_len := by
        have hhi_le : hi ≤ lo + w_len := by
          refine max_le (by linarith only [hlo0, hw0]) ?_
          by_cases hu1 : 1 ≤ u
          · have hlo1 : lo = 1 := by dsimp only [lo]; rw [min_eq_left hu1, max_eq_right zero_le_one]
            exact (min_le_left _ _).trans (by linarith only [hlo1, hw0])
          · push Not at hu1
            by_cases hu0 : u ≤ 0
            · exact (min_le_right _ _).trans (by linarith only [hu0, hlo0])
            · push Not at hu0
              have hlou : lo = u := by dsimp only [lo]; rw [min_eq_right hu1.le, max_eq_right hu0.le]
              exact (min_le_right _ _).trans (by linarith only [hlou])
        linarith only [hhi_le]
      have hcard_le : (S_hit.card : ℝ) ≤
          ((∑ i : Fin F.card, (if tF_idx i ≤ hi then (1 : ℝ) else 0) * vF 2 i) -
            (∑ i : Fin F.card, (if tF_idx i ≤ lo then (1 : ℝ) else 0) * vF 2 i)) + 1 := by
        let S_strict := Finset.univ.filter fun i : Fin F.card => isSlow (eF i) = true ∧ lo < tF_idx i ∧ tF_idx i ≤ hi
        let S_eq := Finset.univ.filter fun i : Fin F.card => tF_idx i = lo
        have hcard_img : S_hit.card ≤ (S_strict ∪ S_eq).card := by
          have h1 : S_hit.card = (Finset.univ.filter fun i : Fin F.card => isSlow (eF i) = true ∧ u ≤ tF_idx i ∧ tF_idx i ≤ u + w_len).card :=
            Finset.card_bij (fun j hj => (F.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
              (fun j hj => by
                rcases Finset.mem_filter.mp hj with ⟨hjF, hs, ha, hb⟩
                have hEq : eF ((F.orderIsoOfFin rfl).symm ⟨j, hjF⟩) = j := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, hjF⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
                · rwa [hEq]
                · rw [← htF_eF, hEq]; exact ha
                · rw [← htF_eF, hEq]; exact hb)
              (fun j₁ hj₁ j₂ hj₂ h => by
                have := congrArg (fun x => ((F.orderIsoOfFin rfl) x : Fin n)) h; simpa using this)
              (fun i hi => by
                rcases Finset.mem_filter.mp hi with ⟨_, hs, ha, hb⟩
                exact ⟨eF i, Finset.mem_filter.mpr ⟨heF_mem i, hs, by rwa [htF_eF], by rwa [htF_eF]⟩, (F.orderIsoOfFin rfl).symm_apply_apply i⟩)
          rw [h1]; refine Finset.card_le_card fun i hi_mem => ?_
          rcases Finset.mem_filter.mp hi_mem with ⟨_, hs, ha, hb⟩
          have h01 : 0 < tF_idx i ∧ tF_idx i < 1 := ⟨lt_of_lt_of_le (by positivity) (htF_end i).1,
            lt_of_le_of_lt (htF_end i).2 (by linarith only [show (0 : ℝ) < 1 / (150000 * (F.card : ℝ)) by positivity])⟩
          have hlo_le : lo ≤ tF_idx i := max_le h01.1.le (min_le_of_right_le ha)
          have h_hi : tF_idx i ≤ hi := le_max_of_le_right (le_min h01.2.le hb)
          rcases eq_or_lt_of_le hlo_le with heq | hlt
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hlt, h_hi⟩)
        have hEq_le1 : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          htF_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hS_strict_eq : (S_strict.card : ℝ) =
            (∑ i : Fin F.card, (if tF_idx i ≤ hi then (1 : ℝ) else 0) * vF 2 i) -
            (∑ i : Fin F.card, (if tF_idx i ≤ lo then (1 : ℝ) else 0) * vF 2 i) := by
          rw [← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hv2 : vF 2 i = if isSlow (eF i) = true then 1 else 0 := by
            dsimp only [vF]; rw [dite_eq_right (by decide), dite_eq_left (by decide)]
          rw [hv2]
          by_cases h1 : tF_idx i ≤ hi <;> by_cases h2 : tF_idx i ≤ lo <;> by_cases hs : isSlow (eF i) = true
          · simp [h1, h2, hs, not_lt.mpr h2]
          · simp [h1, h2, hs]
          · simp [h1, h2, hs, lt_of_not_ge h2]
          · simp [h1, h2, hs]
          · exfalso; exact h1 (h2.trans hlohi)
          · simp [h1, h2, hs]
          · simp [h1, h2, hs]
          · simp [h1, h2, hs]
        have hcr : (S_hit.card : ℝ) ≤ (S_strict.card : ℝ) + (S_eq.card : ℝ) := by exact_mod_cast (hcard_img.trans (Finset.card_union_le _ _))
        have heqr : (S_eq.card : ℝ) ≤ 1 := by exact_mod_cast hEq_le1
        linarith only [hcr, heqr, hS_strict_eq]
      have h1 := htF_err hi (hlo0.trans hlohi) hhi1 2
      have h2 := htF_err lo hlo0 (hlohi.trans hhi1) 2
      have hq_diff : ∑ i : Fin F.card, (qF.eval i hi - qF.eval i lo) * vF 2 i ≤ 2 := by
        have hM1 : (bandM q) ^ (-200 : ℝ) ≤ 1 := hM200_le9.trans (by norm_num)
        have hms_eq : (Finset.univ.filter fun i : Fin F.card => isSlow (eF i) = true).card = (F.filter fun j => isSlow j = true).card :=
          Finset.card_bij (fun i _ => eF i) (fun i hi => Finset.mem_filter.mpr ⟨heF_mem i, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => eF.injective h)
            (fun j hj => ⟨(F.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hEq : eF ((F.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) = j := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
                rw [hEq]; exact (Finset.mem_filter.mp hj).2⟩, by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]⟩)
        calc _ ≤ ∑ i : Fin F.card, (2 * w_len) * (if isSlow (eF i) = true then (1 : ℝ) else 0) := Finset.sum_le_sum fun i _ => by
              have hv2 : vF 2 i = if isSlow (eF i) = true then 1 else 0 := by
                dsimp only [vF]; rw [dite_eq_right (by decide), dite_eq_left (by decide)]
              rw [hv2]
              have hs := (abs_le.mp (qF.slope_diff_le i hlo0 hlohi hhi1)).2
              have hle : qF.eval i hi - qF.eval i lo ≤ 2 * w_len := by nlinarith only [hs, hM1, hlen, hlohi]
              by_cases hd : isSlow (eF i) = true <;> simp [hd, hle]
          _ = 2 * (((F.filter fun j => isSlow j = true).card : ℝ) * w_len) := by
              rw [← Finset.mul_sum, ← hms_eq, Finset.card_filter, Nat.cast_sum]
              have : ∑ i : Fin F.card, (if isSlow (eF i) = true then (1 : ℝ) else 0) = ∑ i : Fin F.card, ((if isSlow (eF i) = true then (1 : ℕ) else 0 : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
              rw [this]; ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hmw (by norm_num)
          _ = 2 := by ring
      have hdiff_rew : ((∑ i : Fin F.card, (if tF_idx i ≤ hi then (1 : ℝ) else 0) * vF 2 i) -
            (∑ i : Fin F.card, (if tF_idx i ≤ lo then (1 : ℝ) else 0) * vF 2 i)) -
          ∑ i : Fin F.card, (qF.eval i hi - qF.eval i lo) * vF 2 i =
          (∑ i : Fin F.card, ((if tF_idx i ≤ hi then (1 : ℝ) else 0) - qF.eval i hi) * vF 2 i) -
          (∑ i : Fin F.card, ((if tF_idx i ≤ lo then (1 : ℝ) else 0) - qF.eval i lo) * vF 2 i) := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      have hcomb := (abs_le.mp ((abs_sub _ _).trans (add_le_add h1 h2))).2
      change (∑ i : Fin F.card, ((if tF_idx i ≤ hi then (1 : ℝ) else 0) - qF.eval i hi) * vF 2 i) -
        (∑ i : Fin F.card, ((if tF_idx i ≤ lo then (1 : ℝ) else 0) - qF.eval i lo) * vF 2 i) ≤ _ at hcomb
      rw [← hdiff_rew] at hcomb
      have h212 : ((2 : ℕ+).1 : ℝ) ^ (12 : ℕ) = (2 : ℝ) ^ (12 : ℕ) :=
        congrArg (· ^ (12 : ℕ)) pnat_two_val_real
      rw [h212] at hcomb
      dsimp only [S_hit] at hcard_le
      unfold C_direct_dist C_direct_row at *
      linarith only [hcard_le, hcomb, hq_diff]
  · -- (D) `qPrime.eval` formula (`eq:reassign`)!
    intro i x hx0 hx1
    dsimp only [qPrime]
    rw [ProfilePackage.prepend_eval _ _ _ _ _ _ _ _ _ _ _ _ i hx0 hx1, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ currBlk) fun b _ hb => by dsimp only [γNew, uClip]; rw [ite_eq_right hb, mul_zero, mul_zero]]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [zNew, γNew]; rw [← mul_assoc, div_mul_cancel₀ _ (hscaleR_pos b).ne', neg_mul]; rfl
  · -- (E) `eq:omitted` & auxiliary shift `≤ T^5` via `small_band_clip_omitted`!
    intro x _ _
    exact small_band_clip_omitted hq data hk_le currBlk bandCols F (uClip x) (huClip_l2 x) (hF_Ru_l1 x)
  · -- (F) `eq:clipping`: bounded-1-norm quotient identity in `currBlk` via `small_band_clip_quotient`!
    intro x hx0 hx1
    have hF_sub : F ⊆ bandCols := fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      rw [← heBand_img]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have htF_01 : ∀ j ∈ F, 0 < tF j ∧ tF j < 1 := fun j hj => by
      let i := (F.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have hEq : eF i = j := by change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
      rw [← hEq, htF_eF i]
      have hgap : (0 : ℝ) < 1 / (150000 * (F.card : ℝ)) :=
        div_pos one_pos (mul_pos (by norm_num) (by exact_mod_cast hF_pos))
      exact ⟨lt_of_lt_of_le hgap (htF_end i).1,
        lt_of_le_of_lt (htF_end i).2 (by linarith only [hgap])⟩
    have htF_cnt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        |∑ j ∈ F, ((if tF j ≤ t then (1 : ℝ) else 0) - qTilde.eval j t)| ≤ C_direct_row := fun t ht0 ht1 => by
      have h1 := htF_err t ht0 ht1 1
      have hv1_eq : ∀ i, vF 1 i = 1 := fun i => by dsimp only [vF]; rw [dite_eq_left (by decide)]
      simp_rw [hv1_eq, mul_one] at h1
      have hC1 : 30004 * (2 ^ 12 : ℝ) * ((1 : ℕ+).1 : ℝ) ^ 12 = C_direct_row := by
        unfold C_direct_row; rw [pnat_one_val_real, one_pow, mul_one]
      rw [hC1] at h1
      rw [hsum_F]; convert h1 using 2; exact Finset.sum_congr rfl fun i _ => by rw [htF_eF i]; rfl
    exact small_band_clip_quotient hq data D β bandCols F hband_eq hF_sub qTilde tF htF_01 htF_cnt a hclipped x hx0 hx1 (hF_Ru_l1 x)

/-! ### Part 3: Fast-Part Refilling (`prop:prior`), Deterministic Grid Perturbation, and `eq:difference`–`eq:variation` (Sections 11.2–11.3) -/

/-- Convenience lower bound `2^{1000} ≤ bandT q` for `IsLargeBandDim q`. -/
lemma bandT_ge_two_pow_1000 {q : ℕ} (hq : IsLargeBandDim q) :
    (2 : ℝ) ^ (1000 : ℕ) ≤ bandT q := by
  have hL : (1000 : ℝ) ≤ (bandL q : ℝ) :=
    (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ)).trans (by exact_mod_cast bandL_ge_two_pow_30 hq)
  have hL4 : (1000 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ 1000).trans hL
    have h3 : (1 : ℝ) ≤ (bandL q : ℝ) ^ (3 : ℕ) := one_le_pow₀ h1
    calc (1000 : ℝ) = 1000 * 1 := by ring
      _ ≤ (bandL q : ℝ) * (bandL q : ℝ) ^ (3 : ℕ) := mul_le_mul hL h3 zero_le_one (by linarith only [hL])
      _ = (bandL q : ℝ) ^ (4 : ℕ) := by ring
  unfold bandT
  rw [← Real.rpow_natCast (2 : ℝ) 1000]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL4

/-- Convenience lower bound `2^{100} ≤ bandT q` (avoids `norm_num` exponent > 256 warnings). -/
lemma bandT_ge_two_pow_100 {q : ℕ} (hq : IsLargeBandDim q) :
    (2 : ℝ) ^ (100 : ℕ) ≤ bandT q :=
  (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 1000)).trans (bandT_ge_two_pow_1000 hq)

/-- On `[0, 1)`, periodic dyadic linear interpolation `hatInterpDyadic j f t` of any function with
`f 0 = f 1` equals the cell linear interpolation `(1 - θ) • f u_c + θ • f v_c` on `[u_c, v_c]`. -/
lemma hatInterpDyadic_eq_cell_unit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) {f : ℝ → E} (hf01 : f 0 = f 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let c := leftCellIdx j t
    let h := (2 : ℝ) ^ (-(j : ℤ))
    let u_c := dyadicNode j c
    let v_c := u_c + h
    let θ := cellFrac j t
    0 ≤ u_c ∧ u_c ≤ t ∧ t < v_c ∧ v_c ≤ 1 ∧ 0 ≤ θ ∧ θ < 1 ∧
    t = u_c + θ * h ∧
    hatInterpDyadic j f t = (1 - θ) • f u_c + θ • f v_c := by
  intro c h u_c v_c θ
  have hpow_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hh_eq : h = 1 / (2 ^ j : ℝ) := by dsimp only [h]; rw [zpow_neg, zpow_natCast, one_div]
  have hfr_t : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1⟩
  have hfl_nn : 0 ≤ ⌊t * ((2 ^ j : ℕ) : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg ht0 (by positivity))
  have hc_val : (c.1 : ℝ) = (⌊t * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
    have hc_def : c.1 = Int.toNat ⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ := rfl
    rw [hc_def, hfr_t]
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hθ_eq : θ = t * (2 ^ j : ℝ) - (c.1 : ℝ) := by
    dsimp only [θ, cellFrac]
    rw [hfr_t, Int.fract, hc_val]; push_cast; ring
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hu_eq : u_c = (c.1 : ℝ) * h := by
    dsimp only [u_c, dyadicNode]; rw [hh_eq]; ring
  have ht_eq : t = u_c + θ * h := by
    rw [hu_eq, hθ_eq, hh_eq]; field_simp [hpow_pos.ne']; ring
  have hu0 : 0 ≤ u_c := by rw [hu_eq]; positivity
  have hut : u_c ≤ t := by rw [ht_eq]; linarith only [mul_nonneg hθ0 (by dsimp only [h]; positivity : 0 ≤ h)]
  have htv : t < v_c := by
    dsimp only [v_c]; rw [ht_eq]
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    nlinarith only [hθ1, hh_pos]
  have hv1 : v_c ≤ 1 := by
    dsimp only [v_c]; rw [hu_eq, hh_eq]
    have hc1 : ((c.1 + 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.2
    push_cast at hc1
    calc (c.1 : ℝ) * (1 / (2 ^ j : ℝ)) + 1 / (2 ^ j : ℝ)
        = ((c.1 : ℝ) + 1) / (2 ^ j : ℝ) := by ring
      _ ≤ (2 ^ j : ℝ) / (2 ^ j : ℝ) := div_le_div_of_nonneg_right hc1 hpow_pos.le
      _ = 1 := div_self hpow_pos.ne'
  have hr_eq : f (dyadicNode j (rightCellIdx j t)) = f v_c := by
    have hr_val : (rightCellIdx j t).1 = (c.1 + 1) % (2 ^ j) := rfl
    by_cases hlast : c.1 + 1 < 2 ^ j
    · congr 1
      dsimp only [v_c, u_c, dyadicNode]; rw [hr_val, Nat.mod_eq_of_lt hlast, hh_eq]
      push_cast; field_simp [hpow_pos.ne']
    · have hc_eq : c.1 + 1 = 2 ^ j := by have := c.2; omega
      have hr0 : dyadicNode j (rightCellIdx j t) = 0 := by
        dsimp only [dyadicNode]; rw [hr_val, hc_eq, Nat.mod_self]; simp
      have hv_eq1 : v_c = 1 := by
        dsimp only [v_c, u_c, dyadicNode]; rw [hh_eq]
        have hcr : (c.1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast hc_eq
        field_simp [hpow_pos.ne']; linarith only [hcr]
      rw [hr0, hv_eq1, hf01]
  refine ⟨hu0, hut, htv, hv1, hθ0, hθ1, ht_eq, ?_⟩
  rw [hatInterpDyadic_eq_cell, hr_eq]

/-- At `t = 1`, `hatInterpDyadic j f 1 = f 0`. -/
lemma hatInterpDyadic_at_one {E : Type*} [AddCommGroup E] [Module ℝ E] (j : ℕ) (f : ℝ → E) :
    hatInterpDyadic j f 1 = f 0 := by
  rw [hatInterpDyadic_eq_cell]
  have hfr : Int.fract (1 : ℝ) = 0 := Int.fract_one
  have hcf : cellFrac j 1 = 0 := by unfold cellFrac; rw [hfr, zero_mul, Int.fract_zero]
  have hl : leftCellIdx j 1 = ⟨0, pow_pos (by decide) j⟩ := by
    apply Fin.ext; change Int.toNat ⌊Int.fract (1 : ℝ) * ((2 ^ j : ℕ) : ℝ)⌋ = 0
    rw [hfr, zero_mul, Int.floor_zero]; simp
  have hd0 : dyadicNode j ⟨0, pow_pos (by decide) j⟩ = 0 := by simp [dyadicNode]
  rw [hcf, hl, hd0]; simp

/-- Every `x ∈ (0, 1]` lies in a unique half-open dyadic cell `(u_c, u_c + 2^{-j}]`. -/
lemma exists_unique_dyadic_halfopen (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ c : Fin (2 ^ j),
      dyadicNode j c < x ∧ x ≤ dyadicNode j c + (2 : ℝ) ^ (-(j : ℤ)) ∧
      ∀ c' : Fin (2 ^ j), dyadicNode j c' < x → x ≤ dyadicNode j c' + (2 : ℝ) ^ (-(j : ℤ)) → c' = c := by
  have hpow_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hh_eq : (2 : ℝ) ^ (-(j : ℤ)) = 1 / (2 ^ j : ℝ) := by rw [zpow_neg, zpow_natCast, one_div]
  let idx : ℕ := Nat.ceil (x * (2 ^ j : ℝ)) - 1
  have hceil_pos : 1 ≤ Nat.ceil (x * (2 ^ j : ℝ)) :=
    Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil (x * (2 ^ j : ℝ)); rw [h0] at this; simp at this; nlinarith only [hx0, hpow_pos, this])
  have hceil_le : Nat.ceil (x * (2 ^ j : ℝ)) ≤ 2 ^ j :=
    Nat.ceil_le.mpr (by push_cast; nlinarith only [hx1, hpow_pos])
  let c : Fin (2 ^ j) := ⟨idx, by omega⟩
  have hc_lt : dyadicNode j c < x := by
    dsimp only [c, idx, dyadicNode]
    rw [div_lt_iff₀ hpow_pos]
    have hlt := Nat.sub_one_lt_of_lt (Nat.ceil_pos.mpr (mul_pos hx0 hpow_pos))
    by_contra hge; push Not at hge
    have hle : Nat.ceil (x * (2 ^ j : ℝ)) ≤ Nat.ceil (x * (2 ^ j : ℝ)) - 1 :=
      Nat.ceil_le.mpr hge
    omega
  have hc_le : x ≤ dyadicNode j c + (2 : ℝ) ^ (-(j : ℤ)) := by
    dsimp only [c, idx, dyadicNode]; rw [hh_eq]
    have hadd : ((Nat.ceil (x * (2 ^ j : ℝ)) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (x * (2 ^ j : ℝ)) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    have hrew : ((Nat.ceil (x * (2 ^ j : ℝ)) - 1 : ℕ) : ℝ) / (2 ^ j : ℝ) + 1 / (2 ^ j : ℝ) =
        (Nat.ceil (x * (2 ^ j : ℝ)) : ℝ) / (2 ^ j : ℝ) := by
      rw [← add_div, hadd]
    rw [hrew, le_div_iff₀ hpow_pos]; exact Nat.le_ceil _
  refine ⟨c, hc_lt, hc_le, fun c' hc'1 hc'2 => ?_⟩
  apply Fin.ext
  have h1 : (c'.1 : ℝ) < (c.1 : ℝ) + 1 := by
    have hl : (c'.1 : ℝ) / (2 ^ j : ℝ) < (c.1 : ℝ) / (2 ^ j : ℝ) + 1 / (2 ^ j : ℝ) := by
      have := lt_of_lt_of_le hc'1 hc_le; dsimp only [dyadicNode] at this; rw [hh_eq] at this; exact this
    rw [← add_div, div_lt_div_iff_of_pos_right hpow_pos] at hl; exact hl
  have h2 : (c.1 : ℝ) < (c'.1 : ℝ) + 1 := by
    have hl : (c.1 : ℝ) / (2 ^ j : ℝ) < (c'.1 : ℝ) / (2 ^ j : ℝ) + 1 / (2 ^ j : ℝ) := by
      have := lt_of_lt_of_le hc_lt hc'2; dsimp only [dyadicNode] at this; rw [hh_eq] at this; exact this
    rw [← add_div, div_lt_div_iff_of_pos_right hpow_pos] at hl; exact hl
  have h1n : c'.1 < c.1 + 1 := by exact_mod_cast h1
  have h2n : c.1 < c'.1 + 1 := by exact_mod_cast h2
  omega

/-- Fixed deterministic perturbation grid `bandPerturbGrid q n_band ⊂ (0, 1)` of resolution
`K = max 2 ⌈2 * n_band * T^{40}⌉` (spacing `≤ T^{-40} / (2 n_band)`). -/
noncomputable def bandPerturbRes (q n_band : ℕ) : ℕ :=
  max 2 (Nat.ceil (2 * (n_band : ℝ) * (bandT q) ^ (40 : ℝ)))

noncomputable def bandPerturbGrid (q n_band : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (bandPerturbRes q n_band - 1)).image fun k : ℕ =>
    (k : ℝ) / (bandPerturbRes q n_band : ℝ)

/-- **Deterministic Grid Perturbation Lemma (Section 11.3)**:
given `n_band ≥ 1`, pre-perturbation marks `t1` in `[0, 1]` with `≤ C_nbhd` marks in every
`T^{-20}/n_band`-interval, and `earlierMarks` with `≤ C_prev * (q + 1)` marks within `2 T^{-21}/n_band`
of any point (`C_nbhd + C_prev ≤ 10^{10}`), greedily perturbs every mark of `bandCols` onto
`bandPerturbGrid q n_band` by at most `T^{-21}/n_band`, achieving separation `≥ T^{-25}/n_band` from
endpoints `{0, 1}`, all other marks in `bandCols`, and all `earlierMarks`! -/
theorem band_deterministic_perturb {q n : ℕ} (hq : IsLargeBandDim q)
    (bandCols : Finset (Fin n)) (hband_pos : 1 ≤ bandCols.card)
    (t1 : Fin n → ℝ) (ht1_01 : ∀ j ∈ bandCols, 0 ≤ t1 j ∧ t1 j ≤ 1)
    (C_nbhd C_prev : ℝ) (hC_nbhd : 0 ≤ C_nbhd) (hC_prev : 0 ≤ C_prev)
    (hC_sum : C_nbhd + C_prev ≤ (10 : ℝ) ^ (10 : ℕ))
    (ht1_crowd : ∀ u : ℝ,
      ((bandCols.filter fun j => u ≤ t1 j ∧ t1 j ≤ u + (bandT q) ^ (-20 : ℝ) / (bandCols.card : ℝ)).card : ℝ) ≤ C_nbhd)
    (earlierMarks : Finset ℝ)
    (hearlier_dens : ∀ u : ℝ,
      ((earlierMarks.filter fun y => |y - u| ≤ 2 * (bandT q) ^ (-21 : ℝ) / (bandCols.card : ℝ)).card : ℝ) ≤
        C_prev * ((q : ℝ) + 1)) :
    let n_b : ℕ := bandCols.card
    let r_move : ℝ := (bandT q) ^ (-21 : ℝ) / (n_b : ℝ)
    let r_sep : ℝ := (bandT q) ^ (-25 : ℝ) / (n_b : ℝ)
    ∃ tFinal : Fin n → ℝ,
      (∀ j ∈ bandCols, tFinal j ∈ bandPerturbGrid q n_b) ∧
      (∀ j ∈ bandCols, |tFinal j - t1 j| ≤ r_move) ∧
      (∀ j ∈ bandCols, r_sep ≤ tFinal j ∧ tFinal j ≤ 1 - r_sep) ∧
      (∀ j₁ ∈ bandCols, ∀ j₂ ∈ bandCols, j₁ ≠ j₂ → r_sep ≤ |tFinal j₁ - tFinal j₂|) ∧
      (∀ j ∈ bandCols, ∀ y ∈ earlierMarks, r_sep ≤ |tFinal j - y|) ∧
      (∀ x : ℝ, ((bandCols.filter fun j => (tFinal j ≤ x) ≠ (t1 j ≤ x)).card : ℝ) ≤ C_nbhd) := by
  classical
  intro n_b r_move r_sep
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast hband_pos
  have hnb_ge1 : (1 : ℝ) ≤ (n_b : ℝ) := by exact_mod_cast hband_pos
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hT_ge_10_10 : (10 : ℝ) ^ (10 : ℕ) ≤ bandT q := by
    have h1 : (10 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by
      have : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      calc (10 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) this 10
        _ = (2 : ℝ) ^ (40 : ℕ) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (100 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans hT_big
  have hq_le_T : (q : ℝ) ≤ bandT q := by
    simpa using (eq_hierarchy hq).1 1 (by norm_num) (by norm_num)
  have hT_pow_mono : ∀ {a b : ℝ}, a ≤ b → (bandT q) ^ a ≤ (bandT q) ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hT_gt1.le hab
  have hrm_pos : 0 < r_move := by dsimp only [r_move]; positivity
  have hrs_pos : 0 < r_sep := by dsimp only [r_sep]; positivity
  have hrm_le_qtr : r_move ≤ 1 / 4 := by
    dsimp only [r_move]
    have h1 : (bandT q) ^ (-21 : ℝ) ≤ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg hT_pos.le]
      have h4 : (4 : ℝ) ≤ (bandT q) ^ (21 : ℝ) := by
        calc (4 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ bandT q := hT_ge_10_10
          _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (bandT q) ^ (21 : ℝ) := hT_pow_mono (by norm_num)
      exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
    calc (bandT q) ^ (-21 : ℝ) / (n_b : ℝ) ≤ (bandT q) ^ (-21 : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hnb_ge1
      _ = (bandT q) ^ (-21 : ℝ) := div_one _
      _ ≤ 1 / 4 := h1
  have hrs_le_half_rm : r_sep ≤ (1 / 2 : ℝ) * r_move := by
    dsimp only [r_sep, r_move]
    have h2 : (2 : ℝ) ≤ (bandT q) ^ (4 : ℝ) := by
      calc (2 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ bandT q := hT_ge_10_10
        _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (bandT q) ^ (4 : ℝ) := hT_pow_mono (by norm_num)
    have hT4 : (bandT q) ^ (-25 : ℝ) ≤ (1 / 2 : ℝ) * (bandT q) ^ (-21 : ℝ) := by
      have heq : (bandT q) ^ (-25 : ℝ) = ((bandT q) ^ (4 : ℝ))⁻¹ * (bandT q) ^ (-21 : ℝ) := by
        rw [← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]; congr 1; norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h2)) (by positivity)
    calc (bandT q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ ((1 / 2 : ℝ) * (bandT q) ^ (-21 : ℝ)) / (n_b : ℝ) :=
          div_le_div_of_nonneg_right hT4 hnb_pos.le
      _ = (1 / 2 : ℝ) * ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) := by ring
  let K : ℕ := bandPerturbRes q n_b
  have h2nT40_ge2 : (2 : ℝ) ≤ 2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (bandT q) ^ (40 : ℝ) := (Real.rpow_zero _).symm.trans_le (hT_pow_mono (by norm_num))
    nlinarith only [hnb_ge1, h1]
  have hK_lo : 2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ) ≤ (K : ℝ) := by
    have hc : 2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ) ≤ (Nat.ceil (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have hle : Nat.ceil (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) ≤ K := le_max_right _ _
    exact hc.trans (by exact_mod_cast hle)
  have hK_hi : (K : ℝ) ≤ 3 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ) := by
    have hceil_ge2 : 2 ≤ Nat.ceil (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) := by
      exact_mod_cast (h2nT40_ge2.trans (Nat.le_ceil _))
    have hK_eq : K = Nat.ceil (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) := max_eq_right hceil_ge2
    rw [hK_eq]
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ))
    linarith only [hlt, h2nT40_ge2]
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by norm_num) (h2nT40_ge2.trans hK_lo)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hrmK_ge : 2 * (bandT q) ^ (19 : ℝ) ≤ r_move * (K : ℝ) := by
    dsimp only [r_move]
    calc 2 * (bandT q) ^ (19 : ℝ)
        = ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) * (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) := by
          field_simp [hnb_pos.ne']; rw [← Real.rpow_add hT_pos]; congr 2; norm_num
      _ ≤ ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_lo (by positivity)
  have hrsK_ge : 2 * (bandT q) ^ (15 : ℝ) ≤ r_sep * (K : ℝ) := by
    dsimp only [r_sep]
    calc 2 * (bandT q) ^ (15 : ℝ)
        = ((bandT q) ^ (-25 : ℝ) / (n_b : ℝ)) * (2 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) := by
          field_simp [hnb_pos.ne']; rw [← Real.rpow_add hT_pos]; congr 2; norm_num
      _ ≤ ((bandT q) ^ (-25 : ℝ) / (n_b : ℝ)) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_lo (by positivity)
  have hrsK_le : r_sep * (K : ℝ) ≤ 3 * (bandT q) ^ (15 : ℝ) := by
    dsimp only [r_sep]
    calc ((bandT q) ^ (-25 : ℝ) / (n_b : ℝ)) * (K : ℝ)
        ≤ ((bandT q) ^ (-25 : ℝ) / (n_b : ℝ)) * (3 * (n_b : ℝ) * (bandT q) ^ (40 : ℝ)) :=
          mul_le_mul_of_nonneg_left hK_hi (by positivity)
      _ = 3 * (bandT q) ^ (15 : ℝ) := by
          field_simp [hnb_pos.ne']; rw [← Real.rpow_add hT_pos]; congr 2; norm_num
  have hT15_ge2 : (2 : ℝ) ≤ (bandT q) ^ (15 : ℝ) := by
    calc (2 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
      _ ≤ bandT q := hT_ge_10_10
      _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (bandT q) ^ (15 : ℝ) := hT_pow_mono (by norm_num)
  let e : Fin n_b ≃ {j : Fin n // j ∈ bandCols} := (Fintype.equivFinOfCardEq (Fintype.card_coe bandCols)).symm
  have h6rm_le : 6 * r_move ≤ (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := by
    dsimp only [r_move]
    have h6 : (6 : ℝ) ≤ bandT q := (by norm_num : (6 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hT_ge_10_10
    have hT21 : 6 * (bandT q) ^ (-21 : ℝ) ≤ (bandT q) ^ (-20 : ℝ) := by
      calc 6 * (bandT q) ^ (-21 : ℝ) ≤ bandT q * (bandT q) ^ (-21 : ℝ) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = (bandT q) ^ (1 : ℝ) * (bandT q) ^ (-21 : ℝ) := by rw [Real.rpow_one]
        _ = (bandT q) ^ (-20 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    calc 6 * ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) = (6 * (bandT q) ^ (-21 : ℝ)) / (n_b : ℝ) := by ring
      _ ≤ (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := div_le_div_of_nonneg_right hT21 hnb_pos.le
  have hrec : ∀ (m : ℕ) (hm : m ≤ n_b),
      ∃ pos : Fin m → ℝ,
        (∀ i : Fin m, pos i ∈ bandPerturbGrid q n_b) ∧
        (∀ i : Fin m, |pos i - t1 (e ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1| ≤ r_move) ∧
        (∀ i : Fin m, r_sep ≤ pos i ∧ pos i ≤ 1 - r_sep) ∧
        (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → r_sep ≤ |pos i₁ - pos i₂|) ∧
        (∀ i : Fin m, ∀ y ∈ earlierMarks, r_sep ≤ |pos i - y|) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨pos, hpos_grid, hpos_move, hpos_end, hpos_sep, hpos_earl⟩ := ih (Nat.le_of_succ_le hm)
      let j_cur : Fin n := (e ⟨m, hm⟩).1
      have hj_cur : j_cur ∈ bandCols := (e ⟨m, hm⟩).2
      let t0 : ℝ := t1 j_cur
      have ht0_0 : 0 ≤ t0 := (ht1_01 j_cur hj_cur).1
      have ht0_1 : t0 ≤ 1 := (ht1_01 j_cur hj_cur).2
      let a : ℝ := if t0 ≤ 1 / 2 then t0 + r_sep else t0 - r_move
      let b : ℝ := if t0 ≤ 1 / 2 then t0 + r_move else t0 - r_sep
      have hab_props : r_sep ≤ a ∧ b ≤ 1 - r_sep ∧ (1 / 2 : ℝ) * r_move ≤ b - a ∧
          (∀ y : ℝ, a ≤ y → y ≤ b → |y - t0| ≤ r_move) := by
        dsimp only [a, b]
        split_ifs with hle
        · refine ⟨by linarith only [ht0_0], by linarith only [hle, hrm_le_qtr, hrs_le_half_rm, hrm_pos],
            by linarith only [hrs_le_half_rm], fun y hay hyb => ?_⟩
          rw [abs_le]; constructor <;> linarith only [hay, hyb, hrs_pos, hrm_pos]
        · push Not at hle
          refine ⟨by linarith only [hle, hrm_le_qtr, hrs_le_half_rm, hrm_pos], by linarith only [ht0_1],
            by linarith only [hrs_le_half_rm], fun y hay hyb => ?_⟩
          rw [abs_le]; constructor <;> linarith only [hay, hyb, hrs_pos, hrm_pos]
      let k_lo : ℕ := Nat.ceil (a * (K : ℝ))
      let k_hi : ℕ := Nat.floor (b * (K : ℝ))
      have hklo_ge1 : 1 ≤ k_lo := by
        have h1 : (1 : ℝ) < a * (K : ℝ) := by
          have haK : 2 * (bandT q) ^ (15 : ℝ) ≤ a * (K : ℝ) :=
            hrsK_ge.trans (mul_le_mul_of_nonneg_right hab_props.1 hK_pos.le)
          linarith only [haK, hT15_ge2]
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro h0; dsimp only [k_lo] at h0; have := Nat.le_ceil (a * (K : ℝ)); rw [h0] at this; simp at this; linarith only [h1, this])
      have hkhi_le : k_hi ≤ K - 1 := by
        have hbK : b * (K : ℝ) ≤ (K : ℝ) - 1 := by
          have h1 : b * (K : ℝ) ≤ (1 - r_sep) * (K : ℝ) := mul_le_mul_of_nonneg_right hab_props.2.1 hK_pos.le
          have h2 : (1 - r_sep) * (K : ℝ) = (K : ℝ) - r_sep * (K : ℝ) := by ring
          linarith only [h1, h2, hrsK_ge, hT15_ge2]
        have hb_nn : 0 ≤ b := hrs_pos.le.trans (hab_props.1.trans (by linarith only [hab_props.2.2.1, hrm_pos]))
        have hfl : (k_hi : ℝ) ≤ (K : ℝ) - 1 := (Nat.floor_le (mul_nonneg hb_nn hK_pos.le)).trans hbK
        have hKr : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
        rw [← hKr] at hfl; exact_mod_cast hfl
      let WinIdx : Finset ℕ := Finset.Icc k_lo k_hi
      have hWin_card : (1 / 2 : ℝ) * (bandT q) ^ (19 : ℝ) ≤ (WinIdx.card : ℝ) := by
        have hbaK : (bandT q) ^ (19 : ℝ) ≤ (b - a) * (K : ℝ) := by
          calc (bandT q) ^ (19 : ℝ) = (1 / 2 : ℝ) * (2 * (bandT q) ^ (19 : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * (r_move * (K : ℝ)) := mul_le_mul_of_nonneg_left hrmK_ge (by norm_num)
            _ = ((1 / 2 : ℝ) * r_move) * (K : ℝ) := by ring
            _ ≤ (b - a) * (K : ℝ) := mul_le_mul_of_nonneg_right hab_props.2.2.1 hK_pos.le
        have hlo_lt : (k_lo : ℝ) < a * (K : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg (hrs_pos.le.trans hab_props.1) hK_pos.le)
        have hhi_gt : b * (K : ℝ) - 1 < (k_hi : ℝ) := by
          have := Nat.lt_floor_add_one (b * (K : ℝ)); linarith only [this]
        have hT19 : (4 : ℝ) ≤ (bandT q) ^ (19 : ℝ) := by
          calc (4 : ℝ) ≤ 2 * (bandT q) ^ (15 : ℝ) := by linarith only [hT15_ge2]
            _ ≤ (bandT q) ^ (19 : ℝ) := by
                have h2T : (2 : ℝ) ≤ (bandT q) ^ (4 : ℝ) :=
                  ((by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hT_ge_10_10).trans
                    ((Real.rpow_one _).symm.trans_le (hT_pow_mono (by norm_num)))
                calc 2 * (bandT q) ^ (15 : ℝ) ≤ (bandT q) ^ (4 : ℝ) * (bandT q) ^ (15 : ℝ) :=
                      mul_le_mul_of_nonneg_right h2T (by positivity)
                  _ = (bandT q) ^ (19 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        have hle_lo_hi : k_lo ≤ k_hi := by
          have hreal : (k_lo : ℝ) < (k_hi : ℝ) := by linarith only [hbaK, hlo_lt, hhi_gt, hT19]
          exact_mod_cast hreal.le
        have hcard_eq : (WinIdx.card : ℝ) = (k_hi : ℝ) + 1 - (k_lo : ℝ) := by
          dsimp only [WinIdx]; rw [Nat.card_Icc]
          have : k_hi + 1 - k_lo + k_lo = k_hi + 1 := Nat.sub_add_cancel (by omega)
          have hr : ((k_hi + 1 - k_lo : ℕ) : ℝ) + (k_lo : ℝ) = (k_hi : ℝ) + 1 := by exact_mod_cast this
          linarith only [hr]
        rw [hcard_eq]; linarith only [hbaK, hlo_lt, hhi_gt, hT19]
      let NearEarl : Finset ℝ := earlierMarks.filter fun y => |y - t0| ≤ 2 * r_move
      let NearPrev : Finset (Fin m) := Finset.univ.filter fun i => |pos i - t0| ≤ 2 * r_move
      have hNearPrev_card : (NearPrev.card : ℝ) ≤ C_nbhd := by
        let fInj : Fin m → Fin n := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩).1
        have hf_inj : Function.Injective fInj := fun i₁ i₂ h => by
          have hsub : (e ⟨i₁.1, lt_of_lt_of_le i₁.2 (Nat.le_of_succ_le hm)⟩) =
              (e ⟨i₂.1, lt_of_lt_of_le i₂.2 (Nat.le_of_succ_le hm)⟩) := Subtype.ext h
          have hfin := e.injective hsub
          exact Fin.ext (Fin.mk.inj hfin)
        have himg_sub : NearPrev.image fInj ⊆
            bandCols.filter fun j => (t0 - 3 * r_move) ≤ t1 j ∧ t1 j ≤ (t0 - 3 * r_move) + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_bd : |pos i - t0| ≤ 2 * r_move := (Finset.mem_filter.mp hi).2
          have hmv : |pos i - t1 (fInj i)| ≤ r_move := hpos_move i
          have hdist : |t1 (fInj i) - t0| ≤ 3 * r_move := by
            have hrew : t1 (fInj i) - t0 = (pos i - t0) - (pos i - t1 (fInj i)) := by ring
            rw [hrew]; exact (abs_sub _ _).trans (by linarith only [hi_bd, hmv])
          refine Finset.mem_filter.mpr ⟨(e ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩).2, ?_, ?_⟩
          · linarith only [(abs_le.mp hdist).1]
          · linarith only [(abs_le.mp hdist).2, h6rm_le]
        calc (NearPrev.card : ℝ) = ((NearPrev.image fInj).card : ℝ) := by rw [Finset.card_image_of_injective _ hf_inj]
          _ ≤ ((bandCols.filter fun j => (t0 - 3 * r_move) ≤ t1 j ∧
                t1 j ≤ (t0 - 3 * r_move) + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card himg_sub
          _ ≤ C_nbhd := ht1_crowd (t0 - 3 * r_move)
      let BadCenters : Finset ℝ := NearEarl ∪ NearPrev.image pos
      have hBad_card : (BadCenters.card : ℝ) ≤ C_prev * ((q : ℝ) + 1) + C_nbhd := by
        have hu : BadCenters.card ≤ NearEarl.card + (NearPrev.image pos).card := Finset.card_union_le _ _
        have hi : (NearPrev.image pos).card ≤ NearPrev.card := Finset.card_image_le
        have huR : (BadCenters.card : ℝ) ≤ (NearEarl.card : ℝ) + (NearPrev.card : ℝ) := by exact_mod_cast hu.trans (Nat.add_le_add_left hi _)
        have hNearEarl : (NearEarl.card : ℝ) ≤ C_prev * ((q : ℝ) + 1) := by
          have h1 := hearlier_dens t0
          have h2rm : 2 * r_move = 2 * (bandT q) ^ (-21 : ℝ) / (n_b : ℝ) := by dsimp only [r_move]; ring
          dsimp only [NearEarl]; simp_rw [h2rm]; exact h1
        linarith only [huR, hNearEarl, hNearPrev_card]
      let ForbFor : ℝ → Finset ℕ := fun p => WinIdx.filter fun k => |(k : ℝ) / (K : ℝ) - p| < r_sep
      have hForbFor_card : ∀ p : ℝ, ((ForbFor p).card : ℝ) ≤ 7 * (bandT q) ^ (15 : ℝ) := fun p => by
        let loI : ℤ := ⌊p * (K : ℝ) - r_sep * (K : ℝ)⌋
        let hiI : ℤ := ⌈p * (K : ℝ) + r_sep * (K : ℝ)⌉
        have hsub : ForbFor p ⊆ Finset.Icc (Int.toNat loI) (Int.toNat hiI) := by
          intro k hk
          have hlt := (Finset.mem_filter.mp hk).2
          have habs : |(k : ℝ) - p * (K : ℝ)| < r_sep * (K : ℝ) := by
            have hrew : (k : ℝ) - p * (K : ℝ) = ((k : ℝ) / (K : ℝ) - p) * (K : ℝ) := by field_simp [hK_pos.ne']
            rw [hrew, abs_mul, abs_of_pos hK_pos]; exact mul_lt_mul_of_pos_right hlt hK_pos
          have hk_lo_r : p * (K : ℝ) - r_sep * (K : ℝ) < (k : ℝ) := by linarith only [(abs_lt.mp habs).1]
          have hk_hi_r : (k : ℝ) < p * (K : ℝ) + r_sep * (K : ℝ) := by linarith only [(abs_lt.mp habs).2]
          have h1 : loI ≤ (k : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith only [hk_lo_r])
          have h2 : (k : ℤ) ≤ hiI := Int.le_ceil_iff.mpr (by push_cast; linarith only [hk_hi_r])
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hcard_le : ((ForbFor p).card : ℝ) ≤ ((Int.toNat hiI + 1 - Int.toNat loI : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Nat.card_Icc _ _).le
        rcases le_or_gt 0 hiI with hhi0 | hhi_neg
        · have hspan : ((Int.toNat hiI + 1 - Int.toNat loI : ℕ) : ℝ) ≤ 2 * (r_sep * (K : ℝ)) + 3 := by
            have hhi_lt : (hiI : ℝ) < p * (K : ℝ) + r_sep * (K : ℝ) + 1 := Int.ceil_lt_add_one _
            have hlo_gt : p * (K : ℝ) - r_sep * (K : ℝ) - 1 < (loI : ℝ) := by
              have := Int.lt_floor_add_one (p * (K : ℝ) - r_sep * (K : ℝ)); linarith only [this]
            have hcast_hi : ((Int.toNat hiI : ℕ) : ℝ) = (hiI : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi0
            by_cases hlo0 : 0 ≤ loI
            · have hcast_lo : ((Int.toNat loI : ℕ) : ℝ) = (loI : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlo0
              have hle : Int.toNat loI ≤ Int.toNat hiI + 1 := by
                have h1 := Int.floor_le (p * (K : ℝ) - r_sep * (K : ℝ))
                have h2 := Int.le_ceil (p * (K : ℝ) + r_sep * (K : ℝ))
                have hlr : (loI : ℝ) ≤ (hiI : ℝ) := by linarith only [h1, h2, mul_pos hrs_pos hK_pos]
                have hli : loI ≤ hiI := by exact_mod_cast hlr
                omega
              have hsub_r : ((Int.toNat hiI + 1 - Int.toNat loI : ℕ) : ℝ) = (hiI : ℝ) + 1 - (loI : ℝ) := by
                rw [Nat.cast_sub hle]; push_cast; rw [hcast_hi, hcast_lo]
              rw [hsub_r]; linarith only [hhi_lt, hlo_gt]
            · push Not at hlo0
              have hlo_z : Int.toNat loI = 0 := Int.toNat_of_nonpos hlo0.le
              rw [hlo_z, Nat.sub_zero]; push_cast; rw [hcast_hi]
              have hlo_le0 : (loI : ℝ) ≤ 0 := by exact_mod_cast hlo0.le
              linarith only [hhi_lt, hlo_gt, hlo_le0]
          calc ((ForbFor p).card : ℝ) ≤ 2 * (r_sep * (K : ℝ)) + 3 := hcard_le.trans hspan
            _ ≤ 2 * (3 * (bandT q) ^ (15 : ℝ)) + 3 := by linarith only [hrsK_le]
            _ ≤ 7 * (bandT q) ^ (15 : ℝ) := by
                have h3 : (3 : ℝ) ≤ (bandT q) ^ (15 : ℝ) :=
                  ((by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)).trans hT_ge_10_10).trans
                    ((Real.rpow_one _).symm.trans_le (hT_pow_mono (by norm_num)))
                linarith only [h3]
        · have hhi_z : Int.toNat hiI = 0 := Int.toNat_of_nonpos hhi_neg.le
          have hle1 : ((Int.toNat hiI + 1 - Int.toNat loI : ℕ) : ℝ) ≤ 1 := by
            rw [hhi_z]; exact_mod_cast (show 0 + 1 - Int.toNat loI ≤ 1 by omega)
          exact (hcard_le.trans hle1).trans (by linarith only [hT15_ge2])
      let ForbAll : Finset ℕ := BadCenters.biUnion ForbFor
      have hForbAll_lt : ForbAll.card < WinIdx.card := by
        have hsum_le : (ForbAll.card : ℝ) ≤ (BadCenters.card : ℝ) * (7 * (bandT q) ^ (15 : ℝ)) := by
          have h1 : ForbAll.card ≤ ∑ p ∈ BadCenters, (ForbFor p).card := Finset.card_biUnion_le
          calc (ForbAll.card : ℝ) ≤ ∑ p ∈ BadCenters, ((ForbFor p).card : ℝ) := by exact_mod_cast h1
            _ ≤ ∑ _p ∈ BadCenters, 7 * (bandT q) ^ (15 : ℝ) := Finset.sum_le_sum fun p _ => hForbFor_card p
            _ = (BadCenters.card : ℝ) * (7 * (bandT q) ^ (15 : ℝ)) := by simp
        have hBad_T2 : (BadCenters.card : ℝ) ≤ 2 * (bandT q) ^ (2 : ℝ) := by
          have hC_T : C_prev * ((q : ℝ) + 1) + C_nbhd ≤ (10 : ℝ) ^ (10 : ℕ) * (bandT q + 1) + (10 : ℝ) ^ (10 : ℕ) := by
            have hcp : C_prev ≤ (10 : ℝ) ^ (10 : ℕ) := by linarith only [hC_sum, hC_nbhd]
            have hcn : C_nbhd ≤ (10 : ℝ) ^ (10 : ℕ) := by linarith only [hC_sum, hC_prev]
            have hq1 : (q : ℝ) + 1 ≤ bandT q + 1 := by linarith only [hq_le_T]
            nlinarith only [hcp, hcn, hq1, hC_prev, hT_pos]
          have hT2 : (10 : ℝ) ^ (10 : ℕ) * (bandT q + 1) + (10 : ℝ) ^ (10 : ℕ) ≤ 2 * (bandT q) ^ (2 : ℝ) := by
            have hsq : (bandT q) ^ (2 : ℝ) = bandT q * bandT q := by
              rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
            rw [hsq]; nlinarith only [hT_ge_10_10, hT_gt1]
          exact hBad_card.trans (hC_T.trans hT2)
        have hstrict : (ForbAll.card : ℝ) < (WinIdx.card : ℝ) := by
          have h14_lt : 14 * (bandT q) ^ (17 : ℝ) < (1 / 2 : ℝ) * (bandT q) ^ (19 : ℝ) := by
            have h28 : (28 : ℝ) < (bandT q) ^ (2 : ℝ) := by
              have h1 : (28 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by norm_num
              have h2 : bandT q ≤ (bandT q) ^ (2 : ℝ) := (Real.rpow_one _).symm.trans_le (hT_pow_mono (by norm_num))
              linarith only [h1, hT_ge_10_10, h2]
            have hmul := mul_lt_mul_of_pos_right h28 (by positivity : 0 < (1 / 2 : ℝ) * (bandT q) ^ (17 : ℝ))
            have hL : 28 * ((1 / 2 : ℝ) * (bandT q) ^ (17 : ℝ)) = 14 * (bandT q) ^ (17 : ℝ) := by ring
            have hR : (bandT q) ^ (2 : ℝ) * ((1 / 2 : ℝ) * (bandT q) ^ (17 : ℝ)) = (1 / 2 : ℝ) * (bandT q) ^ (19 : ℝ) := by
              rw [mul_left_comm, ← Real.rpow_add hT_pos]; congr 2; norm_num
            rw [hL, hR] at hmul; exact hmul
          have hprod : (2 * (bandT q) ^ (2 : ℝ)) * (7 * (bandT q) ^ (15 : ℝ)) = 14 * (bandT q) ^ (17 : ℝ) := by
            have hadd : (bandT q) ^ (2 : ℝ) * (bandT q) ^ (15 : ℝ) = (bandT q) ^ (17 : ℝ) := by
              rw [← Real.rpow_add hT_pos]; congr 1; norm_num
            calc (2 * (bandT q) ^ (2 : ℝ)) * (7 * (bandT q) ^ (15 : ℝ))
                = 14 * ((bandT q) ^ (2 : ℝ) * (bandT q) ^ (15 : ℝ)) := by ring
              _ = 14 * (bandT q) ^ (17 : ℝ) := by rw [hadd]
          calc (ForbAll.card : ℝ) ≤ (2 * (bandT q) ^ (2 : ℝ)) * (7 * (bandT q) ^ (15 : ℝ)) :=
                hsum_le.trans (mul_le_mul_of_nonneg_right hBad_T2 (by positivity))
            _ = 14 * (bandT q) ^ (17 : ℝ) := hprod
            _ < (1 / 2 : ℝ) * (bandT q) ^ (19 : ℝ) := h14_lt
            _ ≤ (WinIdx.card : ℝ) := hWin_card
        exact_mod_cast hstrict
      obtain ⟨k_star, hk_win, hk_not_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForbAll_lt
      let y_star : ℝ := (k_star : ℝ) / (K : ℝ)
      have hy_ab : a ≤ y_star ∧ y_star ≤ b := by
        have hk_icc := Finset.mem_Icc.mp hk_win
        constructor
        · rw [le_div_iff₀ hK_pos]
          exact (Nat.le_ceil (a * (K : ℝ))).trans (by exact_mod_cast hk_icc.1)
        · rw [div_le_iff₀ hK_pos]
          exact (by exact_mod_cast hk_icc.2 : (k_star : ℝ) ≤ (k_hi : ℝ)).trans
            (Nat.floor_le (mul_nonneg (hrs_pos.le.trans (hab_props.1.trans (by linarith only [hab_props.2.2.1, hrm_pos]))) hK_pos.le))
      have hy_grid : y_star ∈ bandPerturbGrid q n_b := by
        have hk_icc := Finset.mem_Icc.mp hk_win
        exact Finset.mem_image.mpr ⟨k_star, Finset.mem_Icc.mpr ⟨hklo_ge1.trans hk_icc.1, hk_icc.2.trans hkhi_le⟩, rfl⟩
      have hy_move : |y_star - t0| ≤ r_move := hab_props.2.2.2 y_star hy_ab.1 hy_ab.2
      have hy_end : r_sep ≤ y_star ∧ y_star ≤ 1 - r_sep :=
        ⟨hab_props.1.trans hy_ab.1, hy_ab.2.trans hab_props.2.1⟩
      have hy_avoid_bad : ∀ p ∈ BadCenters, r_sep ≤ |y_star - p| := fun p hp => by
        by_contra hlt; push Not at hlt
        exact hk_not_forb (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hk_win, hlt⟩⟩)
      have hy_avoid_any : ∀ p : ℝ, (p ∈ BadCenters ∨ 2 * r_move < |p - t0|) → r_sep ≤ |y_star - p| := fun p hp => by
        rcases hp with hmem | hfar
        · exact hy_avoid_bad p hmem
        · have htri : |p - t0| ≤ |y_star - t0| + |y_star - p| := by
            have hrew : p - t0 = (y_star - t0) - (y_star - p) := by ring
            rw [hrew]; exact abs_sub _ _
          linarith only [hfar, htri, hy_move, hrs_le_half_rm, hrm_pos]
      let pos' : Fin (m + 1) → ℝ := fun i => if hlt : i.1 < m then pos ⟨i.1, hlt⟩ else y_star
      refine ⟨pos', fun i => ?_, fun i => ?_, fun i => ?_, fun i₁ i₂ hne => ?_, fun i y hy => ?_⟩
      · dsimp only [pos']; split_ifs with hlt
        · exact hpos_grid ⟨i.1, hlt⟩
        · exact hy_grid
      · dsimp only [pos']; split_ifs with hlt
        · exact hpos_move ⟨i.1, hlt⟩
        · have hm_eq : i.1 = m := by omega
          simpa only [hm_eq, t0, j_cur] using hy_move
      · dsimp only [pos']; split_ifs with hlt
        · exact hpos_end ⟨i.1, hlt⟩
        · exact hy_end
      · dsimp only [pos']; split_ifs with h1 h2 h2'
        · exact hpos_sep ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
        · rw [abs_sub_comm]
          refine hy_avoid_any (pos ⟨i₁.1, h1⟩) ?_
          by_cases hnear : |pos ⟨i₁.1, h1⟩ - t0| ≤ 2 * r_move
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, rfl⟩))
          · exact Or.inr (lt_of_not_ge hnear)
        · refine hy_avoid_any (pos ⟨i₂.1, h2'⟩) ?_
          by_cases hnear : |pos ⟨i₂.1, h2'⟩ - t0| ≤ 2 * r_move
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i₂.1, h2'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, rfl⟩))
          · exact Or.inr (lt_of_not_ge hnear)
        · exfalso; exact hne (Fin.ext (by omega))
      · dsimp only [pos']; split_ifs with hlt
        · exact hpos_earl ⟨i.1, hlt⟩ y hy
        · refine hy_avoid_any y ?_
          by_cases hnear : |y - t0| ≤ 2 * r_move
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hnear⟩))
          · exact Or.inr (lt_of_not_ge hnear)
  obtain ⟨pos, hpos_grid, hpos_move, hpos_end, hpos_sep, hpos_earl⟩ := hrec n_b le_rfl
  let tFinal : Fin n → ℝ := fun j => if hj : j ∈ bandCols then pos (e.symm ⟨j, hj⟩) else 0
  have htF_eq : ∀ j (hj : j ∈ bandCols), tFinal j = pos (e.symm ⟨j, hj⟩) := fun j hj => dite_eq_left hj
  have htF_move : ∀ j ∈ bandCols, |tFinal j - t1 j| ≤ r_move := fun j hj => by
    rw [htF_eq j hj]
    have hinv : (e ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2⟩).1 = j :=
      congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have h := hpos_move (e.symm ⟨j, hj⟩)
    rwa [hinv] at h
  refine ⟨tFinal,
    fun j hj => by rw [htF_eq j hj]; exact hpos_grid _,
    htF_move,
    fun j hj => by rw [htF_eq j hj]; exact hpos_end _,
    fun j₁ hj₁ j₂ hj₂ hne => by
      rw [htF_eq j₁ hj₁, htF_eq j₂ hj₂]
      exact hpos_sep _ _ (fun heq => hne (congrArg Subtype.val (e.symm.injective heq))),
    fun j hj y hy => by rw [htF_eq j hj]; exact hpos_earl _ y hy,
    fun x => ?_⟩
  have hsub : (bandCols.filter fun j => (tFinal j ≤ x) ≠ (t1 j ≤ x)) ⊆
      bandCols.filter fun j => (x - r_move) ≤ t1 j ∧ t1 j ≤ (x - r_move) + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := by
    intro j hj
    have hmem := (Finset.mem_filter.mp hj).1
    have hneq := (Finset.mem_filter.mp hj).2
    have hmv := htF_move j hmem
    have hclose : |t1 j - x| ≤ r_move := by
      by_cases h1 : t1 j ≤ x
      · have h2 : ¬(tFinal j ≤ x) := fun h => hneq (by simp [h, h1])
        push Not at h2
        rw [abs_le]; constructor <;> linarith only [h1, h2, (abs_le.mp hmv).2]
      · push Not at h1
        have h2 : tFinal j ≤ x := by by_contra h; exact hneq (by simp [h, not_le.mpr h1])
        rw [abs_le]; constructor <;> linarith only [h1, h2, (abs_le.mp hmv).1]
    refine Finset.mem_filter.mpr ⟨hmem, by linarith only [(abs_le.mp hclose).1], ?_⟩
    linarith only [(abs_le.mp hclose).2, h6rm_le, hrm_pos]
  calc ((bandCols.filter fun j => (tFinal j ≤ x) ≠ (t1 j ≤ x)).card : ℝ)
      ≤ ((bandCols.filter fun j => (x - r_move) ≤ t1 j ∧
            t1 j ≤ (x - r_move) + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ C_nbhd := ht1_crowd (x - r_move)

/-- Absolute crowding constant for preliminary marks on any `T^{-1}/n_band`-interval. -/
def C_prelim_crowd : ℝ := 400000

/-- Absolute slow-mark cell count constant on any `h_e`-cell at a nonfinal band. -/
def C_slow_cell : ℝ := 20 + C_direct_dist + 4

/-- Absolute `ℓ¹` norm bound for the individual-column part of `R_a(t)` (`eq:cell`). -/
def C_fill_l1 : ℝ := (C_prelim_crowd + 1) + C_prelim_crowd + C_slow_cell + 2

/-- Absolute earlier-band density constant (`6 * (C_prelim_crowd + 1)`). -/
def C_earlier_dens : ℝ := 6 * (C_prelim_crowd + 1)

/-- Helper for `band_fill_refill_cell`: evaluate `prop_prior` bounds at any point `x ∈ [u_c, u_c + h_e]`. -/
private lemma band_fill_refill_cell_eval {d m_ext q n l : ℕ} (hd : 1 ≤ d)
    (hq2 : 2 ≤ q) (hq_pos : (0 : ℝ) < (q : ℝ)) (hq_big : (1000 : ℝ) ≤ (q : ℝ))
    (hT_pos : 0 < bandT q) (hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q) (hT_gt1 : 1 < bandT q)
    (hb0 : 0 < classB l) (hCprior_ge1 : (1 : ℝ) ≤ C_prior_final)
    (Ehat : ExtSpace d m_ext) {H_g H_f : Submodule ℝ (Fin m_ext → ℝ)} (hHgHf : H_g ≤ H_f)
    (hr_fast_2q : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (vHat : Fin n → Fin m_ext → ℝ)
    (Fc : Finset (Fin n)) (eF : Fin Fc.card ≃ {j : Fin n // j ∈ Fc})
    (u_c h_e : ℝ) (hhe_pos : 0 < h_e)
    (k_mid : Fin (2 ^ j_a))
    (hwt_mid : ∀ x : ℝ, u_c ≤ x → x ≤ u_c + h_e → (1 / 3 : ℝ) ≤ hatWeight j_a x k_mid)
    (hQ_pow_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q)
    (vF : Fin Fc.card → Fin m_ext → ℝ) (hvF_eq : ∀ i, vF i = (1 / 2 : ℝ) • vHat (eF i).1)
    (aPack : ℕ+ → Fin Fc.card → ℝ)
    (haPack_Z : ∀ (b : Fin data.k) (i : Fin Fc.card),
      aPack ⟨b.1 + 2, by omega⟩ i = data.Z b (eF i).1 / (4 * bandT q * Real.sqrt (q : ℝ)))
    (haPack_E0 : ∀ (row : Fin q) (i : Fin Fc.card),
      aPack ⟨2 + data.k + row.1, by omega⟩ i =
        data.E row (eF i).1 / (2 * Real.sqrt (q : ℝ) * bandEps q))
    (haPack_aux : ∀ (p : ℕ+) (i : Fin Fc.card),
      aPack ⟨1 + data.k + q + p.1, by omega⟩ i = a_aux p (eF i).1)
    (sRaw : Fin Fc.card → ℝ) (s_c : Fin n → ℝ)
    (hs_c_eq : ∀ (j : Fin n) (hj : j ∈ Fc), s_c j = u_c + h_e * sRaw (eF.symm ⟨j, hj⟩))
    (hrow_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ p : ℕ+,
      |∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) * aPack p i| ≤
        ((2 + Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℕ) : ℝ) ^ (C_prior_exp : ℕ) *
          (p.1 : ℝ) ^ (12 : ℕ))
    (hpair_all : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
      ∃ e0 : Fin m_ext → ℝ,
        e0 ∈ H_f ∧
        (e0 - ∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) • vF i) ∈ H_g ∧
        extSeminorm Ehat e0 ≤
          ((2 + Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ∧
        |dotProduct (lawMean μ - lawMean (ν_node k_mid)) (Ehat.V.mulVec e0)| ≤
          (C_prior_final ^ (1 + logStar (2 + Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g))) /
            Real.sqrt (d : ℝ)) * costCb Ehat (classB l) H_f H_g (ν_node k_mid) μ)
    (x : ℝ) (hux : u_c ≤ x) (hxv : x ≤ u_c + h_e) :
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    let θ := (x - u_c) / h_e
    l2Norm (fun b : Fin data.k => ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤ (bandT q) ^ (3 : ℝ) ∧
    (∀ row : Fin q, |∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ)) ∧
    (∀ p : ℕ+, |∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j| ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ 12) ∧
    ∃ node : Fin (2 ^ j_a),
      (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        ∃ e : Fin m_ext → ℝ,
          e ∈ H_f ∧
          (∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) - e ∈ H_g ∧
          extSeminorm Ehat e ≤ bandT q ∧
          |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
            (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
              costCb Ehat (classB l) H_f H_g (ν_node node) μ := by
  intro E0 θ
  set r_fast := Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g)
  let Q_f : ℝ := ((2 + r_fast : ℕ) : ℝ)
  have hQf_le : Q_f ≤ ((2 + 2 * q : ℕ) : ℝ) := by
    dsimp only [Q_f]; exact_mod_cast Nat.add_le_add_left hr_fast_2q 2
  have hQf_pos : 0 < Q_f := by dsimp only [Q_f]; positivity
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hux]) hhe_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hhe_pos).mpr (by linarith only [hxv])
  have hrow_bd : ∀ p : ℕ+, |∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) * aPack p i| ≤
      Q_f ^ (C_prior_exp : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := hrow_all θ hθ0 hθ1
  have hind_eq : ∀ i : Fin Fc.card, (s_c (eF i).1 ≤ x) ↔ (sRaw i ≤ θ) := fun i => by
    rw [hs_c_eq (eF i).1 (eF i).2, eF.symm_apply_apply]
    dsimp only [θ]
    rw [le_div_iff₀ hhe_pos]; constructor <;> intro h <;> linarith only [h]
  have hsum_Fc : ∀ {E : Type} [AddCommGroup E] (f : Fin n → E),
      ∑ j ∈ Fc, f j = ∑ i : Fin Fc.card, f (eF i).1 := fun f => by
    rw [← Finset.sum_attach Fc]
    exact (Fintype.sum_equiv eF (fun i => f (eF i).1) (fun j => f j.1) fun _ => rfl).symm
  have hZ_bd : l2Norm (fun b : Fin data.k => ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤ (bandT q) ^ (3 : ℝ) := by
    have hcoord : ∀ b : Fin data.k,
        |∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j| ≤
          (4 * bandT q * Real.sqrt (q : ℝ)) * (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)) := fun b => by
      let p : ℕ+ := ⟨b.1 + 2, by omega⟩
      have hden_pos : 0 < 4 * bandT q * Real.sqrt (q : ℝ) :=
        mul_pos (mul_pos (by norm_num) hT_pos) (Real.sqrt_pos.mpr hq_pos)
      have hsum_eq : ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j =
          (4 * bandT q * Real.sqrt (q : ℝ)) *
            ∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) * aPack p i := by
        rw [hsum_Fc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [haPack_Z b i, if_congr (hind_eq i) rfl rfl]
        rw [mul_div_assoc', mul_comm (4 * bandT q * Real.sqrt (q : ℝ)), div_mul_cancel₀ _ hden_pos.ne']
      rw [hsum_eq, abs_mul, abs_of_pos hden_pos]
      have hp_le : (p.1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) := by
        dsimp only [p]; exact_mod_cast (show b.1 + 2 ≤ 2 + 2 * q by have := b.2; omega)
      exact mul_le_mul_of_nonneg_left ((hrow_bd p).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12) (pow_nonneg hQf_pos.le _))) hden_pos.le
    have hsq_le : l2NormSq (fun b : Fin data.k => ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤
        ((bandT q) ^ (3 : ℝ)) ^ 2 := by
      unfold l2NormSq
      have hB_le : Real.sqrt (2 * (q : ℝ)) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
          (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ))) ≤ (bandT q) ^ (3 : ℝ) := by
        have hrt2 : Real.sqrt (2 * (q : ℝ)) * Real.sqrt (q : ℝ) ≤ 2 * (q : ℝ) := by
          rw [← Real.sqrt_mul (by linarith only [hq_pos])]
          calc Real.sqrt (2 * (q : ℝ) * (q : ℝ)) ≤ Real.sqrt ((2 * (q : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith only [hq_pos])
            _ = 2 * (q : ℝ) := Real.sqrt_sq (by linarith only [hq_pos])
        have hQ_all : Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQf_pos.le hQf_le _)
            (pow_nonneg (Nat.cast_nonneg _) _)) (by linarith only [hq_pos])).trans
            (by simpa only [pow_add] using hQ_pow_le_T)
        have hQ_nn : 0 ≤ Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) :=
          mul_nonneg (pow_nonneg hQf_pos.le _) (pow_nonneg (Nat.cast_nonneg _) _)
        calc Real.sqrt (2 * (q : ℝ)) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)))
            = 4 * bandT q * (Real.sqrt (2 * (q : ℝ)) * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)) := by ring
          _ ≤ 4 * bandT q * (2 * (q : ℝ)) * (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt2 (by linarith only [hT_pos])) hQ_nn
          _ ≤ bandT q * (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) := by
              have hnn : 0 ≤ bandT q * (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)) * (q : ℝ) :=
                mul_nonneg (mul_nonneg hT_pos.le hQ_nn) hq_pos.le
              linarith only [hnn]
          _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_left hQ_all hT_pos.le
          _ = (bandT q) ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_natCast]; norm_num
          _ ≤ (bandT q) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
      have hB_nn : 0 ≤ Real.sqrt (2 * (q : ℝ)) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
          (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ))) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by linarith only [hT_pos]) (Real.sqrt_nonneg _))
          (mul_nonneg (pow_nonneg hQf_pos.le _) (pow_nonneg (Nat.cast_nonneg _) _)))
      calc ∑ b : Fin data.k, (∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ^ 2
          ≤ ∑ _b : Fin data.k, ((4 * bandT q * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ))) ^ 2 :=
            Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
        _ = (data.k : ℝ) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ))) ^ 2 := by simp
        _ ≤ (2 * (q : ℝ)) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ))) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (sq_nonneg _)
        _ = (Real.sqrt (2 * (q : ℝ)) * ((4 * bandT q * Real.sqrt (q : ℝ)) *
              (Q_f ^ (C_prior_exp : ℕ) * ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ)))) ^ 2 := by
            rw [mul_pow (Real.sqrt (2 * (q : ℝ))), Real.sq_sqrt (by linarith only [hq_pos])]
        _ ≤ ((bandT q) ^ (3 : ℝ)) ^ 2 := pow_le_pow_left₀ hB_nn hB_le 2
    unfold l2Norm; exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hT_pos.le _))
  have hE0_bd : ∀ row : Fin q,
      |∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := fun row => by
    let p : ℕ+ := ⟨2 + data.k + row.1, by omega⟩
    have hsum_eq : ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j =
        ∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) * aPack p i := by
      rw [hsum_Fc]; exact Finset.sum_congr rfl fun i _ => by rw [haPack_E0 row i, if_congr (hind_eq i) rfl rfl]
    rw [hsum_eq]
    have h2q : Q_f ≤ (q : ℝ) ^ (2 : ℕ) := hQf_le.trans (by push_cast; nlinarith only [hq_big])
    have hp_le : (p.1 : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
      have h1 : (p.1 : ℝ) ≤ 2 + 3 * (q : ℝ) := by
        dsimp only [p]; exact_mod_cast (show 2 + data.k + row.1 ≤ 2 + 3 * q by have := row.2; omega)
      nlinarith only [h1, hq_big]
    calc _ ≤ Q_f ^ (C_prior_exp : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := hrow_bd p
      _ ≤ ((q : ℝ) ^ (2 : ℕ)) ^ (C_prior_exp : ℕ) * ((q : ℝ) ^ (2 : ℕ)) ^ (12 : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ hQf_pos.le h2q _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12)
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
      _ = (q : ℝ) ^ (2 * C_prior_exp + 24 : ℕ) := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := pow_le_pow_right₀ (by linarith only [hq_big]) (by omega)
  have ha_bd : ∀ p : ℕ+,
      |∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j| ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ 12 := fun p => by
    let p' : ℕ+ := ⟨1 + data.k + q + p.1, by omega⟩
    have hsum_eq : ∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j =
        ∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) * aPack p' i := by
      rw [hsum_Fc]; exact Finset.sum_congr rfl fun i _ => by rw [haPack_aux p i, if_congr (hind_eq i) rfl rfl]
    rw [hsum_eq]
    have hp'_le : (p'.1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) * (p.1 : ℝ) * 2 := by
      have hp1 : 1 ≤ p.1 := p.2
      have hnat : 1 + data.k + q + p.1 ≤ (2 + 2 * q) * p.1 * 2 := by
        have h1 : 1 + data.k + q ≤ 1 + 3 * q := by omega
        have h2 : 1 + 3 * q + p.1 ≤ 4 * p.1 + 4 * q * p.1 := by nlinarith only [hp1, hq2]
        linarith only [h1, h2]
      exact_mod_cast hnat
    calc _ ≤ Q_f ^ (C_prior_exp : ℕ) * (p'.1 : ℝ) ^ (12 : ℕ) := hrow_bd p'
      _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) * (p.1 : ℝ) * 2) ^ (12 : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ hQf_pos.le hQf_le _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hp'_le 12)
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
          rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ (bandT q * (2 ^ 12 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by
          have h1 : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) ≤ bandT q :=
            (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _)
              (by linarith only [hq_big] : (1 : ℝ) ≤ 16 * (q : ℝ))).trans hQ_pow_le_T
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
          have h212 : (2 ^ 12 : ℝ) ≤ (bandT q) ^ (2 : ℝ) := by
            calc (2 ^ 12 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
              _ ≤ bandT q := hT_big
              _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (bandT q) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
          have hmul : bandT q * (2 ^ 12 : ℝ) ≤ (bandT q) ^ (3 : ℝ) := by
            calc bandT q * (2 ^ 12 : ℝ) ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (2 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left h212 hT_pos.le
              _ = (bandT q) ^ (3 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
          exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨hZ_bd, hE0_bd, ha_bd, k_mid, hwt_mid x hux hxv, fun {μ} hμ => ?_⟩
  obtain ⟨e0, he0_Hf, he0_Hg, he0_Λ, he0_pair⟩ := hpair_all θ hθ0 hθ1 hμ
  refine ⟨(2 : ℝ) • e0, H_f.smul_mem 2 he0_Hf, ?_, ?_, ?_⟩
  · have hsum_v : (∑ j ∈ Fc, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) - (2 : ℝ) • e0 =
        (-2 : ℝ) • (e0 - ∑ i : Fin Fc.card, ((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) • vF i) := by
      rw [hsum_Fc, smul_sub, Finset.smul_sum]
      have h2v : ∑ i : Fin Fc.card, (-2 : ℝ) • (((if sRaw i ≤ θ then (1 : ℝ) else 0) - θ) • vF i) =
          -(∑ i : Fin Fc.card, ((if s_c (eF i).1 ≤ x then (1 : ℝ) else 0) - θ) • vHat (eF i).1) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvF_eq i, if_congr (hind_eq i) rfl rfl, smul_smul, smul_smul, ← neg_smul]
        congr 1; ring
      rw [h2v, sub_neg_eq_add, neg_smul]; abel
    rw [hsum_v]
    exact H_g.smul_mem (-2) he0_Hg
  · rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2_le : 2 * Q_f ^ (C_prior_exp : ℕ) ≤ bandT q := by
      have h1 : (2 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) := by
        have h16 : (2 : ℝ) ≤ 16 * (q : ℝ) := by linarith only [hq_big]
        have h2 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by push_cast; linarith only [hq_big])
        nlinarith only [h16, h2]
      calc 2 * Q_f ^ (C_prior_exp : ℕ) ≤ 2 * ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQf_pos.le hQf_le _) (by norm_num)
        _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) := by
            rw [mul_comm (2 : ℝ)]
            exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) _)
        _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) := by rw [← mul_assoc, ← pow_add]
        _ ≤ bandT q := hQ_pow_le_T
    exact (mul_le_mul_of_nonneg_left he0_Λ (by norm_num)).trans h2_le
  · rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hls : logStar (2 + r_fast) ≤ logStar (2 + 2 * q) := logStar_mono (Nat.add_le_add_left hr_fast_2q 2)
    have hpow : C_prior_final ^ (1 + logStar (2 + r_fast)) ≤ C_prior_final ^ (1 + logStar (2 + 2 * q)) :=
      pow_le_pow_right₀ hCprior_ge1 (Nat.add_le_add_left hls 1)
    have hcb_nn : 0 ≤ costCb Ehat (classB l) H_f H_g (ν_node k_mid) μ :=
      costCb_nonneg hd Ehat hb0 hHgHf (hν_node k_mid) hμ
    calc 2 * |dotProduct (lawMean μ - lawMean (ν_node k_mid)) (Ehat.V.mulVec e0)|
        ≤ 2 * ((C_prior_final ^ (1 + logStar (2 + r_fast)) / Real.sqrt (d : ℝ)) *
            costCb Ehat (classB l) H_f H_g (ν_node k_mid) μ) := mul_le_mul_of_nonneg_left he0_pair (by norm_num)
      _ = (2 * C_prior_final ^ (1 + logStar (2 + r_fast)) / Real.sqrt (d : ℝ)) *
            costCb Ehat (classB l) H_f H_g (ν_node k_mid) μ := by ring
      _ ≤ (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
            costCb Ehat (classB l) H_f H_g (ν_node k_mid) μ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Real.sqrt_nonneg _)) hcb_nn

/-- Helper for `band_fill_and_perturb`: single-cell fast-column refilling via `prop_prior`. -/
private lemma band_fill_refill_cell {d m_ext q n l : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (hl_lo : 2 ^ l ≤ q) (hl_hi : q < 2 ^ (l + 1))
    (Ehat : ExtSpace d m_ext) {H_g H_f : Submodule ℝ (Fin m_ext → ℝ)} (hHgHf : H_g ≤ H_f)
    (hPosDef : PosDefOnΛ Ehat H_g)
    (hr_fast_2q : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * q)
    (hr_fast_b : 2 * (Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℝ) ≤ (classB l) ^ 6 * (d : ℝ))
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (bandCols : Finset (Fin n)) (hband_pos : 1 ≤ bandCols.card)
    (isSlow : Fin n → Bool)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_fast : ∀ j ∈ bandCols, isSlow j = false → vHat j ∈ H_f ∧ extStarNorm Ehat (vHat j) ≤ 2)
    (qBand : Fin n → ℝ → ℝ)
    (hqBand_lip : ∀ j ∈ bandCols, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |qBand j y - qBand j x| ≤ 2 * (y - x))
    (isFinal : Bool) (hNotFin : isFinal = false)
    (j_e j_a : ℕ)
    (hje_ja : isFinal = false → (2 : ℝ) ^ (-(j_e : ℤ)) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)) ∨ j_a = 0)
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1) (ha_aux1 : ∀ j, a_aux 1 j = 1)
    (t0 : Fin n → ℝ)
    (ht0_raw : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      l2Norm (fun b : Fin data.k => ∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) ≤ (bandT q) ^ (12 : ℝ) ∧
      (∀ c : Fin q, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 c j| ≤ (q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12))
    (hnbhe_ge : (bandT q) ^ (-2 : ℝ) ≤ (bandCols.card : ℝ) * (2 : ℝ) ^ (-(j_e : ℤ)))
    (c : Fin (2 ^ j_e)) :
    let n_b : ℕ := bandCols.card
    let h_e : ℝ := (2 : ℝ) ^ (-(j_e : ℤ))
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    let FastCell : Fin (2 ^ j_e) → Finset (Fin n) := fun c =>
      bandCols.filter fun j => isSlow j = false ∧ dyadicNode j_e c < t0 j ∧ t0 j ≤ dyadicNode j_e c + h_e
    ∃ s_c : Fin n → ℝ,
      (∀ j ∈ FastCell c, dyadicNode j_e c + (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) ≤ s_c j ∧
        s_c j ≤ dyadicNode j_e c + h_e - (bandT q) ^ (-18 : ℝ) / (n_b : ℝ)) ∧
      (∀ j₁ ∈ FastCell c, ∀ j₂ ∈ FastCell c, j₁ ≠ j₂ →
        (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) ≤ |s_c j₁ - s_c j₂|) ∧
      (∀ x : ℝ, dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + h_e →
        let u_c := dyadicNode j_e c
        let θ := (x - u_c) / h_e
        l2Norm (fun b : Fin data.k => ∑ j ∈ FastCell c, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤ (bandT q) ^ (3 : ℝ) ∧
        (∀ row : Fin q, |∑ j ∈ FastCell c, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ FastCell c, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j| ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ 12) ∧
        ∃ node : Fin (2 ^ j_a),
          (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
          ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ e : Fin m_ext → ℝ,
              e ∈ H_f ∧
              (∑ j ∈ FastCell c, ((if s_c j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) - e ∈ H_g ∧
              extSeminorm Ehat e ≤ bandT q ∧
              |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
                (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
                  costCb Ehat (classB l) H_f H_g (ν_node node) μ) := by
  intro n_b h_e E0 FastCell
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    have h3 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have hLr : (2 ^ 30 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast hL
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith only [hLr, h12]
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans h1)
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast hband_pos
  have hhe_pos : 0 < h_e := by dsimp only [h_e]; positivity
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hBud := eq_classes_budget hq hqd hl_lo hl_hi
  have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hBud.2.1.1
  have hb1 : classB l ≤ 1 := hBud.2.1.2
  have hb0 : 0 < classB l := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hCprior_ge1 : (1 : ℝ) ≤ C_prior_final := by
    unfold C_prior_final C_prior_base
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ C_prior_step_ge_one)
  have hZ_col_l2 : ∀ j : Fin n, l2Norm (fun b : Fin data.k => data.Z b j) ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun j => by
    unfold l2Norm
    calc Real.sqrt (l2NormSq (fun b => data.Z b j))
        ≤ Real.sqrt (16 * (bandT q) ^ 2 * (q : ℝ)) := Real.sqrt_le_sqrt (data.Z_full_norm j)
      _ = 4 * bandT q * Real.sqrt (q : ℝ) := by
          have hrew : 16 * (bandT q) ^ 2 * (q : ℝ) = (4 * bandT q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hZ_entry_le : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ l2NormSq (fun b' => data.Z b' j) :=
      Finset.single_le_sum (f := fun b' => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    calc |data.Z b j| = Real.sqrt ((data.Z b j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ l2Norm (fun b' => data.Z b' j) := Real.sqrt_le_sqrt hsq
      _ ≤ 4 * bandT q * Real.sqrt (q : ℝ) := hZ_col_l2 j
  have hE0_le1 : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by unfold bandEps; positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : (data.E c j) ^ 2 ≤ l2NormSq (fun c' => data.E c' j) :=
      Finset.single_le_sum (f := fun c' => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    calc |data.E c j| = Real.sqrt ((data.E c j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * (q : ℝ) * (bandEps q) ^ 2) := Real.sqrt_le_sqrt (hsq.trans (data.E_norm j))
      _ = 2 * Real.sqrt (q : ℝ) * bandEps q := by
          have heps_nn : 0 ≤ bandEps q := by unfold bandEps; positivity
          have hrew : 4 * (q : ℝ) * (bandEps q) ^ 2 = (2 * bandEps q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hZ_comb_l2 : ∀ (S : Finset (Fin n)) (c : Fin n → ℝ),
      l2Norm (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) ≤ (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := fun S c => by
    have hrew : (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) = ∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j) := by
      ext b; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    calc l2Norm (∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j))
        ≤ ∑ j ∈ S, l2Norm ((c j) • (fun b : Fin data.k => data.Z b j)) := l2Norm_sum_le S _
      _ ≤ ∑ j ∈ S, |c j| * (4 * bandT q * Real.sqrt (q : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [l2Norm_smul]; exact mul_le_mul_of_nonneg_left (hZ_col_l2 j) (abs_nonneg _)
      _ = (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := (Finset.sum_mul ..).symm
  have hQ_pow_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q := by
    have h2q : ((2 + 2 * q : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith only [hq_big]
    have h16q : 16 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
    have hpow : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by
      calc _ ≤ ((q : ℝ) ^ (2 : ℕ)) ^ (C_prior_exp + 12 : ℕ) * (q : ℝ) ^ (2 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h2q _) h16q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℕ) := by rw [← pow_mul, ← pow_add]
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by rw [← Real.rpow_natCast]; push_cast; ring
    have hexp_le : (2 * (C_prior_exp + 12) + 2 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by unfold C_prior_exp; norm_num
    exact hpow.trans (hHier.1 _ (by unfold C_prior_exp; norm_num) hexp_le)
  have hQ_C0_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ≤ bandT q := by
    have h1 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) := by
      have h16 : (1 : ℝ) ≤ 16 * (q : ℝ) := by linarith only [hq_big]
      have h2 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by push_cast; linarith only [hq_big])
      nlinarith only [h16, h2]
    calc ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ)
        = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * 1 := (mul_one _).symm
      _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) := by rw [pow_add]; ring
      _ ≤ bandT q := hQ_pow_le_T
  let u_c : ℝ := dyadicNode j_e c
  let v_c : ℝ := u_c + h_e
  let Fc : Finset (Fin n) := FastCell c
  let k_mid : Fin (2 ^ j_a) := nearestDyadicNode j_a (u_c + h_e / 2)
  have hwt_mid : ∀ x : ℝ, u_c ≤ x → x ≤ v_c → (1 / 3 : ℝ) ≤ hatWeight j_a x k_mid := fun x hux hxv => by
    rcases hje_ja hNotFin with h3 | hja0
    · refine hatWeight_nearest_ge_one_third j_a (u_c + h_e / 2) x (Or.inr ?_)
      have hmid : |x - (u_c + h_e / 2)| ≤ h_e / 2 := by
        rw [abs_le]; dsimp only [v_c] at hxv; constructor <;> linarith only [hux, hxv]
      exact hmid.trans (by dsimp only [h_e]; linarith only [h3])
    · subst hja0
      have hk0 : k_mid = ⟨0, by norm_num⟩ := by apply Fin.ext; have := k_mid.2; simp at this; omega
      rw [hk0, show hatWeight 0 x ⟨0, by norm_num⟩ = 1 from by
        have hsum := hatWeight_sum_one 0 x; simpa [Fin.sum_univ_one] using hsum]
      norm_num
  by_cases hFc_emp : Fc = ∅
  · have hFc_emp' : FastCell c = ∅ := hFc_emp
    refine ⟨fun _ => 0, fun j hj => by rw [hFc_emp'] at hj; exact absurd hj (Finset.notMem_empty _),
      fun j₁ hj₁ => by rw [hFc_emp'] at hj₁; exact absurd hj₁ (Finset.notMem_empty _), fun x hux hxv => ?_⟩
    refine ⟨by simp [hFc_emp', l2Norm, l2NormSq]; positivity, fun _ => by simp [hFc_emp'],
      fun _ => by simp [hFc_emp']; positivity, k_mid, hwt_mid x hux hxv, fun {μ} hμ =>
        ⟨0, H_f.zero_mem, by simp [hFc_emp'], by rw [(extSeminorm_props Ehat).2.1]; exact hT_pos.le, by
          rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
          exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (costCb_nonneg hd Ehat hb0 hHgHf (hν_node k_mid) hμ)⟩⟩
  · have hFc_pos : 1 ≤ Fc.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFc_emp)
    have hNc_pos : (0 : ℝ) < (Fc.card : ℝ) := by exact_mod_cast hFc_pos
    have hu_01 : 0 ≤ u_c ∧ v_c ≤ 1 := by
      have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
      have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
      have hc1 : ((c.1 + 1 : ℕ) : ℝ) ≤ (2 ^ j_e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.2
      push_cast at hc1
      constructor
      · dsimp only [u_c, dyadicNode]; positivity
      · dsimp only [v_c, u_c, dyadicNode]; rw [hh]
        calc (c.1 : ℝ) / (2 ^ j_e : ℝ) + 1 / (2 ^ j_e : ℝ)
            = ((c.1 : ℝ) + 1) / (2 ^ j_e : ℝ) := by ring
          _ ≤ (2 ^ j_e : ℝ) / (2 ^ j_e : ℝ) := div_le_div_of_nonneg_right hc1 hpow_pos.le
          _ = 1 := div_self hpow_pos.ne'
    have hNc_le : (Fc.card : ℝ) ≤ 2 * (n_b : ℝ) * h_e + 2 * (bandT q) ^ (12 : ℝ) := by
      have h1 := (ht0_raw v_c (hu_01.1.trans (by dsimp only [v_c]; linarith only [hhe_pos])) hu_01.2).2.2 1
      have h2 := (ht0_raw u_c hu_01.1 (by dsimp only [v_c] at hu_01; linarith only [hu_01.2, hhe_pos])).2.2 1
      simp_rw [ha_aux1, mul_one] at h1 h2
      have hsub_c : Fc ⊆ bandCols.filter fun j => u_c < t0 j ∧ t0 j ≤ v_c := fun j hj => by
        have hm := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
      have hcnt_eq : ((bandCols.filter fun j => u_c < t0 j ∧ t0 j ≤ v_c).card : ℝ) =
          (∑ j ∈ bandCols, if t0 j ≤ v_c then (1 : ℝ) else 0) - (∑ j ∈ bandCols, if t0 j ≤ u_c then (1 : ℝ) else 0) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hu : t0 j ≤ u_c <;> by_cases hv : t0 j ≤ v_c
        · simp [hu, hv, not_lt.mpr hu]
        · exfalso; exact hv (hu.trans (by dsimp only [v_c]; linarith only [hhe_pos]))
        · simp [hu, hv, lt_of_not_ge hu]
        · simp [hu, hv]
      have hq_inc : ∑ j ∈ bandCols, (qBand j v_c - qBand j u_c) ≤ 2 * (n_b : ℝ) * h_e := by
        calc ∑ j ∈ bandCols, (qBand j v_c - qBand j u_c)
            ≤ ∑ _j ∈ bandCols, (2 * h_e) := Finset.sum_le_sum fun j hj => by
                have hl := (abs_le.mp (hqBand_lip j hj u_c v_c hu_01.1 (by dsimp only [v_c]; linarith only [hhe_pos]) hu_01.2)).2
                dsimp only [v_c] at hl ⊢; linarith only [hl]
          _ = 2 * (n_b : ℝ) * h_e := by simp [n_b]; ring
      have hrew : ((∑ j ∈ bandCols, if t0 j ≤ v_c then (1 : ℝ) else 0) - (∑ j ∈ bandCols, if t0 j ≤ u_c then (1 : ℝ) else 0)) -
          ∑ j ∈ bandCols, (qBand j v_c - qBand j u_c) =
          (∑ j ∈ bandCols, ((if t0 j ≤ v_c then (1 : ℝ) else 0) - qBand j v_c)) -
          (∑ j ∈ bandCols, ((if t0 j ≤ u_c then (1 : ℝ) else 0) - qBand j u_c)) := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have h1' : |∑ j ∈ bandCols, ((if t0 j ≤ v_c then (1 : ℝ) else 0) - qBand j v_c)| ≤ (bandT q) ^ (12 : ℝ) :=
        h1.trans_eq (by rw [pnat_one_val_real, one_pow, mul_one])
      have h2' : |∑ j ∈ bandCols, ((if t0 j ≤ u_c then (1 : ℝ) else 0) - qBand j u_c)| ≤ (bandT q) ^ (12 : ℝ) :=
        h2.trans_eq (by rw [pnat_one_val_real, one_pow, mul_one])
      have herr := (abs_le.mp ((abs_sub _ _).trans (add_le_add h1' h2'))).2
      rw [← hrew, ← hcnt_eq] at herr
      have hle_fc : (Fc.card : ℝ) ≤ ((bandCols.filter fun j => u_c < t0 j ∧ t0 j ≤ v_c).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_c
      linarith only [hle_fc, herr, hq_inc]
    let eF : Fin Fc.card ≃ {j : Fin n // j ∈ Fc} := (Fintype.equivFinOfCardEq (Fintype.card_coe Fc)).symm
    let vF : Fin Fc.card → Fin m_ext → ℝ := fun i => (1 / 2 : ℝ) • vHat (eF i).1
    have hvF_mem : ∀ i, vF i ∈ H_f := fun i => by
      have hm := Finset.mem_filter.mp (eF i).2
      exact H_f.smul_mem _ (hvHat_fast _ hm.1 hm.2.1).1
    have hvF_norm : ∀ i, extStarNorm Ehat (vF i) ≤ 1 := fun i => by
      have hm := Finset.mem_filter.mp (eF i).2
      dsimp only [vF]; rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [(hvHat_fast _ hm.1 hm.2.1).2]
    let aPack : ℕ+ → Fin Fc.card → ℝ := fun p i =>
      if h0 : p.1 = 1 then 1
      else if h1 : p.1 - 2 < data.k then data.Z ⟨p.1 - 2, h1⟩ (eF i).1 / (4 * bandT q * Real.sqrt (q : ℝ))
      else if h2 : p.1 - (2 + data.k) < q then E0 ⟨p.1 - (2 + data.k), h2⟩ (eF i).1
      else a_aux ⟨p.1 - (1 + data.k + q), by have := p.2; omega⟩ (eF i).1
    have haPack_le : ∀ p i, |aPack p i| ≤ 1 := fun p i => by
      dsimp only [aPack]; split_ifs with h0 h1 h2
      · norm_num
      · rw [abs_div, abs_of_pos (by positivity : 0 < 4 * bandT q * Real.sqrt (q : ℝ)),
          div_le_one (by positivity)]
        exact hZ_entry_le _ _
      · exact hE0_le1 _ _
      · exact ha_aux _ _
    have haPack1 : ∀ i, aPack 1 i = 1 := fun i => by dsimp only [aPack]; rw [dite_eq_left (by decide)]
    obtain ⟨_, _, hres⟩ := prop_prior hd Ehat hHgHf hPosDef hb_lo hb1 hr_fast_b
      vF hvF_mem hvF_norm aPack haPack_le haPack1
      (fun _ _ => 0) (fun _ _ => by simp)
      (fun _ _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => by simp) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ => by simp)
      (by simp)
      (by simp; positivity) ∅
    obtain ⟨sRaw, _, _, hsRaw_end, hsRaw_sep, hsRaw_all⟩ := hres (hν_node k_mid)
    let s_c : Fin n → ℝ := fun j => if hj : j ∈ Fc then u_c + h_e * sRaw (eF.symm ⟨j, hj⟩) else 0
    set r_fast := Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g)
    let Q_f : ℝ := ((2 + r_fast : ℕ) : ℝ)
    have hQf_le : Q_f ≤ ((2 + 2 * q : ℕ) : ℝ) := by dsimp only [Q_f]; exact_mod_cast Nat.add_le_add_left hr_fast_2q 2
    have hQf_pos : 0 < Q_f := by dsimp only [Q_f]; positivity
    have hQf_pow_le_T : Q_f ^ (C_prior_exp : ℕ) ≤ bandT q :=
      (pow_le_pow_left₀ hQf_pos.le hQf_le _).trans hQ_C0_le_T
    have hgap_ge : (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) ≤ h_e * (Q_f ^ (-(C_prior_exp : ℤ)) / (Fc.card : ℝ)) := by
      have h1 : (bandT q) ^ (-1 : ℝ) ≤ Q_f ^ (-(C_prior_exp : ℤ)) := by
        rw [Real.rpow_neg hT_pos.le, Real.rpow_one, zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) hQf_pow_le_T
      have h2 : (Fc.card : ℝ) / ((n_b : ℝ) * h_e) ≤ (bandT q) ^ (17 : ℝ) := by
        have hinv : 1 / ((n_b : ℝ) * h_e) ≤ (bandT q) ^ (2 : ℝ) := by
          rw [one_div]; rw [Real.rpow_neg hT_pos.le] at hnbhe_ge
          exact (inv_le_comm₀ (by positivity) (by positivity)).mpr hnbhe_ge
        calc (Fc.card : ℝ) / ((n_b : ℝ) * h_e)
            ≤ (2 * (n_b : ℝ) * h_e + 2 * (bandT q) ^ (12 : ℝ)) / ((n_b : ℝ) * h_e) :=
              div_le_div_of_nonneg_right hNc_le (by positivity)
          _ = 2 + 2 * (bandT q) ^ (12 : ℝ) * (1 / ((n_b : ℝ) * h_e)) := by field_simp [hnb_pos.ne', hhe_pos.ne']
          _ ≤ 2 + 2 * (bandT q) ^ (12 : ℝ) * (bandT q) ^ (2 : ℝ) := by gcongr
          _ = 2 + 2 * (bandT q) ^ (14 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hT_pos]; congr 3; norm_num
          _ ≤ (bandT q) ^ (17 : ℝ) := by
              have hT3 : (4 : ℝ) ≤ (bandT q) ^ (3 : ℝ) := by
                calc (4 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
                  _ ≤ bandT q := hT_big
                  _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ (bandT q) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
              have hT14 : (1 : ℝ) ≤ (bandT q) ^ (14 : ℝ) :=
                (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
              calc 2 + 2 * (bandT q) ^ (14 : ℝ) ≤ 4 * (bandT q) ^ (14 : ℝ) := by linarith only [hT14]
                _ ≤ (bandT q) ^ (3 : ℝ) * (bandT q) ^ (14 : ℝ) := mul_le_mul_of_nonneg_right hT3 (by positivity)
                _ = (bandT q) ^ (17 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have h3 : (bandT q) ^ (-17 : ℝ) ≤ ((n_b : ℝ) * h_e) / (Fc.card : ℝ) := by
        rw [Real.rpow_neg hT_pos.le, ← one_div, le_div_iff₀ hNc_pos, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
        have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg hnb_pos.le hhe_pos.le)
        have heq : (Fc.card : ℝ) / ((n_b : ℝ) * h_e) * ((n_b : ℝ) * h_e) = (Fc.card : ℝ) :=
          div_mul_cancel₀ _ (mul_pos hnb_pos hhe_pos).ne'
        rw [heq] at hmul; linarith only [hmul]
      calc (bandT q) ^ (-18 : ℝ) / (n_b : ℝ)
          = (1 / (n_b : ℝ)) * ((bandT q) ^ (-1 : ℝ) * (bandT q) ^ (-17 : ℝ)) := by
            rw [← Real.rpow_add hT_pos]; ring_nf
        _ ≤ (1 / (n_b : ℝ)) * (Q_f ^ (-(C_prior_exp : ℤ)) * (((n_b : ℝ) * h_e) / (Fc.card : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h3 (Real.rpow_nonneg hT_pos.le _) (zpow_nonneg hQf_pos.le _))
              (div_nonneg zero_le_one hnb_pos.le)
        _ = ((n_b : ℝ)⁻¹ * (n_b : ℝ)) * (h_e * (Q_f ^ (-(C_prior_exp : ℤ)) / (Fc.card : ℝ))) := by ring
        _ = h_e * (Q_f ^ (-(C_prior_exp : ℤ)) / (Fc.card : ℝ)) := by rw [inv_mul_cancel₀ hnb_pos.ne', one_mul]
    refine ⟨s_c, fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ hne => ?_, fun x hux hxv => ?_⟩
    · dsimp only [s_c]; rw [dite_eq_left hj]
      have hend := hsRaw_end (eF.symm ⟨j, hj⟩)
      constructor
      · have hm := mul_le_mul_of_nonneg_left hend.1 hhe_pos.le
        linarith only [hm, hgap_ge]
      · have hm := mul_le_mul_of_nonneg_left hend.2 hhe_pos.le
        linarith only [hm, hgap_ge, show h_e * (1 - Q_f ^ (-(C_prior_exp : ℤ)) / (Fc.card : ℝ)) =
          h_e - h_e * (Q_f ^ (-(C_prior_exp : ℤ)) / (Fc.card : ℝ)) by ring]
    · dsimp only [s_c]; rw [dite_eq_left hj₁, dite_eq_left hj₂]
      have hsep := hsRaw_sep (eF.symm ⟨j₁, hj₁⟩) (eF.symm ⟨j₂, hj₂⟩)
        (fun heq => hne (congrArg Subtype.val (eF.symm.injective heq)))
      have hrew : (u_c + h_e * sRaw (eF.symm ⟨j₁, hj₁⟩)) - (u_c + h_e * sRaw (eF.symm ⟨j₂, hj₂⟩)) =
          h_e * (sRaw (eF.symm ⟨j₁, hj₁⟩) - sRaw (eF.symm ⟨j₂, hj₂⟩)) := by ring
      rw [hrew, abs_mul, abs_of_pos hhe_pos]
      exact hgap_ge.trans (mul_le_mul_of_nonneg_left hsep hhe_pos.le)
    · exact band_fill_refill_cell_eval hd hq2 hq_pos hq_big hT_pos hT_big hT_gt1 hb0 hCprior_ge1
        Ehat hHgHf hr_fast_2q data hk_le j_a ν_node hν_node a_aux vHat Fc eF u_c h_e hhe_pos
        k_mid hwt_mid hQ_pow_le_T vF (fun _ => rfl) aPack
        (fun b i => by
          dsimp only [aPack]
          have hne1 : b.1 + 2 ≠ 1 := by omega
          have hlt : b.1 + 2 - 2 < data.k := by have := b.2; omega
          rw [dite_eq_right hne1, dite_eq_left hlt]; congr 2)
        (fun row i => by
          dsimp only [aPack]
          have hne1 : 2 + data.k + row.1 ≠ 1 := by omega
          have hnot1 : ¬(2 + data.k + row.1 - 2 < data.k) := by omega
          have h2 : 2 + data.k + row.1 - (2 + data.k) < q := by have := row.2; omega
          rw [dite_eq_right hne1, dite_eq_right hnot1, dite_eq_left h2]; congr 2; omega)
        (fun p i => by
          dsimp only [aPack]
          have hne1 : 1 + data.k + q + p.1 ≠ 1 := by have := p.2; omega
          have hnot1 : ¬(1 + data.k + q + p.1 - 2 < data.k) := by have := p.2; omega
          have hnot2 : ¬(1 + data.k + q + p.1 - (2 + data.k) < q) := by have := p.2; omega
          rw [dite_eq_right hne1, dite_eq_right hnot1, dite_eq_right hnot2]; congr 2; omega)
        sRaw s_c (fun j hj => by dsimp only [s_c]; rw [dite_eq_left hj])
        (fun θ h0 h1 p => by simpa only [tsum_zero, add_zero, zero_mul] using (hsRaw_all θ h0 h1).1 p)
        (fun θ h0 h1 {μ} hμ => by
          obtain ⟨e0, h1, h2, h3, h4⟩ := (hsRaw_all θ h0 h1).2 hμ
          exact ⟨e0, h1, by simpa only [tsum_zero, add_zero, zero_mul] using h2, h3, h4⟩)
        x hux hxv

/-- Helper for `band_fill_and_perturb` Step 1: construct intermediate marks `t1` across all `h_e`-cells. -/
private lemma band_fill_step1 {d m_ext q n l : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (hl_lo : 2 ^ l ≤ q) (hl_hi : q < 2 ^ (l + 1))
    (Ehat : ExtSpace d m_ext) {H_g H_f : Submodule ℝ (Fin m_ext → ℝ)} (hHgHf : H_g ≤ H_f)
    (hPosDef : PosDefOnΛ Ehat H_g)
    (hr_fast_2q : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * q)
    (hr_fast_b : 2 * (Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℝ) ≤ (classB l) ^ 6 * (d : ℝ))
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (bandCols : Finset (Fin n)) (hband_pos : 1 ≤ bandCols.card)
    (isSlow : Fin n → Bool)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_fast : ∀ j ∈ bandCols, isSlow j = false → vHat j ∈ H_f ∧ extStarNorm Ehat (vHat j) ≤ 2)
    (qBand : Fin n → ℝ → ℝ)
    (hqBand_lip : ∀ j ∈ bandCols, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |qBand j y - qBand j x| ≤ 2 * (y - x))
    (isFinal : Bool)
    (j_e j_a : ℕ)
    (hje_ja : isFinal = false → (2 : ℝ) ^ (-(j_e : ℤ)) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)) ∨ j_a = 0)
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1) (ha_aux1 : ∀ j, a_aux 1 j = 1)
    (t0 : Fin n → ℝ)
    (ht0_01 : ∀ j ∈ bandCols, 0 < t0 j ∧ t0 j < 1)
    (ht0_raw : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      l2Norm (fun b : Fin data.k => ∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) ≤ (bandT q) ^ (12 : ℝ) ∧
      (∀ c : Fin q, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 c j| ≤ (q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12))
    (ht0_crowd : ∀ u : ℝ,
      ((bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-1 : ℝ) / (bandCols.card : ℝ)).card : ℝ) ≤ C_prelim_crowd) :
    let n_b : ℕ := bandCols.card
    let h_e : ℝ := (2 : ℝ) ^ (-(j_e : ℤ))
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ t1 : Fin n → ℝ,
      (∀ j ∈ bandCols, 0 < t1 j ∧ t1 j < 1) ∧
      (∀ j ∈ bandCols, isSlow j = true → t1 j = t0 j) ∧
      (isFinal = false → ∀ (c : Fin (2 ^ j_e)) (j : Fin n), j ∈ bandCols →
        ((dyadicNode j_e c < t1 j ∧ t1 j ≤ dyadicNode j_e c + h_e) ↔
         (dyadicNode j_e c < t0 j ∧ t0 j ≤ dyadicNode j_e c + h_e))) ∧
      (∀ u : ℝ, ((bandCols.filter fun j => u ≤ t1 j ∧ t1 j ≤ u + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)).card : ℝ) ≤
        C_prelim_crowd + 1) ∧
      (isFinal = true → ∀ j ∈ bandCols, t1 j = t0 j) ∧
      (isFinal = false → ∀ (c : Fin (2 ^ j_e)) (x : ℝ),
        dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + h_e →
        let u_c := dyadicNode j_e c
        let v_c := u_c + h_e
        let θ := (x - u_c) / h_e
        let Fast_c := bandCols.filter fun j => isSlow j = false ∧ u_c < t0 j ∧ t0 j ≤ v_c
        l2Norm (fun b : Fin data.k => ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤ (bandT q) ^ (3 : ℝ) ∧
        (∀ row : Fin q, |∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j| ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ 12) ∧
        ∃ (cFast : Fin n → ℝ) (node : Fin (2 ^ j_a)),
          (∀ j, j ∉ Fast_c → cFast j = 0) ∧
          (∑ j ∈ Fast_c, |cFast j| ≤ C_prelim_crowd) ∧
          (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
          ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ e : Fin m_ext → ℝ,
              e ∈ H_f ∧
              (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) -
                ((∑ j ∈ Fast_c, cFast j • vHat j) + e) ∈ H_g ∧
              extSeminorm Ehat e ≤ bandT q ∧
              |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
                (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
                  costCb Ehat (classB l) H_f H_g (ν_node node) μ) := by
  intro n_b h_e E0
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    have h3 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have hLr : (2 ^ 30 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast hL
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith only [hLr, h12]
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans h1)
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast hband_pos
  have hhe_pos : 0 < h_e := by dsimp only [h_e]; positivity
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hBud := eq_classes_budget hq hqd hl_lo hl_hi
  have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hBud.2.1.1
  have hb1 : classB l ≤ 1 := hBud.2.1.2
  have hb0 : 0 < classB l := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hCprior_ge1 : (1 : ℝ) ≤ C_prior_final := by
    unfold C_prior_final C_prior_base
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ C_prior_step_ge_one)
  have hZ_col_l2 : ∀ j : Fin n, l2Norm (fun b : Fin data.k => data.Z b j) ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun j => by
    unfold l2Norm
    calc Real.sqrt (l2NormSq (fun b => data.Z b j))
        ≤ Real.sqrt (16 * (bandT q) ^ 2 * (q : ℝ)) := Real.sqrt_le_sqrt (data.Z_full_norm j)
      _ = 4 * bandT q * Real.sqrt (q : ℝ) := by
          have hrew : 16 * (bandT q) ^ 2 * (q : ℝ) = (4 * bandT q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hZ_entry_le : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ l2NormSq (fun b' => data.Z b' j) :=
      Finset.single_le_sum (f := fun b' => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    calc |data.Z b j| = Real.sqrt ((data.Z b j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ l2Norm (fun b' => data.Z b' j) := Real.sqrt_le_sqrt hsq
      _ ≤ 4 * bandT q * Real.sqrt (q : ℝ) := hZ_col_l2 j
  have hE0_le1 : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by unfold bandEps; positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : (data.E c j) ^ 2 ≤ l2NormSq (fun c' => data.E c' j) :=
      Finset.single_le_sum (f := fun c' => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    calc |data.E c j| = Real.sqrt ((data.E c j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * (q : ℝ) * (bandEps q) ^ 2) := Real.sqrt_le_sqrt (hsq.trans (data.E_norm j))
      _ = 2 * Real.sqrt (q : ℝ) * bandEps q := by
          have heps_nn : 0 ≤ bandEps q := by unfold bandEps; positivity
          have hrew : 4 * (q : ℝ) * (bandEps q) ^ 2 = (2 * bandEps q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hZ_comb_l2 : ∀ (S : Finset (Fin n)) (c : Fin n → ℝ),
      l2Norm (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) ≤ (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := fun S c => by
    have hrew : (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) = ∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j) := by
      ext b; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    calc l2Norm (∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j))
        ≤ ∑ j ∈ S, l2Norm ((c j) • (fun b : Fin data.k => data.Z b j)) := l2Norm_sum_le S _
      _ ≤ ∑ j ∈ S, |c j| * (4 * bandT q * Real.sqrt (q : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [l2Norm_smul]; exact mul_le_mul_of_nonneg_left (hZ_col_l2 j) (abs_nonneg _)
      _ = (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := (Finset.sum_mul ..).symm
  have hQ_pow_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q := by
    have h2q : ((2 + 2 * q : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith only [hq_big]
    have h16q : 16 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
    have hpow : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by
      calc _ ≤ ((q : ℝ) ^ (2 : ℕ)) ^ (C_prior_exp + 12 : ℕ) * (q : ℝ) ^ (2 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h2q _) h16q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℕ) := by rw [← pow_mul, ← pow_add]
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by rw [← Real.rpow_natCast]; push_cast; ring
    have hexp_le : (2 * (C_prior_exp + 12) + 2 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by unfold C_prior_exp; norm_num
    exact hpow.trans (hHier.1 _ (by unfold C_prior_exp; norm_num) hexp_le)
  have hQ_C0_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ≤ bandT q := by
    have h1 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) := by
      have h16 : (1 : ℝ) ≤ 16 * (q : ℝ) := by linarith only [hq_big]
      have h2 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by push_cast; linarith only [hq_big])
      nlinarith only [h16, h2]
    calc ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ)
        = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * 1 := (mul_one _).symm
      _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) := by rw [pow_add]; ring
      _ ≤ bandT q := hQ_pow_le_T
  let needRefill : Prop := isFinal = false ∧ (bandT q) ^ (-2 : ℝ) ≤ (n_b : ℝ) * h_e
  by_cases href : needRefill
  · rcases href with ⟨hNotFin, hnbhe_ge⟩
    let FastCell : Fin (2 ^ j_e) → Finset (Fin n) := fun c =>
      bandCols.filter fun j => isSlow j = false ∧ dyadicNode j_e c < t0 j ∧ t0 j ≤ dyadicNode j_e c + h_e
    have hcell_data := fun c : Fin (2 ^ j_e) =>
      band_fill_refill_cell hd hq hqd hl_lo hl_hi Ehat hHgHf hPosDef hr_fast_2q hr_fast_b
        data hk_le bandCols hband_pos isSlow vHat hvHat_fast qBand hqBand_lip
        isFinal hNotFin j_e j_a hje_ja ν_node hν_node a_aux ha_aux ha_aux1 t0 ht0_raw hnbhe_ge c
    choose sCell hsCell_end hsCell_sep hsCell_eval using hcell_data
    -- Assemble global `t1` across all cells:
    let cellOf : ∀ j : Fin n, j ∈ bandCols → Fin (2 ^ j_e) := fun j hj =>
      Classical.choose (exists_unique_dyadic_halfopen j_e (ht0_01 j hj).1 (ht0_01 j hj).2.le)
    have hcellOf_spec : ∀ j (hj : j ∈ bandCols),
        dyadicNode j_e (cellOf j hj) < t0 j ∧ t0 j ≤ dyadicNode j_e (cellOf j hj) + h_e ∧
        ∀ c' : Fin (2 ^ j_e), dyadicNode j_e c' < t0 j → t0 j ≤ dyadicNode j_e c' + h_e → c' = cellOf j hj :=
      fun j hj => Classical.choose_spec (exists_unique_dyadic_halfopen j_e (ht0_01 j hj).1 (ht0_01 j hj).2.le)
    let t1 : Fin n → ℝ := fun j =>
      if hj : j ∈ bandCols then if isSlow j = false then sCell (cellOf j hj) j else t0 j else 0
    have ht1_fast_in_cell : ∀ j (hj : j ∈ bandCols), isSlow j = false →
        dyadicNode j_e (cellOf j hj) + (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) ≤ t1 j ∧
        t1 j ≤ dyadicNode j_e (cellOf j hj) + h_e - (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) := fun j hj hfast => by
      dsimp only [t1]; rw [dite_eq_left hj, ite_eq_left hfast]
      exact hsCell_end (cellOf j hj) j (Finset.mem_filter.mpr ⟨hj, hfast, (hcellOf_spec j hj).1, (hcellOf_spec j hj).2.1⟩)
    have ht1_cell_iff : ∀ (c : Fin (2 ^ j_e)) (j : Fin n), j ∈ bandCols →
        ((dyadicNode j_e c < t1 j ∧ t1 j ≤ dyadicNode j_e c + h_e) ↔
         (dyadicNode j_e c < t0 j ∧ t0 j ≤ dyadicNode j_e c + h_e)) := fun c j hj => by
      by_cases hfast : isSlow j = false
      · have hgap_pos : (0 : ℝ) < (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) :=
          div_pos (Real.rpow_pos_of_pos hT_pos _) hnb_pos
        have hmem := ht1_fast_in_cell j hj hfast
        have huniq := (hcellOf_spec j hj).2.2 c
        constructor
        · intro h1
          have heq : c = cellOf j hj := by
            have hc1 : dyadicNode j_e (cellOf j hj) < t1 j ∧ t1 j ≤ dyadicNode j_e (cellOf j hj) + h_e :=
              ⟨by linarith only [hmem.1, hgap_pos], by linarith only [hmem.2, hgap_pos]⟩
            have ht1_0 : 0 < t1 j := lt_of_le_of_lt (by dsimp only [dyadicNode]; positivity) hc1.1
            have ht1_1 : t1 j ≤ 1 := by
              have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
              have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
              have hc_le1 : ((cellOf j hj).1 + 1 : ℕ) ≤ 2 ^ j_e := Nat.succ_le_of_lt (cellOf j hj).2
              have hcr : ((cellOf j hj).1 : ℝ) + 1 ≤ (2 ^ j_e : ℝ) := by exact_mod_cast hc_le1
              have hv1 : dyadicNode j_e (cellOf j hj) + h_e ≤ 1 := by
                dsimp only [dyadicNode]; rw [hh, ← add_div, div_le_one hpow_pos]; exact hcr
              exact hc1.2.trans hv1
            obtain ⟨c0, _, _, h0u⟩ := exists_unique_dyadic_halfopen j_e ht1_0 ht1_1
            rw [h0u c h1.1 h1.2, h0u (cellOf j hj) hc1.1 hc1.2]
          rw [heq]; exact ⟨(hcellOf_spec j hj).1, (hcellOf_spec j hj).2.1⟩
        · intro h0
          rw [huniq h0.1 h0.2]
          exact ⟨by linarith only [hmem.1, hgap_pos], by linarith only [hmem.2, hgap_pos]⟩
      · have hslow : isSlow j = true := Bool.eq_true_of_not_eq_false hfast
        have heq : t1 j = t0 j := by dsimp only [t1]; rw [dite_eq_left hj, ite_eq_right hfast]
        rw [heq]
    -- Global pairwise spacing `≥ T^{-18} / n_b` among ALL fast marks in `bandCols`!
    have ht1_fast_sep : ∀ j₁ ∈ bandCols, ∀ j₂ ∈ bandCols, isSlow j₁ = false → isSlow j₂ = false → j₁ ≠ j₂ →
        (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) ≤ |t1 j₁ - t1 j₂| := fun j₁ hj₁ j₂ hj₂ hf₁ hf₂ hne => by
      by_cases hceq : cellOf j₁ hj₁ = cellOf j₂ hj₂
      · have hm₁ : j₁ ∈ FastCell (cellOf j₁ hj₁) := Finset.mem_filter.mpr ⟨hj₁, hf₁, (hcellOf_spec j₁ hj₁).1, (hcellOf_spec j₁ hj₁).2.1⟩
        have hm₂ : j₂ ∈ FastCell (cellOf j₁ hj₁) := by rw [hceq]; exact Finset.mem_filter.mpr ⟨hj₂, hf₂, (hcellOf_spec j₂ hj₂).1, (hcellOf_spec j₂ hj₂).2.1⟩
        have heq1 : t1 j₁ = sCell (cellOf j₁ hj₁) j₁ := by dsimp only [t1]; rw [dite_eq_left hj₁, ite_eq_left hf₁]
        have heq2 : t1 j₂ = sCell (cellOf j₁ hj₁) j₂ := by dsimp only [t1]; rw [dite_eq_left hj₂, ite_eq_left hf₂, hceq]
        rw [heq1, heq2]; exact hsCell_sep _ _ hm₁ _ hm₂ hne
      · have h1 := ht1_fast_in_cell j₁ hj₁ hf₁
        have h2 := ht1_fast_in_cell j₂ hj₂ hf₂
        have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
        have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
        have hne_val : (cellOf j₁ hj₁).1 ≠ (cellOf j₂ hj₂).1 := fun h => hceq (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have hstep : dyadicNode j_e (cellOf j₁ hj₁) + h_e ≤ dyadicNode j_e (cellOf j₂ hj₂) := by
            dsimp only [dyadicNode]; rw [hh, ← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast (show (cellOf j₁ hj₁).1 + 1 ≤ (cellOf j₂ hj₂).1 by omega)) hpow_pos.le
          have hgap_nn : (0 : ℝ) ≤ (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) :=
            div_nonneg (Real.rpow_nonneg hT_pos.le _) hnb_pos.le
          have hdiff : 2 * ((bandT q) ^ (-18 : ℝ) / (n_b : ℝ)) ≤ t1 j₂ - t1 j₁ := by linarith only [h1.2, h2.1, hstep]
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hgap_nn] : 0 ≤ t1 j₂ - t1 j₁)]
          linarith only [hdiff, hgap_nn]
        · have hstep : dyadicNode j_e (cellOf j₂ hj₂) + h_e ≤ dyadicNode j_e (cellOf j₁ hj₁) := by
            dsimp only [dyadicNode]; rw [hh, ← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast (show (cellOf j₂ hj₂).1 + 1 ≤ (cellOf j₁ hj₁).1 by omega)) hpow_pos.le
          have hgap_nn : (0 : ℝ) ≤ (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) :=
            div_nonneg (Real.rpow_nonneg hT_pos.le _) hnb_pos.le
          have hdiff : 2 * ((bandT q) ^ (-18 : ℝ) / (n_b : ℝ)) ≤ t1 j₁ - t1 j₂ := by linarith only [h2.2, h1.1, hstep]
          rw [abs_of_nonneg (by linarith only [hdiff, hgap_nn] : 0 ≤ t1 j₁ - t1 j₂)]
          linarith only [hdiff, hgap_nn]
    refine ⟨t1, fun j hj => ?_, fun j hj hslow => by dsimp only [t1]; rw [dite_eq_left hj, ite_eq_right (by rw [hslow]; decide)],
      fun _ => ht1_cell_iff, fun u => ?_, fun hT => by rw [hNotFin] at hT; exact absurd hT (by decide),
      fun _ c x hux hxv => ?_⟩
    · by_cases hfast : isSlow j = false
      · have hmem := ht1_fast_in_cell j hj hfast
        have hgap_pos : (0 : ℝ) < (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) :=
          div_pos (Real.rpow_pos_of_pos hT_pos _) hnb_pos
        have hu0 : 0 ≤ dyadicNode j_e (cellOf j hj) := by dsimp only [dyadicNode]; positivity
        have hv1 : dyadicNode j_e (cellOf j hj) + h_e ≤ 1 := by
          have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
          have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
          have hc1 : ((cellOf j hj).1 : ℝ) + 1 ≤ (2 ^ j_e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (cellOf j hj).2
          dsimp only [dyadicNode]; rw [hh, ← add_div, div_le_one hpow_pos]; exact hc1
        exact ⟨by linarith only [hmem.1, hu0, hgap_pos], by linarith only [hmem.2, hv1, hgap_pos]⟩
      · dsimp only [t1]; rw [dite_eq_left hj, ite_eq_right hfast]; exact ht0_01 j hj
    · -- Split `bandCols.filter (u ≤ t1 j ≤ u + T^{-20}/n_b)` into slow (`≤ C_prelim_crowd`) + fast (`≤ 1`):
      let S_int := bandCols.filter fun j => u ≤ t1 j ∧ t1 j ≤ u + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)
      let S_slow := S_int.filter fun j => isSlow j = true
      let S_fast := S_int.filter fun j => isSlow j = false
      have hpart : S_int.card = S_slow.card + S_fast.card := by
        have hdisj : Disjoint S_slow S_fast := Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
        have hunion : S_slow ∪ S_fast = S_int := by
          ext j; simp only [S_slow, S_fast, Finset.mem_union, Finset.mem_filter]
          cases isSlow j <;> simp
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hslow_le : (S_slow.card : ℝ) ≤ C_prelim_crowd := by
        have hsub : S_slow ⊆ bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) := by
          intro j hj
          have h1 := (Finset.mem_filter.mp hj).1
          have hst := (Finset.mem_filter.mp hj).2
          have hmem := (Finset.mem_filter.mp h1).1
          have hbd := (Finset.mem_filter.mp h1).2
          have ht1_eq : t1 j = t0 j := by dsimp only [t1]; rw [dite_eq_left hmem, ite_eq_right (by rw [hst]; decide)]
          rw [ht1_eq] at hbd
          have hT20 : (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) ≤ (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)) hnb_pos.le
          exact Finset.mem_filter.mpr ⟨hmem, hbd.1, hbd.2.trans (by linarith only [hT20])⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : (S_slow.card : ℝ) ≤ _).trans (ht0_crowd u)
      have hfast_le1 : S_fast.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        by_contra hne
        have h1 := Finset.mem_filter.mp hj₁; have h2 := Finset.mem_filter.mp hj₂
        have hm1 := Finset.mem_filter.mp h1.1; have hm2 := Finset.mem_filter.mp h2.1
        have hsep := ht1_fast_sep j₁ hm1.1 j₂ hm2.1 h1.2 h2.2 hne
        have hdist : |t1 j₁ - t1 j₂| ≤ (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := by
          rw [abs_le]; constructor <;> linarith only [hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2]
        have hlt : (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) < (bandT q) ^ (-18 : ℝ) / (n_b : ℝ) :=
          div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hT_gt1 (by norm_num)) hnb_pos
        linarith only [hsep, hdist, hlt]
      have hfastR : (S_fast.card : ℝ) ≤ 1 := by exact_mod_cast hfast_le1
      rw [hpart, Nat.cast_add]; linarith only [hslow_le, hfastR]
    · intro u_c v_c θ Fast_c
      have heval := hsCell_eval c x hux hxv
      have ht1_eq_sc : ∀ j ∈ Fast_c, t1 j = sCell c j := fun j hj => by
        have hm := Finset.mem_filter.mp hj
        have hc_eq : cellOf j hm.1 = c := ((hcellOf_spec j hm.1).2.2 c hm.2.2.1 hm.2.2.2).symm
        dsimp only [t1]; rw [dite_eq_left hm.1, ite_eq_left hm.2.1, hc_eq]
      have hsum_Z : (fun b : Fin data.k => ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) =
          (fun b : Fin data.k => ∑ j ∈ FastCell c, ((if sCell c j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) := by
        ext b; exact Finset.sum_congr rfl fun j hj => by rw [ht1_eq_sc j hj]
      have hsum_E : ∀ row : Fin q, (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j) =
          (∑ j ∈ FastCell c, ((if sCell c j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j) := fun row =>
        Finset.sum_congr rfl fun j hj => by rw [ht1_eq_sc j hj]
      have hsum_a : ∀ p : ℕ+, (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j) =
          (∑ j ∈ FastCell c, ((if sCell c j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j) := fun p =>
        Finset.sum_congr rfl fun j hj => by rw [ht1_eq_sc j hj]
      have hsum_v : (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) =
          (∑ j ∈ FastCell c, ((if sCell c j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) :=
        Finset.sum_congr rfl fun j hj => by rw [ht1_eq_sc j hj]
      rw [hsum_Z]
      obtain ⟨node, hwt, hrep⟩ := heval.2.2.2
      refine ⟨heval.1, fun row => by rw [hsum_E]; exact heval.2.1 row,
        fun p => by rw [hsum_a]; exact heval.2.2.1 p,
        fun _ => 0, node, fun _ _ => rfl, by simp [C_prelim_crowd], hwt, fun {μ} hμ => ?_⟩
      obtain ⟨e, heH, heK, heΛ, heP⟩ := hrep hμ
      refine ⟨e, heH, ?_, heΛ, heP⟩
      simpa only [zero_smul, Finset.sum_const_zero, zero_add, hsum_v] using heK
  · -- **Unchanged case** (`t1 = t0`, either `isFinal = true` OR `n_b * h_e < T^{-2}`):
    refine ⟨t0, ht0_01, fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun u => ?_, fun _ _ _ => rfl, fun hNotFin c x hux hxv => ?_⟩
    · have hsub : (bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)) ⊆
          bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) := fun j hj => by
        have hm := Finset.mem_filter.mp hj
        have hT20 : (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) ≤ (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)) hnb_pos.le
        exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.trans (by linarith only [hT20])⟩
      have h1 : ((bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ)).card : ℝ) ≤ C_prelim_crowd :=
        (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (ht0_crowd u)
      linarith only [h1]
    · intro u_c v_c θ Fast_c
      have hnbhe_lt : (n_b : ℝ) * h_e < (bandT q) ^ (-2 : ℝ) := by
        by_contra hge; push Not at hge; exact href ⟨hNotFin, hge⟩
      have hhe_le_T1 : h_e ≤ (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) := by
        have h1 : h_e ≤ (bandT q) ^ (-2 : ℝ) / (n_b : ℝ) := (le_div_iff₀ hnb_pos).mpr (by linarith only [hnbhe_lt])
        exact h1.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)) hnb_pos.le)
      have hFc_card : (Fast_c.card : ℝ) ≤ C_prelim_crowd := by
        have hsub : Fast_c ⊆ bandCols.filter fun j => u_c ≤ t0 j ∧ t0 j ≤ u_c + (bandT q) ^ (-1 : ℝ) / (n_b : ℝ) := fun j hj => by
          have hm := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2.1.le, hm.2.2.2.trans (by dsimp only [v_c]; linarith only [hhe_le_T1])⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (ht0_crowd u_c)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hux]) hhe_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hhe_pos).mpr (by linarith only [hxv])
      have hcoef_le1 : ∀ j : Fin n, |(if t0 j ≤ x then (1 : ℝ) else 0) - θ| ≤ 1 := fun j => by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hθ0, hθ1]
      have hl1_le : ∑ j ∈ Fast_c, |(if t0 j ≤ x then (1 : ℝ) else 0) - θ| ≤ C_prelim_crowd := by
        calc ∑ j ∈ Fast_c, |(if t0 j ≤ x then (1 : ℝ) else 0) - θ|
            ≤ ∑ _j ∈ Fast_c, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcoef_le1 j
          _ = (Fast_c.card : ℝ) := by simp
          _ ≤ C_prelim_crowd := hFc_card
      have hC4qT : C_prelim_crowd * (4 * bandT q * Real.sqrt (q : ℝ)) ≤ (bandT q) ^ (3 : ℝ) := by
        have h1 : C_prelim_crowd * (4 * Real.sqrt (q : ℝ)) ≤ (bandT q) ^ (2 : ℝ) := by
          have h4C : C_prelim_crowd * 4 ≤ (bandT q) := by
            have hnum : C_prelim_crowd * 4 ≤ (2 : ℝ) ^ (100 : ℕ) := by unfold C_prelim_crowd; norm_num
            exact hnum.trans hT_big
          have hqT : Real.sqrt (q : ℝ) ≤ bandT q :=
            (sqrt_le_of_one_le (by linarith only [hq_big])).trans (by simpa using hHier.1 1 (by norm_num) (by norm_num))
          calc C_prelim_crowd * (4 * Real.sqrt (q : ℝ)) = (C_prelim_crowd * 4) * Real.sqrt (q : ℝ) := by ring
            _ ≤ bandT q * bandT q := mul_le_mul h4C hqT (Real.sqrt_nonneg _) hT_pos.le
            _ = (bandT q) ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_natCast]; norm_num
        calc C_prelim_crowd * (4 * bandT q * Real.sqrt (q : ℝ))
            = bandT q * (C_prelim_crowd * (4 * Real.sqrt (q : ℝ))) := by ring
          _ ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left h1 hT_pos.le
          _ = (bandT q) ^ (3 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have hC_le_q : C_prelim_crowd ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := by
        calc C_prelim_crowd ≤ (1000 : ℝ) ^ (2 : ℕ) := by unfold C_prelim_crowd; norm_num
          _ ≤ (q : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hq_big 2
          _ ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := pow_le_pow_right₀ (by linarith only [hq_big]) (by omega)
      have hC_le_T3 : C_prelim_crowd ≤ (bandT q) ^ (3 : ℝ) := by
        calc C_prelim_crowd ≤ (2 : ℝ) ^ (100 : ℕ) := by unfold C_prelim_crowd; norm_num
          _ ≤ bandT q := hT_big
          _ = (bandT q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (bandT q) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
      refine ⟨(hZ_comb_l2 Fast_c _).trans ((mul_le_mul_of_nonneg_right hl1_le (by positivity)).trans hC4qT),
        fun row => ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hE0_le1 row j) (abs_nonneg _)).trans_eq (mul_one _))).trans (hl1_le.trans hC_le_q),
        fun p => ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha_aux p j) (abs_nonneg _)).trans_eq (mul_one _))).trans
            (hl1_le.trans (hC_le_T3.trans (le_mul_of_one_le_right (by positivity)
              (one_le_pow₀ (by exact_mod_cast p.2 : (1 : ℝ) ≤ (p.1 : ℝ)))))),
        fun j => if j ∈ Fast_c then (if t0 j ≤ x then (1 : ℝ) else 0) - θ else 0,
        nearestDyadicNode j_a x,
        fun j hj => ite_eq_right hj,
        by calc ∑ j ∈ Fast_c, |if j ∈ Fast_c then (if t0 j ≤ x then (1 : ℝ) else 0) - θ else 0|
              = ∑ j ∈ Fast_c, |(if t0 j ≤ x then (1 : ℝ) else 0) - θ| :=
                Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
            _ ≤ C_prelim_crowd := hl1_le,
        hatWeight_nearest_ge_one_third j_a x x (Or.inr (by rw [sub_self, abs_zero]; positivity)),
        fun {μ} hμ => ⟨0, H_f.zero_mem, ?_, by rw [(extSeminorm_props Ehat).2.1]; exact hT_pos.le, by
          rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
          exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))
            (costCb_nonneg hd Ehat hb0 hHgHf (hν_node (nearestDyadicNode j_a x)) hμ)⟩⟩
      have hsum_eq : ∑ j ∈ Fast_c, (if j ∈ Fast_c then (if t0 j ≤ x then (1 : ℝ) else 0) - θ else 0) • vHat j =
          ∑ j ∈ Fast_c, ((if t0 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
      rw [hsum_eq, add_zero, sub_self]; exact H_g.zero_mem

/-- Helper for `band_fill_and_perturb` Step 3: raw error bounds and modulo-`H_g` decomposition of `R_a x`. -/
private lemma band_fill_ra_props {d m_ext q n l : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (hl_lo : 2 ^ l ≤ q) (hl_hi : q < 2 ^ (l + 1))
    (Ehat : ExtSpace d m_ext) {H_g H_f : Submodule ℝ (Fin m_ext → ℝ)} (hHgHf : H_g ≤ H_f)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (bandCols : Finset (Fin n)) (hband_pos : 1 ≤ bandCols.card)
    (isSlow : Fin n → Bool)
    (vHat : Fin n → Fin m_ext → ℝ)
    (qBand : Fin n → ℝ → ℝ)
    (hqBand_01 : ∀ j ∈ bandCols, qBand j 0 = 0 ∧ qBand j 1 = 1)
    (isFinal : Bool)
    (j_e j_a : ℕ)
    (hqBand_interp : isFinal = false → ∀ (c : Fin (2 ^ j_e)) (x : ℝ),
      dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ)) →
      let u_c := dyadicNode j_e c
      let v_c := u_c + (2 : ℝ) ^ (-(j_e : ℤ))
      let θ := (x - u_c) / (2 : ℝ) ^ (-(j_e : ℤ))
      ∑ j ∈ bandCols, |(1 - θ) * qBand j u_c + θ * qBand j v_c - qBand j x| ≤ (bandM q) ^ (-80 : ℝ))
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1)
    (t0 t1 tFinal : Fin n → ℝ)
    (ht0_01 : ∀ j ∈ bandCols, 0 < t0 j ∧ t0 j < 1)
    (ht0_slow : isFinal = false → ∀ c : Fin (2 ^ j_e),
      ((bandCols.filter fun j => isSlow j = true ∧ dyadicNode j_e c < t0 j ∧
        t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell)
    (ht1_cell : isFinal = false → ∀ (c : Fin (2 ^ j_e)) (j : Fin n), j ∈ bandCols →
      ((dyadicNode j_e c < t1 j ∧ t1 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))) ↔
       (dyadicNode j_e c < t0 j ∧ t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ)))))
    (ht1_fin : isFinal = true → ∀ j ∈ bandCols, t1 j = t0 j)
    (ht1_fast_eval : isFinal = false → ∀ (c : Fin (2 ^ j_e)) (x : ℝ),
      dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ)) →
      let h_e := (2 : ℝ) ^ (-(j_e : ℤ))
      let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      let u_c := dyadicNode j_e c
      let v_c := u_c + h_e
      let θ := (x - u_c) / h_e
      let Fast_c := bandCols.filter fun j => isSlow j = false ∧ u_c < t0 j ∧ t0 j ≤ v_c
      l2Norm (fun b : Fin data.k => ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) ≤ (bandT q) ^ (3 : ℝ) ∧
      (∀ row : Fin q, |∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j| ≤ (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ 12) ∧
      ∃ (cFast : Fin n → ℝ) (node : Fin (2 ^ j_a)),
        (∀ j, j ∉ Fast_c → cFast j = 0) ∧
        (∑ j ∈ Fast_c, |cFast j| ≤ C_prelim_crowd) ∧
        (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
        ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          ∃ e : Fin m_ext → ℝ,
            e ∈ H_f ∧
            (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) -
              ((∑ j ∈ Fast_c, cFast j • vHat j) + e) ∈ H_g ∧
            extSeminorm Ehat e ≤ bandT q ∧
            |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
              (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
                costCb Ehat (classB l) H_f H_g (ν_node node) μ)
    (htF_end : ∀ j ∈ bandCols, (bandT q) ^ (-25 : ℝ) / (bandCols.card : ℝ) ≤ tFinal j ∧
      tFinal j ≤ 1 - (bandT q) ^ (-25 : ℝ) / (bandCols.card : ℝ))
    (hpert_l1 : ∀ x : ℝ, ∑ j ∈ bandCols, |(if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0)| ≤
      C_prelim_crowd + 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    let η0 : ℝ → Fin data.k → ℝ := fun t b => ∑ j ∈ bandCols, ((if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) * data.Z b j
    let η : ℝ → Fin data.k → ℝ := fun t b => ∑ j ∈ bandCols, ((if tFinal j ≤ t then (1 : ℝ) else 0) - qBand j t) * data.Z b j
    let R_a : ℝ → Fin data.k → ℝ := fun t => if isFinal then η t - η0 t else η t - hatInterpDyadic j_e η0 t
    let R_coeff : ℝ → Fin n → ℝ := fun t j =>
      if isFinal then (if tFinal j ≤ t then (1 : ℝ) else 0) - (if t0 j ≤ t then (1 : ℝ) else 0)
      else ((if tFinal j ≤ t then (1 : ℝ) else 0) - qBand j t) -
        hatInterpDyadic j_e (fun s => (if t0 j ≤ s then (1 : ℝ) else 0) - qBand j s) t
    l2Norm (R_a x) ≤ (bandT q) ^ (13 : ℝ) ∧
    (∀ row : Fin q, |∑ j ∈ bandCols, R_coeff x j * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ)) ∧
    (∀ p : ℕ+, |∑ j ∈ bandCols, R_coeff x j * a_aux p j| ≤ (bandT q) ^ (13 : ℝ) * (p.1 : ℝ) ^ 12) ∧
    ∃ (cInd : Fin n → ℝ) (node : Fin (2 ^ j_a)),
      (∀ j, j ∉ bandCols → cInd j = 0) ∧
      (∑ j ∈ bandCols, |cInd j| ≤ C_fill_l1) ∧
      (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        ∃ e : Fin m_ext → ℝ,
          e ∈ H_f ∧
          (∑ j ∈ bandCols, R_coeff x j • vHat j) - ((∑ j ∈ bandCols, cInd j • vHat j) + e) ∈ H_g ∧
          extSeminorm Ehat e ≤ bandT q ∧
          |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
            (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
              costCb Ehat (classB l) H_f H_g (ν_node node) μ := by
  intro E0 η0 η R_a R_coeff
  let n_b : ℕ := bandCols.card
  let h_e : ℝ := (2 : ℝ) ^ (-(j_e : ℤ))
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    have h3 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have hLr : (2 ^ 30 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast hL
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith only [hLr, h12]
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans h1)
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast hband_pos
  have hhe_pos : 0 < h_e := by dsimp only [h_e]; positivity
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hBud := eq_classes_budget hq hqd hl_lo hl_hi
  have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hBud.2.1.1
  have hb1 : classB l ≤ 1 := hBud.2.1.2
  have hb0 : 0 < classB l := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hCprior_ge1 : (1 : ℝ) ≤ C_prior_final := by
    unfold C_prior_final C_prior_base
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ C_prior_step_ge_one)
  have hZ_col_l2 : ∀ j : Fin n, l2Norm (fun b : Fin data.k => data.Z b j) ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun j => by
    unfold l2Norm
    calc Real.sqrt (l2NormSq (fun b => data.Z b j))
        ≤ Real.sqrt (16 * (bandT q) ^ 2 * (q : ℝ)) := Real.sqrt_le_sqrt (data.Z_full_norm j)
      _ = 4 * bandT q * Real.sqrt (q : ℝ) := by
          have hrew : 16 * (bandT q) ^ 2 * (q : ℝ) = (4 * bandT q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hZ_entry_le : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ l2NormSq (fun b' => data.Z b' j) :=
      Finset.single_le_sum (f := fun b' => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    calc |data.Z b j| = Real.sqrt ((data.Z b j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ l2Norm (fun b' => data.Z b' j) := Real.sqrt_le_sqrt hsq
      _ ≤ 4 * bandT q * Real.sqrt (q : ℝ) := hZ_col_l2 j
  have hE0_le1 : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by unfold bandEps; positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : (data.E c j) ^ 2 ≤ l2NormSq (fun c' => data.E c' j) :=
      Finset.single_le_sum (f := fun c' => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    calc |data.E c j| = Real.sqrt ((data.E c j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * (q : ℝ) * (bandEps q) ^ 2) := Real.sqrt_le_sqrt (hsq.trans (data.E_norm j))
      _ = 2 * Real.sqrt (q : ℝ) * bandEps q := by
          have heps_nn : 0 ≤ bandEps q := by unfold bandEps; positivity
          have hrew : 4 * (q : ℝ) * (bandEps q) ^ 2 = (2 * bandEps q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hZ_comb_l2 : ∀ (S : Finset (Fin n)) (c : Fin n → ℝ),
      l2Norm (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) ≤ (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := fun S c => by
    have hrew : (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) = ∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j) := by
      ext b; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    calc l2Norm (∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j))
        ≤ ∑ j ∈ S, l2Norm ((c j) • (fun b : Fin data.k => data.Z b j)) := l2Norm_sum_le S _
      _ ≤ ∑ j ∈ S, |c j| * (4 * bandT q * Real.sqrt (q : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [l2Norm_smul]; exact mul_le_mul_of_nonneg_left (hZ_col_l2 j) (abs_nonneg _)
      _ = (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := (Finset.sum_mul ..).symm
  have hQ_pow_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q := by
    have h2q : ((2 + 2 * q : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith only [hq_big]
    have h16q : 16 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
    have hpow : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by
      calc _ ≤ ((q : ℝ) ^ (2 : ℕ)) ^ (C_prior_exp + 12 : ℕ) * (q : ℝ) ^ (2 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h2q _) h16q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℕ) := by rw [← pow_mul, ← pow_add]
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by rw [← Real.rpow_natCast]; push_cast; ring
    have hexp_le : (2 * (C_prior_exp + 12) + 2 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by unfold C_prior_exp; norm_num
    exact hpow.trans (hHier.1 _ (by unfold C_prior_exp; norm_num) hexp_le)
  have hQ_C0_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ≤ bandT q := by
    have h1 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) := by
      have h16 : (1 : ℝ) ≤ 16 * (q : ℝ) := by linarith only [hq_big]
      have h2 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by push_cast; linarith only [hq_big])
      nlinarith only [h16, h2]
    calc ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ)
        = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * 1 := (mul_one _).symm
      _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) := by rw [pow_add]; ring
      _ ≤ bandT q := hQ_pow_le_T
  have hRa_eq : ∀ t : ℝ, ∀ b : Fin data.k, R_a t b = ∑ j ∈ bandCols, R_coeff t j * data.Z b j := fun t b => by
    dsimp only [R_a, R_coeff, η, η0]
    cases isFinal
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]
      unfold hatInterpDyadic
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [sub_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    · simp only [↓reduceIte, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hCfill_4qT : C_fill_l1 * (4 * bandT q * Real.sqrt (q : ℝ)) ≤ (bandT q) ^ (12 : ℝ) := by
    have hC_le : C_fill_l1 * 4 ≤ bandT q := by
      have hnum : C_fill_l1 * 4 ≤ (2 : ℝ) ^ (100 : ℕ) := by
        unfold C_fill_l1 C_slow_cell C_direct_dist C_direct_row C_prelim_crowd; norm_num
      exact hnum.trans hT_big
    have hqT : Real.sqrt (q : ℝ) ≤ bandT q :=
      (sqrt_le_of_one_le (by linarith only [hq_big])).trans (by simpa using hHier.1 1 (by norm_num) (by norm_num))
    calc C_fill_l1 * (4 * bandT q * Real.sqrt (q : ℝ))
        = (C_fill_l1 * 4) * bandT q * Real.sqrt (q : ℝ) := by ring
      _ ≤ bandT q * bandT q * bandT q := mul_le_mul (mul_le_mul_of_nonneg_right hC_le hT_pos.le) hqT (Real.sqrt_nonneg _) (by positivity)
      _ = (bandT q) ^ (3 : ℝ) := by rw [← pow_two, ← pow_succ, ← Real.rpow_natCast]; norm_num
      _ ≤ (bandT q) ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
  have hCfill_q50 : C_fill_l1 ≤ (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := by
    have hnum : C_fill_l1 ≤ (1000 : ℝ) ^ (5 : ℕ) := by
      unfold C_fill_l1 C_slow_cell C_direct_dist C_direct_row C_prelim_crowd; norm_num
    exact hnum.trans ((pow_le_pow_left₀ (by norm_num) hq_big 5).trans
      (pow_le_pow_right₀ (by linarith only [hq_big]) (by omega)))
  have hCfill_T12 : C_fill_l1 ≤ (bandT q) ^ (12 : ℝ) := by
    have hnum : C_fill_l1 ≤ (2 : ℝ) ^ (100 : ℕ) := by
      unfold C_fill_l1 C_slow_cell C_direct_dist C_direct_row C_prelim_crowd; norm_num
    exact (hnum.trans hT_big).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
  have hT12_add : (bandT q) ^ (12 : ℝ) + (bandT q) ^ (3 : ℝ) ≤ (bandT q) ^ (13 : ℝ) := by
    have h3 : (bandT q) ^ (3 : ℝ) ≤ (bandT q) ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    have h2T : (2 : ℝ) ≤ bandT q := (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big
    calc (bandT q) ^ (12 : ℝ) + (bandT q) ^ (3 : ℝ) ≤ 2 * (bandT q) ^ (12 : ℝ) := by linarith only [h3]
      _ ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (12 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h2T (by positivity)
      _ = (bandT q) ^ (13 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hq40_add : (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) + (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) ≤
      (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) := by
    have h2q : (2 : ℝ) ≤ (q : ℝ) ^ (10 : ℕ) :=
      (by norm_num : (2 : ℝ) ≤ (1000 : ℝ) ^ (10 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 10)
    calc (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) + (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ)
        = 2 * (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := by ring
      _ ≤ (q : ℝ) ^ (10 : ℕ) * (q : ℝ) ^ (2 * C_prior_exp + 40 : ℕ) := mul_le_mul_of_nonneg_right h2q (by positivity)
      _ = (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) := by rw [← pow_add]; congr 1
  cases hfin : isFinal
  · -- **Nonfinal band (`isFinal = false`)**:
    by_cases hx_eq1 : x = 1
    · -- At `x = 1`, `R_coeff 1 j = 0` for EVERY `j ∈ bandCols`!
      have hRc0 : ∀ j ∈ bandCols, R_coeff 1 j = 0 := fun j hj => by
        dsimp only [R_coeff]; rw [hfin]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : tFinal j ≤ 1 := (htF_end j hj).2.trans (by linarith only [div_nonneg (Real.rpow_nonneg hT_pos.le (-25 : ℝ)) hnb_pos.le])
        have h0 : ¬(t0 j ≤ 0) := not_le.mpr (ht0_01 j hj).1
        rw [ite_eq_left h1, (hqBand_01 j hj).2, sub_self, hatInterpDyadic_at_one, ite_eq_right h0, (hqBand_01 j hj).1, sub_self, sub_zero]
      subst hx_eq1
      refine ⟨by
          have h0 : R_a 1 = 0 := by ext b; rw [hRa_eq 1 b]; exact Finset.sum_eq_zero fun j hj => by rw [hRc0 j hj, zero_mul]
          rw [h0, l2Norm_zero]; positivity,
        fun row => by rw [Finset.sum_eq_zero fun j hj => by rw [hRc0 j hj, zero_mul], abs_zero]; positivity,
        fun p => by rw [Finset.sum_eq_zero fun j hj => by rw [hRc0 j hj, zero_mul], abs_zero]; positivity,
        fun _ => 0, nearestDyadicNode j_a 1, fun _ _ => rfl, by simp [C_fill_l1, C_slow_cell, C_direct_dist, C_direct_row, C_prelim_crowd]; norm_num,
        hatWeight_nearest_ge_one_third j_a 1 1 (Or.inr (by rw [sub_self, abs_zero]; positivity)),
        fun {μ} hμ => ⟨0, H_f.zero_mem, by
          rw [Finset.sum_eq_zero fun j hj => by rw [hRc0 j hj, zero_smul], Finset.sum_eq_zero fun _ _ => zero_smul _ _, add_zero, sub_self]
          exact H_g.zero_mem, by rw [(extSeminorm_props Ehat).2.1]; exact hT_pos.le, by
          rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
          exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (costCb_nonneg hd Ehat hb0 hHgHf (hν_node (nearestDyadicNode j_a 1)) hμ)⟩⟩
    · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
      -- Cell decomposition at `c := leftCellIdx j_e x` (`u_c ≤ x < v_c`):
      let c := leftCellIdx j_e x
      let u_c := dyadicNode j_e c
      let v_c := u_c + h_e
      let θ := cellFrac j_e x
      have hcell_01 : ∀ j ∈ bandCols,
          ((if t0 j ≤ 0 then (1 : ℝ) else 0) - qBand j 0) = ((if t0 j ≤ 1 then (1 : ℝ) else 0) - qBand j 1) := fun j hj => by
        rw [ite_eq_right (not_le.mpr (ht0_01 j hj).1), (hqBand_01 j hj).1, ite_eq_left (ht0_01 j hj).2.le, (hqBand_01 j hj).2]; norm_num
      have hci := hatInterpDyadic_eq_cell_unit j_e (f := fun _ => (0 : ℝ)) rfl hx0 hx_lt1
      have hu0 : 0 ≤ u_c := hci.1
      have hux : u_c ≤ x := hci.2.1
      have hxv : x < v_c := hci.2.2.1
      have hv1 : v_c ≤ 1 := hci.2.2.2.1
      have hθ0 : 0 ≤ θ := hci.2.2.2.2.1
      have hθ1 : θ < 1 := hci.2.2.2.2.2.1
      have hx_eq_th : x = u_c + θ * h_e := hci.2.2.2.2.2.2.1
      have hθ_div : θ = (x - u_c) / h_e := by rw [hx_eq_th]; field_simp [hhe_pos.ne']; ring
      let Fast_c := bandCols.filter fun j => isSlow j = false ∧ u_c < t0 j ∧ t0 j ≤ v_c
      let Slow_c := bandCols.filter fun j => isSlow j = true ∧ u_c < t0 j ∧ t0 j ≤ v_c
      -- Exact algebraic split of `R_coeff x j` into 4 pieces (`pert + slow_cell + q_interp + fast_cell`):
      let cPert : Fin n → ℝ := fun j => if j ∈ bandCols then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0) else 0
      let cSlow : Fin n → ℝ := fun j => if j ∈ Slow_c then (if t1 j ≤ x then (1 : ℝ) else 0) - θ else 0
      let cQ : Fin n → ℝ := fun j => if j ∈ bandCols then (1 - θ) * qBand j u_c + θ * qBand j v_c - qBand j x else 0
      let cFastPart : Fin n → ℝ := fun j => if j ∈ Fast_c then (if t1 j ≤ x then (1 : ℝ) else 0) - θ else 0
      have hRc_split : ∀ j ∈ bandCols, R_coeff x j = cPert j + cSlow j + cQ j + cFastPart j := fun j hj => by
        dsimp only [R_coeff, cPert, cSlow, cQ, cFastPart]; rw [hfin, ite_eq_left hj, ite_eq_left hj]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hhi := (hatInterpDyadic_eq_cell_unit j_e (f := fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) (hcell_01 j hj) hx0 hx_lt1).2.2.2.2.2.2.2
        rw [hhi]; simp only [smul_eq_mul]
        -- Check indicator part: `(1_{t1 j ≤ x} - (1-θ) 1_{t0 j ≤ u_c} - θ 1_{t0 j ≤ v_c}) = 1_{j ∈ Slow_c ∪ Fast_c} (1_{t1 j ≤ x} - θ)`!
        have hind_diff : (if t1 j ≤ x then (1 : ℝ) else 0) - ((1 - θ) * (if t0 j ≤ u_c then (1 : ℝ) else 0) + θ * (if t0 j ≤ v_c then (1 : ℝ) else 0)) =
            (if j ∈ Slow_c then (if t1 j ≤ x then (1 : ℝ) else 0) - θ else 0) +
            (if j ∈ Fast_c then (if t1 j ≤ x then (1 : ℝ) else 0) - θ else 0) := by
          by_cases hu : t0 j ≤ u_c
          · -- `t0 j ≤ u_c` ⇒ `t1 j ≤ u_c ≤ x` (since `t1` preserves every cell `(u_{c'}, v_{c'}]`!):
            have ht1_le_u : t1 j ≤ u_c := by
              obtain ⟨c', hc'1, hc'2, _⟩ := exists_unique_dyadic_halfopen j_e (ht0_01 j hj).1 (ht0_01 j hj).2.le
              have ht1_c' := (ht1_cell hfin c' j hj).mpr ⟨hc'1, hc'2⟩
              have hc'_lt : c'.1 < c.1 := by
                by_contra hge; push Not at hge
                have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                have hle : dyadicNode j_e c ≤ dyadicNode j_e c' := by
                  dsimp only [dyadicNode]; exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hpow_pos.le
                linarith only [hu, hle, hc'1]
              have hvc'_le : dyadicNode j_e c' + h_e ≤ u_c := by
                have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                dsimp only [u_c, dyadicNode]; rw [hh, ← add_div]
                exact div_le_div_of_nonneg_right (by exact_mod_cast (show c'.1 + 1 ≤ c.1 by omega)) hpow_pos.le
              exact ht1_c'.2.trans hvc'_le
            have hv : t0 j ≤ v_c := hu.trans (by dsimp only [v_c]; linarith only [hhe_pos])
            have hnotS : j ∉ Slow_c := fun h => not_lt.mpr hu (Finset.mem_filter.mp h).2.2.1
            have hnotF : j ∉ Fast_c := fun h => not_lt.mpr hu (Finset.mem_filter.mp h).2.2.1
            rw [ite_eq_left (ht1_le_u.trans hux), ite_eq_left hu, ite_eq_left hv, ite_eq_right hnotS, ite_eq_right hnotF]; ring
          · push Not at hu
            by_cases hv : t0 j ≤ v_c
            · -- `u_c < t0 j ≤ v_c` ⇒ `j ∈ Slow_c` XOR `j ∈ Fast_c`!
              rw [ite_eq_right (not_le.mpr hu), ite_eq_left hv, mul_zero, zero_add, mul_one]
              cases hs : isSlow j
              · have hnotS : j ∉ Slow_c := by simp [Slow_c, hs]
                have hmemF : j ∈ Fast_c := Finset.mem_filter.mpr ⟨hj, hs, hu, hv⟩
                rw [ite_eq_right hnotS, ite_eq_left hmemF, zero_add]
              · have hmemS : j ∈ Slow_c := Finset.mem_filter.mpr ⟨hj, hs, hu, hv⟩
                have hnotF : j ∉ Fast_c := by simp [Fast_c, hs]
                rw [ite_eq_left hmemS, ite_eq_right hnotF, add_zero]
            · -- `v_c < t0 j` ⇒ `v_c < t1 j`, so `¬(t1 j ≤ x)`:
              push Not at hv
              have ht1_gt_v : v_c < t1 j := by
                obtain ⟨c', hc'1, hc'2, _⟩ := exists_unique_dyadic_halfopen j_e (ht0_01 j hj).1 (ht0_01 j hj).2.le
                have ht1_c' := (ht1_cell hfin c' j hj).mpr ⟨hc'1, hc'2⟩
                have hc_lt : c.1 < c'.1 := by
                  by_contra hle; push Not at hle
                  have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                  have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                  have hv_ge : dyadicNode j_e c' + h_e ≤ v_c := by
                    have hle' : (c'.1 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hle
                    dsimp only [v_c, u_c, dyadicNode]; rw [hh]
                    exact add_le_add (div_le_div_of_nonneg_right hle' hpow_pos.le) le_rfl
                  linarith only [hv, hc'2, hv_ge]
                have hvc_le : v_c ≤ dyadicNode j_e c' := by
                  have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                  have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                  dsimp only [v_c, u_c, dyadicNode]; rw [hh, ← add_div]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast (show c.1 + 1 ≤ c'.1 by omega)) hpow_pos.le
                exact lt_of_le_of_lt hvc_le ht1_c'.1
              have hnotS : j ∉ Slow_c := fun h => not_le.mpr hv (Finset.mem_filter.mp h).2.2.2
              have hnotF : j ∉ Fast_c := fun h => not_le.mpr hv (Finset.mem_filter.mp h).2.2.2
              rw [ite_eq_right (not_le.mpr (hxv.trans ht1_gt_v)), ite_eq_right (not_le.mpr hu), ite_eq_right (not_le.mpr hv),
                ite_eq_right hnotS, ite_eq_right hnotF]; ring
        linarith only [hind_diff]
      -- Extract fast-cell evaluation from `ht1_fast_eval`:
      have hfast_ev := ht1_fast_eval hfin c x hux hxv.le
      dsimp only at hfast_ev
      rw [← hθ_div] at hfast_ev
      obtain ⟨hFZ, hFE, hFa, cFast, node, hcFast_supp, hcFast_l1, hnode_wt, hFrep⟩ := hfast_ev
      -- Bound `ℓ¹` norms of `cPert`, `cSlow`, `cQ`:
      have hcPert_l1 : ∑ j ∈ bandCols, |cPert j| ≤ C_prelim_crowd + 1 := by
        calc ∑ j ∈ bandCols, |cPert j| = ∑ j ∈ bandCols, |(if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0)| :=
              Finset.sum_congr rfl fun j hj => by dsimp only [cPert]; rw [ite_eq_left hj]
          _ ≤ C_prelim_crowd + 1 := hpert_l1 x
      have hcSlow_l1 : ∑ j ∈ bandCols, |cSlow j| ≤ C_slow_cell := by
        have hsub : Slow_c ⊆ bandCols := Finset.filter_subset _ _
        have hsum_eq : ∑ j ∈ bandCols, |cSlow j| = ∑ j ∈ Slow_c, |(if t1 j ≤ x then (1 : ℝ) else 0) - θ| := by
          rw [← Finset.sum_subset hsub (fun j _ hj => by dsimp only [cSlow]; rw [ite_eq_right hj, abs_zero])]
          exact Finset.sum_congr rfl fun j hj => by dsimp only [cSlow]; rw [ite_eq_left hj]
        rw [hsum_eq]
        calc ∑ j ∈ Slow_c, |(if t1 j ≤ x then (1 : ℝ) else 0) - θ|
            ≤ ∑ _j ∈ Slow_c, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hθ0, hθ1]
          _ = (Slow_c.card : ℝ) := by simp
          _ ≤ C_slow_cell := ht0_slow hfin c
      have hcQ_l1 : ∑ j ∈ bandCols, |cQ j| ≤ 1 := by
        have h1 := hqBand_interp hfin c x hux hxv.le
        dsimp only at h1
        rw [← hθ_div] at h1
        have hM1 : (bandM q) ^ (-80 : ℝ) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (-80 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
        calc ∑ j ∈ bandCols, |cQ j| = ∑ j ∈ bandCols, |(1 - θ) * qBand j u_c + θ * qBand j v_c - qBand j x| :=
              Finset.sum_congr rfl fun j hj => by dsimp only [cQ]; rw [ite_eq_left hj]
          _ ≤ (bandM q) ^ (-80 : ℝ) := h1
          _ ≤ 1 := hM1
      let cInd0 : Fin n → ℝ := fun j => cPert j + cSlow j + cQ j
      have hcInd0_l1 : ∑ j ∈ bandCols, |cInd0 j| ≤ (C_prelim_crowd + 1) + C_slow_cell + 1 := by
        calc ∑ j ∈ bandCols, |cInd0 j|
            ≤ (∑ j ∈ bandCols, |cPert j|) + (∑ j ∈ bandCols, |cSlow j|) + (∑ j ∈ bandCols, |cQ j|) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun j _ => (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ (C_prelim_crowd + 1) + C_slow_cell + 1 := by linarith only [hcPert_l1, hcSlow_l1, hcQ_l1]
      have hcInd0_le_fill : ∑ j ∈ bandCols, |cInd0 j| ≤ C_fill_l1 := by
        have hpos : (0 : ℝ) ≤ C_prelim_crowd := by unfold C_prelim_crowd; norm_num
        unfold C_fill_l1; linarith only [hcInd0_l1, hpos]
      let cInd : Fin n → ℝ := fun j => if j ∈ bandCols then cInd0 j + cFast j else 0
      have hFast_sub : Fast_c ⊆ bandCols := Finset.filter_subset _ _
      have hcInd_l1 : ∑ j ∈ bandCols, |cInd j| ≤ C_fill_l1 := by
        have hcf_band : ∑ j ∈ bandCols, |cFast j| = ∑ j ∈ Fast_c, |cFast j| := by
          rw [← Finset.sum_subset hFast_sub (fun j _ hj => by rw [hcFast_supp j hj, abs_zero])]
        calc ∑ j ∈ bandCols, |cInd j| ≤ (∑ j ∈ bandCols, |cInd0 j|) + ∑ j ∈ bandCols, |cFast j| := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j hj => by dsimp only [cInd]; rw [ite_eq_left hj]; exact abs_add_le _ _
          _ ≤ ((C_prelim_crowd + 1) + C_slow_cell + 1) + C_prelim_crowd := by rw [hcf_band]; linarith only [hcInd0_l1, hcFast_l1]
          _ ≤ C_fill_l1 := by unfold C_fill_l1; linarith only []
      -- Combine `cInd0` + `cFastPart` bounds for `Z`, `E0`, `a_aux`, and `vHat`:
      have hFast_sum_eq : ∀ {E : Type} [AddCommGroup E] (f : Fin n → ℝ → E),
          (∀ j, f j 0 = 0) →
          ∑ j ∈ bandCols, f j (cFastPart j) = ∑ j ∈ Fast_c, f j ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) := fun f hf0 => by
        rw [← Finset.sum_subset hFast_sub (fun j _ hj => by dsimp only [cFastPart]; rw [ite_eq_right hj, hf0])]
        exact Finset.sum_congr rfl fun j hj => by dsimp only [cFastPart]; rw [ite_eq_left hj]
      refine ⟨?_, fun row => ?_, fun p => ?_, cInd, node, fun j hj => ite_eq_right hj, hcInd_l1, hnode_wt, fun {μ} hμ => ?_⟩
      · -- `l2Norm (R_a x) ≤ T^{13}`:
        have hvec : R_a x = (fun b => ∑ j ∈ bandCols, cInd0 j * data.Z b j) +
            (fun b => ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) := by
          ext b; rw [hRa_eq x b, Pi.add_apply]
          have h1 : ∑ j ∈ bandCols, R_coeff x j * data.Z b j =
              (∑ j ∈ bandCols, cInd0 j * data.Z b j) + (∑ j ∈ bandCols, cFastPart j * data.Z b j) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
            rw [hRc_split j hj]; dsimp only [cInd0]; ring
          rw [h1, hFast_sum_eq (fun j r => r * data.Z b j) (fun _ => zero_mul _)]
        rw [hvec]
        calc l2Norm _ ≤ l2Norm (fun b => ∑ j ∈ bandCols, cInd0 j * data.Z b j) +
              l2Norm (fun b => ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * data.Z b j) := l2Norm_add_le _ _
          _ ≤ (∑ j ∈ bandCols, |cInd0 j|) * (4 * bandT q * Real.sqrt (q : ℝ)) + (bandT q) ^ (3 : ℝ) :=
              add_le_add (hZ_comb_l2 bandCols cInd0) hFZ
          _ ≤ C_fill_l1 * (4 * bandT q * Real.sqrt (q : ℝ)) + (bandT q) ^ (3 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_right hcInd0_le_fill (by positivity)) le_rfl
          _ ≤ (bandT q) ^ (12 : ℝ) + (bandT q) ^ (3 : ℝ) := add_le_add hCfill_4qT le_rfl
          _ ≤ (bandT q) ^ (13 : ℝ) := hT12_add
      · -- `E0 row` `≤ q^{2 C_0 + 50}`:
        have hsum : ∑ j ∈ bandCols, R_coeff x j * E0 row j =
            (∑ j ∈ bandCols, cInd0 j * E0 row j) + ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * E0 row j := by
          have h1 : ∑ j ∈ bandCols, R_coeff x j * E0 row j =
              (∑ j ∈ bandCols, cInd0 j * E0 row j) + ∑ j ∈ bandCols, cFastPart j * E0 row j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
            rw [hRc_split j hj]; dsimp only [cInd0]; ring
          rw [h1, hFast_sum_eq (fun j r => r * E0 row j) (fun _ => zero_mul _)]
        rw [hsum]
        have hI : |∑ j ∈ bandCols, cInd0 j * E0 row j| ≤ C_fill_l1 :=
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hE0_le1 row j) (abs_nonneg _)).trans_eq (mul_one _))).trans hcInd0_le_fill
        exact ((abs_add_le _ _).trans (add_le_add (hI.trans hCfill_q50) (hFE row))).trans hq40_add
      · -- `a_aux p` `≤ T^{13} p^{12}`:
        have hsum : ∑ j ∈ bandCols, R_coeff x j * a_aux p j =
            (∑ j ∈ bandCols, cInd0 j * a_aux p j) + ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) * a_aux p j := by
          have h1 : ∑ j ∈ bandCols, R_coeff x j * a_aux p j =
              (∑ j ∈ bandCols, cInd0 j * a_aux p j) + ∑ j ∈ bandCols, cFastPart j * a_aux p j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
            rw [hRc_split j hj]; dsimp only [cInd0]; ring
          rw [h1, hFast_sum_eq (fun j r => r * a_aux p j) (fun _ => zero_mul _)]
        rw [hsum]
        have hp12 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
        have hI : |∑ j ∈ bandCols, cInd0 j * a_aux p j| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) :=
          (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha_aux p j) (abs_nonneg _)).trans_eq (mul_one _))).trans hcInd0_le_fill).trans
            (hCfill_T12.trans (le_mul_of_one_le_right (by positivity) hp12))
        calc |(_ + _)| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) + (bandT q) ^ (3 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) :=
              (abs_add_le _ _).trans (add_le_add hI (hFa p))
          _ = ((bandT q) ^ (12 : ℝ) + (bandT q) ^ (3 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
          _ ≤ (bandT q) ^ (13 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hT12_add (by positivity)
      · -- Modulo-`H_g` representative:
        obtain ⟨e, heH, heK, heΛ, heP⟩ := hFrep hμ
        refine ⟨e, heH, ?_, heΛ, heP⟩
        have hdiff_eq : (∑ j ∈ bandCols, R_coeff x j • vHat j) - ((∑ j ∈ bandCols, cInd j • vHat j) + e) =
            (∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j) - ((∑ j ∈ Fast_c, cFast j • vHat j) + e) := by
          have hL : ∑ j ∈ bandCols, R_coeff x j • vHat j =
              (∑ j ∈ bandCols, cInd0 j • vHat j) + ∑ j ∈ Fast_c, ((if t1 j ≤ x then (1 : ℝ) else 0) - θ) • vHat j := by
            rw [← hFast_sum_eq (fun j r => r • vHat j) (fun _ => zero_smul _ _), ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj => by rw [hRc_split j hj]; dsimp only [cInd0]; rw [add_smul]
          have hR : ∑ j ∈ bandCols, cInd j • vHat j =
              (∑ j ∈ bandCols, cInd0 j • vHat j) + ∑ j ∈ Fast_c, cFast j • vHat j := by
            have hcf : ∑ j ∈ bandCols, cFast j • vHat j = ∑ j ∈ Fast_c, cFast j • vHat j := by
              rw [← Finset.sum_subset hFast_sub (fun j _ hj => by rw [hcFast_supp j hj, zero_smul])]
            rw [← hcf, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j hj => by dsimp only [cInd]; rw [ite_eq_left hj, add_smul]
          rw [hL, hR]; abel
        rw [hdiff_eq]; exact heK
  · -- **Final band (`isFinal = true`)**: `t1 = t0`, so `R_coeff x` is ONLY the perturbation (`ℓ¹ ≤ C_prelim_crowd + 1 ≤ C_fill_l1`)!
    have hl1 : ∑ j ∈ bandCols, |R_coeff x j| ≤ C_fill_l1 := by
      have h1 : ∑ j ∈ bandCols, |R_coeff x j| ≤ C_prelim_crowd + 1 := by
        calc ∑ j ∈ bandCols, |R_coeff x j|
            = ∑ j ∈ bandCols, |(if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0)| :=
              Finset.sum_congr rfl fun j hj => by dsimp only [R_coeff]; rw [hfin, ht1_fin hfin j hj]; simp only [↓reduceIte]
          _ ≤ C_prelim_crowd + 1 := hpert_l1 x
      have hnn : 0 ≤ C_prelim_crowd + C_slow_cell + 2 := by unfold C_prelim_crowd C_slow_cell C_direct_dist C_direct_row; norm_num
      unfold C_fill_l1; linarith only [h1, hnn]
    refine ⟨?_, fun row => ?_, fun p => ?_, fun j => if j ∈ bandCols then R_coeff x j else 0, nearestDyadicNode j_a x,
      fun j hj => ite_eq_right hj,
      by calc ∑ j ∈ bandCols, |if j ∈ bandCols then R_coeff x j else 0|
            = ∑ j ∈ bandCols, |R_coeff x j| := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
          _ ≤ C_fill_l1 := hl1,
      hatWeight_nearest_ge_one_third j_a x x (Or.inr (by rw [sub_self, abs_zero]; positivity)), fun {μ} hμ => ⟨0, H_f.zero_mem, ?_,
      by rw [(extSeminorm_props Ehat).2.1]; exact hT_pos.le, by
        rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
        exact mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (costCb_nonneg hd Ehat hb0 hHgHf (hν_node (nearestDyadicNode j_a x)) hμ)⟩⟩
    · have hvec : R_a x = fun b => ∑ j ∈ bandCols, R_coeff x j * data.Z b j := funext (hRa_eq x)
      rw [hvec]
      exact (hZ_comb_l2 bandCols _).trans ((mul_le_mul_of_nonneg_right hl1 (by positivity)).trans
        (hCfill_4qT.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
    · exact (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hE0_le1 row j) (abs_nonneg _)).trans_eq (mul_one _))).trans hl1).trans
        (hCfill_q50.trans (pow_le_pow_right₀ (by linarith only [hq_big]) (by omega)))
    · have hp12 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
      exact ((((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha_aux p j) (abs_nonneg _)).trans_eq (mul_one _))).trans hl1).trans hCfill_T12).trans
        ((Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hp12))
    · have hsum_eq : ∑ j ∈ bandCols, (if j ∈ bandCols then R_coeff x j else 0) • vHat j =
          ∑ j ∈ bandCols, R_coeff x j • vHat j := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]
      rw [hsum_eq, add_zero, sub_self]; exact H_g.zero_mem

/-- **Fast-Part Refilling & Final Perturbation Theorem (`band_fill_and_perturb`, Sections 11.2–11.3)**:
takes a single band (`bandCols` of size `n_band ≥ 1`) with preliminary marks `t0` satisfying `eq:raw`
(`T^{12}`, `q^{110}`, `T^{12} p^{12}`), `T^{-1}/n_band`-crowding `≤ C_prelim_crowd`, and (when
nonfinal) `h_e`-cell slow count `≤ C_slow_cell`; refills every `h_e`-cell's fast columns via
`prop_prior` on `(H_f, H_g)` at `b = classB l` (when nonfinal and `n_band * h_e ≥ T^{-2}`); and applies
`band_deterministic_perturb` avoiding `earlierMarks` to produce final marks `tFinal ∈ bandPerturbGrid q n_band`!
Proves:
1. Spacing & endpoint margins `≥ T^{-25}/n_band`, avoidance of `earlierMarks` by `≥ T^{-25}/n_band`,
   and post-perturbation local density `≤ C_prelim_crowd + 1` on any `T^{-20}/(2 n_band)`-interval;
2. Final raw bounds (`eq:raw` updated): `|η(x)|_2 ≤ T^{14}`, `E^0` row error `≤ q^{2 C_0 + 120}`,
   auxiliary row `p` error `≤ T^{14} p^{12}`;
3. Exact `eq:difference` / `eq:cell` decomposition modulo `H_g`: `R_a(x)` lifts (via `vHat`) to a
   `C_fill_l1`-bounded combination of `vHat j` PLUS one `H_f / H_g` representative at a `h_a`-node
   of weight `≥ 1/3` with `extSeminorm ≤ bandT q` and mean-test factor
   `2 * C_prior_final ^ (1 + logStar (2 + 2 q)) / √d`;
4. Variation bound `eq:variation` (when nonfinal): continuous part of `R_a` is Lipschitz with constant
   `≤ T^{15} * (n_band + 1 / h_e)` in Euclidean `Z`-norm! -/
theorem band_fill_and_perturb {d m_ext q n l : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (hl_lo : 2 ^ l ≤ q) (hl_hi : q < 2 ^ (l + 1))
    (Ehat : ExtSpace d m_ext) {H_g H_f : Submodule ℝ (Fin m_ext → ℝ)} (hHgHf : H_g ≤ H_f)
    (hPosDef : PosDefOnΛ Ehat H_g)
    (hr_fast_2q : Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) ≤ 2 * q)
    (hr_fast_b : 2 * (Module.finrank ℝ ↥(H_f ⊓ euclidOrthComp H_g) : ℝ) ≤ (classB l) ^ 6 * (d : ℝ))
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (bandCols : Finset (Fin n)) (hband_pos : 1 ≤ bandCols.card)
    (isSlow : Fin n → Bool)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_fast : ∀ j ∈ bandCols, isSlow j = false → vHat j ∈ H_f ∧ extStarNorm Ehat (vHat j) ≤ 2)
    (qBand : Fin n → ℝ → ℝ)
    (hqBand_01 : ∀ j ∈ bandCols, qBand j 0 = 0 ∧ qBand j 1 = 1)
    (hqBand_lip : ∀ j ∈ bandCols, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |qBand j y - qBand j x| ≤ 2 * (y - x))
    (isFinal : Bool)
    (j_e j_a : ℕ)
    (hje_ja : isFinal = false → (2 : ℝ) ^ (-(j_e : ℤ)) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)) ∨ j_a = 0)
    (hqBand_interp : isFinal = false → ∀ (c : Fin (2 ^ j_e)) (x : ℝ),
      dyadicNode j_e c ≤ x → x ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ)) →
      let u_c := dyadicNode j_e c
      let v_c := u_c + (2 : ℝ) ^ (-(j_e : ℤ))
      let θ := (x - u_c) / (2 : ℝ) ^ (-(j_e : ℤ))
      ∑ j ∈ bandCols, |(1 - θ) * qBand j u_c + θ * qBand j v_c - qBand j x| ≤ (bandM q) ^ (-80 : ℝ))
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1) (ha_aux1 : ∀ j, a_aux 1 j = 1)
    (t0 : Fin n → ℝ)
    (ht0_01 : ∀ j ∈ bandCols, 0 < t0 j ∧ t0 j < 1)
    (ht0_raw : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      l2Norm (fun b : Fin data.k => ∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) ≤ (bandT q) ^ (12 : ℝ) ∧
      (∀ c : Fin q, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 c j| ≤ (q : ℝ) ^ (110 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ 12))
    (ht0_crowd : ∀ u : ℝ,
      ((bandCols.filter fun j => u ≤ t0 j ∧ t0 j ≤ u + (bandT q) ^ (-1 : ℝ) / (bandCols.card : ℝ)).card : ℝ) ≤ C_prelim_crowd)
    (ht0_slow : isFinal = false → ∀ c : Fin (2 ^ j_e),
      ((bandCols.filter fun j => isSlow j = true ∧ dyadicNode j_e c < t0 j ∧
        t0 j ≤ dyadicNode j_e c + (2 : ℝ) ^ (-(j_e : ℤ))).card : ℝ) ≤ C_slow_cell)
    (earlierMarks : Finset ℝ)
    (hearlier_dens : ∀ u : ℝ,
      ((earlierMarks.filter fun y => |y - u| ≤ 2 * (bandT q) ^ (-21 : ℝ) / (bandCols.card : ℝ)).card : ℝ) ≤
        C_earlier_dens * ((q : ℝ) + 1)) :
    let n_b : ℕ := bandCols.card
    let h_e : ℝ := (2 : ℝ) ^ (-(j_e : ℤ))
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    let η0 : ℝ → Fin data.k → ℝ := fun x b => ∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j
    ∃ tFinal : Fin n → ℝ,
      let η : ℝ → Fin data.k → ℝ := fun x b => ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j
      let R_a : ℝ → Fin data.k → ℝ := fun x => if isFinal then η x - η0 x else η x - hatInterpDyadic j_e η0 x
      let R_coeff : ℝ → Fin n → ℝ := fun x j =>
        if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
        else ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) -
          hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x
      (∀ j ∈ bandCols, tFinal j ∈ bandPerturbGrid q n_b) ∧
      (∀ j ∈ bandCols, (bandT q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ tFinal j ∧
        tFinal j ≤ 1 - (bandT q) ^ (-25 : ℝ) / (n_b : ℝ)) ∧
      (∀ j₁ ∈ bandCols, ∀ j₂ ∈ bandCols, j₁ ≠ j₂ →
        (bandT q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ |tFinal j₁ - tFinal j₂|) ∧
      (∀ j ∈ bandCols, ∀ y ∈ earlierMarks,
        (bandT q) ^ (-25 : ℝ) / (n_b : ℝ) ≤ |tFinal j - y|) ∧
      (∀ u : ℝ, ((bandCols.filter fun j =>
          u ≤ tFinal j ∧ tFinal j ≤ u + (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ))).card : ℝ) ≤ C_prelim_crowd + 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        l2Norm (η x) ≤ (bandT q) ^ (14 : ℝ) ∧
        (∀ c : Fin q, |∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 c j| ≤
          (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) ∧
        (∀ p : ℕ+, |∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤
          (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ 12)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ b : Fin data.k, R_a x b = ∑ j ∈ bandCols, R_coeff x j * data.Z b j) ∧
        ∃ (cInd : Fin n → ℝ) (node : Fin (2 ^ j_a)),
          (∀ j, j ∉ bandCols → cInd j = 0) ∧
          (∑ j ∈ bandCols, |cInd j| ≤ C_fill_l1) ∧
          (1 / 3 : ℝ) ≤ hatWeight j_a x node ∧
          ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            ∃ e : Fin m_ext → ℝ,
              e ∈ H_f ∧
              (∑ j ∈ bandCols, R_coeff x j • vHat j) - ((∑ j ∈ bandCols, cInd j • vHat j) + e) ∈ H_g ∧
              extSeminorm Ehat e ≤ bandT q ∧
              |dotProduct (lawMean μ - lawMean (ν_node node)) (Ehat.V.mulVec e)| ≤
                (2 * C_prior_final ^ (1 + logStar (2 + 2 * q)) / Real.sqrt (d : ℝ)) *
                  costCb Ehat (classB l) H_f H_g (ν_node node) μ) ∧
      (isFinal = false →
        R_a 0 = 0 ∧ R_a 1 = 0 ∧
        ∃ contPart : ℝ → Fin data.k → ℝ,
          (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ b : Fin data.k,
            R_a x b = (∑ j ∈ bandCols, (if tFinal j ≤ x then (1 : ℝ) else 0) * data.Z b j) + contPart x b) ∧
          (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
            l2Norm (contPart y - contPart x) ≤ (bandT q) ^ (15 : ℝ) * ((n_b : ℝ) + 1 / h_e) * (y - x))) := by
  classical
  intro n_b h_e E0 η0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    have h3 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have hLr : (2 ^ 30 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast hL
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith only [hLr, h12]
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans h1)
  have hnb_pos : (0 : ℝ) < (n_b : ℝ) := by exact_mod_cast hband_pos
  have hhe_pos : 0 < h_e := by dsimp only [h_e]; positivity
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hBud := eq_classes_budget hq hqd hl_lo hl_hi
  have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l := hBud.2.1.1
  have hb1 : classB l ≤ 1 := hBud.2.1.2
  have hb0 : 0 < classB l := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hCprior_ge1 : (1 : ℝ) ≤ C_prior_final := by
    unfold C_prior_final C_prior_base
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (one_le_pow₀ C_prior_step_ge_one)
  have hZ_col_l2 : ∀ j : Fin n, l2Norm (fun b : Fin data.k => data.Z b j) ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun j => by
    unfold l2Norm
    calc Real.sqrt (l2NormSq (fun b => data.Z b j))
        ≤ Real.sqrt (16 * (bandT q) ^ 2 * (q : ℝ)) := Real.sqrt_le_sqrt (data.Z_full_norm j)
      _ = 4 * bandT q * Real.sqrt (q : ℝ) := by
          have hrew : 16 * (bandT q) ^ 2 * (q : ℝ) = (4 * bandT q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hZ_entry_le : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ 4 * bandT q * Real.sqrt (q : ℝ) := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ l2NormSq (fun b' => data.Z b' j) :=
      Finset.single_le_sum (f := fun b' => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    calc |data.Z b j| = Real.sqrt ((data.Z b j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ l2Norm (fun b' => data.Z b' j) := Real.sqrt_le_sqrt hsq
      _ ≤ 4 * bandT q * Real.sqrt (q : ℝ) := hZ_col_l2 j
  have hE0_le1 : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by unfold bandEps; positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : (data.E c j) ^ 2 ≤ l2NormSq (fun c' => data.E c' j) :=
      Finset.single_le_sum (f := fun c' => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    calc |data.E c j| = Real.sqrt ((data.E c j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * (q : ℝ) * (bandEps q) ^ 2) := Real.sqrt_le_sqrt (hsq.trans (data.E_norm j))
      _ = 2 * Real.sqrt (q : ℝ) * bandEps q := by
          have heps_nn : 0 ≤ bandEps q := by unfold bandEps; positivity
          have hrew : 4 * (q : ℝ) * (bandEps q) ^ 2 = (2 * bandEps q) ^ 2 * (q : ℝ) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  -- Helper: `l2Norm` of a linear combination of columns `data.Z · j` is bounded by `∑ |c j| * 4 T √q`:
  have hZ_comb_l2 : ∀ (S : Finset (Fin n)) (c : Fin n → ℝ),
      l2Norm (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) ≤ (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := fun S c => by
    have hsmul : ∀ (a : ℝ) (v : Fin data.k → ℝ), l2Norm (a • v) = |a| * l2Norm v := fun a v => by
      unfold l2Norm l2NormSq
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hrew : (fun b : Fin data.k => ∑ j ∈ S, c j * data.Z b j) = ∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j) := by
      ext b; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrew]
    calc l2Norm (∑ j ∈ S, (c j) • (fun b : Fin data.k => data.Z b j))
        ≤ ∑ j ∈ S, l2Norm ((c j) • (fun b : Fin data.k => data.Z b j)) := l2Norm_sum_le S _
      _ ≤ ∑ j ∈ S, |c j| * (4 * bandT q * Real.sqrt (q : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [hsmul]; exact mul_le_mul_of_nonneg_left (hZ_col_l2 j) (abs_nonneg _)
      _ = (∑ j ∈ S, |c j|) * (4 * bandT q * Real.sqrt (q : ℝ)) := (Finset.sum_mul ..).symm
  have hQ_pow_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ bandT q := by
    have h2q : ((2 + 2 * q : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith only [hq_big]
    have h16q : 16 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
    have hpow : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) ≤ (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by
      calc _ ≤ ((q : ℝ) ^ (2 : ℕ)) ^ (C_prior_exp + 12 : ℕ) * (q : ℝ) ^ (2 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h2q _) h16q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℕ) := by rw [← pow_mul, ← pow_add]
        _ = (q : ℝ) ^ (2 * (C_prior_exp + 12) + 2 : ℝ) := by rw [← Real.rpow_natCast]; push_cast; ring
    have hexp_le : (2 * (C_prior_exp + 12) + 2 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by unfold C_prior_exp; norm_num
    exact hpow.trans (hHier.1 _ (by unfold C_prior_exp; norm_num) hexp_le)
  have hQ_C0_le_T : ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ≤ bandT q := by
    have h1 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ)) := by
      have h16 : (1 : ℝ) ≤ 16 * (q : ℝ) := by linarith only [hq_big]
      have h2 : (1 : ℝ) ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by push_cast; linarith only [hq_big])
      nlinarith only [h16, h2]
    calc ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ)
        = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * 1 := (mul_one _).symm
      _ ≤ ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp : ℕ) * (((2 + 2 * q : ℕ) : ℝ) ^ (12 : ℕ) * (16 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 + 2 * q : ℕ) : ℝ) ^ (C_prior_exp + 12 : ℕ) * (16 * (q : ℝ)) := by rw [pow_add]; ring
      _ ≤ bandT q := hQ_pow_le_T
  have hη0_0 : η0 0 = 0 := by
    ext b; dsimp only [η0]; apply Finset.sum_eq_zero; intro j hj
    rw [ite_eq_right (not_le.mpr (ht0_01 j hj).1), (hqBand_01 j hj).1, sub_self, zero_mul]
  have hη0_1 : η0 1 = 0 := by
    ext b; dsimp only [η0]; apply Finset.sum_eq_zero; intro j hj
    rw [ite_eq_left (ht0_01 j hj).2.le, (hqBand_01 j hj).2, sub_self, zero_mul]
  -- **Step 1**: Construct intermediate marks `t1` (refilled fast cells when `isFinal = false ∧ T^{-2} ≤ n_b * h_e`, else `t0`):
  -- **Step 1**: Construct intermediate marks `t1` via `band_fill_step1`:
  obtain ⟨t1, ht1_01, _ht1_slow, ht1_cell, ht1_crowd, ht1_fin, ht1_fast_eval⟩ :=
    band_fill_step1 hd hq hqd hl_lo hl_hi Ehat hHgHf hPosDef hr_fast_2q hr_fast_b
      data hk_le bandCols hband_pos isSlow vHat hvHat_fast qBand hqBand_lip
      isFinal j_e j_a hje_ja ν_node hν_node a_aux ha_aux ha_aux1 t0 ht0_01 ht0_raw ht0_crowd
  -- **Step 2**: Deterministic `T^{-21}/n_b` grid perturbation avoiding `earlierMarks`:
  have hCsum_le : (C_prelim_crowd + 1) + C_earlier_dens ≤ (10 : ℝ) ^ (10 : ℕ) := by
    unfold C_earlier_dens C_prelim_crowd; norm_num
  obtain ⟨tFinal, htF_grid, htF_move, htF_end, htF_sep, htF_earl, htF_cross⟩ :=
    band_deterministic_perturb hq bandCols hband_pos t1 (fun j hj => ⟨(ht1_01 j hj).1.le, (ht1_01 j hj).2.le⟩)
      (C_prelim_crowd + 1) C_earlier_dens (by unfold C_prelim_crowd; norm_num) (by unfold C_earlier_dens C_prelim_crowd; norm_num)
      hCsum_le ht1_crowd earlierMarks hearlier_dens
  -- Post-perturbation local density on `T^{-20} / (2 n_b)`:
  have htF_dens : ∀ u : ℝ,
      ((bandCols.filter fun j => u ≤ tFinal j ∧ tFinal j ≤ u + (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ))).card : ℝ) ≤
        C_prelim_crowd + 1 := fun u => by
    have hrm_le : 2 * ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) ≤ (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ)) := by
      have h4 : (4 : ℝ) ≤ bandT q := (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big
      have hT : 4 * (bandT q) ^ (-21 : ℝ) ≤ (bandT q) ^ (-20 : ℝ) := by
        calc 4 * (bandT q) ^ (-21 : ℝ) ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (-21 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (bandT q) ^ (-20 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have hdiv := div_le_div_of_nonneg_right hT (by positivity : 0 ≤ 2 * (n_b : ℝ))
      linarith only [hdiv, show 4 * (bandT q) ^ (-21 : ℝ) / (2 * (n_b : ℝ)) = 2 * ((bandT q) ^ (-21 : ℝ) / (n_b : ℝ)) by ring]
    let r_m : ℝ := (bandT q) ^ (-21 : ℝ) / (n_b : ℝ)
    have hsub : (bandCols.filter fun j => u ≤ tFinal j ∧ tFinal j ≤ u + (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ))) ⊆
        bandCols.filter fun j => (u - r_m) ≤ t1 j ∧ t1 j ≤ (u - r_m) + (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := fun j hj => by
      have hm := Finset.mem_filter.mp hj
      have hmv := htF_move j hm.1
      refine Finset.mem_filter.mpr ⟨hm.1, by linarith only [hm.2.1, (abs_le.mp hmv).2], ?_⟩
      have h1 : (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ)) + 2 * r_m ≤ (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) := by
        linarith only [hrm_le, show (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ)) + (bandT q) ^ (-20 : ℝ) / (2 * (n_b : ℝ)) =
          (bandT q) ^ (-20 : ℝ) / (n_b : ℝ) by ring]
      linarith only [hm.2.2, (abs_le.mp hmv).1, h1]
    exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (ht1_crowd (u - r_m))
  -- **Step 3**: Combine `eq:cell` (`t1` vs `I_{h_e} η^0`) + perturbation (`tFinal` vs `t1`) to get
  -- BOTH the modulo-`H_g` decomposition of `R_a` AND the updated raw bounds (`T^{14}`, `q^{2 C_0 + 120}`, `T^{14} p^{12}`)!
  let η : ℝ → Fin data.k → ℝ := fun x b => ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j
  let R_a : ℝ → Fin data.k → ℝ := fun x => if isFinal then η x - η0 x else η x - hatInterpDyadic j_e η0 x
  let R_coeff : ℝ → Fin n → ℝ := fun x j =>
    if isFinal then (if tFinal j ≤ x then (1 : ℝ) else 0) - (if t0 j ≤ x then (1 : ℝ) else 0)
    else ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) -
      hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x
  have hRa_eq : ∀ x : ℝ, ∀ b : Fin data.k, R_a x b = ∑ j ∈ bandCols, R_coeff x j * data.Z b j := fun x b => by
    dsimp only [R_a, R_coeff, η, η0]
    cases isFinal
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]
      unfold hatInterpDyadic
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [sub_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    · simp only [↓reduceIte, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  -- Perturbation difference `tFinal` vs `t1`: `ℓ¹` norm of indicator difference is `≤ C_prelim_crowd + 1`!
  have hpert_l1 : ∀ x : ℝ, ∑ j ∈ bandCols, |(if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0)| ≤
      C_prelim_crowd + 1 := fun x => by
    calc ∑ j ∈ bandCols, |(if tFinal j ≤ x then (1 : ℝ) else 0) - (if t1 j ≤ x then (1 : ℝ) else 0)|
        ≤ ∑ j ∈ bandCols, (if (tFinal j ≤ x) ≠ (t1 j ≤ x) then (1 : ℝ) else 0) := Finset.sum_le_sum fun j _ => by
          by_cases h1 : tFinal j ≤ x <;> by_cases h2 : t1 j ≤ x <;> simp [h1, h2]
      _ = ((bandCols.filter fun j => (tFinal j ≤ x) ≠ (t1 j ≤ x)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ ≤ C_prelim_crowd + 1 := htF_cross x
  -- Common raw-error + decomposition lemma for `R_coeff x` at any `x ∈ [0, 1]`:
  -- Common raw-error + decomposition lemma for `R_coeff x` at any `x ∈ [0, 1]` via `band_fill_ra_props`:
  have hRa_props := fun (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) =>
    band_fill_ra_props hd hq hqd hl_lo hl_hi Ehat hHgHf data bandCols hband_pos isSlow vHat
      qBand hqBand_01 isFinal j_e j_a hqBand_interp ν_node hν_node a_aux ha_aux
      t0 t1 tFinal ht0_01 ht0_slow ht1_cell ht1_fin ht1_fast_eval htF_end hpert_l1 x hx0 hx1
  -- **Step 4**: Derive final raw bounds (`T^{14}`, `q^{2 C_0 + 120}`, `T^{14} p^{12}`) from `η = (η0 or I η0) + R_a`
  -- AND the variation bound `eq:variation` when `isFinal = false`!
  refine ⟨tFinal, htF_grid, htF_end, htF_sep, htF_earl, htF_dens, fun x hx0 hx1 => ?_,
    fun x hx0 hx1 => ⟨hRa_eq x, (hRa_props x hx0 hx1).2.2.2⟩, fun hNotFin => ?_⟩
  · -- Final raw bounds at `x ∈ [0, 1]`:
    obtain ⟨hRZ, hRE, hRa, _⟩ := hRa_props x hx0 hx1
    have hT13_add : (bandT q) ^ (12 : ℝ) + (bandT q) ^ (13 : ℝ) ≤ (bandT q) ^ (14 : ℝ) := by
      have h12 : (bandT q) ^ (12 : ℝ) ≤ (bandT q) ^ (13 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
      have h2T : (2 : ℝ) ≤ bandT q := (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big
      calc (bandT q) ^ (12 : ℝ) + (bandT q) ^ (13 : ℝ) ≤ 2 * (bandT q) ^ (13 : ℝ) := by linarith only [h12]
        _ ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (13 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h2T (by positivity)
        _ = (bandT q) ^ (14 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have hq_add : (q : ℝ) ^ (110 : ℕ) + (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) ≤ (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) := by
      have h1 : (q : ℝ) ^ (110 : ℕ) ≤ (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) :=
        pow_le_pow_right₀ (by linarith only [hq_big]) (by unfold C_prior_exp; omega)
      have h2q : (2 : ℝ) ≤ (q : ℝ) ^ (70 : ℕ) :=
        (by norm_num : (2 : ℝ) ≤ (1000 : ℝ) ^ (70 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hq_big 70)
      calc (q : ℝ) ^ (110 : ℕ) + (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ)
          ≤ 2 * (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) := by linarith only [h1]
        _ ≤ (q : ℝ) ^ (70 : ℕ) * (q : ℝ) ^ (2 * C_prior_exp + 50 : ℕ) := mul_le_mul_of_nonneg_right h2q (by positivity)
        _ = (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) := by rw [← pow_add]; congr 1
    -- Convex combination of `ht0_raw` over `hatWeight j_e x k` (used when `isFinal = false`):
    have hIη0_Z : l2Norm (hatInterpDyadic j_e η0 x) ≤ (bandT q) ^ (12 : ℝ) := by
      unfold hatInterpDyadic
      calc l2Norm (∑ k : Fin (2 ^ j_e), hatWeight j_e x k • η0 (dyadicNode j_e k))
          ≤ ∑ k : Fin (2 ^ j_e), l2Norm (hatWeight j_e x k • η0 (dyadicNode j_e k)) := l2Norm_sum_le _ _
        _ ≤ ∑ k : Fin (2 ^ j_e), hatWeight j_e x k * (bandT q) ^ (12 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [l2Norm_smul, abs_of_nonneg (hatWeight_nonneg j_e x k)]
            have hk0 : 0 ≤ dyadicNode j_e k := by dsimp only [dyadicNode]; positivity
            have hk1 : dyadicNode j_e k ≤ 1 := by
              dsimp only [dyadicNode]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt k.2)
            exact mul_le_mul_of_nonneg_left (ht0_raw _ hk0 hk1).1 (hatWeight_nonneg j_e x k)
        _ = (∑ k : Fin (2 ^ j_e), hatWeight j_e x k) * (bandT q) ^ (12 : ℝ) := (Finset.sum_mul ..).symm
        _ = (bandT q) ^ (12 : ℝ) := by rw [hatWeight_sum_one, one_mul]
    have hI_row : ∀ (f : Fin n → ℝ) (B : ℝ),
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → |∑ j ∈ bandCols, ((if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) * f j| ≤ B) →
        |∑ j ∈ bandCols, hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x * f j| ≤ B := fun f B hB => by
      have hrew : ∑ j ∈ bandCols, hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x * f j =
          ∑ k : Fin (2 ^ j_e), hatWeight j_e x k *
            (∑ j ∈ bandCols, ((if t0 j ≤ dyadicNode j_e k then (1 : ℝ) else 0) - qBand j (dyadicNode j_e k)) * f j) := by
        unfold hatInterpDyadic; simp_rw [smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hrew]
      calc |∑ k : Fin (2 ^ j_e), hatWeight j_e x k * _|
          ≤ ∑ k : Fin (2 ^ j_e), hatWeight j_e x k *
              |∑ j ∈ bandCols, ((if t0 j ≤ dyadicNode j_e k then (1 : ℝ) else 0) - qBand j (dyadicNode j_e k)) * f j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (hatWeight_nonneg j_e x k)]
        _ ≤ ∑ k : Fin (2 ^ j_e), hatWeight j_e x k * B := Finset.sum_le_sum fun k _ => by
            have hk0 : 0 ≤ dyadicNode j_e k := by dsimp only [dyadicNode]; positivity
            have hk1 : dyadicNode j_e k ≤ 1 := by
              dsimp only [dyadicNode]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt k.2)
            exact mul_le_mul_of_nonneg_left (hB _ hk0 hk1) (hatWeight_nonneg j_e x k)
        _ = B := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
    cases hfin : isFinal
    · refine ⟨?_, fun row => ?_, fun p => ?_⟩
      · have hη_eq : η x = hatInterpDyadic j_e η0 x + R_a x := by dsimp only [R_a]; rw [hfin]; simp
        change l2Norm (η x) ≤ _
        rw [hη_eq]; exact ((l2Norm_add_le _ _).trans (add_le_add hIη0_Z hRZ)).trans hT13_add
      · have hrew : ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j =
            (∑ j ∈ bandCols, hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x * E0 row j) +
            (∑ j ∈ bandCols, R_coeff x j * E0 row j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [R_coeff]; rw [hfin]; simp; ring
        rw [hrew]
        exact ((abs_add_le _ _).trans (add_le_add (hI_row (E0 row) _ fun t ht0 ht1 => (ht0_raw t ht0 ht1).2.1 row) (hRE row))).trans hq_add
      · have hrew : ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j =
            (∑ j ∈ bandCols, hatInterpDyadic j_e (fun t => (if t0 j ≤ t then (1 : ℝ) else 0) - qBand j t) x * a_aux p j) +
            (∑ j ∈ bandCols, R_coeff x j * a_aux p j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [R_coeff]; rw [hfin]; simp; ring
        rw [hrew]
        calc |(_ + _)| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) + (bandT q) ^ (13 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) :=
              (abs_add_le _ _).trans (add_le_add (hI_row (a_aux p) _ fun t ht0 ht1 => (ht0_raw t ht0 ht1).2.2 p) (hRa p))
          _ = ((bandT q) ^ (12 : ℝ) + (bandT q) ^ (13 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
          _ ≤ (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hT13_add (by positivity)
    · refine ⟨?_, fun row => ?_, fun p => ?_⟩
      · have hη_eq : η x = η0 x + R_a x := by dsimp only [R_a]; rw [hfin]; simp
        change l2Norm (η x) ≤ _
        rw [hη_eq]; exact ((l2Norm_add_le _ _).trans (add_le_add (ht0_raw x hx0 hx1).1 hRZ)).trans hT13_add
      · have hrew : ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j =
            (∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j) +
            (∑ j ∈ bandCols, R_coeff x j * E0 row j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [R_coeff]; rw [hfin]; simp; ring
        rw [hrew]
        exact ((abs_add_le _ _).trans (add_le_add ((ht0_raw x hx0 hx1).2.1 row) (hRE row))).trans hq_add
      · have hrew : ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j =
            (∑ j ∈ bandCols, ((if t0 j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j) +
            (∑ j ∈ bandCols, R_coeff x j * a_aux p j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [R_coeff]; rw [hfin]; simp; ring
        rw [hrew]
        calc |(_ + _)| ≤ (bandT q) ^ (12 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) + (bandT q) ^ (13 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) :=
              (abs_add_le _ _).trans (add_le_add ((ht0_raw x hx0 hx1).2.2 p) (hRa p))
          _ = ((bandT q) ^ (12 : ℝ) + (bandT q) ^ (13 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by ring
          _ ≤ (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hT13_add (by positivity)
  · -- Variation bound `eq:variation` when `isFinal = false`:
    have hR0 : R_a 0 = 0 := by
      dsimp only [R_a]; rw [hNotFin]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hη0_f : η 0 = 0 := by
        ext b; dsimp only [η]; apply Finset.sum_eq_zero; intro j hj
        have hpos : 0 < tFinal j := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hT_pos _) hnb_pos) (htF_end j hj).1
        rw [ite_eq_right (not_le.mpr hpos), (hqBand_01 j hj).1, sub_self, zero_mul]
      have hI0 : hatInterpDyadic j_e η0 0 = 0 := by
        have := hatInterpDyadic_at_node j_e η0 ⟨0, pow_pos (by decide) j_e⟩
        simpa [dyadicNode, hη0_0] using this
      rw [hη0_f, hI0, sub_self]
    have hR1 : R_a 1 = 0 := by
      dsimp only [R_a]; rw [hNotFin]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hη1_f : η 1 = 0 := by
        ext b; dsimp only [η]; apply Finset.sum_eq_zero; intro j hj
        have hle1 : tFinal j ≤ 1 := (htF_end j hj).2.trans (by linarith only [div_nonneg (Real.rpow_nonneg hT_pos.le (-25 : ℝ)) hnb_pos.le])
        rw [ite_eq_left hle1, (hqBand_01 j hj).2, sub_self, zero_mul]
      rw [hη1_f, hatInterpDyadic_at_one, hη0_0, sub_self]
    let contPart : ℝ → Fin data.k → ℝ := fun x b =>
      -(∑ j ∈ bandCols, qBand j x * data.Z b j) - hatInterpDyadic j_e η0 x b
    refine ⟨hR0, hR1, contPart, fun x _ _ b => ?_, fun x y hx0 hxy hy1 => ?_⟩
    · dsimp only [R_a, η, contPart]; rw [hNotFin]; simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]
      have hsub : ∑ j ∈ bandCols, ((if tFinal j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j =
          (∑ j ∈ bandCols, (if tFinal j ≤ x then (1 : ℝ) else 0) * data.Z b j) -
          (∑ j ∈ bandCols, qBand j x * data.Z b j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]; ring
    · -- `l2Norm (contPart y - contPart x) ≤ T^{15} * (n_b + 1 / h_e) * (y - x)`:
      have hdiff_eq : contPart y - contPart x =
          (-(fun b => ∑ j ∈ bandCols, (qBand j y - qBand j x) * data.Z b j)) +
          (-(hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x)) := by
        ext b; dsimp only [contPart]; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        have hqsub : ∑ j ∈ bandCols, (qBand j y - qBand j x) * data.Z b j =
            (∑ j ∈ bandCols, qBand j y * data.Z b j) - ∑ j ∈ bandCols, qBand j x * data.Z b j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hqsub]; ring
      have hQ_lip : l2Norm (fun b => ∑ j ∈ bandCols, (qBand j y - qBand j x) * data.Z b j) ≤
          (bandT q) ^ (15 : ℝ) * (n_b : ℝ) * (y - x) := by
        have hl1 : ∑ j ∈ bandCols, |qBand j y - qBand j x| ≤ 2 * (n_b : ℝ) * (y - x) := by
          calc ∑ j ∈ bandCols, |qBand j y - qBand j x|
              ≤ ∑ _j ∈ bandCols, (2 * (y - x)) := Finset.sum_le_sum fun j hj => hqBand_lip j hj x y hx0 hxy hy1
            _ = 2 * (n_b : ℝ) * (y - x) := by simp [n_b]; ring
        have hcoef : 2 * (4 * bandT q * Real.sqrt (q : ℝ)) ≤ (bandT q) ^ (15 : ℝ) := by
          have h8 : (8 : ℝ) ≤ bandT q := (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big
          have hqT : Real.sqrt (q : ℝ) ≤ bandT q :=
            (sqrt_le_of_one_le (by linarith only [hq_big])).trans (by simpa using hHier.1 1 (by norm_num) (by norm_num))
          calc 2 * (4 * bandT q * Real.sqrt (q : ℝ)) = 8 * bandT q * Real.sqrt (q : ℝ) := by ring
            _ ≤ bandT q * bandT q * bandT q := mul_le_mul (mul_le_mul_of_nonneg_right h8 hT_pos.le) hqT (Real.sqrt_nonneg _) (by positivity)
            _ = (bandT q) ^ (3 : ℝ) := by rw [← pow_two, ← pow_succ, ← Real.rpow_natCast]; norm_num
            _ ≤ (bandT q) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
        calc l2Norm _ ≤ (∑ j ∈ bandCols, |qBand j y - qBand j x|) * (4 * bandT q * Real.sqrt (q : ℝ)) := hZ_comb_l2 bandCols _
          _ ≤ (2 * (n_b : ℝ) * (y - x)) * (4 * bandT q * Real.sqrt (q : ℝ)) := mul_le_mul_of_nonneg_right hl1 (by positivity)
          _ = (2 * (4 * bandT q * Real.sqrt (q : ℝ))) * (n_b : ℝ) * (y - x) := by ring
          _ ≤ (bandT q) ^ (15 : ℝ) * (n_b : ℝ) * (y - x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hnb_pos.le) (by linarith only [hxy])
      -- Lipschitz bound on `hatInterpDyadic j_e η0`: `≤ 2 * T^{12} / h_e * (y - x)`!
      have hI_lip : l2Norm (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x) ≤
          (bandT q) ^ (15 : ℝ) * (1 / h_e) * (y - x) := by
        have hI_cell_lip : ∀ (c : Fin (2 ^ j_e)) (a b : ℝ),
            dyadicNode j_e c ≤ a → a ≤ b → b ≤ dyadicNode j_e c + h_e →
            l2Norm (hatInterpDyadic j_e η0 b - hatInterpDyadic j_e η0 a) ≤
              (2 * (bandT q) ^ (12 : ℝ) / h_e) * (b - a) := fun c a b hua hab hbv => by
          have hu0 : 0 ≤ dyadicNode j_e c := by dsimp only [dyadicNode]; positivity
          have hv1 : dyadicNode j_e c + h_e ≤ 1 := by
            have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
            have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
            have hc1 : (c.1 : ℝ) + 1 ≤ (2 ^ j_e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.2
            dsimp only [dyadicNode]; rw [hh, ← add_div, div_le_one hpow_pos]; exact hc1
          have hlin : ∀ t : ℝ, dyadicNode j_e c ≤ t → t ≤ dyadicNode j_e c + h_e →
              hatInterpDyadic j_e η0 t =
                (1 - (t - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c) +
                ((t - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c + h_e) := fun t hut htv => by
            by_cases ht_eq_v : t = dyadicNode j_e c + h_e
            · rw [ht_eq_v, add_sub_cancel_left, div_self hhe_pos.ne', sub_self, zero_smul, one_smul, zero_add]
              by_cases hlast : c.1 + 1 < 2 ^ j_e
              · have hv_node : dyadicNode j_e c + h_e = dyadicNode j_e ⟨c.1 + 1, hlast⟩ := by
                  have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                  dsimp only [dyadicNode]; rw [hh]; push_cast; rw [← add_div]
                rw [hv_node]; exact hatInterpDyadic_at_node j_e η0 ⟨c.1 + 1, hlast⟩
              · have hv_eq1 : dyadicNode j_e c + h_e = 1 := by
                  have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                  have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                  have hc_eq : c.1 + 1 = 2 ^ j_e := by have := c.2; omega
                  dsimp only [dyadicNode]; rw [hh, ← add_div, show (c.1 : ℝ) + 1 = (2 ^ j_e : ℝ) by exact_mod_cast hc_eq, div_self hpow_pos.ne']
                rw [hv_eq1, hatInterpDyadic_at_one, hη0_0, hη0_1]
            · have ht_lt_v : t < dyadicNode j_e c + h_e := lt_of_le_of_ne htv ht_eq_v
              have ht_lt1 : t < 1 := lt_of_lt_of_le ht_lt_v hv1
              have hci := hatInterpDyadic_eq_cell_unit j_e (f := η0) (hη0_0.trans hη0_1.symm) (hu0.trans hut) ht_lt1
              have hlc : leftCellIdx j_e t = c := by
                have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                apply Fin.ext
                have h1 : (leftCellIdx j_e t).1 < c.1 + 1 := by
                  have := lt_of_le_of_lt hci.2.1 ht_lt_v; dsimp only [dyadicNode] at this; rw [hh, ← add_div, div_lt_div_iff_of_pos_right hpow_pos] at this; exact_mod_cast this
                have h2 : c.1 < (leftCellIdx j_e t).1 + 1 := by
                  have hlt_c := lt_of_le_of_lt hut hci.2.2.1
                  change dyadicNode j_e c < dyadicNode j_e (leftCellIdx j_e t) + h_e at hlt_c
                  dsimp only [dyadicNode] at hlt_c; rw [hh, ← add_div, div_lt_div_iff_of_pos_right hpow_pos] at hlt_c; exact_mod_cast hlt_c
                omega
              have hθ_eq : cellFrac j_e t = (t - dyadicNode j_e c) / h_e := by
                have h := hci.2.2.2.2.2.2.1; rw [hlc] at h
                have h' : t - dyadicNode j_e c = cellFrac j_e t * h_e := by dsimp only [h_e]; linarith only [h]
                rw [h', mul_div_cancel_right₀ _ hhe_pos.ne']
              have hval := hci.2.2.2.2.2.2.2; rw [hlc, hθ_eq] at hval; exact hval
          rw [hlin b (hua.trans hab) hbv, hlin a hua (hab.trans hbv)]
          have hdiff : ((1 - (b - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c) +
                ((b - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c + h_e)) -
              ((1 - (a - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c) +
                ((a - dyadicNode j_e c) / h_e) • η0 (dyadicNode j_e c + h_e)) =
              ((b - a) / h_e) • (η0 (dyadicNode j_e c + h_e) - η0 (dyadicNode j_e c)) := by
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hhe_pos.ne']; ring
          rw [hdiff, l2Norm_smul, abs_of_nonneg (div_nonneg (by linarith only [hab]) hhe_pos.le)]
          have hnorm_diff : l2Norm (η0 (dyadicNode j_e c + h_e) - η0 (dyadicNode j_e c)) ≤ 2 * (bandT q) ^ (12 : ℝ) := by
            have h1 := (ht0_raw (dyadicNode j_e c + h_e) (by linarith only [hu0, hhe_pos]) hv1).1
            have h2 := (ht0_raw (dyadicNode j_e c) hu0 (by linarith only [hv1, hhe_pos])).1
            rw [sub_eq_add_neg]; exact (l2Norm_add_le _ _).trans (by rw [l2Norm_neg]; linarith only [h1, h2])
          calc ((b - a) / h_e) * l2Norm _ ≤ ((b - a) / h_e) * (2 * (bandT q) ^ (12 : ℝ)) :=
                mul_le_mul_of_nonneg_left hnorm_diff (div_nonneg (by linarith only [hab]) hhe_pos.le)
            _ = (2 * (bandT q) ^ (12 : ℝ) / h_e) * (b - a) := by ring
        have hI_raw_lip : l2Norm (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x) ≤
            (2 * (bandT q) ^ (12 : ℝ) / h_e) * (y - x) := by
          by_cases hgap : h_e ≤ y - x
          · have hIbd : ∀ t : ℝ, l2Norm (hatInterpDyadic j_e η0 t) ≤ (bandT q) ^ (12 : ℝ) := fun t => by
              unfold hatInterpDyadic
              calc l2Norm (∑ k : Fin (2 ^ j_e), hatWeight j_e t k • η0 (dyadicNode j_e k))
                  ≤ ∑ k : Fin (2 ^ j_e), l2Norm (hatWeight j_e t k • η0 (dyadicNode j_e k)) := l2Norm_sum_le _ _
                _ ≤ ∑ k : Fin (2 ^ j_e), hatWeight j_e t k * (bandT q) ^ (12 : ℝ) := Finset.sum_le_sum fun k _ => by
                    rw [l2Norm_smul, abs_of_nonneg (hatWeight_nonneg j_e t k)]
                    have hk0 : 0 ≤ dyadicNode j_e k := by dsimp only [dyadicNode]; positivity
                    have hk1 : dyadicNode j_e k ≤ 1 := by
                      dsimp only [dyadicNode]; exact (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt k.2)
                    exact mul_le_mul_of_nonneg_left (ht0_raw _ hk0 hk1).1 (hatWeight_nonneg j_e t k)
                _ = (bandT q) ^ (12 : ℝ) := by rw [← Finset.sum_mul, hatWeight_sum_one, one_mul]
            have htri : l2Norm (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x) ≤ 2 * (bandT q) ^ (12 : ℝ) := by
              rw [sub_eq_add_neg]; exact (l2Norm_add_le _ _).trans (by rw [l2Norm_neg]; linarith only [hIbd y, hIbd x])
            have h1 : (1 : ℝ) ≤ (y - x) / h_e := (one_le_div hhe_pos).mpr hgap
            calc l2Norm _ ≤ 2 * (bandT q) ^ (12 : ℝ) * 1 := by linarith only [htri]
              _ ≤ 2 * (bandT q) ^ (12 : ℝ) * ((y - x) / h_e) := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (2 * (bandT q) ^ (12 : ℝ) / h_e) * (y - x) := by ring
          · push Not at hgap
            by_cases hx_eq1 : x = 1
            · have hy_eq1 : y = 1 := le_antisymm hy1 (hx_eq1 ▸ hxy)
              rw [hx_eq1, hy_eq1, sub_self, l2Norm_zero, sub_self, mul_zero]
            · have hx_lt1 : x < 1 := lt_of_le_of_ne (hxy.trans hy1) hx_eq1
              let c := leftCellIdx j_e x
              have hci := hatInterpDyadic_eq_cell_unit j_e (f := η0) (hη0_0.trans hη0_1.symm) hx0 hx_lt1
              by_cases hy_in : y ≤ dyadicNode j_e c + h_e
              · exact hI_cell_lip c x y hci.2.1 hxy hy_in
              · push Not at hy_in
                -- `y` lies in the adjacent cell `c + 1` (since `y - x < h_e`)!
                have hnext_lt : c.1 + 1 < 2 ^ j_e := by
                  by_contra hge; push Not at hge
                  have hv_eq1 : dyadicNode j_e c + h_e = 1 := by
                    have hpow_pos : (0 : ℝ) < (2 ^ j_e : ℝ) := by positivity
                    have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                    have hc_eq : c.1 + 1 = 2 ^ j_e := by have := c.2; omega
                    dsimp only [dyadicNode]; rw [hh, ← add_div, show (c.1 : ℝ) + 1 = (2 ^ j_e : ℝ) by exact_mod_cast hc_eq, div_self hpow_pos.ne']
                  linarith only [hy_in, hy1, hv_eq1]
                let c' : Fin (2 ^ j_e) := ⟨c.1 + 1, hnext_lt⟩
                have hv_eq : dyadicNode j_e c + h_e = dyadicNode j_e c' := by
                  have hh : h_e = 1 / (2 ^ j_e : ℝ) := by dsimp only [h_e]; rw [zpow_neg, zpow_natCast, one_div]
                  dsimp only [c', dyadicNode]; rw [hh]; push_cast; rw [← add_div]
                have hsplit : hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x =
                    (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 (dyadicNode j_e c')) +
                    (hatInterpDyadic j_e η0 (dyadicNode j_e c') - hatInterpDyadic j_e η0 x) := by abel
                rw [hsplit]
                have h1 := hI_cell_lip c' (dyadicNode j_e c') y le_rfl (by linarith only [hy_in, hv_eq]) (by linarith only [hci.2.2.1, hgap, hv_eq])
                have h2 := hI_cell_lip c x (dyadicNode j_e c') hci.2.1 (by linarith only [hci.2.2.1, hv_eq]) (by linarith only [hv_eq])
                calc l2Norm _ ≤ l2Norm (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 (dyadicNode j_e c')) +
                      l2Norm (hatInterpDyadic j_e η0 (dyadicNode j_e c') - hatInterpDyadic j_e η0 x) := l2Norm_add_le _ _
                  _ ≤ (2 * (bandT q) ^ (12 : ℝ) / h_e) * (y - dyadicNode j_e c') +
                      (2 * (bandT q) ^ (12 : ℝ) / h_e) * (dyadicNode j_e c' - x) := add_le_add h1 h2
                  _ = (2 * (bandT q) ^ (12 : ℝ) / h_e) * (y - x) := by ring
        have hcoef2 : 2 * (bandT q) ^ (12 : ℝ) ≤ (bandT q) ^ (15 : ℝ) := by
          have h2T : (2 : ℝ) ≤ (bandT q) ^ (3 : ℝ) :=
            ((by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big).trans
              ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
          calc 2 * (bandT q) ^ (12 : ℝ) ≤ (bandT q) ^ (3 : ℝ) * (bandT q) ^ (12 : ℝ) := mul_le_mul_of_nonneg_right h2T (by positivity)
            _ = (bandT q) ^ (15 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        calc l2Norm _ ≤ (2 * (bandT q) ^ (12 : ℝ) / h_e) * (y - x) := hI_raw_lip
          _ = (2 * (bandT q) ^ (12 : ℝ)) * (1 / h_e) * (y - x) := by ring
          _ ≤ (bandT q) ^ (15 : ℝ) * (1 / h_e) * (y - x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef2 (by positivity)) (by linarith only [hxy])
      -- Combine `hQ_lip` and `hI_lip`: wait `T^{15}` in both gives `2 * T^{15}`? No, BOTH `hQ_lip` and `hI_lip`
      -- actually fit inside `(1/2) * T^{15}`! Let's check: `2 * 4 T √q ≤ T^3 ≤ (1/2) T^{15}` and `2 * T^{12} ≤ (1/2) T^{15}`!
      -- Wait: `hQ_lip` multiplies `n_b` and `hI_lip` multiplies `1 / h_e`, so their SUM ALREADY equals
      -- `T^{15} * (n_b + 1 / h_e) * (y - x)` WITHOUT ANY FACTOR OF 2!!
      rw [hdiff_eq]
      calc l2Norm _ ≤ l2Norm (-(fun b => ∑ j ∈ bandCols, (qBand j y - qBand j x) * data.Z b j)) +
            l2Norm (-(hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x)) := l2Norm_add_le _ _
        _ = l2Norm (fun b => ∑ j ∈ bandCols, (qBand j y - qBand j x) * data.Z b j) +
            l2Norm (hatInterpDyadic j_e η0 y - hatInterpDyadic j_e η0 x) := by rw [l2Norm_neg, l2Norm_neg]
        _ ≤ (bandT q) ^ (15 : ℝ) * (n_b : ℝ) * (y - x) + (bandT q) ^ (15 : ℝ) * (1 / h_e) * (y - x) :=
            add_le_add hQ_lip hI_lip
        _ = (bandT q) ^ (15 : ℝ) * ((n_b : ℝ) + 1 / h_e) * (y - x) := by ring

/-! ### Part 4: Whole-Subdivision Rough Bounds & Residual `d_v(t)` (`eq:nodeidentity`, Section 11.4) -/

/-- **Whole-Subdivision Rough Bounds & Residual Theorem (`subdivision_rough_and_residual`, Section 11.4)**:
given a subdivision at dimension `q` (`IsLargeBandDim q`) with radius-2 basis `(coord, S)`
(`‖S c‖_* ≤ 2 √q |c|_2`), `Ymat` (`|Ymat *ᵥ z|_2 ≤ 2 q |z|_2`), `data : TwoClassExtraction`,
`D : BandDecomp data` (`D.numBands ≤ 3 * data.k + 2`), final marks `t : Fin n → ℝ`,
band-modified profiles `qBand` implementing total actions `cActTot : ℝ → Fin data.k → ℝ` with
per-band implementation defect `≤ M^{-1100} * T^{104}`, and per-band final raw bounds (`T^{14}`,
`q^{2 C_0 + 120}`, `T^{14} p^{12}`) + per-band spacing `≥ T^{-25}/n_β` + cross-band avoidance:
proves simultaneously:
1. Exact decomposition `S (∑ j, (1_{t j ≤ x} - q_in j x) • X j) = S (Ymat *ᵥ cActTot x) + S (Ymat *ᵥ ∑ β, η_β x) + d_v x`
   with `extStarNorm E (d_v x) ≤ 1` (`l2Norm E_res ≤ q^{-A_band / 2}` and `l2Norm implErr ≤ M^{-1000}`);
2. `extStarNorm E (S (∑ j, (1_{t j ≤ x} - q_in j x) • X j)) ≤ (bandT q) ^ (160 : ℝ)` (when `l2Norm (cActTot x) ≤ T^{104}`);
3. First rough bound: auxiliary row `p` error against `q_in` is `≤ (bandT q) ^ (150 : ℝ) * p^{12}`;
4. Second rough bound: global spacing & endpoint margins of `t` are `≥ (bandT q) ^ (-40 : ℝ) / n`;
5. Third rough bound: for any distinguished subset `distSet` (size `m`) whose members lie in bands of size
   `≤ 8 * M^{W + 1} * m`, every closed interval `[u, u + w]` with `m * w ≤ D(q)^{-1}` contains `≤ 1` mark of `distSet`! -/
theorem subdivision_rough_and_residual {d m q n : ℕ} (hq : IsLargeBandDim q) (hn : 1 ≤ n)
    (E : ExtSpace d m) {H : Submodule ℝ (Fin m → ℝ)}
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (hk_le : data.k ≤ 2 * q)
    (D : BandDecomp data)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hS_mem : ∀ c, S c ∈ H)
    (hS_norm : ∀ c, extStarNorm E (S c) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm c)
    (Ymat : Matrix (Fin q) (Fin data.k) ℝ)
    (hY_eq : ∀ c a, Ymat c a = ∑ l : Fin n, X l c * data.R l a)
    (hY_op : ∀ z : Fin data.k → ℝ, l2Norm (Ymat.mulVec z) ≤ 2 * (q : ℝ) * l2Norm z)
    (q_in : Fin n → ℝ → ℝ)
    (qBand : Fin n → ℝ → ℝ)
    (cActTot : ℝ → Fin data.k → ℝ)
    (hcAct_bd : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → l2Norm (cActTot x) ≤ (bandT q) ^ (104 : ℝ))
    (t : Fin n → ℝ)
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ p j, |a_aux p j| ≤ 1)
    -- Per-band implementation & control `ℓ¹` bounds:
    (hImpl_Z : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      l2Norm (fun b : Fin data.k => (∑ j : Fin n, (qBand j x - q_in j x) * data.Z b j) - cActTot x b) ≤
        (bandM q) ^ (-1000 : ℝ))
    (hImpl_E0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ row : Fin q,
      |∑ j : Fin n, (qBand j x - q_in j x) * (data.E row j / (2 * Real.sqrt (q : ℝ) * bandEps q))| ≤ 1)
    (hImpl_l1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∑ j : Fin n, |qBand j x - q_in j x| ≤ (bandT q) ^ (140 : ℝ))
    -- Per-band final raw bounds (`T^{14}`, `q^{2 C_0 + 120}`, `T^{14} p^{12}`):
    (hBand_raw : ∀ (β : Fin D.numBands) (x : ℝ), 0 ≤ x → x ≤ 1 →
      let B := Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups
      let E0 : Fin q → Fin n → ℝ := fun row j => data.E row j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      l2Norm (fun b : Fin data.k => ∑ j ∈ B, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) ≤ (bandT q) ^ (14 : ℝ) ∧
      (∀ row : Fin q, |∑ j ∈ B, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j| ≤ (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) ∧
      (∀ p : ℕ+, |∑ j ∈ B, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤ (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ 12))
    -- Per-band spacing & cross-band avoidance:
    (hBand_sep : ∀ (β : Fin D.numBands),
      let B := Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups
      (∀ j ∈ B, (bandT q) ^ (-25 : ℝ) / (B.card : ℝ) ≤ t j ∧ t j ≤ 1 - (bandT q) ^ (-25 : ℝ) / (B.card : ℝ)) ∧
      (∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ → (bandT q) ^ (-25 : ℝ) / (B.card : ℝ) ≤ |t j₁ - t j₂|) ∧
      (∀ β' : Fin D.numBands, β'.1 < β.1 → ∀ j ∈ B, ∀ j' : Fin n, data.groupOf j' ∈ (D.bands β').groups →
        (bandT q) ^ (-25 : ℝ) / (B.card : ℝ) ≤ |t j - t j'|)) :
    let E_res : ℝ → Fin q → ℝ := fun x row => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.E row j
    let implErr : ℝ → Fin data.k → ℝ := fun x b => (∑ j : Fin n, (qBand j x - q_in j x) * data.Z b j) - cActTot x b
    let d_v : ℝ → Fin m → ℝ := fun x => S (E_res x) + S (Ymat.mulVec (implErr x))
    let η_tot : ℝ → Fin data.k → ℝ := fun x b => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j
    -- (1) Exact `eq:nodeidentity` residual `d_v` & `‖D_v‖_* ≤ T^{160}`:
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      d_v x ∈ H ∧
      S (fun row => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row) =
        S (Ymat.mulVec (cActTot x)) + S (Ymat.mulVec (η_tot x)) + d_v x ∧
      l2Norm (E_res x) ≤ (q : ℝ) ^ (-(A_band : ℝ) / 2) ∧
      extStarNorm E (d_v x) ≤ 1 ∧
      extStarNorm E (S (fun row => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row)) ≤ (bandT q) ^ (160 : ℝ)) ∧
    -- (2) First rough bound (auxiliary rows `≤ T^{150} p^{12}`):
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * a_aux p j| ≤ (bandT q) ^ (150 : ℝ) * (p.1 : ℝ) ^ 12) ∧
    -- (3) Second rough bound (spacing & margins `≥ T^{-40} / n`):
    (∀ j : Fin n, (bandT q) ^ (-40 : ℝ) / (n : ℝ) ≤ t j ∧ t j ≤ 1 - (bandT q) ^ (-40 : ℝ) / (n : ℝ)) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → (bandT q) ^ (-40 : ℝ) / (n : ℝ) ≤ |t j₁ - t j₂|) ∧
    -- (4) Third rough bound (distinguished subset count `≤ 1` when `m * w ≤ D(q)^{-1}`):
    (∀ (distSet : Finset (Fin n)),
      (∀ j ∈ distSet, ∀ β : Fin D.numBands, data.groupOf j ∈ (D.bands β).groups →
        (((Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands β).groups).card : ℝ) ≤
          8 * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ))) →
      ∀ u w : ℝ, 0 ≤ w → (distSet.card : ℝ) * w ≤ (bandD q) ^ (-1 : ℝ) →
        (distSet.filter fun j => u ≤ t j ∧ t j ≤ u + w).card ≤ 1) := by
  classical
  intro E_res implErr d_v η_tot
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    have h3 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have hLr : (2 ^ 30 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast hL
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
      linarith only [hLr, h12]
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans h1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hT_big : (2 : ℝ) ^ (100 : ℕ) ≤ bandT q := bandT_ge_two_pow_100 hq
  have hT_gt1 : 1 < bandT q := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith only [h2, hT_big]
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  -- Band partition of `Fin n`: every `j : Fin n` belongs to a unique `β : Fin D.numBands`!
  let bandOf : Fin n → Fin D.numBands := fun j => D.bandOf (data.groupOf j)
  have hbandOf_mem : ∀ j : Fin n, data.groupOf j ∈ (D.bands (bandOf j)).groups := fun j =>
    D.mem_bandOf (data.groupOf j)
  have hbandOf_eq : ∀ j β, data.groupOf j ∈ (D.bands β).groups ↔ bandOf j = β := fun j β => by
    constructor
    · intro hmem; by_contra hne
      exact Finset.disjoint_left.mp (D.band_disj _ _ hne) (hbandOf_mem j) hmem
    · rintro rfl; exact hbandOf_mem j
  have hsum_bands : ∀ {E' : Type} [AddCommGroup E'] (f : Fin n → E'),
      ∑ j : Fin n, f j = ∑ β : Fin D.numBands, ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups), f j := fun f => by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin D.numBands)))
      (g := bandOf) (fun _ _ => Finset.mem_univ _) f).symm
    rw [h1]; refine Finset.sum_congr rfl fun β _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbandOf_eq]
  -- Number of bands `D.numBands ≤ data.m ≤ 3 * data.k + 2 ≤ 6 * q + 2 ≤ 8 * q`:
  have hnumB_le : D.numBands ≤ 8 * q := by
    have hdisj : (Finset.univ : Finset (Fin D.numBands)).card ≤ data.m := by
      have hnon : ∀ β : Fin D.numBands, ∃ g : Fin data.m, g ∈ (D.bands β).groups := fun β => (D.bands β).groups_nonempty
      choose gOf hgOf using hnon
      have hinj : Function.Injective gOf := fun β₁ β₂ heq => by
        by_contra hne; exact Finset.disjoint_left.mp (D.band_disj _ _ hne) (hgOf β₁) (heq ▸ hgOf β₂)
      have hcard := Fintype.card_le_of_injective gOf hinj
      simpa using hcard
    have hm_le := data.m_le
    simp only [Finset.card_univ, Fintype.card_fin] at hdisj
    omega
  have hnumB_R : (D.numBands : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast hnumB_le
  -- Bound `l2Norm (η_tot x) ≤ (8 * q) * T^{14}`:
  have hηtot_bd : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → l2Norm (η_tot x) ≤ 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) := fun x hx0 hx1 => by
    have hrew : η_tot x = ∑ β : Fin D.numBands,
        (fun b : Fin data.k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups),
          ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) := by
      ext b; dsimp only [η_tot]; rw [Finset.sum_apply, hsum_bands]
    rw [hrew]
    calc l2Norm _ ≤ ∑ β : Fin D.numBands, l2Norm (fun b : Fin data.k =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups),
            ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) := l2Norm_sum_le _ _
      _ ≤ ∑ _β : Fin D.numBands, (bandT q) ^ (14 : ℝ) := Finset.sum_le_sum fun β _ => (hBand_raw β x hx0 hx1).1
      _ = (D.numBands : ℝ) * (bandT q) ^ (14 : ℝ) := by simp
      _ ≤ 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) := mul_le_mul_of_nonneg_right hnumB_R (by positivity)
  refine ⟨fun x hx0 hx1 => ?_, fun x hx0 hx1 p => ?_, fun j => ?_, fun j₁ j₂ hne => ?_, fun distSet hdist u w hw hmw => ?_⟩
  · -- **(1) Exact identity, `E_res ≤ q^{-A/2}`, `‖d_v‖_* ≤ 1`, `‖D_v‖_* ≤ T^{160}`**:
    have hdv_mem : d_v x ∈ H := H.add_mem (hS_mem _) (hS_mem _)
    have hid : S (fun row => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row) =
        S (Ymat.mulVec (cActTot x)) + S (Ymat.mulVec (η_tot x)) + d_v x := by
      dsimp only [d_v]
      rw [← map_add, ← map_add, ← map_add]
      congr 1; ext row
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, E_res, implErr, η_tot]
      have hfac : ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row =
          (∑ a : Fin data.k, Ymat row a * ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.Z a j) +
          ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.E row j := by
        have h1 : ∀ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row =
            (∑ a : Fin data.k, Ymat row a * (((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.Z a j)) +
            ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.E row j := fun j => by
          rw [data.factor j row, mul_add, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [← hY_eq row a]; ring
        simp_rw [h1, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      rw [hfac]
      have hY_sum : (∑ a : Fin data.k, Ymat row a * cActTot x a) +
            (∑ a : Fin data.k, Ymat row a * ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z a j) +
            (∑ a : Fin data.k, Ymat row a * ((∑ j : Fin n, (qBand j x - q_in j x) * data.Z a j) - cActTot x a)) =
          ∑ a : Fin data.k, Ymat row a * ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.Z a j := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsplit : ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * data.Z a j =
            (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z a j) +
            (∑ j : Fin n, (qBand j x - q_in j x) * data.Z a j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]; ring
      linarith only [hY_sum]
    -- `l2Norm (E_res x) ≤ q^{-A_band / 2}`:
    have hEres_bd : l2Norm (E_res x) ≤ (q : ℝ) ^ (-(A_band : ℝ) / 2) := by
      have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by unfold bandEps; positivity
      have hcoord : ∀ row : Fin q, |E_res x row| ≤
          (2 * Real.sqrt (q : ℝ) * bandEps q) * (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1) := fun row => by
        let E0 : Fin q → Fin n → ℝ := fun r j => data.E r j / (2 * Real.sqrt (q : ℝ) * bandEps q)
        have hrew : E_res x row = (2 * Real.sqrt (q : ℝ) * bandEps q) *
            ((∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j) +
              (∑ j : Fin n, (qBand j x - q_in j x) * E0 row j)) := by
          have hne_eps : bandEps q ≠ 0 := by unfold bandEps; positivity
          dsimp only [E_res, E0]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hden_pos.ne', hne_eps]; ring
        rw [hrew, abs_mul, abs_of_pos hden_pos]
        have h1 : |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j| ≤
            8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) := by
          rw [hsum_bands]
          calc |∑ β : Fin D.numBands, _|
              ≤ ∑ β : Fin D.numBands, |∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups),
                  ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 row j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _β : Fin D.numBands, (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) :=
                Finset.sum_le_sum fun β _ => (hBand_raw β x hx0 hx1).2.1 row
            _ = (D.numBands : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) := by simp
            _ ≤ 8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) := mul_le_mul_of_nonneg_right hnumB_R (by positivity)
        have h2 := hImpl_E0 x hx0 hx1 row
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hden_pos.le
      have hfactor : Real.sqrt (q : ℝ) * ((2 * Real.sqrt (q : ℝ) * bandEps q) *
          (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1)) ≤ (q : ℝ) ^ (-(A_band : ℝ) / 2) := by
        have h1 : 8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1 ≤ (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ) := by
          have h9 : (9 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
          have h1p : (1 : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) :=
            one_le_mul_of_one_le_of_one_le (by linarith only [hq_big]) (one_le_pow₀ (by linarith only [hq_big]))
          calc 8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1
              ≤ 9 * ((q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) := by linarith only [h1p]
            _ ≤ (q : ℝ) * ((q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ)) := mul_le_mul_of_nonneg_right h9 (by positivity)
            _ = (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ) := by rw [← pow_succ', ← pow_succ']
        have h2 : 2 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ) ≤ (q : ℝ) ^ ((A_band : ℝ) / 2) := by
          have h2q : (2 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
          calc 2 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ)
              ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2q hq_pos.le) (by positivity)
            _ = (q : ℝ) ^ (2 * C_prior_exp + 124 : ℕ) := by rw [mul_assoc, ← pow_succ', ← pow_succ']
            _ = (q : ℝ) ^ ((2 * C_prior_exp + 124 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (q : ℝ) ^ ((A_band : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_big])
                (by unfold C_prior_exp A_band; norm_num)
        have hrt : Real.sqrt (q : ℝ) * (2 * Real.sqrt (q : ℝ) * bandEps q) = 2 * (q : ℝ) * bandEps q := by
          have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
          calc Real.sqrt (q : ℝ) * (2 * Real.sqrt (q : ℝ) * bandEps q)
              = 2 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * bandEps q := by ring
            _ = 2 * (q : ℝ) * bandEps q := by rw [hsq]
        calc Real.sqrt (q : ℝ) * ((2 * Real.sqrt (q : ℝ) * bandEps q) *
              (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1))
            = bandEps q * (2 * (q : ℝ) * (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1)) := by
              rw [← mul_assoc, hrt]; ring
          _ ≤ bandEps q * (2 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 122 : ℕ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by unfold bandEps; positivity)
          _ ≤ bandEps q * (q : ℝ) ^ ((A_band : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 (by unfold bandEps; positivity)
          _ = (q : ℝ) ^ (-(A_band : ℝ) / 2) := by unfold bandEps; rw [← Real.rpow_add hq_pos]; congr 1; ring
      have hsq : l2NormSq (E_res x) ≤ ((q : ℝ) ^ (-(A_band : ℝ) / 2)) ^ 2 := by
        unfold l2NormSq
        calc ∑ row : Fin q, (E_res x row) ^ 2
            ≤ ∑ _row : Fin q, ((2 * Real.sqrt (q : ℝ) * bandEps q) *
                (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1)) ^ 2 :=
              Finset.sum_le_sum fun row _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord row) 2
          _ = (Real.sqrt (q : ℝ) * ((2 * Real.sqrt (q : ℝ) * bandEps q) *
                (8 * (q : ℝ) * (q : ℝ) ^ (2 * C_prior_exp + 120 : ℕ) + 1))) ^ 2 := by
              simp [mul_pow, Real.sq_sqrt hq_pos.le]
          _ ≤ ((q : ℝ) ^ (-(A_band : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hfactor 2
      unfold l2Norm; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    -- `extStarNorm E (d_v x) ≤ 1`:
    have hdv_norm : extStarNorm E (d_v x) ≤ 1 := by
      have h1 : extStarNorm E (S (E_res x)) ≤ 1 / 2 := by
        have hqA : 4 * Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ ((A_band : ℝ) / 2) := by
          have h4 : 4 * Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
            have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := sqrt_le_of_one_le (by linarith only [hq_big])
            nlinarith only [hrt, hq_big]
          exact h4.trans ((Real.rpow_natCast (q : ℝ) 2).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_big]) (by unfold A_band; norm_num)))
        calc extStarNorm E (S (E_res x)) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm (E_res x) := hS_norm _
          _ ≤ 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-(A_band : ℝ) / 2) := mul_le_mul_of_nonneg_left hEres_bd (by positivity)
          _ = (1 / 2 : ℝ) * ((4 * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (-(A_band : ℝ) / 2)) := by ring
          _ ≤ (1 / 2 : ℝ) * ((q : ℝ) ^ ((A_band : ℝ) / 2) * (q : ℝ) ^ (-(A_band : ℝ) / 2)) := by gcongr
          _ = 1 / 2 := by rw [← Real.rpow_add hq_pos, show (A_band : ℝ) / 2 + -(A_band : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
      have h2 : extStarNorm E (S (Ymat.mulVec (implErr x))) ≤ 1 / 2 := by
        have hqM : 8 * (q : ℝ) ^ (2 : ℕ) ≤ (bandM q) ^ (1000 : ℝ) := by
          have h8 : 8 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            calc 8 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (2 : ℕ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hq_big]) (sq_nonneg _)
              _ = (q : ℝ) ^ (3 : ℕ) := by ring
          exact h8.trans ((hHier.1 3 (by norm_num) (by norm_num)).trans
            ((by simpa using hHier.2.1 1 (by norm_num) (by norm_num) : bandT q ≤ bandM q).trans
              ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
        have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := sqrt_le_of_one_le (by linarith only [hq_big])
        calc extStarNorm E (S (Ymat.mulVec (implErr x)))
            ≤ 2 * Real.sqrt (q : ℝ) * l2Norm (Ymat.mulVec (implErr x)) := hS_norm _
          _ ≤ 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm (implErr x)) := mul_le_mul_of_nonneg_left (hY_op _) (by positivity)
          _ ≤ 2 * (q : ℝ) * (2 * (q : ℝ) * (bandM q) ^ (-1000 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrt (by norm_num))
                (mul_le_mul_of_nonneg_left (hImpl_Z x hx0 hx1) (by positivity))
                (mul_nonneg (by positivity) (l2Norm_nonneg _)) (by positivity)
          _ = (1 / 2 : ℝ) * ((8 * (q : ℝ) ^ (2 : ℕ)) * (bandM q) ^ (-1000 : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * ((bandM q) ^ (1000 : ℝ) * (bandM q) ^ (-1000 : ℝ)) := by gcongr
          _ = 1 / 2 := by rw [← Real.rpow_add hM_pos]; norm_num
      dsimp only [d_v]
      exact ((extStarNorm_props E).2.2.1 _ _).trans (by linarith only [h1, h2])
    -- `extStarNorm E (D_v x) ≤ T^{160}`:
    have hDv_norm : extStarNorm E (S (fun row => ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * X j row)) ≤
        (bandT q) ^ (160 : ℝ) := by
      rw [hid]
      have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := sqrt_le_of_one_le (by linarith only [hq_big])
      have h4q2 : 4 * (q : ℝ) ^ (2 : ℕ) ≤ bandT q := by
        have h1 : 4 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          calc 4 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hq_big]) (sq_nonneg _)
            _ = (q : ℝ) ^ (3 : ℕ) := by ring
        exact h1.trans (hHier.1 3 (by norm_num) (by norm_num))
      have hA : extStarNorm E (S (Ymat.mulVec (cActTot x))) ≤ (bandT q) ^ (105 : ℝ) := by
        calc extStarNorm E (S (Ymat.mulVec (cActTot x)))
            ≤ 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm (cActTot x)) :=
              (hS_norm _).trans (mul_le_mul_of_nonneg_left (hY_op _) (by positivity))
          _ ≤ (4 * (q : ℝ) ^ (2 : ℕ)) * (bandT q) ^ (104 : ℝ) := by
              have h1 := hcAct_bd x hx0 hx1
              calc 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm (cActTot x))
                  ≤ 2 * (q : ℝ) * (2 * (q : ℝ) * (bandT q) ^ (104 : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hrt (by norm_num))
                      (mul_le_mul_of_nonneg_left h1 (by positivity))
                      (mul_nonneg (by positivity) (l2Norm_nonneg _)) (by positivity)
                _ = (4 * (q : ℝ) ^ (2 : ℕ)) * (bandT q) ^ (104 : ℝ) := by ring
          _ ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (104 : ℝ) := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h4q2 (by positivity)
          _ = (bandT q) ^ (105 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have hB : extStarNorm E (S (Ymat.mulVec (η_tot x))) ≤ (bandT q) ^ (16 : ℝ) := by
        have h32q3 : 32 * (q : ℝ) ^ (3 : ℕ) ≤ (bandT q) ^ (2 : ℝ) := by
          have h1 : 32 * (q : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
            calc 32 * (q : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (3 : ℕ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hq_big]) (pow_nonneg hq_pos.le 3)
              _ = (q : ℝ) ^ (4 : ℕ) := by ring
          exact h1.trans ((hHier.1 4 (by norm_num) (by norm_num)).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))))
        calc extStarNorm E (S (Ymat.mulVec (η_tot x)))
            ≤ 2 * Real.sqrt (q : ℝ) * (2 * (q : ℝ) * l2Norm (η_tot x)) :=
              (hS_norm _).trans (mul_le_mul_of_nonneg_left (hY_op _) (by positivity))
          _ ≤ 2 * (q : ℝ) * (2 * (q : ℝ) * (8 * (q : ℝ) * (bandT q) ^ (14 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrt (by norm_num))
                (mul_le_mul_of_nonneg_left (hηtot_bd x hx0 hx1) (by positivity))
                (mul_nonneg (by positivity) (l2Norm_nonneg _)) (by positivity)
          _ = (32 * (q : ℝ) ^ (3 : ℕ)) * (bandT q) ^ (14 : ℝ) := by ring
          _ ≤ (bandT q) ^ (2 : ℝ) * (bandT q) ^ (14 : ℝ) := mul_le_mul_of_nonneg_right h32q3 (by positivity)
          _ = (bandT q) ^ (16 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have hsum : (bandT q) ^ (105 : ℝ) + (bandT q) ^ (16 : ℝ) + 1 ≤ (bandT q) ^ (160 : ℝ) := by
        have h16 : (bandT q) ^ (16 : ℝ) ≤ (bandT q) ^ (105 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
        have h1 : (1 : ℝ) ≤ (bandT q) ^ (105 : ℝ) := (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num))
        have h3 : (3 : ℝ) ≤ (bandT q) ^ (55 : ℝ) :=
          ((by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
        calc (bandT q) ^ (105 : ℝ) + (bandT q) ^ (16 : ℝ) + 1 ≤ 3 * (bandT q) ^ (105 : ℝ) := by linarith only [h16, h1]
          _ ≤ (bandT q) ^ (55 : ℝ) * (bandT q) ^ (105 : ℝ) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (bandT q) ^ (160 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      have htri := (extStarNorm_props E).2.2.1
      exact ((htri _ _).trans (add_le_add ((htri _ _).trans (add_le_add hA hB)) hdv_norm)).trans hsum
    exact ⟨hdv_mem, hid, hEres_bd, hdv_norm, hDv_norm⟩
  · -- **(2) First rough bound: auxiliary row `p` error against `q_in` `≤ T^{150} p^{12}`**:
    have hsplit : ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q_in j x) * a_aux p j =
        (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j) +
        (∑ j : Fin n, (qBand j x - q_in j x) * a_aux p j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| ≤
        8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
      rw [hsum_bands]
      calc |∑ β : Fin D.numBands, _|
          ≤ ∑ β : Fin D.numBands, |∑ j ∈ Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups),
              ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux p j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : Fin D.numBands, (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) :=
            Finset.sum_le_sum fun β _ => (hBand_raw β x hx0 hx1).2.2 p
        _ = (D.numBands : ℝ) * ((bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ)) := by simp
        _ ≤ 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hnumB_R (by positivity)
    have h2 : |∑ j : Fin n, (qBand j x - q_in j x) * a_aux p j| ≤ (bandT q) ^ (140 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := by
      have hp12 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
      calc |∑ j : Fin n, (qBand j x - q_in j x) * a_aux p j|
          ≤ ∑ j : Fin n, |qBand j x - q_in j x| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha_aux p j) (abs_nonneg _)).trans_eq (mul_one _))
        _ ≤ (bandT q) ^ (140 : ℝ) := hImpl_l1 x hx0 hx1
        _ ≤ (bandT q) ^ (140 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := le_mul_of_one_le_right (by positivity) hp12
    have hsumT : 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) + (bandT q) ^ (140 : ℝ) ≤ (bandT q) ^ (150 : ℝ) := by
      have h8q : 8 * (q : ℝ) ≤ bandT q := by
        have h1 : 8 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]; nlinarith only [hq_big]
        exact h1.trans (hHier.1 2 (by norm_num) (by norm_num))
      have hA : 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) ≤ (bandT q) ^ (140 : ℝ) := by
        calc 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) ≤ (bandT q) ^ (1 : ℝ) * (bandT q) ^ (14 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h8q (by positivity)
          _ = (bandT q) ^ (15 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
          _ ≤ (bandT q) ^ (140 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
      have h2T : (2 : ℝ) ≤ (bandT q) ^ (10 : ℝ) :=
        ((by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)).trans hT_big).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)))
      calc 8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) + (bandT q) ^ (140 : ℝ)
          ≤ 2 * (bandT q) ^ (140 : ℝ) := by linarith only [hA]
        _ ≤ (bandT q) ^ (10 : ℝ) * (bandT q) ^ (140 : ℝ) := mul_le_mul_of_nonneg_right h2T (by positivity)
        _ = (bandT q) ^ (150 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    calc |(_ + _)| ≤ (8 * (q : ℝ) * (bandT q) ^ (14 : ℝ) + (bandT q) ^ (140 : ℝ)) * (p.1 : ℝ) ^ (12 : ℕ) := by
          have := (abs_add_le _ _).trans (add_le_add h1 h2); linarith only [this]
      _ ≤ (bandT q) ^ (150 : ℝ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hsumT (by positivity)
  · -- **(3a) Second rough bound (endpoint margins `≥ T^{-40} / n`)**:
    let β := bandOf j
    let B := Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands β).groups
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j⟩
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j, hjB⟩
    have hB_le : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
    have hT40 : (bandT q) ^ (-40 : ℝ) / (n : ℝ) ≤ (bandT q) ^ (-25 : ℝ) / (B.card : ℝ) :=
      div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)) hB_pos hB_le
    have hm := (hBand_sep β).1 j hjB
    exact ⟨hT40.trans hm.1, hm.2.trans (by linarith only [hT40])⟩
  · -- **(3b) Second rough bound (mutual separation `≥ T^{-40} / n`)**:
    let β₁ := bandOf j₁; let β₂ := bandOf j₂
    have hmono : ∀ (β : Fin D.numBands) (j : Fin n), data.groupOf j ∈ (D.bands β).groups →
        (bandT q) ^ (-40 : ℝ) / (n : ℝ) ≤
          (bandT q) ^ (-25 : ℝ) / ((Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands β).groups).card : ℝ) := fun β j hj => by
      let B := Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands β).groups
      have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hB_le : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
      exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)) hB_pos hB_le
    rcases lt_trichotomy β₁.1 β₂.1 with hlt | heq | hgt
    · rw [abs_sub_comm]
      exact (hmono β₂ j₂ (hbandOf_mem j₂)).trans
        ((hBand_sep β₂).2.2 β₁ hlt j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₂⟩) j₁ (hbandOf_mem j₁))
    · have hβeq : β₁ = β₂ := Fin.ext heq
      exact (hmono β₁ j₁ (hbandOf_mem j₁)).trans
        ((hBand_sep β₁).2.1 j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₁⟩)
          j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβeq ▸ hbandOf_mem j₂⟩) hne)
    · exact (hmono β₁ j₁ (hbandOf_mem j₁)).trans
        ((hBand_sep β₁).2.2 β₂ hgt j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₁⟩) j₂ (hbandOf_mem j₂))
  · -- **(4) Third rough bound (distinguished subset count `≤ 1` when `m * w ≤ D(q)^{-1}`)**:
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    by_contra hne
    have h1 := Finset.mem_filter.mp hj₁; have h2 := Finset.mem_filter.mp hj₂
    have hm_pos : (0 : ℝ) < (distSet.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j₁, h1.1⟩
    -- Pairwise separation between `t j₁` and `t j₂` is `≥ T^{-25} / (8 M^{W + 1} m) > D(q)^{-1} / m ≥ w`!
    have hsep_dist : (bandT q) ^ (-25 : ℝ) / (8 * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ)) ≤ |t j₁ - t j₂| := by
      let β₁ := bandOf j₁; let β₂ := bandOf j₂
      have hbound_band : ∀ (j : Fin n), j ∈ distSet →
          (bandT q) ^ (-25 : ℝ) / (8 * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ)) ≤
            (bandT q) ^ (-25 : ℝ) / ((Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands (bandOf j)).groups).card : ℝ) := fun j hj => by
        let B := Finset.univ.filter fun j' : Fin n => data.groupOf j' ∈ (D.bands (bandOf j)).groups
        have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j⟩⟩
        exact div_le_div_of_nonneg_left (by positivity) hB_pos (hdist j hj (bandOf j) (hbandOf_mem j))
      rcases lt_trichotomy β₁.1 β₂.1 with hlt | heq | hgt
      · rw [abs_sub_comm]
        exact (hbound_band j₂ h2.1).trans
          ((hBand_sep β₂).2.2 β₁ hlt j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₂⟩) j₁ (hbandOf_mem j₁))
      · have hβeq : β₁ = β₂ := Fin.ext heq
        exact (hbound_band j₁ h1.1).trans
          ((hBand_sep β₁).2.1 j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₁⟩)
            j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβeq ▸ hbandOf_mem j₂⟩) hne)
      · exact (hbound_band j₁ h1.1).trans
          ((hBand_sep β₁).2.2 β₂ hgt j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbandOf_mem j₁⟩) j₂ (hbandOf_mem j₂))
    have hstrict : (bandD q) ^ (-1 : ℝ) / (distSet.card : ℝ) <
        (bandT q) ^ (-25 : ℝ) / (8 * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ)) := by
      have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
      have hM_big : 8 * (bandT q) ^ (25 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 1) < bandD q := by
        have hT25 : (bandT q) ^ (25 : ℝ) ≤ bandM q := hHier.2.1 25 (by norm_num) (by norm_num)
        have h8M : (8 : ℝ) ≤ bandM q := by
          have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
          exact h2.trans (hT_big.trans (by simpa using hHier.2.1 1 (by norm_num) (by norm_num)))
        have hW1 : (1 : ℝ) ≤ (bandW q : ℝ) := by
          unfold bandW; have := bandL_ge_two_pow_30 hq; exact_mod_cast one_le_pow₀ (by omega : 1 ≤ bandL q)
        have hMW4 : (bandM q) ^ ((bandW q : ℝ) + 3) ≤ (bandM q) ^ (4 * (bandW q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [hW1])
        have hM4_D : (bandM q) ^ (4 * (bandW q : ℝ)) < bandD q := by
          have h5 := hHier.2.2.1 5 (by norm_num) (by norm_num)
          have hlt : (bandM q) ^ (4 * (bandW q : ℝ)) < (bandM q) ^ (5 * (bandW q : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt hM_gt1 (by linarith only [hW1])
          exact lt_of_lt_of_le hlt h5
        calc 8 * (bandT q) ^ (25 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 1)
            ≤ (bandM q) ^ (1 : ℝ) * (bandM q) ^ (1 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 1) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul h8M hT25 (by positivity) hM_pos.le) (by positivity)
          _ = (bandM q) ^ ((bandW q : ℝ) + 3) := by rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; congr 1; ring
          _ ≤ (bandM q) ^ (4 * (bandW q : ℝ)) := hMW4
          _ < bandD q := hM4_D
      rw [Real.rpow_neg hD_pos.le, Real.rpow_one, Real.rpow_neg hT_pos.le]
      have hL : (bandD q)⁻¹ / (distSet.card : ℝ) = (bandD q * (distSet.card : ℝ))⁻¹ := by field_simp [hD_pos.ne', hm_pos.ne']
      have hR : ((bandT q) ^ (25 : ℝ))⁻¹ / (8 * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ)) =
          (8 * (bandT q) ^ (25 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 1) * (distSet.card : ℝ))⁻¹ := by
        field_simp [hT_pos.ne', hM_pos.ne', hm_pos.ne']
      rw [hL, hR]
      exact inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_right hM_big hm_pos)
    have hw_le : w ≤ (bandD q) ^ (-1 : ℝ) / (distSet.card : ℝ) := (le_div_iff₀' hm_pos).mpr hmw
    have hdist_le : |t j₁ - t j₂| ≤ w := by
      rw [abs_le]; constructor <;> linarith only [h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    linarith only [hsep_dist, hstrict, hw_le, hdist_le]

end SharpSteinitz
