module

public import SharpSteinitz.PriorGroup

@[expose] public section

/-!
# Section 8.3 Realization (`PriorGroupRealize`): Single-Group Witness Realization (`prior_group_realize`)

Constructs the `GroupWitness` of `PriorGroup.lean` for ANY group `i` in a single cyclic list:
1. `snap_marks_avoiding_B`: places `m` marks in disjoint target windows on the universal grid `G`,
   avoiding all earlier-group marks `B_prev` with separation `≥ δ_sep`.
2. `prior_period_order`: orders any single period of length `1 ≤ N ≤ 6 * q^{1000}` in a positive-rank
   group (`prop_local_large_d` when `r_i > priorR q`, inductive hypothesis `IH` when `1 ≤ r_i ≤ priorR q`).
3. `prior_group_realize_zero`: zero-rank group (`r_i = 0`) via `lem_support` + `snap_marks_avoiding_B`.
4. `prior_group_realize_pos`: positive-rank group (`r_i > 0`), handling both single-period (`M_per = 1`)
   and multi-period (`M_per ≥ 2`, with preliminary `lem_support` piece partition, `gram_ge_of_right_inv`,
   `exact_period_repair`, `prop_local_large_d` cut rounding, `periods_prefix_eq_pieces_union_leftHalf`,
   `cut_error_eq_rounding_error`, `prior_period_order`, `nearly_uniform_marks_count`, and `eq_interior`).
5. `prior_group_realize`: unified entry point returning `Nonempty (GroupWitness ...)`!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

private lemma le_ten_pow_1000 {x : ℝ} (h : x ≤ (10 : ℝ) ^ (25 : ℕ)) : x ≤ (10 : ℝ) ^ (1000 : ℕ) :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by decide : 25 ≤ 1000))

private lemma l2Norm_add_le {n : ℕ} (x y : Fin n → ℝ) : l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hsq : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hexp : l2NormSq (x + y) = l2NormSq x + 2 * dotProd x y + l2NormSq y := by
      unfold l2NormSq dotProd
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
    have hcs : dotProd x y ≤ l2Norm x * l2Norm y := (abs_le.mp (abs_dotProd_le_l2 x y)).2
    have hx := l2Norm_sq x
    have hy := l2Norm_sq y
    nlinarith only [hexp, hcs, hx, hy]
  unfold l2Norm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)))

/-! ### Part 1: Windowed Grid Snapping Avoiding Earlier Marks `B_prev` -/

/-- Places one grid mark `G (idx u)` inside each pairwise-disjoint target window `[c u - w, c u + w]`
(`w > 0`), at distance `≥ δ_sep` from window endpoints, from every `x ∈ B_prev`, and from each other,
provided every interval `[a, b]` of length `≤ 2 * w + 2 * δ_sep` contains at most `C_B` points of `B_prev`! -/
theorem snap_marks_avoiding_B {m K : ℕ} (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    {δ_sep w : ℝ} (hδ : 0 < δ_sep) (_hw : 0 < w) (hK_fine : 1 / (K : ℝ) ≤ δ_sep)
    (B_prev : Finset ℝ) (C_B : ℕ)
    (hB_sparse : ∀ a b : ℝ, b - a ≤ 2 * w + 2 * δ_sep →
      (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ C_B)
    (hroom_w : 2 * δ_sep + (((C_B + 1 : ℕ) : ℝ)) * (4 * δ_sep) ≤ 2 * w)
    (c : Fin m → ℝ)
    (hc_in : ∀ u, w ≤ c u ∧ c u ≤ 1 - w)
    (hc_disj : ∀ u₁ u₂, u₁ ≠ u₂ → 2 * w ≤ |c u₁ - c u₂|) :
    ∃ idx : Fin m → Fin K,
      (∀ u, |G (idx u) - c u| ≤ w - δ_sep) ∧
      (∀ u, δ_sep ≤ G (idx u) ∧ G (idx u) ≤ 1 - δ_sep) ∧
      (∀ u (x : ℝ), x ∈ B_prev → δ_sep ≤ |G (idx u) - x|) ∧
      (∀ u₁ u₂, u₁ ≠ u₂ → 2 * δ_sep ≤ |G (idx u₁) - G (idx u₂)|) := by
  classical
  have hpick : ∀ u : Fin m, ∃ r : Fin K,
      c u - w + δ_sep ≤ G r ∧ G r ≤ c u + w - δ_sep ∧
      (∀ x ∈ B_prev, δ_sep ≤ |G r - x|) := fun u => by
    let B_loc : Finset ℝ := B_prev.filter fun x => c u - w - δ_sep ≤ x ∧ x ≤ c u + w + δ_sep
    have hBloc_card : B_loc.card ≤ C_B :=
      hB_sparse (c u - w - δ_sep) (c u + w + δ_sep) (by ring_nf; linarith)
    have hroom : (c u - w) + 2 * δ_sep + (((B_loc.card + 1 : ℕ) : ℝ)) * (4 * δ_sep) ≤ c u + w := by
      have hle : ((B_loc.card + 1 : ℕ) : ℝ) ≤ ((C_B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hBloc_card 1
      have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 4 * δ_sep)
      linarith
    obtain ⟨idx1, hin, hsepB, _⟩ := greedy_choose_from_grid hK hG_pos
      (a := c u - w) (b := c u + w) (by linarith [(hc_in u).1]) (by linarith [(hc_in u).2])
      hδ hK_fine B_loc 1 hroom
    refine ⟨idx1 0, (hin 0).1, (hin 0).2, fun x hxB => ?_⟩
    by_cases hxloc : x ∈ B_loc
    · exact hsepB 0 x hxloc
    · have hout : ¬(c u - w - δ_sep ≤ x ∧ x ≤ c u + w + δ_sep) := fun h =>
        hxloc (Finset.mem_filter.mpr ⟨hxB, h⟩)
      have hlo := (hin 0).1
      have hhi := (hin 0).2
      rcases not_and_or.mp hout with h1 | h2
      · push Not at h1
        rw [abs_of_pos (by linarith)]; linarith
      · push Not at h2
        rw [abs_of_neg (by linarith)]; linarith
  choose idx hlo hhi hsepB using hpick
  refine ⟨idx, fun u => abs_le.mpr ⟨by linarith [hlo u], by linarith [hhi u]⟩,
    fun u => ⟨by linarith [hlo u, (hc_in u).1], by linarith [hhi u, (hc_in u).2]⟩,
    hsepB, fun u₁ u₂ hne => ?_⟩
  have h1 := hlo u₁; have h2 := hhi u₁
  have h3 := hlo u₂; have h4 := hhi u₂
  have hd := hc_disj u₁ u₂ hne
  rcases le_or_gt (c u₁) (c u₂) with hle | hgt
  · rw [abs_of_nonpos (by linarith)] at hd
    rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)] at hd
    rw [abs_of_pos (by linarith)]; linarith

/-! ### Part 2: Inductive Hypothesis Signature and Period Interior Ordering (`prior_period_order`) -/

/-- Exact statement of Proposition 9 (`eq:prior`) at quotient dimension `r` (used as the inductive
hypothesis inside Section 8's strong induction on `q`). -/
def PriorIndHyp (r : ℕ) : Prop :=
  ∀ {d m n : ℕ}, 1 ≤ d →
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
    ∀ (F : Finset ℝ),
    ∃ (Cand : Finset ℝ), (∀ x ∈ Cand, x ∉ F) ∧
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
                  (priorA r / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ)

/-- Helper: `4 * (2 + r)^{10^9} ≤ q^{400000}` whenever `2^30 ≤ Nat.log 2 q` and `r ≤ priorR q`. -/
lemma four_mul_priorR_pow_le {q r : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q) (hr : r ≤ priorR q) :
    4 * ((2 + r : ℕ) : ℝ) ^ (C_prior_exp : ℕ) ≤ (q : ℝ) ^ (400000 : ℕ) := by
  obtain ⟨hq1, _, _, _, _⟩ := prior_large_q_facts hq
  set m := Nat.log 2 q
  have hm : 2 ^ 30 ≤ m := hq
  have hq_ge : (2 : ℝ) ^ m ≤ (q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hR_le : priorR q ≤ (m + 4) ^ 12 := Nat.pow_le_pow_left (nat_clog_four_mul_add_two_le q hq1) 12
  have h2r_le : (2 + r : ℕ) ≤ (2 * m) ^ 12 := by
    have h1 : m + 4 ≤ 2 * m := by omega
    have h2 : (m + 4) ^ 12 ≤ (2 * m) ^ 12 := Nat.pow_le_pow_left h1 12
    have h3 : 2 + priorR q ≤ (m + 4) ^ 12 + 2 := by omega
    have h4 : (m + 4) ^ 12 + 2 ≤ (2 * m) ^ 12 := by
      have h5 : m + 4 + 1 ≤ 2 * m := by omega
      have h6 : (m + 4) ^ 12 + 2 ≤ (m + 5) ^ 12 := by
        have : (m + 4) ^ 12 < (m + 5) ^ 12 := Nat.pow_lt_pow_left (by omega) (by norm_num)
        have h12 : (m + 5) ^ 12 - (m + 4) ^ 12 ≥ 1 := by omega
        -- Actually `(m + 5)^12 ≥ (m + 4)^12 + 12 * (m + 4)^11 ≥ (m + 4)^12 + 2`!
        have hbinom : (m + 4) ^ 12 + (m + 4) ^ 11 ≤ (m + 5) ^ 12 := by
          have : (m + 4) * (m + 4) ^ 11 + (m + 4) ^ 11 = (m + 5) * (m + 4) ^ 11 := by ring
          have hle1 : (m + 4) ^ 11 ≤ (m + 5) ^ 11 := Nat.pow_le_pow_left (by omega) 11
          calc (m + 4) ^ 12 + (m + 4) ^ 11 = (m + 5) * (m + 4) ^ 11 := by ring
            _ ≤ (m + 5) * (m + 5) ^ 11 := Nat.mul_le_mul_left _ hle1
            _ = (m + 5) ^ 12 := by ring
        have hpos11 : 2 ≤ (m + 4) ^ 11 := by
          calc 2 ≤ 2 ^ 11 := by norm_num
            _ ≤ (m + 4) ^ 11 := Nat.pow_le_pow_left (by omega) 11
        omega
      exact h6.trans (Nat.pow_le_pow_left (by omega) 12)
    omega
  -- Bound `2 * m` by `2 ^ (Nat.log 2 (2 * m) + 1)`, and note `k := Nat.log 2 (2 * m) + 1 ≤ m / 30000000`!
  -- Even simpler: prove directly `(2 * m : ℝ) ≤ (2 : ℝ) ^ (m / 35000000 : ℕ)`!
  -- Since `m ≥ 2^30`, let `t = m / 35000000 ≥ 30`: show `2 * m ≤ 2 ^ t`? Wait: at `m = 2^30 = 1073741824`,
  -- `m / 35000000 = 30`, `2^30 = 1073741824`, while `2 * m = 2^31`, so use `t = m / 30000000 ≥ 35`, `2^35 > 3.4 * 10^10 > 2 * 2^30`!
  -- And `12 * 10^9 * (m / 30000000) + 2 = 400 * m + 2 ≤ 400000 * m`!!
  -- Even better: `t = Nat.log 2 (2 * m) + 1`: prove `12 * 10^9 * t + 2 ≤ 400000 * m` via `2^(t - 1) ≤ 2 * m` and `2^k ≥ 30000 * k` for `k ≥ 30`!
  set k := Nat.log 2 (2 * m)
  have hk_ge : 31 ≤ k := by
    have h1 : 2 ^ 31 ≤ 2 * m := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rwa [Nat.log_pow (by norm_num)] at h2
  have h2m_lt : 2 * m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * m)
  have hpow_le : 2 ^ k ≤ 2 * m := Nat.pow_log_le_self 2 (by omega)
  have hexp_dom : 100000 * (k + 1) ≤ 2 ^ k := by
    -- Induction from `k = 31` (`2^31 = 2147483648 ≥ 3200000 = 100000 * 32`)!
    have haux : ∀ n : ℕ, 31 ≤ n → 100000 * (n + 1) ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [pow_succ']
        omega
    exact haux k hk_ge
  have hexp_tot : 2 + 12 * C_prior_exp * (k + 1) ≤ 400000 * m := by
    unfold C_prior_exp
    have h1 : 12 * 10 ^ 9 * (k + 1) = 120000 * (100000 * (k + 1)) := by ring
    have h2 : 120000 * (100000 * (k + 1)) ≤ 120000 * 2 ^ k := Nat.mul_le_mul_left 120000 hexp_dom
    have h3 : 120000 * 2 ^ k ≤ 120000 * (2 * m) := Nat.mul_le_mul_left 120000 hpow_le
    have h4 : 2 + 120000 * (2 * m) ≤ 400000 * m := by omega
    exact (Nat.add_le_add_left (h1.le.trans (h2.trans h3)) 2).trans h4
  have hbase : ((2 + r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (12 * (k + 1)) := by
    have hnat : 2 + r ≤ 2 ^ (12 * (k + 1)) := by
      calc 2 + r ≤ (2 * m) ^ 12 := h2r_le
        _ ≤ (2 ^ (k + 1)) ^ 12 := Nat.pow_le_pow_left h2m_lt.le 12
        _ = 2 ^ (12 * (k + 1)) := by rw [← pow_mul, mul_comm]
    exact_mod_cast hnat
  calc 4 * ((2 + r : ℕ) : ℝ) ^ (C_prior_exp : ℕ)
      ≤ (2 : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ (12 * (k + 1))) ^ (C_prior_exp : ℕ) := by
        rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _) (by norm_num)
    _ = (2 : ℝ) ^ (2 + 12 * C_prior_exp * (k + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (400000 * m) := pow_le_pow_right₀ (by norm_num) hexp_tot
    _ = ((2 : ℝ) ^ m) ^ (400000 : ℕ) := by rw [← pow_mul, mul_comm]
    _ ≤ (q : ℝ) ^ (400000 : ℕ) := pow_le_pow_left₀ (by positivity) hq_ge 400000

/-- **Unified single-period interior ordering (`prior_period_order`, Section 8.3)**:
orders any list `v : Fin N → (Fin m_hat → ℝ)` (`1 ≤ N ≤ 6 * q^{1000}`, `extStarNorm ≤ 2`) in
`H_hi` modulo `H_lo` (`rank = r`, `1 ≤ r ≤ 2 * q`, `2 * q ≤ b^6 * d`, `2^30 ≤ Nat.log 2 q`)
against a single reference law `lam_mid`, using `prop_local_large_d` when `r > priorR q` and
`PriorIndHyp r` when `1 ≤ r ≤ priorR q`! -/
theorem prior_period_order {d m_hat q N r : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hq : 2 ^ 30 ≤ Nat.log 2 q) (hN_le : N ≤ 6 * q ^ 1000)
    (Ehat : ExtSpace d m_hat) {H_lo H_hi : Submodule ℝ (Fin m_hat → ℝ)} (hLH : H_lo ≤ H_hi)
    (hPosDef : PosDefOnΛ Ehat H_lo)
    (hr_eq : Module.finrank ℝ ↥(H_hi ⊓ euclidOrthComp H_lo) = r) (hr1 : 1 ≤ r) (hr_le : r ≤ 2 * q)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    {lam_mid : Fin d × Bool → ℝ} (hlam : IsProbVec lam_mid)
    (v : Fin N → (Fin m_hat → ℝ)) (hvH : ∀ j, v j ∈ H_hi) (hv_norm : ∀ j, extStarNorm Ehat (v j) ≤ 2)
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star) :
    ∃ π : Equiv.Perm (Fin N),
      ∀ k : Fin (N + 1), ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        ∃ e : Fin m_hat → ℝ,
          e ∈ H_hi ∧
          e - ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ j : Fin N, v j) ∈ H_lo ∧
          extSeminorm Ehat e ≤ (q : ℝ) ^ (400000 : ℕ) ∧
          |dotProduct (lawMean μ - lawMean lam_mid) (Ehat.V.mulVec e)| ≤
            ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ := by
  classical
  obtain ⟨hq1, hq2, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ) := prior_large_d_of_q hq hb1 hb0 h2q
  by_cases hbig : priorR q < r
  · -- **Large-rank branch (`r > priorR q`): apply `prop_local_large_d` (part 2) to `(1/2) • v`!**
    let vHalf : Fin N → (Fin m_hat → ℝ) := fun j => (1 / 2 : ℝ) • v j
    have hvHalf_H : ∀ j, vHalf j ∈ H_hi := fun j => H_hi.smul_mem _ (hvH j)
    have hvHalf_norm : ∀ j, extStarNorm Ehat (vHalf j) ≤ 1 := fun j => by
      dsimp only [vHalf]
      rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hv_norm j]
    have hs_le : (Module.finrank ℝ ↥(H_hi ⊓ euclidOrthComp H_lo) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ) := by
      rw [hr_eq]
      have hr_r : (r : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hr_le
      have hbd_nn : 0 ≤ b ^ 6 * (d : ℝ) := mul_nonneg (pow_nonneg hb0.le 6) hd_pos.le
      linarith only [hr_r, h2q, hbd_nn]
    -- Bound `localEll N ≤ 1001 * Nat.clog 2 (4 * q + 2)`!
    have hℓ_le_clog : localEll N ≤ 1001 * Nat.clog 2 (4 * q + 2) := by
      unfold localEll
      have h2N : (2 + (N : ℝ)) ≤ ((4 * q + 2 : ℕ) : ℝ) ^ (1001 : ℕ) := by
        have hnat : 2 + N ≤ (4 * q + 2) ^ 1001 := by
          have h1 : 2 + N ≤ 8 * q ^ 1000 := by
            have : 1 ≤ q ^ 1000 := one_le_pow₀ hq1
            omega
          have h2 : 8 ≤ 4 * q + 2 := by omega
          have h3 : q ^ 1000 ≤ (4 * q + 2) ^ 1000 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 1000
          calc 2 + N ≤ 8 * q ^ 1000 := h1
            _ ≤ (4 * q + 2) * (4 * q + 2) ^ 1000 := Nat.mul_le_mul h2 h3
            _ = (4 * q + 2) ^ 1001 := by
                rw [show (1001 : ℕ) = 1000 + 1 from rfl]; exact (pow_succ' (4 * q + 2) 1000).symm
        exact_mod_cast hnat
      have hclog_pow : ((4 * q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (4 * q + 2)) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (4 * q + 2)
      have hpow : (2 + (N : ℝ)) ≤ (2 : ℝ) ^ (1001 * Nat.clog 2 (4 * q + 2)) := by
        calc 2 + (N : ℝ) ≤ ((4 * q + 2 : ℕ) : ℝ) ^ (1001 : ℕ) := h2N
          _ ≤ ((2 : ℝ) ^ (Nat.clog 2 (4 * q + 2))) ^ (1001 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hclog_pow 1001
          _ = (2 : ℝ) ^ (1001 * Nat.clog 2 (4 * q + 2)) := by rw [← pow_mul, mul_comm]
      have hlog : Real.logb 2 (2 + (N : ℝ)) ≤ ((1001 * Nat.clog 2 (4 * q + 2) : ℕ) : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact Nat.ceil_le.mpr hlog
    have hℓ_d : (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) := by
      have hclog_d : (Nat.clog 2 (4 * q + 2) : ℝ) ≤ 2 + Real.logb 2 (2 * (d : ℝ)) := by
        have h4q : (4 * q + 2 : ℕ) ≤ 4 * d := by
          have h1 : 2 * (q : ℝ) ≤ (d : ℝ) := by
            have : b ^ 6 ≤ 1 := pow_le_one₀ hb0.le hb1
            nlinarith
          have h2 : 2 * q ≤ d := by exact_mod_cast h1
          omega
        have h1 : Nat.clog 2 (4 * q + 2) ≤ Nat.clog 2 (4 * d) := Nat.clog_mono_right 2 h4q
        have hlt : (Nat.clog 2 (4 * d) : ℝ) ≤ Real.logb 2 (4 * (d : ℝ)) + 1 := by
          have hceil : Nat.clog 2 (4 * d) = Nat.ceil (Real.logb 2 (4 * (d : ℝ))) := by
            apply le_antisymm
            · rw [Nat.clog_le_iff_le_pow (by norm_num)]
              have hle : Real.logb 2 (4 * (d : ℝ)) ≤ (Nat.ceil (Real.logb 2 (4 * (d : ℝ))) : ℝ) := Nat.le_ceil _
              have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
              exact_mod_cast h2
            · refine Nat.ceil_le.mpr ?_
              have hpow : (4 * d : ℕ) ≤ 2 ^ (Nat.clog 2 (4 * d)) := Nat.le_pow_clog (by norm_num) (4 * d)
              have hpow_r : (4 * (d : ℝ)) ≤ (2 : ℝ) ^ (Nat.clog 2 (4 * d)) := by exact_mod_cast hpow
              have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_r
              rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
          rw [hceil]
          exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith only [hd1]))).le
        have h4d_log : Real.logb 2 (4 * (d : ℝ)) = 1 + Real.logb 2 (2 * (d : ℝ)) := by
          rw [show (4 * (d : ℝ)) = 2 * (2 * (d : ℝ)) by ring, Real.logb_mul (by norm_num) (by positivity),
            Real.logb_self_eq_one (by norm_num)]
        have h1_r : (Nat.clog 2 (4 * q + 2) : ℝ) ≤ (Nat.clog 2 (4 * d) : ℝ) := by exact_mod_cast h1
        linarith
      have hge1001 : (1001 : ℝ) ≤ 2 + Real.logb 2 (2 * (d : ℝ)) := by
        have hlog2d : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (2 * (d : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hd_pos (by linarith)
        linarith
      calc (localEll N : ℝ) ≤ 1001 * (Nat.clog 2 (4 * q + 2) : ℝ) := by exact_mod_cast hℓ_le_clog
        _ ≤ (2 + Real.logb 2 (2 * (d : ℝ))) * (2 + Real.logb 2 (2 * (d : ℝ))) :=
            mul_le_mul hge1001 hclog_d (Nat.cast_nonneg _) (by linarith)
        _ = (2 + Real.logb 2 (2 * (d : ℝ))) ^ (2 : ℕ) := (sq _).symm
        _ ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
    have hℓ_r : (localEll N : ℝ) ≤ 2000 * (r : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 : (Nat.clog 2 (4 * q + 2) : ℝ) ≤ (r : ℝ) ^ (1 / 12 : ℝ) := by
        have hpow : ((Nat.clog 2 (4 * q + 2) : ℝ)) ^ (12 : ℕ) ≤ (r : ℝ) := by
          exact_mod_cast hbig.le
        have hrt := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 12) hpow (by norm_num : (0 : ℝ) ≤ 1 / 12)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrt
        norm_num at hrt
        exact hrt
      calc (localEll N : ℝ) ≤ 1001 * (Nat.clog 2 (4 * q + 2) : ℝ) := by exact_mod_cast hℓ_le_clog
        _ ≤ 2000 * (r : ℝ) ^ (1 / 12 : ℝ) := by linarith only [h1, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) (1 / 12 : ℝ)]
    obtain ⟨_, hord⟩ := prop_local_large_d hd hd_large Ehat hLH hb_lo hb1 hlam hN hs_le hℓ_d
      hvHalf_H hvHalf_norm (a := fun _ _ => (0 : ℝ)) (fun _ _ => by norm_num)
    obtain ⟨π, eHalf, heHalf⟩ := hord (Or.inr (by rw [hr_eq]; exact hℓ_r))
    refine ⟨π, fun k {μ} hμ => ?_⟩
    obtain ⟨heH, heK, heΛ, hePair, _, _⟩ := heHalf k
    refine ⟨(2 : ℝ) • eHalf k, H_hi.smul_mem _ heH, ?_, ?_, ?_⟩
    · have hrew : (2 : ℝ) • eHalf k -
          ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ j : Fin N, v j) =
          (2 : ℝ) • (eHalf k - ((∑ j : Fin k.1, vHalf (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ j : Fin N, vHalf j)) := by
        dsimp only [vHalf]
        simp_rw [← Finset.smul_sum, smul_sub, smul_smul]
        congr 1; congr 1
        · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
        · congr 1; ring
      rw [hrew]; exact H_lo.smul_mem _ heK
    · rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hr_eq] at heΛ
      have hrt : Real.sqrt (r : ℝ) ≤ (q : ℝ) := by
        have hrq : (r : ℝ) ≤ (q : ℝ) ^ 2 := by
          have hr2 : (r : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hr_le
          have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          nlinarith only [hr2, hq2']
        calc Real.sqrt (r : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt hrq
          _ = (q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg q)
      have h18 : 2 * (10 : ℝ) ^ (17 : ℕ) ≤ (q : ℝ) :=
        (le_ten_pow_1000 (by norm_num : 2 * (10 : ℝ) ^ (17 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      calc 2 * extSeminorm Ehat (eHalf k) ≤ 2 * ((10 : ℝ) ^ (17 : ℕ) * Real.sqrt (r : ℝ)) := by linarith
        _ = (2 * (10 : ℝ) ^ (17 : ℕ)) * Real.sqrt (r : ℝ) := by ring
        _ ≤ (q : ℝ) * (q : ℝ) := mul_le_mul h18 hrt (Real.sqrt_nonneg _) (Nat.cast_nonneg q)
        _ = (q : ℝ) ^ (2 : ℕ) := (sq _).symm
        _ ≤ (q : ℝ) ^ (400000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    · rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcost_nn := costCb_nonneg hd Ehat hb0 hLH hlam hμ
      have h1 := mul_le_mul_of_nonneg_left (hePair hμ) (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : 2 * (10 : ℝ) ^ (51 : ℕ) ≤ (10 : ℝ) ^ (54 : ℕ) * A_star := by nlinarith only [hA1]
      calc 2 * |dotProduct (lawMean μ - lawMean lam_mid) (Ehat.V.mulVec (eHalf k))|
          ≤ 2 * ((10 : ℝ) ^ (51 : ℕ) * costCb Ehat b H_hi H_lo lam_mid μ / Real.sqrt (d : ℝ)) := h1
        _ = ((2 * (10 : ℝ) ^ (51 : ℕ)) / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ := by ring
        _ ≤ ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)) hcost_nn
  · -- **Small-rank branch (`1 ≤ r ≤ priorR q`): apply `hIH r` to centered `(1/4) • (v j - mean)` with uniform profiles!**
    push Not at hbig
    have h2r : 2 * (r : ℝ) ≤ b ^ 6 * (d : ℝ) := by
      have hlt : r < q := lt_of_le_of_lt hbig (priorR_lt_self hq)
      have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlt.le
      linarith
    let vMean : Fin m_hat → ℝ := ((N : ℝ)⁻¹) • ∑ j : Fin N, v j
    let vCent : Fin N → (Fin m_hat → ℝ) := fun j => (1 / 4 : ℝ) • (v j - vMean)
    have hvCent_H : ∀ j, vCent j ∈ H_hi := fun j =>
      H_hi.smul_mem _ (H_hi.sub_mem (hvH j) (H_hi.smul_mem _ (H_hi.sum_mem fun l _ => hvH l)))
    have hvCent_sum0 : ∑ j : Fin N, vCent j = 0 := by
      dsimp only [vCent, vMean]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, sub_self, smul_zero]
    have hvCent_norm : ∀ j, extStarNorm Ehat (vCent j) ≤ 1 := fun j => by
      have hsum_n : ∀ (S : Finset (Fin N)), extStarNorm Ehat (∑ l ∈ S, v l) ≤ ∑ l ∈ S, extStarNorm Ehat (v l) := by
        intro S; induction S using Finset.induction with
        | empty =>
          have h0 : extStarNorm Ehat 0 = 0 := by have := (extStarNorm_props Ehat).2.1 0 0; simpa using this
          simp [h0]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact ((extStarNorm_props Ehat).2.2.1 _ _).trans (add_le_add le_rfl ih)
      have hmean_n : extStarNorm Ehat vMean ≤ 2 := by
        dsimp only [vMean]
        rw [(extStarNorm_props Ehat).2.1, abs_of_pos (inv_pos.mpr hN_pos)]
        have h1 : extStarNorm Ehat (∑ l : Fin N, v l) ≤ 2 * (N : ℝ) := by
          calc extStarNorm Ehat (∑ l : Fin N, v l) ≤ ∑ l : Fin N, extStarNorm Ehat (v l) := hsum_n _
            _ ≤ ∑ _l : Fin N, (2 : ℝ) := Finset.sum_le_sum fun l _ => hv_norm l
            _ = 2 * (N : ℝ) := by simp; ring
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
        rwa [mul_comm (2 : ℝ) (N : ℝ), ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at this
      dsimp only [vCent]
      rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), sub_eq_add_neg]
      have htri := (extStarNorm_props Ehat).2.2.1 (v j) (-vMean)
      rw [(extStarNorm_props Ehat).2.2.2] at htri
      linarith [hv_norm j]
    obtain ⟨Cand, _, hCand⟩ := hIH r hbig hd Ehat hLH hPosDef hr_eq hb_lo hb1 h2r
      vCent hvCent_H hvCent_norm
      (fun _ _ => (1 : ℝ)) (fun _ _ => by norm_num) (fun _ => rfl)
      (fun _ _ => (0 : ℝ)) (fun _ _ => by norm_num)
      (fun _ _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ => by simp)
      (by simp only [mul_zero]; exact summable_zero) (by simp only [mul_zero, tsum_zero]; positivity) ∅
    obtain ⟨t, _, ht_inj, ht_end, _, ht_prop⟩ := hCand hlam
    -- Sort the injective marks `t : Fin N → ℝ` into a permutation `π : Equiv.Perm (Fin N)`!
    let S_img : Finset ℝ := Finset.univ.image t
    have hcard_img : S_img.card = N := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
    let eSort : Fin N ↪o ℝ := S_img.orderEmbOfFin hcard_img
    have hpre_ex : ∀ j : Fin N, ∃ l : Fin N, t l = eSort j := fun j =>
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem S_img hcard_img j) |>.imp fun l hl => hl.2
    choose πFun hπFun using hpre_ex
    have hπ_inj : Function.Injective πFun := fun j₁ j₂ hEq => by
      apply eSort.injective; rw [← hπFun j₁, ← hπFun j₂, hEq]
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    have hπ_mono : StrictMono (fun j : Fin N => t (π j)) := fun j₁ j₂ hlt => by
      change t (πFun j₁) < t (πFun j₂); rw [hπFun j₁, hπFun j₂]; exact eSort.strictMono hlt
    refine ⟨π, fun k {μ} hμ => ?_⟩
    by_cases hk0 : k.1 = 0
    · refine ⟨0, H_hi.zero_mem, ?_, by rw [(extSeminorm_props Ehat).2.1]; positivity, ?_⟩
      · have h0 : ∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j)) = 0 := by
          have : IsEmpty (Fin k.1) := ⟨fun j => by have := j.2; omega⟩
          simp
        rw [h0, hk0]; simp [H_lo.zero_mem]
      · rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _))
          (costCb_nonneg hd Ehat hb0 hLH hlam hμ)
    · -- `1 ≤ k.1`: evaluate `ht_prop` at `x = t (π ⟨k.1 - 1, _⟩)`!
      let lastIdx : Fin N := ⟨k.1 - 1, by have := k.2; omega⟩
      let x : ℝ := t (π lastIdx)
      have hx0 : 0 ≤ x := le_trans (by positivity) (ht_end (π lastIdx)).1
      have hx1 : x ≤ 1 := (ht_end (π lastIdx)).2.trans (by
        have : (0 : ℝ) ≤ ((2 + r : ℕ) : ℝ) ^ (-(C_prior_exp : ℤ)) / (N : ℝ) := by positivity
        linarith)
      obtain ⟨_, hmu_ex⟩ := ht_prop x hx0 hx1
      obtain ⟨e, heH, heK, heΛ, hePair⟩ := hmu_ex hμ
      -- Because `∑ vCent = 0`, `∑ (1_{t j ≤ x} - x) • vCent j = ∑_{j < k} vCent (π j)`!
      have hind_sum : ∑ j : Fin N, ((if t j ≤ x then (1 : ℝ) else 0) - (x + ∑' _l : ℕ+, (0 : ℝ) * 0)) • vCent j =
          (1 / 4 : ℝ) • ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
            ((k.1 : ℝ) / (N : ℝ)) • ∑ j : Fin N, v j) := by
        simp only [mul_zero, tsum_zero, add_zero]
        have hdrop : ∑ j : Fin N, ((if t j ≤ x then (1 : ℝ) else 0) - x) • vCent j =
            ∑ j : Fin N, (if t j ≤ x then (1 : ℝ) else 0) • vCent j := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hvCent_sum0, smul_zero, sub_zero]
        rw [hdrop, ← Equiv.sum_comp π]
        have hiff : ∀ l : Fin N, t (π l) ≤ x ↔ l.1 < k.1 := fun l => by
          dsimp only [x]
          rw [hπ_mono.le_iff_le]
          change l.1 ≤ k.1 - 1 ↔ l.1 < k.1
          omega
        have hfilt : ∑ l : Fin N, (if t (π l) ≤ x then (1 : ℝ) else 0) • vCent (π l) =
            ∑ j : Fin k.1, vCent (π (Fin.castLE (Nat.le_of_lt_succ k.2) j)) := by
          have h1 : ∑ l : Fin N, (if t (π l) ≤ x then (1 : ℝ) else 0) • vCent (π l) =
              ∑ l ∈ Finset.univ.filter (fun l : Fin N => l.1 < k.1), vCent (π l) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l : Fin N => l.1 < k.1))
              fun l _ hl => by
                have hnt : ¬(t (π l) ≤ x) := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, (hiff l).mp h⟩)
                simp [hnt]]
            exact Finset.sum_congr rfl fun l hl => by
              rw [ite_eq_left ((hiff l).mpr (Finset.mem_filter.mp hl).2), one_smul]
          rw [h1]
          exact (Finset.sum_bij (fun (j : Fin k.1) _ => Fin.castLE (Nat.le_of_lt_succ k.2) j)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hfilt]
        dsimp only [vCent, vMean]
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← div_eq_mul_inv]
      refine ⟨(4 : ℝ) • e, H_hi.smul_mem _ heH, ?_, ?_, ?_⟩
      · have hrew : (4 : ℝ) • e -
            ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) • ∑ j : Fin N, v j) =
            (4 : ℝ) • (e - ∑ j : Fin N, ((if t j ≤ x then (1 : ℝ) else 0) - (x + ∑' _l : ℕ+, (0 : ℝ) * 0)) • vCent j) := by
          rw [hind_sum, smul_sub, smul_smul]; norm_num
        rw [hrew]; exact H_lo.smul_mem _ heK
      · rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (mul_le_mul_of_nonneg_left heΛ (by norm_num)).trans (four_mul_priorR_pow_le hq hbig)
      · rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hcost_nn := costCb_nonneg hd Ehat hb0 hLH hlam hμ
        have hA_r : priorA r ≤ A_star := hA_ge r hbig
        have hcoef : 4 * priorA r ≤ (10 : ℝ) ^ (54 : ℕ) * A_star := by linarith only [hA_r, priorA_pos r]
        calc 4 * |dotProduct (lawMean μ - lawMean lam_mid) (Ehat.V.mulVec e)|
            ≤ 4 * ((priorA r / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ) :=
              mul_le_mul_of_nonneg_left hePair (by norm_num)
          _ = ((4 * priorA r) / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ := by ring
          _ ≤ ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b H_hi H_lo lam_mid μ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hcost_nn

/-! ### Part 3: Zero-Rank Group Realization (`r_i = 0`) -/

/-- Realizes a zero-rank group (`data.r i = 0`) on the universal grid `G`, returning a complete
`GroupWitness` (`decomp` is vacuous since `data.r i = 0`)! -/
theorem prior_group_realize_zero {d m q nList K : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) (Ksub : Submodule ℝ (Fin m → ℝ)) (b : ℝ)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri0 : data.r i = 0)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    (B_prev : Finset ℝ)
    (hB_sparse : ∀ a b : ℝ, b - a ≤ 1 / (data.nPre i : ℝ) →
      (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ 4 * q + 1)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1) (haRow1 : ∀ u, aRow 1 u = 1)
    (zNew : ℕ+ → Fin (data.grpCard i) → ℝ) (hzNew : ∀ l u, |zNew l u| ≤ 1)
    (γNew : ℕ+ → ℝ → ℝ) (mNew cNew : ℕ+ → ℝ)
    (hγ0 : ∀ l, γNew l 0 = 0) (hγ1 : ∀ l, γNew l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => zNew l u ≠ 0)).card : ℝ) ≤ mNew l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ cNew l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew l y - γNew l x| ≤ cNew l * (y - x) * min 1 ((mNew l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ))
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_eq : ∀ u t, 0 ≤ t → t ≤ 1 → qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t)
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (A_star : ℝ) :
    Nonempty (GroupWitness E Ksub b S v coord data (prior_large_q_facts hq).1 i eGrp G B_prev aRow qTilde nodeLaw A_star) := by
  classical
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  have hm_pos : 1 ≤ data.grpCard i := data.grpCard_pos i
  have hm_posR : (0 : ℝ) < (data.grpCard i : ℝ) := by exact_mod_cast hm_pos
  -- Normalized `Z` and `E` rows prepended before `aRow`!
  let normZ : ℝ := 4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)
  let normE : ℝ := 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)
  have hnormZ_pos : 0 < normZ := by dsimp only [normZ]; positivity
  have hnormE_pos : 0 < normE := by dsimp only [normE]; positivity
  have hZ_coord_le : ∀ (a : Fin data.k) (u : Fin (data.grpCard i)), |data.Z a (eGrp u) / normZ| ≤ 1 := fun a u => by
    rw [abs_div, abs_of_pos hnormZ_pos, div_le_one hnormZ_pos]
    have h1 := data.Z_full_norm (eGrp u)
    have hsq : (data.Z a (eGrp u)) ^ 2 ≤ normZ ^ 2 := by
      have hle := Finset.single_le_sum (f := fun b : Fin data.k => (data.Z b (eGrp u)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have hsq_eq : normZ ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) := by
        dsimp only [normZ]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      unfold l2NormSq at h1; linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnormZ_pos.le] at hrt
  have hE_coord_le : ∀ (c : Fin q) (u : Fin (data.grpCard i)), |data.E c (eGrp u) / normE| ≤ 1 := fun c u => by
    rw [abs_div, abs_of_pos hnormE_pos, div_le_one hnormE_pos]
    have h1 := data.E_norm (eGrp u)
    have hsq : (data.E c (eGrp u)) ^ 2 ≤ normE ^ 2 := by
      have hle := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' (eGrp u)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      have hsq_eq : normE ^ 2 = 4 * (q : ℝ) * ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
        dsimp only [normE]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      unfold l2NormSq at h1; linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnormE_pos.le] at hrt
  -- Build combined row table `aExt`: `1` = count, `2..1+k` = `Z/normZ`, `2+k..1+k+q` = `E/normE`, `2+k+q..` = shifted `aRow`!
  let aExt : ℕ+ → Fin (data.grpCard i) → ℝ := fun p u =>
    if p.1 = 1 then 1
    else if h1 : p.1 - 2 < data.k then data.Z ⟨p.1 - 2, h1⟩ (eGrp u) / normZ
    else if h2 : p.1 - 2 - data.k < q then data.E ⟨p.1 - 2 - data.k, h2⟩ (eGrp u) / normE
    else aRow ⟨p.1 - data.k - q, by have := p.2; omega⟩ u
  have haExt_b : ∀ p u, |aExt p u| ≤ 1 := fun p u => by
    dsimp only [aExt]; split_ifs with h1 h2 h3
    · norm_num
    · exact hZ_coord_le _ u
    · exact hE_coord_le _ u
    · exact haRow _ u
  have haExt_1 : ∀ u, aExt 1 u = 1 := fun u => by
    dsimp only [aExt]; exact ite_eq_left (by rfl : (1 : ℕ+).1 = 1)
  obtain ⟨t_raw, _, _, ht_end, ht_sep, ht_row⟩ :=
    lem_support hm_pos aExt zNew haExt_b haExt_1 hzNew γNew mNew cNew hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ∅
  -- Snap `t_raw` to `G` avoiding `B_prev` with window `w = 1 / (900000 * nPre i)` and `δ_sep = q^{-6000} / nPre i`!
  let δ_sep : ℝ := (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)
  let w : ℝ := 1 / (900000 * (data.nPre i : ℝ))
  have hδ_pos : 0 < δ_sep := by dsimp only [δ_sep]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hw_le_raw : 3 * w ≤ 1 / (150000 * (data.grpCard i : ℝ)) := by
    have hcard_le : (data.grpCard i : ℝ) ≤ 2 * (data.nPre i : ℝ) := (data.nPre_card_bounds i).2
    have h1 : 3 * w = 1 / (300000 * (data.nPre i : ℝ)) := by dsimp only [w]; field_simp [hn_pos.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2w_le : 2 * w + 2 * δ_sep ≤ 1 / (data.nPre i : ℝ) := by
    have hq_inv : (q : ℝ) ^ (-6000 : ℤ) ≤ 1 / 4 := by
      have h1 : (q : ℝ) ^ (-6000 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h1
      have h4 : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      exact h1.trans ((inv_anti₀ (by norm_num) h4).trans_eq (by norm_num))
    have hδ_le : δ_sep ≤ (1 / 4 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hq_inv hn_pos.le
    dsimp only [w]
    have : 2 * (1 / (900000 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) ≤ 1 / (data.nPre i : ℝ) := by
      rw [show 2 * (1 / (900000 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) =
          ((1 / 450000 + 1 / 2 : ℝ)) / (data.nPre i : ℝ) by field_simp [hn_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith
  have hroom_w : 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep) ≤ 2 * w := by
    have hcoef : 2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4 ≤ (q : ℝ) ^ (2 : ℕ) := by
      have h1 : (((4 * q + 1 + 1 : ℕ) : ℝ)) = 4 * (q : ℝ) + 2 := by push_cast; ring
      rw [h1]
      have h100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      nlinarith only [h100]
    have hsmall : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) ≤ 2 / 900000 := by
      have h1 : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) = (q : ℝ) ^ (-5998 : ℤ) := by
        rw [← zpow_natCast (q : ℝ) 2, ← zpow_add₀ hq_pos.ne']; congr 1
      rw [h1]
      have h2 : (q : ℝ) ^ (-5998 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h2
      have hbig : (900000 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (900000 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 900000) hbig
      linarith
    have hLHS : 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep) =
        (2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4) * δ_sep := by ring
    rw [hLHS]
    calc (2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4) * δ_sep
        ≤ (q : ℝ) ^ (2 : ℕ) * δ_sep := mul_le_mul_of_nonneg_right hcoef hδ_pos.le
      _ = ((q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ)) / (data.nPre i : ℝ) := by dsimp only [δ_sep]; ring
      _ ≤ (2 / 900000 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hsmall hn_pos.le
      _ = 2 * w := by dsimp only [w]; field_simp [hn_pos.ne']
  obtain ⟨idx, hclose, hsep_end, hsep_prev, hsep_mut2⟩ :=
    snap_marks_avoiding_B hK hG_pos hδ_pos hw_pos hK_fine B_prev (4 * q + 1)
      (fun a b hab => hB_sparse a b (hab.trans h2w_le)) hroom_w t_raw
      (fun u => ⟨by linarith [(ht_end u).1], by linarith [(ht_end u).2]⟩)
      (fun u₁ u₂ hne => by linarith [ht_sep u₁ u₂ hne])
  -- At EVERY `t ∈ [0, 1]`, at most ONE index `u` flips between `G (idx u) ≤ t` and `t_raw u ≤ t`!
  have hflip_one : ∀ t : ℝ, (Finset.univ.filter fun u : Fin (data.grpCard i) =>
      (G (idx u) ≤ t) ≠ (t_raw u ≤ t)).card ≤ 1 := fun t => by
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    by_contra hne
    have hnear : ∀ u, ((G (idx u) ≤ t) ≠ (t_raw u ≤ t)) → |t_raw u - t| ≤ w := fun u hd => by
      have habs := abs_le.mp (hclose u)
      by_cases h1 : G (idx u) ≤ t
      · have h2 : ¬(t_raw u ≤ t) := fun hr => hd (by simp [h1, hr])
        push Not at h2; rw [abs_of_pos (by linarith)]; linarith
      · have h2 : t_raw u ≤ t := by by_contra hnr; exact hd (by simp [h1, hnr])
        push Not at h1; rw [abs_of_nonpos (by linarith)]; linarith
    have hn1 := hnear u₁ (Finset.mem_filter.mp hu₁).2
    have hn2 := hnear u₂ (Finset.mem_filter.mp hu₂).2
    have htri : |t_raw u₁ - t_raw u₂| ≤ |t_raw u₁ - t| + |t_raw u₂ - t| := by
      have := abs_sub_le (t_raw u₁) t (t_raw u₂); rwa [abs_sub_comm t (t_raw u₂)] at this
    linarith [ht_sep u₁ u₂ hne]
  have hrow_snapped : ∀ t, 0 ≤ t → t ≤ 1 → ∀ p : ℕ+,
      |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt p u| ≤
        (30004 * (2 ^ 12 : ℝ) + 1) * (p.1 : ℝ) ^ (12 : ℕ) := fun t ht0 ht1 p => by
    have hrew : ∀ u, qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t := fun u => hqTilde_eq u t ht0 ht1
    simp_rw [hrew]
    have hdiff : |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u -
          ∑ u : Fin (data.grpCard i), ((if t_raw u ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u| ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      let S_d := Finset.univ.filter fun u : Fin (data.grpCard i) => (G (idx u) ≤ t) ≠ (t_raw u ≤ t)
      have hsub : ∑ u : Fin (data.grpCard i), (((if G (idx u) ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u -
            ((if t_raw u ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u) =
          ∑ u ∈ S_d, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_raw u ≤ t then (1 : ℝ) else 0)) * aExt p u := by
        rw [← Finset.sum_subset (Finset.subset_univ S_d) fun u _ hu => by
          have heq : (G (idx u) ≤ t) = (t_raw u ≤ t) := by
            by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          simp [heq]]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hsub]
      calc |∑ u ∈ S_d, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_raw u ≤ t then (1 : ℝ) else 0)) * aExt p u|
          ≤ ∑ u ∈ S_d, |((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_raw u ≤ t then (1 : ℝ) else 0)) * aExt p u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ S_d, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]
            have h1 : |(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_raw u ≤ t then (1 : ℝ) else 0)| ≤ 1 := by
              split_ifs <;> norm_num
            exact (mul_le_mul h1 (haExt_b p u) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (S_d.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hflip_one t
    have hraw := ht_row t ht0 ht1 p
    have htri := abs_add_le
      (∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u -
        ∑ u : Fin (data.grpCard i), ((if t_raw u ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u)
      (∑ u : Fin (data.grpCard i), ((if t_raw u ≤ t then (1 : ℝ) else 0) - (t + ∑' l, zNew l u * γNew l t)) * aExt p u)
    rw [sub_add_cancel] at htri
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
    nlinarith
  have hconst_q : (30004 * (2 ^ 12 : ℝ) + 1) * (4 * (q : ℝ)) ^ (12 : ℕ) ≤ (q : ℝ) ^ (20 : ℕ) := by
    have h1 : (30004 * (2 ^ 12 : ℝ) + 1) * (4 : ℝ) ^ (12 : ℕ) ≤ (q : ℝ) ^ (8 : ℕ) := by
      have hc : (30004 * (2 ^ 12 : ℝ) + 1) * (4 : ℝ) ^ (12 : ℕ) ≤ (10 : ℝ) ^ (1000 : ℕ) := by
        have h16 : (30004 * (2 ^ 12 : ℝ) + 1) * (4 : ℝ) ^ (12 : ℕ) ≤ (10 : ℝ) ^ (18 : ℕ) := by norm_num
        exact h16.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact hc.trans (hq10.trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num)))
    calc (30004 * (2 ^ 12 : ℝ) + 1) * (4 * (q : ℝ)) ^ (12 : ℕ)
        = ((30004 * (2 ^ 12 : ℝ) + 1) * (4 : ℝ) ^ (12 : ℕ)) * (q : ℝ) ^ (12 : ℕ) := by rw [mul_pow]; ring
      _ ≤ (q : ℝ) ^ (8 : ℕ) * (q : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (q : ℝ) ^ (20 : ℕ) := (pow_add _ _ _).symm
  refine ⟨{
    idx := idx
    sep_end := hsep_end
    sep_prev := hsep_prev
    sep_mut := fun u₁ u₂ hne => by linarith [hsep_mut2 u₁ u₂ hne]
    E_row_bound := fun t ht0 ht1 c => by
      let p_c : ℕ+ := ⟨c.1 + 2 + data.k, by omega⟩
      have ha_eq : ∀ u, aExt p_c u = data.E c (eGrp u) / normE := fun u => by
        dsimp only [aExt, p_c]
        have h1 : c.1 + 2 + data.k ≠ 1 := by omega
        have h2 : ¬(c.1 + 2 + data.k - 2 < data.k) := by omega
        have h3 : c.1 + 2 + data.k - 2 - data.k < q := by have := c.2; omega
        rw [ite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        congr 2; exact Fin.ext (by change c.1 + 2 + data.k - 2 - data.k = c.1; omega)
      have hrew : ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
            (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))) =
          ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt p_c u :=
        Finset.sum_congr rfl fun u _ => by rw [ha_eq u]
      rw [hrew]
      have hp_le : (p_c.1 : ℝ) ≤ 4 * (q : ℝ) := by
        have : c.1 + 2 + data.k ≤ 4 * q := by have := c.2; omega
        exact_mod_cast this
      exact (hrow_snapped t ht0 ht1 p_c).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12) (by positivity)).trans
          (hconst_q.trans (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num))))
    a_row_bound := fun t ht0 ht1 p => by
      by_cases hp1 : p.1 = 1
      · have hpe : p = 1 := PNat.eq hp1; subst hpe
        have hrew : ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow 1 u =
            ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt 1 u :=
          Finset.sum_congr rfl fun u _ => by rw [haRow1 u, haExt_1 u]
        rw [hrew]
        have h1 : (30004 * (2 ^ 12 : ℝ) + 1) ≤ (q : ℝ) ^ (1020 : ℕ) :=
          ((le_ten_pow_1000 (by norm_num : 30004 * (2 ^ 12 : ℝ) + 1 ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans
            (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
        have h1_12 : (((1 : ℕ+).1 : ℝ)) ^ (12 : ℕ) = 1 := by change ((1 : ℕ) : ℝ) ^ 12 = 1; norm_num
        have hsn := hrow_snapped t ht0 ht1 1
        rw [h1_12, mul_one] at hsn ⊢
        exact hsn.trans h1
      · let p' : ℕ+ := ⟨p.1 + data.k + q, by have := p.2; omega⟩
        have ha_eq : ∀ u, aExt p' u = aRow p u := fun u => by
          dsimp only [aExt, p']
          have h1 : p.1 + data.k + q ≠ 1 := by have := p.2; omega
          have h2 : ¬(p.1 + data.k + q - 2 < data.k) := by have := p.2; omega
          have h3 : ¬(p.1 + data.k + q - 2 - data.k < q) := by have := p.2; omega
          rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          congr 1; exact PNat.eq (by change p.1 + data.k + q - data.k - q = p.1; omega)
        have hrew : ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p u =
            ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt p' u :=
          Finset.sum_congr rfl fun u _ => by rw [ha_eq u]
        rw [hrew]
        have hp'_le : (p'.1 : ℝ) ≤ (4 * (q : ℝ)) * (p.1 : ℝ) := by
          have : p.1 + data.k + q ≤ (4 * q) * p.1 := by have := p.2; nlinarith
          exact_mod_cast this
        calc |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt p' u|
            ≤ (30004 * (2 ^ 12 : ℝ) + 1) * (p'.1 : ℝ) ^ (12 : ℕ) := hrow_snapped t ht0 ht1 p'
          _ ≤ (30004 * (2 ^ 12 : ℝ) + 1) * ((4 * (q : ℝ)) * (p.1 : ℝ)) ^ (12 : ℕ) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp'_le 12) (by positivity)
          _ = ((30004 * (2 ^ 12 : ℝ) + 1) * (4 * (q : ℝ)) ^ (12 : ℕ)) * (p.1 : ℝ) ^ (12 : ℕ) := by rw [mul_pow]; ring
          _ ≤ (q : ℝ) ^ (20 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hconst_q (by positivity)
          _ ≤ (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)) (by positivity)
    eta_norm := fun t ht0 ht1 => by
      have hcoord : ∀ a : Fin data.k,
          |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)| ≤
            normZ * (q : ℝ) ^ (20 : ℕ) := fun a => by
        let p_a : ℕ+ := ⟨a.1 + 2, by omega⟩
        have ha_eq : ∀ u, aExt p_a u = data.Z a (eGrp u) / normZ := fun u => by
          dsimp only [aExt, p_a]
          have h1 : a.1 + 2 ≠ 1 := by omega
          have h2 : a.1 + 2 - 2 < data.k := by have := a.2; omega
          rw [ite_eq_right h1, dite_eq_left h2]
          congr 2
        have hrew : ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u) =
            normZ * ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aExt p_a u := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [ha_eq u]; field_simp [hnormZ_pos.ne']
        rw [hrew, abs_mul, abs_of_pos hnormZ_pos]
        have hp_le : (p_a.1 : ℝ) ≤ 4 * (q : ℝ) := by
          have : a.1 + 2 ≤ 4 * q := by have := a.2; omega
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left ((hrow_snapped t ht0 ht1 p_a).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12) (by positivity)).trans hconst_q))
          hnormZ_pos.le
      unfold l2Norm l2NormSq
      have hsq : ∑ a : Fin data.k,
            (∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)) ^ 2 ≤
          ((q : ℝ) ^ (102000 : ℕ)) ^ 2 := by
        have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
        have hbound_sq : (2 * (q : ℝ)) * (normZ * (q : ℝ) ^ (20 : ℕ)) ^ 2 ≤ ((q : ℝ) ^ (102000 : ℕ)) ^ 2 := by
          have hnormZ_sq : normZ ^ 2 = 16 * (q : ℝ) ^ (200001 : ℕ) := by
            dsimp only [normZ]
            rw [mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt hq_pos.le, mul_assoc,
              show (4 : ℝ) ^ 2 = 16 by norm_num,
              show (q : ℝ) ^ (100000 * 2) * (q : ℝ) = (q : ℝ) ^ (200001 : ℕ) by
                rw [show (200001 : ℕ) = 100000 * 2 + 1 from rfl]; exact (pow_succ (q : ℝ) (100000 * 2)).symm]
          rw [mul_pow, hnormZ_sq, ← pow_mul, ← pow_mul]
          have h32 : (32 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (32 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
          calc (2 * (q : ℝ)) * (16 * (q : ℝ) ^ (200001 : ℕ) * (q : ℝ) ^ (20 * 2))
              = 32 * ((q : ℝ) * ((q : ℝ) ^ (200001 : ℕ) * (q : ℝ) ^ (20 * 2))) := by ring
            _ = 32 * (q : ℝ) ^ (200042 : ℕ) := by
                rw [← pow_add, ← pow_succ']
            _ ≤ (q : ℝ) * (q : ℝ) ^ (200042 : ℕ) := mul_le_mul_of_nonneg_right h32 (by positivity)
            _ = (q : ℝ) ^ (200043 : ℕ) := by
                rw [show (200043 : ℕ) = 200042 + 1 from rfl]; exact (pow_succ' (q : ℝ) 200042).symm
            _ ≤ (q : ℝ) ^ (102000 * 2) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        calc ∑ a : Fin data.k,
              (∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)) ^ 2
            ≤ ∑ _a : Fin data.k, (normZ * (q : ℝ) ^ (20 : ℕ)) ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
          _ = (data.k : ℝ) * (normZ * (q : ℝ) ^ (20 : ℕ)) ^ 2 := by simp
          _ ≤ (2 * (q : ℝ)) * (normZ * (q : ℝ) ^ (20 : ℕ)) ^ 2 := mul_le_mul_of_nonneg_right hk_r (by positivity)
          _ ≤ ((q : ℝ) ^ (102000 : ℕ)) ^ 2 := hbound_sq
      calc Real.sqrt _ ≤ Real.sqrt (((q : ℝ) ^ (102000 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (q : ℝ) ^ (102000 : ℕ) := Real.sqrt_sq (by positivity)
    decomp := fun hpos => (by omega : False).elim }⟩

/-! ### Part 4: Positive-Rank Group Realization (`r_i > 0`) — Single-Period (`M_per = 1`) -/

/-- Helper: `l2Norm` triangle inequality for a finite linear combination of vectors `Z · (eGrp u)`! -/
private lemma l2Norm_lincomb_Z_le {q nList m_i : ℕ} (hq1 : 1 ≤ q)
    {X : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ)) X)
    (eGrp : Fin m_i ↪ Fin nList) (c : Fin m_i → ℝ) :
    l2Norm (fun a : Fin data.k => ∑ u : Fin m_i, c u * data.Z a (eGrp u)) ≤
      (∑ u : Fin m_i, |c u|) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hZ_norm : ∀ u : Fin m_i,
      l2Norm (fun a : Fin data.k => data.Z a (eGrp u)) ≤ 4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ) := fun u => by
    unfold l2Norm
    have hsq : l2NormSq (fun a : Fin data.k => data.Z a (eGrp u)) ≤
        (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) ^ 2 := by
      have h1 := data.Z_full_norm (eGrp u)
      have h2 : (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) ^ 2 =
          16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      linarith
    calc Real.sqrt (l2NormSq _) ≤ Real.sqrt ((4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ) := Real.sqrt_sq (by positivity)
  -- Induction on finite sum using `l2Norm_add_le` and `l2Norm_smul`!
  have hsum : ∀ (S : Finset (Fin m_i)),
      l2Norm (fun a : Fin data.k => ∑ u ∈ S, c u * data.Z a (eGrp u)) ≤
        ∑ u ∈ S, |c u| * l2Norm (fun a : Fin data.k => data.Z a (eGrp u)) := fun S => by
    classical
    induction S using Finset.induction with
    | empty => simp [l2Norm, l2NormSq]
    | insert u S hu ih =>
      have hfn : (fun a : Fin data.k => ∑ w ∈ insert u S, c w * data.Z a (eGrp w)) =
          (fun a => c u * data.Z a (eGrp u)) + (fun a => ∑ w ∈ S, c w * data.Z a (eGrp w)) := by
        ext a; simp [Finset.sum_insert hu]
      rw [hfn, Finset.sum_insert hu]
      have hsm : l2Norm (fun a : Fin data.k => c u * data.Z a (eGrp u)) =
          |c u| * l2Norm (fun a : Fin data.k => data.Z a (eGrp u)) := by
        unfold l2Norm l2NormSq
        have hrew : ∑ a : Fin data.k, (c u * data.Z a (eGrp u)) ^ 2 =
            (c u) ^ 2 * ∑ a : Fin data.k, (data.Z a (eGrp u)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_pow _ _ 2
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact (l2Norm_add_le _ _).trans (by rw [hsm]; exact add_le_add le_rfl ih)
  calc l2Norm (fun a : Fin data.k => ∑ u : Fin m_i, c u * data.Z a (eGrp u))
      ≤ ∑ u : Fin m_i, |c u| * l2Norm (fun a : Fin data.k => data.Z a (eGrp u)) := hsum Finset.univ
    _ ≤ ∑ u : Fin m_i, |c u| * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hZ_norm u) (abs_nonneg _)
    _ = (∑ u : Fin m_i, |c u|) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) := (Finset.sum_mul ..).symm

/-- Single-period (`priorPerExp q (data.nPre i) = 0`, i.e., `data.nPre i ≤ q^{1000}`) positive-rank
group realization (`0 < data.r i`), returning a complete `GroupWitness`! -/
private theorem prior_group_realize_pos_single {d m q nList K : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ x, extStarNorm E (S x) ≤ Real.sqrt (q : ℝ) * l2Norm x)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri_pos : 0 < data.r i)
    (hper0 : priorPerExp q (data.nPre i) = 0)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    (B_prev : Finset ℝ)
    (hB_sparse : ∀ a b : ℝ, b - a ≤ 1 / (data.nPre i : ℝ) →
      (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ 4 * q + 1)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1)
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_0 : ∀ u, qTilde u 0 = 0)
    (hqTilde_slope : ∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x))
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (hnodeLaw : ∀ s, IsProbVec (nodeLaw s))
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star) :
    Nonempty (GroupWitness E Ksub b S v coord data (prior_large_q_facts hq).1 i eGrp G B_prev aRow qTilde nodeLaw A_star) := by
  classical
  obtain ⟨hq1, hq2, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  let N : ℕ := data.grpCard i
  have hN1 : 1 ≤ N := data.grpCard_pos i
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hn_le_2q1000 : (data.nPre i : ℝ) ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := by
    rcases priorPerExp_bounds hq1 (data.nPre_pos i) with ⟨_, hle, _⟩ | ⟨_, _, hp_le⟩
    · linarith
    · rw [hper0] at hp_le; norm_num at hp_le
      have := (le_div_iff₀ hn_pos).mp hp_le; linarith
  have hN_le_4q1000 : (N : ℝ) ≤ 4 * (q : ℝ) ^ (1000 : ℕ) :=
    (data.nPre_card_bounds i).2.trans (by linarith)
  have hN_le_6q1000 : N ≤ 6 * q ^ 1000 := by
    have : (N : ℝ) ≤ ((6 * q ^ 1000 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- Since `nPre i ≤ 2 * q^{1000} ≤ q^{10^9}`, the mesh exponent `priorMeshExp q (data.nPre i)` is `0`!
  have hmesh0 : priorMeshExp q (data.nPre i) = 0 := by
    unfold priorMeshExp
    have hle : (data.nPre i : ℝ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) := by
      have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      calc (data.nPre i : ℝ) ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := hn_le_2q1000
        _ ≤ (q : ℝ) * (q : ℝ) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_right h2q (by positivity)
        _ = (q : ℝ) ^ (1001 : ℕ) := (pow_succ' _ _).symm
        _ ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    rw [ite_eq_left hle]
  -- Lifted augmented columns from `prior_aug_column_lift`:
  let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
  let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
  let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
  let vHat : Fin nList → (Fin (m + data.k) → ℝ) := fun j => augJoin (v j - S (coord (v j))) (fun a => data.Z a j)
  obtain ⟨hvHat_mem, _, hvHat_norm, hfr_step, _⟩ :=
    prior_aug_column_lift hq E hKH coord S hS_mod hS_norm v hvH hv_norm data
  have hLH : Hhat (i.1 + 1) ≤ Hhat i.1 :=
    augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
  have hPosDefHat : PosDefOnΛ Ehat (Hhat (i.1 + 1)) :=
    posDefOnΛ_aug E hPosDef _ S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
  have hri_le_2q : data.r i ≤ 2 * q := by
    have h1 : data.r i ≤ data.k := by
      rw [← data.blockCard i]
      calc (Finset.univ.filter fun a : Fin data.k => data.blockOf a = i).card
          ≤ (Finset.univ : Finset (Fin data.k)).card := Finset.card_le_univ _
        _ = data.k := Fintype.card_fin data.k
    omega
  -- Order the single period via `prior_period_order` using node `s0 = 0`!
  let s0 : Fin (2 ^ priorMeshExp q (data.nPre i)) := ⟨0, by positivity⟩
  obtain ⟨π, hπ_ord⟩ := prior_period_order hd hN1 hq hN_le_6q1000 Ehat hLH hPosDefHat
    (hfr_step i) hri_pos hri_le_2q hb_lo hb1 h2q (hnodeLaw s0)
    (fun u => vHat (eGrp u)) (fun u => by simpa [heGrp u] using hvHat_mem (eGrp u))
    (fun u => hvHat_norm (eGrp u)) hIH hA1 hA_ge
  -- Place `N` marks in windows centered at `((j + 1/2) / N)` with half-width `w = 1 / (200 * nPre i)`!
  let δ_sep : ℝ := (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)
  let w : ℝ := 1 / (200 * (data.nPre i : ℝ))
  have hδ_pos : 0 < δ_sep := by dsimp only [δ_sep]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hw_le_ten : w ≤ 1 / (10 * (N : ℝ)) := by
    have h1 : 10 * (N : ℝ) ≤ 200 * (data.nPre i : ℝ) := by linarith [(data.nPre_card_bounds i).2]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h2w_le : 2 * w + 2 * δ_sep ≤ 1 / (data.nPre i : ℝ) := by
    have hq_inv : (q : ℝ) ^ (-6000 : ℤ) ≤ 1 / 4 := by
      have h1 : (q : ℝ) ^ (-6000 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h1
      have h4 : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      exact h1.trans ((inv_anti₀ (by norm_num) h4).trans_eq (by norm_num))
    have hδ_le : δ_sep ≤ (1 / 4 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hq_inv hn_pos.le
    dsimp only [w]
    have hsum : 2 * (1 / (200 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) ≤ 1 / (data.nPre i : ℝ) := by
      rw [show 2 * (1 / (200 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) =
          (1 / 100 + 1 / 2 : ℝ) / (data.nPre i : ℝ) by field_simp [hn_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith
  have hroom_w : 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep) ≤ 2 * w := by
    have hcoef : 2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4 ≤ (q : ℝ) ^ (2 : ℕ) := by
      have h1 : (((4 * q + 1 + 1 : ℕ) : ℝ)) = 4 * (q : ℝ) + 2 := by push_cast; ring
      rw [h1]
      have h100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      nlinarith only [h100]
    have hsmall : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) ≤ 2 / 200 := by
      have h1 : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) = (q : ℝ) ^ (-5998 : ℤ) := by
        rw [← zpow_natCast (q : ℝ) 2, ← zpow_add₀ hq_pos.ne']; congr 1
      rw [h1]
      have h2 : (q : ℝ) ^ (-5998 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h2
      have hbig : (200 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (200 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 200) hbig
      linarith
    calc 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep)
        = (2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4) * δ_sep := by ring
      _ ≤ (q : ℝ) ^ (2 : ℕ) * δ_sep := mul_le_mul_of_nonneg_right hcoef hδ_pos.le
      _ = ((q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ)) / (data.nPre i : ℝ) := by dsimp only [δ_sep]; ring
      _ ≤ (2 / 200 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hsmall hn_pos.le
      _ = 2 * w := by dsimp only [w]; field_simp [hn_pos.ne']
  let cTgt : Fin N → ℝ := fun j => ((j.1 : ℝ) + 1 / 2) / (N : ℝ)
  have hcTgt_in : ∀ j : Fin N, w ≤ cTgt j ∧ cTgt j ≤ 1 - w := fun j => by
    have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    have hj_lt : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.2
    have h1 : 1 / (2 * (N : ℝ)) ≤ cTgt j := by
      dsimp only [cTgt]; rw [show 1 / (2 * (N : ℝ)) = (1 / 2 : ℝ) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have h2 : cTgt j ≤ 1 - 1 / (2 * (N : ℝ)) := by
      dsimp only [cTgt]; rw [show 1 - 1 / (2 * (N : ℝ)) = ((N : ℝ) - 1 / 2) / (N : ℝ) by field_simp [hN_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have h10 : w ≤ 1 / (2 * (N : ℝ)) := hw_le_ten.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    exact ⟨h10.trans h1, h2.trans (by linarith)⟩
  have hcTgt_disj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → 2 * w ≤ |cTgt j₁ - cTgt j₂| := fun j₁ j₂ hne => by
    have h2w_le_inv : 2 * w ≤ 1 / (N : ℝ) := by
      have : 2 * (1 / (10 * (N : ℝ))) ≤ 1 / (N : ℝ) := by
        rw [show 2 * (1 / (10 * (N : ℝ))) = (1 / 5 : ℝ) / (N : ℝ) by field_simp [hN_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
      linarith
    have hdiff : 1 / (N : ℝ) ≤ |cTgt j₁ - cTgt j₂| := by
      dsimp only [cTgt]
      rw [← sub_div, abs_div, abs_of_pos hN_pos, show ((j₁.1 : ℝ) + 1 / 2) - ((j₂.1 : ℝ) + 1 / 2) = (j₁.1 : ℝ) - (j₂.1 : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hne_v : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    exact h2w_le_inv.trans hdiff
  obtain ⟨idxOrd, hclose, hsep_end, hsep_prev, hsep_mut2⟩ :=
    snap_marks_avoiding_B hK hG_pos hδ_pos hw_pos hK_fine B_prev (4 * q + 1)
      (fun a b hab => hB_sparse a b (hab.trans h2w_le)) hroom_w cTgt hcTgt_in hcTgt_disj
  -- Assign mark `idx u := idxOrd (π.symm u)` so `idx (π j) = idxOrd j`!
  let idx : Fin N → Fin K := fun u => idxOrd (π.symm u)
  have htau_prop := nearly_uniform_marks_count hN1 (fun j : Fin N => G (idxOrd j)) fun j =>
    (hclose j).trans (by linarith)
  have hq_abs2 : ∀ u t, 0 ≤ t → t ≤ 1 → |(if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t| ≤ 3 := fun u t ht0 ht1 => by
    have hqt : |qTilde u t - t| ≤ (q : ℝ) ^ (-90000 : ℤ) * t := by
      have h := hqTilde_slope u 0 t le_rfl ht0 ht1
      rwa [hqTilde_0 u, sub_zero, sub_zero] at h
    have hq_tiny : (q : ℝ) ^ (-90000 : ℤ) ≤ 1 := by
      have : (q : ℝ) ^ (-90000 : ℤ) ≤ (q : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      simpa using this
    have hqt_le : |qTilde u t| ≤ 2 := by
      have h1 : |qTilde u t| ≤ |qTilde u t - t| + |t| := by have := abs_add_le (qTilde u t - t) t; rwa [sub_add_cancel] at this
      rw [abs_of_nonneg ht0] at h1
      nlinarith
    have hind : |(if G (idx u) ≤ t then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    exact (abs_sub _ _).trans (by linarith)
  have h3N_le : 3 * (N : ℝ) ≤ (q : ℝ) ^ (1020 : ℕ) := by
    have h12 : (12 : ℝ) ≤ (q : ℝ) ^ (20 : ℕ) :=
      ((le_ten_pow_1000 (by norm_num : (12 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
    calc 3 * (N : ℝ) ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by linarith
      _ ≤ (q : ℝ) ^ (20 : ℕ) * (q : ℝ) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (q : ℝ) ^ (1020 : ℕ) := (pow_add _ _ _).symm
  refine ⟨{
    idx := idx
    sep_end := fun u => hsep_end (π.symm u)
    sep_prev := fun u x hx => hsep_prev (π.symm u) x hx
    sep_mut := fun u₁ u₂ hne => by
      have hne' : π.symm u₁ ≠ π.symm u₂ := fun h => hne (π.symm.injective h)
      linarith [hsep_mut2 (π.symm u₁) (π.symm u₂) hne']
    E_row_bound := fun t ht0 ht1 c => by
      have hnormE_pos : 0 < 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by positivity
      have hE_le1 : ∀ u, |data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))| ≤ 1 := fun u => by
        rw [abs_div, abs_of_pos hnormE_pos, div_le_one hnormE_pos]
        have hsq : (data.E c (eGrp u)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
          have h1 := data.E_norm (eGrp u)
          have hle := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' (eGrp u)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
          have h2 : (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) ^ 2 = 4 * (q : ℝ) * ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
          unfold l2NormSq at h1; linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnormE_pos.le] at hrt
      calc |∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
              (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))|
          ≤ ∑ u : Fin N, |((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
              (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin N, (3 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; exact (mul_le_mul (hq_abs2 u t ht0 ht1) (hE_le1 u) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
        _ = 3 * (N : ℝ) := by simp; ring
        _ ≤ (q : ℝ) ^ (1020 : ℕ) := h3N_le
    a_row_bound := fun t ht0 ht1 p => by
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
      calc |∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p u|
          ≤ ∑ u : Fin N, |((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin N, (3 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; exact (mul_le_mul (hq_abs2 u t ht0 ht1) (haRow p u) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
        _ = 3 * (N : ℝ) := by simp; ring
        _ ≤ (q : ℝ) ^ (1020 : ℕ) * 1 := by linarith
        _ ≤ (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
    eta_norm := fun t ht0 ht1 => by
      have hlin := l2Norm_lincomb_Z_le hq1 data eGrp (fun u => (if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t)
      have hsum3 : ∑ u : Fin N, |(if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t| ≤ 3 * (N : ℝ) := by
        calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, (3 : ℝ) := Finset.sum_le_sum fun u _ => hq_abs2 u t ht0 ht1
          _ = 3 * (N : ℝ) := by simp; ring
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
          _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
      have h4 : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      calc l2Norm _ ≤ (3 * (N : ℝ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
            hlin.trans (mul_le_mul_of_nonneg_right hsum3 (by positivity))
        _ ≤ (q : ℝ) ^ (1020 : ℕ) * ((q : ℝ) * (q : ℝ) ^ (100000 : ℕ) * (q : ℝ)) :=
            mul_le_mul h3N_le (mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) hrtq (Real.sqrt_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (q : ℝ) ^ (101022 : ℕ) := by
            rw [← pow_succ', ← pow_succ, ← pow_add]
        _ ≤ (q : ℝ) ^ (102000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    decomp := fun _ t ht0 ht1 => by
      let S_lt : Finset (Fin N) := Finset.univ.filter fun j : Fin N => G (idxOrd j) ≤ t
      let kCard : ℕ := S_lt.card
      have hk_leN : kCard ≤ N := by
        calc S_lt.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      have hS_lt_eq : S_lt = Finset.univ.filter fun j : Fin N => j.1 < kCard := by
        -- Because `G (idxOrd j)` is strictly increasing in `j`, any downward-closed subset of `Fin N` is `{j | j.1 < kCard}`!
        have hdown : ∀ j₁ j₂ : Fin N, j₁.1 ≤ j₂.1 → j₂ ∈ S_lt → j₁ ∈ S_lt := fun j₁ j₂ hle hj₂ => by
          rw [Finset.mem_filter] at hj₂ ⊢
          exact ⟨Finset.mem_univ _, (htau_prop.1.monotone hle).trans hj₂.2⟩
        have hsub : Finset.univ.filter (fun j : Fin N => j.1 < kCard) ⊆ S_lt := by
          intro j hj
          by_contra hnot
          have hj_lt : j.1 < kCard := (Finset.mem_filter.mp hj).2
          have hS_sub : S_lt ⊆ Finset.univ.filter (fun l : Fin N => l.1 < j.1) := fun l hl => by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge; exact hnot (hdown j l hge hl)
          have hcard_lt : (Finset.univ.filter (fun l : Fin N => l.1 < j.1)).card = j.1 := by
            have hbij : (Finset.univ.filter (fun l : Fin N => l.1 < j.1)).card = (Finset.univ : Finset (Fin j.1)).card :=
              (Finset.card_bij (fun (a : Fin j.1) _ => (⟨a.1, lt_trans a.2 j.2⟩ : Fin N))
                (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          have hle := Finset.card_le_card hS_sub
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (by
          have hbij : (Finset.univ.filter (fun j : Fin N => j.1 < kCard)).card = (Finset.univ : Finset (Fin kCard)).card :=
            (Finset.card_bij (fun (a : Fin kCard) _ => Fin.castLE hk_leN a)
              (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
          rw [hbij, Finset.card_univ, Fintype.card_fin])).symm
      have hcnt : |(kCard : ℝ) - (N : ℝ) * t| ≤ 2 := htau_prop.2.2 t ⟨ht0, ht1⟩
      -- Define `term 0 = 0`, `term 1 = 0`, `term 2 = centered prefix on Z`, and `α u = (kCard / N - t) + (t - qTilde u t)`!
      let prefZ : Fin data.k → ℝ := fun a =>
        (∑ j : Fin kCard, data.Z a (eGrp (π (Fin.castLE hk_leN j)))) -
        ((kCard : ℝ) / (N : ℝ)) * ∑ u : Fin N, data.Z a (eGrp u)
      let term : Fin 3 → Fin data.k → ℝ := fun r => if r = 2 then prefZ else 0
      let α : Fin N → ℝ := fun u => ((kCard : ℝ) / (N : ℝ) - t) + (t - qTilde u t)
      refine ⟨fun _ => s0, term, α, fun _ => Or.inl hmesh0, ?_, ?_, ?_, ?_⟩
      · -- (b) Support on blocks `≥ i` and `l2Norm ≤ q^{200000}`:
        intro r
        by_cases hr2 : r = 2
        · subst hr2; dsimp only [term]; rw [ite_eq_left rfl]
          constructor
          · intro a ha
            dsimp only [prefZ]
            have h0 : ∀ u : Fin N, data.Z a (eGrp u) = 0 := fun u => by
              have hlt : (data.blockOf a).1 < (data.groupOf (eGrp u)).1 := by rw [heGrp u]; exact ha
              exact data.Z_lower_tri a (eGrp u) hlt
            simp [h0]
          · -- Write `prefZ` as a linear combination of `Z · (eGrp u)` with `ℓ_1` sum `≤ 2 * N`!
            have hrew : prefZ = fun a => ∑ u : Fin N,
                ((if (π.symm u).1 < kCard then (1 : ℝ) else 0) - (kCard : ℝ) / (N : ℝ)) * data.Z a (eGrp u) := by
              ext a; dsimp only [prefZ]
              simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
              congr 1
              rw [← Equiv.sum_comp π]
              have hfilt : ∑ j : Fin N, (if (π.symm (π j)).1 < kCard then (1 : ℝ) else 0) * data.Z a (eGrp (π j)) =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < kCard), data.Z a (eGrp (π j)) := by
                simp only [Equiv.symm_apply_apply]
                rw [← Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
                  have : ¬(j.1 < kCard) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                  simp [this]]
                exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2, one_mul]
              rw [hfilt]
              exact Finset.sum_bij (fun (j : Fin kCard) _ => Fin.castLE hk_leN j)
                (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [hrew]
            have hlin := l2Norm_lincomb_Z_le hq1 data eGrp
              (fun u => (if (π.symm u).1 < kCard then (1 : ℝ) else 0) - (kCard : ℝ) / (N : ℝ))
            have hsum_c : ∑ u : Fin N, |(if (π.symm u).1 < kCard then (1 : ℝ) else 0) - (kCard : ℝ) / (N : ℝ)| ≤ 2 * (N : ℝ) := by
              have hdiv1 : (kCard : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk_leN)
              have hdiv0 : 0 ≤ (kCard : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
              calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, (2 : ℝ) := Finset.sum_le_sum fun u _ => by
                    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
                _ = 2 * (N : ℝ) := by simp; ring
            have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
              have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
                _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
            have h4 : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
            calc l2Norm _ ≤ (2 * (N : ℝ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
                  hlin.trans (mul_le_mul_of_nonneg_right hsum_c (by positivity))
              _ ≤ (q : ℝ) ^ (1020 : ℕ) * ((q : ℝ) * (q : ℝ) ^ (100000 : ℕ) * (q : ℝ)) :=
                  mul_le_mul (by linarith) (mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) hrtq (Real.sqrt_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = (q : ℝ) ^ (101022 : ℕ) := by
                  rw [← pow_succ', ← pow_succ, ← pow_add]
              _ ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        · dsimp only [term]; rw [ite_eq_right hr2]
          exact ⟨fun _ _ => rfl, by simp [l2Norm, l2NormSq]⟩
      · -- (c) `∑ u, |α u| ≤ 4`:
        have h1 : ∑ u : Fin N, |(kCard : ℝ) / (N : ℝ) - t| ≤ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hrew : (N : ℝ) * |(kCard : ℝ) / (N : ℝ) - t| = |(kCard : ℝ) - (N : ℝ) * t| := by
            calc (N : ℝ) * |(kCard : ℝ) / (N : ℝ) - t|
                = |(N : ℝ)| * |(kCard : ℝ) / (N : ℝ) - t| := by rw [abs_of_pos hN_pos]
              _ = |(N : ℝ) * ((kCard : ℝ) / (N : ℝ) - t)| := (abs_mul _ _).symm
              _ = |(kCard : ℝ) - (N : ℝ) * t| := by congr 1; rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne']
          rw [hrew]; exact hcnt
        have h2 : ∑ u : Fin N, |t - qTilde u t| ≤ 1 := by
          have hterm : ∀ u : Fin N, |t - qTilde u t| ≤ (q : ℝ) ^ (-90000 : ℤ) := fun u => by
            have h := hqTilde_slope u 0 t le_rfl ht0 ht1
            rw [hqTilde_0 u, sub_zero, sub_zero, abs_sub_comm] at h
            exact h.trans (by
              have hqnn : 0 ≤ (q : ℝ) ^ (-90000 : ℤ) := by positivity
              nlinarith only [ht1, hqnn])
          calc ∑ u : Fin N, |t - qTilde u t| ≤ ∑ _u : Fin N, (q : ℝ) ^ (-90000 : ℤ) := Finset.sum_le_sum fun u _ => hterm u
            _ = (N : ℝ) * (q : ℝ) ^ (-90000 : ℤ) := by simp
            _ ≤ (4 * (q : ℝ) ^ (1000 : ℕ)) * (q : ℝ) ^ (-90000 : ℤ) := mul_le_mul_of_nonneg_right hN_le_4q1000 (by positivity)
            _ = 4 * (q : ℝ) ^ (-89000 : ℤ) := by
                rw [mul_assoc, ← zpow_natCast (q : ℝ) 1000, ← zpow_add₀ hq_pos.ne']; congr 2
            _ ≤ 4 * (q : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
            _ ≤ 1 := by
                rw [zpow_neg_one]
                have h4q : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
                have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4q
                linarith
        calc ∑ u : Fin N, |α u| ≤ ∑ u : Fin N, (|(kCard : ℝ) / (N : ℝ) - t| + |t - qTilde u t|) :=
              Finset.sum_le_sum fun u _ => abs_add_le _ _
          _ = (∑ u : Fin N, |(kCard : ℝ) / (N : ℝ) - t|) + ∑ u : Fin N, |t - qTilde u t| := Finset.sum_add_distrib
          _ ≤ 4 := by linarith
      · -- (d) Exact agreement on block `i` (in fact on ALL `a : Fin data.k`!):
        intro a _
        have hsum3 : (∑ r : Fin 3, term r a) = prefZ a := by
          rw [Fin.sum_univ_three]; dsimp only [term]; simp
        rw [hsum3]
        have hind_eq : ∑ u : Fin N, (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) =
            ∑ j : Fin kCard, data.Z a (eGrp (π (Fin.castLE hk_leN j))) := by
          rw [← Equiv.sum_comp π]
          have h1 : ∀ j : Fin N, idx (π j) = idxOrd j := fun j => by dsimp only [idx]; rw [Equiv.symm_apply_apply]
          simp_rw [h1]
          have h2 : ∑ j : Fin N, (if G (idxOrd j) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp (π j)) =
              ∑ j ∈ S_lt, data.Z a (eGrp (π j)) := by
            rw [← Finset.sum_subset (Finset.subset_univ S_lt) fun j _ hj => by
              have : ¬(G (idxOrd j) ≤ t) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
              simp [this]]
            exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2, one_mul]
          rw [h2, hS_lt_eq]
          exact (Finset.sum_bij (fun (j : Fin kCard) _ => Fin.castLE hk_leN j)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)).symm
        dsimp only [prefZ, α]
        have hL : ∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u) =
            (∑ j : Fin kCard, data.Z a (eGrp (π (Fin.castLE hk_leN j)))) - ∑ u : Fin N, qTilde u t * data.Z a (eGrp u) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, hind_eq]
        have hR : ∑ u : Fin N, (((kCard : ℝ) / (N : ℝ) - t) + (t - qTilde u t)) * data.Z a (eGrp u) =
            ((kCard : ℝ) / (N : ℝ)) * (∑ u : Fin N, data.Z a (eGrp u)) - ∑ u : Fin N, qTilde u t * data.Z a (eGrp u) := by
          have hrew : ∀ u : Fin N, (((kCard : ℝ) / (N : ℝ) - t) + (t - qTilde u t)) * data.Z a (eGrp u) =
              ((kCard : ℝ) / (N : ℝ)) * data.Z a (eGrp u) - qTilde u t * data.Z a (eGrp u) := fun u => by ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hL, hR]; ring
      · -- (e) Representatives `(w, z')` for `term 0, term 1, term 2`:
        intro r μ hμ
        by_cases hr2 : r = 2
        · subst hr2; dsimp only [term]; rw [ite_eq_left rfl]
          obtain ⟨e_k, heH, heK, heΛ, hePair⟩ := hπ_ord ⟨kCard, Nat.lt_succ_of_le hk_leN⟩ hμ
          refine ⟨augLeft e_k, augRight e_k, by rwa [augJoin_augLeft_augRight], ?_,
            by rw [augJoin_augLeft_augRight]; exact heΛ.trans (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)), by
              rw [augJoin_augLeft_augRight]
              have hcost_nn := costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s0) hμ
              have hcoef : (10 : ℝ) ^ (54 : ℕ) * A_star ≤ (10 : ℝ) ^ (55 : ℕ) * A_star := by nlinarith only [hA1]
              exact hePair.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hcost_nn)⟩
          intro a ha
          -- From `heK : e_k - target ∈ Hhat (i.1 + 1)`, the `augRight` component vanishes on block `i`!
          have hdiff0 := heK.2 a (by rw [ha]; omega)
          have haug_sub : augRight (e_k - ((∑ j : Fin kCard, vHat (eGrp (π (Fin.castLE hk_leN j)))) -
              ((kCard : ℝ) / (N : ℝ)) • ∑ u : Fin N, vHat (eGrp u))) a =
              augRight e_k a - prefZ a := by
            simp only [augRight, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prefZ]
            have hvR : ∀ l : Fin nList, vHat l (Fin.natAdd m a) = data.Z a l := fun l => by
              have h := congrFun (augRight_augJoin (v l - S (coord (v l))) (fun a' => data.Z a' l)) a
              simpa only [augRight] using h
            simp_rw [hvR]
          linarith
        · dsimp only [term]; rw [ite_eq_right hr2]
          refine ⟨0, 0, by rw [augJoin_zero]; exact (Hhat i.1).zero_mem, fun _ _ => rfl,
            by rw [augJoin_zero, (extSeminorm_props Ehat).2.1]; positivity, by
              rw [augJoin_zero, Matrix.mulVec_zero, dotProduct_zero, abs_zero]
              exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _))
                (costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s0) hμ)⟩ }⟩

/-! ### Part 4B: Multi-Period Positive-Rank Realization (`1 ≤ priorPerExp q (data.nPre i)`) -/

/-- Helper 4B-1: Preliminary `lem_support` partition into `M_per + 1` pieces (`M_per = 2^{k_per} ≥ 2`),
piece cardinalities, Gram lower bound `c_min = q^{980}` on interior pieces, cut repair target `Δ_k`
norm bound `≤ q^{27}`, and raw `lem_support` bounds on `E`-rows, `aRow`, and full `Z`. -/
private lemma prior_multi_piece_partition_and_gram {q nList : ℕ}
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    {coord_v : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      coord_v)
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri_pos : 0 < data.r i)
    (hper_pos : 1 ≤ priorPerExp q (data.nPre i))
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1) (haRow1 : ∀ u, aRow 1 u = 1)
    (zNew : ℕ+ → Fin (data.grpCard i) → ℝ) (hzNew : ∀ l u, |zNew l u| ≤ 1)
    (γNew : ℕ+ → ℝ → ℝ) (mNew cNew : ℕ+ → ℝ)
    (hγ0 : ∀ l, γNew l 0 = 0) (hγ1 : ∀ l, γNew l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => zNew l u ≠ 0)).card : ℝ) ≤ mNew l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ cNew l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew l y - γNew l x| ≤ cNew l * (y - x) * min 1 ((mNew l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ))
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_eq : ∀ u t, 0 ≤ t → t ≤ 1 → qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t)
    (hqTilde_slope : ∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x)) :
    let N := data.grpCard i
    let M_per := 2 ^ priorPerExp q (data.nPre i)
    let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
    let Sblk : Finset (Fin data.k) := Finset.univ.filter fun a : Fin data.k => data.blockOf a = i
    let eBlk : Fin (data.r i) ↪o Fin data.k := Sblk.orderEmbOfFin (data.blockCard i)
    let zBlk : Fin N → Fin (data.r i) → ℝ := fun u b => data.Z (eBlk b) (eGrp u)
    let cutMid : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ M_per then ((k : ℝ) - 1 / 2) * p else 1
    ∃ (t_prelim : Fin N → ℝ),
      let piece : Fin (M_per + 1) → Finset (Fin N) := fun k =>
        Finset.univ.filter fun u : Fin N => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
      -- (1) Disjointness, covering, and prefix equality:
      (∀ k₁ k₂ : Fin (M_per + 1), k₁ ≠ k₂ → Disjoint (piece k₁) (piece k₂)) ∧
      (∀ k : ℕ, (hk : k ≤ M_per) →
        ∀ (f : Fin N → ℝ),
          ∑ j : Fin k, ∑ u ∈ piece ⟨j.1, by have := j.2; omega⟩, f u =
          ∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k), f u) ∧
      (∀ (f : Fin N → ℝ), ∑ k : Fin (M_per + 1), ∑ u ∈ piece k, f u = ∑ u : Fin N, f u) ∧
      -- (2) Piece cardinality bounds:
      (∀ k : Fin (M_per + 1),
        (k.1 = 0 ∨ k.1 = M_per →
          (1 / 8 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((piece k).card : ℝ) ∧
          ((piece k).card : ℝ) ≤ 3 * (q : ℝ) ^ (1000 : ℕ)) ∧
        (1 ≤ k.1 ∧ k.1 < M_per →
          (1 / 4 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((piece k).card : ℝ) ∧
          ((piece k).card : ℝ) ≤ 5 * (q : ℝ) ^ (1000 : ℕ))) ∧
      -- (3) Interior piece Gram lower bound `c_min = q^{980}` and repair target `Δ_k` bound `≤ q^{27}`:
      (∀ k : Fin (M_per + 1), 1 ≤ k.1 → k.1 < M_per →
        (∀ w : Fin (data.r i) → ℝ,
          (q : ℝ) ^ (980 : ℕ) * l2NormSq w ≤ ∑ u ∈ piece k, (dotProd (zBlk u) w) ^ 2) ∧
        l2Norm (fun b : Fin (data.r i) =>
          (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
          (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
          (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) ≤ (q : ℝ) ^ (27 : ℕ)) ∧
      -- (4) Raw `lem_support` bounds for `t_prelim` at ALL `x ∈ [0, 1]`:
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ c : Fin q,
          |∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) *
            (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (25 : ℕ)) ∧
        (∀ pr : ℕ+,
          |∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aRow pr u| ≤
            (q : ℝ) ^ (25 : ℕ) * (pr.1 : ℝ) ^ (12 : ℕ)) ∧
        l2Norm (fun a : Fin data.k =>
          ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * data.Z a (eGrp u)) ≤
            (q : ℝ) ^ (100028 : ℕ)) := by
  classical
  intro N M_per p Sblk eBlk zBlk cutMid
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hN1 : 1 ≤ N := data.grpCard_pos i
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  have hM_ge2 : 2 ≤ M_per := by
    dsimp only [M_per]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ priorPerExp q (data.nPre i) := Nat.pow_le_pow_right (by norm_num) hper_pos
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_inv : (M_per : ℝ) * p = 1 := by
    have hM_eq : (M_per : ℝ) = (2 : ℝ) ^ (priorPerExp q (data.nPre i)) := by dsimp only [M_per]; norm_cast
    have hp_eq : p = ((2 : ℝ) ^ (priorPerExp q (data.nPre i)))⁻¹ := by dsimp only [p]; rw [zpow_neg, zpow_natCast]
    rw [hM_eq, hp_eq]
    exact mul_inv_cancel₀ (by positivity)
  have hper_b : (q : ℝ) ^ (1000 : ℕ) < (data.nPre i : ℝ) ∧
      (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) ≤ p ∧ p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) := by
    rcases priorPerExp_bounds hq1 (data.nPre_pos i) with ⟨h0, _, _⟩ | h2
    · omega
    · exact h2
  have hnp_lo : (q : ℝ) ^ (1000 : ℕ) ≤ (data.nPre i : ℝ) * p := by
    have := (div_le_iff₀ hn_pos).mp hper_b.2.1; linarith
  have hnp_hi : (data.nPre i : ℝ) * p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := by
    have := (le_div_iff₀ hn_pos).mp hper_b.2.2; linarith
  have hNp_lo : (1 / 2 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ (N : ℝ) * p := by
    have := mul_le_mul_of_nonneg_right (data.nPre_card_bounds i).1 hp_pos.le; linarith
  have hNp_hi : (N : ℝ) * p ≤ 4 * (q : ℝ) ^ (1000 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (data.nPre_card_bounds i).2 hp_pos.le; linarith
  have hri_le : data.r i ≤ 2 * q := by
    have h1 : data.r i ≤ data.k := by
      rw [← data.blockCard i]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  have heBlk_mem : ∀ b : Fin (data.r i), data.blockOf (eBlk b) = i := fun b =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b)).2
  have hzBlk_norm : ∀ u : Fin N, l2NormSq (zBlk u) ≤ 4 * (q : ℝ) := fun u => by
    unfold l2NormSq; dsimp only [zBlk]
    have h1 := data.Z_diag_norm (eGrp u)
    rw [heGrp u] at h1
    have hbij : ∑ b : Fin (data.r i), (data.Z (eBlk b) (eGrp u)) ^ 2 =
        ∑ a ∈ Sblk, (data.Z a (eGrp u)) ^ 2 :=
      Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
        (fun b _ => Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b)
        (fun _ _ _ _ h => eBlk.injective h)
        (fun a ha => ⟨(Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩, Finset.mem_univ _, by
          change ((Sblk.orderIsoOfFin (data.blockCard i)) ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩) : Fin data.k) = a
          rw [OrderIso.apply_symm_apply]⟩)
        (fun _ _ => rfl)
    rw [hbij]; exact h1
  have hzBlk_abs : ∀ (u : Fin N) (b : Fin (data.r i)), |zBlk u b| ≤ 2 * Real.sqrt (q : ℝ) := fun u b => by
    have hsq : (zBlk u b) ^ 2 ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
      have hle := Finset.single_le_sum (f := fun b' : Fin (data.r i) => (zBlk u b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by rw [mul_pow, Real.sq_sqrt hq_pos.le]; ring
      have hnorm := hzBlk_norm u; unfold l2NormSq at hnorm
      linarith only [hle, h2, hnorm]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
  -- Normalized row table `aExt` for `lem_support`:
  -- `1`: count (`1`); `2..1+k`: full `Z`; `2+k..1+k+q`: `E`; `2+k+q..1+k+q+r_i`: diag `zBlk`;
  -- `2+k+q+r_i..1+k+q+r_i+r_i^2`: Gram `zBlk b₁ * zBlk b₂ / (4 q)`; remaining: shifted `aRow`!
  let normZ : ℝ := 4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)
  let normE : ℝ := 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)
  let normD : ℝ := 2 * Real.sqrt (q : ℝ)
  let normQ : ℝ := 4 * (q : ℝ)
  have hnormZ_pos : 0 < normZ := by dsimp only [normZ]; positivity
  have hnormE_pos : 0 < normE := by dsimp only [normE]; positivity
  have hnormD_pos : 0 < normD := by dsimp only [normD]; positivity
  have hnormQ_pos : 0 < normQ := by dsimp only [normQ]; positivity
  let k1 := data.k
  let k2 := k1 + q
  let k3 := k2 + data.r i
  let k4 := k3 + data.r i * data.r i
  let aExt : ℕ+ → Fin N → ℝ := fun pr u =>
    if pr.1 = 1 then 1
    else if h1 : pr.1 - 2 < k1 then data.Z ⟨pr.1 - 2, h1⟩ (eGrp u) / normZ
    else if h2 : pr.1 - 2 - k1 < q then data.E ⟨pr.1 - 2 - k1, h2⟩ (eGrp u) / normE
    else if h3 : pr.1 - 2 - k2 < data.r i then zBlk u ⟨pr.1 - 2 - k2, h3⟩ / normD
    else if h4 : pr.1 - 2 - k3 < data.r i * data.r i then
      (zBlk u ⟨(pr.1 - 2 - k3) / data.r i, Nat.div_lt_of_lt_mul (by omega)⟩ *
        zBlk u ⟨(pr.1 - 2 - k3) % data.r i, Nat.mod_lt _ hri_pos⟩) / normQ
    else aRow ⟨pr.1 - k4, by have := pr.2; omega⟩ u
  have haExt_b : ∀ pr u, |aExt pr u| ≤ 1 := fun pr u => by
    dsimp only [aExt]; split_ifs with h0 h1 h2 h3 h4
    · norm_num
    · rw [abs_div, abs_of_pos hnormZ_pos, div_le_one hnormZ_pos]
      have hsq : (data.Z ⟨pr.1 - 2, h1⟩ (eGrp u)) ^ 2 ≤ normZ ^ 2 := by
        have hle := Finset.single_le_sum (f := fun a : Fin data.k => (data.Z a (eGrp u)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨pr.1 - 2, h1⟩)
        have hZ := data.Z_full_norm (eGrp u)
        have hsq_eq : normZ ^ 2 = 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) := by
          dsimp only [normZ]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, show (4 : ℝ) ^ 2 = 16 by norm_num]
        unfold l2NormSq at hZ; linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnormZ_pos.le] at hrt
    · rw [abs_div, abs_of_pos hnormE_pos, div_le_one hnormE_pos]
      have hsq : (data.E ⟨pr.1 - 2 - k1, h2⟩ (eGrp u)) ^ 2 ≤ normE ^ 2 := by
        have hle := Finset.single_le_sum (f := fun c : Fin q => (data.E c (eGrp u)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨pr.1 - 2 - k1, h2⟩)
        have hE := data.E_norm (eGrp u)
        have hsq_eq : normE ^ 2 = 4 * (q : ℝ) * ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
          dsimp only [normE]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_right_comm]
        unfold l2NormSq at hE; linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnormE_pos.le] at hrt
    · rw [abs_div, abs_of_pos hnormD_pos, div_le_one hnormD_pos]
      exact hzBlk_abs u _
    · rw [abs_div, abs_of_pos hnormQ_pos, div_le_one hnormQ_pos, abs_mul]
      calc |zBlk u _| * |zBlk u _| ≤ normD * normD :=
            mul_le_mul (hzBlk_abs u _) (hzBlk_abs u _) (abs_nonneg _) hnormD_pos.le
        _ = normQ := by dsimp only [normD, normQ]; rw [← sq, mul_pow, Real.sq_sqrt hq_pos.le]; ring
    · exact haRow _ u
  have haExt_1 : ∀ u, aExt 1 u = 1 := fun u => by
    dsimp only [aExt]; exact ite_eq_left (by rfl : (1 : ℕ+).1 = 1)
  obtain ⟨t_prelim, _, _, ht_end, _, ht_row⟩ :=
    lem_support hN1 aExt zNew haExt_b haExt_1 hzNew γNew mNew cNew hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ∅
  have ht_q : ∀ x, 0 ≤ x → x ≤ 1 → ∀ pr : ℕ+,
      |∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt pr u| ≤
        30004 * (2 ^ 12 : ℝ) * (pr.1 : ℝ) ^ 12 := fun x hx0 hx1 pr => by
    have h := ht_row x hx0 hx1 pr
    have heq : ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt pr u =
        ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - (x + ∑' l, zNew l u * γNew l x)) * aExt pr u :=
      Finset.sum_congr rfl fun u _ => by rw [hqTilde_eq u x hx0 hx1]
    rwa [heq]
  -- Offset bound: `k4 + 2 ≤ 6 * q^2` and `30004 * 2^12 * (6 * q^2)^12 ≤ q^{25}`!
  have hk4_le : k4 + 2 ≤ 6 * q ^ 2 := by
    have hq_ge10 : 10 ≤ q := by
      have : (10 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      exact_mod_cast this
    dsimp only [k4, k3, k2, k1]
    nlinarith only [hq_ge10, hk_le, hri_le]
  have hrow_q25 : 30004 * (2 ^ 12 : ℝ) * ((6 * q ^ 2 : ℕ) : ℝ) ^ (12 : ℕ) ≤ (q : ℝ) ^ (25 : ℕ) := by
    have hc : 30004 * (2 ^ 12 : ℝ) * (6 : ℝ) ^ (12 : ℕ) ≤ (q : ℝ) :=
      (le_ten_pow_1000 (by norm_num : 30004 * (2 ^ 12 : ℝ) * (6 : ℝ) ^ (12 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
    push_cast
    calc 30004 * (2 ^ 12 : ℝ) * (6 * (q : ℝ) ^ 2) ^ (12 : ℕ)
        = (30004 * (2 ^ 12 : ℝ) * (6 : ℝ) ^ (12 : ℕ)) * (q : ℝ) ^ (24 : ℕ) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (q : ℝ) * (q : ℝ) ^ (24 : ℕ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (q : ℝ) ^ (25 : ℕ) := (pow_succ' _ _).symm
  -- Monotonicity & bounds on `cutMid`:
  have hcut_range : ∀ k : ℕ, k ≤ M_per + 1 → 0 ≤ cutMid k ∧ cutMid k ≤ 1 := fun k hk => by
    dsimp only [cutMid]
    split_ifs with h0 hle
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hkM : (k : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast hle
      exact ⟨mul_nonneg (by linarith only [hk1]) hp_pos.le, by nlinarith only [hkM, hp_pos, hp_inv]⟩
    · norm_num
  have hcut_mono : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ M_per + 1 → cutMid k₁ < cutMid k₂ := fun k₁ k₂ hlt hk2 => by
    dsimp only [cutMid]
    split_ifs with h1 h2 h3 h4 h5
    · omega
    · have hk2_1 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h2
      nlinarith only [hk2_1, hp_pos]
    · norm_num
    · omega
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      nlinarith only [hk12, hp_pos]
    · have hkM : (k₁ : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast h4
      nlinarith only [hkM, hp_pos, hp_inv]
    · omega
    · omega
    · omega
  have hcut_diff : ∀ k : Fin (M_per + 1),
      (k.1 = 0 ∨ k.1 = M_per → cutMid (k.1 + 1) - cutMid k.1 = p / 2) ∧
      (1 ≤ k.1 ∧ k.1 < M_per → cutMid (k.1 + 1) - cutMid k.1 = p) := fun k => by
    constructor
    · rintro (h0 | hM)
      · dsimp only [cutMid]; rw [h0]; simp [show 1 ≤ M_per by omega]; ring
      · dsimp only [cutMid]; rw [hM]
        have h1 : M_per ≠ 0 := by omega
        have h2 : ¬(M_per + 1 ≤ M_per) := by omega
        rw [ite_eq_right h1, ite_eq_left le_rfl, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right h2]
        nlinarith only [hp_inv]
    · rintro ⟨h1, hlt⟩
      dsimp only [cutMid]
      have hne0 : k.1 ≠ 0 := by omega
      have hne1 : k.1 + 1 ≠ 0 := by omega
      have hle0 : k.1 ≤ M_per := by omega
      have hle1 : k.1 + 1 ≤ M_per := by omega
      rw [ite_eq_right hne0, ite_eq_left hle0, ite_eq_right hne1, ite_eq_left hle1]
      push_cast; ring
  let piece : Fin (M_per + 1) → Finset (Fin N) := fun k =>
    Finset.univ.filter fun u : Fin N => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
  have ht_in01 : ∀ u : Fin N, 0 < t_prelim u ∧ t_prelim u ≤ 1 := fun u =>
    ⟨lt_of_lt_of_le (by positivity) (ht_end u).1,
     (ht_end u).2.trans (by
       have hpos : (0 : ℝ) ≤ 1 / (150000 * (N : ℝ)) := by positivity
       linarith only [hpos])⟩
  -- (1) Disjointness, prefix equality, and full partition:
  have hdisj : ∀ k₁ k₂ : Fin (M_per + 1), k₁ ≠ k₂ → Disjoint (piece k₁) (piece k₂) := fun k₁ k₂ hne => by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hle : cutMid (k₁.1 + 1) ≤ cutMid k₂.1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · exact le_of_eq (congrArg cutMid heq)
        · exact (hcut_mono _ _ hlt' (by omega)).le
      linarith
    · have hle : cutMid (k₂.1 + 1) ≤ cutMid k₁.1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · exact le_of_eq (congrArg cutMid heq)
        · exact (hcut_mono _ _ hlt' (by omega)).le
      linarith
  have hpref : ∀ (k : ℕ) (hk : k ≤ M_per + 1) (f : Fin N → ℝ),
        ∑ j : Fin k, ∑ u ∈ piece ⟨j.1, by have := j.2; omega⟩, f u =
        ∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k), f u := by
    intro k hk f
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm; refine Finset.sum_eq_zero fun u hu => ?_
      have hle : t_prelim u ≤ 0 := by simpa [cutMid] using (Finset.mem_filter.mp hu).2
      linarith [(ht_in01 u).1]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hdisj_s : Disjoint (Finset.univ.filter fun u : Fin N => t_prelim u ≤ cutMid k)
          (piece ⟨k, by omega⟩) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
      rw [← Finset.sum_union hdisj_s]
      congr 1; ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, piece]
      have hlt_cut : cutMid k < cutMid (k + 1) := hcut_mono k (k + 1) (Nat.lt_succ_self k) hk
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · exact h1.trans hlt_cut.le
        · exact h2
      · intro h2
        rcases le_or_gt (t_prelim u) (cutMid k) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
  have hfull : ∀ (f : Fin N → ℝ), ∑ k : Fin (M_per + 1), ∑ u ∈ piece k, f u = ∑ u : Fin N, f u := fun f => by
    have h := hpref (M_per + 1) le_rfl f
    have hfilt : Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid (M_per + 1)) = Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hcm : cutMid (M_per + 1) = 1 := by dsimp only [cutMid]; simp [show ¬(M_per + 1 ≤ M_per) by omega]
      rw [hcm]; exact (ht_in01 u).2
    rw [hfilt] at h; exact h
  -- Helper: interval sum discrepancy on `piece k` for any row `pr` with `pr.1 ≤ 6 * q^2`:
  have hpiece_row : ∀ (k : Fin (M_per + 1)) (pr : ℕ+), pr.1 ≤ 6 * q ^ 2 →
      |∑ u ∈ piece k, aExt pr u - (cutMid (k.1 + 1) - cutMid k.1) * ∑ u : Fin N, aExt pr u| ≤
        2 * (q : ℝ) ^ (25 : ℕ) + 1 := fun k pr hpr => by
    have hdiff_ind : ∑ u ∈ piece k, aExt pr u =
        (∑ u : Fin N, (if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) * aExt pr u) -
        (∑ u : Fin N, (if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) * aExt pr u) := by
      have h1 : ∀ m : ℕ, ∑ u : Fin N, (if t_prelim u ≤ cutMid m then (1 : ℝ) else 0) * aExt pr u =
          ∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid m), aExt pr u := fun m => by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
          have : ¬(t_prelim u ≤ cutMid m) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
          simp [this]]
        exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (Finset.mem_filter.mp hu).2, one_mul]
      rw [h1, h1, ← hpref (k.1 + 1) (by omega), ← hpref k.1 (by omega), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
    have hpr_bd : 30004 * (2 ^ 12 : ℝ) * (pr.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (25 : ℕ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpr) 12) (by positivity)).trans hrow_q25
    have hcr0 := hcut_range k.1 (by omega)
    have hcr1 := hcut_range (k.1 + 1) (by omega)
    have hlt_c : cutMid k.1 ≤ cutMid (k.1 + 1) := (hcut_mono k.1 (k.1 + 1) (Nat.lt_succ_self _) (by omega)).le
    have hE1 := (ht_q (cutMid (k.1 + 1)) hcr1.1 hcr1.2 pr).trans hpr_bd
    have hE0 := (ht_q (cutMid k.1) hcr0.1 hcr0.2 pr).trans hpr_bd
    have hQdiff : |∑ u : Fin N, (qTilde u (cutMid (k.1 + 1)) - qTilde u (cutMid k.1) - (cutMid (k.1 + 1) - cutMid k.1)) * aExt pr u| ≤ 1 := by
      have hcd_le_p : cutMid (k.1 + 1) - cutMid k.1 ≤ p := by
        by_cases h0 : k.1 = 0 ∨ k.1 = M_per
        · rw [(hcut_diff k).1 h0]; linarith
        · rw [(hcut_diff k).2 (by have := k.2; omega)]
      calc |∑ u : Fin N, (qTilde u (cutMid (k.1 + 1)) - qTilde u (cutMid k.1) - (cutMid (k.1 + 1) - cutMid k.1)) * aExt pr u|
          ≤ ∑ u : Fin N, |(qTilde u (cutMid (k.1 + 1)) - qTilde u (cutMid k.1) - (cutMid (k.1 + 1) - cutMid k.1)) * aExt pr u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin N, ((q : ℝ) ^ (-90000 : ℤ) * p) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]
            have h1 := hqTilde_slope u (cutMid k.1) (cutMid (k.1 + 1)) hcr0.1 hlt_c hcr1.2
            have h2 := h1.trans (mul_le_mul_of_nonneg_left hcd_le_p (by positivity))
            exact (mul_le_mul h2 (haExt_b pr u) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        _ = ((N : ℝ) * p) * (q : ℝ) ^ (-90000 : ℤ) := by simp; ring
        _ ≤ (4 * (q : ℝ) ^ (1000 : ℕ)) * (q : ℝ) ^ (-90000 : ℤ) := mul_le_mul_of_nonneg_right hNp_hi (by positivity)
        _ = 4 * (q : ℝ) ^ (-89000 : ℤ) := by
            rw [mul_assoc, ← zpow_natCast (q : ℝ) 1000, ← zpow_add₀ hq_pos.ne']; congr 2
        _ ≤ 4 * (q : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
        _ ≤ 1 := by
            rw [zpow_neg_one]
            have h4q : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4q; linarith
    have halg : ∑ u ∈ piece k, aExt pr u - (cutMid (k.1 + 1) - cutMid k.1) * ∑ u : Fin N, aExt pr u =
        (∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u) -
        (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u) +
        (∑ u : Fin N, (qTilde u (cutMid (k.1 + 1)) - qTilde u (cutMid k.1) - (cutMid (k.1 + 1) - cutMid k.1)) * aExt pr u) := by
      rw [hdiff_ind, Finset.mul_sum]
      simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [halg]
    have htri1 := abs_add_le
      ((∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u) -
       (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u))
      (∑ u : Fin N, (qTilde u (cutMid (k.1 + 1)) - qTilde u (cutMid k.1) - (cutMid (k.1 + 1) - cutMid k.1)) * aExt pr u)
    have htri2 := abs_sub
      (∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u)
      (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u)
    linarith
  -- (2) Piece cardinality bounds from `hpiece_row k 1`:
  have hq26_small : 2 * (q : ℝ) ^ (25 : ℕ) + 1 ≤ (1 / 8 : ℝ) * (q : ℝ) ^ (1000 : ℕ) := by
    have hq_ge100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
    have h1 : 3 * (q : ℝ) ^ (25 : ℕ) ≤ (q : ℝ) ^ (26 : ℕ) := by
      calc 3 * (q : ℝ) ^ (25 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (25 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (26 : ℕ) := (pow_succ' _ _).symm
    have h2 : 8 * (q : ℝ) ^ (26 : ℕ) ≤ (q : ℝ) ^ (1000 : ℕ) := by
      calc 8 * (q : ℝ) ^ (26 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (26 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hq_ge100]) (by positivity)
        _ = (q : ℝ) ^ (27 : ℕ) := (pow_succ' _ _).symm
        _ ≤ (q : ℝ) ^ (1000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    have h1le : (1 : ℝ) ≤ (q : ℝ) ^ (25 : ℕ) := one_le_pow₀ (by exact_mod_cast hq1)
    linarith only [h1, h2, h1le]
  have hcards : ∀ k : Fin (M_per + 1),
      (k.1 = 0 ∨ k.1 = M_per →
        (1 / 8 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((piece k).card : ℝ) ∧
        ((piece k).card : ℝ) ≤ 3 * (q : ℝ) ^ (1000 : ℕ)) ∧
      (1 ≤ k.1 ∧ k.1 < M_per →
        (1 / 4 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((piece k).card : ℝ) ∧
        ((piece k).card : ℝ) ≤ 5 * (q : ℝ) ^ (1000 : ℕ)) := fun k => by
    have h1 := hpiece_row k 1 (by change 1 ≤ 6 * q ^ 2; have : 1 ≤ q ^ 2 := one_le_pow₀ hq1; omega)
    simp only [haExt_1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
    rw [abs_le] at h1
    constructor
    · intro h0
      rw [(hcut_diff k).1 h0] at h1
      have hNp_half_lo : (1 / 4 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ p / 2 * (N : ℝ) := by linarith
      have hNp_half_hi : p / 2 * (N : ℝ) ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := by linarith
      constructor <;> linarith
    · intro hint
      rw [(hcut_diff k).2 hint] at h1
      constructor <;> linarith
  -- (3) Interior piece Gram lower bound & repair target `Δ_k` bound:
  -- First, full group Gram lower bound `G_all ≥ (nPre i / q^{10}) I` via `gram_ge_of_right_inv`!
  have hgram_all : ∀ w : Fin (data.r i) → ℝ,
      ((data.nPre i : ℝ) / (q : ℝ) ^ (10 : ℕ)) * l2NormSq w ≤ ∑ u : Fin N, (dotProd (zBlk u) w) ^ 2 := by
    intro w
    let Zmat : Matrix (Fin (data.r i)) (Fin N) ℝ := Matrix.of fun b u => zBlk u b
    let Rmat : Matrix (Fin N) (Fin (data.r i)) ℝ := Matrix.of fun u b => data.R (eGrp u) (eBlk b)
    have hZR : ∀ b₁ b₂ : Fin (data.r i), ∑ u : Fin N, Zmat b₁ u * Rmat u b₂ = if b₁ = b₂ then 1 else 0 := fun b₁ b₂ => by
      dsimp only [Zmat, Rmat, zBlk, Matrix.of_apply]
      have hsub : ∑ l : Fin nList, data.Z (eBlk b₁) l * data.R l (eBlk b₂) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin nList => data.groupOf l = i),
            data.Z (eBlk b₁) l * data.R l (eBlk b₂) := by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
          have hne : data.blockOf (eBlk b₂) ≠ data.groupOf l := by
            rw [heBlk_mem b₂]; intro hEq; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hEq.symm⟩)
          rw [data.R_block_diag l (eBlk b₂) hne, mul_zero]]
      have hbij : ∑ u : Fin N, data.Z (eBlk b₁) (eGrp u) * data.R (eGrp u) (eBlk b₂) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin nList => data.groupOf l = i),
            data.Z (eBlk b₁) l * data.R l (eBlk b₂) := by
        refine Finset.sum_bij (fun (u : Fin N) _ => eGrp u)
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, heGrp u⟩)
          (fun _ _ _ _ h => eGrp.injective h)
          (fun l hl => ?_) (fun _ _ => rfl)
        -- `eGrp` has domain `Fin (grpCard i)` and maps into `{l | groupOf l = i}` of the same cardinality, hence surjective!
        have hmem_img : l ∈ (Finset.univ : Finset (Fin N)).image eGrp := by
          have hsub_img : (Finset.univ : Finset (Fin N)).image eGrp ⊆
              Finset.univ.filter (fun l' : Fin nList => data.groupOf l' = i) := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heGrp u⟩
          have hcard_eq : ((Finset.univ : Finset (Fin N)).image eGrp).card =
              (Finset.univ.filter (fun l' : Fin nList => data.groupOf l' = i)).card := by
            rw [Finset.card_image_of_injective _ eGrp.injective, Finset.card_univ, Fintype.card_fin]
            exact data.grpCard_eq i
          rw [Finset.eq_of_subset_of_card_le hsub_img hcard_eq.ge]; exact hl
        rcases Finset.mem_image.mp hmem_img with ⟨u, _, rfl⟩
        exact ⟨u, Finset.mem_univ u, rfl⟩
      rw [hbij, ← hsub, data.ZR_id (eBlk b₁) (eBlk b₂)]
      by_cases hb : b₁ = b₂
      · simp [hb]
      · have hne : eBlk b₁ ≠ eBlk b₂ := fun h => hb (eBlk.injective h)
        simp [hb, hne]
    have hRop : ∀ u : Fin (data.r i) → ℝ,
        ∑ j : Fin N, (∑ b : Fin (data.r i), Rmat j b * u b) ^ 2 ≤ ((q : ℝ) ^ (10 : ℕ) / (data.nPre i : ℝ)) * l2NormSq u := by
      intro u
      let uExt : Fin data.k → ℝ := fun a => if h : a ∈ Sblk then u ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, h⟩) else 0
      have huExt_supp : ∀ a : Fin data.k, data.blockOf a ≠ i → uExt a = 0 := fun a ha => by
        dsimp only [uExt]; rw [dite_eq_right (by simpa [Sblk] using ha)]
      have huExt_norm : l2NormSq uExt = l2NormSq u := by
        unfold l2NormSq
        rw [← Finset.sum_subset (Finset.subset_univ Sblk) fun a _ ha => by
          dsimp only [uExt]; rw [dite_eq_right ha]; norm_num]
        symm
        exact Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
          (fun b _ => Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b)
          (fun _ _ _ _ h => eBlk.injective h)
          (fun a ha => ⟨(Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩, Finset.mem_univ _, by
            change ((Sblk.orderIsoOfFin (data.blockCard i)) ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩) : Fin data.k) = a
            rw [OrderIso.apply_symm_apply]⟩)
          (fun b _ => by
            dsimp only [uExt]
            have hmem := Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b
            rw [dite_eq_left hmem]
            have hsymm : (Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨eBlk b, hmem⟩ = b :=
              (Sblk.orderIsoOfFin (data.blockCard i)).symm_apply_apply b
            rw [hsymm])
      have hterm_eq : ∀ j : Fin N, ∑ b : Fin (data.r i), Rmat j b * u b = ∑ a : Fin data.k, data.R (eGrp j) a * uExt a := fun j => by
        rw [← Finset.sum_subset (Finset.subset_univ Sblk) fun a _ ha => by dsimp only [uExt]; rw [dite_eq_right ha, mul_zero]]
        exact Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
          (fun b _ => Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b)
          (fun _ _ _ _ h => eBlk.injective h)
          (fun a ha => ⟨(Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩, Finset.mem_univ _, by
            change ((Sblk.orderIsoOfFin (data.blockCard i)) ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩) : Fin data.k) = a
            rw [OrderIso.apply_symm_apply]⟩)
          (fun b _ => by
            dsimp only [Rmat, Matrix.of_apply, uExt]
            have hmem := Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b
            rw [dite_eq_left hmem]
            have hsymm : (Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨eBlk b, hmem⟩ = b :=
              (Sblk.orderIsoOfFin (data.blockCard i)).symm_apply_apply b
            rw [hsymm])
      have hsum_le : ∑ j : Fin N, (∑ b : Fin (data.r i), Rmat j b * u b) ^ 2 ≤
          ∑ l : Fin nList, (∑ a : Fin data.k, data.R l a * uExt a) ^ 2 := by
        simp_rw [hterm_eq]
        rw [← Finset.sum_image (f := fun l : Fin nList => (∑ a : Fin data.k, data.R l a * uExt a) ^ 2)
          (fun _ _ _ _ h => eGrp.injective h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact hsum_le.trans ((data.R_op i uExt huExt_supp).trans_eq (by rw [huExt_norm]))
    have hgr := gram_ge_of_right_inv Zmat Rmat hZR (by positivity) hRop w
    rw [inv_div] at hgr
    exact hgr.trans_eq (Finset.sum_congr rfl fun u _ => by congr 1)
  have hgram_and_Δ : ∀ k : Fin (M_per + 1), 1 ≤ k.1 → k.1 < M_per →
      (∀ w : Fin (data.r i) → ℝ,
        (q : ℝ) ^ (980 : ℕ) * l2NormSq w ≤ ∑ u ∈ piece k, (dotProd (zBlk u) w) ^ 2) ∧
      l2Norm (fun b : Fin (data.r i) =>
        (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
        (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) ≤ (q : ℝ) ^ (27 : ℕ) := by
    intro k hk1 hklt
    constructor
    · -- Gram lower bound on `piece k` via `hpiece_row` on the `(data.r i)^2` quadratic rows!
      intro w
      have hentry : ∀ b₁ b₂ : Fin (data.r i),
          |(∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) - p * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂)| ≤
            normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1) := fun b₁ b₂ => by
        let pr : ℕ+ := ⟨k3 + 2 + b₁.1 * data.r i + b₂.1, by omega⟩
        have hlt_prod : b₁.1 * data.r i + b₂.1 < data.r i * data.r i := by
          have hb1 : b₁.1 + 1 ≤ data.r i := b₁.2
          have hb2 : b₂.1 < data.r i := b₂.2
          nlinarith only [hb1, hb2]
        have ha_eq : ∀ u, aExt pr u = (zBlk u b₁ * zBlk u b₂) / normQ := fun u => by
          dsimp only [aExt, pr]
          have h0 : k3 + 2 + b₁.1 * data.r i + b₂.1 ≠ 1 := by omega
          have h1 : ¬(k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 < k1) := by dsimp only [k3, k2, k1]; omega
          have h2 : ¬(k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k1 < q) := by dsimp only [k3, k2, k1]; omega
          have h3 : ¬(k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k2 < data.r i) := by dsimp only [k3, k2, k1]; omega
          have h4 : k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k3 < data.r i * data.r i := by omega
          rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
          have hidx : k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k3 = b₁.1 * data.r i + b₂.1 := by omega
          have hdiv : (b₁.1 * data.r i + b₂.1) / data.r i = b₁.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hri_pos, Nat.div_eq_of_lt b₂.2, zero_add]
          have hmod : (b₁.1 * data.r i + b₂.1) % data.r i = b₂.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b₂.2]
          congr 2
          · congr 1; exact Fin.ext (by change (k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k3) / data.r i = b₁.1; rw [hidx, hdiv])
          · congr 1; exact Fin.ext (by change (k3 + 2 + b₁.1 * data.r i + b₂.1 - 2 - k3) % data.r i = b₂.1; rw [hidx, hmod])
        have hpr_le : pr.1 ≤ 6 * q ^ 2 := by
          dsimp only [pr]; have : k3 + 2 + b₁.1 * data.r i + b₂.1 ≤ k4 + 2 := by dsimp only [k4]; omega
          omega
        have h1 := hpiece_row k pr hpr_le
        rw [(hcut_diff k).2 ⟨hk1, hklt⟩] at h1
        simp_rw [ha_eq, ← Finset.sum_div, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hnormQ_pos,
          div_le_iff₀ hnormQ_pos] at h1
        linarith
      have hquad_err : |(∑ u ∈ piece k, (dotProd (zBlk u) w) ^ 2) - p * (∑ u : Fin N, (dotProd (zBlk u) w) ^ 2)| ≤
          (data.r i : ℝ) * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) * l2NormSq w := by
        have hexp : ∀ S : Finset (Fin N), ∑ u ∈ S, (dotProd (zBlk u) w) ^ 2 =
            ∑ b₁ : Fin (data.r i), ∑ b₂ : Fin (data.r i), w b₁ * w b₂ * (∑ u ∈ S, zBlk u b₁ * zBlk u b₂) := fun S => by
          simp_rw [dotProd, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          exact Finset.sum_congr rfl fun u _ => by ring
        have hdiff_eq : (∑ u ∈ piece k, (dotProd (zBlk u) w) ^ 2) - p * (∑ u : Fin N, (dotProd (zBlk u) w) ^ 2) =
            ∑ b₁ : Fin (data.r i), ∑ b₂ : Fin (data.r i),
              (w b₁ * w b₂ * (∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) -
               p * (w b₁ * w b₂ * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂))) := by
          rw [hexp (piece k), hexp Finset.univ, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hdiff_eq]
        have hl1_sq : (∑ b : Fin (data.r i), |w b|) ^ 2 ≤ (data.r i : ℝ) * l2NormSq w := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (data.r i))) (fun _ => (1 : ℝ)) (fun b => |w b|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, sq_abs] at hcs
          exact hcs
        calc |∑ b₁ : Fin (data.r i), ∑ b₂ : Fin (data.r i),
                (w b₁ * w b₂ * (∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) -
                 p * (w b₁ * w b₂ * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂)))|
            ≤ ∑ b₁ : Fin (data.r i), ∑ b₂ : Fin (data.r i),
                |w b₁| * |w b₂| * |(∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) - p * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₁ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ _ => ?_)
              have hrew : w b₁ * w b₂ * (∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) -
                  p * (w b₁ * w b₂ * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂)) =
                  (w b₁ * w b₂) * ((∑ u ∈ piece k, zBlk u b₁ * zBlk u b₂) - p * (∑ u : Fin N, zBlk u b₁ * zBlk u b₂)) := by ring
              rw [hrew, abs_mul, abs_mul]
          _ ≤ ∑ b₁ : Fin (data.r i), ∑ b₂ : Fin (data.r i),
                |w b₁| * |w b₂| * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) :=
              Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
                mul_le_mul_of_nonneg_left (hentry b₁ b₂) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = (∑ b : Fin (data.r i), |w b|) ^ 2 * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) := by
              simp_rw [← Finset.sum_mul]
              congr 1
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              exact (sq _).symm
          _ ≤ ((data.r i : ℝ) * l2NormSq w) * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_right hl1_sq (by positivity)
          _ = (data.r i : ℝ) * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) * l2NormSq w := by ring
      have hp_gram : (q : ℝ) ^ (990 : ℕ) * l2NormSq w ≤ p * ∑ u : Fin N, (dotProd (zBlk u) w) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hgram_all w) hp_pos.le
        have h2 : (q : ℝ) ^ (990 : ℕ) ≤ p * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          calc (q : ℝ) ^ (990 : ℕ) * (q : ℝ) ^ (10 : ℕ) = (q : ℝ) ^ (1000 : ℕ) := (pow_add _ _ _).symm
            _ ≤ (data.nPre i : ℝ) * p := hnp_lo
            _ = p * (data.nPre i : ℝ) := mul_comm _ _
        calc (q : ℝ) ^ (990 : ℕ) * l2NormSq w
            ≤ (p * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 : ℕ))) * l2NormSq w :=
              mul_le_mul_of_nonneg_right h2 (l2NormSq_nonneg w)
          _ = p * (((data.nPre i : ℝ) / (q : ℝ) ^ (10 : ℕ)) * l2NormSq w) := by ring
          _ ≤ p * ∑ u : Fin N, (dotProd (zBlk u) w) ^ 2 := h1
      have herr_small : (data.r i : ℝ) * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1)) ≤ (q : ℝ) ^ (30 : ℕ) := by
        have hq10' : (24 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (24 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
        have hri_r : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le
        have h1 : 2 * (q : ℝ) ^ (25 : ℕ) + 1 ≤ 3 * (q : ℝ) ^ (25 : ℕ) := by
          linarith [one_le_pow₀ (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ)) (n := 25)]
        calc (data.r i : ℝ) * (normQ * (2 * (q : ℝ) ^ (25 : ℕ) + 1))
            ≤ (2 * (q : ℝ)) * ((4 * (q : ℝ)) * (3 * (q : ℝ) ^ (25 : ℕ))) := by
              dsimp only [normQ]; gcongr
          _ = 24 * (q : ℝ) ^ (27 : ℕ) := by ring
          _ ≤ (q : ℝ) * (q : ℝ) ^ (27 : ℕ) := mul_le_mul_of_nonneg_right hq10' (by positivity)
          _ = (q : ℝ) ^ (28 : ℕ) := (pow_succ' _ _).symm
          _ ≤ (q : ℝ) ^ (30 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have hgap : (q : ℝ) ^ (980 : ℕ) + (q : ℝ) ^ (30 : ℕ) ≤ (q : ℝ) ^ (990 : ℕ) := by
        have h1 : (q : ℝ) ^ (30 : ℕ) ≤ (q : ℝ) ^ (980 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        have h2 : 2 * (q : ℝ) ^ (980 : ℕ) ≤ (q : ℝ) ^ (990 : ℕ) := by
          have h2q : (2 : ℝ) ≤ (q : ℝ) ^ (10 : ℕ) := (by exact_mod_cast hq2 : (2 : ℝ) ≤ (q : ℝ)).trans
            (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
          calc 2 * (q : ℝ) ^ (980 : ℕ) ≤ (q : ℝ) ^ (10 : ℕ) * (q : ℝ) ^ (980 : ℕ) := mul_le_mul_of_nonneg_right h2q (by positivity)
            _ = (q : ℝ) ^ (990 : ℕ) := (pow_add _ _ _).symm
        linarith
      have habs := (abs_le.mp hquad_err).1
      have hprod_le := mul_le_mul_of_nonneg_right herr_small (l2NormSq_nonneg w)
      have hgap_w := mul_le_mul_of_nonneg_right hgap (l2NormSq_nonneg w)
      linarith
    · -- Repair target `Δ_k` `l2Norm` bound `≤ q^{27}`!
      have hcoord : ∀ b : Fin (data.r i),
          |(∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
           (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
           (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b| ≤ normD * ((q : ℝ) ^ (25 : ℕ) + 1) := fun b => by
        let pr : ℕ+ := ⟨k2 + 2 + b.1, by omega⟩
        have ha_eq : ∀ u, aExt pr u = zBlk u b / normD := fun u => by
          dsimp only [aExt, pr]
          have h0 : k2 + 2 + b.1 ≠ 1 := by omega
          have h1 : ¬(k2 + 2 + b.1 - 2 < k1) := by dsimp only [k2, k1]; omega
          have h2 : ¬(k2 + 2 + b.1 - 2 - k1 < q) := by dsimp only [k2, k1]; omega
          have h3 : k2 + 2 + b.1 - 2 - k2 < data.r i := by have := b.2; omega
          rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          congr 2; exact Fin.ext (by change k2 + 2 + b.1 - 2 - k2 = b.1; omega)
        have hpr_le : pr.1 ≤ 6 * q ^ 2 := by
          dsimp only [pr]; have : k2 + 2 + b.1 ≤ k4 + 2 := by dsimp only [k4, k3]; omega
          omega
        have hpr_bd : 30004 * (2 ^ 12 : ℝ) * (pr.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (25 : ℕ) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpr_le) 12) (by positivity)).trans hrow_q25
        have hcr0 := hcut_range k.1 (by omega)
        have hcr1 := hcut_range (k.1 + 1) (by omega)
        have hE0 := (ht_q (cutMid k.1) hcr0.1 hcr0.2 pr).trans hpr_bd
        have hE1 := (ht_q (cutMid (k.1 + 1)) hcr1.1 hcr1.2 pr).trans hpr_bd
        -- Notice `cutMid k.1 = k p - p/2`, `cutMid (k.1 + 1) = k p + p/2`, and `piece k = {cutMid k < t ≤ cutMid (k+1)}`!
        have hcm0 : cutMid k.1 = (k.1 : ℝ) * p - p / 2 := by
          dsimp only [cutMid]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
        have hcm1 : cutMid (k.1 + 1) = (k.1 : ℝ) * p + p / 2 := by
          dsimp only [cutMid]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; ring
        have hmid_err : |∑ u : Fin N, ((1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) -
            qTilde u ((k.1 : ℝ) * p)) * aExt pr u| ≤ 1 := by
          calc |∑ u : Fin N, ((1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) -
                  qTilde u ((k.1 : ℝ) * p)) * aExt pr u|
              ≤ ∑ u : Fin N, |((1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) -
                  qTilde u ((k.1 : ℝ) * p)) * aExt pr u| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u : Fin N, ((q : ℝ) ^ (-90000 : ℤ) * p) := Finset.sum_le_sum fun u _ => by
                rw [abs_mul]
                have hkp0 : 0 ≤ (k.1 : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp_pos.le
                have hkp1 : (k.1 : ℝ) * p ≤ 1 := by
                  have hkM : (k.1 : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast (by omega : k.1 ≤ M_per)
                  nlinarith only [hkM, hp_pos, hp_inv]
                have hs1 := hqTilde_slope u (cutMid k.1) ((k.1 : ℝ) * p) hcr0.1 (by rw [hcm0]; linarith) hkp1
                have hs2 := hqTilde_slope u ((k.1 : ℝ) * p) (cutMid (k.1 + 1)) hkp0 (by rw [hcm1]; linarith) hcr1.2
                rw [show (k.1 : ℝ) * p - cutMid k.1 = p / 2 by rw [hcm0]; ring] at hs1
                rw [show cutMid (k.1 + 1) - (k.1 : ℝ) * p = p / 2 by rw [hcm1]; ring] at hs2
                have hrew : (1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) - qTilde u ((k.1 : ℝ) * p) =
                    (1 / 2 : ℝ) * ((qTilde u (cutMid (k.1 + 1)) - qTilde u ((k.1 : ℝ) * p) - p / 2) -
                      (qTilde u ((k.1 : ℝ) * p) - qTilde u (cutMid k.1) - p / 2)) := by ring
                have h1 : |(1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) - qTilde u ((k.1 : ℝ) * p)| ≤
                    (q : ℝ) ^ (-90000 : ℤ) * p := by
                  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                  have htri := abs_sub (qTilde u (cutMid (k.1 + 1)) - qTilde u ((k.1 : ℝ) * p) - p / 2)
                    (qTilde u ((k.1 : ℝ) * p) - qTilde u (cutMid k.1) - p / 2)
                  have hqp : 0 ≤ (q : ℝ) ^ (-90000 : ℤ) * p := by positivity
                  linarith only [hs1, hs2, htri, hqp]
                exact (mul_le_mul h1 (haExt_b pr u) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
            _ = ((N : ℝ) * p) * (q : ℝ) ^ (-90000 : ℤ) := by simp; ring
            _ ≤ (4 * (q : ℝ) ^ (1000 : ℕ)) * (q : ℝ) ^ (-90000 : ℤ) := mul_le_mul_of_nonneg_right hNp_hi (by positivity)
            _ = 4 * (q : ℝ) ^ (-89000 : ℤ) := by
                rw [mul_assoc, ← zpow_natCast (q : ℝ) 1000, ← zpow_add₀ hq_pos.ne']; congr 2
            _ ≤ 4 * (q : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
            _ ≤ 1 := by
                rw [zpow_neg_one]
                have h4q : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
                have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4q; linarith
        -- Rewrite the target divided by `normD` as `-(1/2)(E0 + E1) - mid_err`!
        have hpiece_eq : ∑ u ∈ piece k, aExt pr u =
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid (k.1 + 1)), aExt pr u) -
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), aExt pr u) := by
          rw [← hpref (k.1 + 1) (by omega), ← hpref k.1 (by omega), Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; ring
        have hfilt_ind : ∀ m : ℕ, ∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid m), aExt pr u =
            ∑ u : Fin N, (if t_prelim u ≤ cutMid m then (1 : ℝ) else 0) * aExt pr u := fun m => by
          rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
            have : ¬(t_prelim u ≤ cutMid m) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            simp [this]]
          exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (Finset.mem_filter.mp hu).2, one_mul]
        have hdiv_eq : ((∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
            (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) / normD =
            -(1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u) -
            (1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u) -
            (∑ u : Fin N, ((1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) - qTilde u ((k.1 : ℝ) * p)) * aExt pr u) := by
          have hL : ((∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
              (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
              (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) / normD =
              (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * aExt pr u) -
              (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), aExt pr u) -
              (1 / 2 : ℝ) * ∑ u ∈ piece k, aExt pr u := by
            simp_rw [ha_eq, mul_div_assoc', ← Finset.sum_div]; ring
          rw [hL, hpiece_eq, hfilt_ind k.1, hfilt_ind (k.1 + 1)]
          simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        have hbound_div : |((∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
            (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) / normD| ≤ (q : ℝ) ^ (25 : ℕ) + 1 := by
          rw [hdiv_eq]
          have h1 := abs_sub
            (-(1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u) -
             (1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u))
            (∑ u : Fin N, ((1 / 2 : ℝ) * (qTilde u (cutMid k.1) + qTilde u (cutMid (k.1 + 1))) - qTilde u ((k.1 : ℝ) * p)) * aExt pr u)
          have h2 := abs_sub
            (-(1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid k.1 then (1 : ℝ) else 0) - qTilde u (cutMid k.1)) * aExt pr u))
            ((1 / 2 : ℝ) * (∑ u : Fin N, ((if t_prelim u ≤ cutMid (k.1 + 1) then (1 : ℝ) else 0) - qTilde u (cutMid (k.1 + 1))) * aExt pr u))
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
          linarith only [h1, h2, hE0, hE1, hmid_err]
        rw [abs_div, abs_of_pos hnormD_pos, div_le_iff₀ hnormD_pos] at hbound_div
        rw [mul_comm normD]; exact hbound_div
      have hsq : l2NormSq (fun b : Fin (data.r i) =>
          (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
          (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
          (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b) ≤ ((q : ℝ) ^ (27 : ℕ)) ^ 2 := by
        unfold l2NormSq
        calc ∑ b : Fin (data.r i), _ ≤ ∑ _b : Fin (data.r i), (normD * ((q : ℝ) ^ (25 : ℕ) + 1)) ^ 2 :=
              Finset.sum_le_sum fun b _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
          _ = (data.r i : ℝ) * (normD * ((q : ℝ) ^ (25 : ℕ) + 1)) ^ 2 := by simp
          _ ≤ (2 * (q : ℝ)) * (4 * (q : ℝ) * (2 * (q : ℝ) ^ (25 : ℕ)) ^ 2) := by
              have hri_r : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le
              have h1 : (q : ℝ) ^ (25 : ℕ) + 1 ≤ 2 * (q : ℝ) ^ (25 : ℕ) := by
                linarith [one_le_pow₀ (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ)) (n := 25)]
              have hD2 : normD ^ 2 = 4 * (q : ℝ) := by dsimp only [normD]; rw [mul_pow, Real.sq_sqrt hq_pos.le]; ring
              rw [mul_pow, hD2]
              exact mul_le_mul hri_r (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by positivity))
                (by positivity) (by positivity)
          _ = 32 * (q : ℝ) ^ (52 : ℕ) := by ring
          _ ≤ (q : ℝ) ^ (54 : ℕ) := by
              have h32 : (32 : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) :=
                ((le_ten_pow_1000 (by norm_num : (32 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
              calc 32 * (q : ℝ) ^ (52 : ℕ) ≤ (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (52 : ℕ) := mul_le_mul_of_nonneg_right h32 (by positivity)
                _ = (q : ℝ) ^ (54 : ℕ) := (pow_add _ _ _).symm
          _ = ((q : ℝ) ^ (27 : ℕ)) ^ 2 := by ring
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hrt
  -- (4) Raw `lem_support` bounds for `t_prelim` at ALL `x ∈ [0, 1]`:
  refine ⟨t_prelim, hdisj, fun k hk f => hpref k (by omega) f, hfull, hcards, hgram_and_Δ, fun x hx0 hx1 => ⟨?_, ?_, ?_⟩⟩
  · intro c
    let pr : ℕ+ := ⟨k1 + 2 + c.1, by omega⟩
    have ha_eq : ∀ u, aExt pr u = data.E c (eGrp u) / normE := fun u => by
      dsimp only [aExt, pr]
      have h0 : k1 + 2 + c.1 ≠ 1 := by omega
      have h1 : ¬(k1 + 2 + c.1 - 2 < k1) := by omega
      have h2 : k1 + 2 + c.1 - 2 - k1 < q := by have := c.2; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      congr 2; exact Fin.ext (by change k1 + 2 + c.1 - 2 - k1 = c.1; omega)
    have hpr_le : pr.1 ≤ 6 * q ^ 2 := by
      dsimp only [pr]; have : k1 + 2 + c.1 ≤ k4 + 2 := by dsimp only [k4, k3, k2]; omega
      omega
    have hrew : ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * (data.E c (eGrp u) / normE) =
        ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt pr u :=
      Finset.sum_congr rfl fun u _ => by rw [ha_eq u]
    rw [hrew]
    exact (ht_q x hx0 hx1 pr).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpr_le) 12) (by positivity)).trans hrow_q25)
  · intro pr
    by_cases hp1 : pr.1 = 1
    · have hpe : pr = 1 := PNat.eq hp1; subst hpe
      have hrew : ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aRow 1 u =
          ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt 1 u :=
        Finset.sum_congr rfl fun u _ => by rw [haRow1 u, haExt_1 u]
      rw [hrew]
      have h1 : 30004 * (2 ^ 12 : ℝ) ≤ (q : ℝ) ^ (25 : ℕ) :=
        ((le_ten_pow_1000 (by norm_num : 30004 * (2 ^ 12 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans
          (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
      have h1p : (((1 : ℕ+).1 : ℝ) ^ 12) = 1 := by change ((1 : ℕ) : ℝ) ^ 12 = 1; norm_num
      have h0 := ht_q x hx0 hx1 1
      rw [h1p, mul_one] at h0 ⊢
      exact h0.trans h1
    · let pr' : ℕ+ := ⟨pr.1 + k4, by have := pr.2; omega⟩
      have ha_eq : ∀ u, aExt pr' u = aRow pr u := fun u => by
        dsimp only [aExt, pr']
        have h0 : pr.1 + k4 ≠ 1 := by have := pr.2; omega
        have h1 : ¬(pr.1 + k4 - 2 < k1) := by dsimp only [k4, k3, k2, k1]; have := pr.2; omega
        have h2 : ¬(pr.1 + k4 - 2 - k1 < q) := by dsimp only [k4, k3, k2, k1]; have := pr.2; omega
        have h3 : ¬(pr.1 + k4 - 2 - k2 < data.r i) := by dsimp only [k4, k3, k2]; have := pr.2; omega
        have h4 : ¬(pr.1 + k4 - 2 - k3 < data.r i * data.r i) := by dsimp only [k4]; have := pr.2; omega
        rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
        congr 1; exact PNat.eq (by change pr.1 + k4 - k4 = pr.1; omega)
      have hpr'_le : (pr'.1 : ℝ) ≤ ((6 * q ^ 2 : ℕ) : ℝ) * (pr.1 : ℝ) := by
        have hnat : pr.1 + k4 ≤ 6 * q ^ 2 * pr.1 := by
          have hp1' : 1 ≤ pr.1 := pr.2
          have hp2 : 2 ≤ pr.1 := by omega
          nlinarith only [hk4_le, hp2]
        exact_mod_cast hnat
      have hrew : ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aRow pr u =
          ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt pr' u :=
        Finset.sum_congr rfl fun u _ => by rw [ha_eq u]
      rw [hrew]
      calc |∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aExt pr' u|
          ≤ 30004 * (2 ^ 12 : ℝ) * (pr'.1 : ℝ) ^ 12 := ht_q x hx0 hx1 pr'
        _ ≤ 30004 * (2 ^ 12 : ℝ) * (((6 * q ^ 2 : ℕ) : ℝ) * (pr.1 : ℝ)) ^ 12 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hpr'_le 12) (by positivity)
        _ = (30004 * (2 ^ 12 : ℝ) * ((6 * q ^ 2 : ℕ) : ℝ) ^ 12) * (pr.1 : ℝ) ^ 12 := by rw [mul_pow]; ring
        _ ≤ (q : ℝ) ^ (25 : ℕ) * (pr.1 : ℝ) ^ 12 := mul_le_mul_of_nonneg_right hrow_q25 (pow_nonneg (Nat.cast_nonneg _) 12)
  · -- Full `Z` `l2Norm ≤ q^{100028}`:
    have hcoord : ∀ a : Fin data.k,
        |∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * data.Z a (eGrp u)| ≤
          normZ * (q : ℝ) ^ (25 : ℕ) := fun a => by
      let pr : ℕ+ := ⟨a.1 + 2, by omega⟩
      have ha_eq : ∀ u, aExt pr u = data.Z a (eGrp u) / normZ := fun u => by
        dsimp only [aExt, pr]
        have h0 : a.1 + 2 ≠ 1 := by omega
        have h1 : a.1 + 2 - 2 < k1 := by have := a.2; omega
        rw [ite_eq_right h0, dite_eq_left h1]
        congr 2
      have hpr_le : pr.1 ≤ 6 * q ^ 2 := by
        dsimp only [pr]; have : a.1 + 2 ≤ k4 + 2 := by dsimp only [k4, k3, k2, k1]; omega
        omega
      have h1 := (ht_q x hx0 hx1 pr).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpr_le) 12) (by positivity)).trans hrow_q25)
      simp_rw [ha_eq, mul_div_assoc', ← Finset.sum_div, abs_div, abs_of_pos hnormZ_pos,
        div_le_iff₀ hnormZ_pos] at h1
      linarith
    have hsq : l2NormSq (fun a : Fin data.k =>
        ∑ u : Fin N, ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * data.Z a (eGrp u)) ≤
        ((q : ℝ) ^ (100028 : ℕ)) ^ 2 := by
      unfold l2NormSq
      calc ∑ a : Fin data.k, _ ≤ ∑ _a : Fin data.k, (normZ * (q : ℝ) ^ (25 : ℕ)) ^ 2 :=
            Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
        _ = (data.k : ℝ) * (normZ * (q : ℝ) ^ (25 : ℕ)) ^ 2 := by simp
        _ ≤ (2 * (q : ℝ)) * ((16 * (q : ℝ) ^ (200000 : ℕ) * (q : ℝ)) * (q : ℝ) ^ (50 : ℕ)) := by
            have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
            have hZ2 : normZ ^ 2 = 16 * (q : ℝ) ^ (200000 : ℕ) * (q : ℝ) := by
              dsimp only [normZ]
              rw [mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt hq_pos.le,
                show (4 : ℝ) ^ 2 = 16 by norm_num]
            rw [mul_pow, hZ2, ← pow_mul]
            exact mul_le_mul_of_nonneg_right hk_r (by positivity)
        _ = 32 * ((q : ℝ) * (((q : ℝ) ^ (200000 : ℕ) * (q : ℝ)) * (q : ℝ) ^ (50 : ℕ))) := by
            generalize (q : ℝ) ^ (200000 : ℕ) = Q200; ring
        _ = 32 * (q : ℝ) ^ (200052 : ℕ) := by
            rw [← pow_succ, ← pow_add, ← pow_succ']
        _ ≤ (q : ℝ) ^ (200056 : ℕ) := by
            have h32 : (32 : ℝ) ≤ (q : ℝ) ^ (4 : ℕ) :=
              ((le_ten_pow_1000 (by norm_num : (32 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
            calc 32 * (q : ℝ) ^ (200052 : ℕ) ≤ (q : ℝ) ^ (4 : ℕ) * (q : ℝ) ^ (200052 : ℕ) := mul_le_mul_of_nonneg_right h32 (by positivity)
              _ = (q : ℝ) ^ (200056 : ℕ) := (pow_add _ _ _).symm
        _ = ((q : ℝ) ^ (100028 : ℕ)) ^ 2 := by rw [← pow_mul]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt

/-- Helper 4B-2: Cut repair (`exact_period_repair`), cut rounding (`prop_local_large_d`),
period assembly `period r = (piece r \ leftHalf r) ∪ leftHalf (r + 1)` with `1 ≤ card ≤ 6 q^{1000}`,
and period interior ordering (`prior_period_order`) for every `r : Fin M_per`! -/
private lemma prior_multi_cut_round_and_order {d m q nList : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ x, extStarNorm E (S x) ≤ Real.sqrt (q : ℝ) * l2Norm x)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri_pos : 0 < data.r i)
    (hper_pos : 1 ≤ priorPerExp q (data.nPre i))
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (hnodeLaw : ∀ s, IsProbVec (nodeLaw s))
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star)
    (t_prelim : Fin (data.grpCard i) → ℝ)
    (hdisj : ∀ k₁ k₂ : Fin (2 ^ priorPerExp q (data.nPre i) + 1), k₁ ≠ k₂ →
      Disjoint
        (Finset.univ.filter fun u : Fin (data.grpCard i) =>
          (if k₁.1 = 0 then 0 else if k₁.1 ≤ 2 ^ priorPerExp q (data.nPre i) then ((k₁.1 : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) else 1) < t_prelim u ∧
          t_prelim u ≤ (if k₁.1 + 1 = 0 then 0 else if k₁.1 + 1 ≤ 2 ^ priorPerExp q (data.nPre i) then (((k₁.1 + 1 : ℕ) : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) else 1))
        (Finset.univ.filter fun u : Fin (data.grpCard i) =>
          (if k₂.1 = 0 then 0 else if k₂.1 ≤ 2 ^ priorPerExp q (data.nPre i) then ((k₂.1 : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) else 1) < t_prelim u ∧
          t_prelim u ≤ (if k₂.1 + 1 = 0 then 0 else if k₂.1 + 1 ≤ 2 ^ priorPerExp q (data.nPre i) then (((k₂.1 + 1 : ℕ) : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) else 1)))
    (hcards : ∀ k : Fin (2 ^ priorPerExp q (data.nPre i) + 1),
      let M_per := 2 ^ priorPerExp q (data.nPre i)
      let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
      let cutMid : ℕ → ℝ := fun m => if m = 0 then 0 else if m ≤ M_per then ((m : ℝ) - 1 / 2) * p else 1
      let pk := Finset.univ.filter fun u : Fin (data.grpCard i) => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
      (k.1 = 0 ∨ k.1 = M_per → (1 / 8 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ (pk.card : ℝ) ∧ (pk.card : ℝ) ≤ 3 * (q : ℝ) ^ (1000 : ℕ)) ∧
      (1 ≤ k.1 ∧ k.1 < M_per → (1 / 4 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ (pk.card : ℝ) ∧ (pk.card : ℝ) ≤ 5 * (q : ℝ) ^ (1000 : ℕ)))
    (hgram_Δ : ∀ k : Fin (2 ^ priorPerExp q (data.nPre i) + 1), 1 ≤ k.1 → k.1 < 2 ^ priorPerExp q (data.nPre i) →
      let M_per := 2 ^ priorPerExp q (data.nPre i)
      let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
      let cutMid : ℕ → ℝ := fun m => if m = 0 then 0 else if m ≤ M_per then ((m : ℝ) - 1 / 2) * p else 1
      let Sblk := Finset.univ.filter fun a : Fin data.k => data.blockOf a = i
      let eBlk : Fin (data.r i) ↪o Fin data.k := Sblk.orderEmbOfFin (data.blockCard i)
      let zBlk : Fin (data.grpCard i) → Fin (data.r i) → ℝ := fun u b => data.Z (eBlk b) (eGrp u)
      let pk := Finset.univ.filter fun u : Fin (data.grpCard i) => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
      (∀ w : Fin (data.r i) → ℝ, (q : ℝ) ^ (980 : ℕ) * l2NormSq w ≤ ∑ u ∈ pk, (dotProd (zBlk u) w) ^ 2) ∧
      l2Norm (fun b : Fin (data.r i) =>
        (∑ u : Fin (data.grpCard i), qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin (data.grpCard i) => t_prelim u ≤ cutMid k.1), zBlk u b) -
        (1 / 2 : ℝ) * ∑ u ∈ pk, zBlk u b) ≤ (q : ℝ) ^ (27 : ℕ)) :
    let N := data.grpCard i
    let M_per := 2 ^ priorPerExp q (data.nPre i)
    let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
    let j_mesh := priorMeshExp q (data.nPre i)
    let cutMid : ℕ → ℝ := fun m => if m = 0 then 0 else if m ≤ M_per then ((m : ℝ) - 1 / 2) * p else 1
    let piece : Fin (M_per + 1) → Finset (Fin N) := fun k =>
      Finset.univ.filter fun u : Fin N => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let vHat : Fin nList → (Fin (m + data.k) → ℝ) := fun j => augJoin (v j - S (coord (v j))) (fun a => data.Z a j)
    ∃ (leftHalf : Fin (M_per + 1) → Finset (Fin N))
      (cutErr : Fin (M_per + 1) → Fin data.k → ℝ)
      (perOrd : (r : Fin M_per) →
        Equiv.Perm (Fin (((piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ).card))),
      -- (1) `leftHalf` boundary & inclusion properties:
      (∀ k, leftHalf k ⊆ piece k) ∧
      leftHalf 0 = ∅ ∧
      leftHalf (Fin.last M_per) = piece (Fin.last M_per) ∧
      -- (2) `cutErr` properties for EVERY `k : Fin (M_per + 1)`:
      (cutErr 0 = 0 ∧ cutErr (Fin.last M_per) = 0) ∧
      (∀ k : Fin (M_per + 1),
        (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → cutErr k a = 0) ∧
        l2Norm (cutErr k) ≤ (q : ℝ) ^ (102000 : ℕ) ∧
        (1 ≤ k.1 → k.1 < M_per → ∀ a : Fin data.k, data.blockOf a = i →
          (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), data.Z a (eGrp u)) +
          (∑ u ∈ leftHalf k, data.Z a (eGrp u)) -
          (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * data.Z a (eGrp u)) = cutErr k a) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          let s_k := nearestDyadicNode j_mesh ((k.1 : ℝ) * p)
          ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
            augJoin w z' ∈ Hhat i.1 ∧
            (∀ a : Fin data.k, data.blockOf a = i → z' a = cutErr k a) ∧
            extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400000 : ℕ) ∧
            |dotProduct (lawMean μ - lawMean (nodeLaw s_k)) (Ehat.V.mulVec (augJoin w z'))| ≤
              ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ)) ∧
      -- (3) Period cardinality & interior ordering representatives for EVERY `r : Fin M_per`:
      (∀ r : Fin M_per,
        let per_r := (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
        let ePer : Fin per_r.card ↪o Fin N := per_r.orderEmbOfFin rfl
        let s_r := nearestDyadicNode j_mesh ((r.1 : ℝ) * p)
        1 ≤ per_r.card ∧ per_r.card ≤ 6 * q ^ 1000 ∧
        ∀ (kIdx : Fin (per_r.card + 1)) {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          ∃ e_k : Fin (m + data.k) → ℝ,
            e_k ∈ Hhat i.1 ∧
            e_k - ((∑ j : Fin kIdx.1, vHat (eGrp (ePer (perOrd r (Fin.castLE (Nat.le_of_lt_succ kIdx.2) j))))) -
              ((kIdx.1 : ℝ) / (per_r.card : ℝ)) • ∑ j : Fin per_r.card, vHat (eGrp (ePer j))) ∈ Hhat (i.1 + 1) ∧
            extSeminorm Ehat e_k ≤ (q : ℝ) ^ (400000 : ℕ) ∧
            |dotProduct (lawMean μ - lawMean (nodeLaw s_r)) (Ehat.V.mulVec e_k)| ≤
              ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_r) μ) := by
  classical
  intro N M_per p j_mesh cutMid piece Ymat Ehat Hhat vHat
  obtain ⟨hq1, hq2, hq_r, hq10, _⟩ := prior_large_q_facts hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  obtain ⟨hvHat_mem, _, hvHat_norm, hfr_step, _⟩ :=
    prior_aug_column_lift hq E hKH coord S hS_mod hS_norm v hvH hv_norm data
  have hLH : Hhat (i.1 + 1) ≤ Hhat i.1 :=
    augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
  have hPosDefHat : PosDefOnΛ Ehat (Hhat (i.1 + 1)) :=
    posDefOnΛ_aug E hPosDef _ S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
  have hri_le_2q : data.r i ≤ 2 * q := by
    have h1 : data.r i ≤ data.k := by
      rw [← data.blockCard i]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  have hs_le : (Module.finrank ℝ ↥(Hhat i.1 ⊓ euclidOrthComp (Hhat (i.1 + 1))) : ℝ) ≤ 2 * b ^ 6 * (d : ℝ) := by
    rw [hfr_step i]
    have hri_r : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le_2q
    have hbd_nn : 0 ≤ b ^ 6 * (d : ℝ) := mul_nonneg (pow_nonneg hb0.le 6) hd_pos.le
    linarith only [hri_r, h2q, hbd_nn]
  have hd_large : (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ) := prior_large_d_of_q hq hb1 hb0 h2q
  have hℓ_bound_6q : ∀ N' : ℕ, 1 ≤ N' → N' ≤ 6 * q ^ 1000 →
      (localEll N' : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) := fun N' _ hN'_le => by
    have hN2 : 2 + N' ≤ (4 * q + 2) ^ 1001 := by
      have h1 : 6 * q ^ 1000 + 2 ≤ 8 * q ^ 1000 := by
        have : 1 ≤ q ^ 1000 := one_le_pow₀ hq1; omega
      have h2 : 8 * q ^ 1000 ≤ (4 * q) ^ 1001 := by
        have h4q : 8 ≤ 4 * q := by omega
        calc 8 * q ^ 1000 ≤ (4 * q) * q ^ 1000 := Nat.mul_le_mul_right _ h4q
          _ ≤ (4 * q) * (4 * q) ^ 1000 := Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) (by omega) 1000)
          _ = (4 * q) ^ 1001 := by
              rw [show (1001 : ℕ) = 1000 + 1 from rfl]; exact (pow_succ' (4 * q) 1000).symm
      exact (by omega : 2 + N' ≤ 6 * q ^ 1000 + 2).trans (h1.trans (h2.trans (pow_le_pow_left₀ (Nat.zero_le _) (by omega) 1001)))
    have hℓ_le_clog : localEll N' ≤ 1001 * Nat.clog 2 (4 * q + 2) := by
      unfold localEll
      have h2Nr : (2 + (N' : ℝ)) ≤ ((4 * q + 2 : ℕ) : ℝ) ^ (1001 : ℕ) := by exact_mod_cast hN2
      have hclog_pow : ((4 * q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (4 * q + 2)) := by
        exact_mod_cast Nat.le_pow_clog Nat.one_lt_two (4 * q + 2)
      have hpow : (2 + (N' : ℝ)) ≤ (2 : ℝ) ^ (1001 * Nat.clog 2 (4 * q + 2)) := by
        calc 2 + (N' : ℝ) ≤ ((4 * q + 2 : ℕ) : ℝ) ^ (1001 : ℕ) := h2Nr
          _ ≤ ((2 : ℝ) ^ (Nat.clog 2 (4 * q + 2))) ^ (1001 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hclog_pow 1001
          _ = (2 : ℝ) ^ (1001 * Nat.clog 2 (4 * q + 2)) := by rw [← pow_mul, mul_comm]
      have hlog : Real.logb 2 (2 + (N' : ℝ)) ≤ ((1001 * Nat.clog 2 (4 * q + 2) : ℕ) : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact Nat.ceil_le.mpr hlog
    have hclog_d : (Nat.clog 2 (4 * q + 2) : ℝ) ≤ 2 + Real.logb 2 (2 * (d : ℝ)) := by
      have hqd : 2 * q ≤ d := by
        have hb6 : b ^ 6 ≤ 1 := pow_le_one₀ hb0.le hb1
        have h2qr : 2 * (q : ℝ) ≤ (d : ℝ) := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith only [h2q, hb6, hd_nn]
        exact_mod_cast h2qr
      have h1 : Nat.clog 2 (4 * q + 2) ≤ Nat.clog 2 (4 * d) := Nat.clog_mono_right 2 (by omega)
      have h2 : (Nat.clog 2 (4 * d) : ℝ) ≤ Real.logb 2 (4 * (d : ℝ)) + 1 := by
        have hc1 : 1 ≤ Nat.clog 2 (4 * d) := Nat.clog_pos Nat.one_lt_two (by omega)
        have hlt : 2 ^ (Nat.clog 2 (4 * d) - 1) < 4 * d :=
          (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
        have hcast : (2 : ℝ) ^ (Nat.clog 2 (4 * d) - 1) < 4 * (d : ℝ) := by exact_mod_cast hlt
        have hlb : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (4 * d) - 1)) ≤ Real.logb 2 (4 * (d : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast.le
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlb
        have hsub : ((Nat.clog 2 (4 * d) - 1 : ℕ) : ℝ) = (Nat.clog 2 (4 * d) : ℝ) - 1 := by
          rw [Nat.cast_sub hc1]; norm_num
        linarith only [hlb, hsub]
      have h4d_log : Real.logb 2 (4 * (d : ℝ)) = 1 + Real.logb 2 (2 * (d : ℝ)) := by
        rw [show (4 * (d : ℝ)) = 2 * (2 * (d : ℝ)) by ring, Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num)]
      have h1_r : (Nat.clog 2 (4 * q + 2) : ℝ) ≤ (Nat.clog 2 (4 * d) : ℝ) := by exact_mod_cast h1
      linarith
    have hge1001 : (1001 : ℝ) ≤ 2 + Real.logb 2 (2 * (d : ℝ)) := by
      have hlog2d : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (2 * (d : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hd_pos (by linarith)
      linarith
    calc (localEll N' : ℝ) ≤ 1001 * (Nat.clog 2 (4 * q + 2) : ℝ) := by exact_mod_cast hℓ_le_clog
      _ ≤ (2 + Real.logb 2 (2 * (d : ℝ))) * (2 + Real.logb 2 (2 * (d : ℝ))) :=
          mul_le_mul hge1001 hclog_d (Nat.cast_nonneg _) (by linarith)
      _ = (2 + Real.logb 2 (2 * (d : ℝ))) ^ (2 : ℕ) := (sq _).symm
      _ ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  let Sblk := Finset.univ.filter fun a : Fin data.k => data.blockOf a = i
  let eBlk : Fin (data.r i) ↪o Fin data.k := Sblk.orderEmbOfFin (data.blockCard i)
  let zBlk : Fin N → Fin (data.r i) → ℝ := fun u b => data.Z (eBlk b) (eGrp u)
  -- Step 1: Repair & round EVERY interior cut `1 ≤ k.1 < M_per`!
  have hcut_ex : ∀ k : Fin (M_per + 1),
      ∃ (lh : Finset (Fin N)) (cErr : Fin data.k → ℝ),
        lh ⊆ piece k ∧
        (k.1 = 0 → lh = ∅ ∧ cErr = 0) ∧
        (k.1 = M_per → lh = piece k ∧ cErr = 0) ∧
        (1 ≤ k.1 → k.1 < M_per →
          |(lh.card : ℝ) - ((piece k).card : ℝ) / 2| ≤ 2 * (q : ℝ) ^ (40 : ℕ) ∧
          (∀ a : Fin data.k, data.blockOf a = i →
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), data.Z a (eGrp u)) +
            (∑ u ∈ lh, data.Z a (eGrp u)) -
            (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * data.Z a (eGrp u)) = cErr a)) ∧
        (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → cErr a = 0) ∧
        l2Norm cErr ≤ (q : ℝ) ^ (102000 : ℕ) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          let s_k := nearestDyadicNode j_mesh ((k.1 : ℝ) * p)
          ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
            augJoin w z' ∈ Hhat i.1 ∧
            (∀ a : Fin data.k, data.blockOf a = i → z' a = cErr a) ∧
            extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400000 : ℕ) ∧
            |dotProduct (lawMean μ - lawMean (nodeLaw s_k)) (Ehat.V.mulVec (augJoin w z'))| ≤
              ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ) := by
    intro k
    by_cases h0 : k.1 = 0
    · refine ⟨∅, 0, Finset.empty_subset _, fun _ => ⟨rfl, rfl⟩,
        fun hM => by
          have h2 : 2 ≤ M_per := by
            dsimp only [M_per]
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ priorPerExp q (data.nPre i) := Nat.pow_le_pow_right Nat.zero_lt_two hper_pos
          omega,
        fun h1 _ => by omega, fun _ _ => rfl, by simp [l2Norm, l2NormSq],
        fun {μ} hμ => ⟨0, 0, by rw [augJoin_zero]; exact (Hhat i.1).zero_mem, fun _ _ => rfl,
          by rw [augJoin_zero, (extSeminorm_props Ehat).2.1]; positivity, by
            rw [augJoin_zero, Matrix.mulVec_zero, dotProduct_zero, abs_zero]
            exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _))
              (costCb_nonneg hd Ehat hb0 hLH (hnodeLaw _) hμ)⟩⟩
    · by_cases hM : k.1 = M_per
      · refine ⟨piece k, 0, Finset.Subset.refl _, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl⟩,
          fun _ hlt => by omega, fun _ _ => rfl, by simp [l2Norm, l2NormSq],
          fun {μ} hμ => ⟨0, 0, by rw [augJoin_zero]; exact (Hhat i.1).zero_mem, fun _ _ => rfl,
            by rw [augJoin_zero, (extSeminorm_props Ehat).2.1]; positivity, by
              rw [augJoin_zero, Matrix.mulVec_zero, dotProduct_zero, abs_zero]
              exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _))
                (costCb_nonneg hd Ehat hb0 hLH (hnodeLaw _) hμ)⟩⟩
      · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero h0
        have hklt : k.1 < M_per := by have := k.2; omega
        have hpk_card := (hcards k).2 ⟨hk1, hklt⟩
        have hpk_pos : 1 ≤ (piece k).card := by
          have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (q : ℝ) ^ (1000 : ℕ) := by
            have : (4 : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) :=
              ((le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
            linarith
          have hcast : (1 : ℝ) ≤ ((piece k).card : ℝ) := h1.trans hpk_card.1
          exact_mod_cast hcast
        have hpk_le : (piece k).card ≤ 6 * q ^ 1000 := by
          have : ((piece k).card : ℝ) ≤ ((6 * q ^ 1000 : ℕ) : ℝ) := by push_cast; linarith [hpk_card.2]
          exact_mod_cast this
        let ePk : Fin (piece k).card ↪o Fin N := (piece k).orderEmbOfFin rfl
        have hbij_pk : ∀ (f : Fin N → ℝ), ∑ j : Fin (piece k).card, f (ePk j) = ∑ u ∈ piece k, f u := fun f =>
          Finset.sum_bij (fun (j : Fin (piece k).card) _ => ePk j)
            (fun j _ => Finset.orderEmbOfFin_mem (piece k) rfl j)
            (fun _ _ _ _ h => ePk.injective h)
            (fun u hu => ⟨((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩, Finset.mem_univ _, by
              change (((piece k).orderIsoOfFin rfl) (((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
              rw [OrderIso.apply_symm_apply]⟩)
            (fun _ _ => rfl)
        obtain ⟨hgr_k, hΔ_k⟩ := hgram_Δ k hk1 hklt
        let Δ_k : Fin (data.r i) → ℝ := fun b =>
          (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * zBlk u b) -
          (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), zBlk u b) -
          (1 / 2 : ℝ) * ∑ u ∈ piece k, zBlk u b
        have hgr_emb : ∀ w : Fin (data.r i) → ℝ,
            (q : ℝ) ^ (980 : ℕ) * l2NormSq w ≤ ∑ j : Fin (piece k).card, (dotProd (zBlk (ePk j)) w) ^ 2 := fun w => by
          rw [hbij_pk (fun u => (dotProd (zBlk u) w) ^ 2)]; exact hgr_k w
        have hsmall_k : ∀ j : Fin (piece k).card, l2Norm (zBlk (ePk j)) * l2Norm Δ_k ≤ (1 / 4 : ℝ) * (q : ℝ) ^ (980 : ℕ) := fun j => by
          have hz_le : l2Norm (zBlk (ePk j)) ≤ 2 * Real.sqrt (q : ℝ) := by
            have h1 := data.Z_diag_norm (eGrp (ePk j))
            rw [heGrp (ePk j)] at h1
            have hbij : l2NormSq (zBlk (ePk j)) = ∑ a ∈ Sblk, (data.Z a (eGrp (ePk j))) ^ 2 :=
              Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
                (fun b _ => Finset.orderEmbOfFin_mem Sblk (data.blockCard i) b)
                (fun _ _ _ _ h => eBlk.injective h)
                (fun a ha => ⟨(Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩, Finset.mem_univ _, by
                  change ((Sblk.orderIsoOfFin (data.blockCard i)) ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha⟩) : Fin data.k) = a
                  rw [OrderIso.apply_symm_apply]⟩)
                (fun _ _ => rfl)
            have hsq : l2NormSq (zBlk (ePk j)) ≤ (2 * Real.sqrt (q : ℝ)) ^ 2 := by
              rw [hbij, mul_pow, Real.sq_sqrt hq_pos.le]; linarith
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by positivity)] at hrt
          have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
            have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
              _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
          have h8 : (8 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (8 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
          calc l2Norm (zBlk (ePk j)) * l2Norm Δ_k ≤ (2 * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (27 : ℕ) :=
                mul_le_mul hz_le hΔ_k (l2Norm_nonneg _) (by positivity)
            _ ≤ (2 * (q : ℝ)) * (q : ℝ) ^ (27 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (1 / 4 : ℝ) * (8 * (q : ℝ) ^ (28 : ℕ)) := by ring
            _ ≤ (1 / 4 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (28 : ℕ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by positivity)) (by norm_num)
            _ = (1 / 4 : ℝ) * (q : ℝ) ^ (29 : ℕ) := by rw [← pow_succ']
            _ ≤ (1 / 4 : ℝ) * (q : ℝ) ^ (980 : ℕ) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)) (by norm_num)
        obtain ⟨ξ_k, _, hξ_01, hξ_eq, hξ_sq⟩ := exact_period_repair (fun j => zBlk (ePk j)) (by positivity) hgr_emb Δ_k hsmall_k
        -- Round `ξ_k` via `prop_local_large_d` (part 1) with `vHalf j = (1/2) • vHat (eGrp (ePk j))` and 1 count row `1`!
        let s_k := nearestDyadicNode j_mesh ((k.1 : ℝ) * p)
        let vHalf : Fin (piece k).card → (Fin (m + data.k) → ℝ) := fun j => (1 / 2 : ℝ) • vHat (eGrp (ePk j))
        have hvHalf_H : ∀ j, vHalf j ∈ Hhat i.1 := fun j =>
          (Hhat i.1).smul_mem _ (by simpa [heGrp (ePk j)] using hvHat_mem (eGrp (ePk j)))
        have hvHalf_norm : ∀ j, extStarNorm Ehat (vHalf j) ≤ 1 := fun j => by
          dsimp only [vHalf]; rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [hvHat_norm (eGrp (ePk j))]
        obtain ⟨hround, _⟩ := prop_local_large_d hd hd_large Ehat hLH hb_lo hb1 (hnodeLaw s_k) hpk_pos hs_le
          (hℓ_bound_6q (piece k).card hpk_pos hpk_le) hvHalf_H hvHalf_norm (a := fun _ _ => (1 : ℝ)) (fun _ _ => by norm_num)
        obtain ⟨x_k, eHalf, hx_01, heH, heK, heΛ, hePair, hrow_cnt, _⟩ := hround ξ_k hξ_01
        let lh : Finset (Fin N) := (Finset.univ.filter fun j : Fin (piece k).card => x_k j = 1).image ePk
        let cErr : Fin data.k → ℝ := fun a => ∑ j : Fin (piece k).card, (x_k j - ξ_k j) * data.Z a (eGrp (ePk j))
        have hlh_sub : lh ⊆ piece k := fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
          exact Finset.orderEmbOfFin_mem (piece k) rfl j
        have hx_ind : ∀ j : Fin (piece k).card, (if x_k j = 1 then (1 : ℝ) else 0) = x_k j := fun j => by
          rcases hx_01 j with h0' | h1'
          · rw [h0']; norm_num
          · rw [h1']; simp
        have hsum_lh : ∀ (f : Fin N → ℝ), ∑ u ∈ lh, f u = ∑ j : Fin (piece k).card, x_k j * f (ePk j) := fun f => by
          dsimp only [lh]
          rw [Finset.sum_image (fun _ _ _ _ h => ePk.injective h)]
          rw [← Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            have hne : x_k j ≠ 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            rcases hx_01 j with h0' | h1'
            · simp [h0']
            · exact (hne h1').elim]
          exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2, one_mul]
        -- Count deviation `|lh.card - (piece k).card / 2| ≤ 2 * q^{40}`!
        have hcnt_dev : |(lh.card : ℝ) - ((piece k).card : ℝ) / 2| ≤ 2 * (q : ℝ) ^ (40 : ℕ) := by
          have hlh_eq : (lh.card : ℝ) = ∑ j : Fin (piece k).card, x_k j := by
            have h := hsum_lh (fun _ => (1 : ℝ))
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact h
          have hξ_dev : |∑ j : Fin (piece k).card, (ξ_k j - 1 / 2)| ≤ (q : ℝ) ^ (40 : ℕ) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (piece k).card))
              (fun _ => (1 : ℝ)) (fun j => ξ_k j - 1 / 2)
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
            have hsq_le : (∑ j : Fin (piece k).card, (ξ_k j - 1 / 2)) ^ 2 ≤ ((q : ℝ) ^ (40 : ℕ)) ^ 2 := by
              have hΔ_sq : l2NormSq Δ_k ≤ (q : ℝ) ^ (54 : ℕ) := by
                have := pow_le_pow_left₀ (l2Norm_nonneg _) hΔ_k 2
                rw [l2Norm_sq] at this; exact this.trans_eq (by ring)
              have hdiv : l2NormSq Δ_k / (q : ℝ) ^ (980 : ℕ) ≤ (q : ℝ) ^ (-926 : ℤ) := by
                rw [div_le_iff₀ (by positivity)]
                calc l2NormSq Δ_k ≤ (q : ℝ) ^ (54 : ℕ) := hΔ_sq
                  _ = (q : ℝ) ^ (-926 : ℤ) * (q : ℝ) ^ (980 : ℕ) := by
                      rw [← zpow_natCast (q : ℝ) 980, ← zpow_add₀ hq_pos.ne']; norm_num
              calc (∑ j : Fin (piece k).card, (ξ_k j - 1 / 2)) ^ 2
                  ≤ ((piece k).card : ℝ) * (∑ j : Fin (piece k).card, (ξ_k j - 1 / 2) ^ 2) := hcs
                _ ≤ (5 * (q : ℝ) ^ (1000 : ℕ)) * (l2NormSq Δ_k / (q : ℝ) ^ (980 : ℕ)) :=
                    mul_le_mul hpk_card.2 hξ_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ ≤ (5 * (q : ℝ) ^ (1000 : ℕ)) * (q : ℝ) ^ (-926 : ℤ) := mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = 5 * (q : ℝ) ^ (74 : ℕ) := by
                    rw [mul_assoc, ← zpow_natCast (q : ℝ) 1000, ← zpow_add₀ hq_pos.ne']; norm_num
                _ ≤ (q : ℝ) ^ (80 : ℕ) := by
                    have h5 : (5 : ℝ) ≤ (q : ℝ) ^ (6 : ℕ) :=
                      ((le_ten_pow_1000 (by norm_num : (5 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
                    calc 5 * (q : ℝ) ^ (74 : ℕ) ≤ (q : ℝ) ^ (6 : ℕ) * (q : ℝ) ^ (74 : ℕ) := mul_le_mul_of_nonneg_right h5 (by positivity)
                      _ = (q : ℝ) ^ (80 : ℕ) := (pow_add _ _ _).symm
                _ = ((q : ℝ) ^ (40 : ℕ)) ^ 2 := by ring
            have hrt := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
          have hrow0 : |∑ j : Fin (piece k).card, (x_k j - ξ_k j)| ≤ (10 : ℝ) ^ (14 : ℕ) := by
            simpa using hrow_cnt 0
          have h10_le : (10 : ℝ) ^ (14 : ℕ) ≤ (q : ℝ) ^ (40 : ℕ) :=
            ((le_ten_pow_1000 (by norm_num : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
          have halg : (lh.card : ℝ) - ((piece k).card : ℝ) / 2 =
              (∑ j : Fin (piece k).card, (x_k j - ξ_k j)) + ∑ j : Fin (piece k).card, (ξ_k j - 1 / 2) := by
            rw [hlh_eq, ← Finset.sum_add_distrib]
            have h1 : ∀ j : Fin (piece k).card, (x_k j - ξ_k j) + (ξ_k j - 1 / 2) = x_k j - 1 / 2 := fun j => by ring
            simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          rw [halg]
          exact (abs_add_le _ _).trans (by linarith)
        -- Exact cut error identity on block `i`:
        have hcut_id : ∀ a : Fin data.k, data.blockOf a = i →
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid k.1), data.Z a (eGrp u)) +
            (∑ u ∈ lh, data.Z a (eGrp u)) -
            (∑ u : Fin N, qTilde u ((k.1 : ℝ) * p) * data.Z a (eGrp u)) = cErr a := fun a ha => by
          have ha_mem : a ∈ Sblk := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
          let b : Fin (data.r i) := (Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha_mem⟩
          have heb : eBlk b = a := by
            change ((Sblk.orderIsoOfFin (data.blockCard i)) ((Sblk.orderIsoOfFin (data.blockCard i)).symm ⟨a, ha_mem⟩) : Fin data.k) = a
            rw [OrderIso.apply_symm_apply]
          have hrep := hξ_eq b
          dsimp only [zBlk, Δ_k] at hrep
          simp_rw [heb] at hrep
          rw [hsum_lh (fun u => data.Z a (eGrp u))]
          dsimp only [cErr]
          simp_rw [sub_mul, Finset.sum_sub_distrib] at hrep ⊢
          rw [← hbij_pk (fun u => data.Z a (eGrp u))] at hrep
          simp_rw [← Finset.mul_sum] at hrep
          linarith
        -- `l2Norm cErr ≤ q^{102000}` via `l2Norm_lincomb_Z_le`:
        have hcErr_norm : l2Norm cErr ≤ (q : ℝ) ^ (102000 : ℕ) := by
          let coeff : Fin N → ℝ := fun u =>
            if h : u ∈ piece k then x_k (((piece k).orderIsoOfFin rfl).symm ⟨u, h⟩) - ξ_k (((piece k).orderIsoOfFin rfl).symm ⟨u, h⟩) else 0
          have heq_c : cErr = fun a => ∑ u : Fin N, coeff u * data.Z a (eGrp u) := by
            ext a; dsimp only [cErr]
            rw [← Finset.sum_subset (Finset.subset_univ (piece k)) fun u _ hu => by dsimp only [coeff]; rw [dite_eq_right hu, zero_mul]]
            exact Finset.sum_bij (fun (j : Fin (piece k).card) _ => ePk j)
              (fun j _ => Finset.orderEmbOfFin_mem (piece k) rfl j)
              (fun _ _ _ _ h => ePk.injective h)
              (fun u hu => ⟨((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩, Finset.mem_univ _, by
                change (((piece k).orderIsoOfFin rfl) (((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
                rw [OrderIso.apply_symm_apply]⟩)
              (fun j _ => by
                dsimp only [coeff]
                have hm := Finset.orderEmbOfFin_mem (piece k) rfl j
                rw [dite_eq_left hm]
                have hs : ((piece k).orderIsoOfFin rfl).symm ⟨ePk j, hm⟩ = j := ((piece k).orderIsoOfFin rfl).symm_apply_apply j
                rw [hs])
          rw [heq_c]
          have hlin := l2Norm_lincomb_Z_le hq1 data eGrp coeff
          have hsum_c : ∑ u : Fin N, |coeff u| ≤ 5 * (q : ℝ) ^ (1000 : ℕ) := by
            rw [← Finset.sum_subset (Finset.subset_univ (piece k)) fun u _ hu => by dsimp only [coeff]; rw [dite_eq_right hu, abs_zero]]
            calc ∑ u ∈ piece k, |coeff u| ≤ ∑ _u ∈ piece k, (1 : ℝ) := Finset.sum_le_sum fun u hu => by
                  dsimp only [coeff]; rw [dite_eq_left hu]
                  have h1 := hx_01 (((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩)
                  have h2 := hξ_01 (((piece k).orderIsoOfFin rfl).symm ⟨u, hu⟩)
                  rcases h1 with h0' | h1'
                  · rw [h0', abs_le]; constructor <;> linarith
                  · rw [h1', abs_le]; constructor <;> linarith
              _ = ((piece k).card : ℝ) := by simp
              _ ≤ 5 * (q : ℝ) ^ (1000 : ℕ) := hpk_card.2
          have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
            have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
              _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
          have h20 : (20 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (20 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
          calc l2Norm _ ≤ (5 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
                hlin.trans (mul_le_mul_of_nonneg_right hsum_c (by positivity))
            _ ≤ 20 * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) := by
                have hmul := mul_le_mul_of_nonneg_left hrtq (by positivity : 0 ≤ 20 * (q : ℝ) ^ (101000 : ℕ))
                have heq : (5 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) =
                    20 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by
                  calc (5 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ))
                      = 20 * ((q : ℝ) ^ (1000 : ℕ) * (q : ℝ) ^ (100000 : ℕ)) * Real.sqrt (q : ℝ) := by ring
                    _ = 20 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by rw [← pow_add]
                linarith only [hmul, heq]
            _ ≤ (q : ℝ) * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 (by positivity)) hq_pos.le
            _ = (q : ℝ) ^ (101002 : ℕ) := by rw [← pow_succ', ← pow_succ]
            _ ≤ (q : ℝ) ^ (102000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        refine ⟨lh, cErr, hlh_sub, fun h => (h0 h).elim, fun h => (hM h).elim,
          fun _ _ => ⟨hcnt_dev, hcut_id⟩, fun a ha => ?_, hcErr_norm, fun {μ} hμ => ?_⟩
        · dsimp only [cErr]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [data.Z_lower_tri a (eGrp (ePk j)) (by rw [heGrp (ePk j)]; exact ha), mul_zero]
        · let e2 : Fin (m + data.k) → ℝ := (2 : ℝ) • eHalf
          refine ⟨augLeft e2, augRight e2, by rw [augJoin_augLeft_augRight]; exact (Hhat i.1).smul_mem _ heH, ?_, ?_, ?_⟩
          · intro a ha
            have he2K : e2 - ∑ j : Fin (piece k).card, (x_k j - ξ_k j) • vHat (eGrp (ePk j)) ∈ Hhat (i.1 + 1) := by
              have hrew : e2 - ∑ j : Fin (piece k).card, (x_k j - ξ_k j) • vHat (eGrp (ePk j)) =
                  (2 : ℝ) • (eHalf - ∑ j : Fin (piece k).card, (x_k j - ξ_k j) • vHalf j) := by
                dsimp only [e2, vHalf]; rw [smul_sub, Finset.smul_sum]
                congr 1; exact Finset.sum_congr rfl fun j _ => by
                  rw [smul_smul, smul_smul]; congr 1; ring
              rw [hrew]; exact (Hhat (i.1 + 1)).smul_mem _ heK
            have hdiff0 := he2K.2 a (by rw [ha]; omega)
            have haug_sub : augRight (e2 - ∑ j : Fin (piece k).card, (x_k j - ξ_k j) • vHat (eGrp (ePk j))) a =
                augRight e2 a - cErr a := by
              simp only [augRight, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cErr]
              have hvR : ∀ l : Fin nList, vHat l (Fin.natAdd m a) = data.Z a l := fun l => by
                have h := congrFun (augRight_augJoin (v l - S (coord (v l))) (fun a' => data.Z a' l)) a
                simpa only [augRight] using h
              simp_rw [hvR]
            linarith
          · rw [augJoin_augLeft_augRight]; dsimp only [e2]
            rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [hfr_step i] at heΛ
            have hrt : Real.sqrt (data.r i : ℝ) ≤ (q : ℝ) := by
              have hrq : (data.r i : ℝ) ≤ (q : ℝ) ^ 2 := by
                have hr2 : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le_2q
                have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
                nlinarith only [hr2, hq2']
              calc Real.sqrt (data.r i : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt hrq
                _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
            have h18 : 2 * (10 : ℝ) ^ (17 : ℕ) ≤ (q : ℝ) :=
              (le_ten_pow_1000 (by norm_num : 2 * (10 : ℝ) ^ (17 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
            calc 2 * extSeminorm Ehat eHalf ≤ 2 * ((10 : ℝ) ^ (17 : ℕ) * Real.sqrt (data.r i : ℝ)) := by linarith
              _ = (2 * (10 : ℝ) ^ (17 : ℕ)) * Real.sqrt (data.r i : ℝ) := by ring
              _ ≤ (q : ℝ) * (q : ℝ) := mul_le_mul h18 hrt (Real.sqrt_nonneg _) hq_pos.le
              _ = (q : ℝ) ^ (2 : ℕ) := (sq _).symm
              _ ≤ (q : ℝ) ^ (400000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
          · rw [augJoin_augLeft_augRight]; dsimp only [e2]
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hcost_nn := costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s_k) hμ
            have h1 := mul_le_mul_of_nonneg_left (hePair hμ) (by norm_num : (0 : ℝ) ≤ 2)
            have h2 : 2 * (10 : ℝ) ^ (51 : ℕ) ≤ (10 : ℝ) ^ (54 : ℕ) * A_star := by nlinarith only [hA1]
            calc 2 * |dotProduct (lawMean μ - lawMean (nodeLaw s_k)) (Ehat.V.mulVec eHalf)|
                ≤ 2 * ((10 : ℝ) ^ (51 : ℕ) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ / Real.sqrt (d : ℝ)) := h1
              _ = ((2 * (10 : ℝ) ^ (51 : ℕ)) / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ := by ring
              _ ≤ ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _)) hcost_nn
  choose leftHalf cutErr hcut_all using hcut_ex
  -- Step 2: Check period sizes `1 ≤ (period r).card ≤ 6 * q^{1000}` and order each period via `prior_period_order`!
  have hper_card : ∀ r : Fin M_per,
      let per_r := (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
      1 ≤ per_r.card ∧ per_r.card ≤ 6 * q ^ 1000 := fun r => by
    intro per_r
    have hdisj_r : Disjoint (piece r.castSucc \ leftHalf r.castSucc) (leftHalf r.succ) := by
      have hne : r.castSucc ≠ r.succ := fun h => by have := congrArg Fin.val h; simp at this
      exact ((hdisj _ _ hne).mono_left Finset.sdiff_subset).mono_right (hcut_all r.succ).1
    have hcard_eq : (per_r.card : ℝ) = ((piece r.castSucc).card : ℝ) - ((leftHalf r.castSucc).card : ℝ) + ((leftHalf r.succ).card : ℝ) := by
      dsimp only [per_r]
      rw [Finset.card_union_of_disjoint hdisj_r, Finset.card_sdiff_of_subset (hcut_all r.castSucc).1]
      have hle := Finset.card_le_card (hcut_all r.castSucc).1
      rw [Nat.cast_add, Nat.cast_sub hle]
    have hq40_small : 2 * (q : ℝ) ^ (40 : ℕ) ≤ (1 / 100 : ℝ) * (q : ℝ) ^ (1000 : ℕ) := by
      have h200 : (200 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (200 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      calc 2 * (q : ℝ) ^ (40 : ℕ) = (1 / 100 : ℝ) * (200 * (q : ℝ) ^ (40 : ℕ)) := by ring
        _ ≤ (1 / 100 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (40 : ℕ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h200 (by positivity)) (by norm_num)
        _ = (1 / 100 : ℝ) * (q : ℝ) ^ (41 : ℕ) := by rw [← pow_succ']
        _ ≤ (1 / 100 : ℝ) * (q : ℝ) ^ (1000 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)) (by norm_num)
    have hleft_b : (1 / 10 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((piece r.castSucc).card : ℝ) - ((leftHalf r.castSucc).card : ℝ) ∧
        ((piece r.castSucc).card : ℝ) - ((leftHalf r.castSucc).card : ℝ) ≤ 3 * (q : ℝ) ^ (1000 : ℕ) := by
      by_cases hr0 : r.1 = 0
      · have h0 := ((hcut_all r.castSucc).2.1 hr0).1
        have hc := (hcards r.castSucc).1 (Or.inl hr0)
        rw [h0, Finset.card_empty, Nat.cast_zero, sub_zero]
        exact ⟨by linarith, hc.2⟩
      · have hint : 1 ≤ r.castSucc.1 ∧ r.castSucc.1 < M_per := ⟨Nat.pos_of_ne_zero hr0, r.2⟩
        have hc := (hcards r.castSucc).2 hint
        have hdev := ((hcut_all r.castSucc).2.2.2.1 hint.1 hint.2).1
        rw [abs_le] at hdev; constructor <;> linarith
    have hright_b : (1 / 10 : ℝ) * (q : ℝ) ^ (1000 : ℕ) ≤ ((leftHalf r.succ).card : ℝ) ∧
        ((leftHalf r.succ).card : ℝ) ≤ 3 * (q : ℝ) ^ (1000 : ℕ) := by
      by_cases hrM : r.1 + 1 = M_per
      · have hM := ((hcut_all r.succ).2.2.1 hrM).1
        have hc := (hcards r.succ).1 (Or.inr hrM)
        rw [hM]; exact ⟨by linarith, hc.2⟩
      · have hint : 1 ≤ r.succ.1 ∧ r.succ.1 < M_per := ⟨by simp, by have := r.2; simp; omega⟩
        have hc := (hcards r.succ).2 hint
        have hdev := ((hcut_all r.succ).2.2.2.1 hint.1 hint.2).1
        rw [abs_le] at hdev; constructor <;> linarith
    have h1_le : (1 : ℝ) ≤ (per_r.card : ℝ) := by
      have h5 : (5 : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) :=
        ((le_ten_pow_1000 (by norm_num : (5 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
      linarith
    have hle6 : (per_r.card : ℝ) ≤ ((6 * q ^ 1000 : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h1_le, by exact_mod_cast hle6⟩
  have hord_ex : ∀ r : Fin M_per,
      let per_r := (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
      let ePer : Fin per_r.card ↪o Fin N := per_r.orderEmbOfFin rfl
      let s_r := nearestDyadicNode j_mesh ((r.1 : ℝ) * p)
      ∃ π : Equiv.Perm (Fin per_r.card),
        ∀ (kIdx : Fin (per_r.card + 1)) {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          ∃ e_k : Fin (m + data.k) → ℝ,
            e_k ∈ Hhat i.1 ∧
            e_k - ((∑ j : Fin kIdx.1, vHat (eGrp (ePer (π (Fin.castLE (Nat.le_of_lt_succ kIdx.2) j))))) -
              ((kIdx.1 : ℝ) / (per_r.card : ℝ)) • ∑ j : Fin per_r.card, vHat (eGrp (ePer j))) ∈ Hhat (i.1 + 1) ∧
            extSeminorm Ehat e_k ≤ (q : ℝ) ^ (400000 : ℕ) ∧
            |dotProduct (lawMean μ - lawMean (nodeLaw s_r)) (Ehat.V.mulVec e_k)| ≤
              ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_r) μ := fun r => by
    intro per_r ePer s_r
    exact prior_period_order hd (hper_card r).1 hq (hper_card r).2 Ehat hLH hPosDefHat
      (hfr_step i) hri_pos hri_le_2q hb_lo hb1 h2q (hnodeLaw s_r)
      (fun j => vHat (eGrp (ePer j))) (fun j => by simpa [heGrp (ePer j)] using hvHat_mem (eGrp (ePer j)))
      (fun j => hvHat_norm (eGrp (ePer j))) hIH hA1 hA_ge
  choose perOrd hperOrd using hord_ex
  refine ⟨leftHalf, cutErr, perOrd, fun k => (hcut_all k).1, ((hcut_all 0).2.1 rfl).1,
    ((hcut_all (Fin.last M_per)).2.2.1 (by simp)).1,
    ⟨((hcut_all 0).2.1 rfl).2, ((hcut_all (Fin.last M_per)).2.2.1 (by simp)).2⟩,
    fun k => ⟨(hcut_all k).2.2.2.2.1, (hcut_all k).2.2.2.2.2.1,
      fun hk1 hklt => ((hcut_all k).2.2.2.1 hk1 hklt).2, (hcut_all k).2.2.2.2.2.2⟩,
    fun r => ⟨(hper_card r).1, (hper_card r).2, hperOrd r⟩⟩

/-- Helper 4B-3: Raw `E_row_bound`, `a_row_bound`, and `eta_norm` for the snapped marks `idx` of a multi-period group. -/
private lemma prior_multi_raw_E_a_eta {q nList K : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    {coord_v : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ)) coord_v)
    (i : Fin data.m) (hper_pos : 1 ≤ priorPerExp q (data.nPre i))
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ) (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1)
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (t_prelim : Fin (data.grpCard i) → ℝ) (idx : Fin (data.grpCard i) → Fin K)
    (hraw_ls : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∀ c : Fin q,
        |∑ u : Fin (data.grpCard i), ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) *
          (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (25 : ℕ)) ∧
      (∀ pr : ℕ+,
        |∑ u : Fin (data.grpCard i), ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * aRow pr u| ≤
          (q : ℝ) ^ (25 : ℕ) * (pr.1 : ℝ) ^ 12) ∧
      l2Norm (fun a : Fin data.k => ∑ u : Fin (data.grpCard i), ((if t_prelim u ≤ x then (1 : ℝ) else 0) - qTilde u x) * data.Z a (eGrp u)) ≤
        (q : ℝ) ^ (100028 : ℕ))
    (hloc_per : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ r : Fin (2 ^ priorPerExp q (data.nPre i)),
        (r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) ≤ t ∧
        t ≤ ((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)))
    (hind_diff_small : ∀ (r : Fin (2 ^ priorPerExp q (data.nPre i))) (t : ℝ),
      (r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) ≤ t →
      t ≤ ((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) →
      let M_per := 2 ^ priorPerExp q (data.nPre i)
      let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
      let cutMid : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ M_per then ((k : ℝ) - 1 / 2) * p else 1
      ((Finset.univ.filter fun u : Fin (data.grpCard i) => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)).card : ℝ) ≤
        10 * (q : ℝ) ^ (1000 : ℕ))
    (hqTilde_shift_sum : ∀ (r : Fin (2 ^ priorPerExp q (data.nPre i))) (t : ℝ),
      (r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) ≤ t →
      t ≤ ((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) →
      let M_per := 2 ^ priorPerExp q (data.nPre i)
      let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
      let cutMid : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ M_per then ((k : ℝ) - 1 / 2) * p else 1
      ∑ u : Fin (data.grpCard i), |qTilde u t - qTilde u (cutMid r.1)| ≤ 12 * (q : ℝ) ^ (1000 : ℕ)) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c : Fin q,
      |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
        (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (1020 : ℕ)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ pr : ℕ+,
      |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow pr u| ≤
        (q : ℝ) ^ (1020 : ℕ) * (pr.1 : ℝ) ^ (12 : ℕ)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      l2Norm (fun a : Fin data.k => ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)) ≤
        (q : ℝ) ^ (102000 : ℕ)) := by
  classical
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let N := data.grpCard i
  let M_per := 2 ^ priorPerExp q (data.nPre i)
  let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
  let cutMid : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ M_per then ((k : ℝ) - 1 / 2) * p else 1
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_inv : (M_per : ℝ) * p = 1 := by
    have hM_eq : (M_per : ℝ) = (2 : ℝ) ^ (priorPerExp q (data.nPre i)) := by dsimp only [M_per]; norm_cast
    have hp_eq : p = ((2 : ℝ) ^ (priorPerExp q (data.nPre i)))⁻¹ := by dsimp only [p]; rw [zpow_neg, zpow_natCast]
    rw [hM_eq, hp_eq]; exact mul_inv_cancel₀ (by positivity)
  have _ := hper_pos
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht1 c
    obtain ⟨r, htr0, htr1⟩ := hloc_per t ht0 ht1
    have hcr_b : 0 ≤ cutMid r.1 ∧ cutMid r.1 ≤ 1 := by
      dsimp only [cutMid]; split_ifs with h0 hle
      · norm_num
      · have h1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h2 : (r.1 : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast hle
        exact ⟨by nlinarith only [h1, hp_pos], by nlinarith only [h2, hp_pos, hp_inv]⟩
      · norm_num
    let wRow : Fin N → ℝ := fun u => data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ))
    have hwRow1 : ∀ u, |wRow u| ≤ 1 := fun u => by
      dsimp only [wRow]
      have hpos : 0 < 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by positivity
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      have hsq : (data.E c (eGrp u)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
        have hle := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' (eGrp u)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        have hE := data.E_norm (eGrp u)
        have hsq_eq : (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) ^ 2 = 4 * (q : ℝ) * ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
        unfold l2NormSq at hE; linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hpos.le] at hrt
    have hraw := (hraw_ls (cutMid r.1) hcr_b.1 hcr_b.2).1 c
    have hsplit : ∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * wRow u =
        (∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * wRow u) +
        (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * wRow u) -
        (∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * wRow u) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    have hdiff1 : |∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * wRow u| ≤
        10 * (q : ℝ) ^ (1000 : ℕ) := by
      let Sd := Finset.univ.filter fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)
      rw [← Finset.sum_subset (Finset.subset_univ Sd) fun u _ hu => by
        have heq : (G (idx u) ≤ t) = (t_prelim u ≤ cutMid r.1) := by
          by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
        simp [heq]]
      calc |∑ u ∈ Sd, _| ≤ ∑ u ∈ Sd, |((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * wRow u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Sd, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; have h1 : |(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)| ≤ 1 := by
              split_ifs <;> norm_num
            exact (mul_le_mul h1 (hwRow1 u) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (Sd.card : ℝ) := by simp
        _ ≤ 10 * (q : ℝ) ^ (1000 : ℕ) := hind_diff_small r t htr0 htr1
    have hdiff2 : |∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * wRow u| ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by
      calc |∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * wRow u|
          ≤ ∑ u : Fin N, |(qTilde u t - qTilde u (cutMid r.1)) * wRow u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hwRow1 u) (abs_nonneg _)).trans_eq (mul_one _)
        _ ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := hqTilde_shift_sum r t htr0 htr1
    have htot : (q : ℝ) ^ (25 : ℕ) + 10 * (q : ℝ) ^ (1000 : ℕ) + 12 * (q : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) ^ (1020 : ℕ) := by
      have h1 : (q : ℝ) ^ (25 : ℕ) ≤ (q : ℝ) ^ (1000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have h23 : (23 : ℝ) ≤ (q : ℝ) ^ (20 : ℕ) :=
        ((le_ten_pow_1000 (by norm_num : (23 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
      calc (q : ℝ) ^ (25 : ℕ) + 10 * (q : ℝ) ^ (1000 : ℕ) + 12 * (q : ℝ) ^ (1000 : ℕ)
          ≤ 23 * (q : ℝ) ^ (1000 : ℕ) := by linarith
        _ ≤ (q : ℝ) ^ (20 : ℕ) * (q : ℝ) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_right h23 (by positivity)
        _ = (q : ℝ) ^ (1020 : ℕ) := (pow_add _ _ _).symm
    have htri1 := abs_sub
      ((∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * wRow u) +
       (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * wRow u))
      (∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * wRow u)
    have htri2 := abs_add_le
      (∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * wRow u)
      (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * wRow u)
    linarith only [htri1, htri2, hraw, hdiff1, hdiff2, htot]
  · intro t ht0 ht1 pr
    obtain ⟨r, htr0, htr1⟩ := hloc_per t ht0 ht1
    have hcr_b : 0 ≤ cutMid r.1 ∧ cutMid r.1 ≤ 1 := by
      dsimp only [cutMid]; split_ifs with h0 hle
      · norm_num
      · have h1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h2 : (r.1 : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast hle
        exact ⟨by nlinarith only [h1, hp_pos], by nlinarith only [h2, hp_pos, hp_inv]⟩
      · norm_num
    have hraw := (hraw_ls (cutMid r.1) hcr_b.1 hcr_b.2).2.1 pr
    have hsplit : ∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow pr u =
        (∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * aRow pr u) +
        (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * aRow pr u) -
        (∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * aRow pr u) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    have hdiff1 : |∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * aRow pr u| ≤
        10 * (q : ℝ) ^ (1000 : ℕ) := by
      let Sd := Finset.univ.filter fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)
      rw [← Finset.sum_subset (Finset.subset_univ Sd) fun u _ hu => by
        have heq : (G (idx u) ≤ t) = (t_prelim u ≤ cutMid r.1) := by
          by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
        simp [heq]]
      calc |∑ u ∈ Sd, _| ≤ ∑ u ∈ Sd, |((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * aRow pr u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ Sd, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; have h1 : |(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)| ≤ 1 := by
              split_ifs <;> norm_num
            exact (mul_le_mul h1 (haRow pr u) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (Sd.card : ℝ) := by simp
        _ ≤ 10 * (q : ℝ) ^ (1000 : ℕ) := hind_diff_small r t htr0 htr1
    have hdiff2 : |∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * aRow pr u| ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by
      calc |∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * aRow pr u|
          ≤ ∑ u : Fin N, |(qTilde u t - qTilde u (cutMid r.1)) * aRow pr u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| := Finset.sum_le_sum fun u _ => by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (haRow pr u) (abs_nonneg _)).trans_eq (mul_one _)
        _ ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := hqTilde_shift_sum r t htr0 htr1
    have hpr1 : (1 : ℝ) ≤ (pr.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast pr.2)
    have htot : (q : ℝ) ^ (25 : ℕ) + 10 * (q : ℝ) ^ (1000 : ℕ) + 12 * (q : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) ^ (1020 : ℕ) := by
      have h1 : (q : ℝ) ^ (25 : ℕ) ≤ (q : ℝ) ^ (1000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have h23 : (23 : ℝ) ≤ (q : ℝ) ^ (20 : ℕ) :=
        ((le_ten_pow_1000 (by norm_num : (23 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
      calc (q : ℝ) ^ (25 : ℕ) + 10 * (q : ℝ) ^ (1000 : ℕ) + 12 * (q : ℝ) ^ (1000 : ℕ)
          ≤ 23 * (q : ℝ) ^ (1000 : ℕ) := by linarith
        _ ≤ (q : ℝ) ^ (20 : ℕ) * (q : ℝ) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_right h23 (by positivity)
        _ = (q : ℝ) ^ (1020 : ℕ) := (pow_add _ _ _).symm
    have htri1 := abs_sub
      ((∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * aRow pr u) +
       (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * aRow pr u))
      (∑ u : Fin N, (qTilde u t - qTilde u (cutMid r.1)) * aRow pr u)
    have htri2 := abs_add_le
      (∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * aRow pr u)
      (∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) * aRow pr u)
    have hq1000_nn : (0 : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) := by positivity
    nlinarith only [htri1, htri2, hraw, hdiff1, hdiff2, htot, hpr1, hq1000_nn]
  · intro t ht0 ht1
    obtain ⟨r, htr0, htr1⟩ := hloc_per t ht0 ht1
    have hcr_b : 0 ≤ cutMid r.1 ∧ cutMid r.1 ≤ 1 := by
      dsimp only [cutMid]; split_ifs with h0 hle
      · norm_num
      · have h1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h2 : (r.1 : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast hle
        exact ⟨by nlinarith only [h1, hp_pos], by nlinarith only [h2, hp_pos, hp_inv]⟩
      · norm_num
    let v1 : Fin data.k → ℝ := fun a => ∑ u : Fin N, ((if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0) - qTilde u (cutMid r.1)) * data.Z a (eGrp u)
    let c2 : Fin N → ℝ := fun u => ((if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)) - (qTilde u t - qTilde u (cutMid r.1))
    let v2 : Fin data.k → ℝ := fun a => ∑ u : Fin N, c2 u * data.Z a (eGrp u)
    have heq : (fun a : Fin data.k => ∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)) =
        v1 + v2 := by
      ext a; simp only [v1, v2, c2, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [heq]
    have hv1 : l2Norm v1 ≤ (q : ℝ) ^ (100028 : ℕ) := (hraw_ls (cutMid r.1) hcr_b.1 hcr_b.2).2.2
    have hc2_sum : ∑ u : Fin N, |c2 u| ≤ 22 * (q : ℝ) ^ (1000 : ℕ) := by
      have h1 : ∑ u : Fin N, |(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)| ≤
          10 * (q : ℝ) ^ (1000 : ℕ) := by
        let Sd := Finset.univ.filter fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)
        rw [← Finset.sum_subset (Finset.subset_univ Sd) fun u _ hu => by
          have heq' : (G (idx u) ≤ t) = (t_prelim u ≤ cutMid r.1) := by
            by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          simp [heq']]
        calc ∑ u ∈ Sd, _ ≤ ∑ _u ∈ Sd, (1 : ℝ) := Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
          _ = (Sd.card : ℝ) := by simp
          _ ≤ 10 * (q : ℝ) ^ (1000 : ℕ) := hind_diff_small r t htr0 htr1
      calc ∑ u : Fin N, |c2 u|
          ≤ ∑ u : Fin N, (|(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)| +
              |qTilde u t - qTilde u (cutMid r.1)|) := Finset.sum_le_sum fun u _ => abs_sub _ _
        _ = (∑ u : Fin N, |(if G (idx u) ≤ t then (1 : ℝ) else 0) - (if t_prelim u ≤ cutMid r.1 then (1 : ℝ) else 0)|) +
            ∑ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| := Finset.sum_add_distrib
        _ ≤ 22 * (q : ℝ) ^ (1000 : ℕ) := by linarith only [h1, hqTilde_shift_sum r t htr0 htr1]
    have hv2 : l2Norm v2 ≤ (q : ℝ) ^ (101010 : ℕ) := by
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
          _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
      have h88 : (88 : ℝ) ≤ (q : ℝ) ^ (9 : ℕ) :=
        ((le_ten_pow_1000 (by norm_num : (88 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
      calc l2Norm v2 ≤ (22 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
            (l2Norm_lincomb_Z_le hq1 data eGrp c2).trans (mul_le_mul_of_nonneg_right hc2_sum (by positivity))
        _ ≤ 88 * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hrtq (by positivity : 0 ≤ 88 * (q : ℝ) ^ (101000 : ℕ))
            have heq' : (22 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) =
                88 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by
              calc (22 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ))
                  = 88 * ((q : ℝ) ^ (1000 : ℕ) * (q : ℝ) ^ (100000 : ℕ)) * Real.sqrt (q : ℝ) := by
                    generalize (q : ℝ) ^ (1000 : ℕ) = Q1; generalize (q : ℝ) ^ (100000 : ℕ) = Q2; ring
                _ = 88 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by rw [← pow_add]
            linarith only [hmul, heq']
        _ ≤ (q : ℝ) ^ (9 : ℕ) * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h88 (by positivity)) hq_pos.le
        _ = (q : ℝ) ^ (101010 : ℕ) := by rw [← pow_add, ← pow_succ]
    have htot : (q : ℝ) ^ (100028 : ℕ) + (q : ℝ) ^ (101010 : ℕ) ≤ (q : ℝ) ^ (102000 : ℕ) := by
      have h1 : (q : ℝ) ^ (100028 : ℕ) ≤ (q : ℝ) ^ (101010 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      have h2 : 2 * (q : ℝ) ^ (101010 : ℕ) ≤ (q : ℝ) ^ (102000 : ℕ) := by
        have h2q : (2 : ℝ) ≤ (q : ℝ) ^ (990 : ℕ) := (by exact_mod_cast hq2 : (2 : ℝ) ≤ (q : ℝ)).trans (le_self_pow₀ (by exact_mod_cast hq1) (by norm_num))
        calc 2 * (q : ℝ) ^ (101010 : ℕ) ≤ (q : ℝ) ^ (990 : ℕ) * (q : ℝ) ^ (101010 : ℕ) := mul_le_mul_of_nonneg_right h2q (by positivity)
          _ = (q : ℝ) ^ (102000 : ℕ) := (pow_add _ _ _).symm
      linarith only [h1, h2]
    exact (l2Norm_add_le v1 v2).trans (by linarith only [hv1, hv2, htot])

/-- Helper 4B-4: Local `decomp` witness for a multi-period positive-rank group given its snapped marks `idx`,
periods `period`, cut errors `cutErr`, and interior orderings `perOrd`. -/
private lemma prior_multi_decomp_proof {d m q nList K : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub : Submodule ℝ (Fin m → ℝ)}
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (i : Fin data.m) (hper_pos : 1 ≤ priorPerExp q (data.nPre i))
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (G : Fin K → ℝ) (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_slope : ∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x))
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (hnodeLaw : ∀ s, IsProbVec (nodeLaw s))
    {A_star : ℝ} (hA1 : 1 ≤ A_star)
    (period : Fin (2 ^ priorPerExp q (data.nPre i)) → Finset (Fin (data.grpCard i)))
    (cutErr : Fin (2 ^ priorPerExp q (data.nPre i) + 1) → Fin data.k → ℝ)
    (perOrd : (r : Fin (2 ^ priorPerExp q (data.nPre i))) → Equiv.Perm (Fin (period r).card))
    (hcut_props : ∀ k : Fin (2 ^ priorPerExp q (data.nPre i) + 1),
      (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → cutErr k a = 0) ∧
      l2Norm (cutErr k) ≤ (q : ℝ) ^ (102000 : ℕ) ∧
      (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
        let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
        let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
        let s_k := nearestDyadicNode (priorMeshExp q (data.nPre i)) ((k.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)))
        ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
          augJoin w z' ∈ Hhat i.1 ∧
          (∀ a : Fin data.k, data.blockOf a = i → z' a = cutErr k a) ∧
          extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400000 : ℕ) ∧
          |dotProduct (lawMean μ - lawMean (nodeLaw s_k)) (Ehat.V.mulVec (augJoin w z'))| ≤
            ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_k) μ))
    (hper_props : ∀ r : Fin (2 ^ priorPerExp q (data.nPre i)),
      1 ≤ (period r).card ∧ (period r).card ≤ 6 * q ^ 1000 ∧
      (∀ (kIdx : Fin ((period r).card + 1)) {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        let ePer : Fin (period r).card ↪o Fin (data.grpCard i) := (period r).orderEmbOfFin rfl
        let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
        let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
        let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
        let vHat : Fin nList → Fin (m + data.k) → ℝ := fun j => augJoin (v j - S (coord (v j))) (fun a => data.Z a j)
        let s_r := nearestDyadicNode (priorMeshExp q (data.nPre i)) ((r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)))
        ∃ e_k : Fin (m + data.k) → ℝ,
          e_k ∈ Hhat i.1 ∧
          e_k - ((∑ j : Fin kIdx.1, vHat (eGrp (ePer (perOrd r (Fin.castLE (Nat.le_of_lt_succ kIdx.2) j))))) -
            ((kIdx.1 : ℝ) / ((period r).card : ℝ)) • ∑ j : Fin (period r).card, vHat (eGrp (ePer j))) ∈ Hhat (i.1 + 1) ∧
          extSeminorm Ehat e_k ≤ (q : ℝ) ^ (400000 : ℕ) ∧
          |dotProduct (lawMean μ - lawMean (nodeLaw s_r)) (Ehat.V.mulVec e_k)| ≤
            ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_r) μ))
    (hper_sum_full : ∀ (f : Fin (data.grpCard i) → ℝ),
      ∑ r : Fin (2 ^ priorPerExp q (data.nPre i)), ∑ u ∈ period r, f u = ∑ u : Fin (data.grpCard i), f u)
    (perOf : Fin (data.grpCard i) → Fin (2 ^ priorPerExp q (data.nPre i)))
    (posOf : (u : Fin (data.grpCard i)) → Fin (period (perOf u)).card)
    (hpos_bij : ∀ (r : Fin (2 ^ priorPerExp q (data.nPre i))) (j : Fin (period r).card),
      let u := (period r).orderEmbOfFin rfl (perOrd r j)
      perOf u = r ∧ (posOf u).1 = j.1)
    (idx : Fin (data.grpCard i) → Fin K)
    (hclose : ∀ u : Fin (data.grpCard i),
      let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
      |G (idx u) - (((perOf u).1 : ℝ) * p + (((posOf u).1 : ℝ) + 1 / 2) / ((period (perOf u)).card : ℝ) * p)| ≤
        1 / (200 * (data.nPre i : ℝ)))
    (hw_le_per : ∀ r : Fin (2 ^ priorPerExp q (data.nPre i)),
      1 / (200 * (data.nPre i : ℝ)) ≤ (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) / (10 * ((period r).card : ℝ)))
    (hmark_in_per : ∀ (r : Fin (2 ^ priorPerExp q (data.nPre i))) (u : Fin (data.grpCard i)), u ∈ period r →
      (r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) < G (idx u) ∧
      G (idx u) < ((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)))
    (hloc_per : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ r : Fin (2 ^ priorPerExp q (data.nPre i)),
        (r.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)) ≤ t ∧
        t ≤ ((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ)))
    (hcut_prefix : ∀ (mIdx : Fin (2 ^ priorPerExp q (data.nPre i) + 1)) (a : Fin data.k),
      data.blockOf a = i →
      (∑ r' : Fin mIdx.1, ∑ u ∈ period ⟨r'.1, by have := mIdx.2; omega⟩, data.Z a (eGrp u)) -
        (∑ u : Fin (data.grpCard i), qTilde u ((mIdx.1 : ℝ) * (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))) * data.Z a (eGrp u)) =
      cutErr mIdx a) :
    ∀ (_ : 0 < data.r i) (t : ℝ), 0 ≤ t → t ≤ 1 →
      let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
      let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
      let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
      ∃ (node : Fin 3 → Fin (2 ^ priorMeshExp q (data.nPre i)))
        (term : Fin 3 → Fin data.k → ℝ)
        (α : Fin (data.grpCard i) → ℝ),
        (∀ r : Fin 3, priorMeshExp q (data.nPre i) = 0 ∨
          circDist t (dyadicNode (priorMeshExp q (data.nPre i)) (node r)) ≤
            (7 / 12 : ℝ) * (2 : ℝ) ^ (-(priorMeshExp q (data.nPre i) : ℤ))) ∧
        (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term r a = 0) ∧
          l2Norm (term r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
        (∑ u : Fin (data.grpCard i), |α u| ≤ 4) ∧
        (∀ a : Fin data.k, data.blockOf a = i →
          ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u) =
            (∑ r : Fin 3, term r a) + ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp u)) ∧
        (∀ (r : Fin 3) {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
            augJoin w z' ∈ Hhat i.1 ∧
            (∀ a : Fin data.k, data.blockOf a = i → z' a = term r a) ∧
            extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
            |dotProduct (lawMean μ - lawMean (nodeLaw (node r))) (Ehat.V.mulVec (augJoin w z'))| ≤
              ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
                costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (node r)) μ) := by
  classical
  intro _ t ht0 ht1
  obtain ⟨hq1, _, _, hq10, _⟩ := prior_large_q_facts hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  let N := data.grpCard i
  let M_per := 2 ^ priorPerExp q (data.nPre i)
  let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
  let j_mesh := priorMeshExp q (data.nPre i)
  let ePer : (r : Fin M_per) → Fin (period r).card ↪o Fin N := fun r => (period r).orderEmbOfFin rfl
  let w : ℝ := 1 / (200 * (data.nPre i : ℝ))
  let cTgt : Fin N → ℝ := fun u =>
    ((perOf u).1 : ℝ) * p + (((posOf u).1 : ℝ) + 1 / 2) / ((period (perOf u)).card : ℝ) * p
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_inv : (M_per : ℝ) * p = 1 := by
    have hM_eq : (M_per : ℝ) = (2 : ℝ) ^ (priorPerExp q (data.nPre i)) := by dsimp only [M_per]; norm_cast
    have hp_eq : p = ((2 : ℝ) ^ (priorPerExp q (data.nPre i)))⁻¹ := by dsimp only [p]; rw [zpow_neg, zpow_natCast]
    rw [hM_eq, hp_eq]; exact mul_inv_cancel₀ (by positivity)
  have hper_b : (q : ℝ) ^ (1000 : ℕ) < (data.nPre i : ℝ) ∧
      (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) ≤ p ∧ p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) := by
    rcases priorPerExp_bounds hq1 (data.nPre_pos i) with ⟨h0, _, _⟩ | h2
    · omega
    · exact h2
  have hNp_hi : (N : ℝ) * p ≤ 4 * (q : ℝ) ^ (1000 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (data.nPre_card_bounds i).2 hp_pos.le
    have hnp_hi : (data.nPre i : ℝ) * p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := by
      have := (le_div_iff₀ hn_pos).mp hper_b.2.2; linarith only [this]
    linarith only [this, hnp_hi]
  obtain ⟨r, htr0, htr1⟩ := hloc_per t ht0 ht1
  let θ : ℝ := (t - (r.1 : ℝ) * p) / p
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [htr0]) hp_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [htr1])
  have ht_eq_θ : t = (r.1 : ℝ) * p + θ * p := by dsimp only [θ]; rw [div_mul_cancel₀ _ hp_pos.ne']; ring
  let N_r := (period r).card
  have hNr_pos : 1 ≤ N_r := (hper_props r).1
  have hNr_posR : (0 : ℝ) < (N_r : ℝ) := by exact_mod_cast hNr_pos
  let τ : Fin N_r → ℝ := fun j => (G (idx (ePer r (perOrd r j))) - (r.1 : ℝ) * p) / p
  have hτ_close : ∀ j : Fin N_r, |τ j - ((j.1 : ℝ) + 1 / 2) / (N_r : ℝ)| ≤ 1 / (10 * (N_r : ℝ)) := fun j => by
    let u := ePer r (perOrd r j)
    have hpos := hpos_bij r j
    have hc : |G (idx u) - cTgt u| ≤ w := hclose u
    have hc_eq : cTgt u = (r.1 : ℝ) * p + ((j.1 : ℝ) + 1 / 2) / (N_r : ℝ) * p := by
      have h1 : (perOf u).1 = r.1 := congrArg Fin.val hpos.1
      have h2 : (posOf u).1 = j.1 := hpos.2
      have h3 : (period (perOf u)).card = N_r := by dsimp only [N_r]; rw [hpos.1]
      dsimp only [cTgt]
      rw [h2, h1, h3]
    have hrew : τ j - ((j.1 : ℝ) + 1 / 2) / (N_r : ℝ) = (G (idx u) - cTgt u) / p := by
      have h1 : G (idx u) - cTgt u = (G (idx u) - (r.1 : ℝ) * p) - ((j.1 : ℝ) + 1 / 2) / (N_r : ℝ) * p := by
        rw [hc_eq]; ring
      rw [h1, sub_div, mul_div_cancel_right₀ _ hp_pos.ne']
    rw [hrew, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    exact hc.trans ((hw_le_per r).trans_eq (by ring))
  have htau_prop := nearly_uniform_marks_count hNr_pos τ hτ_close
  let S_lt : Finset (Fin N_r) := Finset.univ.filter fun j : Fin N_r => τ j ≤ θ
  let lCard : ℕ := S_lt.card
  have hl_le : lCard ≤ N_r := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hS_lt_eq : S_lt = Finset.univ.filter fun j : Fin N_r => j.1 < lCard := by
    have hdown : ∀ j₁ j₂ : Fin N_r, j₁.1 ≤ j₂.1 → j₂ ∈ S_lt → j₁ ∈ S_lt := fun j₁ j₂ hle hj₂ => by
      rw [Finset.mem_filter] at hj₂ ⊢
      exact ⟨Finset.mem_univ _, (htau_prop.1.monotone hle).trans hj₂.2⟩
    have hsub : Finset.univ.filter (fun j : Fin N_r => j.1 < lCard) ⊆ S_lt := by
      intro j hj; by_contra hnot
      have hj_lt : j.1 < lCard := (Finset.mem_filter.mp hj).2
      have hS_sub : S_lt ⊆ Finset.univ.filter (fun l : Fin N_r => l.1 < j.1) := fun l hl => by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge; exact hnot (hdown j l hge hl)
      have hcard_lt : (Finset.univ.filter (fun l : Fin N_r => l.1 < j.1)).card = j.1 := by
        have hbij : (Finset.univ.filter (fun l : Fin N_r => l.1 < j.1)).card = (Finset.univ : Finset (Fin j.1)).card :=
          (Finset.card_bij (fun (a : Fin j.1) _ => (⟨a.1, lt_trans a.2 j.2⟩ : Fin N_r))
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hS_sub; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by
      have hbij : (Finset.univ.filter (fun j : Fin N_r => j.1 < lCard)).card = (Finset.univ : Finset (Fin lCard)).card :=
        (Finset.card_bij (fun (a : Fin lCard) _ => Fin.castLE hl_le a)
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
      rw [hbij, Finset.card_univ, Fintype.card_fin])).symm
  have hcnt : |(lCard : ℝ) - (N_r : ℝ) * θ| ≤ 2 := htau_prop.2.2 θ ⟨hθ0, hθ1⟩
  let s_L := nearestDyadicNode j_mesh ((r.1 : ℝ) * p)
  let s_R := nearestDyadicNode j_mesh (((r.1 + 1 : ℕ) : ℝ) * p)
  let node : Fin 3 → Fin (2 ^ j_mesh) := fun c => if c = 1 then s_R else s_L
  let prefZ : Fin data.k → ℝ := fun a =>
    (∑ j : Fin lCard, data.Z a (eGrp (ePer r (perOrd r (Fin.castLE hl_le j))))) -
    ((lCard : ℝ) / (N_r : ℝ)) * ∑ u ∈ period r, data.Z a (eGrp u)
  let term : Fin 3 → Fin data.k → ℝ := fun c a =>
    if c = 0 then (1 - θ) * cutErr r.castSucc a
    else if c = 1 then θ * cutErr r.succ a
    else prefZ a
  let α : Fin N → ℝ := fun u =>
    (if u ∈ period r then ((lCard : ℝ) / (N_r : ℝ) - θ) else 0) +
    ((1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t)
  refine ⟨node, term, α, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Every node is within `(7 / 12) * 2^{-j_mesh}` of `t` (or `j_mesh = 0`)!
    intro c
    by_cases hj0 : j_mesh = 0
    · exact Or.inl hj0
    · right
      have hh_lo : (q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre i : ℝ) ≤ (2 : ℝ) ^ (-(j_mesh : ℤ)) := by
        have h1 := priorMeshExp_lower hq1 (data.nPre_pos i)
        have hgt : (q : ℝ) ^ (10 ^ 9 : ℕ) < (data.nPre i : ℝ) := by
          by_contra hle; push Not at hle
          exact hj0 (by dsimp only [j_mesh, priorMeshExp]; rw [ite_eq_left hle])
        rw [min_eq_right ((div_le_one hn_pos).mpr hgt.le)] at h1; exact h1
      have hp_small : p ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (-(j_mesh : ℤ)) := by
        have h24 : 24 * (q : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) := by
          have h24q : (24 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (24 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
          calc 24 * (q : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (1000 : ℕ) := mul_le_mul_of_nonneg_right h24q (pow_nonneg hq_pos.le 1000)
            _ = (q : ℝ) ^ (1001 : ℕ) := by rw [show (1001 : ℕ) = 1000 + 1 from rfl]; exact (pow_succ' (q : ℝ) 1000).symm
            _ ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        calc p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) := hper_b.2.2
          _ = (1 / 12 : ℝ) * (24 * (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ)) := by
              generalize (q : ℝ) ^ (1000 : ℕ) = Q1; ring
          _ ≤ (1 / 12 : ℝ) * ((q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre i : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h24 hn_pos.le) (by norm_num)
          _ ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (-(j_mesh : ℤ)) := mul_le_mul_of_nonneg_left hh_lo (by norm_num)
      dsimp only [node]
      by_cases hc1 : c = 1
      · rw [ite_eq_left hc1]
        have htri := circDist_triangle t (((r.1 + 1 : ℕ) : ℝ) * p) (dyadicNode j_mesh s_R)
        have hd1 : circDist t (((r.1 + 1 : ℕ) : ℝ) * p) ≤ p := by
          have hcast : (((r.1 + 1 : ℕ) : ℝ) * p) = ((r.1 : ℝ) + 1) * p := by push_cast; ring
          exact (circDist_le_abs _ _).trans (by rw [hcast, abs_of_nonpos (by linarith only [htr1])]; linarith only [htr0, htr1])
        have hd2 := circDist_nearestDyadicNode_le j_mesh (((r.1 + 1 : ℕ) : ℝ) * p)
        linarith only [htri, hd1, hd2, hp_small]
      · rw [ite_eq_right hc1]
        have htri := circDist_triangle t ((r.1 : ℝ) * p) (dyadicNode j_mesh s_L)
        have hd1 : circDist t ((r.1 : ℝ) * p) ≤ p :=
          (circDist_le_abs _ _).trans (by rw [abs_of_nonneg (by linarith only [htr0])]; linarith only [htr0, htr1])
        have hd2 := circDist_nearestDyadicNode_le j_mesh ((r.1 : ℝ) * p)
        linarith only [htri, hd1, hd2, hp_small]
  · -- (b) Support on blocks `≥ i` and `l2Norm ≤ q^{200000}`:
    intro c; dsimp only [term]
    split_ifs with hc0 hc1
    · refine ⟨fun a ha => by rw [(hcut_props r.castSucc).1 a ha, mul_zero], ?_⟩
      have hsm : l2Norm (fun a => (1 - θ) * cutErr r.castSucc a) = (1 - θ) * l2Norm (cutErr r.castSucc) := by
        unfold l2Norm l2NormSq
        have heq : ∑ a : Fin data.k, ((1 - θ) * cutErr r.castSucc a) ^ 2 = (1 - θ) ^ 2 * ∑ a : Fin data.k, (cutErr r.castSucc a) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hθ1])]
      rw [hsm]
      calc (1 - θ) * l2Norm (cutErr r.castSucc) ≤ 1 * (q : ℝ) ^ (102000 : ℕ) :=
            mul_le_mul (by linarith only [hθ0]) (hcut_props r.castSucc).2.1 (l2Norm_nonneg _) zero_le_one
        _ = (q : ℝ) ^ (102000 : ℕ) := one_mul _
        _ ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    · refine ⟨fun a ha => by rw [(hcut_props r.succ).1 a ha, mul_zero], ?_⟩
      have hsm : l2Norm (fun a => θ * cutErr r.succ a) = θ * l2Norm (cutErr r.succ) := by
        unfold l2Norm l2NormSq
        have heq : ∑ a : Fin data.k, (θ * cutErr r.succ a) ^ 2 = θ ^ 2 * ∑ a : Fin data.k, (cutErr r.succ a) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ0]
      rw [hsm]
      calc θ * l2Norm (cutErr r.succ) ≤ 1 * (q : ℝ) ^ (102000 : ℕ) :=
            mul_le_mul hθ1 (hcut_props r.succ).2.1 (l2Norm_nonneg _) zero_le_one
        _ = (q : ℝ) ^ (102000 : ℕ) := one_mul _
        _ ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
    · refine ⟨fun a ha => ?_, ?_⟩
      · dsimp only [prefZ]
        have h1 : ∑ j : Fin lCard, data.Z a (eGrp (ePer r (perOrd r (Fin.castLE hl_le j)))) = 0 :=
          Finset.sum_eq_zero fun j _ => data.Z_lower_tri a _ (by rw [heGrp]; exact ha)
        have h2 : ∑ u ∈ period r, data.Z a (eGrp u) = 0 :=
          Finset.sum_eq_zero fun u _ => data.Z_lower_tri a _ (by rw [heGrp]; exact ha)
        rw [h1, h2, mul_zero, sub_zero]
      · let cPref : Fin N → ℝ := fun u =>
          if h : u ∈ period r then
            (if ((perOrd r).symm (((period r).orderIsoOfFin rfl).symm ⟨u, h⟩)).1 < lCard then (1 : ℝ) else 0) -
            (lCard : ℝ) / (N_r : ℝ)
          else 0
        have hrew : prefZ = fun a => ∑ u : Fin N, cPref u * data.Z a (eGrp u) := by
          ext a; dsimp only [prefZ]
          rw [← Finset.sum_subset (Finset.subset_univ (period r)) fun u _ hu => by dsimp only [cPref]; rw [dite_eq_right hu, zero_mul]]
          have hbij : ∑ u ∈ period r, cPref u * data.Z a (eGrp u) =
              ∑ j : Fin N_r, ((if j.1 < lCard then (1 : ℝ) else 0) - (lCard : ℝ) / (N_r : ℝ)) *
                data.Z a (eGrp (ePer r (perOrd r j))) :=
            (Finset.sum_bij (fun (j : Fin N_r) _ => ePer r (perOrd r j))
              (fun j _ => Finset.orderEmbOfFin_mem (period r) rfl (perOrd r j))
              (fun _ _ _ _ h => (perOrd r).injective ((ePer r).injective h))
              (fun u hu => ⟨(perOrd r).symm (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩), Finset.mem_univ _, by
                dsimp only [ePer]; rw [Equiv.apply_symm_apply]
                change (((period r).orderIsoOfFin rfl) (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
                rw [OrderIso.apply_symm_apply]⟩)
              (fun j _ => by
                dsimp only [cPref]
                have hm := Finset.orderEmbOfFin_mem (period r) rfl (perOrd r j)
                rw [dite_eq_left hm]
                have hs : ((period r).orderIsoOfFin rfl).symm ⟨ePer r (perOrd r j), hm⟩ = perOrd r j :=
                  ((period r).orderIsoOfFin rfl).symm_apply_apply (perOrd r j)
                rw [hs, Equiv.symm_apply_apply])).symm
          rw [hbij]
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin N_r => j.1 < lCard))
              fun j _ hj => by
                have : ¬(j.1 < lCard) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                simp [this]]
            have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N_r => j.1 < lCard),
                (if j.1 < lCard then (1 : ℝ) else 0) * data.Z a (eGrp (ePer r (perOrd r j))) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin N_r => j.1 < lCard), data.Z a (eGrp (ePer r (perOrd r j))) :=
              Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2, one_mul]
            rw [h1]
            exact Finset.sum_bij (fun (j : Fin lCard) _ => Fin.castLE hl_le j)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          · congr 1
            exact (Finset.sum_bij (fun (j : Fin N_r) _ => ePer r (perOrd r j))
              (fun j _ => Finset.orderEmbOfFin_mem (period r) rfl (perOrd r j))
              (fun _ _ _ _ h => (perOrd r).injective ((ePer r).injective h))
              (fun u hu => ⟨(perOrd r).symm (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩), Finset.mem_univ _, by
                dsimp only [ePer]; rw [Equiv.apply_symm_apply]
                change (((period r).orderIsoOfFin rfl) (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
                rw [OrderIso.apply_symm_apply]⟩)
              (fun _ _ => rfl)).symm
        rw [hrew]
        have hsum_c : ∑ u : Fin N, |cPref u| ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by
          rw [← Finset.sum_subset (Finset.subset_univ (period r)) fun u _ hu => by dsimp only [cPref]; rw [dite_eq_right hu, abs_zero]]
          have hdiv0 : 0 ≤ (lCard : ℝ) / (N_r : ℝ) := div_nonneg (Nat.cast_nonneg _) hNr_posR.le
          have hdiv1 : (lCard : ℝ) / (N_r : ℝ) ≤ 1 := (div_le_one hNr_posR).mpr (by exact_mod_cast hl_le)
          calc ∑ u ∈ period r, |cPref u| ≤ ∑ _u ∈ period r, (2 : ℝ) := Finset.sum_le_sum fun u hu => by
                dsimp only [cPref]; rw [dite_eq_left hu]
                split_ifs <;> (rw [abs_le]; constructor <;> linarith only [hdiv0, hdiv1])
            _ = 2 * (N_r : ℝ) := by simp; ring
            _ ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by
                have hNr_le : (N_r : ℝ) ≤ 6 * (q : ℝ) ^ (1000 : ℕ) := by exact_mod_cast (hper_props r).2.1
                linarith only [hNr_le]
        have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
          have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hq1r])
            _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
        have h48 : (48 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (48 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
        calc l2Norm _ ≤ (12 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) :=
              (l2Norm_lincomb_Z_le hq1 data eGrp cPref).trans (mul_le_mul_of_nonneg_right hsum_c (by positivity))
          _ ≤ 48 * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hrtq (by positivity : 0 ≤ 48 * (q : ℝ) ^ (101000 : ℕ))
              have heq' : (12 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ)) =
                  48 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by
                calc (12 * (q : ℝ) ^ (1000 : ℕ)) * (4 * (q : ℝ) ^ (100000 : ℕ) * Real.sqrt (q : ℝ))
                    = 48 * ((q : ℝ) ^ (1000 : ℕ) * (q : ℝ) ^ (100000 : ℕ)) * Real.sqrt (q : ℝ) := by
                      generalize (q : ℝ) ^ (1000 : ℕ) = Q1; generalize (q : ℝ) ^ (100000 : ℕ) = Q2; ring
                  _ = 48 * (q : ℝ) ^ (101000 : ℕ) * Real.sqrt (q : ℝ) := by rw [← pow_add]
              linarith only [hmul, heq']
          _ ≤ (q : ℝ) * (q : ℝ) ^ (101000 : ℕ) * (q : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h48 (by positivity)) hq_pos.le
          _ = (q : ℝ) ^ (101002 : ℕ) := by rw [← pow_succ', ← pow_succ]
          _ ≤ (q : ℝ) ^ (200000 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
  · -- (c) `∑ u, |α u| ≤ 4`:
    have h1 : ∑ u : Fin N, |if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0| ≤ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (period r)) fun u _ hu => by simp [hu]]
      have hrew : ∑ u ∈ period r, |if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0| =
          (N_r : ℝ) * |(lCard : ℝ) / (N_r : ℝ) - θ| := by
        calc ∑ u ∈ period r, |if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0|
            = ∑ _u ∈ period r, |(lCard : ℝ) / (N_r : ℝ) - θ| := Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu]
          _ = (N_r : ℝ) * |(lCard : ℝ) / (N_r : ℝ) - θ| := by simp [N_r]
      rw [hrew]
      have hrew2 : (N_r : ℝ) * |(lCard : ℝ) / (N_r : ℝ) - θ| = |(lCard : ℝ) - (N_r : ℝ) * θ| := by
        calc (N_r : ℝ) * |(lCard : ℝ) / (N_r : ℝ) - θ|
            = |(N_r : ℝ)| * |(lCard : ℝ) / (N_r : ℝ) - θ| := by rw [abs_of_pos hNr_posR]
          _ = |(N_r : ℝ) * ((lCard : ℝ) / (N_r : ℝ) - θ)| := (abs_mul _ _).symm
          _ = |(lCard : ℝ) - (N_r : ℝ) * θ| := by congr 1; rw [mul_sub, mul_div_cancel₀ _ hNr_posR.ne']
      rw [hrew2]; exact hcnt
    have h2 : ∑ u : Fin N, |(1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t| ≤ 1 := by
      have hrp0 : 0 ≤ (r.1 : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp_pos.le
      have hrp1 : ((r.1 + 1 : ℕ) : ℝ) * p ≤ 1 := by
        have hrM : ((r.1 + 1 : ℕ) : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast r.2
        nlinarith only [hrM, hp_pos, hp_inv]
      have hterm : ∀ u : Fin N, |(1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t| ≤
          (q : ℝ) ^ (-90000 : ℤ) * p := fun u => by
        have hsL := hqTilde_slope u ((r.1 : ℝ) * p) t hrp0 htr0 ht1
        have hsR := hqTilde_slope u t (((r.1 + 1 : ℕ) : ℝ) * p) ht0 (by push_cast; exact htr1) hrp1
        have hrew : (1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t =
            θ * (qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t - ((((r.1 + 1 : ℕ) : ℝ) * p) - t)) -
            (1 - θ) * (qTilde u t - qTilde u ((r.1 : ℝ) * p) - (t - (r.1 : ℝ) * p)) := by
          rw [ht_eq_θ]; push_cast; ring
        rw [hrew]
        have htri := abs_sub
          (θ * (qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t - ((((r.1 + 1 : ℕ) : ℝ) * p) - t)))
          ((1 - θ) * (qTilde u t - qTilde u ((r.1 : ℝ) * p) - (t - (r.1 : ℝ) * p)))
        rw [abs_mul, abs_of_nonneg hθ0, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1)] at htri
        have hdL : t - (r.1 : ℝ) * p ≤ p := by linarith only [htr1]
        have hdR : (((r.1 + 1 : ℕ) : ℝ) * p) - t ≤ p := by push_cast; linarith only [htr0]
        have hL1 := mul_le_mul_of_nonneg_left (hsL.trans (mul_le_mul_of_nonneg_left hdL (by positivity))) (by linarith only [hθ1] : 0 ≤ 1 - θ)
        have hR1 := mul_le_mul_of_nonneg_left (hsR.trans (mul_le_mul_of_nonneg_left hdR (by positivity))) hθ0
        linarith only [htri, hL1, hR1]
      calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, ((q : ℝ) ^ (-90000 : ℤ) * p) := Finset.sum_le_sum fun u _ => hterm u
        _ = ((N : ℝ) * p) * (q : ℝ) ^ (-90000 : ℤ) := by simp; ring
        _ ≤ (4 * (q : ℝ) ^ (1000 : ℕ)) * (q : ℝ) ^ (-90000 : ℤ) := mul_le_mul_of_nonneg_right hNp_hi (by positivity)
        _ = 4 * (q : ℝ) ^ (-89000 : ℤ) := by
            rw [mul_assoc, ← zpow_natCast (q : ℝ) 1000, ← zpow_add₀ hq_pos.ne']; congr 2
        _ ≤ 4 * (q : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
        _ ≤ 1 := by
            rw [zpow_neg_one]
            have h4q : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4q; linarith only [hinv]
    calc ∑ u : Fin N, |α u| ≤ ∑ u : Fin N, (|if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0| +
            |(1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t|) :=
          Finset.sum_le_sum fun u _ => abs_add_le _ _
      _ = (∑ u : Fin N, |if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0|) +
          ∑ u : Fin N, |(1 - θ) * qTilde u ((r.1 : ℝ) * p) + θ * qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) - qTilde u t| :=
        Finset.sum_add_distrib
      _ ≤ 4 := by linarith only [h1, h2]
  · -- (d) Exact agreement on block `i` via `eq_interior` + `hcut_prefix`!
    intro a ha
    let cumMinus : ℝ := ∑ r' : Fin r.1, ∑ u ∈ period ⟨r'.1, by omega⟩, data.Z a (eGrp u)
    let S0 : ℝ := ∑ u ∈ period r, data.Z a (eGrp u)
    let cumPlus : ℝ := cumMinus + S0
    let FMinus : ℝ := ∑ u : Fin N, qTilde u ((r.1 : ℝ) * p) * data.Z a (eGrp u)
    let FPlus : ℝ := ∑ u : Fin N, qTilde u (((r.1 + 1 : ℕ) : ℝ) * p) * data.Z a (eGrp u)
    let Ft : ℝ := ∑ u : Fin N, qTilde u t * data.Z a (eGrp u)
    let prefixL : ℝ := ∑ j : Fin lCard, data.Z a (eGrp (ePer r (perOrd r (Fin.castLE hl_le j))))
    have hcum_eq_eta : ∑ u : Fin N, (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) = cumMinus + prefixL := by
      rw [← hper_sum_full (fun u => (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u))]
      have hsplit_per : ∑ r' : Fin M_per, ∑ u ∈ period r', (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) =
          (∑ r' : Fin r.1, ∑ u ∈ period ⟨r'.1, by omega⟩, data.Z a (eGrp u)) +
          (∑ u ∈ period r, (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u)) := by
        have hfilt : ∑ r' : Fin M_per, ∑ u ∈ period r', (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) =
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin M_per => r'.1 ≤ r.1),
              ∑ u ∈ period r', (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r' : Fin M_per => r'.1 ≤ r.1)) fun r' _ hr' => Finset.sum_eq_zero fun u hu => by
            have hgt : r.1 < r'.1 := by
              by_contra hle; exact hr' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', by omega⟩)
            have hm1 := (hmark_in_per r' u hu).1
            have hr_le : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hgt
            have hnot : ¬(G (idx u) ≤ t) := by nlinarith only [hm1, hr_le, htr1, hp_pos]
            simp [hnot]]
        rw [hfilt]
        have hle_eq : Finset.univ.filter (fun r' : Fin M_per => r'.1 ≤ r.1) =
            insert r (Finset.univ.filter (fun r' : Fin M_per => r'.1 < r.1)) := by
          ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle; rcases eq_or_lt_of_le hle with heq | hlt
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr hlt
          · rintro (rfl | hlt); exact le_rfl; exact hlt.le
        rw [hle_eq, Finset.sum_insert (by simp), add_comm]
        congr 1
        refine (Finset.sum_bij (fun (r' : Fin r.1) _ => (⟨r'.1, by omega⟩ : Fin M_per))
          (fun r' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r'.2⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun r' hr' => ⟨⟨r'.1, (Finset.mem_filter.mp hr').2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun r' _ => Finset.sum_congr rfl fun u hu => by
            have hm2 := (hmark_in_per ⟨r'.1, by omega⟩ u hu).2
            have hr_le : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast r'.2
            have hle : G (idx u) ≤ t := by nlinarith only [hm2, hr_le, htr0, hp_pos]
            rw [ite_eq_left hle, one_mul])).symm
      rw [hsplit_per]; congr 1
      have hbij_r : ∑ u ∈ period r, (if G (idx u) ≤ t then (1 : ℝ) else 0) * data.Z a (eGrp u) =
          ∑ j : Fin N_r, (if τ j ≤ θ then (1 : ℝ) else 0) * data.Z a (eGrp (ePer r (perOrd r j))) :=
        (Finset.sum_bij (fun (j : Fin N_r) _ => ePer r (perOrd r j))
          (fun j _ => Finset.orderEmbOfFin_mem (period r) rfl (perOrd r j))
          (fun _ _ _ _ h => (perOrd r).injective ((ePer r).injective h))
          (fun u hu => ⟨(perOrd r).symm (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩), Finset.mem_univ _, by
            dsimp only [ePer]; rw [Equiv.apply_symm_apply]
            change (((period r).orderIsoOfFin rfl) (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
            rw [OrderIso.apply_symm_apply]⟩)
          (fun j _ => by
            have hiff : G (idx (ePer r (perOrd r j))) ≤ t ↔ τ j ≤ θ := by
              dsimp only [τ, θ]; rw [div_le_div_iff_of_pos_right hp_pos]; constructor <;> intro h <;> linarith
            by_cases h : τ j ≤ θ
            · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h])).symm
      rw [hbij_r]
      rw [← Finset.sum_subset (Finset.subset_univ S_lt) fun j _ hj => by
        have : ¬(τ j ≤ θ) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [this]]
      have h1 : ∑ j ∈ S_lt, (if τ j ≤ θ then (1 : ℝ) else 0) * data.Z a (eGrp (ePer r (perOrd r j))) =
          ∑ j ∈ S_lt, data.Z a (eGrp (ePer r (perOrd r j))) :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_filter.mp hj).2, one_mul]
      rw [h1, hS_lt_eq]
      exact (Finset.sum_bij (fun (j : Fin lCard) _ => Fin.castLE hl_le j)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    have hAMinus : cumMinus - FMinus = cutErr r.castSucc a := hcut_prefix r.castSucc a ha
    have hAPlus : cumPlus - FPlus = cutErr r.succ a := by
      have hcp_eq : cumPlus = ∑ r' : Fin (r.1 + 1), ∑ u ∈ period ⟨r'.1, by omega⟩, data.Z a (eGrp u) := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hcp_eq]; exact hcut_prefix r.succ a ha
    have hint := eq_interior cumMinus cumPlus FMinus FPlus Ft prefixL S0 θ lCard N_r (by dsimp only [cumPlus]; ring)
    dsimp only at hint
    rw [hAMinus, hAPlus] at hint
    have heta_eq : ∑ u : Fin N, ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u) =
        (cumMinus + prefixL) - Ft := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hcum_eq_eta]; rfl
    have hsum3 : (∑ c : Fin 3, term c a) = (1 - θ) * cutErr r.castSucc a + θ * cutErr r.succ a + prefZ a := by
      rw [Fin.sum_univ_three]; dsimp only [term]; simp
    have hα_eq : ∑ u : Fin N, α u * data.Z a (eGrp u) =
        ((lCard : ℝ) / (N_r : ℝ) - θ) * S0 + ((1 - θ) * FMinus + θ * FPlus - Ft) := by
      dsimp only [α]; simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset (Finset.subset_univ (period r)) fun u _ hu => by simp [hu]]
        calc ∑ u ∈ period r, (if u ∈ period r then (lCard : ℝ) / (N_r : ℝ) - θ else 0) * data.Z a (eGrp u)
            = ∑ u ∈ period r, ((lCard : ℝ) / (N_r : ℝ) - θ) * data.Z a (eGrp u) :=
              Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu]
          _ = ((lCard : ℝ) / (N_r : ℝ) - θ) * S0 := (Finset.mul_sum ..).symm
      · dsimp only [FMinus, FPlus, Ft]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
    rw [heta_eq, hint, hsum3, hα_eq]; dsimp only [prefZ, prefixL, S0]; simp only [smul_eq_mul]; ring
  · -- (e) Good representatives in `Hhat i.1` modulo `Hhat (i.1 + 1)` for `term 0, term 1, term 2`!
    intro c μ hμ
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    have hLH : Hhat (i.1 + 1) ≤ Hhat i.1 :=
      augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
    by_cases hc0 : c = 0
    · subst hc0; dsimp only [term, node]; simp only [↓reduceIte, Fin.isValue, zero_ne_one]
      obtain ⟨w0, z0, hmem0, hblk0, hsem0, hpair0⟩ := (hcut_props r.castSucc).2.2 hμ
      refine ⟨(1 - θ) • w0, (1 - θ) • z0, ?_, fun a ha => by simp [hblk0 a ha], ?_, ?_⟩
      · rw [augJoin_smul]; exact (Hhat i.1).smul_mem _ hmem0
      · rw [augJoin_smul, (extSeminorm_props Ehat).2.2.2.1, abs_of_nonneg (by linarith only [hθ1])]
        calc (1 - θ) * extSeminorm Ehat (augJoin w0 z0) ≤ 1 * (q : ℝ) ^ (400000 : ℕ) :=
              mul_le_mul (by linarith only [hθ0]) hsem0 ((extSeminorm_props Ehat).1 _) zero_le_one
          _ = (q : ℝ) ^ (400000 : ℕ) := one_mul _
          _ ≤ (q : ℝ) ^ (400010 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
      · rw [augJoin_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith only [hθ1])]
        have hcost_nn := costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s_L) hμ
        have hcoef : (10 : ℝ) ^ (54 : ℕ) * A_star ≤ (10 : ℝ) ^ (55 : ℕ) * A_star := by nlinarith only [hA1]
        calc (1 - θ) * |dotProduct (lawMean μ - lawMean (nodeLaw s_L)) (Ehat.V.mulVec (augJoin w0 z0))|
            ≤ 1 * (((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_L) μ) :=
              mul_le_mul (by linarith only [hθ0]) hpair0 (abs_nonneg _) zero_le_one
          _ = ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_L) μ := one_mul _
          _ ≤ ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_L) μ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hcost_nn
    · by_cases hc1 : c = 1
      · subst hc1; dsimp only [term, node]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        obtain ⟨w1, z1, hmem1, hblk1, hsem1, hpair1⟩ := (hcut_props r.succ).2.2 hμ
        refine ⟨θ • w1, θ • z1, ?_, fun a ha => by simp [hblk1 a ha], ?_, ?_⟩
        · rw [augJoin_smul]; exact (Hhat i.1).smul_mem _ hmem1
        · rw [augJoin_smul, (extSeminorm_props Ehat).2.2.2.1, abs_of_nonneg hθ0]
          calc θ * extSeminorm Ehat (augJoin w1 z1) ≤ 1 * (q : ℝ) ^ (400000 : ℕ) :=
                mul_le_mul hθ1 hsem1 ((extSeminorm_props Ehat).1 _) zero_le_one
            _ = (q : ℝ) ^ (400000 : ℕ) := one_mul _
            _ ≤ (q : ℝ) ^ (400010 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        · rw [augJoin_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hθ0]
          have hcost_nn := costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s_R) hμ
          have hcoef : (10 : ℝ) ^ (54 : ℕ) * A_star ≤ (10 : ℝ) ^ (55 : ℕ) * A_star := by nlinarith only [hA1]
          calc θ * |dotProduct (lawMean μ - lawMean (nodeLaw s_R)) (Ehat.V.mulVec (augJoin w1 z1))|
              ≤ 1 * (((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_R) μ) :=
                mul_le_mul hθ1 hpair1 (abs_nonneg _) zero_le_one
            _ = ((10 : ℝ) ^ (54 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_R) μ := one_mul _
            _ ≤ ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) * costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw s_R) μ :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hcost_nn
      · dsimp only [term, node]; simp only [ite_eq_right hc1, ite_eq_right hc0]
        obtain ⟨e_k, heH, heK, heΛ, hePair⟩ := (hper_props r).2.2 ⟨lCard, Nat.lt_succ_of_le hl_le⟩ hμ
        refine ⟨augLeft e_k, augRight e_k, by rwa [augJoin_augLeft_augRight], ?_,
          by rw [augJoin_augLeft_augRight]; exact heΛ.trans (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)),
          by rw [augJoin_augLeft_augRight]
             have hcost_nn := costCb_nonneg hd Ehat hb0 hLH (hnodeLaw s_L) hμ
             have hcoef : (10 : ℝ) ^ (54 : ℕ) * A_star ≤ (10 : ℝ) ^ (55 : ℕ) * A_star := by nlinarith only [hA1]
             exact hePair.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (Real.sqrt_nonneg _)) hcost_nn)⟩
        intro a ha
        have hdiff0 := heK.2 a (by rw [ha]; omega)
        have hsum_per : ∑ j : Fin N_r, data.Z a (eGrp (ePer r j)) = ∑ u ∈ period r, data.Z a (eGrp u) :=
          Finset.sum_bij (fun (j : Fin N_r) _ => ePer r j)
            (fun j _ => Finset.orderEmbOfFin_mem (period r) rfl j)
            (fun _ _ _ _ h => (ePer r).injective h)
            (fun u hu => ⟨((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩, Finset.mem_univ _, by
              change (((period r).orderIsoOfFin rfl) (((period r).orderIsoOfFin rfl).symm ⟨u, hu⟩) : Fin N) = u
              rw [OrderIso.apply_symm_apply]⟩)
            (fun _ _ => rfl)
        have haug_sub : augRight (e_k - ((∑ j : Fin lCard, augJoin (v (eGrp (ePer r (perOrd r (Fin.castLE hl_le j)))) -
              S (coord (v (eGrp (ePer r (perOrd r (Fin.castLE hl_le j))))))) (fun a' => data.Z a' (eGrp (ePer r (perOrd r (Fin.castLE hl_le j)))))) -
            ((lCard : ℝ) / (N_r : ℝ)) • ∑ j : Fin N_r, augJoin (v (eGrp (ePer r j)) -
              S (coord (v (eGrp (ePer r j))))) (fun a' => data.Z a' (eGrp (ePer r j))))) a =
            augRight e_k a - prefZ a := by
          simp only [augRight, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prefZ]
          have hvR : ∀ l : Fin nList, (augJoin (v l - S (coord (v l))) (fun a' => data.Z a' l)) (Fin.natAdd m a) = data.Z a l := fun l => by
            have h := congrFun (augRight_augJoin (v l - S (coord (v l))) (fun a' => data.Z a' l)) a
            simpa only [augRight] using h
          simp_rw [hvR, hsum_per]
        linarith

/-- Multi-period (`1 ≤ priorPerExp q (data.nPre i)`) positive-rank group realization (`0 < data.r i`),
returning a complete `GroupWitness`! -/
private theorem prior_group_realize_pos_multi {d m q nList K : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ x, extStarNorm E (S x) ≤ Real.sqrt (q : ℝ) * l2Norm x)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m) (hri_pos : 0 < data.r i)
    (hper_pos : 1 ≤ priorPerExp q (data.nPre i))
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    (B_prev : Finset ℝ)
    (hB_sparse : ∀ a b : ℝ, b - a ≤ 1 / (data.nPre i : ℝ) →
      (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ 4 * q + 1)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1) (haRow1 : ∀ u, aRow 1 u = 1)
    (zNew : ℕ+ → Fin (data.grpCard i) → ℝ) (hzNew : ∀ l u, |zNew l u| ≤ 1)
    (γNew : ℕ+ → ℝ → ℝ) (mNew cNew : ℕ+ → ℝ)
    (hγ0 : ∀ l, γNew l 0 = 0) (hγ1 : ∀ l, γNew l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => zNew l u ≠ 0)).card : ℝ) ≤ mNew l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ cNew l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew l y - γNew l x| ≤ cNew l * (y - x) * min 1 ((mNew l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ))
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_eq : ∀ u t, 0 ≤ t → t ≤ 1 → qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t)
    (hqTilde_slope : ∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x))
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (hnodeLaw : ∀ s, IsProbVec (nodeLaw s))
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star) :
    Nonempty (GroupWitness E Ksub b S v coord data (prior_large_q_facts hq).1 i eGrp G B_prev aRow qTilde nodeLaw A_star) := by
  classical
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hd_pos _).trans_le hb_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  let N := data.grpCard i
  let M_per := 2 ^ priorPerExp q (data.nPre i)
  let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q (data.nPre i) : ℤ))
  let j_mesh := priorMeshExp q (data.nPre i)
  let cutMid : ℕ → ℝ := fun k => if k = 0 then 0 else if k ≤ M_per then ((k : ℝ) - 1 / 2) * p else 1
  have hM_ge2 : 2 ≤ M_per := by
    dsimp only [M_per]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ priorPerExp q (data.nPre i) := Nat.pow_le_pow_right Nat.zero_lt_two hper_pos
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_inv : (M_per : ℝ) * p = 1 := by
    have hM_eq : (M_per : ℝ) = (2 : ℝ) ^ (priorPerExp q (data.nPre i)) := by dsimp only [M_per]; norm_cast
    have hp_eq : p = ((2 : ℝ) ^ (priorPerExp q (data.nPre i)))⁻¹ := by dsimp only [p]; rw [zpow_neg, zpow_natCast]
    rw [hM_eq, hp_eq]
    exact mul_inv_cancel₀ (by positivity)
  have hper_b : (q : ℝ) ^ (1000 : ℕ) < (data.nPre i : ℝ) ∧
      (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) ≤ p ∧ p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) / (data.nPre i : ℝ) := by
    rcases priorPerExp_bounds hq1 (data.nPre_pos i) with ⟨h0, _, _⟩ | h2
    · omega
    · exact h2
  have hnp_lo : (q : ℝ) ^ (1000 : ℕ) ≤ (data.nPre i : ℝ) * p := by
    have := (div_le_iff₀ hn_pos).mp hper_b.2.1; linarith
  have hnp_hi : (data.nPre i : ℝ) * p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) := by
    have := (le_div_iff₀ hn_pos).mp hper_b.2.2; linarith
  have hNp_hi : (N : ℝ) * p ≤ 4 * (q : ℝ) ^ (1000 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (data.nPre_card_bounds i).2 hp_pos.le; linarith
  -- Step 1: Preliminary partition & Gram lower bound via Helper 4B-1!
  obtain ⟨t_prelim, hdisj, hpref, hfull, hcards, hgram_Δ, hraw_ls⟩ :=
    prior_multi_piece_partition_and_gram hq data hk_le i hri_pos hper_pos eGrp heGrp
      aRow haRow haRow1 zNew hzNew γNew mNew cNew hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le qTilde hqTilde_eq hqTilde_slope
  let piece : Fin (M_per + 1) → Finset (Fin N) := fun k =>
    Finset.univ.filter fun u : Fin N => cutMid k.1 < t_prelim u ∧ t_prelim u ≤ cutMid (k.1 + 1)
  -- Step 2: Cut repair, rounding, period formation, and period ordering via Helper 4B-2!
  obtain ⟨leftHalf, cutErr, perOrd, hlh_sub, hlh0, hlhM, ⟨hcut0, hcutM⟩, hcut_props, hper_props⟩ :=
    prior_multi_cut_round_and_order hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm v hvH hv_norm coord hS_mod
      data hk_le i hri_pos hper_pos eGrp heGrp qTilde nodeLaw hnodeLaw hIH hA1 hA_ge t_prelim hdisj hcards hgram_Δ
  let period : Fin M_per → Finset (Fin N) := fun r =>
    (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
  let ePer : (r : Fin M_per) → Fin (period r).card ↪o Fin N := fun r => (period r).orderEmbOfFin rfl
  -- Check that `period` is a disjoint partition of `Finset.univ : Finset (Fin N)`!
  have hper_disj : ∀ r₁ r₂ : Fin M_per, r₁ ≠ r₂ → Disjoint (period r₁) (period r₂) := fun r₁ r₂ hne => by
    dsimp only [period]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · have hne' : r₁.castSucc ≠ r₂.castSucc := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      exact ((hdisj _ _ hne').mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset
    · by_cases heq : r₁.castSucc = r₂.succ
      · rw [heq]; exact Finset.sdiff_disjoint
      · exact ((hdisj _ _ heq).mono_left Finset.sdiff_subset).mono_right (hlh_sub _)
    · by_cases heq : r₁.succ = r₂.castSucc
      · rw [heq]; exact Finset.disjoint_sdiff
      · exact ((hdisj _ _ heq).mono_left (hlh_sub _)).mono_right Finset.sdiff_subset
    · have hne' : r₁.succ ≠ r₂.succ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      exact ((hdisj _ _ hne').mono_left (hlh_sub _)).mono_right (hlh_sub _)
  have hper_sum_full : ∀ (f : Fin N → ℝ), ∑ r : Fin M_per, ∑ u ∈ period r, f u = ∑ u : Fin N, f u := fun f => by
    have h1 := periods_prefix_eq_pieces_union_leftHalf hM_ge2 piece hdisj leftHalf hlh_sub hlh0 hlhM f M_per le_rfl
    have hnot : ¬(M_per < M_per) := lt_irrefl _
    rw [dite_eq_right hnot] at h1
    have hL : ∑ r : Fin M_per, ∑ u ∈ period ⟨r.1, r.2⟩, f u = ∑ r : Fin M_per, ∑ u ∈ period r, f u :=
      Finset.sum_congr rfl fun r _ => rfl
    have hR : (∑ k : Fin M_per, ∑ u ∈ piece ⟨k.1, by omega⟩, f u) + ∑ u ∈ piece (Fin.last M_per), f u =
        ∑ k : Fin (M_per + 1), ∑ u ∈ piece k, f u := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [← hL, h1, hR, hfull f]
  have hper_cover : ∀ u : Fin N, ∃ r : Fin M_per, u ∈ period r := fun u => by
    by_contra hnone; push Not at hnone
    have h1 := hper_sum_full (fun u' => if u' = u then (1 : ℝ) else 0)
    have hL0 : ∑ r : Fin M_per, ∑ u' ∈ period r, (if u' = u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u' hu' => by
        have hne : u' ≠ u := fun h => hnone r (h ▸ hu')
        simp [hne]
    rw [hL0, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u)] at h1
    norm_num at h1
  choose perOf hperOf using hper_cover
  -- For each `u : Fin N`, its ordered rank inside `period (perOf u)` is `posOf u := (perOrd r).symm ((orderIso).symm u)`!
  let posOf : (u : Fin N) → Fin (period (perOf u)).card := fun u =>
    (perOrd (perOf u)).symm (((period (perOf u)).orderIsoOfFin rfl).symm ⟨u, hperOf u⟩)
  have hperOf_eq : ∀ (r : Fin M_per) (u : Fin N), u ∈ period r → perOf u = r := fun r u hu => by
    by_contra hne
    exact Finset.disjoint_left.mp (hper_disj (perOf u) r hne) (hperOf u) hu
  have hpos_bij : ∀ (r : Fin M_per) (j : Fin (period r).card),
      let u := ePer r (perOrd r j)
      perOf u = r ∧ (posOf u).1 = j.1 := fun r j => by
    intro u
    have hu_mem : u ∈ period r := Finset.orderEmbOfFin_mem (period r) rfl (perOrd r j)
    have hr : perOf u = r := hperOf_eq r u hu_mem
    refine ⟨hr, ?_⟩
    dsimp only [posOf]
    have hpos_eq : ∀ (r' : Fin M_per) (_ : r' = r) (hmem : u ∈ period r'),
        ((perOrd r').symm (((period r').orderIsoOfFin rfl).symm ⟨u, hmem⟩)).1 = j.1 := by
      rintro r' rfl hmem
      have hsym : ((period r').orderIsoOfFin rfl).symm ⟨u, hmem⟩ = perOrd r' j :=
        ((period r').orderIsoOfFin rfl).symm_apply_apply (perOrd r' j)
      rw [hsym, Equiv.symm_apply_apply]
    exact hpos_eq (perOf u) hr (hperOf u)
  -- Step 3: ONE SINGLE uniform call to `snap_marks_avoiding_B` across ALL `N` columns!
  let δ_sep : ℝ := (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)
  let w : ℝ := 1 / (200 * (data.nPre i : ℝ))
  have hδ_pos : 0 < δ_sep := by dsimp only [δ_sep]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hw_le_per : ∀ r : Fin M_per, w ≤ p / (10 * ((period r).card : ℝ)) := fun r => by
    have hcard_le : ((period r).card : ℝ) ≤ 6 * (q : ℝ) ^ (1000 : ℕ) := by exact_mod_cast (hper_props r).2.1
    have hcard_pos : (0 : ℝ) < ((period r).card : ℝ) := by exact_mod_cast (hper_props r).1
    have h1 : 10 * ((period r).card : ℝ) ≤ 200 * ((data.nPre i : ℝ) * p) := by linarith
    dsimp only [w]
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (mul_pos (by norm_num) hcard_pos)]
    linarith only [h1]
  have h2w_le : 2 * w + 2 * δ_sep ≤ 1 / (data.nPre i : ℝ) := by
    have hq_inv : (q : ℝ) ^ (-6000 : ℤ) ≤ 1 / 4 := by
      have h1 : (q : ℝ) ^ (-6000 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h1
      have h4 : (4 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      exact h1.trans ((inv_anti₀ (by norm_num) h4).trans_eq (by norm_num))
    have hδ_le : δ_sep ≤ (1 / 4 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hq_inv hn_pos.le
    dsimp only [w]
    have hsum : 2 * (1 / (200 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) ≤ 1 / (data.nPre i : ℝ) := by
      rw [show 2 * (1 / (200 * (data.nPre i : ℝ))) + 2 * ((1 / 4 : ℝ) / (data.nPre i : ℝ)) =
          (1 / 100 + 1 / 2 : ℝ) / (data.nPre i : ℝ) by field_simp [hn_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith
  have hroom_w : 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep) ≤ 2 * w := by
    have hcoef : 2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4 ≤ (q : ℝ) ^ (2 : ℕ) := by
      have h1 : (((4 * q + 1 + 1 : ℕ) : ℝ)) = 4 * (q : ℝ) + 2 := by push_cast; ring
      rw [h1]
      have h100 : (100 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      nlinarith only [h100]
    have hsmall : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) ≤ 2 / 200 := by
      have h1 : (q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ) = (q : ℝ) ^ (-5998 : ℤ) := by
        rw [← zpow_natCast (q : ℝ) 2, ← zpow_add₀ hq_pos.ne']; congr 1
      rw [h1]
      have h2 : (q : ℝ) ^ (-5998 : ℤ) ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      rw [zpow_neg_one] at h2
      have hbig : (200 : ℝ) ≤ (q : ℝ) := (le_ten_pow_1000 (by norm_num : (200 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ))).trans hq10
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 200) hbig
      linarith
    calc 2 * δ_sep + (((4 * q + 1 + 1 : ℕ) : ℝ)) * (4 * δ_sep)
        = (2 + (((4 * q + 1 + 1 : ℕ) : ℝ)) * 4) * δ_sep := by ring
      _ ≤ (q : ℝ) ^ (2 : ℕ) * δ_sep := mul_le_mul_of_nonneg_right hcoef hδ_pos.le
      _ = ((q : ℝ) ^ (2 : ℕ) * (q : ℝ) ^ (-6000 : ℤ)) / (data.nPre i : ℝ) := by dsimp only [δ_sep]; ring
      _ ≤ (2 / 200 : ℝ) / (data.nPre i : ℝ) := div_le_div_of_nonneg_right hsmall hn_pos.le
      _ = 2 * w := by dsimp only [w]; field_simp [hn_pos.ne']
  let cTgt : Fin N → ℝ := fun u =>
    ((perOf u).1 : ℝ) * p + (((posOf u).1 : ℝ) + 1 / 2) / ((period (perOf u)).card : ℝ) * p
  have hcTgt_per_bounds : ∀ u : Fin N,
      ((perOf u).1 : ℝ) * p + 5 * w ≤ cTgt u ∧ cTgt u ≤ (((perOf u).1 : ℝ) + 1) * p - 5 * w := fun u => by
    have hN_pos : (0 : ℝ) < ((period (perOf u)).card : ℝ) := by exact_mod_cast (hper_props (perOf u)).1
    have hj_nn : (0 : ℝ) ≤ ((posOf u).1 : ℝ) := Nat.cast_nonneg _
    have hj_lt : ((posOf u).1 : ℝ) + 1 ≤ ((period (perOf u)).card : ℝ) := by exact_mod_cast (posOf u).2
    have h5w : 5 * w ≤ p / (2 * ((period (perOf u)).card : ℝ)) := by
      have h1 := hw_le_per (perOf u)
      have hrew : p / (2 * ((period (perOf u)).card : ℝ)) = 5 * (p / (10 * ((period (perOf u)).card : ℝ))) := by ring
      linarith
    dsimp only [cTgt]
    constructor
    · have h1 : p / (2 * ((period (perOf u)).card : ℝ)) ≤ (((posOf u).1 : ℝ) + 1 / 2) / ((period (perOf u)).card : ℝ) * p := by
        rw [show p / (2 * ((period (perOf u)).card : ℝ)) = ((1 / 2 : ℝ) / ((period (perOf u)).card : ℝ)) * p by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hN_pos.le) hp_pos.le
      linarith
    · have h1 : (((posOf u).1 : ℝ) + 1 / 2) / ((period (perOf u)).card : ℝ) * p ≤ p - p / (2 * ((period (perOf u)).card : ℝ)) := by
        rw [show p - p / (2 * ((period (perOf u)).card : ℝ)) =
            ((((period (perOf u)).card : ℝ) - 1 / 2) / ((period (perOf u)).card : ℝ)) * p by
              rw [sub_div, div_self hN_pos.ne', sub_mul, one_mul]; ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hN_pos.le) hp_pos.le
      linarith
  have hcTgt_in : ∀ u : Fin N, w ≤ cTgt u ∧ cTgt u ≤ 1 - w := fun u => by
    have hb := hcTgt_per_bounds u
    have hr0 : (0 : ℝ) ≤ ((perOf u).1 : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp_pos.le
    have hr1 : (((perOf u).1 : ℝ) + 1) * p ≤ 1 := by
      have : ((perOf u).1 : ℝ) + 1 ≤ (M_per : ℝ) := by exact_mod_cast (perOf u).2
      nlinarith [hp_inv]
    exact ⟨by linarith, by linarith⟩
  have hcTgt_disj : ∀ u₁ u₂ : Fin N, u₁ ≠ u₂ → 2 * w ≤ |cTgt u₁ - cTgt u₂| := fun u₁ u₂ hne => by
    by_cases hsame : perOf u₁ = perOf u₂
    · have hpos_ne : (posOf u₁).1 ≠ (posOf u₂).1 := by
        intro heq
        apply hne
        have h1 : ePer (perOf u₁) (perOrd (perOf u₁) (posOf u₁)) = u₁ := by
          dsimp only [posOf, ePer]
          rw [Equiv.apply_symm_apply]
          change (((period (perOf u₁)).orderIsoOfFin rfl) (((period (perOf u₁)).orderIsoOfFin rfl).symm ⟨u₁, hperOf u₁⟩) : Fin N) = u₁
          rw [OrderIso.apply_symm_apply]
        have h2 : ePer (perOf u₂) (perOrd (perOf u₂) (posOf u₂)) = u₂ := by
          dsimp only [posOf, ePer]
          rw [Equiv.apply_symm_apply]
          change (((period (perOf u₂)).orderIsoOfFin rfl) (((period (perOf u₂)).orderIsoOfFin rfl).symm ⟨u₂, hperOf u₂⟩) : Fin N) = u₂
          rw [OrderIso.apply_symm_apply]
        rw [← h1, ← h2]
        have hfun : ∀ (r₁ r₂ : Fin M_per) (p1 : Fin (period r₁).card) (p2 : Fin (period r₂).card),
            r₁ = r₂ → p1.1 = p2.1 → ePer r₁ (perOrd r₁ p1) = ePer r₂ (perOrd r₂ p2) := by
          rintro r₁ _ p1 p2 rfl hpeq; rw [Fin.ext hpeq]
        exact hfun _ _ _ _ hsame heq
      have hN_pos : (0 : ℝ) < ((period (perOf u₁)).card : ℝ) := by exact_mod_cast (hper_props (perOf u₁)).1
      have hdiff : p / ((period (perOf u₁)).card : ℝ) ≤ |cTgt u₁ - cTgt u₂| := by
        dsimp only [cTgt]
        have hr_val_eq : (perOf u₁).1 = (perOf u₂).1 := congrArg Fin.val hsame
        have hcard_eq : (period (perOf u₁)).card = (period (perOf u₂)).card := by rw [hsame]
        have hN_pos' : (0 : ℝ) < ((period (perOf u₂)).card : ℝ) := by rwa [← hcard_eq]
        have hsub : (((perOf u₁).1 : ℝ) * p + (((posOf u₁).1 : ℝ) + 1 / 2) / ((period (perOf u₁)).card : ℝ) * p) -
            (((perOf u₂).1 : ℝ) * p + (((posOf u₂).1 : ℝ) + 1 / 2) / ((period (perOf u₂)).card : ℝ) * p) =
            (((posOf u₁).1 : ℝ) - ((posOf u₂).1 : ℝ)) * (p / ((period (perOf u₂)).card : ℝ)) := by
          generalize ((posOf u₁).1 : ℝ) = x1
          rw [hr_val_eq, hcard_eq]; ring
        have hdiv_eq : p / ((period (perOf u₁)).card : ℝ) = p / ((period (perOf u₂)).card : ℝ) := by rw [hcard_eq]
        rw [hsub, hdiv_eq, abs_mul, abs_of_pos (div_pos hp_pos hN_pos')]
        have hge1 : (1 : ℝ) ≤ |((posOf u₁).1 : ℝ) - ((posOf u₂).1 : ℝ)| := by
          rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
          · have : ((posOf u₁).1 : ℝ) + 1 ≤ ((posOf u₂).1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : ((posOf u₂).1 : ℝ) + 1 ≤ ((posOf u₁).1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        nlinarith only [hge1, div_pos hp_pos hN_pos']
      have h2w_le : 2 * w ≤ p / ((period (perOf u₁)).card : ℝ) := by
        have := hw_le_per (perOf u₁)
        have hrew : p / ((period (perOf u₁)).card : ℝ) = 10 * (p / (10 * ((period (perOf u₁)).card : ℝ))) := by ring
        linarith
      exact h2w_le.trans hdiff
    · rcases lt_or_gt_of_ne (fun h => hsame (Fin.ext h)) with hlt | hgt
      · have h1 := (hcTgt_per_bounds u₁).2
        have h2 := (hcTgt_per_bounds u₂).1
        have hr : ((perOf u₁).1 : ℝ) + 1 ≤ ((perOf u₂).1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by nlinarith only [h1, h2, hr, hp_pos, hw_pos])]; nlinarith only [h1, h2, hr, hp_pos, hw_pos]
      · have h1 := (hcTgt_per_bounds u₁).1
        have h2 := (hcTgt_per_bounds u₂).2
        have hr : ((perOf u₂).1 : ℝ) + 1 ≤ ((perOf u₁).1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by nlinarith only [h1, h2, hr, hp_pos, hw_pos])]; nlinarith only [h1, h2, hr, hp_pos, hw_pos]
  obtain ⟨idx, hclose, hsep_end, hsep_prev, hsep_mut2⟩ :=
    snap_marks_avoiding_B hK hG_pos hδ_pos hw_pos hK_fine B_prev (4 * q + 1)
      (fun a b hab => hB_sparse a b (hab.trans h2w_le)) hroom_w cTgt hcTgt_in hcTgt_disj
  -- Strict period containment: `u ∈ period r → r p < G (idx u) < (r + 1) p`!
  have hmark_in_per : ∀ (r : Fin M_per) (u : Fin N), u ∈ period r →
      (r.1 : ℝ) * p < G (idx u) ∧ G (idx u) < ((r.1 : ℝ) + 1) * p := fun r u hu => by
    have hr : perOf u = r := hperOf_eq r u hu
    have hb := hcTgt_per_bounds u
    rw [hr] at hb
    have hc := abs_le.mp (hclose u)
    exact ⟨by linarith, by linarith⟩
  -- For EVERY `t ∈ [0, 1]`, locate its period `r` and prove raw bounds + `decomp`!
  have hloc_per : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ r : Fin M_per, (r.1 : ℝ) * p ≤ t ∧ t ≤ ((r.1 : ℝ) + 1) * p := fun t ht0 ht1 => by
    by_cases ht_top : t = 1
    · refine ⟨⟨M_per - 1, by omega⟩, ?_, ?_⟩
      · have hcast : ((M_per - 1 : ℕ) : ℝ) = (M_per : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, ht_top]; nlinarith only [hp_pos, hp_inv]
      · have hcast : ((M_per - 1 : ℕ) : ℝ) + 1 = (M_per : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hcast, ht_top, hp_inv]
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_top
      have hm_lt : t * (M_per : ℝ) < (M_per : ℝ) := by
        have hMpos : (0 : ℝ) < (M_per : ℝ) := by positivity
        nlinarith only [ht_lt1, hMpos]
      let rNat := Nat.floor (t * (M_per : ℝ))
      have hr_lt : rNat < M_per := (Nat.floor_lt (mul_nonneg ht0 (by positivity))).mpr hm_lt
      refine ⟨⟨rNat, hr_lt⟩, ?_, ?_⟩
      · have h1 := Nat.floor_le (mul_nonneg ht0 (by positivity : (0 : ℝ) ≤ (M_per : ℝ)))
        have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
        rw [mul_assoc, hp_inv, mul_one] at h2; exact h2
      · have h1 := (Nat.lt_floor_add_one (t * (M_per : ℝ))).le
        have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
        rw [mul_assoc, hp_inv, mul_one] at h2; exact h2
  -- Helper: at ANY `t ∈ [r p, (r+1) p]`, the indicator `1_{G (idx u) ≤ t}` differs from `1_{t_prelim u ≤ cutMid r}`
  -- ONLY for `u ∈ piece r ∪ piece (r + 1)` (whose total cardinality is `≤ 10 * q^{1000}`)!
  have hind_diff_small : ∀ (r : Fin M_per) (t : ℝ), (r.1 : ℝ) * p ≤ t → t ≤ ((r.1 : ℝ) + 1) * p →
      ((Finset.univ.filter fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)).card : ℝ) ≤
        10 * (q : ℝ) ^ (1000 : ℕ) := fun r t htr0 htr1 => by
    have hsub : Finset.univ.filter (fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)) ⊆
        piece r.castSucc ∪ piece r.succ := by
      intro u hu
      have hdiff := (Finset.mem_filter.mp hu).2
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      -- Since `u ∉ piece r ∪ piece (r + 1)`, either `u ∈ period r'` with `r' < r` (so BOTH true!) or `r' > r` (so BOTH false!)!
      have hlt_or_gt : (perOf u).1 < r.1 ∨ r.1 < (perOf u).1 := by
        by_contra hnot'
        have heq : perOf u = r := Fin.ext (by omega)
        have hmem_p : u ∈ period r := heq ▸ hperOf u
        dsimp only [period] at hmem_p
        rcases Finset.mem_union.mp hmem_p with h1 | h2
        · exact hnot.1 (Finset.sdiff_subset h1)
        · exact hnot.2 (hlh_sub r.succ h2)
      rcases hlt_or_gt with hlt | hgt
      · have hG_le : G (idx u) ≤ t := by
          have h1 := (hmark_in_per (perOf u) u (hperOf u)).2
          have hr' : ((perOf u).1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt
          nlinarith only [h1, hr', htr0, hp_pos]
        have ht_le : t_prelim u ≤ cutMid r.1 := by
          have hmem_p := hperOf u
          dsimp only [period] at hmem_p
          have hle_k : ∃ k : Fin (M_per + 1), k.1 < r.1 ∧ u ∈ piece k := by
            rcases Finset.mem_union.mp hmem_p with h1 | h2
            · exact ⟨(perOf u).castSucc, hlt, Finset.sdiff_subset h1⟩
            · by_cases hEq : (perOf u).1 + 1 = r.1
              · exfalso; exact hnot.1 (by
                  have hfeq : (perOf u).succ = r.castSucc := Fin.ext (by simpa using hEq)
                  rw [← hfeq]; exact hlh_sub _ h2)
              · exact ⟨(perOf u).succ, by simp; omega, hlh_sub _ h2⟩
          rcases hle_k with ⟨k, hklt, huk⟩
          have hle_c : cutMid (k.1 + 1) ≤ cutMid r.1 := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hklt) with heq | hlt'
            · rw [← Nat.succ_eq_add_one, heq]
            · dsimp only [cutMid]
              rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
              have hk1r : ((k.1 + 1 : ℕ) : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hlt'.le
              nlinarith only [hk1r, hp_pos]
          exact (Finset.mem_filter.mp huk).2.2.trans hle_c
        exact hdiff (by simp [hG_le, ht_le])
      · have hG_gt : ¬(G (idx u) ≤ t) := by
          have h1 := (hmark_in_per (perOf u) u (hperOf u)).1
          have hr' : (r.1 : ℝ) + 1 ≤ ((perOf u).1 : ℝ) := by exact_mod_cast hgt
          nlinarith only [h1, hr', htr1, hp_pos]
        have ht_gt : ¬(t_prelim u ≤ cutMid r.1) := by
          have hmem_p := hperOf u
          dsimp only [period] at hmem_p
          have hge_k : ∃ k : Fin (M_per + 1), r.1 < k.1 ∧ u ∈ piece k := by
            rcases Finset.mem_union.mp hmem_p with h1 | h2
            · exact ⟨(perOf u).castSucc, hgt, Finset.sdiff_subset h1⟩
            · exact ⟨(perOf u).succ, by simp; omega, hlh_sub _ h2⟩
          rcases hge_k with ⟨k, hkgt, huk⟩
          have hle_c : cutMid r.1 ≤ cutMid k.1 := by
            by_cases hr0 : r.1 = 0
            · rw [hr0]; dsimp only [cutMid]; rw [ite_eq_left rfl, ite_eq_right (by omega)]
              split_ifs
              · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.1)
                nlinarith only [hk1, hp_pos]
              · norm_num
            · dsimp only [cutMid]
              rw [ite_eq_right hr0, ite_eq_left (by omega), ite_eq_right (by omega)]
              split_ifs with hle
              · have hrk : (r.1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hkgt.le
                nlinarith only [hrk, hp_pos]
              · have hrM : (r.1 : ℝ) ≤ (M_per : ℝ) := by exact_mod_cast r.2.le
                nlinarith only [hrM, hp_pos, hp_inv]
          linarith [(Finset.mem_filter.mp huk).2.1]
        exact hdiff (by simp [hG_gt, ht_gt])
    have hcard_le := Finset.card_le_card hsub
    have hunion_le := Finset.card_union_le (piece r.castSucc) (piece r.succ)
    have hc_le : ∀ k : Fin (M_per + 1), ((piece k).card : ℝ) ≤ 5 * (q : ℝ) ^ (1000 : ℕ) := fun k => by
      by_cases h0 : k.1 = 0 ∨ k.1 = M_per
      · exact ((hcards k).1 h0).2.trans (by linarith)
      · exact ((hcards k).2 (by have := k.2; omega)).2
    have hcast : ((Finset.univ.filter fun u : Fin N => (G (idx u) ≤ t) ≠ (t_prelim u ≤ cutMid r.1)).card : ℝ) ≤
        ((piece r.castSucc).card : ℝ) + ((piece r.succ).card : ℝ) := by exact_mod_cast hcard_le.trans hunion_le
    linarith [hc_le r.castSucc, hc_le r.succ]
  -- Helper: `∑ u, |qTilde u t - qTilde u (cutMid r)| ≤ 12 * q^{1000}` for `t ∈ [r p, (r+1) p]`!
  have hqTilde_shift_sum : ∀ (r : Fin M_per) (t : ℝ), (r.1 : ℝ) * p ≤ t → t ≤ ((r.1 : ℝ) + 1) * p →
      ∑ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := fun r t htr0 htr1 => by
    have hcr0 : 0 ≤ cutMid r.1 := by
      dsimp only [cutMid]; split_ifs with h0 hle
      · rfl
      · have hr1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        nlinarith only [hr1, hp_pos]
      · norm_num
    have hcr_le : cutMid r.1 ≤ t ∧ t - cutMid r.1 ≤ (3 / 2 : ℝ) * p := by
      by_cases hr0 : r.1 = 0
      · rw [hr0] at htr0 htr1 ⊢
        dsimp only [cutMid]; rw [ite_eq_left rfl]
        simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at htr0 htr1
        exact ⟨htr0, by linarith only [htr0, htr1, hp_pos]⟩
      · have hcm : cutMid r.1 = (r.1 : ℝ) * p - p / 2 := by
          dsimp only [cutMid]; rw [ite_eq_right hr0, ite_eq_left (by omega)]; ring
        rw [hcm]; exact ⟨by linarith only [htr0, hp_pos], by linarith only [htr1, hp_pos]⟩
    have hterm : ∀ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| ≤ 3 * p := fun u => by
      have ht1 : t ≤ 1 := by
        have hrM : ((r.1 : ℝ) + 1) ≤ (M_per : ℝ) := by exact_mod_cast r.2
        nlinarith only [hrM, htr1, hp_pos, hp_inv]
      have hs := hqTilde_slope u (cutMid r.1) t hcr0 hcr_le.1 ht1
      have hq_tiny : (q : ℝ) ^ (-90000 : ℤ) ≤ 1 := by
        have : (q : ℝ) ^ (-90000 : ℤ) ≤ (q : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
        simpa using this
      have h1 : |qTilde u t - qTilde u (cutMid r.1)| ≤ (1 + (q : ℝ) ^ (-90000 : ℤ)) * (t - cutMid r.1) := by
        have htri := abs_add_le (qTilde u t - qTilde u (cutMid r.1) - (t - cutMid r.1)) (t - cutMid r.1)
        rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr hcr_le.1)] at htri
        linarith only [hs, htri]
      nlinarith only [h1, hq_tiny, hcr_le.1, hcr_le.2]
    calc ∑ u : Fin N, |qTilde u t - qTilde u (cutMid r.1)| ≤ ∑ _u : Fin N, (3 * p) := Finset.sum_le_sum fun u _ => hterm u
      _ = 3 * ((N : ℝ) * p) := by simp; ring
      _ ≤ 12 * (q : ℝ) ^ (1000 : ℕ) := by linarith
  -- Unified prefix cut-error identity `hcut_prefix` for ALL `mIdx : Fin (M_per + 1)`!
  have hcut_prefix : ∀ (mIdx : Fin (M_per + 1)) (a : Fin data.k), data.blockOf a = i →
      (∑ r' : Fin mIdx.1, ∑ u ∈ period ⟨r'.1, by have := mIdx.2; omega⟩, data.Z a (eGrp u)) -
        (∑ u : Fin N, qTilde u ((mIdx.1 : ℝ) * p) * data.Z a (eGrp u)) = cutErr mIdx a := fun mIdx a ha => by
    by_cases hm0 : mIdx.1 = 0
    · have hmc : mIdx = 0 := Fin.ext (by simpa using hm0)
      have hq0 : ∀ u : Fin N, qTilde u 0 = 0 := fun u => by
        rw [hqTilde_eq u 0 le_rfl zero_le_one]; simp [hγ0]
      have hsum0 : ∑ r' : Fin mIdx.1, ∑ u ∈ period ⟨r'.1, by have := mIdx.2; omega⟩, data.Z a (eGrp u) = 0 :=
        Finset.sum_eq_zero fun r' _ => (by have := r'.2; omega : False).elim
      rw [hsum0, hmc, hcut0]; simp [hq0]
    · by_cases hmM : mIdx.1 = M_per
      · have hml : mIdx = Fin.last M_per := Fin.ext (by simpa using hmM)
        have hq1_eq : ∀ u : Fin N, qTilde u 1 = 1 := fun u => by
          rw [hqTilde_eq u 1 zero_le_one le_rfl]; simp [hγ1]
        have h1 := periods_prefix_eq_pieces_union_leftHalf hM_ge2 piece hdisj leftHalf hlh_sub hlh0 hlhM
          (fun u => data.Z a (eGrp u)) mIdx.1 (by omega)
        rw [dite_eq_right (by omega)] at h1
        have hcum_all : ∑ r' : Fin mIdx.1, ∑ u ∈ period ⟨r'.1, by have := mIdx.2; omega⟩, data.Z a (eGrp u) =
            ∑ u : Fin N, data.Z a (eGrp u) := by
          rw [h1]
          have hR : (∑ p' : Fin mIdx.1, ∑ u ∈ piece ⟨p'.1, by omega⟩, data.Z a (eGrp u)) +
              ∑ u ∈ piece (Fin.last M_per), data.Z a (eGrp u) =
              ∑ k : Fin (M_per + 1), ∑ u ∈ piece k, data.Z a (eGrp u) := by
            have : ∑ p' : Fin mIdx.1, ∑ u ∈ piece ⟨p'.1, by omega⟩, data.Z a (eGrp u) =
                ∑ p' : Fin M_per, ∑ u ∈ piece p'.castSucc, data.Z a (eGrp u) :=
              Finset.sum_bij (fun (p' : Fin mIdx.1) _ => (⟨p'.1, by omega⟩ : Fin M_per))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun p' _ => ⟨⟨p'.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
            rw [this]
            exact (Fin.sum_univ_castSucc (fun k : Fin (M_per + 1) => ∑ u ∈ piece k, data.Z a (eGrp u))).symm
          rw [hR, hfull]
        have hF1 : ∑ u : Fin N, qTilde u ((mIdx.1 : ℝ) * p) * data.Z a (eGrp u) = ∑ u : Fin N, data.Z a (eGrp u) := by
          rw [hmM, hp_inv]; simp [hq1_eq]
        rw [hcum_all, hF1, sub_self, hml, hcutM]; rfl
      · have hltM : mIdx.1 < M_per := by have := mIdx.2; omega
        have h1 := periods_prefix_eq_pieces_union_leftHalf hM_ge2 piece hdisj leftHalf hlh_sub hlh0 hlhM
          (fun u => data.Z a (eGrp u)) mIdx.1 hltM.le
        rw [dite_eq_left hltM] at h1
        have h2 := hpref mIdx.1 hltM.le (fun u => data.Z a (eGrp u))
        have hcum_rew : ∑ r' : Fin mIdx.1, ∑ u ∈ period ⟨r'.1, by have := mIdx.2; omega⟩, data.Z a (eGrp u) =
            (∑ u ∈ Finset.univ.filter (fun u : Fin N => t_prelim u ≤ cutMid mIdx.1), data.Z a (eGrp u)) +
            ∑ u ∈ leftHalf mIdx, data.Z a (eGrp u) := by
          rw [h1, h2]
        rw [hcum_rew]
        exact (hcut_props mIdx).2.2.1 (Nat.pos_of_ne_zero hm0) hltM a ha
  -- Raw bounds via Helper 4B-3 and `decomp` via Helper 4B-4!
  obtain ⟨hE_bd, ha_bd, heta_bd⟩ :=
    prior_multi_raw_E_a_eta hq data i hper_pos eGrp G aRow haRow qTilde t_prelim idx
      hraw_ls hloc_per hind_diff_small hqTilde_shift_sum
  have hdec := prior_multi_decomp_proof hd hq E hb_lo S v coord data i hper_pos eGrp heGrp G qTilde hqTilde_slope
    nodeLaw hnodeLaw hA1 period cutErr perOrd
    (fun k => ⟨(hcut_props k).1, (hcut_props k).2.1, (hcut_props k).2.2.2⟩)
    hper_props hper_sum_full perOf posOf hpos_bij idx
    (fun u => (hclose u).trans (by linarith only [hδ_pos])) hw_le_per hmark_in_per hloc_per hcut_prefix
  exact ⟨{
    idx := idx
    sep_end := hsep_end
    sep_prev := hsep_prev
    sep_mut := fun u₁ u₂ hne => by linarith only [hsep_mut2 u₁ u₂ hne, hδ_pos]
    E_row_bound := hE_bd
    a_row_bound := ha_bd
    eta_norm := heta_bd
    decomp := hdec }⟩

/-! ### Part 5: Unified Single-Group Realization Dispatcher (`prior_group_realize`) -/

/-- **Unified Section 8.3 Single-Group Witness Realization (`prior_group_realize`)**:
Dispatches cleanly across all three regimes:
1. `data.r i = 0`: `prior_group_realize_zero` (rank-0 group via `lem_support` + `snap_marks_avoiding_B`);
2. `0 < data.r i` and `priorPerExp q (data.nPre i) = 0`: `prior_group_realize_pos_single` (single period);
3. `0 < data.r i` and `1 ≤ priorPerExp q (data.nPre i)`: `prior_group_realize_pos_multi` (multi-period cut repair + rounding + interior ordering)! -/
theorem prior_group_realize {d m q nList K : ℕ} (hd : 1 ≤ d)
    (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    (hPosDef : PosDefOnΛ E Ksub)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ))
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ x, extStarNorm E (S x) ≤ Real.sqrt (q : ℝ) * l2Norm x)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hk_le : data.k ≤ 2 * q)
    (i : Fin data.m)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList) (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    (hK_fine : 1 / (K : ℝ) ≤ (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ))
    (B_prev : Finset ℝ)
    (hB_sparse : ∀ a b : ℝ, b - a ≤ 1 / (data.nPre i : ℝ) →
      (B_prev.filter fun x => a ≤ x ∧ x ≤ b).card ≤ 4 * q + 1)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ) (haRow : ∀ p u, |aRow p u| ≤ 1) (haRow1 : ∀ u, aRow 1 u = 1)
    (zNew : ℕ+ → Fin (data.grpCard i) → ℝ) (hzNew : ∀ l u, |zNew l u| ≤ 1)
    (γNew : ℕ+ → ℝ → ℝ) (mNew cNew : ℕ+ → ℝ)
    (hγ0 : ∀ l, γNew l 0 = 0) (hγ1 : ∀ l, γNew l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => zNew l u ≠ 0)).card : ℝ) ≤ mNew l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ cNew l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew l y - γNew l x| ≤ cNew l * (y - x) * min 1 ((mNew l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ))
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (hqTilde_eq : ∀ u t, 0 ≤ t → t ≤ 1 → qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t)
    (hqTilde_slope : ∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x))
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (hnodeLaw : ∀ s, IsProbVec (nodeLaw s))
    (hIH : ∀ r' : ℕ, r' ≤ priorR q → PriorIndHyp r')
    {A_star : ℝ} (hA1 : 1 ≤ A_star) (hA_ge : ∀ r' : ℕ, r' ≤ priorR q → priorA r' ≤ A_star) :
    Nonempty (GroupWitness E Ksub b S v coord data (prior_large_q_facts hq).1 i eGrp G B_prev aRow qTilde nodeLaw A_star) := by
  by_cases hr0 : data.r i = 0
  · exact prior_group_realize_zero hq E Ksub b S v coord data hk_le i hr0 eGrp hK hG_pos hK_fine B_prev hB_sparse
      aRow haRow haRow1 zNew hzNew γNew mNew cNew hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le qTilde hqTilde_eq nodeLaw A_star
  · have hri_pos : 0 < data.r i := Nat.pos_of_ne_zero hr0
    by_cases hper0 : priorPerExp q (data.nPre i) = 0
    · have hq0 : ∀ u, qTilde u 0 = 0 := fun u => by rw [hqTilde_eq u 0 le_rfl zero_le_one]; simp [hγ0]
      exact prior_group_realize_pos_single hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm v hvH hv_norm coord hS_mod
        data hk_le i hri_pos hper0 eGrp heGrp hK hG_pos hK_fine B_prev hB_sparse aRow haRow qTilde hq0 hqTilde_slope
        nodeLaw hnodeLaw hIH hA1 hA_ge
    · exact prior_group_realize_pos_multi hd hq E hKH hPosDef hb_lo hb1 h2q S hS_norm v hvH hv_norm coord hS_mod
        data hk_le i hri_pos (Nat.pos_of_ne_zero hper0) eGrp heGrp hK hG_pos hK_fine B_prev hB_sparse
        aRow haRow haRow1 zNew hzNew γNew mNew cNew hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le qTilde hqTilde_eq hqTilde_slope
        nodeLaw hnodeLaw hIH hA1 hA_ge

end SharpSteinitz
