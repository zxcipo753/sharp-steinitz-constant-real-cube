module

public import SharpSteinitz.LocalRep
public import SharpSteinitz.ExtractExt
public import SharpSteinitz.PriorAux
public import SharpSteinitz.Profiles
public import SharpSteinitz.Periods

@[expose] public section

/-!
# Section 8 Building Blocks (`PriorBase`): Universal Candidate Grid, Snapping Lemma, Base Cases of Proposition 9, and Period Repair (`eq:repair`)

Provides the self-contained analytic/combinatorial building blocks for Section 8 (`Prior.lean`):
1. **Proposition 9 constants** (`C_prior_exp = 10^9`, `C_prior_base`, `C_prior_step`, `priorA q`)
   and the exact log-star upper bound `priorA q ≤ C_prior_final ^ (1 + logStar (2 + q))`.
2. **Universal finite candidate grid `priorGrid` / `priorCandSet`** depending ONLY on `(n, q, F)`
   (100% independent of the reference law `ν`, vectors `v`, rows `a`, and profiles `prof`), together
   with the **grid-snapping lemma (`snap_marks_to_grid`)** proving that snapping any `δ`-separated
   marks onto a `(δ/3)`-fine grid preserves strict order, keeps separation `≥ δ/3`, and changes at
   most ONE indicator `1_{t_j ≤ x}` at EVERY `x ∈ [0, 1]`!
3. **All base cases of Proposition 9**: `n = 0`, `q = 0`, and bounded positive rank
   `1 ≤ q` with `Nat.log 2 q < 2^30` (proved directly via `lem_support`, `eq_basis_extSpace`,
   `snap_marks_to_grid`, and `prop_local_single` — tight polynomial seminorm `≤ Q^{10^9}`!).
4. **Group Gram-matrix lower bound & period repair (`eq:repair`, Section 8.3)**:
   `gram_ge_of_right_inv`, `piece_gram_invertible`, and exact fractional center construction
   `ξ_j = 1/2 + ⟨z_j, G_J⁻¹ Δ⟩ ∈ [1/4, 3/4]` implementing `Δ` exactly on `Z_{ii}`!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Proposition 9 Constants and Log-Star Growth Bound -/

/-- Absolute exponent `C_0 = 10^9` in Proposition 9 (`eq:prior`). -/
def C_prior_exp : ℕ := 10 ^ 9

/-- Base constant for Proposition 9 (covers all `q` with `Nat.log 2 q < 2^30`). -/
noncomputable def C_prior_base : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (35 : ℝ))

/-- Step multiplier per recursion level in Proposition 9 (covers `10^{10}` lists + `prop_local_large_d` `10^{51}` + factor-3 / filtration constants). -/
noncomputable def C_prior_step : ℝ := (10 : ℝ) ^ (80 : ℕ)

/-- Inductive mean-test numerator `A(q) = C_prior_base * C_prior_step ^ (priorDepth q)` (Section 8.1). -/
noncomputable def priorA (q : ℕ) : ℝ := C_prior_base * C_prior_step ^ (priorDepth q)

/-- Final single absolute base `C` in `C^{1 + logStar (2 + q)}` of Proposition 9 (`eq:prior`). -/
noncomputable def C_prior_final : ℝ := C_prior_base * C_prior_step ^ (4 : ℕ)

lemma C_prior_base_pos : 0 < C_prior_base := Real.rpow_pos_of_pos (by norm_num) _
lemma C_prior_step_ge_one : 1 ≤ C_prior_step := one_le_pow₀ (by norm_num)
lemma priorA_pos (q : ℕ) : 0 < priorA q := mul_pos C_prior_base_pos (pow_pos (by linarith [C_prior_step_ge_one]) _)

lemma priorA_mono {r q : ℕ} (hrq : r ≤ q) : priorA r ≤ priorA q := by
  unfold priorA
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ C_prior_step_ge_one (priorDepth_mono_aux hrq)) C_prior_base_pos.le

lemma priorA_le_logStar (q : ℕ) : priorA q ≤ C_prior_final ^ (1 + logStar (2 + q)) := by
  unfold priorA C_prior_final
  have hbase_ge1 : 1 ≤ C_prior_base := by
    unfold C_prior_base
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hstep_ge1 : 1 ≤ C_prior_step := C_prior_step_ge_one
  have hdepth := priorDepth_le_logStar q
  have h1 : C_prior_step ^ (priorDepth q) ≤ C_prior_step ^ (2 * logStar (2 + q) + 2) :=
    pow_le_pow_right₀ hstep_ge1 hdepth
  have h2 : C_prior_step ^ (2 * logStar (2 + q) + 2) ≤ (C_prior_step ^ (4 : ℕ)) ^ (1 + logStar (2 + q)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hstep_ge1 (by omega)
  have h3 : C_prior_base ≤ C_prior_base ^ (1 + logStar (2 + q)) :=
    (pow_one C_prior_base).symm.trans_le (pow_le_pow_right₀ hbase_ge1 (by omega))
  rw [mul_pow]
  exact mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)

/-! ### Part 2: Universal Finite Candidate Grid and Snapping Lemma -/

/-- Grid resolution `K(n, q)` for `priorCandSet n q F`: fine enough that `1 / K ≤ 1 / (10^6 n Q^{10000})`
while `1 / (4 K) ≥ Q^{-C_prior_exp} / n` for all `n ≥ 1, q ≥ 0`! -/
noncomputable def priorGridRes (n q : ℕ) : ℕ :=
  max 1 (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * ((2 + q : ℕ) : ℝ) ^ (10000 : ℕ)))

lemma priorGridRes_pos (n q : ℕ) : 1 ≤ priorGridRes n q := le_max_left _ _

lemma priorGridRes_bounds {n q : ℕ} (hn : 1 ≤ n) :
    let Q : ℝ := ((2 + q : ℕ) : ℝ)
    1 / (priorGridRes n q : ℝ) ≤ 1 / ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) ∧
    Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ 1 / (4 * (priorGridRes n q : ℝ)) := by
  intro Q
  have hQ_ge2 : (2 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast (by omega : 2 ≤ 2 + q)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hval_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hQ1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ (by linarith)
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
    nlinarith
  have hceil_ge : (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) ≤ (priorGridRes n q : ℝ) := by
    have h1 : (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) ≤
        (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) : ℝ) ≤ (priorGridRes n q : ℝ) := by
      unfold priorGridRes
      dsimp only [Q]
      exact_mod_cast le_max_right 1 (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * ((2 + q : ℕ) : ℝ) ^ (10000 : ℕ)))
    exact h1.trans h2
  have hK_pos : (0 : ℝ) < (priorGridRes n q : ℝ) := by exact_mod_cast priorGridRes_pos n q
  constructor
  · exact one_div_le_one_div_of_le (by positivity) hceil_ge
  · -- Upper bound `priorGridRes n q ≤ 2 * 10^7 * n * Q^10000`, and `8 * 10^7 * Q^10000 ≤ Q^(10^9)`!
    have hK_le : (priorGridRes n q : ℝ) ≤ 2 * (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by
      unfold priorGridRes
      have hceil_lt : (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) : ℝ) <
          (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmax_le : ((max 1 (Nat.ceil ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ))) : ℕ) : ℝ) ≤
          (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) + 1 := by
        rw [Nat.cast_max]; simp only [Nat.cast_one]; exact max_le (by linarith only [hval_ge1]) hceil_lt.le
      dsimp only [Q] at hmax_le hval_ge1 ⊢
      linarith only [hmax_le, hval_ge1]
    have h4K_le : 4 * (priorGridRes n q : ℝ) ≤ (n : ℝ) * Q ^ (C_prior_exp : ℕ) := by
      have h8_le : 8 * (10 : ℝ) ^ (7 : ℕ) ≤ Q ^ (30 : ℕ) := by
        calc 8 * (10 : ℝ) ^ (7 : ℕ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
          _ ≤ Q ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) hQ_ge2 30
      have hpow : Q ^ (30 : ℕ) * Q ^ (10000 : ℕ) ≤ Q ^ (C_prior_exp : ℕ) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by unfold C_prior_exp; omega)
      have h1 : 4 * (priorGridRes n q : ℝ) ≤ (n : ℝ) * (8 * (10 : ℝ) ^ (7 : ℕ) * Q ^ (10000 : ℕ)) := by linarith
      have h2 : 8 * (10 : ℝ) ^ (7 : ℕ) * Q ^ (10000 : ℕ) ≤ Q ^ (C_prior_exp : ℕ) :=
        (mul_le_mul_of_nonneg_right h8_le (by positivity)).trans hpow
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hn_pos.le)
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_inv, ← one_div]
    rw [mul_comm (Q ^ C_prior_exp) (n : ℝ)]
    exact one_div_le_one_div_of_le (by positivity) h4K_le

/-- **Universal grid-snapping lemma (`snap_marks_to_grid`)**:
given any `δ`-separated marks `t_raw : Fin n → ℝ` with `δ ≤ t_raw j ≤ 1 - δ` (`δ > 0`) and
any grid `G : Fin K → ℝ` (`G r ∈ [(r + 1/2)/K, (r + 3/4)/K]`) with `1 / K ≤ δ / 3`:
snapping each `t_raw j` to `t j = G (⌊t_raw j * K⌋)` satisfies:
1. `|t j - t_raw j| ≤ 1 / K ≤ δ / 3`;
2. `t` is injective with `δ / 3 ≤ t j ≤ 1 - δ / 3` and `|t j₁ - t j₂| ≥ δ / 3` (`j₁ ≠ j₂`);
3. At EVERY `x ∈ [0, 1]`, AT MOST ONE index `j : Fin n` differs between `(t j ≤ x)` and `(t_raw j ≤ x)`,
   so for ANY weights `w : Fin n → ℝ` with `∀ j, |w j| ≤ M`:
   `|∑ j, (1_{t j ≤ x} - 1_{t_raw j ≤ x}) * w j| ≤ M`! -/
theorem snap_marks_to_grid {n K : ℕ} (hK : 1 ≤ K) {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hK_fine : 1 / (K : ℝ) ≤ δ / 3)
    (t_raw : Fin n → ℝ)
    (ht_end : ∀ j, δ ≤ t_raw j ∧ t_raw j ≤ 1 - δ)
    (ht_sep : ∀ j₁ j₂, j₁ ≠ j₂ → δ ≤ |t_raw j₁ - t_raw j₂|) :
    ∃ idx : Fin n → Fin K,
      let t : Fin n → ℝ := fun j => G (idx j)
      (∀ j, |t j - t_raw j| ≤ 1 / (K : ℝ)) ∧
      Function.Injective t ∧
      (∀ j, δ / 3 ≤ t j ∧ t j ≤ 1 - δ / 3) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → δ / 3 ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, (Finset.univ.filter fun j : Fin n => (t j ≤ x) ≠ (t_raw j ≤ x)).card ≤ 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hidx_ex : ∀ j : Fin n, ∃ r : Fin K, |G r - t_raw j| ≤ 1 / (K : ℝ) := fun j => by
    have h0 : 0 ≤ t_raw j * (K : ℝ) := mul_nonneg (by linarith [(ht_end j).1]) hK_pos.le
    have hlt : t_raw j * (K : ℝ) < (K : ℝ) := by
      have h1 : t_raw j < 1 := by linarith [(ht_end j).2]
      nlinarith
    let rNat : ℕ := Nat.floor (t_raw j * (K : ℝ))
    have hr_lt : rNat < K := (Nat.floor_lt h0).mpr hlt
    refine ⟨⟨rNat, hr_lt⟩, ?_⟩
    have hfl_le : (rNat : ℝ) / (K : ℝ) ≤ t_raw j := (div_le_iff₀ hK_pos).mpr (Nat.floor_le h0)
    have hlt_fl : t_raw j < ((rNat : ℝ) + 1) / (K : ℝ) := (lt_div_iff₀ hK_pos).mpr (Nat.lt_floor_add_one _)
    have hGr := hG_pos ⟨rNat, hr_lt⟩
    have h1 : (rNat : ℝ) / (K : ℝ) ≤ G ⟨rNat, hr_lt⟩ :=
      (div_le_div_of_nonneg_right (by linarith) hK_pos.le).trans hGr.1
    have h2 : G ⟨rNat, hr_lt⟩ ≤ ((rNat : ℝ) + 1) / (K : ℝ) :=
      hGr.2.trans (div_le_div_of_nonneg_right (by linarith) hK_pos.le)
    have hsub : ((rNat : ℝ) + 1) / (K : ℝ) - (rNat : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
      field_simp [hK_pos.ne']; ring
    rw [abs_le]; constructor <;> linarith
  choose idx hidx using hidx_ex
  let t : Fin n → ℝ := fun j => G (idx j)
  have hsep : ∀ j₁ j₂, j₁ ≠ j₂ → δ / 3 ≤ |t j₁ - t j₂| := fun j₁ j₂ hne => by
    have h1 := abs_le.mp (hidx j₁)
    have h2 := abs_le.mp (hidx j₂)
    have hr := ht_sep j₁ j₂ hne
    have htri : |t_raw j₁ - t_raw j₂| ≤ |t j₁ - t j₂| + |t j₁ - t_raw j₁| + |t j₂ - t_raw j₂| := by
      have ha : t_raw j₁ - t_raw j₂ = (t j₁ - t j₂) - (t j₁ - t_raw j₁) + (t j₂ - t_raw j₂) := by ring
      rw [ha]
      have hb := abs_add_le ((t j₁ - t j₂) - (t j₁ - t_raw j₁)) (t j₂ - t_raw j₂)
      have hc := abs_sub (t j₁ - t j₂) (t j₁ - t_raw j₁)
      linarith
    linarith [hidx j₁, hidx j₂]
  refine ⟨idx, hidx, fun j₁ j₂ hEq => ?_, fun j => ?_, hsep, fun x => ?_⟩
  · by_contra hne
    have h := hsep j₁ j₂ hne
    dsimp only [t] at h hEq
    rw [hEq, sub_self, abs_zero] at h; linarith
  · have h := abs_le.mp (hidx j)
    constructor <;> linarith [(ht_end j).1, (ht_end j).2]
  · -- Card ≤ 1: any two distinct indices cannot BOTH satisfy `|t_raw j - x| ≤ δ / 3`!
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    have hnear : ∀ j, ((t j ≤ x) ≠ (t_raw j ≤ x)) → |t_raw j - x| ≤ δ / 3 := fun j hdiff => by
      have habs := abs_le.mp (hidx j)
      by_cases h1 : t j ≤ x
      · have h2 : ¬(t_raw j ≤ x) := fun hr => hdiff (by simp [h1, hr])
        push Not at h2
        rw [abs_of_pos (by linarith)]; linarith
      · have h2 : t_raw j ≤ x := by
          by_contra hnr; exact hdiff (by simp [h1, hnr])
        push Not at h1
        rw [abs_of_nonpos (by linarith)]; linarith
    have hn1 := hnear j₁ (Finset.mem_filter.mp hj₁).2
    have hn2 := hnear j₂ (Finset.mem_filter.mp hj₂).2
    have htri : |t_raw j₁ - t_raw j₂| ≤ |t_raw j₁ - x| + |t_raw j₂ - x| := by
      have := abs_sub_le (t_raw j₁) x (t_raw j₂)
      rwa [abs_sub_comm x (t_raw j₂)] at this
    linarith [ht_sep j₁ j₂ hne]

/-! ### Part 3: Base Cases of Proposition 9 (`n = 0`, `q = 0`, and `Nat.log 2 q < 2^30`) -/

/-- **Base cases of Proposition 9 (Section 8.1)**:
covers `n = 0`, `q = 0`, AND all bounded positive ranks `1 ≤ q` with `Nat.log 2 q < 2^30`,
placing ALL marks inside the universal grid `G : Fin (priorGridRes n q) → ℝ`! -/
theorem prop_prior_base {d m n K : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    (hq_base : Nat.log 2 (Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub)) < 2 ^ 30)
    (hK_ge : priorGridRes n (Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub)) ≤ K)
    {G : Fin K → ℝ}
    (hG_pos : ∀ r : Fin K, ((r.1 : ℝ) + 1 / 2) / (K : ℝ) ≤ G r ∧ G r ≤ ((r.1 : ℝ) + 3 / 4) / (K : ℝ))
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
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ))
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    let q := Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub)
    let Q : ℝ := ((2 + q : ℕ) : ℝ)
    let prof : Fin n → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l j * γ l x
    ∃ idx : Fin n → Fin K,
      let t : Fin n → ℝ := fun j => G (idx j)
      Function.Injective t ∧
      (∀ j, Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ t j ∧ t j ≤ 1 - Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ p : ℕ+, |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j| ≤
          Q ^ (C_prior_exp : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)) ∧
        ∀ (μ : Fin d × Bool → ℝ), IsProbVec μ →
          ∃ e : Fin m → ℝ,
            e ∈ H ∧
            e - (∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - prof j x) • v j) ∈ Ksub ∧
            extSeminorm E e ≤ Q ^ (C_prior_exp : ℕ) ∧
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
              (priorA q / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ) := by
  classical
  intro q Q prof
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hb0 : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _) hb_lo
  have hQ_ge2 : (2 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast (by omega : 2 ≤ 2 + q)
  have hK_pos : 1 ≤ K := (priorGridRes_pos n q).trans hK_ge
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun x _ _ => ⟨fun p => ?_, fun μ hμ => ?_⟩⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]; positivity
    · refine ⟨0, H.zero_mem, by simp [Ksub.zero_mem], by rw [(extSeminorm_props E).2.1]; positivity, ?_⟩
      rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
      exact mul_nonneg (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _)) (costCb_nonneg hd E hb0 hKH hν hμ)
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hK_fine : 1 / (K : ℝ) ≤ (1 / (150000 * (n : ℝ))) / 3 := by
      have h1 : 1 / (K : ℝ) ≤ 1 / (priorGridRes n q : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast priorGridRes_pos n q) (by exact_mod_cast hK_ge)
      have h2 := (priorGridRes_bounds (q := q) hn1).1
      have hQ1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ (by linarith)
      have hden : 450000 * (n : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by nlinarith
      have h3 : 1 / ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) ≤ 1 / (450000 * (n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith [show (1 / (150000 * (n : ℝ))) / 3 = 1 / (450000 * (n : ℝ)) by ring]
    have hsep_ge : Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ (1 / (150000 * (n : ℝ))) / 3 := by
      have h1 : Q ^ (-(C_prior_exp : ℤ)) / (n : ℝ) ≤ 1 / (4 * (priorGridRes n q : ℝ)) :=
        (priorGridRes_bounds (q := q) hn1).2
      have h2 : 1 / (4 * (priorGridRes n q : ℝ)) ≤ 1 / (priorGridRes n q : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast priorGridRes_pos n q) (by
          have : (0 : ℝ) < (priorGridRes n q : ℝ) := by exact_mod_cast priorGridRes_pos n q
          linarith)
      have h3 := (priorGridRes_bounds (q := q) hn1).1
      have hQ1 : (1 : ℝ) ≤ Q ^ (10000 : ℕ) := one_le_pow₀ (by linarith)
      have hden : 450000 * (n : ℝ) ≤ (10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ) := by nlinarith
      have h4 : 1 / ((10 : ℝ) ^ (7 : ℕ) * (n : ℝ) * Q ^ (10000 : ℕ)) ≤ 1 / (450000 * (n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith [show (1 / (150000 * (n : ℝ))) / 3 = 1 / (450000 * (n : ℝ)) by ring]
    by_cases hq0 : q = 0
    · -- **Rank zero (`q = 0`, so `Ksub = H`, representative `e = 0`)!**
      have hH_eq_K : ∀ w ∈ H, w ∈ Ksub := fun w hw => by
        obtain ⟨_, _, _, _, hW_mem, hsurj, _⟩ := subspace_orth_split hKH
        obtain ⟨y, w', hyw⟩ := hsurj w hw
        have hy0 : y = 0 := funext fun i => Fin.elim0 (hq0 ▸ i)
        rw [← hyw, hy0, Matrix.mulVec_zero, zero_add]; exact hW_mem w'
      obtain ⟨t_raw, _, _, ht_end, ht_sep, ht_row⟩ :=
        lem_support hn1 a z ha ha1 hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ∅
      obtain ⟨idx, _, ht_inj, ht_end', ht_sep', hcard1⟩ :=
        snap_marks_to_grid hK_pos hG_pos (by positivity) hK_fine t_raw ht_end ht_sep
      refine ⟨idx, ht_inj, fun j => ⟨hsep_ge.trans (ht_end' j).1, (ht_end' j).2.trans (by linarith)⟩,
        fun j₁ j₂ hne => hsep_ge.trans (ht_sep' j₁ j₂ hne), fun x hx0 hx1 => ⟨fun p => ?_, fun μ hμ => ?_⟩⟩
      · have hdiff : |∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * a p j -
            ∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j| ≤ 1 := by
          rw [← Finset.sum_sub_distrib]
          let S_diff := Finset.univ.filter fun j : Fin n => (G (idx j) ≤ x) ≠ (t_raw j ≤ x)
          have hsub : ∑ j : Fin n, (((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * a p j -
                ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j) =
              ∑ j ∈ S_diff, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * a p j := by
            rw [← Finset.sum_subset (Finset.subset_univ S_diff) fun j _ hj => by
              have heq : (G (idx j) ≤ x) = (t_raw j ≤ x) := by
                by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              simp [heq]]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]
          calc |∑ j ∈ S_diff, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * a p j|
              ≤ ∑ j ∈ S_diff, |((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * a p j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ S_diff, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                have h1 : |(if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)| ≤ 1 := by
                  split_ifs <;> norm_num
                exact (mul_le_mul h1 (ha p j) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            _ = (S_diff.card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hcard1 x
        have hraw := ht_row x hx0 hx1 p
        have htri := abs_add_le
          (∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * a p j -
            ∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j)
          (∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * a p j)
        rw [sub_add_cancel] at htri
        have hQ_big : 30004 * (2 ^ 12 : ℝ) + 1 ≤ Q ^ (C_prior_exp : ℕ) := by
          calc 30004 * (2 ^ 12 : ℝ) + 1 ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
            _ ≤ Q ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) hQ_ge2 30
            _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith) (by unfold C_prior_exp; omega)
        have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
        nlinarith
      · refine ⟨0, H.zero_mem, by
          rw [zero_sub]; exact Ksub.neg_mem (hH_eq_K _ (H.sum_mem fun j _ => H.smul_mem _ (hvH j))),
          by rw [(extSeminorm_props E).2.1]; positivity, ?_⟩
        rw [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
        exact mul_nonneg (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _)) (costCb_nonneg hd E hb0 hKH hν hμ)
    · -- **Bounded positive rank (`1 ≤ q`, `Nat.log 2 q < 2^30`)!**
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      obtain ⟨coord, S, hcoord_K, hS_H, hcoord_S, hS_mod, hcoord_b, hS_norm⟩ :=
        eq_basis_extSpace E hKH hq1 zero_lt_one
      -- Build enlarged rows `aExt`: row `1` = counting (`1`), rows `2..q+1` = `coord (v j)`, rows `q+2..` = shifted `a`!
      let aExt : ℕ+ → Fin n → ℝ := fun p j =>
        if p.1 = 1 then 1
        else if h : p.1 - 2 < q then coord (v j) ⟨p.1 - 2, h⟩
        else a ⟨p.1 - q, by have := p.2; omega⟩ j
      have haExt_b : ∀ p j, |aExt p j| ≤ 1 := fun p j => by
        dsimp only [aExt]; split_ifs with h1 h2
        · norm_num
        · exact (hcoord_b (v j) (hvH j) ⟨0, Ksub.zero_mem, by simpa using hv_norm j⟩).1 ⟨p.1 - 2, h2⟩
        · exact ha _ j
      have haExt_1 : ∀ j, aExt 1 j = 1 := fun j => by
        dsimp only [aExt]
        exact ite_eq_left (by rfl : (1 : ℕ+).1 = 1)
      obtain ⟨t_raw, _, _, ht_end, ht_sep, ht_row⟩ :=
        lem_support hn1 aExt z haExt_b haExt_1 hz γ m_l c_l hγ0 hγ1 hm_ge hc_nn hγ_bound hc_sum hc_le ∅
      obtain ⟨idx, _, ht_inj, ht_end', ht_sep', hcard1⟩ :=
        snap_marks_to_grid hK_pos hG_pos (by positivity) hK_fine t_raw ht_end ht_sep
      -- Row error after snapping: for ANY `p : ℕ+`, `|∑ (1_{t j ≤ x} - prof_j(x)) aExt p j| ≤ 30004 * 2^12 * p^12 + 1`!
      have hsnap_err : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ (p : ℕ+),
          |∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j| ≤
            (30004 * (2 ^ 12 : ℝ) + 1) * (p.1 : ℝ) ^ (12 : ℕ) := fun x hx0 hx1 p => by
        have hdiff : |∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j -
            ∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j| ≤ 1 := by
          rw [← Finset.sum_sub_distrib]
          let S_diff := Finset.univ.filter fun j : Fin n => (G (idx j) ≤ x) ≠ (t_raw j ≤ x)
          have hsub : ∑ j : Fin n, (((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j -
                ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j) =
              ∑ j ∈ S_diff, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * aExt p j := by
            rw [← Finset.sum_subset (Finset.subset_univ S_diff) fun j _ hj => by
              have heq : (G (idx j) ≤ x) = (t_raw j ≤ x) := by
                by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              simp [heq]]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsub]
          calc |∑ j ∈ S_diff, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * aExt p j|
              ≤ ∑ j ∈ S_diff, |((if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)) * aExt p j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ S_diff, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [abs_mul]
                have h1 : |(if G (idx j) ≤ x then (1 : ℝ) else 0) - (if t_raw j ≤ x then (1 : ℝ) else 0)| ≤ 1 := by
                  split_ifs <;> norm_num
                exact (mul_le_mul h1 (haExt_b p j) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            _ = (S_diff.card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hcard1 x
        have hraw := ht_row x hx0 hx1 p
        have htri := abs_add_le
          (∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j -
            ∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j)
          (∑ j : Fin n, ((if t_raw j ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p j)
        rw [sub_add_cancel] at htri
        have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast p.2)
        nlinarith
      refine ⟨idx, ht_inj, fun j => ⟨hsep_ge.trans (ht_end' j).1, (ht_end' j).2.trans (by linarith)⟩,
        fun j₁ j₂ hne => hsep_ge.trans (ht_sep' j₁ j₂ hne), fun x hx0 hx1 => ⟨fun p => ?_, fun μ hμ => ?_⟩⟩
      · -- Auxiliary row `a p`: at `p = 1`, `aExt 1 = a 1 = 1`; at `p ≥ 2`, `aExt (p + q) = a p`!
        by_cases hp1 : p.1 = 1
        · have hp_eq : p = 1 := PNat.eq hp1
          subst hp_eq
          have h1 : ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * a 1 j =
              ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt 1 j :=
            Finset.sum_congr rfl fun j _ => by rw [ha1 j, haExt_1 j]
          rw [h1]
          have hbd := hsnap_err x hx0 hx1 1
          have hQ_big : 30004 * (2 ^ 12 : ℝ) + 1 ≤ Q ^ (C_prior_exp : ℕ) := by
            calc 30004 * (2 ^ 12 : ℝ) + 1 ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
              _ ≤ Q ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) hQ_ge2 30
              _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith) (by unfold C_prior_exp; omega)
          have h1_12 : (((1 : ℕ+).1 : ℝ)) ^ (12 : ℕ) = 1 := by
            change ((1 : ℕ) : ℝ) ^ (12 : ℕ) = 1; norm_num
          rw [h1_12, mul_one] at hbd ⊢
          exact hbd.trans hQ_big
        · let p' : ℕ+ := ⟨p.1 + q, by have := p.2; omega⟩
          have hp'_eq : ∀ j, aExt p' j = a p j := fun j => by
            dsimp only [aExt, p']
            have hne1 : p.1 + q ≠ 1 := by have := p.2; omega
            have hnotlt : ¬(p.1 + q - 2 < q) := by have := p.2; omega
            rw [ite_eq_right hne1, dite_eq_right hnotlt]
            have hsub : (⟨p.1 + q - q, by have := p.2; omega⟩ : ℕ+) = p := PNat.eq (by change p.1 + q - q = p.1; omega)
            rw [hsub]
          have hrew : ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * a p j =
              ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p' j :=
            Finset.sum_congr rfl fun j _ => by rw [hp'_eq j]
          rw [hrew]
          have hbd := hsnap_err x hx0 hx1 p'
          have hp'_le : (p'.1 : ℝ) ≤ Q * (p.1 : ℝ) := by
            have h1 : p.1 + q ≤ (2 + q) * p.1 := by
              have : 1 ≤ p.1 := p.2; nlinarith
            dsimp only [p', Q]; exact_mod_cast h1
          have hp'12 : (p'.1 : ℝ) ^ (12 : ℕ) ≤ Q ^ (12 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp'_le 12
          have hQ_big : (30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ) ≤ Q ^ (C_prior_exp : ℕ) := by
            have h1 : 30004 * (2 ^ 12 : ℝ) + 1 ≤ Q ^ (30 : ℕ) :=
              (by norm_num : 30004 * (2 ^ 12 : ℝ) + 1 ≤ (2 : ℝ) ^ (30 : ℕ)).trans
                (pow_le_pow_left₀ (by norm_num) hQ_ge2 30)
            calc (30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ) ≤ Q ^ (30 : ℕ) * Q ^ (12 : ℕ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = Q ^ (42 : ℕ) := (pow_add Q 30 12).symm
              _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith) (by unfold C_prior_exp; omega)
          exact hbd.trans ((mul_le_mul_of_nonneg_left hp'12 (by positivity)).trans
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hQ_big (by positivity)))
      · -- Lift `x_vec = S (coord (∑ d_j v_j))` and apply `prop_local_single` after rescaling!
        let dVec : Fin m → ℝ := ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) • v j
        have hdH : dVec ∈ H := H.sum_mem fun j _ => H.smul_mem _ (hvH j)
        let cVec : Fin q → ℝ := coord dVec
        let liftVec : Fin m → ℝ := S cVec
        have hlift_H : liftVec ∈ H := hS_H cVec
        have hlift_mod : liftVec - dVec ∈ Ksub := hS_mod dVec hdH
        -- Bound each coordinate `|cVec i| ≤ (30004 * 2^12 + 1) * Q^12`, so `extStarNorm E liftVec ≤ R_lift`!
        let R_lift : ℝ := (30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (13 : ℕ)
        have hR_pos : 0 < R_lift := by dsimp only [R_lift]; positivity
        have hc_coord : ∀ i : Fin q, |cVec i| ≤ (30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ) := fun i => by
          let p_i : ℕ+ := ⟨i.1 + 2, by omega⟩
          have ha_eq : ∀ j, aExt p_i j = coord (v j) i := fun j => by
            dsimp only [aExt, p_i]
            have hne1 : i.1 + 2 ≠ 1 := by omega
            have hlt : i.1 + 2 - 2 < q := by have := i.2; omega
            rw [ite_eq_right hne1, dite_eq_left hlt]
            congr 1
          have hsum_eq : cVec i = ∑ j : Fin n, ((if G (idx j) ≤ x then (1 : ℝ) else 0) - prof j x) * aExt p_i j := by
            dsimp only [cVec, dVec]
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, ha_eq j]
          rw [hsum_eq]
          have hpi_le : (p_i.1 : ℝ) ≤ Q := by dsimp only [p_i, Q]; exact_mod_cast (by have := i.2; omega : i.1 + 2 ≤ 2 + q)
          exact (hsnap_err x hx0 hx1 p_i).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hpi_le 12) (by positivity))
        have hlift_norm : extStarNorm E liftVec ≤ R_lift := by
          have hl2 : l2Norm cVec ≤ Real.sqrt (q : ℝ) * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) := by
            unfold l2Norm l2NormSq
            have hsq : ∑ i : Fin q, (cVec i) ^ 2 ≤ (q : ℝ) * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) ^ 2 := by
              calc ∑ i : Fin q, (cVec i) ^ 2
                  ≤ ∑ _i : Fin q, ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) ^ 2 :=
                    Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_coord i) 2
                _ = (q : ℝ) * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) ^ 2 := by simp
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at hrt
          have h1 := hS_norm cVec
          rw [one_mul] at h1
          have hq_le_Q : (q : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast (by omega : q ≤ 2 + q)
          calc extStarNorm E liftVec ≤ Real.sqrt (q : ℝ) * l2Norm cVec := h1
            _ ≤ Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ))) :=
                mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)
            _ = (q : ℝ) * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) := by
                rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
            _ ≤ Q * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (12 : ℕ)) :=
                mul_le_mul_of_nonneg_right hq_le_Q (by positivity)
            _ = R_lift := by dsimp only [R_lift]; ring
        -- Rescale `liftVec` by `R_lift⁻¹` and apply `prop_local_single`!
        let unitVec : Fin m → ℝ := R_lift⁻¹ • liftVec
        have hunit_H : unitVec ∈ H := H.smul_mem _ hlift_H
        have hunit_norm : extStarNorm E unitVec ≤ 1 := by
          dsimp only [unitVec]
          rw [(extStarNorm_props E).2.1, abs_of_pos (inv_pos.mpr hR_pos)]
          exact (mul_le_mul_of_nonneg_left hlift_norm (inv_nonneg.mpr hR_pos.le)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
        obtain ⟨e₁, he₁H, he₁K, he₁Λ, he₁Pair⟩ := prop_local_single hd E hKH hb_lo hb1 hν hunit_H hunit_norm
        let e : Fin m → ℝ := R_lift • e₁
        refine ⟨e, H.smul_mem _ he₁H, ?_, ?_, ?_⟩
        · have he_sub_lift : e - liftVec ∈ Ksub := by
            have : e - liftVec = R_lift • (e₁ - unitVec) := by
              dsimp only [e, unitVec]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
            rw [this]; exact Ksub.smul_mem _ he₁K
          have hadd : e - dVec = (e - liftVec) + (liftVec - dVec) := by abel
          rw [hadd]; exact Ksub.add_mem he_sub_lift hlift_mod
        · have h50 : extSeminorm E e ≤ 50 * R_lift := by
            dsimp only [e]
            rw [(extSeminorm_props E).2.2.2.1, abs_of_pos hR_pos]
            have : extSeminorm E e₁ ≤ 50 := he₁Λ
            nlinarith
          have h50_le : 50 * R_lift ≤ Q ^ (C_prior_exp : ℕ) := by
            dsimp only [R_lift]
            have hc : 50 * (30004 * (2 ^ 12 : ℝ) + 1) ≤ Q ^ (35 : ℕ) :=
              (by norm_num : 50 * (30004 * (2 ^ 12 : ℝ) + 1) ≤ (2 : ℝ) ^ (35 : ℕ)).trans
                (pow_le_pow_left₀ (by norm_num) hQ_ge2 35)
            calc 50 * ((30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (13 : ℕ))
                = (50 * (30004 * (2 ^ 12 : ℝ) + 1)) * Q ^ (13 : ℕ) := by ring
              _ ≤ Q ^ (35 : ℕ) * Q ^ (13 : ℕ) := mul_le_mul_of_nonneg_right hc (by positivity)
              _ = Q ^ (48 : ℕ) := (pow_add Q 35 13).symm
              _ ≤ Q ^ (C_prior_exp : ℕ) := pow_le_pow_right₀ (by linarith) (by unfold C_prior_exp; omega)
          exact h50.trans h50_le
        · -- Mean pairing: `R_lift * 10^{30} * costIb / √d ≤ priorA q / √d * costCb` (since `costIb ≤ costCb` at `q ≥ 1` and `Q ≤ 2^(2^30) + 2`!)
          have hIb_le_Cb : costIb E b H Ksub ν μ ≤ costCb E b H Ksub ν μ := by
            unfold costIb costCb extDelta extG
            have hfr := (subspace_orth_split hKH).2.2.2.2.2.2
            have hsub : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
              have : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by exact_mod_cast hfr
              linarith
            rw [hsub]
            have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have hb_inv : 0 ≤ b ^ (-2 : ℤ) := by positivity
            nlinarith
          have hR_base : R_lift * (10 : ℝ) ^ (30 : ℕ) ≤ priorA q := by
            have hq_lt : (q : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ)) := by
              have hlt : (q : ℝ) < (2 : ℝ) ^ (Nat.log 2 q + 1) := by
                exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) q
              rw [← Real.rpow_natCast] at hlt
              have hexp : ((Nat.log 2 q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) := by
                have hnat : Nat.log 2 q + 1 ≤ 2 ^ 30 := by dsimp only [q]; omega
                have hc : ((Nat.log 2 q + 1 : ℕ) : ℝ) ≤ ((2 ^ 30 : ℕ) : ℝ) := by exact_mod_cast hnat
                rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hc
              exact hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            have hQ_le : Q ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ) + 1) := by
              have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ)) := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) := by
                  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
                simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) this
              have hadd : (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ) + 1) = 2 * (2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ)) := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
              dsimp only [Q]; push_cast; linarith
            have hconst_le : (30004 * (2 ^ 12 : ℝ) + 1) * (10 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (130 : ℝ) := by
              rw [show (130 : ℝ) = ((130 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            have hR10 : R_lift * (10 : ℝ) ^ (30 : ℕ) ≤ C_prior_base := by
              dsimp only [R_lift]
              have hQ13 : Q ^ (13 : ℕ) ≤ (2 : ℝ) ^ (13 * ((2 : ℝ) ^ (30 : ℝ) + 1)) := by
                rw [← Real.rpow_natCast Q 13]
                calc Q ^ (13 : ℝ) ≤ ((2 : ℝ) ^ ((2 : ℝ) ^ (30 : ℝ) + 1)) ^ (13 : ℝ) :=
                      Real.rpow_le_rpow (by linarith) hQ_le (by norm_num)
                  _ = (2 : ℝ) ^ (13 * ((2 : ℝ) ^ (30 : ℝ) + 1)) := by
                      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
              have hprod : R_lift * (10 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (130 : ℝ) * (2 : ℝ) ^ (13 * ((2 : ℝ) ^ (30 : ℝ) + 1)) := by
                have hrew : (30004 * (2 ^ 12 : ℝ) + 1) * Q ^ (13 : ℕ) * (10 : ℝ) ^ (30 : ℕ) =
                    ((30004 * (2 ^ 12 : ℝ) + 1) * (10 : ℝ) ^ (30 : ℕ)) * Q ^ (13 : ℕ) := by ring
                rw [hrew]; exact mul_le_mul hconst_le hQ13 (by positivity) (by positivity)
              rw [← Real.rpow_add (by norm_num)] at hprod
              unfold C_prior_base
              refine hprod.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
              have h30 : (2 : ℝ) ^ (30 : ℝ) = (2 : ℝ) ^ (30 : ℕ) := Real.rpow_natCast 2 30
              have h35 : (2 : ℝ) ^ (35 : ℝ) = (2 : ℝ) ^ (35 : ℕ) := Real.rpow_natCast 2 35
              rw [h30, h35]; norm_num
            have hA_eq : priorA q = C_prior_base := by
              unfold priorA; rw [priorDepth_eq_zero hq_base, pow_zero, mul_one]
            rw [hA_eq]; exact hR10
          have hscale : dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e) =
              R_lift * dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e₁) := by
            dsimp only [e]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          rw [hscale, abs_mul, abs_of_pos hR_pos]
          have h1 := mul_le_mul_of_nonneg_left (he₁Pair hμ) hR_pos.le
          have hcost_nn := costCb_nonneg hd E hb0 hKH hν hμ
          calc R_lift * |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e₁)|
              ≤ R_lift * ((10 : ℝ) ^ (30 : ℕ) * costIb E b H Ksub ν μ / Real.sqrt (d : ℝ)) := h1
            _ = (R_lift * (10 : ℝ) ^ (30 : ℕ) / Real.sqrt (d : ℝ)) * costIb E b H Ksub ν μ := by ring
            _ ≤ (priorA q / Real.sqrt (d : ℝ)) * costCb E b H Ksub ν μ :=
                mul_le_mul (div_le_div_of_nonneg_right hR_base (Real.sqrt_nonneg _)) hIb_le_Cb
                  (costIb_nonneg hd E hb0 hKH hν hμ) (div_nonneg (priorA_pos q).le (Real.sqrt_nonneg _))

/-! ### Part 4: Group Gram Matrix Lower Bound & Exact Period Repair (`eq:repair`, Section 8.3) -/

/-- If `Z * R = I` on `Fin r` and `‖R u‖_2^2 ≤ C_R * ‖u‖_2^2` (`C_R > 0`), then the Gram matrix
`G = Z * Zᵀ` satisfies `uᵀ G u ≥ C_R⁻¹ * ‖u‖_2^2` for all `u : Fin r → ℝ`! -/
lemma gram_ge_of_right_inv {r m : ℕ} (Z : Matrix (Fin r) (Fin m) ℝ) (R : Matrix (Fin m) (Fin r) ℝ)
    (hZR : ∀ a b : Fin r, ∑ j : Fin m, Z a j * R j b = if a = b then 1 else 0)
    {C_R : ℝ} (hCR : 0 < C_R)
    (hR_op : ∀ u : Fin r → ℝ, ∑ j : Fin m, (∑ a : Fin r, R j a * u a) ^ 2 ≤ C_R * l2NormSq u)
    (u : Fin r → ℝ) :
    C_R⁻¹ * l2NormSq u ≤ ∑ j : Fin m, (∑ a : Fin r, Z a j * u a) ^ 2 := by
  have hid : l2NormSq u = ∑ j : Fin m, (∑ a : Fin r, Z a j * u a) * (∑ b : Fin r, R j b * u b) := by
    unfold l2NormSq
    have hswap : ∑ j : Fin m, (∑ a : Fin r, Z a j * u a) * (∑ b : Fin r, R j b * u b) =
        ∑ a : Fin r, ∑ b : Fin r, u a * u b * (∑ j : Fin m, Z a j * R j b) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hZR a, mul_ite, mul_one, mul_zero]; simp [sq]
  have hcs : (l2NormSq u) ^ 2 ≤
      (∑ j : Fin m, (∑ a : Fin r, Z a j * u a) ^ 2) * (∑ j : Fin m, (∑ b : Fin r, R j b * u b) ^ 2) := by
    rw [hid]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ∑ a : Fin r, Z a j * u a) (fun j => ∑ b : Fin r, R j b * u b)
  by_cases hu0 : l2NormSq u = 0
  · rw [hu0, mul_zero]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hu_pos : 0 < l2NormSq u := lt_of_le_of_ne (l2NormSq_nonneg u) (Ne.symm hu0)
    have hG_nn : 0 ≤ ∑ j : Fin m, (∑ a : Fin r, Z a j * u a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul : (l2NormSq u) ^ 2 ≤ (∑ j : Fin m, (∑ a : Fin r, Z a j * u a) ^ 2) * (C_R * l2NormSq u) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hR_op u) hG_nn)
    have hcancel : l2NormSq u ≤ (∑ j : Fin m, (∑ a : Fin r, Z a j * u a) ^ 2) * C_R := by
      nlinarith
    rw [inv_mul_eq_div, div_le_iff₀ hCR]; linarith

/-- **Exact fractional period repair (`eq:repair`, Section 8.3)**:
given a piece `J` of vectors `z : Fin J → Fin r → ℝ` whose Gram matrix `G = ∑ j, z_j z_jᵀ` satisfies
`c_min * ‖u‖_2^2 ≤ uᵀ G u` (`c_min > 0`), and a target vector `Δ : Fin r → ℝ` with
`‖z_j‖_2 * ‖Δ‖_2 ≤ (1 / 4) * c_min` for all `j`:
there exist fractional weights `ξ : Fin J → ℝ` with `|ξ j - 1/2| ≤ 1/4` (hence `ξ j ∈ [1/4, 3/4] ⊆ [0, 1]`)
such that `∑ j, (ξ j - 1/2) • z j = Δ` EXACTLY! -/
theorem exact_period_repair {r J : ℕ} (z : Fin J → Fin r → ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hgram : ∀ u : Fin r → ℝ, c_min * l2NormSq u ≤ ∑ j : Fin J, (dotProd (z j) u) ^ 2)
    (Δ : Fin r → ℝ)
    (hsmall : ∀ j : Fin J, l2Norm (z j) * l2Norm Δ ≤ (1 / 4 : ℝ) * c_min) :
    ∃ ξ : Fin J → ℝ,
      (∀ j, |ξ j - 1 / 2| ≤ 1 / 4) ∧
      (∀ j, 0 ≤ ξ j ∧ ξ j ≤ 1) ∧
      (∀ a : Fin r, ∑ j : Fin J, (ξ j - 1 / 2) * z j a = Δ a) ∧
      (∑ j : Fin J, (ξ j - 1 / 2) ^ 2 ≤ l2NormSq Δ / c_min) := by
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b => ∑ j : Fin J, z j a * z j b
  have hG_quad : ∀ u : Fin r → ℝ, dotProduct u (G.mulVec u) = ∑ j : Fin J, (dotProd (z j) u) ^ 2 := fun u => by
    simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, dotProd, Finset.mul_sum]
    have h1 : ∑ a : Fin r, ∑ b : Fin r, u a * ((∑ j : Fin J, z j a * z j b) * u b) =
        ∑ j : Fin J, ∑ a : Fin r, ∑ b : Fin r, (z j a * u a) * (z j b * u b) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b : Fin r, ∑ a : Fin r, ∑ j : Fin J, u a * (z j a * z j b * u b)
          = ∑ b : Fin r, ∑ j : Fin J, ∑ a : Fin r, u a * (z j a * z j b * u b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin J, ∑ b : Fin r, ∑ a : Fin r, u a * (z j a * z j b * u b) := Finset.sum_comm
        _ = ∑ j : Fin J, ∑ a : Fin r, ∑ b : Fin r, (z j a * u a) * (z j b * u b) :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  have hG_pd : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · ext a b; simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp only [star_trivial, hG_quad]
      have hpos : 0 < l2NormSq u := by
        have hex : ∃ a, u a ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
        rcases hex with ⟨a, ha⟩
        exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
          (Finset.single_le_sum (f := fun b => (u b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      linarith [hgram u, mul_pos hc hpos]
  let w : Fin r → ℝ := G⁻¹.mulVec Δ
  have hGw : G.mulVec w = Δ := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'),
      Matrix.one_mulVec]
  have hw_norm : l2Norm w ≤ l2Norm Δ / c_min := by
    have h1 : c_min * l2NormSq w ≤ dotProduct w Δ := by
      rw [← hGw, hG_quad]; exact hgram w
    have h2 : dotProduct w Δ ≤ l2Norm w * l2Norm Δ := by
      have h := abs_dotProd_le_l2 w Δ
      exact (le_abs_self _).trans h
    by_cases hw0 : l2Norm w = 0
    · rw [hw0]; exact div_nonneg (l2Norm_nonneg Δ) hc.le
    · have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw0)
      have hsq : c_min * (l2Norm w) ^ 2 ≤ l2Norm w * l2Norm Δ := by rw [l2Norm_sq]; linarith
      rw [le_div_iff₀ hc]; nlinarith
  let ξ : Fin J → ℝ := fun j => 1 / 2 + dotProd (z j) w
  have hdiff : ∀ j, ξ j - 1 / 2 = dotProd (z j) w := fun j => by dsimp only [ξ]; ring
  have hξ_abs : ∀ j, |ξ j - 1 / 2| ≤ 1 / 4 := fun j => by
    rw [hdiff j]
    calc |dotProd (z j) w| ≤ l2Norm (z j) * l2Norm w := abs_dotProd_le_l2 (z j) w
      _ ≤ l2Norm (z j) * (l2Norm Δ / c_min) := mul_le_mul_of_nonneg_left hw_norm (l2Norm_nonneg _)
      _ = (l2Norm (z j) * l2Norm Δ) / c_min := by ring
      _ ≤ ((1 / 4 : ℝ) * c_min) / c_min := div_le_div_of_nonneg_right (hsmall j) hc.le
      _ = 1 / 4 := mul_div_cancel_right₀ _ hc.ne'
  refine ⟨ξ, hξ_abs, fun j => by have := abs_le.mp (hξ_abs j); constructor <;> linarith, fun a => ?_, ?_⟩
  · have hsum : ∑ j : Fin J, (ξ j - 1 / 2) * z j a = (G.mulVec w) a := by
      simp_rw [hdiff, dotProd]
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hGw]
  · simp_rw [hdiff]
    rw [← hG_quad w, hGw]
    have h1 : dotProduct w Δ ≤ l2Norm w * l2Norm Δ := (le_abs_self _).trans (abs_dotProd_le_l2 w Δ)
    calc dotProduct w Δ ≤ l2Norm w * l2Norm Δ := h1
      _ ≤ (l2Norm Δ / c_min) * l2Norm Δ := mul_le_mul_of_nonneg_right hw_norm (l2Norm_nonneg Δ)
      _ = (l2Norm Δ) ^ 2 / c_min := by ring
      _ = l2NormSq Δ / c_min := by rw [l2Norm_sq]

end SharpSteinitz
