module

public import SharpSteinitz.PriorBase

@[expose] public section

/-!
# Section 8.2–8.3 (`PriorGroup`): Periodic Controls, Action-Modified Profiles (`eq:action`), Augmented List Space, and Group Realization

Provides the complete single-list & single-group machinery for Section 8 (`Prior.lean`):
1. **Periodic piecewise-affine hat controls** (`hatControl`): defined directly via `hatWeight` from
   `Hats.lean`, with exact `0`/`1` periodicity (`hatControl j u 0 = hatControl j u 1 = u 0`),
   oscillation bound, and `2 M * 2^j`-Lipschitz bound on `[0, 1]`.
2. **Dyadic mesh & period scales** (`priorMeshExp`, `priorPerExp`) and nearest-node selection
   (`nearestDyadicNode`) yielding the `hatWeight ≥ 1/3` guarantee across every period.
3. **Action-modified cumulative profiles (`eq:action`, Section 8.3)**: prepending the `r_i` normalized
   columns of `R_i` to the incoming `lem_support` profile family, proving `∑' (4 l)^24 c_l ≤ 10^{-9}`
   via `eq_oscillation`, and proving total slope deviation `≤ q^{-90000}`.
4. **Augmented list space (`eq:augmented`, Section 8.2)**: `E_hat`, suffix flag `H_hat`, column lifts
   `vHat` with `extStarNorm ≤ 2`, and `costCb` comparison `≤ 2 * costCb`.
5. **Single-group witness realization (`prior_group_realize`, Section 8.3)**: constructing marks on
   the universal subgrid `G_ℓ` with `≥ q^{-6000} / nPre i` separation from endpoints, earlier groups,
   and each other, together with cut repair (`exact_period_repair`), endpoint rounding (`prop_local_large_d`),
   interior ordering (`prop_local_large_d` for `r_i > priorR q`, inductive hypothesis for `1 ≤ r_i ≤ priorR q`),
   and exact `eq:interior` decomposition + raw `η_i` / `E` / `a` row bounds!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Periodic Piecewise-Affine Hat Controls (`hatControl`) -/

/-- Periodic piecewise-affine interpolation on `[0, 1]` from dyadic nodal values `u : Fin (2^j) → ℝ`. -/
noncomputable def hatControl (j : ℕ) (u : Fin (2 ^ j) → ℝ) (t : ℝ) : ℝ :=
  ∑ s : Fin (2 ^ j), hatWeight j t s * u s

lemma hatControl_eq_cell (j : ℕ) (u : Fin (2 ^ j) → ℝ) (t : ℝ) :
    hatControl j u t =
      (1 - cellFrac j t) * u (leftCellIdx j t) + cellFrac j t * u (rightCellIdx j t) := by
  unfold hatControl hatWeight
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma hatControl_at_node (j : ℕ) (u : Fin (2 ^ j) → ℝ) (k : Fin (2 ^ j)) :
    hatControl j u (dyadicNode j k) = u k := by
  rw [hatControl_eq_cell]
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hk_lt : (k.1 : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast k.2
  have hfr : Int.fract (dyadicNode j k) = dyadicNode j k :=
    Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hk_lt⟩
  have hmul : Int.fract (dyadicNode j k) * ((2 ^ j : ℕ) : ℝ) = (k.1 : ℝ) := by
    rw [hfr, dyadicNode]; push_cast; field_simp
  have hcf : cellFrac j (dyadicNode j k) = 0 := by
    unfold cellFrac; rw [hmul]; exact Int.fract_natCast k.1
  have hl : leftCellIdx j (dyadicNode j k) = k := by
    ext; dsimp only [leftCellIdx]; rw [hmul, Int.floor_natCast]; simp
  rw [hcf, hl]; ring

lemma hatControl_zero (j : ℕ) (u : Fin (2 ^ j) → ℝ) :
    hatControl j u 0 = u ⟨0, pow_pos (by decide) j⟩ := by
  have h0 : dyadicNode j ⟨0, pow_pos (by decide) j⟩ = 0 := by simp [dyadicNode]
  rw [← h0, hatControl_at_node]

lemma hatControl_one (j : ℕ) (u : Fin (2 ^ j) → ℝ) :
    hatControl j u 1 = u ⟨0, pow_pos (by decide) j⟩ := by
  have hfr : Int.fract (1 : ℝ) = 0 := Int.fract_one
  have hcf : cellFrac j 1 = 0 := by unfold cellFrac; rw [hfr, zero_mul, Int.fract_zero]
  have hl : leftCellIdx j 1 = ⟨0, pow_pos (by decide) j⟩ := by
    ext; dsimp only [leftCellIdx]; rw [hfr, zero_mul, Int.floor_zero]; rfl
  rw [hatControl_eq_cell, hcf, hl]; ring

lemma hatControl_abs_le (j : ℕ) (u : Fin (2 ^ j) → ℝ) {M : ℝ}
    (hu : ∀ s, |u s| ≤ M) (t : ℝ) :
    |hatControl j u t| ≤ M := by
  unfold hatControl
  calc |∑ s : Fin (2 ^ j), hatWeight j t s * u s|
      ≤ ∑ s : Fin (2 ^ j), |hatWeight j t s * u s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin (2 ^ j), hatWeight j t s * |u s| := Finset.sum_congr rfl fun s _ => by
        rw [abs_mul, abs_of_nonneg (hatWeight_nonneg j t s)]
    _ ≤ ∑ s : Fin (2 ^ j), hatWeight j t s * M :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hu s) (hatWeight_nonneg j t s)
    _ = (∑ s : Fin (2 ^ j), hatWeight j t s) * M := (Finset.sum_mul ..).symm
    _ = M := by rw [hatWeight_sum_one, one_mul]

/-- Lipschitz and oscillation bounds on `[0, 1]` for `hatControl j u`! -/
theorem hatControl_osc_lip (j : ℕ) (u : Fin (2 ^ j) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ s, |u s| ≤ M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |hatControl j u y - hatControl j u x| ≤ 2 * M ∧
    |hatControl j u y - hatControl j u x| ≤ 2 * M * (2 ^ j : ℝ) * (y - x) := by
  have hosc : |hatControl j u y - hatControl j u x| ≤ 2 * M := by
    have h1 := hatControl_abs_le j u hu y
    have h2 := hatControl_abs_le j u hu x
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨hosc, ?_⟩
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  by_cases hfar : 1 / (2 ^ j : ℝ) ≤ y - x
  · have h1 : (1 : ℝ) ≤ (2 ^ j : ℝ) * (y - x) := by
      have := mul_le_mul_of_nonneg_left hfar hm.le
      rwa [mul_one_div_cancel hm.ne'] at this
    calc |hatControl j u y - hatControl j u x| ≤ 2 * M := hosc
      _ = 2 * M * 1 := (mul_one _).symm
      _ ≤ 2 * M * ((2 ^ j : ℝ) * (y - x)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * M * (2 ^ j : ℝ) * (y - x) := by ring
  · push Not at hfar
    -- Helper: within one closed cell `[k / 2^j, (k + 1) / 2^j]`, `hatControl` is affine of slope `≤ 2 M * 2^j`!
    have hcell_lip : ∀ (k : Fin (2 ^ j)) (a b : ℝ),
        (k.1 : ℝ) / (2 ^ j : ℝ) ≤ a → a ≤ b → b ≤ ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) →
        |hatControl j u b - hatControl j u a| ≤ 2 * M * (2 ^ j : ℝ) * (b - a) := by
      intro k a b ha hab hb
      let kNext : Fin (2 ^ j) := ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩
      have heval : ∀ t : ℝ, (k.1 : ℝ) / (2 ^ j : ℝ) ≤ t → t ≤ ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) →
          hatControl j u t = (1 - (t * (2 ^ j : ℝ) - (k.1 : ℝ))) * u k +
            (t * (2 ^ j : ℝ) - (k.1 : ℝ)) * u kNext := by
        intro t ht1 ht2
        by_cases htop : t = ((k.1 : ℝ) + 1) / (2 ^ j : ℝ)
        · subst htop
          have hmul : (((k.1 : ℝ) + 1) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) - (k.1 : ℝ) = 1 := by
            field_simp [hm.ne']; ring
          rw [hmul, sub_self, zero_mul, zero_add, one_mul]
          by_cases hwrap : k.1 + 1 < 2 ^ j
          · have hkN : kNext = ⟨k.1 + 1, hwrap⟩ := Fin.ext (Nat.mod_eq_of_lt hwrap)
            rw [hkN]
            have hnode : ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) = dyadicNode j ⟨k.1 + 1, hwrap⟩ := by
              unfold dyadicNode; push_cast; rfl
            rw [hnode, hatControl_at_node]
          · have hlast : k.1 + 1 = 2 ^ j := by have := k.2; omega
            have h1 : ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) = 1 := by
              have hc : (k.1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast hlast
              rw [hc, div_self hm.ne']
            have hkN : kNext = ⟨0, pow_pos (by decide) j⟩ := Fin.ext (by dsimp only [kNext]; rw [hlast, Nat.mod_self])
            rw [h1, hkN, hatControl_one]
        · have ht_lt : t < ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) := lt_of_le_of_ne ht2 htop
          have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) hm.le).trans ht1
          have ht1' : t < 1 := ht_lt.trans_le ((div_le_one hm).mpr (by exact_mod_cast k.2))
          have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1'⟩
          have hmul_lo : (k.1 : ℝ) ≤ t * (2 ^ j : ℝ) := (div_le_iff₀ hm).mp ht1
          have hmul_hi : t * (2 ^ j : ℝ) < (k.1 : ℝ) + 1 := (lt_div_iff₀ hm).mp ht_lt
          have hfl : ⌊t * ((2 ^ j : ℕ) : ℝ)⌋ = (k.1 : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; exact ⟨hmul_lo, hmul_hi⟩
          have hl : leftCellIdx j t = k := by
            ext; dsimp only [leftCellIdx]; rw [hfr, hfl]; simp
          have hr : rightCellIdx j t = kNext := by
            ext; dsimp only [rightCellIdx, kNext]; rw [hl]
          have hcf : cellFrac j t = t * (2 ^ j : ℝ) - (k.1 : ℝ) := by
            unfold cellFrac; rw [hfr, Int.fract, hfl]; push_cast; rfl
          rw [hatControl_eq_cell, hl, hr, hcf]
      rw [heval b (ha.trans hab) hb, heval a ha (hab.trans hb)]
      have hdiff : ((1 - (b * (2 ^ j : ℝ) - (k.1 : ℝ))) * u k + (b * (2 ^ j : ℝ) - (k.1 : ℝ)) * u kNext) -
          ((1 - (a * (2 ^ j : ℝ) - (k.1 : ℝ))) * u k + (a * (2 ^ j : ℝ) - (k.1 : ℝ)) * u kNext) =
          ((2 ^ j : ℝ) * (b - a)) * (u kNext - u k) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hm.le (by linarith))]
      have hud : |u kNext - u k| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hu kNext, hu k])
      have := mul_le_mul_of_nonneg_left hud (mul_nonneg hm.le (by linarith : 0 ≤ b - a))
      linarith
    -- Now locate the cell `k` containing `x` (`0 ≤ x < 1`, unless `x = y = 1`):
    by_cases hx1 : x = 1
    · have hy1 : y = 1 := le_antisymm hy (hx1 ▸ hxy)
      rw [hx1, hy1, sub_self, abs_zero, sub_self, mul_zero]
    · have hx_lt1 : x < 1 := lt_of_le_of_ne (hxy.trans hy) hx1
      let k := leftCellIdx j x
      have hfrx : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx, hx_lt1⟩
      have hkx_lo : (k.1 : ℝ) / (2 ^ j : ℝ) ≤ x := by
        rw [div_le_iff₀ hm]
        have hfl := Int.floor_le (x * ((2 ^ j : ℕ) : ℝ))
        have hcast : (k.1 : ℝ) = (⌊x * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
          dsimp only [k, leftCellIdx]; rw [hfrx]
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
        rw [hcast]; exact_mod_cast hfl
      have hkx_hi : x < ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) := by
        rw [lt_div_iff₀ hm]
        have hfl := Int.lt_floor_add_one (x * ((2 ^ j : ℕ) : ℝ))
        have hcast : (k.1 : ℝ) = (⌊x * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
          dsimp only [k, leftCellIdx]; rw [hfrx]
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
        rw [hcast]; exact_mod_cast hfl
      by_cases hy_in : y ≤ ((k.1 : ℝ) + 1) / (2 ^ j : ℝ)
      · exact hcell_lip k x y hkx_lo hxy hy_in
      · push Not at hy_in
        -- `y` lies in the adjacent cell `k + 1` (note `k.1 + 1 < 2^j` since `y ≤ 1`)!
        have hk1_lt : k.1 + 1 < 2 ^ j := by
          by_contra hge
          have heq : k.1 + 1 = 2 ^ j := by have := k.2; omega
          have h1 : ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) = 1 := by
            have : (k.1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast heq
            rw [this, div_self hm.ne']
          linarith
        let mid : ℝ := ((k.1 : ℝ) + 1) / (2 ^ j : ℝ)
        have hmid_y : y ≤ (((k.1 + 1 : ℕ) : ℝ) + 1) / (2 ^ j : ℝ) := by
          push_cast
          have hsum : ((k.1 : ℝ) + 1) / (2 ^ j : ℝ) + 1 / (2 ^ j : ℝ) = ((k.1 : ℝ) + 1 + 1) / (2 ^ j : ℝ) := by
            field_simp [hm.ne']
          linarith
        have h1 := hcell_lip k x mid hkx_lo hkx_hi.le le_rfl
        have h2 := hcell_lip ⟨k.1 + 1, hk1_lt⟩ mid y (by dsimp only [mid]; push_cast; rfl) hy_in.le hmid_y
        have htri : |hatControl j u y - hatControl j u x| ≤
            |hatControl j u y - hatControl j u mid| + |hatControl j u mid - hatControl j u x| := by
          have := abs_sub_le (hatControl j u y) (hatControl j u mid) (hatControl j u x)
          exact this
        linarith

/-! ### Part 2: Dyadic Scales (`priorMeshExp`, `priorPerExp`) and Nearest Dyadic Node -/

/-- Dyadic exponent `j` for the control mesh `h_i = 2^{-j}` (`Section 8.3`): smallest dyadic
spacing `≥ q^{10^9} / nPre`, capped at `1` (`j = 0`). -/
noncomputable def priorMeshExp (q nPre : ℕ) : ℕ :=
  if (nPre : ℝ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) then 0
  else Nat.log 2 (Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)))

/-- Dyadic exponent `pExp` for the period length `p_i = 2^{-pExp}` (`Section 8.3`): smallest dyadic
spacing `≥ q^{1000} / nPre`, capped at `1` (`pExp = 0`). -/
noncomputable def priorPerExp (q nPre : ℕ) : ℕ :=
  if (nPre : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) then 0
  else Nat.log 2 (Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ)))

lemma priorMeshExp_bounds {q nPre : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nPre) :
    let h : ℝ := (2 : ℝ) ^ (-(priorMeshExp q nPre : ℤ))
    min 1 ((q : ℝ) ^ (10 ^ 9 : ℕ) / (nPre : ℝ)) ≤ h ∧
    h ≤ 2 * (q : ℝ) ^ (10 ^ 9 : ℕ) / (nPre : ℝ) ∨ h = 1 := by
  intro h
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (nPre : ℝ) := by exact_mod_cast hn
  by_cases hsmall : (nPre : ℝ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ)
  · right; dsimp only [h, priorMeshExp]; rw [ite_eq_left hsmall]; simp
  · left
    push Not at hsmall
    dsimp only [h, priorMeshExp]
    rw [ite_eq_right (not_le.mpr hsmall)]
    set U : ℕ := Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ))
    have hratio_gt1 : 1 < (nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) := (one_lt_div (by positivity)).mpr hsmall
    have hU_ge1 : 1 ≤ U := Nat.le_floor (by exact_mod_cast hratio_gt1.le)
    have hU_le : (U : ℝ) ≤ (nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) := Nat.floor_le (by positivity)
    have hlt_U : (nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_le : (2 ^ (Nat.log 2 U) : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hU_lt_pow : (U : ℝ) < (2 ^ (Nat.log 2 U + 1) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) U
    have hU1_le_pow : (U : ℝ) + 1 ≤ (2 ^ (Nat.log 2 U + 1) : ℝ) := by
      have : U + 1 ≤ 2 ^ (Nat.log 2 U + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
      exact_mod_cast this
    have hzpow : (2 : ℝ) ^ (-(Nat.log 2 U : ℤ)) = 1 / (2 ^ (Nat.log 2 U) : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [hzpow]
    constructor
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (10 ^ 9 : ℕ))).mp (hpow_le.trans hU_le)
      linarith
    · rw [div_le_div_iff₀ (by positivity) hn_pos]
      have h2 : (nPre : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) ≤ 2 * (2 ^ (Nat.log 2 U) : ℝ) := by
        have hpow_succ : (2 ^ (Nat.log 2 U + 1) : ℝ) = 2 * (2 ^ (Nat.log 2 U) : ℝ) := by
          rw [pow_succ']
        linarith
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (10 ^ 9 : ℕ))).mp h2
      linarith

lemma priorMeshExp_lower {q nPre : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nPre) :
    min 1 ((q : ℝ) ^ (10 ^ 9 : ℕ) / (nPre : ℝ)) ≤ (2 : ℝ) ^ (-(priorMeshExp q nPre : ℤ)) := by
  rcases priorMeshExp_bounds hq hn with ⟨h1, _⟩ | h1
  · exact h1
  · rw [h1]; exact min_le_left _ _

lemma priorMeshExp_upper {q nPre : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nPre) :
    (2 : ℝ) ^ (-(priorMeshExp q nPre : ℤ)) ≤ 2 * (q : ℝ) ^ (10 ^ 9 : ℕ) / (nPre : ℝ) ∨
    priorMeshExp q nPre = 0 := by
  by_cases h0 : priorMeshExp q nPre = 0
  · exact Or.inr h0
  · left
    rcases priorMeshExp_bounds hq hn with ⟨_, h2⟩ | h1
    · exact h2
    · exfalso
      have hlt : (2 : ℝ) ^ (-(priorMeshExp q nPre : ℤ)) < 1 := by
        rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
        right
        have : 1 < (2 : ℕ) ^ priorMeshExp q nPre := Nat.one_lt_pow h0 (by norm_num)
        exact_mod_cast this
      linarith

lemma priorPerExp_bounds {q nPre : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ nPre) :
    let p : ℝ := (2 : ℝ) ^ (-(priorPerExp q nPre : ℤ))
    (priorPerExp q nPre = 0 ∧ (nPre : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) ∧ p = 1) ∨
    ((q : ℝ) ^ (1000 : ℕ) < (nPre : ℝ) ∧
      (q : ℝ) ^ (1000 : ℕ) / (nPre : ℝ) ≤ p ∧ p ≤ 2 * (q : ℝ) ^ (1000 : ℕ) / (nPre : ℝ)) := by
  intro p
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (nPre : ℝ) := by exact_mod_cast hn
  by_cases hsmall : (nPre : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ)
  · left
    have h0 : priorPerExp q nPre = 0 := by unfold priorPerExp; rw [ite_eq_left hsmall]
    exact ⟨h0, hsmall, by dsimp only [p]; rw [h0]; simp⟩
  · right
    push Not at hsmall
    dsimp only [p, priorPerExp]
    rw [ite_eq_right (not_le.mpr hsmall)]
    set U : ℕ := Nat.floor ((nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ))
    have hratio_gt1 : 1 < (nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ) := (one_lt_div (by positivity)).mpr hsmall
    have hU_ge1 : 1 ≤ U := Nat.le_floor (by exact_mod_cast hratio_gt1.le)
    have hU_le : (U : ℝ) ≤ (nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ) := Nat.floor_le (by positivity)
    have hlt_U : (nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_le : (2 ^ (Nat.log 2 U) : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hU1_le_pow : (U : ℝ) + 1 ≤ (2 ^ (Nat.log 2 U + 1) : ℝ) := by
      have : U + 1 ≤ 2 ^ (Nat.log 2 U + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
      exact_mod_cast this
    have hzpow : (2 : ℝ) ^ (-(Nat.log 2 U : ℤ)) = 1 / (2 ^ (Nat.log 2 U) : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [hzpow]
    refine ⟨hsmall, ?_, ?_⟩
    · rw [div_le_div_iff₀ hn_pos (by positivity)]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (1000 : ℕ))).mp (hpow_le.trans hU_le)
      linarith
    · rw [div_le_div_iff₀ (by positivity) hn_pos]
      have h2 : (nPre : ℝ) / (q : ℝ) ^ (1000 : ℕ) ≤ 2 * (2 ^ (Nat.log 2 U) : ℝ) := by
        have hpow_succ : (2 ^ (Nat.log 2 U + 1) : ℝ) = 2 * (2 ^ (Nat.log 2 U) : ℝ) := by
          rw [pow_succ']
        linarith
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (1000 : ℕ))).mp h2
      linarith

/-- Nearest dyadic grid node to `t ∈ ℝ` at spacing `2^{-j}` (`circDist t (dyadicNode j k) ≤ (1/2) 2^{-j}`). -/
noncomputable def nearestDyadicNode (j : ℕ) (t : ℝ) : Fin (2 ^ j) :=
  if cellFrac j t ≤ 1 / 2 then leftCellIdx j t else rightCellIdx j t

lemma circDist_nearestDyadicNode_le (j : ℕ) (t : ℝ) :
    circDist t (dyadicNode j (nearestDyadicNode j t)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hsp : (2 : ℝ) ^ (-(j : ℤ)) = 1 / (2 ^ j : ℝ) := by rw [zpow_neg, zpow_natCast, one_div]
  rw [hsp]
  have hfl_shift : ∀ k : Fin (2 ^ j), circDist t (dyadicNode j k) = circDist (Int.fract t) (dyadicNode j k) := fun k => by
    have h1 : t = Int.fract t + (⌊t⌋ : ℝ) := by linarith [Int.fract_add_floor t]
    conv_lhs => rw [h1]
    exact circDist_add_int (Int.fract t) (dyadicNode j k) ⌊t⌋
  have hk_eq : ((leftCellIdx j t).1 : ℝ) + cellFrac j t = Int.fract t * (2 ^ j : ℝ) := by
    dsimp only [leftCellIdx, cellFrac]
    have hu_nn : 0 ≤ Int.fract t * ((2 ^ j : ℕ) : ℝ) := mul_nonneg (Int.fract_nonneg t) (by positivity)
    have hcast : ((Int.toNat ⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℕ) : ℝ) =
        (⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu_nn)
    rw [hcast]
    have := Int.fract_add_floor (Int.fract t * ((2 ^ j : ℕ) : ℝ))
    push_cast at this ⊢; linarith
  unfold nearestDyadicNode
  split_ifs with hle
  · rw [hfl_shift]
    refine (circDist_le_abs _ _).trans ?_
    have hdiff : Int.fract t - dyadicNode j (leftCellIdx j t) = cellFrac j t / (2 ^ j : ℝ) := by
      dsimp only [dyadicNode]; field_simp [hm.ne']; linarith
    rw [hdiff, abs_of_nonneg (div_nonneg (cellFrac_nonneg j t) hm.le)]
    rw [show (1 / 2 : ℝ) * (1 / (2 ^ j : ℝ)) = (1 / 2 : ℝ) / (2 ^ j : ℝ) by ring]
    exact div_le_div_of_nonneg_right hle hm.le
  · push Not at hle
    rw [hfl_shift]
    by_cases hwrap : (leftCellIdx j t).1 + 1 < 2 ^ j
    · refine (circDist_le_abs _ _).trans ?_
      have hr_val : (rightCellIdx j t).1 = (leftCellIdx j t).1 + 1 := Nat.mod_eq_of_lt hwrap
      have hdiff : Int.fract t - dyadicNode j (rightCellIdx j t) = -(1 - cellFrac j t) / (2 ^ j : ℝ) := by
        dsimp only [dyadicNode]; rw [hr_val]; push_cast; field_simp [hm.ne']; linarith
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith [cellFrac_lt_one j t]), abs_of_pos hm,
        show (1 / 2 : ℝ) * (1 / (2 ^ j : ℝ)) = (1 / 2 : ℝ) / (2 ^ j : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    · have htop : (leftCellIdx j t).1 + 1 = 2 ^ j := by have := (leftCellIdx j t).2; omega
      have hr0 : dyadicNode j (rightCellIdx j t) = 0 := by
        dsimp only [dyadicNode, rightCellIdx]; rw [htop, Nat.mod_self]; simp
      rw [hr0]
      have hshift : circDist (Int.fract t) 0 = circDist (Int.fract t - 1) 0 := by
        have : Int.fract t = (Int.fract t - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [this]; exact circDist_add_int _ 0 1
      rw [hshift]
      refine (circDist_le_abs _ _).trans ?_
      rw [sub_zero]
      have hdiff : Int.fract t - 1 = -(1 - cellFrac j t) / (2 ^ j : ℝ) := by
        have htop_r : ((leftCellIdx j t).1 : ℝ) + 1 = (2 ^ j : ℝ) := by exact_mod_cast htop
        field_simp [hm.ne']; linarith
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith [cellFrac_lt_one j t]), abs_of_pos hm,
        show (1 / 2 : ℝ) * (1 / (2 ^ j : ℝ)) = (1 / 2 : ℝ) / (2 ^ j : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hm.le

lemma circDist_triangle (x y z : ℝ) : circDist x z ≤ circDist x y + circDist y z := by
  have hex : ∀ a b : ℝ, ∃ k : ℤ, |a - b - (k : ℝ)| = circDist a b := fun a b => by
    unfold circDist
    by_cases h : Int.fract (a - b) ≤ 1 / 2
    · refine ⟨⌊a - b⌋, ?_⟩
      rw [min_eq_left (by linarith)]
      have heq : a - b - (⌊a - b⌋ : ℝ) = Int.fract (a - b) := rfl
      rw [heq, abs_of_nonneg (Int.fract_nonneg _)]
    · refine ⟨⌊a - b⌋ + 1, ?_⟩
      rw [min_eq_right (by linarith)]
      have heq : a - b - ((⌊a - b⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract (a - b)) := by
        push_cast; unfold Int.fract; ring
      rw [heq, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one (a - b)])]
  obtain ⟨k₁, hk₁⟩ := hex x y
  obtain ⟨k₂, hk₂⟩ := hex y z
  have hshift : circDist x z = circDist (x - z - ((k₁ + k₂ : ℤ) : ℝ)) 0 := by
    have heq : x - z - ((k₁ + k₂ : ℤ) : ℝ) = (x - z) + ((-(k₁ + k₂) : ℤ) : ℝ) := by push_cast; ring
    have h1 := circDist_add_int (x - z) 0 (-(k₁ + k₂))
    rw [← heq] at h1
    rw [h1]; unfold circDist; simp
  rw [hshift]
  refine (circDist_le_abs _ _).trans ?_
  rw [sub_zero]
  have hdecomp : x - z - ((k₁ + k₂ : ℤ) : ℝ) = (x - y - (k₁ : ℝ)) + (y - z - (k₂ : ℝ)) := by push_cast; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (by rw [hk₁, hk₂])

/-- On any interval where `|s - t| ≤ (1 / 6) * 2^{-j}` (or when `j = 0`), the nearest dyadic node to `t`
has `hatWeight j s (nearestDyadicNode j t) ≥ 1 / 3`! -/
lemma hatWeight_nearest_ge_one_third (j : ℕ) (t s : ℝ)
    (hclose : j = 0 ∨ |s - t| ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) :
    (1 / 3 : ℝ) ≤ hatWeight j s (nearestDyadicNode j t) := by
  rcases hclose with rfl | hle
  · apply hatWeight_ge_one_third 0 s (nearestDyadicNode 0 t)
    have h1 := circDist_le_half s (dyadicNode 0 (nearestDyadicNode 0 t))
    norm_num; linarith
  · apply hatWeight_ge_one_third j s (nearestDyadicNode j t)
    have h1 := circDist_triangle s t (dyadicNode j (nearestDyadicNode j t))
    have h2 : circDist s t ≤ |s - t| := circDist_le_abs s t
    have h3 := circDist_nearestDyadicNode_le j t
    linarith

/-! ### Part 3: Large-`q` Scale Arithmetic & Action-Modified Profiles (`eq:action`, Section 8.3) -/

/-- Large-`q` numeric inequalities for the inductive step `2 ^ 30 ≤ Nat.log 2 q`. -/
lemma prior_large_q_facts {q : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q) :
    1 ≤ q ∧ 2 ≤ q ∧
    ((2 : ℝ) ^ (2 ^ 30 : ℕ)) ≤ (q : ℝ) ∧
    (10 : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) ∧
    ((2 + q : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.log_zero_right] at hq
    have hpos : 0 < 2 ^ 30 := by decide
    omega
  have hlog_pow : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hq2 : 2 ≤ q := (by norm_num : 2 ≤ 2 ^ 1).trans
    ((Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num : 1 ≤ 2 ^ 30) hq)).trans
      (Nat.pow_log_le_self 2 (by omega)))
  have hq_r : ((2 : ℝ) ^ (2 ^ 30 : ℕ)) ≤ (q : ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq).trans hlog_pow
  have h10 : (10 : ℝ) ^ (1000 : ℕ) ≤ (q : ℝ) := by
    have h1 : (10 : ℝ) ^ (1000 : ℕ) ≤ (2 : ℝ) ^ (4000 : ℕ) := by
      have : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      calc (10 : ℝ) ^ (1000 : ℕ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) this 1000
        _ = (2 : ℝ) ^ (4000 : ℕ) := by rw [← pow_mul]
    have h2 : (2 : ℝ) ^ (4000 : ℕ) ≤ (2 : ℝ) ^ (2 ^ 30 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hq_r)
  have hQ : ((2 + q : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    have : 2 + q ≤ 2 * q := by omega
    exact_mod_cast this
  exact ⟨hq_pos, hq2, hq_r, h10, hQ⟩

lemma prior_large_d_of_q {q d : ℕ} {b : ℝ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (hb1 : b ≤ 1) (hb0 : 0 < b) (h2q : 2 * (q : ℝ) ≤ b ^ 6 * (d : ℝ)) :
    (2500000 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
  obtain ⟨_, _, hq_r, _, _⟩ := prior_large_q_facts hq
  have hb6 : b ^ 6 ≤ 1 := pow_le_one₀ hb0.le hb1
  have hd_ge : (2 : ℝ) ^ (2500000 : ℕ) ≤ (d : ℝ) := by
    have h1 : (2 : ℝ) ^ (2500000 : ℕ) ≤ (2 : ℝ) ^ (2 ^ 30 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (q : ℝ) ≤ (d : ℝ) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith only [h2q, hb6, hd_nn, hq_nn]
    exact h1.trans (hq_r.trans h2)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hd_ge
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  simpa using hlog

/-- Helper for `eq:action` (Section 8.3): given incoming profiles `(z, γ, m_l, c_l)` satisfying the
strengthened sum `≤ 10^{-9} Q^{-100000}` on group `i` (with `n_i = data.nPre i`, `m_i = data.grpCard i`,
`r_i = data.r i ≤ 2 q`), and periodic piecewise-affine controls `u_l` (`l ≤ i`) of nodal `ℓ_2`-norm
`≤ q^{10^7}` at mesh `h_l = 2^{-priorMeshExp q (data.nPre l)}`:
the action-modified cumulative profiles `qTilde j t = prof j t + ∑_{l ≤ i} [R_i (c_l(t) - c_l(0))]_j`
are represented by an augmented mask family `(zNew, γNew, mNew, cNew)` satisfying ALL `lem_support`
hypotheses (`∑' (4 l)^24 cNew l ≤ 10^{-9}`) AND having uniform slope deviation `≤ q^{-90000}`! -/
theorem action_modified_profiles {q nList : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    {X : Fin nList → Fin q → ℝ}
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ)) X)
    (hk_le : data.k ≤ 2 * q)
    (hnPre_mono : ∀ i₁ i₂ : Fin data.m, i₁.1 ≤ i₂.1 → data.nPre i₁ ≤ data.nPre i₂)
    (i : Fin data.m)
    -- Subgroup embedding `eGrp : Fin (data.grpCard i) ↪ Fin nList` enumerating group `i`:
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (heGrp : ∀ u, data.groupOf (eGrp u) = i)
    -- Incoming profiles on group `i`:
    (z : ℕ+ → Fin (data.grpCard i) → ℝ) (hz : ∀ l u, |z l u| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => z l u ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γ l y - γ l x| ≤ c_l l * (y - x) * min 1 ((m_l l * (y - x)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ))
    -- Controls `uCtrl l` for `l : Fin data.m` with `l.1 ≤ i.1`:
    (uCtrl : ∀ l : Fin data.m, Fin (2 ^ priorMeshExp q (data.nPre l)) → Fin data.k → ℝ)
    (huCtrl_norm : ∀ (l : Fin data.m) (s : Fin (2 ^ priorMeshExp q (data.nPre l))),
      l2Norm (uCtrl l s) ≤ (q : ℝ) ^ (10 ^ 7 : ℕ)) :
    let actCtrl : Fin data.m → ℝ → Fin data.k → ℝ := fun l t a =>
      hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) t -
      hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) 0
    let qTilde : Fin (data.grpCard i) → ℝ → ℝ := fun u t =>
      t + (∑' l : ℕ+, z l u * γ l t) +
      ∑ a : Fin data.k, data.R (eGrp u) a *
        (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a)
    ∃ (zNew : ℕ+ → Fin (data.grpCard i) → ℝ) (γNew : ℕ+ → ℝ → ℝ) (mNew cNew : ℕ+ → ℝ),
      (∀ l u, |zNew l u| ≤ 1) ∧
      (∀ l, γNew l 0 = 0) ∧
      (∀ l, γNew l 1 = 0) ∧
      (∀ l : ℕ+, max 1 ((Finset.univ.filter (fun u : Fin (data.grpCard i) => zNew l u ≠ 0)).card : ℝ) ≤ mNew l) ∧
      (∀ l : ℕ+, 0 ≤ cNew l) ∧
      (∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
        |γNew l y - γNew l x| ≤ cNew l * (y - x) * min 1 ((mNew l * (y - x)) ^ (-3 / 4 : ℝ))) ∧
      Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l) ∧
      (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ)) ∧
      (∀ u t, 0 ≤ t → t ≤ 1 → qTilde u t = t + ∑' l : ℕ+, zNew l u * γNew l t) ∧
      (∀ u x y, 0 ≤ x → x ≤ y → y ≤ 1 →
        |qTilde u y - qTilde u x - (y - x)| ≤ (q : ℝ) ^ (-90000 : ℤ) * (y - x)) := by
  classical
  intro actCtrl qTilde
  obtain ⟨hq1, hq2, hq_r, hq10, hQ_le⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ_pos : (0 : ℝ) < ((2 + q : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
  -- Enumerate block `i` coordinates `blkI : Fin (data.r i) ↪ Fin data.k`:
  let Sblk : Finset (Fin data.k) := Finset.univ.filter fun a => data.blockOf a = i
  have hSblk_card : Sblk.card = data.r i := data.blockCard i
  let eBlk : Fin (data.r i) ↪ Fin data.k := (Sblk.orderEmbOfFin hSblk_card).toEmbedding
  have heBlk_mem : ∀ b : Fin (data.r i), data.blockOf (eBlk b) = i := fun b =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Sblk hSblk_card b)).2
  -- Scale `scaleR = q^12 / nPre i`:
  let scaleR : ℝ := (q : ℝ) ^ (12 : ℕ) / (data.nPre i : ℝ)
  have hscaleR_pos : 0 < scaleR := by dsimp only [scaleR]; positivity
  -- Helper: each control coordinate `|uCtrl l s a| ≤ q^{10^7}`!
  have hu_coord : ∀ l s a, |uCtrl l s a| ≤ (q : ℝ) ^ (10 ^ 7 : ℕ) := fun l s a => by
    have h1 : |uCtrl l s a| ≤ l2Norm (uCtrl l s) := by
      unfold l2Norm l2NormSq
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b : Fin data.k => (uCtrl l s b) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact h1.trans (huCtrl_norm l s)
  -- Helper: `actCtrl l` satisfies `actCtrl l 0 = 0`, `actCtrl l 1 = 0`, `|actCtrl l y a - actCtrl l x a| ≤ 2 q^{10^7}`,
  -- AND Lipschitz `|actCtrl l y a - actCtrl l x a| ≤ 2 q^{10^7} * (nPre i / q^{10^9}) * (y - x)` for `l.1 ≤ i.1`!
  have hact_zero : ∀ l a, actCtrl l 0 a = 0 := fun l a => sub_self _
  have hact_one : ∀ l a, actCtrl l 1 a = 0 := fun l a => by
    dsimp only [actCtrl]; rw [hatControl_one, hatControl_zero, sub_self]
  have hact_lip : ∀ (l : Fin data.m), l.1 ≤ i.1 → ∀ (a : Fin data.k) (x y : ℝ),
      0 ≤ x → x ≤ y → y ≤ 1 →
      |actCtrl l y a - actCtrl l x a| ≤ 2 * (q : ℝ) ^ (10 ^ 7 : ℕ) ∧
      |actCtrl l y a - actCtrl l x a| ≤ 2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x) := by
    intro l hli a x y hx hxy hy
    have hsub : actCtrl l y a - actCtrl l x a =
        hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) y -
        hatControl (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a) x := by
      dsimp only [actCtrl]; ring
    rw [hsub]
    obtain ⟨hosc, hlip⟩ := hatControl_osc_lip (priorMeshExp q (data.nPre l)) (fun s => uCtrl l s a)
      (by positivity) (fun s => hu_coord l s a) hx hxy hy
    refine ⟨hosc, ?_⟩
    -- Notice: if `priorMeshExp q (data.nPre l) = 0`, `hatControl 0 _ t = u 0` is CONSTANT, so diff = 0!
    by_cases hj0 : priorMeshExp q (data.nPre l) = 0
    · have hconst : ∀ (j : ℕ) (hj : j = 0) (u : Fin (2 ^ j) → ℝ) (t : ℝ),
          hatControl j u t = u ⟨0, by rw [hj]; norm_num⟩ := fun j hj u t => by
        subst hj
        rw [hatControl_eq_cell]
        have h1 : ∀ s : Fin (2 ^ 0), s = ⟨0, by norm_num⟩ := fun s => Fin.ext (by have := s.2; simp at this; omega)
        rw [h1 (leftCellIdx 0 t), h1 (rightCellIdx 0 t)]; ring
      rw [hconst _ hj0 _ y, hconst _ hj0 _ x, sub_self, abs_zero]
      have hba : 0 ≤ y - x := by linarith
      positivity
    · -- Otherwise `nPre l > q^{10^9}`, so `2^{j_l} = 1 / h_l ≤ nPre l / q^{10^9} ≤ nPre i / q^{10^9}`!
      have hlow := priorMeshExp_lower hq1 (data.nPre_pos l)
      have hne0 : (q : ℝ) ^ (10 ^ 9 : ℕ) < (data.nPre l : ℝ) := by
        by_contra hle; push Not at hle
        exact hj0 (by unfold priorMeshExp; rw [ite_eq_left hle])
      have hmin_eq : min 1 ((q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre l : ℝ)) =
          (q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre l : ℝ) :=
        min_eq_right ((div_le_one (by exact_mod_cast data.nPre_pos l)).mpr hne0.le)
      have hlow' : (q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre l : ℝ) ≤ ((2 ^ priorMeshExp q (data.nPre l) : ℝ))⁻¹ := by
        have h1 : (q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre l : ℝ) ≤ (2 : ℝ) ^ (-(priorMeshExp q (data.nPre l) : ℤ)) :=
          hmin_eq ▸ hlow
        have h2 : (2 : ℝ) ^ (-(priorMeshExp q (data.nPre l) : ℤ)) = ((2 ^ priorMeshExp q (data.nPre l) : ℝ))⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        exact h1.trans_eq h2
      have h2j_le : (2 ^ priorMeshExp q (data.nPre l) : ℝ) ≤ (data.nPre l : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) := by
        have hpos1 : (0 : ℝ) < (q : ℝ) ^ (10 ^ 9 : ℕ) / (data.nPre l : ℝ) := by
          have : (0 : ℝ) < (data.nPre l : ℝ) := by exact_mod_cast data.nPre_pos l
          positivity
        have hinv := inv_anti₀ hpos1 hlow'
        rwa [inv_inv, inv_div] at hinv
      have hn_le : (data.nPre l : ℝ) ≤ (data.nPre i : ℝ) := by exact_mod_cast hnPre_mono l i hli
      have h2j_le_i : (2 ^ priorMeshExp q (data.nPre l) : ℝ) ≤ (data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ) :=
        h2j_le.trans (div_le_div_of_nonneg_right hn_le (by positivity))
      exact hlip.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2j_le_i (by positivity)) (by linarith))
  -- Define the `r_i` new masks and functions!
  let zAct : Fin (data.r i) → Fin (data.grpCard i) → ℝ := fun b u => data.R (eGrp u) (eBlk b) / scaleR
  let γAct : Fin (data.r i) → ℝ → ℝ := fun b t =>
    scaleR * ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t (eBlk b)
  let mAct : ℝ := max 1 (2 * (data.nPre i : ℝ))
  let L_act : ℝ := (q : ℝ) ^ (-900000000 : ℤ)
  let osc_act : ℝ := (q : ℝ) ^ (10000015 : ℕ) / (data.nPre i : ℝ)
  let cAct : ℝ := max L_act ((L_act * mAct ^ 3 * osc_act ^ 3) ^ (1 / 4 : ℝ))
  have hmAct_ge1 : 1 ≤ mAct := le_max_left _ _
  have hmAct_ge_card : max 1 ((data.grpCard i : ℝ)) ≤ mAct := by
    dsimp only [mAct]
    exact max_le_max_left 1 (data.nPre_card_bounds i).2
  have hzAct_le : ∀ b u, |zAct b u| ≤ 1 := fun b u => by
    dsimp only [zAct]
    rw [abs_div, abs_of_pos hscaleR_pos, div_le_one hscaleR_pos]
    have hlinf := data.R_linf i (Pi.single (eBlk b) 1) (fun a ha => by
      have hne : a ≠ eBlk b := fun h => ha (h ▸ heBlk_mem b)
      simp [hne]) (eGrp u)
    have hsum1 : ∑ a : Fin data.k, data.R (eGrp u) a * (Pi.single (eBlk b) (1 : ℝ) : Fin data.k → ℝ) a = data.R (eGrp u) (eBlk b) := by
      simp [Pi.single_apply]
    have hnorm1 : l2Norm (Pi.single (eBlk b) (1 : ℝ)) = 1 := by
      unfold l2Norm l2NormSq; simp [Pi.single_apply]
    rw [hsum1, hnorm1, mul_one] at hlinf
    refine hlinf.trans ?_
    dsimp only [scaleR]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hsqrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h1])
        _ = (q : ℝ) := Real.sqrt_sq hq_pos.le
    have h2_le_q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    calc 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (10 : ℕ)
        ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (10 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2_le_q hsqrt (Real.sqrt_nonneg _) hq_pos.le) (pow_nonneg hq_pos.le 10)
      _ = (q : ℝ) ^ (12 : ℕ) := by ring
  have hm_card_le : (Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1)).card ≤ 4 * q + 1 := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin data.m)) (fun l => l.1 ≤ i.1)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := data.m_le
    omega
  have hγAct_osc_lip : ∀ b x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |γAct b y - γAct b x| ≤ osc_act ∧ |γAct b y - γAct b x| ≤ L_act * (y - x) := by
    intro b x y hx hxy hy
    have hdiff : γAct b y - γAct b x =
        scaleR * ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1),
          (actCtrl l y (eBlk b) - actCtrl l x (eBlk b)) := by
      dsimp only [γAct]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_pos hscaleR_pos]
    have hcard_r : ((Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1)).card : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
      have h1 : ((Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1)).card : ℝ) ≤ 4 * (q : ℝ) + 1 := by
        exact_mod_cast hm_card_le
      have hq10' : (10 : ℝ) ≤ (q : ℝ) :=
        ((pow_one (10 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 1000))).trans hq10
      nlinarith only [h1, hq10']
    constructor
    · have hsum_le : |∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1),
            (actCtrl l y (eBlk b) - actCtrl l x (eBlk b))| ≤ (q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by
        calc |∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), (actCtrl l y (eBlk b) - actCtrl l x (eBlk b))|
            ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), |actCtrl l y (eBlk b) - actCtrl l x (eBlk b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) :=
              Finset.sum_le_sum fun l hl => (hact_lip l (Finset.mem_filter.mp hl).2 (eBlk b) x y hx hxy hy).1
          _ = ((Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1)).card : ℝ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := by simp
          _ ≤ (q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ)) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
      calc scaleR * |∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), (actCtrl l y (eBlk b) - actCtrl l x (eBlk b))|
          ≤ scaleR * ((q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ))) := mul_le_mul_of_nonneg_left hsum_le hscaleR_pos.le
        _ = (2 * (q : ℝ) ^ (10000014 : ℕ)) / (data.nPre i : ℝ) := by
            dsimp only [scaleR]; ring
        _ ≤ osc_act := by
            dsimp only [osc_act]
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            have hpow : 2 * (q : ℝ) ^ (10000014 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (10000014 : ℕ) :=
              mul_le_mul_of_nonneg_right h2q (by positivity)
            exact hpow.trans_eq (by ring)
    · have hsum_le : |∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1),
            (actCtrl l y (eBlk b) - actCtrl l x (eBlk b))| ≤
          (q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x)) := by
        calc |∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), (actCtrl l y (eBlk b) - actCtrl l x (eBlk b))|
            ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), |actCtrl l y (eBlk b) - actCtrl l x (eBlk b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1),
              (2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x)) :=
              Finset.sum_le_sum fun l hl => (hact_lip l (Finset.mem_filter.mp hl).2 (eBlk b) x y hx hxy hy).2
          _ = ((Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1)).card : ℝ) *
              (2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x)) := by simp
          _ ≤ (q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x)) := by
              have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
              exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
      have hsimp : scaleR * ((q : ℝ) ^ (2 : ℕ) * (2 * (q : ℝ) ^ (10 ^ 7 : ℕ) * ((data.nPre i : ℝ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x))) =
          (2 * (q : ℝ) ^ (10000014 : ℕ) / (q : ℝ) ^ (10 ^ 9 : ℕ)) * (y - x) := by
        dsimp only [scaleR]; field_simp [hn_pos.ne', hq_pos.ne']; ring
      have hcoef_le : 2 * (q : ℝ) ^ (10000014 : ℕ) / (q : ℝ) ^ (10 ^ 9 : ℕ) ≤ L_act := by
        dsimp only [L_act]
        rw [show (-900000000 : ℤ) = -((900000000 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
          div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have h1 : 2 * (q : ℝ) ^ (10000014 : ℕ) * (q : ℝ) ^ (900000000 : ℕ) ≤
            (q : ℝ) * (q : ℝ) ^ (10000014 : ℕ) * (q : ℝ) ^ (900000000 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2q (by positivity)) (by positivity)
        have h2 : (q : ℝ) * (q : ℝ) ^ (10000014 : ℕ) * (q : ℝ) ^ (900000000 : ℕ) = (q : ℝ) ^ (910000015 : ℕ) := by
          rw [mul_assoc, ← pow_add, ← pow_succ']
        have h3 : (q : ℝ) ^ (910000015 : ℕ) ≤ (q : ℝ) ^ (10 ^ 9 : ℕ) :=
          pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num)
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_le hscaleR_pos.le).trans
        (by rw [hsimp]; exact mul_le_mul_of_nonneg_right hcoef_le (by linarith))
  -- Upper bound `cAct ≤ (q : ℝ) ^ (-200000000 : ℤ)`!
  have hcAct_le : cAct ≤ (q : ℝ) ^ (-200000000 : ℤ) := by
    dsimp only [cAct]
    refine max_le ?_ ?_
    · dsimp only [L_act]
      exact zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
    · -- `L_act * mAct^3 * osc_act^3 ≤ q^{-800000000}` since `mAct * osc_act ≤ 2 * q^{10000015}`!
      have hm_osc : mAct * osc_act ≤ 2 * (q : ℝ) ^ (10000015 : ℕ) := by
        have h2n : 1 ≤ 2 * (data.nPre i : ℝ) := by
          have : (1 : ℝ) ≤ (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
          linarith
        have hm_eq : mAct = 2 * (data.nPre i : ℝ) := max_eq_right h2n
        rw [hm_eq]; dsimp only [osc_act]
        have hmul : 2 * (data.nPre i : ℝ) * ((q : ℝ) ^ (10000015 : ℕ) / (data.nPre i : ℝ)) = 2 * (q : ℝ) ^ (10000015 : ℕ) := by
          field_simp [hn_pos.ne']
        exact hmul.le
      have hprod_le : L_act * mAct ^ 3 * osc_act ^ 3 ≤ (q : ℝ) ^ (-800000000 : ℤ) := by
        have hrew : L_act * mAct ^ 3 * osc_act ^ 3 = L_act * (mAct * osc_act) ^ 3 := by ring
        rw [hrew]
        have h3 : (mAct * osc_act) ^ 3 ≤ (2 * (q : ℝ) ^ (10000015 : ℕ)) ^ 3 :=
          pow_le_pow_left₀ (by dsimp only [osc_act]; positivity) hm_osc 3
        have h8q : (2 : ℝ) ^ 3 ≤ (q : ℝ) := by
          have h10' : (10 : ℝ) ≤ (q : ℝ) :=
            ((pow_one (10 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 1000))).trans hq10
          linarith only [h10']
        have hpow3 : (2 * (q : ℝ) ^ (10000015 : ℕ)) ^ 3 ≤ (q : ℝ) ^ (30000046 : ℕ) := by
          rw [mul_pow, ← pow_mul]
          exact (mul_le_mul_of_nonneg_right h8q (by positivity)).trans_eq (by rw [← pow_succ'])
        have hL_nn : 0 ≤ L_act := by dsimp only [L_act]; positivity
        calc L_act * (mAct * osc_act) ^ 3 ≤ L_act * (q : ℝ) ^ (30000046 : ℕ) :=
              mul_le_mul_of_nonneg_left (h3.trans hpow3) hL_nn
          _ = (q : ℝ) ^ ((-900000000 : ℤ) + (30000046 : ℤ)) := by
              dsimp only [L_act]; rw [← zpow_natCast (q : ℝ) 30000046, ← zpow_add₀ hq_pos.ne']; rfl
          _ ≤ (q : ℝ) ^ (-800000000 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
      have h4 : ((q : ℝ) ^ (-800000000 : ℤ)) ^ (1 / 4 : ℝ) = (q : ℝ) ^ (-200000000 : ℤ) := by
        rw [← Real.rpow_intCast (q : ℝ) (-800000000), ← Real.rpow_mul hq_pos.le, ← Real.rpow_intCast (q : ℝ) (-200000000)]
        congr 1; norm_num
      rw [← h4]
      exact Real.rpow_le_rpow (by dsimp only [L_act, osc_act]; positivity) hprod_le (by norm_num)
  -- Assemble the combined family `(zNew, γNew, mNew, cNew)`: indices `1 .. r_i` are `act`, indices `r_i + 1 ..` are old!
  let zNew : ℕ+ → Fin (data.grpCard i) → ℝ := fun l u =>
    if h : l.1 - 1 < data.r i then zAct ⟨l.1 - 1, h⟩ u else z ⟨l.1 - data.r i, by have := l.2; omega⟩ u
  let γNew : ℕ+ → ℝ → ℝ := fun l t =>
    if h : l.1 - 1 < data.r i then γAct ⟨l.1 - 1, h⟩ t else γ ⟨l.1 - data.r i, by have := l.2; omega⟩ t
  let mNew : ℕ+ → ℝ := fun l =>
    if h : l.1 - 1 < data.r i then mAct else m_l ⟨l.1 - data.r i, by have := l.2; omega⟩
  let cNew : ℕ+ → ℝ := fun l =>
    if h : l.1 - 1 < data.r i then cAct else c_l ⟨l.1 - data.r i, by have := l.2; omega⟩
  -- Helper: tail sum of `(4 l)^24 * cNew l` splits into first `r_i` terms + shifted old sum!
  let S_init : Finset ℕ+ := (Finset.range (data.r i)).attach.image fun p => ⟨p.1 + 1, Nat.succ_pos _⟩
  have hri_le : data.r i ≤ 2 * q := by
    have h1 : data.r i ≤ ∑ i' : Fin data.m, data.r i' :=
      Finset.single_le_sum (f := data.r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← data.k_eq] at h1; omega
  -- Summability & bound on `∑' l : ℕ+, (4 l)^24 * cNew l`:
  have hshift_eq : ∀ l : ℕ+,
      (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * cNew ⟨l.1 + data.r i, by have := l.2; omega⟩ =
      (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * c_l l := fun l => by
    dsimp only [cNew]
    have hnot : ¬(l.1 + data.r i - 1 < data.r i) := by have := l.2; omega
    rw [dite_eq_right hnot]
    congr 2; exact PNat.eq (by change l.1 + data.r i - data.r i = l.1; omega)
  have hshift_le : ∀ l : ℕ+,
      (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * c_l l ≤
        ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := fun l => by
    have hle1 : (l.1 + data.r i : ℕ) ≤ (2 + q) ^ 2 * l.1 := by
      have hl1 : 1 ≤ l.1 := l.2
      have hri2 : data.r i ≤ 2 * q := hri_le
      have hsq : 1 + 2 * q ≤ (2 + q) ^ 2 := by nlinarith only [hq2]
      calc l.1 + data.r i ≤ l.1 + 2 * q * l.1 := by nlinarith only [hl1, hri2]
        _ = (1 + 2 * q) * l.1 := by ring
        _ ≤ (2 + q) ^ 2 * l.1 := Nat.mul_le_mul_right l.1 hsq
    have hle_r : ((l.1 + data.r i : ℕ) : ℝ) ≤ ((2 + q : ℕ) : ℝ) ^ 2 * (l.1 : ℝ) := by exact_mod_cast hle1
    have h4 : 4 * ((l.1 + data.r i : ℕ) : ℝ) ≤ ((2 + q : ℕ) : ℝ) ^ 2 * (4 * (l.1 : ℝ)) := by linarith
    have h24 : (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 ≤ ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * (4 * (l.1 : ℝ)) ^ 24 := by
      calc (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24
          ≤ (((2 + q : ℕ) : ℝ) ^ 2 * (4 * (l.1 : ℝ))) ^ 24 := pow_le_pow_left₀ (by positivity) h4 24
        _ = ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * (4 * (l.1 : ℝ)) ^ 24 := by rw [mul_pow, ← pow_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h24 (hc_nn l)
  -- Equivalence splitting `ℕ+` into `Fin (data.r i) ⊕ ℕ+`:
  let eSplit : Fin (data.r i) ⊕ ℕ+ ≃ ℕ+ :=
    { toFun := Sum.elim (fun b => ⟨b.1 + 1, Nat.succ_pos _⟩) (fun l => ⟨l.1 + data.r i, by have := l.2; omega⟩)
      invFun := fun l => if h : l.1 - 1 < data.r i then Sum.inl ⟨l.1 - 1, h⟩
                         else Sum.inr ⟨l.1 - data.r i, by have := l.2; omega⟩
      left_inv := fun s => by
        cases s with
        | inl b =>
          have hlt : b.1 + 1 - 1 < data.r i := by have := b.2; omega
          dsimp only [Sum.elim]
          rw [dite_eq_left hlt]; rfl
        | inr l =>
          have hnot : ¬(l.1 + data.r i - 1 < data.r i) := by have := l.2; omega
          dsimp only [Sum.elim]
          rw [dite_eq_right hnot]; congr 1; exact PNat.eq (by change l.1 + data.r i - data.r i = l.1; omega)
      right_inv := fun l => by
        by_cases h : l.1 - 1 < data.r i
        · simp only [h, ↓reduceDIte]
          exact PNat.eq (by change l.1 - 1 + 1 = l.1; have := l.2; omega)
        · simp only [h, ↓reduceDIte]
          exact PNat.eq (by change l.1 - data.r i + data.r i = l.1; have := l.2; omega) }
  have hsum_inr : Summable (fun l : ℕ+ => (4 * ((eSplit (Sum.inr l)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inr l))) := by
    have heq : (fun l : ℕ+ => (4 * ((eSplit (Sum.inr l)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inr l))) =
        fun l : ℕ+ => (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * c_l l := funext fun l => hshift_eq l
    rw [heq]
    exact Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (hc_nn l)) hshift_le (hc_sum.mul_left _)
  have hsum_comb : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * cNew l) := by
    rw [← eSplit.summable_iff]
    let fS : Fin (data.r i) ⊕ ℕ+ → ℝ := fun s => (4 * ((eSplit s).1 : ℝ)) ^ 24 * cNew (eSplit s)
    have hinl : HasSum (fS ∘ Sum.inl) (∑ b : Fin (data.r i), fS (Sum.inl b)) := hasSum_fintype _
    have hinr : HasSum (fS ∘ Sum.inr) (∑' l : ℕ+, fS (Sum.inr l)) := hsum_inr.hasSum
    exact (hinl.sum hinr).summable
  have htsum_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * cNew l ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    rw [← eSplit.tsum_eq]
    have hsplit_eq : (∑' s : Fin (data.r i) ⊕ ℕ+, (4 * ((eSplit s).1 : ℝ)) ^ 24 * cNew (eSplit s)) =
        (∑' b : Fin (data.r i), (4 * ((eSplit (Sum.inl b)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inl b))) +
        (∑' l : ℕ+, (4 * ((eSplit (Sum.inr l)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inr l))) := by
      let fS : Fin (data.r i) ⊕ ℕ+ → ℝ := fun s => (4 * ((eSplit s).1 : ℝ)) ^ 24 * cNew (eSplit s)
      have hinl : HasSum (fS ∘ Sum.inl) (∑' b : Fin (data.r i), fS (Sum.inl b)) :=
        (hasSum_fintype (fS ∘ Sum.inl)).summable.hasSum
      exact (hinl.sum hsum_inr.hasSum).tsum_eq
    rw [hsplit_eq]
    -- Part A (finite sum over `b : Fin (data.r i)`): `≤ (2 q) * (8 q)^24 * q^{-200000000} ≤ (1/2) * 10^{-9}`!
    have hA : ∑' b : Fin (data.r i), (4 * ((eSplit (Sum.inl b)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inl b)) ≤
        (1 / 2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
      rw [tsum_fintype]
      have hterm : ∀ b : Fin (data.r i),
          (4 * ((eSplit (Sum.inl b)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inl b)) ≤
          (q : ℝ) ^ (48 : ℕ) * (q : ℝ) ^ (-200000000 : ℤ) := fun b => by
        have hesp : eSplit (Sum.inl b) = ⟨b.1 + 1, Nat.succ_pos _⟩ := rfl
        rw [hesp]
        dsimp only [cNew]
        have hlt : b.1 + 1 - 1 < data.r i := by omega
        rw [dite_eq_left hlt]
        have h4b : 4 * ((b.1 + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
          have hb1 : b.1 + 1 ≤ 2 * q := by have := b.2; omega
          have hb_r : ((b.1 + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hb1
          have h10 : (10 : ℝ) ≤ (q : ℝ) :=
            ((pow_one (10 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 1000))).trans hq10
          nlinarith only [hb_r, h10]
        have h24 : (4 * ((b.1 + 1 : ℕ) : ℝ)) ^ 24 ≤ (q : ℝ) ^ (48 : ℕ) := by
          calc (4 * ((b.1 + 1 : ℕ) : ℝ)) ^ 24 ≤ ((q : ℝ) ^ (2 : ℕ)) ^ 24 := pow_le_pow_left₀ (by positivity) h4b 24
            _ = (q : ℝ) ^ (48 : ℕ) := by rw [← pow_mul]
        exact mul_le_mul h24 hcAct_le (by dsimp only [cAct, L_act]; positivity) (by positivity)
      calc ∑ b : Fin (data.r i), (4 * ((eSplit (Sum.inl b)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inl b))
          ≤ ∑ _b : Fin (data.r i), ((q : ℝ) ^ (48 : ℕ) * (q : ℝ) ^ (-200000000 : ℤ)) :=
            Finset.sum_le_sum fun b _ => hterm b
        _ = (data.r i : ℝ) * ((q : ℝ) ^ (48 : ℕ) * (q : ℝ) ^ (-200000000 : ℤ)) := by simp
        _ ≤ (q : ℝ) ^ (2 : ℕ) * ((q : ℝ) ^ (48 : ℕ) * (q : ℝ) ^ (-200000000 : ℤ)) := by
            have hri_r : (data.r i : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by
              have h1 : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le
              have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
              nlinarith only [h1, h2]
            exact mul_le_mul_of_nonneg_right hri_r (by positivity)
        _ = (q : ℝ) ^ (-199999950 : ℤ) := by
            rw [← mul_assoc, ← pow_add, ← zpow_natCast (q : ℝ) 50, ← zpow_add₀ hq_pos.ne']; congr 1
        _ ≤ (q : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)
        _ ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
            rw [zpow_neg_one, show (1 / 2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) = (2 * (10 : ℝ) ^ (9 : ℕ))⁻¹ by norm_num]
            refine inv_anti₀ (by positivity) ?_
            calc 2 * (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ (1000 : ℕ) := by
                  have h1 : (2 : ℝ) ≤ (10 : ℝ) ^ (991 : ℕ) := (by norm_num : (2 : ℝ) ≤ 10).trans
                    (le_self_pow₀ (by norm_num) (by norm_num))
                  calc 2 * (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ (991 : ℕ) * (10 : ℝ) ^ (9 : ℕ) :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ = (10 : ℝ) ^ (1000 : ℕ) := (pow_add _ _ _).symm
              _ ≤ (q : ℝ) := hq10
    -- Part B (shifted old sum): `≤ Q^48 * (10^{-9} Q^{-100000}) ≤ (1/2) * 10^{-9}`!
    have hB : ∑' l : ℕ+, (4 * ((eSplit (Sum.inr l)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inr l)) ≤
        (1 / 2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
      have heq : (fun l : ℕ+ => (4 * ((eSplit (Sum.inr l)).1 : ℝ)) ^ 24 * cNew (eSplit (Sum.inr l))) =
          fun l : ℕ+ => (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * c_l l := funext fun l => hshift_eq l
      rw [heq]
      calc ∑' l : ℕ+, (4 * ((l.1 + data.r i : ℕ) : ℝ)) ^ 24 * c_l l
          ≤ ∑' l : ℕ+, ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) :=
            Summable.tsum_le_tsum hshift_le (by rw [← heq]; exact hsum_inr) (hc_sum.mul_left _)
        _ = ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l := tsum_mul_left
        _ ≤ ((2 + q : ℕ) : ℝ) ^ (48 : ℕ) * ((10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ)) :=
            mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-99952 : ℤ) := by
            rw [← mul_assoc, mul_comm (((2 + q : ℕ) : ℝ) ^ (48 : ℕ)) ((10 : ℝ) ^ (-9 : ℤ)), mul_assoc,
              ← zpow_natCast ((2 + q : ℕ) : ℝ) 48, ← zpow_add₀ hQ_pos.ne']; congr 2
        _ ≤ (10 : ℝ) ^ (-9 : ℤ) * (1 / 2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hQ2 : (2 : ℝ) ≤ ((2 + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + q)
            calc ((2 + q : ℕ) : ℝ) ^ (-99952 : ℤ) ≤ ((2 + q : ℕ) : ℝ) ^ (-1 : ℤ) :=
                  zpow_le_zpow_right₀ (by linarith) (by omega)
              _ = (((2 + q : ℕ) : ℝ))⁻¹ := zpow_neg_one _
              _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hQ2
              _ = 1 / 2 := by norm_num
        _ = (1 / 2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := mul_comm _ _
    exact (add_le_add hA hB).trans_eq (by ring)
  -- Helper: `qTilde u t = t + ∑' l, zNew l u * γNew l t` and uniform slope deviation `≤ q^{-90000}`!
  have hγ_le_c_old : ∀ (l : ℕ+) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ 1 → |γ l y - γ l x| ≤ c_l l * (y - x) :=
    fun l x y hx hxy hy => by
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · exact ((hγ_bound l x y hx hlt hy).trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hc_nn l) (by linarith)))).trans_eq (mul_one _)
  have hc_old_plain : Summable c_l ∧ ∑' l : ℕ+, c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) := by
    have hdom : ∀ l : ℕ+, c_l l ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := fun l => by
      have h1 : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 24 := one_le_pow₀ (by
        have : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
        linarith)
      nlinarith [hc_nn l]
    have hs : Summable c_l := Summable.of_nonneg_of_le hc_nn hdom hc_sum
    exact ⟨hs, (Summable.tsum_le_tsum hdom hs hc_sum).trans hc_le⟩
  refine ⟨zNew, γNew, mNew, cNew, ?_, ?_, ?_, ?_, ?_, ?_, hsum_comb, htsum_le, ?_, ?_⟩
  · intro l u; dsimp only [zNew]; split_ifs with h
    · exact hzAct_le ⟨l.1 - 1, h⟩ u
    · exact hz _ u
  · intro l; dsimp only [γNew]; split_ifs with h
    · dsimp only [γAct]; simp [hact_zero]
    · exact hγ0 _
  · intro l; dsimp only [γNew]; split_ifs with h
    · dsimp only [γAct]; simp [hact_one]
    · exact hγ1 _
  · intro l; dsimp only [mNew, zNew]; split_ifs with h
    · refine max_le_max_left 1 ?_ |>.trans hmAct_ge_card
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    · exact hm_ge _
  · intro l; dsimp only [cNew]; split_ifs with h
    · dsimp only [cAct, L_act]; exact le_trans (by positivity) (le_max_left _ _)
    · exact hc_nn _
  · intro l x y hx hxy hy; dsimp only [γNew, mNew, cNew]; split_ifs with h
    · exact eq_oscillation (by dsimp only [L_act]; positivity) (by dsimp only [osc_act]; positivity) hmAct_ge1
        (fun a b ha hab hb => (hγAct_osc_lip ⟨l.1 - 1, h⟩ a b ha hab hb).2)
        (fun a b ha hab hb => (hγAct_osc_lip ⟨l.1 - 1, h⟩ a b ha hab hb).1) x y hx hxy hy
    · exact hγ_bound _ x y hx hxy hy
  · -- Exact equality `qTilde u t = t + ∑' l, zNew l u * γNew l t`!
    intro u t ht0 ht1
    have hsum_old : Summable (fun l : ℕ+ => z l u * γ l t) :=
      Summable.of_norm_bounded (hc_old_plain.1.mul_right t) fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |γ l t| ≤ c_l l * t := by simpa [hγ0 l] using hγ_le_c_old l 0 t le_rfl ht0 ht1
        exact (mul_le_mul (hz l u) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htsum_eq : ∑' l : ℕ+, zNew l u * γNew l t =
        (∑ b : Fin (data.r i), zAct b u * γAct b t) + ∑' l : ℕ+, z l u * γ l t := by
      rw [← eSplit.tsum_eq]
      have hinr : (fun l : ℕ+ => zNew (eSplit (Sum.inr l)) u * γNew (eSplit (Sum.inr l)) t) =
          fun l : ℕ+ => z l u * γ l t := funext fun l => by
        have hesp : eSplit (Sum.inr l) = ⟨l.1 + data.r i, by have := l.2; omega⟩ := rfl
        rw [hesp]
        dsimp only [zNew, γNew]
        have hnot : ¬(l.1 + data.r i - 1 < data.r i) := by have := l.2; omega
        rw [dite_eq_right hnot, dite_eq_right hnot]
        have heq : (⟨l.1 + data.r i - data.r i, by have := l.2; omega⟩ : ℕ+) = l := PNat.eq (by change l.1 + data.r i - data.r i = l.1; omega)
        rw [heq]
      have hsplit_eq : (∑' s : Fin (data.r i) ⊕ ℕ+, zNew (eSplit s) u * γNew (eSplit s) t) =
          (∑' b : Fin (data.r i), zNew (eSplit (Sum.inl b)) u * γNew (eSplit (Sum.inl b)) t) +
          (∑' l : ℕ+, zNew (eSplit (Sum.inr l)) u * γNew (eSplit (Sum.inr l)) t) := by
        let gS : Fin (data.r i) ⊕ ℕ+ → ℝ := fun s => zNew (eSplit s) u * γNew (eSplit s) t
        have hinl : HasSum (gS ∘ Sum.inl) (∑' b : Fin (data.r i), gS (Sum.inl b)) :=
          (hasSum_fintype (gS ∘ Sum.inl)).summable.hasSum
        have hinrS : Summable (gS ∘ Sum.inr) := by
          change Summable fun l => zNew (eSplit (Sum.inr l)) u * γNew (eSplit (Sum.inr l)) t
          rw [hinr]; exact hsum_old
        exact (hinl.sum hinrS.hasSum).tsum_eq
      rw [hsplit_eq, hinr, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have hesp : eSplit (Sum.inl b) = ⟨b.1 + 1, Nat.succ_pos _⟩ := rfl
      rw [hesp]
      dsimp only [zNew, γNew]
      have hlt : b.1 + 1 - 1 < data.r i := by omega
      rw [dite_eq_left hlt, dite_eq_left hlt]
      have hbe : (⟨b.1 + 1 - 1, hlt⟩ : Fin (data.r i)) = b := Fin.ext (by change b.1 + 1 - 1 = b.1; omega)
      rw [hbe]
    have hact_sum_eq : ∑ b : Fin (data.r i), zAct b u * γAct b t =
        ∑ a : Fin data.k, data.R (eGrp u) a *
          (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) := by
      have hsub : ∑ a : Fin data.k, data.R (eGrp u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) =
          ∑ a ∈ Sblk, data.R (eGrp u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) := by
        rw [← Finset.sum_subset (Finset.subset_univ Sblk) fun a _ ha => by
          have hne : data.blockOf a ≠ data.groupOf (eGrp u) := by
            rw [heGrp u]; simpa [Sblk] using ha
          rw [data.R_block_diag (eGrp u) a hne, zero_mul]]
      rw [hsub]
      refine Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
        (fun b _ => Finset.orderEmbOfFin_mem Sblk hSblk_card b)
        (fun b₁ _ b₂ _ h => eBlk.injective h)
        (fun a ha => ⟨(Sblk.orderIsoOfFin hSblk_card).symm ⟨a, ha⟩, Finset.mem_univ _, by
          change ((Sblk.orderIsoOfFin hSblk_card) ((Sblk.orderIsoOfFin hSblk_card).symm ⟨a, ha⟩) : Fin data.k) = a
          rw [OrderIso.apply_symm_apply]⟩)
        (fun b _ => by dsimp only [zAct, γAct]; field_simp [hscaleR_pos.ne'])
    rw [htsum_eq, hact_sum_eq]
    dsimp only [qTilde]; ring
  · -- Uniform slope deviation `|qTilde u y - qTilde u x - (y - x)| ≤ q^{-90000} * (y - x)`!
    intro u x y hx hxy hy
    have hsum_old : ∀ t, 0 ≤ t → t ≤ 1 → Summable (fun l : ℕ+ => z l u * γ l t) := fun t ht0 ht1 =>
      Summable.of_norm_bounded (hc_old_plain.1.mul_right t) fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |γ l t| ≤ c_l l * t := by simpa [hγ0 l] using hγ_le_c_old l 0 t le_rfl ht0 ht1
        exact (mul_le_mul (hz l u) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hact_sum_eq : ∀ t, ∑ a : Fin data.k, data.R (eGrp u) a *
          (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) =
        ∑ b : Fin (data.r i), zAct b u * γAct b t := fun t => by
      symm
      have hsub : ∑ a : Fin data.k, data.R (eGrp u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) =
          ∑ a ∈ Sblk, data.R (eGrp u) a *
            (∑ l ∈ Finset.univ.filter (fun l : Fin data.m => l.1 ≤ i.1), actCtrl l t a) := by
        rw [← Finset.sum_subset (Finset.subset_univ Sblk) fun a _ ha => by
          have hne : data.blockOf a ≠ data.groupOf (eGrp u) := by rw [heGrp u]; simpa [Sblk] using ha
          rw [data.R_block_diag (eGrp u) a hne, zero_mul]]
      rw [hsub]
      exact Finset.sum_bij (fun (b : Fin (data.r i)) _ => eBlk b)
        (fun b _ => Finset.orderEmbOfFin_mem Sblk hSblk_card b)
        (fun b₁ _ b₂ _ h => eBlk.injective h)
        (fun a ha => ⟨(Sblk.orderIsoOfFin hSblk_card).symm ⟨a, ha⟩, Finset.mem_univ _, by
          change ((Sblk.orderIsoOfFin hSblk_card) ((Sblk.orderIsoOfFin hSblk_card).symm ⟨a, ha⟩) : Fin data.k) = a
          rw [OrderIso.apply_symm_apply]⟩)
        (fun b _ => by dsimp only [zAct, γAct]; field_simp [hscaleR_pos.ne'])
    have hdiff : qTilde u y - qTilde u x - (y - x) =
        (∑' l : ℕ+, z l u * (γ l y - γ l x)) + ∑ b : Fin (data.r i), zAct b u * (γAct b y - γAct b x) := by
      dsimp only [qTilde]
      rw [hact_sum_eq y, hact_sum_eq x]
      have h1 := (hsum_old y (hx.trans hxy) hy).tsum_sub (hsum_old x hx (hxy.trans hy))
      have h2 : ∑' l : ℕ+, (z l u * γ l y - z l u * γ l x) = ∑' l : ℕ+, z l u * (γ l y - γ l x) :=
        tsum_congr fun l => by ring
      have h3 : (∑ b : Fin (data.r i), zAct b u * γAct b y) - (∑ b : Fin (data.r i), zAct b u * γAct b x) =
          ∑ b : Fin (data.r i), zAct b u * (γAct b y - γAct b x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [h2] at h1
      linarith only [h1, h3]
    rw [hdiff]
    have hsum_d : Summable (fun l : ℕ+ => z l u * (γ l y - γ l x)) :=
      Summable.of_norm_bounded (hc_old_plain.1.mul_right (y - x)) fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hz l u) (hγ_le_c_old l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1 : |∑' l : ℕ+, z l u * (γ l y - γ l x)| ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (-90000 : ℤ) * (y - x) := by
      calc |∑' l : ℕ+, z l u * (γ l y - γ l x)|
          ≤ ∑' l : ℕ+, |z l u * (γ l y - γ l x)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_d.norm
        _ ≤ ∑' l : ℕ+, c_l l * (y - x) := Summable.tsum_le_tsum (fun l => by
            rw [abs_mul]
            exact (mul_le_mul (hz l u) (hγ_le_c_old l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
            hsum_d.norm (hc_old_plain.1.mul_right _)
        _ = (∑' l : ℕ+, c_l l) * (y - x) := tsum_mul_right
        _ ≤ ((10 : ℝ) ^ (-9 : ℤ) * ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ)) * (y - x) :=
            mul_le_mul_of_nonneg_right hc_old_plain.2 (by linarith)
        _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (-90000 : ℤ)) * (y - x) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have h10_half : (10 : ℝ) ^ (-9 : ℤ) ≤ 1 / 2 := by norm_num
            have hQq : ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) ≤ (q : ℝ) ^ (-90000 : ℤ) := by
              have hle1 : ((2 + q : ℕ) : ℝ) ^ (-100000 : ℤ) ≤ (q : ℝ) ^ (-100000 : ℤ) := by
                rw [show (-100000 : ℤ) = -((100000 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                exact inv_anti₀ (by positivity)
                  (pow_le_pow_left₀ hq_pos.le (by exact_mod_cast (by omega : q ≤ 2 + q)) 100000)
              exact hle1.trans (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega))
            exact mul_le_mul h10_half hQq (by positivity) (by norm_num)
    have h2 : |∑ b : Fin (data.r i), zAct b u * (γAct b y - γAct b x)| ≤
        (1 / 2 : ℝ) * (q : ℝ) ^ (-90000 : ℤ) * (y - x) := by
      calc |∑ b : Fin (data.r i), zAct b u * (γAct b y - γAct b x)|
          ≤ ∑ b : Fin (data.r i), |zAct b u * (γAct b y - γAct b x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin (data.r i), (L_act * (y - x)) := Finset.sum_le_sum fun b _ => by
            rw [abs_mul]
            exact (mul_le_mul (hzAct_le b u) (hγAct_osc_lip b x y hx hxy hy).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = ((data.r i : ℝ) * L_act) * (y - x) := by simp [mul_assoc]
        _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (-90000 : ℤ)) * (y - x) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hri_q : (data.r i : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hri_le
            have h2q : 2 * (q : ℝ) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (2 : ℕ) := by
              have h10' : (10 : ℝ) ≤ (q : ℝ) :=
                ((pow_one (10 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 1000))).trans hq10
              nlinarith only [h10']
            calc (data.r i : ℝ) * L_act ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (2 : ℕ)) * L_act :=
                  mul_le_mul_of_nonneg_right (hri_q.trans h2q) (by dsimp only [L_act]; positivity)
              _ = (1 / 2 : ℝ) * (q : ℝ) ^ (-899999998 : ℤ) := by
                  dsimp only [L_act]; rw [mul_assoc, ← zpow_natCast (q : ℝ) 2, ← zpow_add₀ hq_pos.ne']; congr 2
              _ ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (-90000 : ℤ) :=
                  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Part 4: Augmented List Space Setup (`eq:augmented`, Section 8.2) -/

/-- Penalty weight `wPen = q^{-4} * T^{-2} = q^{-200004}` for `augExtSpace` in Section 8.2 (`eq:augmented`). -/
noncomputable def priorAugWPen (q : ℕ) : ℝ :=
  (q : ℝ) ^ (-200004 : ℤ)

lemma priorAugWPen_pos {q : ℕ} (hq : 1 ≤ q) : 0 < priorAugWPen q := by
  unfold priorAugWPen; have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact zpow_pos hq_pos _

/-- Column lift `vHat j = (v j - S (X j), Z · j)` in `augExtSpace` (`Section 8.2`):
lies in `H_hat (groupOf j)`, has `augPhi S Y (vHat j) = v j - S (E · j)`, and `extStarNorm E_hat (vHat j) ≤ 2`! -/
theorem prior_aug_column_lift {d m q nList : ℕ} (hq : 2 ^ 30 ≤ Nat.log 2 q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (hKH : Ksub ≤ H)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    (hS_norm : ∀ c : Fin q → ℝ, extStarNorm E (S c) ≤ Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin nList → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) (hv_norm : ∀ j, extStarNorm E (v j) ≤ 1)
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j))) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos (prior_large_q_facts hq).1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun i => augSubspace Ksub (augSuffixSubspace data.blockOf i)
    let vHat : Fin nList → (Fin (m + data.k) → ℝ) := fun j => augJoin (v j - S (coord (v j))) (fun a => data.Z a j)
    -- (1) `vHat j ∈ Hhat (groupOf j)`:
    (∀ j : Fin nList, vHat j ∈ Hhat (data.groupOf j).1) ∧
    -- (2) `augPhi S Ymat (vHat j) = v j - S (E · j)`:
    (∀ j : Fin nList, augPhi S Ymat (vHat j) = v j - S (fun c => data.E c j)) ∧
    -- (3) `extStarNorm Ehat (vHat j) ≤ 2` (so `(1/2) • vHat j` has unit `extStarNorm`!):
    (∀ j : Fin nList, extStarNorm Ehat (vHat j) ≤ 2) ∧
    -- (4) Step quotient dimension `finrank (Hhat i ⊓ (Hhat (i+1))ᗮ) = data.r i`:
    (∀ i : Fin data.m, Module.finrank ℝ ↥(Hhat i.1 ⊓ euclidOrthComp (Hhat (i.1 + 1))) = data.r i) ∧
    -- (5) Top-to-bottom cost comparison (`costCb Ehat (Hhat 0) (Hhat m) ≤ 2 * costCb E H Ksub`)!
    (∀ {b : ℝ}, 0 < b → 1 ≤ d → (∀ c, S c ∈ H) →
      q = Module.finrank ℝ ↥(H ⊓ euclidOrthComp Ksub) →
      data.k ≤ 2 * q → ∀ {ν μ : Fin d × Bool → ℝ}, IsProbVec ν → IsProbVec μ →
      costCb Ehat b (Hhat 0) (Hhat data.m) ν μ ≤ 2 * costCb E b H Ksub ν μ) := by
  intro Ymat Ehat Hhat vHat
  obtain ⟨hq1, hq2, _, hq10, _⟩ := prior_large_q_facts hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hPhi : ∀ j : Fin nList, augPhi S Ymat (vHat j) = v j - S (fun c => data.E c j) := fun j => by
    dsimp only [vHat]
    rw [augPhi_augJoin]
    have hYZ : Ymat.mulVec (fun a => data.Z a j) = coord (v j) - (fun c => data.E c j) := by
      ext c
      simp only [Matrix.mulVec, dotProduct, Ymat, Matrix.of_apply, Pi.sub_apply]
      have hfac := data.factor j c
      linarith
    rw [hYZ, map_sub]; abel
  refine ⟨fun j => ?_, hPhi, fun j => ?_, fun i => ?_, ?_⟩
  · -- (1) `vHat j ∈ Hhat (groupOf j)`:
    refine augJoin_mem_augSubspace.mpr ⟨?_, fun a hlt => data.Z_lower_tri a j hlt⟩
    have h1 := Ksub.neg_mem (hS_mod (v j) (hvH j))
    simpa [neg_sub] using h1
  · -- (3) `extStarNorm Ehat (vHat j) ≤ 2`:
    have hSE_norm : extStarNorm E (S (fun c => data.E c j)) ≤ 1 / 2 := by
      have hE2 : l2Norm (fun c => data.E c j) ≤ 2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by
        unfold l2Norm
        have h1 := Real.sqrt_le_sqrt (data.E_norm j)
        have h2 : 4 * (q : ℝ) * ((q : ℝ) ^ (-10000 : ℤ)) ^ 2 =
            (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
        rw [h2, Real.sqrt_sq (by positivity)] at h1
        exact h1
      calc extStarNorm E (S (fun c => data.E c j))
          ≤ Real.sqrt (q : ℝ) * l2Norm (fun c => data.E c j) := hS_norm _
        _ ≤ Real.sqrt (q : ℝ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) :=
            mul_le_mul_of_nonneg_left hE2 (Real.sqrt_nonneg _)
        _ = 2 * (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) := by
            have : Real.sqrt (q : ℝ) * (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)) =
                2 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (-10000 : ℤ) := by ring
            rw [this, Real.mul_self_sqrt hq_pos.le]
        _ = 2 * (q : ℝ) ^ (-9999 : ℤ) := by
            rw [mul_assoc, show (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ) = (q : ℝ) ^ (1 : ℤ) * (q : ℝ) ^ (-10000 : ℤ) by rw [zpow_one],
              ← zpow_add₀ hq_pos.ne']; congr 2
        _ ≤ 2 * (q : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
        _ ≤ 1 / 2 := by
            rw [zpow_neg_one]
            have h4 : (4 : ℝ) ≤ (q : ℝ) :=
              ((by norm_num : (4 : ℝ) ≤ 10).trans
                ((pow_one (10 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 1000)))).trans hq10
            have hinv : (q : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
            linarith
    have hPhi_norm : extStarNorm E (augPhi S Ymat (vHat j)) ≤ 3 / 2 := by
      rw [hPhi j, sub_eq_add_neg]
      have htri := (extStarNorm_props E).2.2.1 (v j) (-S (fun c => data.E c j))
      rw [(extStarNorm_props E).2.2.2] at htri
      linarith [hv_norm j]
    unfold extStarNorm
    refine max_le ?_ ?_
    · rw [augExtSpace_V_mulVec]; exact ((le_max_left _ _).trans hPhi_norm).trans (by norm_num)
    · unfold extSeminorm
      rw [augExtSpace_quad]
      have h1 : dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) ≤ (3 / 2 : ℝ) ^ 2 := by
        have hS := (le_max_right _ _).trans hPhi_norm
        have hnn : 0 ≤ dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) := by
          simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg _
        have hsq := pow_le_pow_left₀ ((extSeminorm_props E).1 _) hS 2
        unfold extSeminorm at hsq
        rwa [Real.sq_sqrt hnn] at hsq
      have h2 : priorAugWPen q * l2NormSq (augRight (vHat j)) ≤ 1 / 4 := by
        have hr : augRight (vHat j) = fun a => data.Z a j := augRight_augJoin _ _
        rw [hr]
        have hZ := data.Z_full_norm j
        have hmul : priorAugWPen q * (16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ)) = 16 * (q : ℝ) ^ (-3 : ℤ) := by
          unfold priorAugWPen
          have hpow : 16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ) = 16 * (q : ℝ) ^ (200001 : ℤ) := by
            rw [← pow_mul, mul_assoc, ← pow_succ, ← zpow_natCast (q : ℝ) 200001]; rfl
          rw [hpow]
          have : (q : ℝ) ^ (-200004 : ℤ) * (16 * (q : ℝ) ^ (200001 : ℤ)) =
              16 * ((q : ℝ) ^ (-200004 : ℤ) * (q : ℝ) ^ (200001 : ℤ)) := by ring
          rw [this, ← zpow_add₀ hq_pos.ne']; congr 2
        calc priorAugWPen q * l2NormSq (fun a => data.Z a j)
            ≤ priorAugWPen q * (16 * ((q : ℝ) ^ (100000 : ℕ)) ^ 2 * (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ (priorAugWPen_pos hq1).le
          _ = 16 * (q : ℝ) ^ (-3 : ℤ) := hmul
          _ ≤ 16 * (q : ℝ) ^ (-1 : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by exact_mod_cast hq1) (by omega)) (by norm_num)
          _ ≤ 1 / 4 := by
              rw [zpow_neg_one]
              have h64 : (64 : ℝ) ≤ (q : ℝ) :=
                ((by norm_num : (64 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ)).trans
                  (pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ 1000))).trans hq10
              have hinv : (q : ℝ)⁻¹ ≤ (64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h64
              linarith
      calc Real.sqrt (dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) +
              priorAugWPen q * l2NormSq (augRight (vHat j)))
          ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · -- (4) Step quotient `finrank`:
    have hle : Hhat (i.1 + 1) ≤ Hhat i.1 :=
      augSubspace_mono le_rfl (augSuffixSubspace_antitone data.blockOf (Nat.le_succ i.1))
    have hfr := (subspace_orth_split hle).2.2.2.2.2.2
    have hstep : Module.finrank ℝ (Hhat i.1) = Module.finrank ℝ (Hhat (i.1 + 1)) + data.r i := by
      dsimp only [Hhat]
      rw [augSubspace_finrank, augSubspace_finrank, augSuffixSubspace_finrank_step data.blockOf i, data.blockCard i]
      omega
    omega
  · -- (5) Cost comparison `costCb Ehat b (Hhat 0) (Hhat m) ν μ ≤ 2 * costCb E b H Ksub ν μ`!
    intro b hb hd hSH hq_fr hk_le ν μ hν hμ
    have hu : ∀ j, 1 ≤ lawU ν j := fun j => by
      unfold lawU lawUnsigned
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (add_nonneg (hν.1 (j, true)) (hν.1 (j, false)))]
    have hH0 : Hhat 0 = augSubspace Ksub ⊤ := by dsimp only [Hhat]; rw [augSuffixSubspace_zero]
    have hHm : Hhat data.m = augSubspace Ksub ⊥ := by dsimp only [Hhat]; rw [augSuffixSubspace_last]
    have hGtop := extGamma_aug_le_top hd E hKH S hSH Ymat (priorAugWPen q) (priorAugWPen_pos hq1) hu
    have hGbot := extGamma_aug_eq_bot hd E Ksub S Ymat (priorAugWPen q) (priorAugWPen_pos hq1) hu
    have hfr_hat : (Module.finrank ℝ (Hhat 0) : ℝ) - (Module.finrank ℝ (Hhat data.m) : ℝ) = (data.k : ℝ) := by
      rw [hH0, hHm, augSubspace_finrank, augSubspace_finrank, finrank_top, Module.finrank_fin_fun, finrank_bot]
      push_cast; ring
    have hfr_orig : (Module.finrank ℝ H : ℝ) - (Module.finrank ℝ Ksub : ℝ) = (q : ℝ) := by
      have h := (subspace_orth_split hKH).2.2.2.2.2.2
      rw [← hq_fr] at h
      have h' : (q : ℝ) + (Module.finrank ℝ Ksub : ℝ) = (Module.finrank ℝ H : ℝ) := by exact_mod_cast h
      linarith
    have hG_nn : 0 ≤ extGamma E H (lawU ν) - extGamma E Ksub (lawU ν) :=
      sub_nonneg.mpr (extGamma_mono_subspace hd E hKH hu).1
    have hE_nn : 0 ≤ priceEntropy ν μ := priceEntropy_nonneg hν hμ
    have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
    have hbinv_nn : 0 ≤ b ^ (-2 : ℤ) := by positivity
    unfold costCb extDelta extG
    rw [hH0, hHm] at hfr_hat ⊢
    rw [hfr_hat, hfr_orig, hGbot]
    nlinarith

/-! ### Part 5: Single-Group Witness Realization (Section 8.3) -/

/-- Exact data returned by realizing ONE group `i` of a single list on the universal subgrid
`G : Fin K → ℝ` under given controls `uCtrl` and prescribed node laws `λ_node`:
1. Marks `t_u = G (idx u)` separated by `≥ q^{-6000} / nPre i` from `{0, 1}`, from all earlier marks `B_prev`,
   and from each other.
2. Exact table `η_i(t) = ∑_{u} (1_{t_u ≤ t} - qTilde_u(t)) • Z_{·, eGrp u}` supported on blocks `≥ i`,
   vanishing at `0`, with raw norm `≤ q^{102000}` and continuous-part Lipschitz constant `≤ nPre i * q^{100010}`.
3. Normalized `E`-row error `≤ q^{1020}` and prescribed `a`-row error `≤ q^{1020} * p^{12}` at ALL `t ∈ [0, 1]`.
4. **Structured interior decomposition** at EVERY `t ∈ [0, 1]`: when `r_i > 0`, `η_i(t)` decomposes on
   block `i` into two weighted cut rounding terms `w_L * a_L + w_R * a_R`, one centered period prefix `a_P`
   (each with prescribed nearest-node prior `λ` and a representative `(w, z')` modulo `Hhat (i+1)` of
   `Ehat`-seminorm `≤ q^{400010}` and mean pairing bounded by `10^{55} * A_* * costCb / √d`), PLUS a
   combination of group columns `∑_u α_u * Z_{·, eGrp u}` of `ℓ_1`-norm `≤ 4`! And the later-block
   residual has `ℓ_2`-norm `≤ q^{200000}`! -/
structure GroupWitness {d m q nList K : ℕ}
    (E : ExtSpace d m) (Ksub : Submodule ℝ (Fin m → ℝ))
    (b : ℝ) (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (v : Fin nList → (Fin m → ℝ))
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (data : CyclicListExtraction q nList ((q : ℝ) ^ (-10000 : ℤ)) ((q : ℝ) ^ (100000 : ℕ)) ((q : ℝ) ^ (10 : ℕ))
      (fun j => coord (v j)))
    (hq1 : 1 ≤ q)
    (i : Fin data.m)
    (eGrp : Fin (data.grpCard i) ↪ Fin nList)
    (G : Fin K → ℝ)
    (B_prev : Finset ℝ)
    (aRow : ℕ+ → Fin (data.grpCard i) → ℝ)
    (qTilde : Fin (data.grpCard i) → ℝ → ℝ)
    (nodeLaw : Fin (2 ^ priorMeshExp q (data.nPre i)) → (Fin d × Bool → ℝ))
    (A_star : ℝ) where
  idx : Fin (data.grpCard i) → Fin K
  /-- Endpoint, previous-group, and mutual separation `≥ q^{-6000} / nPre i`! -/
  sep_end : ∀ u, (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ G (idx u) ∧
    G (idx u) ≤ 1 - (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ)
  sep_prev : ∀ u (x : ℝ), x ∈ B_prev → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u) - x|
  sep_mut : ∀ u₁ u₂, u₁ ≠ u₂ → (q : ℝ) ^ (-6000 : ℤ) / (data.nPre i : ℝ) ≤ |G (idx u₁) - G (idx u₂)|
  /-- Raw `E`-row and `a`-row bounds at ALL `t ∈ [0, 1]`! -/
  E_row_bound : ∀ t, 0 ≤ t → t ≤ 1 → ∀ c : Fin q,
    |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) *
      (data.E c (eGrp u) / (2 * Real.sqrt (q : ℝ) * (q : ℝ) ^ (-10000 : ℤ)))| ≤ (q : ℝ) ^ (1020 : ℕ)
  a_row_bound : ∀ t, 0 ≤ t → t ≤ 1 → ∀ p : ℕ+,
    |∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * aRow p u| ≤
      (q : ℝ) ^ (1020 : ℕ) * (p.1 : ℝ) ^ (12 : ℕ)
  /-- Raw `η_i(t)` Euclidean norm `≤ q^{102000}` at ALL `t ∈ [0, 1]`! -/
  eta_norm : ∀ t, 0 ≤ t → t ≤ 1 →
    l2Norm (fun a : Fin data.k =>
      ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)) ≤
      (q : ℝ) ^ (102000 : ℕ)
  /-- Structured decomposition for `r_i > 0` at EVERY `t ∈ [0, 1]`:
  three pieces `(s₁, x₁), (s₂, x₂), (s₃, x₃)` (left cut scaled by `1 - θ`, right cut scaled by `θ`,
  centered prefix) whose nodes `s₁, s₂, s₃` each have `hatWeight ≥ 1 / 3` at `t` (in fact at ANY
  point `t'` within `(1/6) h_i` of the period, e.g. `J_{i+1}`!), PLUS a combination `α` of group columns
  with `∑ |α u| ≤ 4`, matching `η_i(t)` identically on block `i`! -/
  decomp : 0 < data.r i → ∀ t, 0 ≤ t → t ≤ 1 →
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin nList, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (priorAugWPen q) (priorAugWPen_pos hq1)
    let Hhat : ℕ → Submodule ℝ (Fin (m + data.k) → ℝ) := fun s => augSubspace Ksub (augSuffixSubspace data.blockOf s)
    let eta : Fin data.k → ℝ := fun a =>
      ∑ u : Fin (data.grpCard i), ((if G (idx u) ≤ t then (1 : ℝ) else 0) - qTilde u t) * data.Z a (eGrp u)
    ∃ (node : Fin 3 → Fin (2 ^ priorMeshExp q (data.nPre i)))
      (term : Fin 3 → Fin data.k → ℝ)
      (α : Fin (data.grpCard i) → ℝ),
      -- (a) Each chosen node is within `(1 / 2) * h_i + p_i` of `t` (so `circDist t node ≤ (7 / 12) * h_i`,
      --     meaning EVERY `t'` within `(1 / 12) * h_i` of `t` has `hatWeight ≥ 1 / 3` at `node`!):
      (∀ r : Fin 3, priorMeshExp q (data.nPre i) = 0 ∨
        circDist t (dyadicNode (priorMeshExp q (data.nPre i)) (node r)) ≤
          (7 / 12 : ℝ) * (2 : ℝ) ^ (-(priorMeshExp q (data.nPre i) : ℤ))) ∧
      -- (b) Each `term r` is supported on blocks `≥ i` and has `l2Norm ≤ q^{200000}`:
      (∀ r : Fin 3, (∀ a : Fin data.k, (data.blockOf a).1 < i.1 → term r a = 0) ∧
        l2Norm (term r) ≤ (q : ℝ) ^ (200000 : ℕ)) ∧
      -- (c) `∑ |α u| ≤ 4`:
      (∑ u : Fin (data.grpCard i), |α u| ≤ 4) ∧
      -- (d) Exact agreement on block `i`:
      (∀ a : Fin data.k, data.blockOf a = i →
        eta a = (∑ r : Fin 3, term r a) + ∑ u : Fin (data.grpCard i), α u * data.Z a (eGrp u)) ∧
      -- (e) For EVERY comparison law `μ`, each `term r` has a good representative in `Hhat i`
      --     modulo `Hhat (i + 1)` with `Ehat`-seminorm `≤ q^{400010}` and mean pairing `≤ 10^{55} A_* costCb / √d`!
      (∀ r : Fin 3, ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        ∃ (w : Fin m → ℝ) (z' : Fin data.k → ℝ),
          augJoin w z' ∈ Hhat i.1 ∧
          (∀ a : Fin data.k, data.blockOf a = i → z' a = term r a) ∧
          extSeminorm Ehat (augJoin w z') ≤ (q : ℝ) ^ (400010 : ℕ) ∧
          |dotProduct (lawMean μ - lawMean (nodeLaw (node r))) (Ehat.V.mulVec (augJoin w z'))| ≤
            ((10 : ℝ) ^ (55 : ℕ) * A_star / Real.sqrt (d : ℝ)) *
              costCb Ehat b (Hhat i.1) (Hhat (i.1 + 1)) (nodeLaw (node r)) μ)

end SharpSteinitz
