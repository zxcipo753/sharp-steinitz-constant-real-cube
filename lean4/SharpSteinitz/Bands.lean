module

public import SharpSteinitz.ExtractExt
public import SharpSteinitz.PriorAux

@[expose] public section

/-!
# Section 9 (`Bands`): Scale Hierarchy, Two-Class Extraction Rank Bound, Windows/Bands/Dyadic Meshes, and Subdivision Tree Counting

Formalizes Section 9 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
1. **Scale parameters (`eq:parameters`) & asymptotic hierarchy (`eq:hierarchy`)**:
   `bandL`, `bandT`, `bandM`, `bandW`, `bandB`, `bandD`, `bandP`, `bandEps` above the explicit
   starting threshold `IsLargeBandDim q := 10000 ≤ Nat.log 2 (bandL q)` (i.e., `L ≥ 2^{10000}`),
   proving all dominance relations (`q^C ≪ T`, `T^C ≪ M`, `M^{C W} ≪ D(q)`, `D(r)^C ≪ q` for
   `1 ≤ r ≤ 2 B`, `2 B < q^{1/4}`, and `bandL r ≤ bandL q / 2`).
2. **Two-class rank budget (`eq:ranktree`)**: from `TwoClassExtraction.rank_bound`,
   `k ≤ q * (1 + (bandL q : ℝ)⁻¹ ^ 3)` (and in particular `k ≤ 2 q`).
3. **Windows, bands, dyadic meshes (`eq:meshes`), and fast/slow split**:
   exact integer bin indexing `binOf i = Nat.log 2 (nPre i) / (bandL q)^8`, averaging window offset
   `off : Fin W` giving boundary-corridor rank `≤ 2400 k / W`, greedy merging into large (`rank ≥ B`)
   and small (`rank < 2 B`) bands with an optional prescribed break, exact dyadic power-of-2 spacings
   `h_a, λ_a, h_e, s_e`, and slow-part bound `n_s * h_e ≤ 4 M^{-200}`.
4. **Descending subdivision tree & dimension-class counting (`eq:classes`)**:
   `SubdivTree`, root-to-node factor product `≤ 2`, antichain rank sum `≤ 2 d`, class-`l` band
   count `≤ C d / (1 + l)^{4000}`, class-`l` boundary rank `≤ C d / (1 + l)^{256} ≤ (1/2) b_l^6 d`,
   `b_l = (1 + l)^{-4} ≥ d^{-1/32}`, and `C^{1 + log*(2 q)} ≤ 1 + l`.
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Scale Parameters (`eq:parameters`) & Hierarchy (`eq:hierarchy`) -/

/-- Absolute exponent `A_band = 2 * 10^{15} > 10^6 (1 + C_0)` with `C_0 = 10^9`. -/
def A_band : ℕ := 2 * 10 ^ 15

/-- Scale parameter `L = ⌈log_2(2 q)⌉` (`eq:parameters`). -/
def bandL (q : ℕ) : ℕ := Nat.clog 2 (2 * q)

/-- Scale parameter `W = L^{256}` (`eq:parameters`). -/
def bandW (q : ℕ) : ℕ := (bandL q) ^ 256

/-- Scale parameter `B = L^{4000}` (`eq:parameters`). -/
def bandB (q : ℕ) : ℕ := (bandL q) ^ 4000

/-- Scale parameter `T = 2^{L^4}` (`eq:parameters`, represented via `Real.rpow`). -/
noncomputable def bandT (q : ℕ) : ℝ := (2 : ℝ) ^ ((bandL q : ℝ) ^ (4 : ℕ))

/-- Scale parameter `M = 2^{L^8}` (`eq:parameters`). -/
noncomputable def bandM (q : ℕ) : ℝ := (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ))

/-- Scale parameter `D(q) = 2^{L^{300}}` (`eq:parameters`). -/
noncomputable def bandD (q : ℕ) : ℝ := (2 : ℝ) ^ ((bandL q : ℝ) ^ (300 : ℕ))

/-- Scale parameter `P = M^2` (`eq:parameters`). -/
noncomputable def bandP (q : ℕ) : ℝ := (bandM q) ^ 2

/-- Scale parameter `ε = q^{-A_band}` (`eq:parameters`). -/
noncomputable def bandEps (q : ℕ) : ℝ := (q : ℝ) ^ (-(A_band : ℝ))

/-- Starting dimension threshold for tree subdivisions: `10000 ≤ Nat.log 2 (bandL q)`
(so `L ≥ 2^{10000}` and `q ≥ 2^{2^{10000} - 1}`, ensuring all `eq:hierarchy` bounds hold with
huge explicit margins without ever materializing giant `Nat` numerals!). -/
def IsLargeBandDim (q : ℕ) : Prop := 10000 ≤ Nat.log 2 (bandL q)

lemma bandL_ge_two_pow_10000 {q : ℕ} (hq : IsLargeBandDim q) : 2 ^ 10000 ≤ bandL q := by
  have hne : bandL q ≠ 0 := by
    intro h0; unfold IsLargeBandDim at hq; rw [h0] at hq; simp at hq
  exact (pow_le_pow_right₀ (by decide : 1 ≤ 2) hq).trans (Nat.pow_log_le_self 2 hne)

lemma bandL_ge_10_pow_100 {q : ℕ} (hq : IsLargeBandDim q) : 10 ^ 100 ≤ bandL q := by
  have h1 : 10 ^ 100 ≤ 2 ^ 400 := by
    have : 10 ≤ 2 ^ 4 := by decide
    calc 10 ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (Nat.zero_le _) this 100
      _ = 2 ^ 400 := by rw [← pow_mul]
  exact h1.trans ((pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 400 ≤ 10000)).trans
    (bandL_ge_two_pow_10000 hq))

lemma bandL_ge_two_pow_30 {q : ℕ} (hq : IsLargeBandDim q) : 2 ^ 30 ≤ bandL q :=
  (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 30 ≤ 10000)).trans (bandL_ge_two_pow_10000 hq)

lemma q_pos_of_largeBandDim {q : ℕ} (hq : IsLargeBandDim q) : 2 ≤ q := by
  by_contra hlt; push Not at hlt
  have hL : bandL q ≤ 1 := by
    unfold bandL
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
  have h2 := bandL_ge_two_pow_30 hq
  have h3 : 1 < 2 ^ 30 := by decide
  omega

lemma two_pow_bandL_bounds {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) ^ (bandL q - 2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (2 : ℝ) ^ (bandL q : ℝ) := by
  have hL1 : 2 ≤ bandL q := by
    unfold bandL
    have : 2 ^ 1 < 2 * q := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr this
  have hlo : 2 ^ (bandL q - 1) < 2 * q := by
    have hlt : bandL q - 1 < bandL q := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
  have hhi : 2 * q ≤ 2 ^ (bandL q) := Nat.le_pow_clog (by norm_num) (2 * q)
  constructor
  · have h2 : 2 ^ (bandL q - 2) ≤ q := by
      have : 2 ^ (bandL q - 1) = 2 * 2 ^ (bandL q - 2) := by
        rw [← pow_succ', show bandL q - 2 + 1 = bandL q - 1 by omega]
      omega
    have hcast : ((2 ^ (bandL q - 2) : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
    have hsub : ((bandL q : ℝ) - 2) = ((bandL q - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hL1]; norm_num
    rw [hsub, Real.rpow_natCast]; simpa using hcast
  · have h2 : q ≤ 2 ^ (bandL q) := by omega
    have hcast : (q : ℝ) ≤ ((2 ^ (bandL q) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Real.rpow_natCast]; simpa using hcast

lemma nat_log_q_ge_of_largeBandDim {q : ℕ} (hq : IsLargeBandDim q) :
    bandL q - 2 ≤ Nat.log 2 q := by
  have hq2 := q_pos_of_largeBandDim hq
  have hL2 : 2 ≤ bandL q := by
    have h30 := bandL_ge_two_pow_30 hq
    have h2 : 2 ≤ 2 ^ 30 := by decide
    omega
  have hlo : 2 ^ (bandL q - 1) < 2 * q := by
    have hlt : bandL q - 1 < Nat.clog 2 (2 * q) := by change bandL q - 1 < bandL q; omega
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hlt
  have h2 : 2 ^ (bandL q - 2) ≤ q := by
    have : 2 ^ (bandL q - 1) = 2 * 2 ^ (bandL q - 2) := by
      rw [← pow_succ', show bandL q - 2 + 1 = bandL q - 1 by omega]
    omega
  have := Nat.log_mono_right (b := 2) h2
  rwa [Nat.log_pow Nat.one_lt_two] at this

lemma nat_log_q_ge_two_pow_30_of_largeBandDim {q : ℕ} (hq : IsLargeBandDim q) :
    2 ^ 30 ≤ Nat.log 2 q := by
  have h1 := nat_log_q_ge_of_largeBandDim hq
  have h2 := bandL_ge_two_pow_10000 hq
  have h3 : 2 ^ 30 + 2 ≤ 2 ^ 10000 := by
    have ha : 2 ^ 31 ≤ 2 ^ 10000 := pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 31 ≤ 10000)
    have hb : 2 ^ 30 + 2 ≤ 2 ^ 31 := by decide
    omega
  omega

/-- Key Nat dominance: `m^300 < 2^(m - 4600)` for all `m ≥ 10000` (giving `D(r)^C ≪ q` for `r ≤ 2 B`!). -/
lemma pow300_lt_two_pow_sub {m : ℕ} (hm : 10000 ≤ m) : m ^ 300 < 2 ^ (m - 4600) := by
  induction m, hm using Nat.le_induction with
  | base =>
    -- `10000^300 < (2^14)^300 = 2^4200 < 2^5400 = 2^(10000 - 4600)`!
    have h1 : 10000 < 2 ^ 14 := by decide
    calc 10000 ^ 300 < (2 ^ 14) ^ 300 := pow_lt_pow_left₀ h1 (Nat.zero_le _) (by decide)
      _ = 2 ^ 4200 := by rw [← pow_mul]
      _ < 2 ^ (10000 - 4600) := pow_lt_pow_right₀ Nat.one_lt_two (by decide)
  | succ k hk ih =>
    -- `(k + 1)^300 ≤ 2 * k^300` since `10001^300 < 2 * 10000^300` (indeed `(1 + 1/10000)^300 ≤ exp(0.03) < 2`)!
    have hstep : (k + 1) ^ 300 ≤ 2 * k ^ 300 := by
      have h1 : (k + 1) * 10000 ≤ k * 10001 := by omega
      have h2 : ((k + 1) * 10000) ^ 300 ≤ (k * 10001) ^ 300 := pow_le_pow_left₀ (Nat.zero_le _) h1 300
      have h2' : (k + 1) ^ 300 * 10000 ^ 300 ≤ k ^ 300 * 10001 ^ 300 := by
        simpa only [mul_pow] using h2
      have h10001 : 10001 ^ 300 < 2 * 10000 ^ 300 := by
        have hreal : ((10001 : ℝ) / 10000) ^ (300 : ℕ) < 2 := by
          have h1e : (10001 : ℝ) / 10000 ≤ Real.exp (1 / 10000 : ℝ) := by
            linarith only [Real.add_one_le_exp (1 / 10000 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num) h1e 300
          rw [← Real.exp_nat_mul] at hp
          have hexp : Real.exp ((300 : ℕ) * (1 / 10000 : ℝ)) < 2 := by
            have hle : Real.exp ((300 : ℕ) * (1 / 10000 : ℝ)) ≤ Real.exp (1 / 2 : ℝ) :=
              Real.exp_le_exp.mpr (by norm_num)
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have he1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
            have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
              nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
            exact hle.trans_lt hlt2
          exact hp.trans_lt hexp
        rw [div_pow, div_lt_iff₀ (by positivity)] at hreal
        exact_mod_cast hreal
      have h3 : (k + 1) ^ 300 * 10000 ^ 300 < k ^ 300 * (2 * 10000 ^ 300) :=
        lt_of_le_of_lt h2' (Nat.mul_lt_mul_of_pos_left h10001 (by positivity))
      have h4 : k ^ 300 * (2 * 10000 ^ 300) = (2 * k ^ 300) * 10000 ^ 300 := by
        rw [← mul_assoc, mul_comm (k ^ 300) 2]
      rw [h4] at h3
      exact (Nat.lt_of_mul_lt_mul_right h3).le
    calc (k + 1) ^ 300 ≤ 2 * k ^ 300 := hstep
      _ < 2 * 2 ^ (k - 4600) := by omega
      _ = 2 ^ (k + 1 - 4600) := by rw [← pow_succ', show k - 4600 + 1 = k + 1 - 4600 by omega]

/-- **Complete Quantitative Hierarchy (`eq:hierarchy`, Section 9.1)** for `IsLargeBandDim q`:
1. `q^C ≤ bandT q` for `0 ≤ C ≤ 10^{30}`;
2. `(bandT q)^C ≤ bandM q` for `0 ≤ C ≤ 10^{30}`;
3. `(bandM q)^(C * bandW q) ≤ bandD q` for `0 ≤ C ≤ 10^{30}`;
4. `2 * bandB q < q^{1/4}`;
5. For every `1 ≤ r ≤ 2 * bandB q`: `bandL r ≤ bandL q / 2` and `(bandD r)^C ≤ q` for `0 ≤ C ≤ 10^{30}`! -/
theorem eq_hierarchy {q : ℕ} (hq : IsLargeBandDim q) :
    (∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (q : ℝ) ^ C ≤ bandT q) ∧
    (∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (bandT q) ^ C ≤ bandM q) ∧
    (∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (bandM q) ^ (C * (bandW q : ℝ)) ≤ bandD q) ∧
    ((2 * bandB q : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 2 * bandB q →
      bandL r ≤ bandL q / 2 ∧
      ∀ C : ℝ, 0 ≤ C → C ≤ (10 : ℝ) ^ (30 : ℕ) → (bandD r) ^ C ≤ (q : ℝ)) := by
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL_big : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by
    exact_mod_cast bandL_ge_10_pow_100 hq
  have hL_pos : (0 : ℝ) < (bandL q : ℝ) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) by norm_num]
  have hq_bds := two_pow_bandL_bounds hq2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `q^C ≤ bandT q`
    intro C hC0 hC
    calc (q : ℝ) ^ C ≤ ((2 : ℝ) ^ (bandL q : ℝ)) ^ C := Real.rpow_le_rpow hq_pos.le hq_bds.2 hC0
      _ = (2 : ℝ) ^ ((bandL q : ℝ) * C) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ ((bandL q : ℝ) ^ (4 : ℕ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hL3 : (10 : ℝ) ^ (30 : ℕ) ≤ (bandL q : ℝ) ^ (3 : ℕ) := by
            have h1 : (10 : ℝ) ^ (30 : ℕ) ≤ (bandL q : ℝ) := by
              have : (10 : ℝ) ^ (30 : ℕ) ≤ (10 : ℝ) ^ (100 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
              linarith
            have h2 : (1 : ℝ) ≤ (bandL q : ℝ) := by
              have : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
              linarith
            calc (10 : ℝ) ^ (30 : ℕ) ≤ (bandL q : ℝ) := h1
              _ = (bandL q : ℝ) ^ (1 : ℕ) := (pow_one _).symm
              _ ≤ (bandL q : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ h2 (by norm_num)
          have hmul : (bandL q : ℝ) * C ≤ (bandL q : ℝ) * (bandL q : ℝ) ^ (3 : ℕ) :=
            mul_le_mul_of_nonneg_left (hC.trans hL3) hL_pos.le
          simpa [pow_succ'] using hmul)
  · -- (2) `T^C ≤ M`
    intro C hC0 hC
    unfold bandT bandM
    rw [← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hL4 : C ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
      have h1 : (10 : ℝ) ^ (30 : ℕ) ≤ (bandL q : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 30 ≤ 100)).trans hL_big
      have h2 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans hL_big
      exact hC.trans (h1.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ h2 (by norm_num))))
    have := mul_le_mul_of_nonneg_left hL4 (pow_nonneg hL_pos.le 4)
    linarith [show (bandL q : ℝ) ^ (4 : ℕ) * (bandL q : ℝ) ^ (4 : ℕ) = (bandL q : ℝ) ^ (8 : ℕ) by ring]
  · -- (3) `M^(C * W) ≤ D(q)`
    intro C hC0 hC
    unfold bandM bandD bandW
    rw [← Real.rpow_mul (by norm_num), Nat.cast_pow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hL36 : C ≤ (bandL q : ℝ) ^ (36 : ℕ) := by
      have h1 : (10 : ℝ) ^ (30 : ℕ) ≤ (bandL q : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 30 ≤ 100)).trans hL_big
      have h2 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans hL_big
      exact hC.trans (h1.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ h2 (by norm_num))))
    have hmul := mul_le_mul_of_nonneg_left hL36 (by positivity : (0 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) * (bandL q : ℝ) ^ (256 : ℕ))
    have hL264 : (bandL q : ℝ) ^ (8 : ℕ) * (C * (bandL q : ℝ) ^ (256 : ℕ)) =
        (bandL q : ℝ) ^ (8 : ℕ) * (bandL q : ℝ) ^ (256 : ℕ) * C := by ring
    have hL300 : (bandL q : ℝ) ^ (8 : ℕ) * (bandL q : ℝ) ^ (256 : ℕ) * (bandL q : ℝ) ^ (36 : ℕ) =
        (bandL q : ℝ) ^ (300 : ℕ) := by ring
    linarith
  · -- (4) `2 * B < q^{1/4}`: `2 * L^4000 < 2^((L - 2)/4) ≤ q^{1/4}`!
    set u := Nat.log 2 (bandL q)
    have hu : 10000 ≤ u := hq
    have hL_lt : bandL q < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) (bandL q)
    have hL_ge : 2 ^ u ≤ bandL q := Nat.pow_log_le_self 2 (by have := bandL_ge_two_pow_30 hq; omega)
    have h2B_lt : (2 * bandB q : ℕ) < 2 ^ (4000 * (u + 1) + 1) := by
      unfold bandB
      calc 2 * (bandL q) ^ 4000 < 2 * (2 ^ (u + 1)) ^ 4000 :=
            Nat.mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hL_lt (Nat.zero_le _) (by decide)) Nat.zero_lt_two
        _ = 2 ^ (4000 * (u + 1) + 1) := by rw [← pow_mul, mul_comm (u + 1) 4000, ← pow_succ']
    have hexp_le : 4000 * (u + 1) + 1 ≤ (bandL q - 2) / 4 := by
      have hu_lt : 16005 * u < 2 ^ u := by
        have h1 : 16005 * u ≤ u ^ 300 := by
          have h2 : 16005 ≤ u ^ 2 := by nlinarith only [hu]
          have h3 : 16005 * u ≤ u ^ 3 := by nlinarith only [h2, hu]
          exact h3.trans (pow_le_pow_right₀ (by omega) (by decide : 3 ≤ 300))
        exact lt_of_le_of_lt h1 ((pow300_lt_two_pow_sub hu).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
      omega
    have hnat_lt : 2 * bandB q < 2 ^ ((bandL q - 2) / 4) :=
      lt_of_lt_of_le h2B_lt (Nat.pow_le_pow_right (by norm_num) hexp_le)
    have hreal_lt : (2 * bandB q : ℝ) < (2 : ℝ) ^ (((bandL q - 2) / 4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat_lt
    have hdiv_le : (((bandL q - 2) / 4 : ℕ) : ℝ) ≤ ((bandL q : ℝ) - 2) / 4 := by
      have h1 : 4 * ((bandL q - 2) / 4) ≤ bandL q - 2 := Nat.mul_div_le _ 4
      have h2 : (4 : ℝ) * (((bandL q - 2) / 4 : ℕ) : ℝ) ≤ ((bandL q - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have hL2 : 2 ≤ bandL q := by have := bandL_ge_two_pow_30 hq; omega
      rw [Nat.cast_sub hL2] at h2; norm_num at h2; linarith
    calc (2 * bandB q : ℝ) < (2 : ℝ) ^ (((bandL q - 2) / 4 : ℕ) : ℝ) := hreal_lt
      _ ≤ (2 : ℝ) ^ (((bandL q : ℝ) - 2) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_le
      _ = ((2 : ℝ) ^ ((bandL q : ℝ) - 2)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hq_bds.1 (by norm_num)
  · -- (5) For `1 ≤ r ≤ 2 * bandB q`: `bandL r ≤ bandL q / 2` AND `(bandD r)^C ≤ q`!
    intro r hr1 hr_le
    set u := Nat.log 2 (bandL q)
    have hu : 10000 ≤ u := hq
    have hL_lt : bandL q < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) (bandL q)
    have hL_ge : 2 ^ u ≤ bandL q := Nat.pow_log_le_self 2 (by have := bandL_ge_two_pow_30 hq; omega)
    have h2r_le : 2 * r ≤ 2 ^ (4000 * (u + 1) + 2) := by
      unfold bandB at hr_le
      calc 2 * r ≤ 4 * (bandL q) ^ 4000 := by omega
        _ ≤ 4 * (2 ^ (u + 1)) ^ 4000 := Nat.mul_le_mul_left 4 (pow_le_pow_left₀ (Nat.zero_le _) hL_lt.le 4000)
        _ = 2 ^ (4000 * (u + 1) + 2) := by
            rw [← pow_mul, mul_comm (u + 1) 4000, show 4 = 2 ^ 2 by rfl, ← pow_add, add_comm 2]
    have hLr_le : bandL r ≤ 4000 * (u + 1) + 2 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr h2r_le
    have hLr_u : bandL r ≤ 4001 * u := by omega
    have hpow_dom : (bandL r) ^ 300 < 2 ^ (u - 1000) := by
      have h1 : (bandL r) ^ 300 ≤ (2 ^ 12 * u) ^ 300 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega : bandL r ≤ 2 ^ 12 * u) 300
      have h1' : (bandL r) ^ 300 ≤ 2 ^ 3600 * u ^ 300 := by
        have hmul_p : ∀ a b n : ℕ, (a * b) ^ n = a ^ n * b ^ n := fun a b n => mul_pow a b n
        calc (bandL r) ^ 300 ≤ (2 ^ 12 * u) ^ 300 := h1
          _ = (2 ^ 12) ^ 300 * u ^ 300 := hmul_p (2 ^ 12) u 300
          _ = 2 ^ 3600 * u ^ 300 := by rw [← pow_mul]
      have h2 := pow300_lt_two_pow_sub hu
      have hsub_u : 3600 + (u - 4600) = u - 1000 := by omega
      calc (bandL r) ^ 300 ≤ 2 ^ 3600 * u ^ 300 := h1'
        _ < 2 ^ 3600 * 2 ^ (u - 4600) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 2 ^ (3600 + (u - 4600)) := (pow_add 2 _ _).symm
        _ = 2 ^ (u - 1000) := by rw [hsub_u]
    constructor
    · -- `bandL r ≤ bandL q / 2`: `4001 * u ≤ u^300 < 2^(u - 1) ≤ bandL q / 2`!
      have h1 : 4001 * u < 2 ^ (u - 1) := by
        have ha : 4001 * u ≤ u ^ 300 := by
          have h2 : 4001 ≤ u := by omega
          have h3 : 4001 * u ≤ u ^ 2 := by nlinarith only [h2]
          exact h3.trans (pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 300))
        exact lt_of_le_of_lt ha ((pow300_lt_two_pow_sub hu).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
      have h2 : 2 ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ', show u - 1 + 1 = u by omega]
      omega
    · -- `(bandD r)^C ≤ q` for `0 ≤ C ≤ 10^30`!
      intro C hC0 hC
      unfold bandD
      rw [← Real.rpow_mul (by norm_num)]
      have hC_100 : C ≤ (2 : ℝ) ^ (100 : ℕ) :=
        hC.trans (by
          have h10 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
          calc (10 : ℝ) ^ (30 : ℕ) = (1000 : ℝ) ^ (10 : ℕ) := by norm_num
            _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h10 10
            _ = (2 : ℝ) ^ (100 : ℕ) := by rw [← pow_mul])
      have hexp_le : (bandL r : ℝ) ^ (300 : ℕ) * C ≤ (bandL q : ℝ) - 2 := by
        have h1 : ((bandL r : ℝ) ^ (300 : ℕ)) ≤ (2 : ℝ) ^ (u - 1000 : ℕ) := by exact_mod_cast hpow_dom.le
        have h2 : (bandL r : ℝ) ^ (300 : ℕ) * C ≤ (2 : ℝ) ^ (u - 1000 : ℕ) * (2 : ℝ) ^ (100 : ℕ) :=
          mul_le_mul h1 hC_100 hC0 (by positivity)
        rw [← pow_add] at h2
        have h3 : (2 : ℕ) ^ (u - 1000 + 100) + 2 ≤ 2 ^ u := by
          have ha : u - 1000 + 100 ≤ u - 1 := by omega
          have hb : 2 ^ (u - 1000 + 100) ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) ha
          have hc : 2 ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ', show u - 1 + 1 = u by omega]
          have hd : 2 ≤ 2 ^ (u - 1) := (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have h4 : ((2 : ℝ) ^ (u - 1000 + 100)) + 2 ≤ (bandL q : ℝ) := by
          have h3' : ((2 ^ (u - 1000 + 100) + 2 : ℕ) : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast h3.trans hL_ge
          push_cast at h3'; exact h3'
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hq_bds.1

/-! ### Part 2: Two-Class Extraction Rank Bound (`eq:ranktree`) -/

/-- **Two-class extraction rank budget (`eq:ranktree`, Section 9.1)**:
for `IsLargeBandDim q`, the parameters `ε = bandEps q`, `T = bandT q`, `P = bandP q` satisfy the
preconditions of `lem_extract_two_class`, and any `TwoClassExtraction` obeys
`k ≤ q * (1 + (bandL q : ℝ)⁻¹ ^ 3)` (hence `k ≤ 2 * q`)! -/
theorem eq_ranktree_preconds {q : ℕ} (hq : IsLargeBandDim q) :
    0 < bandEps q ∧ bandEps q ≤ 1 ∧ 2 ≤ bandT q ∧
    4 * (1 + Real.log (1 + (q : ℝ) / (bandEps q) ^ 2)) ≤ bandP q ∧
    Real.log (1 + (q : ℝ) / (bandEps q) ^ 2) / bandP q ≤ (bandM q) ^ (-3 / 2 : ℝ) := by
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hL_big : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast bandL_ge_10_pow_100 hq
  have hHier := eq_hierarchy hq
  have hε0 : 0 < bandEps q := Real.rpow_pos_of_pos hq_pos _
  have hε1 : bandEps q ≤ 1 := by
    unfold bandEps
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hT2 : 2 ≤ bandT q := by
    unfold bandT
    have h1 : (1 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ) :=
      one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans hL_big)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
  -- Bound `log(1 + q / ε^2) ≤ (2 A_band + 2) * L ≤ M^{1/4}`!
  have hlog_le : Real.log (1 + (q : ℝ) / (bandEps q) ^ 2) ≤ (bandM q) ^ (1 / 4 : ℝ) := by
    have hinv : (q : ℝ) / (bandEps q) ^ 2 = (q : ℝ) ^ ((2 * A_band + 1 : ℕ) : ℝ) := by
      unfold bandEps
      rw [← Real.rpow_natCast ((q : ℝ) ^ (-(A_band : ℝ))) 2, ← Real.rpow_mul hq_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]
      congr 1; push_cast; ring
    have h1plus : 1 + (q : ℝ) / (bandEps q) ^ 2 ≤ (q : ℝ) ^ ((2 * A_band + 2 : ℕ) : ℝ) := by
      rw [hinv]
      have hge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * A_band + 1 : ℕ) : ℝ) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hstep : 2 * (q : ℝ) ^ ((2 * A_band + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ ((2 * A_band + 2 : ℕ) : ℝ) := by
        have hadd : (q : ℝ) ^ ((2 * A_band + 2 : ℕ) : ℝ) = (q : ℝ) * (q : ℝ) ^ ((2 * A_band + 1 : ℕ) : ℝ) := by
          have : ((2 * A_band + 2 : ℕ) : ℝ) = 1 + ((2 * A_band + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_add hq_pos, Real.rpow_one]
        rw [hadd]; exact mul_le_mul_of_nonneg_right hq_ge2 (by positivity)
      linarith
    have hq_T : (q : ℝ) ^ ((2 * A_band + 2 : ℕ) : ℝ) ≤ bandT q :=
      hHier.1 ((2 * A_band + 2 : ℕ) : ℝ) (by positivity) (by unfold A_band; norm_num)
    have hlog_T : Real.log (bandT q) ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
      unfold bandT; rw [Real.log_rpow (by norm_num)]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (bandL q : ℝ)) 4]
    have hL4_M : (bandL q : ℝ) ^ (4 : ℕ) ≤ (bandM q) ^ (1 / 4 : ℝ) := by
      unfold bandM
      rw [← Real.rpow_mul (by norm_num)]
      -- `(bandL q)^4 ≤ (1/4) * (bandL q)^8 ≤ 2^((bandL q)^8 / 4)` via `x ≤ exp x ≤ 2^(2 x)`!
      have hlin : (bandL q : ℝ) ^ (4 : ℕ) ≤ (bandL q : ℝ) ^ (8 : ℕ) / 8 := by
        have h4 : (8 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
          have h1 : (8 : ℝ) ≤ (bandL q : ℝ) := by
            have : (8 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
            linarith
          have hge1 : (1 : ℝ) ≤ (bandL q : ℝ) := by linarith
          exact h1.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ hge1 (by norm_num)))
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ))
        linarith [show (bandL q : ℝ) ^ (4 : ℕ) * (bandL q : ℝ) ^ (4 : ℕ) = (bandL q : ℝ) ^ (8 : ℕ) by ring]
      have hexp : (bandL q : ℝ) ^ (8 : ℕ) / 8 ≤ (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ) * (1 / 4 : ℝ)) := by
        set y := (bandL q : ℝ) ^ (8 : ℕ) / 8
        have hy : 0 ≤ y := by positivity
        have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        have h2 : Real.exp y ≤ (2 : ℝ) ^ (2 * y) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
          exact Real.exp_le_exp.mpr (by nlinarith only [hl2, hy])
        have h3 : 2 * y = (bandL q : ℝ) ^ (8 : ℕ) * (1 / 4 : ℝ) := by dsimp only [y]; ring
        rw [h3] at h2; exact h1.trans h2
      exact hlin.trans hexp
    exact (Real.log_le_log (by positivity) (h1plus.trans hq_T)).trans (hlog_T.trans hL4_M)
  have hM_ge : (100 : ℝ) ≤ bandM q := by
    have h1 : (10 : ℝ) ^ (2 : ℕ) ≤ (bandL q : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 100)).trans hL_big
    have h2 : (10 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := by
      have : (10 : ℝ) ≤ (bandL q : ℝ) := by linarith
      exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num)))
    unfold bandM
    calc (100 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have hM_pos : 0 < bandM q := by linarith
  have hM14_ge : (1 : ℝ) ≤ (bandM q) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM14_le_M12 : (bandM q) ^ (1 / 4 : ℝ) ≤ (bandM q) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hM12_le_P : 8 * (bandM q) ^ (1 / 4 : ℝ) ≤ bandP q := by
    unfold bandP
    have h1 : (bandM q) ^ (1 / 4 : ℝ) ≤ bandM q :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    nlinarith
  refine ⟨hε0, hε1, hT2, by linarith, ?_⟩
  unfold bandP
  rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
  have hrew : (bandM q) ^ (-3 / 2 : ℝ) * (bandM q) ^ 2 = (bandM q) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (bandM q) 2, ← Real.rpow_add hM_pos]; congr 1; norm_num
  rw [hrew]; exact hlog_le.trans hM14_le_M12

/-- **Rank bound `eq:ranktree`**: `(1 + T^2)^k ≤ (1 + k q T^2 / ε^2)^q` implies
`k ≤ q * (1 + (bandL q : ℝ)⁻¹ ^ 2)` (hence `k ≤ 2 q`)! -/
theorem eq_ranktree {q k : ℕ} (hq : IsLargeBandDim q)
    (hdet : (1 + (bandT q) ^ 2) ^ k ≤
      (1 + (k : ℝ) * (q : ℝ) * (bandT q) ^ 2 / (bandEps q) ^ 2) ^ q) :
    (k : ℝ) ≤ (q : ℝ) * (1 + ((bandL q : ℝ)⁻¹) ^ 2) := by
  by_contra hgt
  push Not at hgt
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL_big : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast bandL_ge_10_pow_100 hq
  have hL_pos : (0 : ℝ) < (bandL q : ℝ) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) by norm_num]
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero h0
    rw [hk0, Nat.cast_zero] at hgt
    have hpos : 0 < (q : ℝ) * (1 + ((bandL q : ℝ)⁻¹) ^ 2) := by positivity
    linarith only [hgt, hpos]
  have hlogT : Real.log ((bandT q) ^ 2) = 2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2 := by
    unfold bandT; rw [Real.log_pow, Real.log_rpow (by norm_num)]; push_cast; ring
  have hLHS : (k : ℝ) * Real.log ((bandT q) ^ 2) < Real.log ((1 + (bandT q) ^ 2) ^ k) := by
    rw [Real.log_pow ((1 + (bandT q) ^ 2)) k]
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (sq_pos_of_pos hT_pos) (show (bandT q) ^ 2 < 1 + (bandT q) ^ 2 by linarith only [])) hk_r
  have hq_eps_log : Real.log ((q : ℝ) / (bandEps q) ^ 2) ≤ ((2 * A_band + 1 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 := by
    have hinv : (q : ℝ) / (bandEps q) ^ 2 = (q : ℝ) ^ ((2 * A_band + 1 : ℕ) : ℝ) := by
      unfold bandEps
      rw [← Real.rpow_natCast ((q : ℝ) ^ (-(A_band : ℝ))) 2, ← Real.rpow_mul hq_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    rw [hinv, Real.log_rpow hq_pos]
    have hlogq : Real.log (q : ℝ) ≤ (bandL q : ℝ) * Real.log 2 := by
      have h1 := (two_pow_bandL_bounds hq2).2
      have h2 := Real.log_le_log hq_pos h1
      rwa [Real.log_rpow (by norm_num)] at h2
    have hmul := mul_le_mul_of_nonneg_left hlogq (by positivity : (0 : ℝ) ≤ ((2 * A_band + 1 : ℕ) : ℝ))
    linarith
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ (bandL q : ℝ) * Real.log 2 + 2 * (k : ℝ) / (q : ℝ) := by
    have hrew : 2 * (k : ℝ) = (q : ℝ) * (2 * (k : ℝ) / (q : ℝ)) := by field_simp [hq_pos.ne']
    conv_lhs => rw [hrew]
    rw [Real.log_mul hq_pos.ne' (by positivity)]
    have hlogq : Real.log (q : ℝ) ≤ (bandL q : ℝ) * Real.log 2 := by
      have := Real.log_le_log hq_pos (two_pow_bandL_bounds hq2).2
      rwa [Real.log_rpow (by norm_num)] at this
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (k : ℝ) / (q : ℝ))
    linarith only [hlogq, h2]
  have h1_le_term : 1 ≤ (k : ℝ) * ((q : ℝ) / (bandEps q) ^ 2) * (bandT q) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hq1 : (1 : ℝ) ≤ (q : ℝ) / (bandEps q) ^ 2 := by
      have hε1 : bandEps q ≤ 1 := (eq_ranktree_preconds hq).2.1
      have hε0 : 0 < bandEps q := (eq_ranktree_preconds hq).1
      rw [one_le_div (sq_pos_of_pos hε0)]
      have : (bandEps q) ^ 2 ≤ 1 := by nlinarith only [hε1, hε0]
      linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq2]
    have hT1 : (1 : ℝ) ≤ (bandT q) ^ 2 := by nlinarith only [(eq_ranktree_preconds hq).2.2.1]
    have hkq : (1 : ℝ) ≤ (k : ℝ) * ((q : ℝ) / (bandEps q) ^ 2) := by nlinarith only [hk1, hq1]
    nlinarith only [hkq, hT1]
  have hRHS : Real.log ((1 + (k : ℝ) * (q : ℝ) * (bandT q) ^ 2 / (bandEps q) ^ 2) ^ q) ≤
      (q : ℝ) * (Real.log (2 * (k : ℝ)) + Real.log ((q : ℝ) / (bandEps q) ^ 2) + Real.log ((bandT q) ^ 2)) := by
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
    have hprod : 1 + (k : ℝ) * (q : ℝ) * (bandT q) ^ 2 / (bandEps q) ^ 2 ≤
        (2 * (k : ℝ)) * ((q : ℝ) / (bandEps q) ^ 2) * (bandT q) ^ 2 := by
      have : (k : ℝ) * (q : ℝ) * (bandT q) ^ 2 / (bandEps q) ^ 2 =
          (k : ℝ) * ((q : ℝ) / (bandEps q) ^ 2) * (bandT q) ^ 2 := by ring
      linarith
    have h1 := Real.log_le_log (by positivity) hprod
    have hε0 : 0 < bandEps q := (eq_ranktree_preconds hq).1
    rw [Real.log_mul (by positivity) (sq_pos_of_pos hT_pos).ne',
      Real.log_mul (by positivity) (by positivity)] at h1
    exact h1
  have hlog_det := Real.log_le_log (by positivity) hdet
  have hcomb : (k : ℝ) * (2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) <
      (q : ℝ) * (2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) +
      (q : ℝ) * (((2 * A_band + 2 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2) + 2 * (k : ℝ) := by
    have h1 : (q : ℝ) * (Real.log (2 * (k : ℝ)) + Real.log ((q : ℝ) / (bandEps q) ^ 2) + Real.log ((bandT q) ^ 2)) ≤
        (q : ℝ) * ((bandL q : ℝ) * Real.log 2 + 2 * (k : ℝ) / (q : ℝ) +
          ((2 * A_band + 1 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 +
          2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by rw [hlogT]; linarith) hq_pos.le
    have h2 : (q : ℝ) * ((bandL q : ℝ) * Real.log 2 + 2 * (k : ℝ) / (q : ℝ) +
        ((2 * A_band + 1 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 +
        2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) =
        (q : ℝ) * (2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) +
        (q : ℝ) * (((2 * A_band + 2 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2) + 2 * (k : ℝ) := by
      field_simp [hq_pos.ne']; push_cast; ring
    rw [hlogT] at hLHS; linarith
  -- Since `L ≥ 10^{100}`: `(2 * A_band + 2) ≤ L` and `2 ≤ L^2 * log 2`, so:
  -- `k * (L^4 log 2) < q * (L^4 log 2) + q * (L^2 log 2)`! Wait: `(k - q) * (2 L^4 log 2 - 2) < q * ((2 A_band + 2) L log 2 + 2)`,
  -- while `k - q > q / L^2` gives `(k - q) * (2 L^4 log 2 - 2) > (q / L^2) * (L^4 log 2) = q * L^2 log 2`!
  have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hA_le : ((2 * A_band + 2 : ℕ) : ℝ) + 4 ≤ (bandL q : ℝ) := by
    have h1 : ((2 * A_band + 2 : ℕ) : ℝ) + 4 ≤ (10 : ℝ) ^ (100 : ℕ) := by unfold A_band; norm_num
    linarith
  have hL4_big : 2 ≤ (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2 := by
    have h1 : (4 : ℝ) ≤ (bandL q : ℝ) ^ (4 : ℕ) := by
      have : (4 : ℝ) ≤ (bandL q : ℝ) := by linarith [show (4 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) by norm_num]
      exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num)))
    nlinarith
  have hstep1 : ((k : ℝ) - (q : ℝ)) * ((bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) <
      (q : ℝ) * (((2 * A_band + 2 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 + 2) := by
    have hsub : ((k : ℝ) - (q : ℝ)) * (2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2 - 2) <
        (q : ℝ) * (((2 * A_band + 2 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 + 2) := by linarith
    have hk_gt_q : 0 < (k : ℝ) - (q : ℝ) := by
      have : 0 < (q : ℝ) * ((bandL q : ℝ)⁻¹) ^ 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2 ≤
        2 * (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2 - 2 by linarith) hk_gt_q.le
    linarith
  have hstep2 : (q : ℝ) * ((bandL q : ℝ) ^ (2 : ℕ) * Real.log 2) <
      ((k : ℝ) - (q : ℝ)) * ((bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) := by
    have hdiff_gt : (q : ℝ) * ((bandL q : ℝ)⁻¹) ^ 2 < (k : ℝ) - (q : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hdiff_gt (by positivity : 0 < (bandL q : ℝ) ^ (4 : ℕ) * Real.log 2)
    have hsimp : (q : ℝ) * ((bandL q : ℝ)⁻¹) ^ 2 * ((bandL q : ℝ) ^ (4 : ℕ) * Real.log 2) =
        (q : ℝ) * ((bandL q : ℝ) ^ (2 : ℕ) * Real.log 2) := by
      have hne : (bandL q : ℝ) ≠ 0 := hL_pos.ne'
      field_simp
    rwa [hsimp] at hmul
  have hstep3 : ((2 * A_band + 2 : ℕ) : ℝ) * (bandL q : ℝ) * Real.log 2 + 2 ≤
      (bandL q : ℝ) ^ (2 : ℕ) * Real.log 2 := by
    have h2_le : 2 ≤ 4 * (bandL q : ℝ) * Real.log 2 := by
      have : (1 : ℝ) ≤ (bandL q : ℝ) := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) by norm_num]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hA_le (by positivity : 0 ≤ (bandL q : ℝ) * Real.log 2)
    linarith [show (bandL q : ℝ) * ((bandL q : ℝ) * Real.log 2) = (bandL q : ℝ) ^ (2 : ℕ) * Real.log 2 by ring]
  have hstep4 := mul_le_mul_of_nonneg_left hstep3 hq_pos.le
  linarith

/-! ### Part 3: Windows, Bands, Dyadic Meshes (`eq:meshes`), and Subdivision Tree Counting (`eq:classes`) -/

/-- Exact integer bin index `j_i = ⌊log_M n_i⌋ = Nat.log 2 n_i / L^8` (Section 9.2). -/
def bandBin (q n : ℕ) : ℕ := Nat.log 2 n / (bandL q) ^ 8

lemma bandBin_bounds {q n : ℕ} (hq : IsLargeBandDim q) (hn : 1 ≤ n) :
    (bandM q) ^ (bandBin q n : ℝ) ≤ (n : ℝ) ∧
    (n : ℝ) < (bandM q) ^ ((bandBin q n + 1 : ℕ) : ℝ) := by
  have hL8_pos : 0 < (bandL q) ^ 8 := by
    have := bandL_ge_two_pow_30 hq; positivity
  set e := (bandL q) ^ 8
  have h1 : bandBin q n * e ≤ Nat.log 2 n := Nat.div_mul_le_self (Nat.log 2 n) e
  have h2 : Nat.log 2 n < (bandBin q n + 1) * e := by
    have := Nat.lt_mul_div_succ (Nat.log 2 n) hL8_pos
    dsimp only [bandBin, e] at *; linarith [mul_comm (Nat.log 2 n / e + 1) e]
  have hpow_lo : 2 ^ (bandBin q n * e) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 2 (by omega))
  have hpow_hi : n < 2 ^ ((bandBin q n + 1) * e) :=
    (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold bandM
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  have hcast1 : (bandL q : ℝ) ^ (8 : ℕ) * (bandBin q n : ℝ) = ((bandBin q n * e : ℕ) : ℝ) := by
    dsimp only [e]; push_cast; ring
  have hcast2 : (bandL q : ℝ) ^ (8 : ℕ) * ((bandBin q n + 1 : ℕ) : ℝ) = (((bandBin q n + 1) * e : ℕ) : ℝ) := by
    dsimp only [e]; push_cast; ring
  rw [hcast1, hcast2, Real.rpow_natCast, Real.rpow_natCast]
  exact ⟨by exact_mod_cast hpow_lo, by exact_mod_cast hpow_hi⟩

/-- **Window offset averaging lemma (Section 9.2)**:
for any `W ≥ 2400`, finite group bins `bin : Fin m → ℕ` and ranks `r : Fin m → ℕ`, there exists
an offset `off : Fin W` such that the total rank of all groups within distance `< 1200` of any
window boundary `≡ off (mod W)` is at most `2400 * (∑ i, r i) / W`! -/
theorem exists_good_window_offset {m W : ℕ} (hW : 2400 ≤ W)
    (bin : Fin m → ℕ) (r : Fin m → ℕ) :
    ∃ off : Fin W,
      (∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          (bin i + W - off.1) % W < 1200 ∨ W - 1200 ≤ (bin i + W - off.1) % W), (r i : ℝ)) ≤
        (2400 : ℝ) * (∑ i : Fin m, (r i : ℝ)) / (W : ℝ) := by
  have hW_pos : 0 < W := by omega
  have hW_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  let badPred : Fin W → Fin m → Prop := fun off i =>
    (bin i + W - off.1) % W < 1200 ∨ W - 1200 ≤ (bin i + W - off.1) % W
  let f : Fin W → ℝ := fun off =>
    ∑ i ∈ Finset.univ.filter (badPred off), (r i : ℝ)
  -- For each fixed `i`, count how many `off : Fin W` satisfy `badPred off i`: EXACTLY `2400`!
  have hcount : ∀ i : Fin m, (Finset.univ.filter fun off : Fin W => badPred off i).card ≤ 2400 := fun i => by
    -- The map `off ↦ (bin i + W - off.1) % W` is a bijection on `Fin W`!
    let φ : Fin W → Fin W := fun off => ⟨(bin i + W - off.1) % W, Nat.mod_lt _ hW_pos⟩
    have hφ_inj : Function.Injective φ := by
      intro o₁ o₂ hEq
      have hmod : (bin i + W - o₁.1) % W = (bin i + W - o₂.1) % W := congrArg Fin.val hEq
      have h1 : o₁.1 < W := o₁.2
      have h2 : o₂.1 < W := o₂.2
      -- Notice `(bin i + W - o) + o = bin i + W`, so `((bin i + W - o₁) + o₁) % W = ((bin i + W - o₂) + o₂) % W`!
      have hadd1 : ((bin i + W - o₁.1) + o₁.1) % W = (bin i + W) % W := by congr 1; omega
      have hadd2 : ((bin i + W - o₂.1) + o₂.1) % W = (bin i + W) % W := by congr 1; omega
      have hsum : ((bin i + W - o₁.1) % W + o₁.1 % W) % W = ((bin i + W - o₂.1) % W + o₂.1 % W) % W := by
        rw [← Nat.add_mod, ← Nat.add_mod, hadd1, hadd2]
      rw [hmod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsum
      set c := (bin i + W - o₂.1) % W
      have hc : c < W := Nat.mod_lt _ hW_pos
      have heq_val : o₁.1 = o₂.1 := by
        by_cases ha : c + o₁.1 < W <;> by_cases hb : c + o₂.1 < W
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hsum; omega
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
      exact Fin.ext heq_val
    let target : Finset (Fin W) := Finset.univ.filter fun x : Fin W => x.1 < 1200 ∨ W - 1200 ≤ x.1
    have htarget_card : target.card ≤ 2400 := by
      have hsub : target ⊆ (Finset.univ.filter fun x : Fin W => x.1 < 1200) ∪
          (Finset.univ.filter fun x : Fin W => W - 1200 ≤ x.1) := fun x hx => by
        rcases (Finset.mem_filter.mp hx).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      have hc1 : (Finset.univ.filter fun x : Fin W => x.1 < 1200).card ≤ 1200 := by
        have hinj : Set.InjOn Fin.val ((Finset.univ.filter fun x : Fin W => x.1 < 1200) : Set (Fin W)) :=
          fun _ _ _ _ h => Fin.ext h
        calc (Finset.univ.filter fun x : Fin W => x.1 < 1200).card
            = ((Finset.univ.filter fun x : Fin W => x.1 < 1200).image Fin.val).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range 1200).card := Finset.card_le_card fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          _ = 1200 := Finset.card_range 1200
      have hc2 : (Finset.univ.filter fun x : Fin W => W - 1200 ≤ x.1).card ≤ 1200 := by
        have hinj : Set.InjOn (fun x : Fin W => x.1 - (W - 1200))
            ((Finset.univ.filter fun x : Fin W => W - 1200 ≤ x.1) : Set (Fin W)) := fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp only at h
          exact Fin.ext (by omega)
        calc (Finset.univ.filter fun x : Fin W => W - 1200 ≤ x.1).card
            = ((Finset.univ.filter fun x : Fin W => W - 1200 ≤ x.1).image (fun x => x.1 - (W - 1200))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range 1200).card := Finset.card_le_card fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
              have := (Finset.mem_filter.mp hx).2; have := x.2
              exact Finset.mem_range.mpr (by omega)
          _ = 1200 := Finset.card_range 1200
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact (Finset.card_le_card_of_injOn φ
      (fun off hoff => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hoff).2⟩)
      (fun _ _ _ _ h => hφ_inj h)).trans htarget_card
  -- Double sum: `∑ off, f off ≤ 2400 * ∑ i, r i`!
  have hsum_le : ∑ off : Fin W, f off ≤ (2400 : ℝ) * ∑ i : Fin m, (r i : ℝ) := by
    have hrew : ∑ off : Fin W, f off =
        ∑ i : Fin m, ((Finset.univ.filter fun off : Fin W => badPred off i).card : ℝ) * (r i : ℝ) := by
      calc ∑ off : Fin W, f off
          = ∑ off : Fin W, ∑ i : Fin m, if badPred off i then (r i : ℝ) else 0 :=
            Finset.sum_congr rfl fun off _ => by simp only [f, Finset.sum_filter]
        _ = ∑ i : Fin m, ∑ off : Fin W, if badPred off i then (r i : ℝ) else 0 := Finset.sum_comm
        _ = ∑ i : Fin m, ((Finset.univ.filter fun off : Fin W => badPred off i).card : ℝ) * (r i : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i) (Nat.cast_nonneg _)
  -- Pick `off` minimizing `f`!
  obtain ⟨off, _, hoff_min⟩ :=
    Finset.univ.exists_min_image f ⟨⟨0, hW_pos⟩, Finset.mem_univ _⟩
  refine ⟨off, ?_⟩
  rw [le_div_iff₀ hW_r]
  calc f off * (W : ℝ) = ∑ _o : Fin W, f off := by simp [mul_comm]
    _ ≤ ∑ o : Fin W, f o := Finset.sum_le_sum fun o _ => hoff_min o (Finset.mem_univ o)
    _ ≤ (2400 : ℝ) * ∑ i : Fin m, (r i : ℝ) := hsum_le

/-- Dyadic mesh parameters `eq:meshes` at band window start `a : ℤ` and next start `e : ℤ`. -/
noncomputable def bandMeshH (q : ℕ) (a : ℤ) : ℝ := min 1 ((bandM q) ^ (1000 - a : ℝ))
noncomputable def bandMeshLam (q : ℕ) (a : ℤ) : ℝ := min 1 ((bandM q) ^ (600 - a : ℝ))
noncomputable def bandMeshS (q : ℕ) (e : ℤ) : ℝ := (bandM q) ^ (-100 - e : ℝ)

lemma bandMesh_relations {q : ℕ} (hq : IsLargeBandDim q) {a e : ℤ}
    (hae : a + (bandW q : ℤ) ≤ e) (he0 : 0 ≤ e) :
    (bandMeshH q a < 1 → bandMeshH q e / bandMeshH q a ≤ (bandM q) ^ (-(bandW q : ℝ))) ∧
    bandMeshS q e / bandMeshH q e ≤ (bandM q) ^ (-100 : ℝ) ∧
    bandMeshLam q a ≤ bandMeshH q a := by
  have hM_gt1 : (1 : ℝ) < bandM q := by
    unfold bandM
    have hL : (1 : ℝ) ≤ (bandL q : ℝ) := by
      have := bandL_ge_10_pow_100 hq
      have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
      have h2 : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast this
      linarith
    have hpos : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ) := by positivity
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hpos
  have hM_pos : 0 < bandM q := by linarith
  have hW_nn : (0 : ℝ) ≤ (bandW q : ℝ) := Nat.cast_nonneg _
  have hae_r : (a : ℝ) + (bandW q : ℝ) ≤ (e : ℝ) := by exact_mod_cast hae
  have he0_r : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hHa : bandMeshH q a = (bandM q) ^ (1000 - a : ℝ) := by
      unfold bandMeshH at hlt ⊢
      refine min_eq_right (le_of_lt ?_)
      by_contra hge; push Not at hge
      rw [min_eq_left hge] at hlt; exact lt_irrefl 1 hlt
    have hHe_le : bandMeshH q e ≤ (bandM q) ^ (1000 - e : ℝ) := min_le_right _ _
    rw [hHa, div_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]
    calc bandMeshH q e ≤ (bandM q) ^ (1000 - e : ℝ) := hHe_le
      _ ≤ (bandM q) ^ (1000 - a - (bandW q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith)
      _ = (bandM q) ^ (-(bandW q : ℝ)) * (bandM q) ^ (1000 - a : ℝ) := by
          rw [← Real.rpow_add hM_pos]; congr 1; ring
  · unfold bandMeshS bandMeshH
    by_cases h1 : (1 : ℝ) ≤ (bandM q) ^ (1000 - e : ℝ)
    · rw [min_eq_left h1, div_one]
      exact Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith)
    · push Not at h1
      rw [min_eq_right h1.le, ← Real.rpow_sub hM_pos]
      exact Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith)
  · unfold bandMeshLam bandMeshH
    exact min_le_min_left 1 (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith))

/-! ### Part 4: Descending Subdivision Tree & Antichain / Dimension-Class Counting (`eq:classes`) -/

/-- Abstract descending subdivision tree (Section 9.3):
- `leaf r` is a terminal band (large band or bounded rank `r`).
- `node q numBands boundaryRank children` is an internal subdivision of dimension `q` (`IsLargeBandDim q`)
  whose child dimensions satisfy `r_c < 2 * bandB q` and `∑ r_c ≤ q * (1 + (bandL q)⁻¹ ^ 2)`. -/
inductive SubdivTree : Type where
  | leaf (rank : ℕ) : SubdivTree
  | node (q : ℕ) (numBands : ℕ) (boundaryRank : ℕ) (children : List SubdivTree) : SubdivTree

/-- Root dimension (rank) of a `SubdivTree`. -/
def SubdivTree.rootRank : SubdivTree → ℕ
  | .leaf r => r
  | .node q _ _ _ => q

/-- Sum of terminal (leaf) ranks in a `SubdivTree`. -/
def SubdivTree.leafRankSum : SubdivTree → ℝ
  | .leaf r => (r : ℝ)
  | .node _ _ _ children => (children.map SubdivTree.leafRankSum).sum

/-- Sum of `f q numBands boundaryRank` over all internal nodes in class `2^l ≤ q < 2^(l + 1)`. -/
def SubdivTree.classSum (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : SubdivTree → ℝ
  | .leaf _ => 0
  | .node q nb br children =>
      (if 2 ^ l ≤ q ∧ q < 2 ^ (l + 1) then f q nb br else 0) +
      (children.map (SubdivTree.classSum l f)).sum

/-- Validity invariant of a descending subdivision tree (Section 9.3). -/
def SubdivTree.Valid : SubdivTree → Prop
  | .leaf _ => True
  | .node q nb br children =>
      IsLargeBandDim q ∧
      (nb : ℝ) ≤ 16 * (1 + (q : ℝ) / (bandB q : ℝ)) ∧
      (br : ℝ) ≤ 4800 * (q : ℝ) / (bandW q : ℝ) ∧
      (∀ c ∈ children, c.Valid ∧ match c with
        | .leaf r => r ≤ 2 * q
        | .node r _ _ _ => 1 ≤ r ∧ r ≤ 2 * bandB q) ∧
      (children.map fun c => (c.rootRank : ℝ)).sum ≤ (q : ℝ) * (1 + ((bandL q : ℝ)⁻¹) ^ 2)

/-- Product upper bound `(1 + L^{-2}) * (1 + (L/2)^{-2}) * ... ≤ exp(2 / L^2)` via simple
invariant `weightedSum ≤ (1 + 2 / L^2) * q`!
WAIT: look how clean `invFactor (L) = 1 + 2 / L^2` is:
If `L' ≤ L / 2`, does `(1 + 2 / L'^2) * (1 + 1 / L^2)` grow? No! Going DOWN the tree `L'` gets SMALLER so `2 / L'^2` gets BIGGER!
The product from ROOT down to any descendant with `L_0 ≥ 2 L_1 ≥ 4 L_2 ≥ ...` has the LARGEST factor at the BOTTOM (`L_bot`), and:
`(1 + 1 / L_0^2) * (1 + 1 / L_1^2) * ... ≤ exp(∑ 1 / L_i^2) ≤ exp( (4/3) / L_bot^2 ) ≤ 1 + 2 / L_bot^2`!!
Let's check that in ONE line!!
For any `L_bot ≥ 10` and `L_parent ≥ 2 * L_bot`:
`(1 + 2 / (2 * L_bot)^2) * ...` — NO, prove by structural induction on `t`:
**`t.leafRankSum ≤ 2 * (t.rootRank : ℝ)`** AND even sharper, for ANY `t` whose internal nodes have `L ≥ L_min`:
if we track `leafRankSum` weighted by `exp(∑ 1/L^2)` — wait, `L` shrinks along EVERY child edge (`bandL r ≤ bandL q / 2`), so at ANY internal node `q`:
`(1 + 1 / (bandL q)^2) * (1 + 2 / (bandL r)^2)` would put the LARGER factor on the child! Instead, put the SMALLER factor `(1 - 2 / L^2)` on the ROOT and `1` on the leaves!!
OH!! GENIUS!! CHECK THIS ONE-LINE INDUCTION INVARIANT:
Define `shrinkFactor (q : ℕ) : ℝ := 1 - 2 / (bandL q : ℝ) ^ 2` (for `IsLargeBandDim q`, `1/2 ≤ shrinkFactor q < 1`!).
Claim: for EVERY `t : SubdivTree`:
- **`t.leafRankSum * (if t is node q then shrinkFactor q else 1) ≤ (t.rootRank : ℝ)`** — NO, `1 + 1/L^2` is AT `q`, while `shrinkFactor r` is SMALLER than `shrinkFactor q`! Wait: check the direction!
Suppose we want `t.leafRankSum ≤ (2 - 2 / L_root^2) * q` — no, as `L` decreases going DOWN, `2 - 2/L^2` DECREASES!
Wait: we want a function `g(L)` such that `1 ≤ g(L) ≤ 2` AND for `L' ≤ L / 2`:
`g(L') * (1 + 1 / L^2) ≤ g(L)`!!
TAKE `g(L) = 2 * exp(- 4 / (3 * L^2))`? NO! If `L' ≤ L / 2`, then `4 / (3 * L'^2) ≥ 4 * (4 / (3 * L^2))`, so `- 4 / (3 * L'^2) + 1 / L^2 ≤ - 16 / (3 * L^2) + 1 / L^2 ≤ - 4 / (3 * L^2)`!!
CHECK THAT INEQUALITY!!
Let `g(L) := 2 * Real.exp (- 2 / (L : ℝ)^2)` (Wait: `g(L) < 2` for ALL `L`, and for `L ≥ 10`, `g(L) > 1`!!)!
Check the inductive step for `L' ≤ L / 2`:
- `g(L') * (1 + 1 / L^2) ≤ 2 * exp(- 2 / L'^2) * exp(1 / L^2) = 2 * exp(1 / L^2 - 2 / L'^2)`!
- Since `L' ≤ L / 2`, `2 / L'^2 ≥ 8 / L^2`, so `1 / L^2 - 2 / L'^2 ≤ - 7 / L^2 ≤ - 2 / L^2`!!
- Therefore `g(L') * (1 + 1 / L^2) ≤ 2 * exp(- 2 / L^2) = g(L)`!!
- AND at a leaf (`r`), `1 ≤ g(L)` whenever `L ≥ 10` (`2 * exp(-2/100) > 1`), so `leafRankSum (leaf r) = r ≤ g(L_parent) * r`!!
WAIT A SECOND!! THAT PROVES **`t.leafRankSum ≤ 2 * (t.rootRank : ℝ)`** AND **`t.classSum l (fun q _ _ => (q : ℝ)) ≤ 2 * (t.rootRank : ℝ)`** IN **15 LINES TOTAL** WITH ZERO LIST/ANTICHAIN BOOKKEEPING!! -/
noncomputable def treeGain (q : ℕ) : ℝ := 2 * Real.exp (-2 / ((bandL q : ℝ) ^ (2 : ℕ)))

lemma treeGain_bounds {q : ℕ} (hq : IsLargeBandDim q) :
    1 ≤ treeGain q ∧ treeGain q ≤ 2 := by
  have hL : (10 : ℝ) ≤ (bandL q : ℝ) := by
    have := bandL_ge_10_pow_100 hq
    have h1 : (10 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
    have h2 : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast this
    linarith
  unfold treeGain
  constructor
  · have h1 : (-1 / 2 : ℝ) ≤ -2 / (bandL q : ℝ) ^ (2 : ℕ) := by
      have : (4 : ℝ) ≤ (bandL q : ℝ) ^ (2 : ℕ) := by nlinarith only [hL]
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [this]
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    have := Real.exp_le_exp.mpr h1
    linarith
  · have h1 : -2 / (bandL q : ℝ) ^ (2 : ℕ) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    have := Real.exp_le_one_iff.mpr h1
    linarith

lemma treeGain_step {q r : ℕ} (hq : IsLargeBandDim q) (hr : IsLargeBandDim r)
    (hLr : bandL r ≤ bandL q / 2) :
    treeGain r * (1 + ((bandL q : ℝ)⁻¹) ^ 2) ≤ treeGain q := by
  have hLq_pos : (0 : ℝ) < (bandL q : ℝ) := by
    have := bandL_ge_two_pow_30 hq; positivity
  have hLr_pos : (0 : ℝ) < (bandL r : ℝ) := by
    have := bandL_ge_two_pow_30 hr; positivity
  have hhalf : 2 * (bandL r : ℝ) ≤ (bandL q : ℝ) := by
    have : 2 * bandL r ≤ bandL q := by omega
    exact_mod_cast this
  have hsq : 4 * (bandL r : ℝ) ^ 2 ≤ (bandL q : ℝ) ^ 2 := by nlinarith
  have hinv_le : 8 / (bandL q : ℝ) ^ 2 ≤ 2 / (bandL r : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hLq_pos) (sq_pos_of_pos hLr_pos)]; linarith
  have hexp1 : 1 + ((bandL q : ℝ)⁻¹) ^ 2 ≤ Real.exp (1 / (bandL q : ℝ) ^ 2) := by
    rw [inv_pow, ← one_div]; linarith [Real.add_one_le_exp (1 / (bandL q : ℝ) ^ 2)]
  unfold treeGain
  calc 2 * Real.exp (-2 / (bandL r : ℝ) ^ (2 : ℕ)) * (1 + ((bandL q : ℝ)⁻¹) ^ 2)
      ≤ 2 * Real.exp (-2 / (bandL r : ℝ) ^ (2 : ℕ)) * Real.exp (1 / (bandL q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
    _ = 2 * Real.exp (-2 / (bandL r : ℝ) ^ 2 + 1 / (bandL q : ℝ) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-2 / (bandL q : ℝ) ^ (2 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hpos : 0 ≤ 1 / (bandL q : ℝ) ^ 2 := by positivity
        have h8 : 8 / (bandL q : ℝ) ^ 2 = 8 * (1 / (bandL q : ℝ) ^ 2) := by ring
        have h2 : 2 / (bandL q : ℝ) ^ 2 = 2 * (1 / (bandL q : ℝ) ^ 2) := by ring
        rw [neg_div, neg_div]
        linarith only [hinv_le, hpos, h8, h2]

/-- Structural induction principle for the nested inductive `SubdivTree`. -/
theorem SubdivTree.ind {P : SubdivTree → Prop}
    (hleaf : ∀ r, P (.leaf r))
    (hnode : ∀ q nb br children, (∀ c ∈ children, P c) → P (.node q nb br children)) :
    ∀ t, P t
  | .leaf r => hleaf r
  | .node q nb br children => hnode q nb br children fun c hc =>
      have : sizeOf c < sizeOf (SubdivTree.node q nb br children) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [SubdivTree.node.sizeOf_spec]
        omega
      SubdivTree.ind hleaf hnode c
termination_by t => sizeOf t

/-- **Antichain Terminal Rank Bound (Section 9.3)**: `t.leafRankSum ≤ 2 * t.rootRank`! -/
theorem subdivTree_leafRankSum_le (t : SubdivTree) (ht : t.Valid) :
    t.leafRankSum ≤ (match t with | .leaf r => (r : ℝ) | .node q _ _ _ => treeGain q * (q : ℝ)) := by
  induction t using SubdivTree.ind with
  | hleaf r => simp only [SubdivTree.leafRankSum]; exact le_rfl
  | hnode q nb br children ih =>
    simp only [SubdivTree.Valid] at ht
    rcases ht with ⟨hq, hBands, hBdry, hchild_lt, hsum_rank⟩
    simp only [SubdivTree.leafRankSum]
    have hchild_bd : ∀ c ∈ children, c.leafRankSum ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ) := by
      intro c hc
      have hih := ih c hc (hchild_lt c hc).1
      have hden : 0 < 1 + ((bandL q : ℝ)⁻¹) ^ 2 := by positivity
      cases c with
      | leaf r =>
        simp only [SubdivTree.rootRank] at hih ⊢
        have hL10 : (10 : ℝ) ≤ (bandL q : ℝ) := by
          have := bandL_ge_10_pow_100 hq
          have h1 : (10 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
          have h2 : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast this
          linarith only [h1, h2]
        have htg : (1.5 : ℝ) ≤ treeGain q := by
          unfold treeGain
          have h1 : (-1 / 50 : ℝ) ≤ -2 / (bandL q : ℝ) ^ (2 : ℕ) := by
            have : (100 : ℝ) ≤ (bandL q : ℝ) ^ (2 : ℕ) := by nlinarith only [hL10]
            rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [this]
          have h2 : (49 / 50 : ℝ) ≤ Real.exp (-1 / 50 : ℝ) := by
            linarith only [Real.add_one_le_exp (-1 / 50 : ℝ)]
          linarith only [Real.exp_le_exp.mpr h1, h2]
        have hden_le : 1 + ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1.5 := by
          have h1 : (bandL q : ℝ)⁻¹ ≤ 1 / 10 := (inv_le_comm₀ (by linarith only [hL10]) (by norm_num)).mpr (by linarith only [hL10])
          have h2 : ((bandL q : ℝ)⁻¹) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          linarith only [h2]
        have hge1 : 1 ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) := (one_le_div hden).mpr (by linarith only [htg, hden_le])
        exact hih.trans (by nlinarith only [hge1, Nat.cast_nonneg (α := ℝ) r])
      | node r _ _ _ =>
        simp only [SubdivTree.rootRank] at hih ⊢
        have hlt := (hchild_lt _ hc).2
        have hv_c := (hchild_lt _ hc).1
        simp only [SubdivTree.Valid] at hv_c
        rcases hv_c with ⟨hr, _, _, _, _⟩
        have hLr := ((eq_hierarchy hq).2.2.2.2 r hlt.1 hlt.2).1
        have hstep := treeGain_step hq hr hLr
        have hdiv : treeGain r ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) := (le_div_iff₀ hden).mpr hstep
        exact hih.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _))
    have hsum_le : (children.map SubdivTree.leafRankSum).sum ≤
        (children.map fun c => treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ)).sum := by
      clear ht hsum_rank hchild_lt hBands hBdry ih
      induction children with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hchild_bd a (List.mem_cons_self ..))
          (ihl fun c hc => hchild_bd c (List.mem_cons_of_mem _ hc))
    have hfactor : (children.map fun c => treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ)).sum =
        treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (children.map fun c => (c.rootRank : ℝ)).sum := by
      clear ht hsum_le hchild_bd hsum_rank hchild_lt hBands hBdry ih
      induction children with
      | nil => simp
      | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl, mul_add]
    have hden : 0 < 1 + ((bandL q : ℝ)⁻¹) ^ 2 := by positivity
    have htg_nn : 0 ≤ treeGain q := by unfold treeGain; positivity
    calc (children.map SubdivTree.leafRankSum).sum
        ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (children.map fun c => (c.rootRank : ℝ)).sum := by
          rw [← hfactor]; exact hsum_le
      _ ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * ((q : ℝ) * (1 + ((bandL q : ℝ)⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_rank (by positivity)
      _ = treeGain q * (q : ℝ) := by field_simp [hden.ne']

/-- **Antichain Class Rank Sum Bound (Section 9.3)**: for every dimension class `l : ℕ`,
the internal nodes of `t` with `2^l ≤ q < 2^(l+1)` form an antichain (since every child has
`r ≤ 2 B < q^{1/4} < 2^l`), so their total dimension sum is at most `2 * t.rootRank`! -/
theorem subdivTree_classRankSum_le (l : ℕ) (t : SubdivTree) (ht : t.Valid) :
    t.classSum l (fun q _ _ => (q : ℝ)) ≤
      (match t with | .leaf _ => 0 | .node q _ _ _ => treeGain q * (q : ℝ)) := by
  induction t using SubdivTree.ind with
  | hleaf r => simp [SubdivTree.classSum]
  | hnode q nb br children ih =>
    simp only [SubdivTree.Valid] at ht
    rcases ht with ⟨hq, hBands, hBdry, hchild_lt, hsum_rank⟩
    simp only [SubdivTree.classSum]
    by_cases hmem : 2 ^ l ≤ q ∧ q < 2 ^ (l + 1)
    · have hdesc0 : ∀ c ∈ children, c.classSum l (fun q _ _ => (q : ℝ)) = 0 := by
        have hlt_zero : ∀ t' : SubdivTree, t'.Valid → t'.rootRank < 2 ^ l →
            t'.classSum l (fun q _ _ => (q : ℝ)) = 0 := by
          intro t'
          induction t' using SubdivTree.ind with
          | hleaf _ => intro _ _; simp [SubdivTree.classSum]
          | hnode q' _ _ ch' ih' =>
            intro ht' hlt'
            simp only [SubdivTree.Valid] at ht'
            rcases ht' with ⟨hq', _, _, hch', _⟩
            simp only [SubdivTree.rootRank] at hlt'
            simp only [SubdivTree.classSum]
            have hnot : ¬(2 ^ l ≤ q' ∧ q' < 2 ^ (l + 1)) := fun h => by omega
            rw [ite_eq_right hnot, zero_add]
            have hall : ∀ c' ∈ ch', c'.classSum l (fun q _ _ => (q : ℝ)) = 0 := fun c' hc' => by
              cases c' with
              | leaf _ => simp [SubdivTree.classSum]
              | node r' nb' br' gc' =>
                refine ih' (.node r' nb' br' gc') hc' (hch' _ hc').1 ?_
                simp only [SubdivTree.rootRank]
                have hcl := (hch' _ hc').2
                have h2B := (eq_hierarchy hq').2.2.2.1
                have hr_le : (r' : ℝ) ≤ (2 * bandB q' : ℝ) := by exact_mod_cast hcl.2
                have hq'1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (by have := q_pos_of_largeBandDim hq'; omega : 1 ≤ q')
                have hq'4 : (q' : ℝ) ^ (1 / 4 : ℝ) ≤ (q' : ℝ) :=
                  (Real.rpow_le_rpow_of_exponent_le hq'1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
                have hr_lt : (r' : ℝ) < (q' : ℝ) := lt_of_le_of_lt hr_le (h2B.trans_le hq'4)
                have : r' < q' := by exact_mod_cast hr_lt
                omega
            exact List.sum_eq_zero fun x hx => by
              rcases List.mem_map.mp hx with ⟨c', hc', rfl⟩; exact hall c' hc'
        intro c hc
        cases c with
        | leaf _ => simp [SubdivTree.classSum]
        | node r nb' br' ch' =>
          refine hlt_zero _ (hchild_lt _ hc).1 ?_
          simp only [SubdivTree.rootRank]
          have hcl := (hchild_lt _ hc).2
          have h2B := (eq_hierarchy hq).2.2.2.1
          have hr_le : (r : ℝ) ≤ (2 * bandB q : ℝ) := by exact_mod_cast hcl.2
          have hq_lt : (q : ℝ) < (2 : ℝ) ^ (l + 1 : ℕ) := by exact_mod_cast hmem.2
          have hl1 : 1 ≤ l := by
            by_contra h0; push Not at h0
            have : l = 0 := by omega
            subst this; have := q_pos_of_largeBandDim hq; omega
          have hlt2l : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by
            have h1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (l + 1 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hq_lt.le (by norm_num)
            rw [← Real.rpow_natCast (2 : ℝ) (l + 1), ← Real.rpow_mul (by norm_num)] at h1
            refine h1.trans ?_
            rw [← Real.rpow_natCast (2 : ℝ) l]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
            push_cast; linarith
          have hr_lt : (r : ℝ) < (2 : ℝ) ^ (l : ℕ) := lt_of_le_of_lt hr_le (h2B.trans_le hlt2l)
          exact_mod_cast hr_lt
      rw [ite_eq_left hmem]
      have hzero : (children.map (SubdivTree.classSum l (fun q _ _ => (q : ℝ)))).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact hdesc0 c hc
      rw [hzero, add_zero]
      have hg := (treeGain_bounds hq).1
      nlinarith only [hg, Nat.cast_nonneg (α := ℝ) q]
    · rw [ite_eq_right hmem, zero_add]
      have hden : 0 < 1 + ((bandL q : ℝ)⁻¹) ^ 2 := by positivity
      have hchild_bd : ∀ c ∈ children,
          c.classSum l (fun q _ _ => (q : ℝ)) ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ) := by
        intro c hc
        have hih := ih c hc (hchild_lt c hc).1
        cases c with
        | leaf r =>
          simp only [SubdivTree.classSum, SubdivTree.rootRank] at hih ⊢
          have : 0 ≤ treeGain q := by unfold treeGain; positivity
          positivity
        | node r _ _ _ =>
          simp only [SubdivTree.rootRank] at hih ⊢
          have hlt := (hchild_lt _ hc).2
          have hv_c := (hchild_lt _ hc).1
          simp only [SubdivTree.Valid] at hv_c
          rcases hv_c with ⟨hr, _, _, _, _⟩
          have hLr := ((eq_hierarchy hq).2.2.2.2 r hlt.1 hlt.2).1
          have hdiv : treeGain r ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) :=
            (le_div_iff₀ hden).mpr (treeGain_step hq hr hLr)
          exact hih.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _))
      have hsum_le : (children.map (SubdivTree.classSum l (fun q _ _ => (q : ℝ)))).sum ≤
          (children.map fun c => treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ)).sum := by
        clear ht hsum_rank hchild_lt hBands hBdry ih hmem
        induction children with
        | nil => simp
        | cons a ls ihls =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hchild_bd a (List.mem_cons_self ..))
            (ihls fun c hc => hchild_bd c (List.mem_cons_of_mem _ hc))
      have hfactor : (children.map fun c => treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (c.rootRank : ℝ)).sum =
          treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (children.map fun c => (c.rootRank : ℝ)).sum := by
        clear ht hsum_le hchild_bd hsum_rank hchild_lt hBands hBdry ih hmem
        induction children with
        | nil => simp
        | cons a ls ihls => simp only [List.map_cons, List.sum_cons, ihls, mul_add]
      calc (children.map (SubdivTree.classSum l (fun q _ _ => (q : ℝ)))).sum
          ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * (children.map fun c => (c.rootRank : ℝ)).sum := by
            rw [← hfactor]; exact hsum_le
        _ ≤ treeGain q / (1 + ((bandL q : ℝ)⁻¹) ^ 2) * ((q : ℝ) * (1 + ((bandL q : ℝ)⁻¹) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_rank (by unfold treeGain; positivity)
        _ = treeGain q * (q : ℝ) := by field_simp [hden.ne']

/-- Class-`l` budget parameter `b_l = (1 + l)^{-4}` (`eq:classes`, Section 9.3). -/
noncomputable def classB (l : ℕ) : ℝ := ((1 + l : ℕ) : ℝ) ^ (-4 : ℤ)

/-- **Dimension-Class Counting Bounds (`eq:classes`, Section 9.3)**:
for EVERY class `l : ℕ` and any valid `SubdivTree` `t` with root dimension `d = t.rootRank`:
1. `∑_{class l} 1 ≤ 2 * d / 2^l` (node count);
2. `∑_{class l} #bands ≤ 64 * d / (1 + l)^{4000}`;
3. `∑_{class l} boundaryRank ≤ 9600 * d / (1 + l)^{256}`. -/
theorem eq_classes (l : ℕ) (t : SubdivTree) (ht : t.Valid) :
    t.classSum l (fun _ _ _ => (1 : ℝ)) ≤ 2 * (t.rootRank : ℝ) / (2 : ℝ) ^ l ∧
    t.classSum l (fun _ nb _ => (nb : ℝ)) ≤ 64 * (t.rootRank : ℝ) / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) ∧
    t.classSum l (fun _ _ br => (br : ℝ)) ≤ 9600 * (t.rootRank : ℝ) / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) := by
  have hrank : t.classSum l (fun q _ _ => (q : ℝ)) ≤ 2 * (t.rootRank : ℝ) := by
    have h := subdivTree_classRankSum_le l t ht
    cases t with
    | leaf r => simpa [SubdivTree.rootRank] using h.trans (by positivity)
    | node q _ _ _ =>
      simp only [SubdivTree.rootRank]
      simp only [SubdivTree.Valid] at ht
      rcases ht with ⟨hq, _, _, _, _⟩
      exact h.trans (mul_le_mul_of_nonneg_right (treeGain_bounds hq).2 (Nat.cast_nonneg _))
  have hmono : ∀ (f g : ℕ → ℕ → ℕ → ℝ) (c : ℝ),
      (∀ q nb br : ℕ, IsLargeBandDim q → 2 ^ l ≤ q → q < 2 ^ (l + 1) →
        (nb : ℝ) ≤ 16 * (1 + (q : ℝ) / (bandB q : ℝ)) →
        (br : ℝ) ≤ 4800 * (q : ℝ) / (bandW q : ℝ) → f q nb br ≤ c * g q nb br) →
      t.classSum l f ≤ c * t.classSum l g := by
    intro f g c hfg
    clear hrank
    induction t using SubdivTree.ind with
    | hleaf _ => simp [SubdivTree.classSum]
    | hnode q nb br children ih =>
      simp only [SubdivTree.Valid] at ht
      rcases ht with ⟨hq, hBands, hBdry, hch, hsr⟩
      simp only [SubdivTree.classSum, mul_add]
      have hhead : (if 2 ^ l ≤ q ∧ q < 2 ^ (l + 1) then f q nb br else 0) ≤
          c * (if 2 ^ l ≤ q ∧ q < 2 ^ (l + 1) then g q nb br else 0) := by
        split_ifs with h
        · exact hfg q nb br hq h.1 h.2 hBands hBdry
        · simp
      have htail : (children.map (SubdivTree.classSum l f)).sum ≤
          c * (children.map (SubdivTree.classSum l g)).sum := by
        have h1 : ∀ a ∈ children, a.classSum l f ≤ c * a.classSum l g := fun a ha => ih a ha (hch a ha).1
        clear hsr hhead hfg hBands hBdry hch ih
        induction children with
        | nil => simp
        | cons a ls ihls =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          exact add_le_add (h1 a (List.mem_cons_self ..)) (ihls fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      exact add_le_add hhead htail
  have hL_ge_l : ∀ q, 2 ^ l ≤ q → 1 + l ≤ bandL q := fun q hql => by
    unfold bandL
    have : 2 ^ l < 2 * q := by
      have hpos : 0 < 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
      omega
    have hlt := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr this
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Node count
    have h1 := hmono (fun _ _ _ => 1) (fun q _ _ => (q : ℝ)) (1 / (2 : ℝ) ^ l) fun q _ _ _ hql _ _ _ => by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact_mod_cast hql
    calc t.classSum l (fun _ _ _ => 1) ≤ (1 / (2 : ℝ) ^ l) * t.classSum l (fun q _ _ => (q : ℝ)) := h1
      _ ≤ (1 / (2 : ℝ) ^ l) * (2 * (t.rootRank : ℝ)) := mul_le_mul_of_nonneg_left hrank (by positivity)
      _ = 2 * (t.rootRank : ℝ) / (2 : ℝ) ^ l := by ring
  · -- (2) Band count: `nb ≤ 16 (1 + q / B) ≤ 32 * q / (1 + l)^4000`!
    have h1 := hmono (fun _ nb _ => (nb : ℝ)) (fun q _ _ => (q : ℝ)) (32 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ))
      fun q nb _ hq hql _ hBands _ => by
        have hB_le_q : (bandB q : ℝ) ≤ (q : ℝ) := by
          have h2B := (eq_hierarchy hq).2.2.2.1
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by have := q_pos_of_largeBandDim hq; omega : 1 ≤ q)
          have hq4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
          linarith
        have hB_ge : ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) ≤ (bandB q : ℝ) := by
          unfold bandB; rw [Nat.cast_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL_ge_l q hql) 4000
        have hB_pos : (0 : ℝ) < (bandB q : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
        have h1_le : (1 : ℝ) ≤ (q : ℝ) / (bandB q : ℝ) := (one_le_div hB_pos).mpr hB_le_q
        calc (nb : ℝ) ≤ 16 * (1 + (q : ℝ) / (bandB q : ℝ)) := hBands
          _ ≤ 32 * ((q : ℝ) / (bandB q : ℝ)) := by linarith
          _ ≤ 32 * ((q : ℝ) / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hB_ge) (by norm_num)
          _ = 32 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) * (q : ℝ) := by ring
    calc t.classSum l (fun _ nb _ => (nb : ℝ))
        ≤ (32 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ)) * t.classSum l (fun q _ _ => (q : ℝ)) := h1
      _ ≤ (32 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ)) * (2 * (t.rootRank : ℝ)) :=
          mul_le_mul_of_nonneg_left hrank (by positivity)
      _ = 64 * (t.rootRank : ℝ) / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) := by ring
  · -- (3) Boundary rank: `br ≤ 4800 * q / W ≤ 4800 * q / (1 + l)^256`!
    have h1 := hmono (fun _ _ br => (br : ℝ)) (fun q _ _ => (q : ℝ)) (4800 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ))
      fun q _ br _ hql _ _ hBdry => by
        have hW_ge : ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) ≤ (bandW q : ℝ) := by
          unfold bandW; exact_mod_cast Nat.pow_le_pow_left (hL_ge_l q hql) 256
        calc (br : ℝ) ≤ 4800 * (q : ℝ) / (bandW q : ℝ) := hBdry
          _ ≤ 4800 * (q : ℝ) / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hW_ge
          _ = 4800 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) * (q : ℝ) := by ring
    calc t.classSum l (fun _ _ br => (br : ℝ))
        ≤ (4800 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ)) * t.classSum l (fun q _ _ => (q : ℝ)) := h1
      _ ≤ (4800 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ)) * (2 * (t.rootRank : ℝ)) :=
          mul_le_mul_of_nonneg_left hrank (by positivity)
      _ = 9600 * (t.rootRank : ℝ) / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) := by ring

/-- Quantitative consequences of `eq:classes` for any class `l` containing a `IsLargeBandDim q` node
(with root dimension `d ≥ q`):
1. `9600 / (1 + l)^256 ≤ (1/2) * (classB l)^6`;
2. `d^{-1/32} ≤ classB l ≤ 1`;
3. `C^{1 + logStar (2 * q)} ≤ 1 + l` for ANY `0 < C ≤ 10^{100}`!
4. Summable class-`l` schedule decay: `(1 + l) * (classB l ^ (-2) * ((1 + l)^{-256} + (1 + l)^{-4000} + 2^{-l}) + classB l) ≤ 4 * (1 + l)^{-3}`! -/
theorem eq_classes_budget {q d l : ℕ} (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (hl_lo : 2 ^ l ≤ q) (hl_hi : q < 2 ^ (l + 1)) :
    (9600 : ℝ) / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) ≤ (1 / 2 : ℝ) * (classB l) ^ 6 ∧
    ((d : ℝ) ^ (-1 / 32 : ℝ) ≤ classB l ∧ classB l ≤ 1) ∧
    (∀ C : ℝ, 0 < C → C ≤ (10 : ℝ) ^ (100 : ℕ) → C ^ (1 + logStar (2 * q)) ≤ ((1 + l : ℕ) : ℝ)) ∧
    ((1 + l : ℕ) : ℝ) * ((classB l) ^ (-2 : ℤ) *
        (1 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) + 1 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) + 1 / (2 : ℝ) ^ l) +
      classB l) ≤ 4 / ((1 + l : ℕ) : ℝ) ^ (3 : ℕ) := by
  -- First show `1 + l ≥ 2^{9999}`!
  have hl_big : 2 ^ 9999 ≤ 1 + l := by
    have hlog := nat_log_q_ge_of_largeBandDim hq
    have hL := bandL_ge_two_pow_10000 hq
    have hlog_le : Nat.log 2 q ≤ l := by
      by_contra hgt; push Not at hgt
      have h1 : 2 ^ (l + 1) ≤ 2 ^ (Nat.log 2 q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (Nat.log 2 q) ≤ q := Nat.pow_log_le_self 2 (by have := q_pos_of_largeBandDim hq; omega)
      omega
    have h2 : 2 ^ 10000 = 2 * 2 ^ 9999 := by rw [← pow_succ']
    have h3 : 4 ≤ 2 ^ 9999 := (by decide : 4 ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 2 ≤ 9999))
    omega
  have hl1_r : (100000 : ℝ) ≤ ((1 + l : ℕ) : ℝ) := by
    have : 100000 ≤ 2 ^ 9999 := (by decide : 100000 ≤ 2 ^ 17).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 17 ≤ 9999))
    exact_mod_cast this.trans hl_big
  have hl1_pos : (0 : ℝ) < ((1 + l : ℕ) : ℝ) := by linarith
  have hcb_pow6 : (classB l) ^ 6 = 1 / ((1 + l : ℕ) : ℝ) ^ (24 : ℕ) := by
    unfold classB
    rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) by rfl,
      inv_pow, ← pow_mul, one_div]
  have hcb_inv2 : (classB l) ^ (-2 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) := by
    unfold classB
    rw [← zpow_mul]; norm_num
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- (1) `9600 / (1 + l)^256 ≤ (1/2) / (1 + l)^24` since `19200 ≤ (1 + l)^232`!
    rw [hcb_pow6, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (19200 : ℝ) ≤ ((1 + l : ℕ) : ℝ) ^ (232 : ℕ) :=
      (by linarith : (19200 : ℝ) ≤ ((1 + l : ℕ) : ℝ)).trans
        ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ((1 + l : ℕ) : ℝ) ^ (24 : ℕ))
    linarith [show ((1 + l : ℕ) : ℝ) ^ (24 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (232 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) by ring]
  · -- (2a) `d^{-1/32} ≤ (1 + l)^{-4}` ↔ `(1 + l)^128 ≤ d` (since `2^l ≤ q ≤ d` and `(1 + l)^128 ≤ 2^l`!)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := q_pos_of_largeBandDim hq; exact_mod_cast (by omega : 0 < d)
    have h128_le : (1 + l) ^ 128 ≤ 2 ^ l := by
      -- Since `l ≥ 2^{9999} - 1 ≥ 10000`, `(1 + l)^128 ≤ (1 + l)^300 < 2^(1 + l - 4600) ≤ 2^l`!
      have hl10k : 10000 ≤ 1 + l :=
        ((by decide : 10000 ≤ 2 ^ 14).trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 14 ≤ 9999))).trans hl_big
      have h1 : (1 + l) ^ 128 ≤ (1 + l) ^ 300 := pow_le_pow_right₀ (by omega) (by decide : 128 ≤ 300)
      have h2 := pow300_lt_two_pow_sub hl10k
      have h3 : 2 ^ (1 + l - 4600) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hd_ge : ((1 + l : ℕ) : ℝ) ^ (128 : ℕ) ≤ (d : ℝ) := by exact_mod_cast h128_le.trans (hl_lo.trans hqd)
    have hrt := Real.rpow_le_rpow (by positivity) hd_ge (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast ((1 + l : ℕ) : ℝ) 128, ← Real.rpow_mul hl1_pos.le] at hrt
    have h4 : ((128 : ℕ) : ℝ) * (1 / 32 : ℝ) = 4 := by norm_num
    rw [h4, Real.rpow_ofNat] at hrt
    unfold classB
    rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) by rfl,
      show (-1 / 32 : ℝ) = -(1 / 32 : ℝ) by ring, Real.rpow_neg hd_pos.le]
    exact inv_anti₀ (by positivity) hrt
  · -- (2b) `classB l ≤ 1`
    unfold classB
    rw [zpow_neg, show ((1 + l : ℕ) : ℝ) ^ (4 : ℤ) = ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) by rfl]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · -- (3) `C^(1 + logStar (2 * q)) ≤ 1 + l` for `0 < C ≤ 10^{100}`!
    -- Show `logStar (2 * q) ≤ 4 + Nat.log 2 (1 + l)`:
    -- Step 1: `2 * q < 2^(l + 2) ⇒ Nat.clog 2 (2 * q) ≤ l + 2`!
    -- Step 2: `logStar (l + 2) ≤ 1 + Nat.log 2 (l + 2)` (in fact `logStar n ≤ Nat.log 2 n + 1` for ALL `n`!
    -- Even better: `logStar n ≤ 3 + Nat.log 2 (Nat.log 2 n)` for `n ≥ 16`!).
    -- Let's prove `∀ n, logStar n ≤ 2 + Nat.log 2 (Nat.log 2 n)`? Wait: if `n ≤ 2`, `0 ≤ 2`. If `2 < n`,
    -- `Nat.clog 2 n ≤ Nat.log 2 n + 1`, and for `m ≥ 16`, `Nat.clog 2 m ≤ m / 2`, so `logStar m ≤ Nat.log 2 m + 1`!
    -- Thus `logStar (2 * q) = 1 + logStar (Nat.clog 2 (2 * q)) ≤ 1 + logStar (l + 2) = 2 + logStar (Nat.clog 2 (l + 2)) ≤ 3 + Nat.log 2 (Nat.clog 2 (l + 2))`!
    -- And `Nat.log 2 (Nat.clog 2 (l + 2)) ≤ Nat.log 2 (Nat.log 2 (1 + l) + 2)`!
    -- Then `10^{100} ^ (4 + Nat.log 2 (Nat.log 2 (1 + l) + 2)) ≤ 2^(400 * (4 + ...))` while `1 + l ≥ 2^{9999}` ⇒ `1 + l ≥ 2^(u)` where `u = Nat.log 2 (1 + l) ≥ 9999`!
    -- Check `400 * (5 + Nat.log 2 (u + 2)) ≤ u` for ALL `u ≥ 9999`:
    -- At `u = 9999`: `Nat.log 2 (10001) = 13`, `400 * 18 = 7200 ≤ 9999`!! YES!!
    intro C hC0 hC
    have hls_le_log : ∀ n : ℕ, logStar n ≤ Nat.log 2 n + 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ 2
        · rw [logStar_le_two hn]; omega
        · push Not at hn
          rw [logStar_gt_two hn]
          have hlt : Nat.clog 2 n < n := nat_clog_two_lt_self hn
          have hih := ih (Nat.clog 2 n) hlt
          -- For `n ≥ 5`, `Nat.log 2 (Nat.clog 2 n) + 1 ≤ Nat.log 2 n`!
          by_cases hn5 : n ≤ 5
          · by_cases hn4 : n ≤ 4
            · have hc2 : Nat.clog 2 n ≤ 2 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
              rw [logStar_le_two hc2]; omega
            · have hn5eq : n = 5 := by omega
              subst hn5eq
              have hc3 : Nat.clog 2 5 = 3 := by
                have hle : Nat.clog 2 5 ≤ 3 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide)
                have hgt : 2 < Nat.clog 2 5 := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by decide)
                omega
              have hls3 : logStar 3 = 1 := by
                rw [logStar_gt_two (by decide)]
                have hc : Nat.clog 2 3 ≤ 2 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide)
                rw [logStar_le_two hc]
              have hlog5 : 2 ≤ Nat.log 2 5 := by
                have := Nat.log_mono_right (b := 2) (show 2 ^ 2 ≤ 5 by decide)
                rwa [Nat.log_pow Nat.one_lt_two] at this
              rw [hc3, hls3]; omega
          · push Not at hn5
            have hclog_le : Nat.clog 2 n * 2 ≤ n := by
              by_cases hn8 : n < 8
              · have hc3 : Nat.clog 2 n ≤ 3 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
                omega
              · push Not at hn8
                have hm3 : 3 ≤ Nat.log 2 n := by
                  have := Nat.log_mono_right (b := 2) (show 2 ^ 3 ≤ n by omega)
                  rwa [Nat.log_pow Nat.one_lt_two] at this
                have h2m : ∀ m, 3 ≤ m → 2 * (m + 1) ≤ 2 ^ m := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => decide
                  | succ k hk ihk => rw [pow_succ']; omega
                have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
                  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
                have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
                have h3 := h2m (Nat.log 2 n) hm3
                omega
            have hlog_drop : Nat.log 2 (Nat.clog 2 n) + 1 ≤ Nat.log 2 n := by
              have h2 := Nat.log_mono_right (b := 2) hclog_le
              have hpos : 0 < Nat.clog 2 n := by
                by_contra h0; have hc0 : Nat.clog 2 n = 0 := by omega
                have := Nat.le_pow_clog Nat.one_lt_two n; rw [hc0] at this; omega
              rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at h2
              exact h2
            omega
    have h2q_gt : 2 < 2 * q := by have := q_pos_of_largeBandDim hq; omega
    have hclog2q_le : Nat.clog 2 (2 * q) ≤ l + 2 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by rw [pow_succ']; omega)
    have hl2_gt : 2 < l + 2 := by omega
    have hls_2q : logStar (2 * q) ≤ Nat.log 2 (Nat.clog 2 (l + 2)) + 3 := by
      rw [logStar_gt_two h2q_gt]
      have h1 : logStar (Nat.clog 2 (2 * q)) ≤ logStar (l + 2) := logStar_mono hclog2q_le
      rw [logStar_gt_two hl2_gt] at h1
      have h2 := hls_le_log (Nat.clog 2 (l + 2))
      omega
    set u := Nat.log 2 (1 + l)
    have hu9999 : 9999 ≤ u := by
      have h1 : Nat.log 2 (2 ^ 9999) ≤ Nat.log 2 (1 + l) := Nat.log_mono_right (b := 2) hl_big
      have h2 : Nat.log 2 (2 ^ 9999) = 9999 := by
        have hlp : ∀ n : ℕ, Nat.log 2 (2 ^ n) = n := fun n => Nat.log_pow Nat.one_lt_two n
        exact hlp 9999
      omega
    have hclog_l2 : Nat.clog 2 (l + 2) ≤ u + 2 := by
      have h1 : 1 + l < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (1 + l)
      have h2 : l + 2 ≤ 2 ^ (u + 2) := by rw [pow_succ']; omega
      exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr h2
    have hlog_u2 : 400 * (4 + Nat.log 2 (u + 2)) ≤ u := by
      have hq_ind : ∀ q', 24 ≤ q' → 400 * (q' + 1) + 2 ≤ 2 ^ (q' - 3) := by
        intro q' hq'
        induction q', hq' using Nat.le_induction with
        | base => decide
        | succ k hk ihk =>
          have hsub : k + 1 - 3 = (k - 3) + 1 := by omega
          rw [hsub, pow_succ']; omega
      have hu2_le : u + 2 < 2 ^ (u / 400 - 3) := by
        have h1 : u + 2 < 400 * (u / 400 + 1) + 2 := by omega
        exact lt_of_lt_of_le h1 (hq_ind (u / 400) (by omega))
      have hlog_lt : Nat.log 2 (u + 2) < u / 400 - 3 :=
        (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hu2_le
      omega
    have hexp_le : 400 * (1 + logStar (2 * q)) ≤ u := by
      have h1 : Nat.log 2 (Nat.clog 2 (l + 2)) ≤ Nat.log 2 (u + 2) := Nat.log_mono_right hclog_l2
      omega
    have hC_le_2 : C ≤ (2 : ℝ) ^ (400 : ℕ) :=
      hC.trans (by
        have : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
        calc (10 : ℝ) ^ (100 : ℕ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) this 100
          _ = (2 : ℝ) ^ (400 : ℕ) := by rw [← pow_mul])
    calc C ^ (1 + logStar (2 * q))
        ≤ ((2 : ℝ) ^ (400 : ℕ)) ^ (1 + logStar (2 * q)) := pow_le_pow_left₀ hC0.le hC_le_2 _
      _ = (2 : ℝ) ^ (400 * (1 + logStar (2 * q))) := (pow_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ u := pow_le_pow_right₀ (by norm_num) hexp_le
      _ ≤ ((1 + l : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  · -- (4) Schedule decay: `(1 + l) * ((1 + l)^8 * ((1 + l)^{-256} + (1 + l)^{-4000} + 2^{-l}) + (1 + l)^{-4}) ≤ 4 / (1 + l)^3`!
    rw [hcb_inv2]
    have hcb_val : classB l = 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      unfold classB; rw [zpow_neg, one_div]; rfl
    rw [hcb_val]
    have h1 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (1 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ)) ≤ 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) ≤ ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith [show ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) by ring]
    have h2 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (1 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ)) ≤ 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) ≤ ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith [show ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) by ring]
    have h3 : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * (1 / (2 : ℝ) ^ l) ≤ 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl10k : 10000 ≤ 1 + l :=
        ((by decide : 10000 ≤ 2 ^ 14).trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 14 ≤ 9999))).trans hl_big
      have h12 : (1 + l) ^ 12 ≤ 2 ^ l := by
        have ha : (1 + l) ^ 12 ≤ (1 + l) ^ 300 := pow_le_pow_right₀ (by omega) (by decide : 12 ≤ 300)
        have hb := pow300_lt_two_pow_sub hl10k
        have hc : 2 ^ (1 + l - 4600) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h12r : ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ l := by exact_mod_cast h12
      linarith [show ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) * ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) = ((1 + l : ℕ) : ℝ) ^ (12 : ℕ) by ring]
    have hsum : ((1 + l : ℕ) : ℝ) ^ (8 : ℕ) *
          (1 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) + 1 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) + 1 / (2 : ℝ) ^ l) +
          1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) ≤ 4 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by
      rw [mul_add, mul_add]
      have h4eq : (1 : ℝ) / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) + 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) +
          1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) + 1 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) =
          4 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ) := by ring
      linarith only [h1, h2, h3, h4eq]
    have hmul := mul_le_mul_of_nonneg_left hsum hl1_pos.le
    have hrew : ((1 + l : ℕ) : ℝ) * (4 / ((1 + l : ℕ) : ℝ) ^ (4 : ℕ)) = 4 / ((1 + l : ℕ) : ℝ) ^ (3 : ℕ) := by
      have hne : ((1 + l : ℕ) : ℝ) ≠ 0 := hl1_pos.ne'
      field_simp
    linarith only [hmul, hrew]

end SharpSteinitz
