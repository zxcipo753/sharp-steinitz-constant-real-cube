module

public import SharpSteinitz.Spec
public import SharpSteinitz.SpecDefs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# SharpSteinitz.SpencerDiscrepancy

Unconditional Lean 4 formalization of the bounded-entry Spencer partial-coloring discrepancy
theorem used in Section 15.1 (`main.tex` lines 3756–3783):

For every `d ≥ 1`, `r ≤ d`, and `v₁, ..., vᵣ ∈ [-1, 1]^d`, there exist signs
`ε₁, ..., εᵣ ∈ {-1, 1}` with
`‖∑ j, ε j • v j‖_∞ ≤ 200 · H_d(r)`,
where `H_d(r) = √(r log(2 e d / r))` for `r > 0` and `H_d(0) = 0`.
-/

namespace SharpSteinitz

open scoped BigOperators

/-- The discrepancy scale `H_d(s) = √(s log(2 e d / s))` for `s > 0` and `0` for `s = 0`. -/
noncomputable def spencerH (d s : ℕ) : ℝ :=
  if s = 0 then 0
  else Real.sqrt ((s : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)))

/-- Sign `±1` associated with a boolean. -/
def signOfBool (b : Bool) : ℝ := if b then 1 else -1

lemma signOfBool_isSign (b : Bool) : signOfBool b = 1 ∨ signOfBool b = -1 := by
  cases b <;> simp [signOfBool]

lemma abs_signOfBool (b : Bool) : |signOfBool b| = 1 := by
  cases b <;> simp [signOfBool]

lemma signOfBool_sq (b : Bool) : (signOfBool b) ^ 2 = 1 := by
  cases b <;> simp [signOfBool]

lemma signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> simp [signOfBool]

lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hprod_nn (hfa.trans hfga)

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

lemma spencerH_zero (d : ℕ) : spencerH d 0 = 0 := by
  simp [spencerH]

lemma spencerH_nonneg (d s : ℕ) : 0 ≤ spencerH d s := by
  unfold spencerH
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

lemma log_two_exp_ratio_ge_one {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ 2 * d) :
    1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsd_r : (s : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hsd
  have he : Real.exp 1 ≤ 2 * Real.exp 1 * (d : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    nlinarith [Real.exp_pos (1 : ℝ)]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) he

lemma log_two_exp_ratio_ge_three_halves {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d) :
    (3 : ℝ) / 2 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsd_r : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
  have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hexp32 : Real.exp ((3 : ℝ) / 2) ≤ 2 * Real.exp 1 := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hge : Real.exp ((3 : ℝ) / 2) ≤ 2 * Real.exp 1 * (d : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    nlinarith [Real.exp_pos (1 : ℝ)]
  calc (3 : ℝ) / 2 = Real.log (Real.exp ((3 : ℝ) / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
        Real.log_le_log (Real.exp_pos _) hge

lemma spencerH_pos {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ 2 * d) : 0 < spencerH d s := by
  unfold spencerH
  rw [ite_eq_right (by omega)]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hlog : 1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
    log_two_exp_ratio_ge_one hs hsd
  exact Real.sqrt_pos.mpr (mul_pos hs_pos (by linarith))

lemma spencerH_sq {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ 2 * d) :
    (spencerH d s) ^ 2 = (s : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
  unfold spencerH
  rw [ite_eq_right (by omega)]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hlog := log_two_exp_ratio_ge_one hs hsd
  exact Real.sq_sqrt (mul_nonneg hs_pos.le (by linarith))

/-- Scale contraction `eq:scaleratio`: for `0 < u ≤ v ≤ 2d`,
`H_d(u) ≤ √2 · (u / v)^(1/4) · H_d(v)`. -/
lemma spencerH_ratio_le {d u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvd : v ≤ 2 * d) :
    spencerH d u ≤ Real.sqrt 2 * ((u : ℝ) / (v : ℝ)) ^ ((1 : ℝ) / 4) * spencerH d v := by
  have hv : 1 ≤ v := hu.trans huv
  have hud : u ≤ 2 * d := huv.trans hvd
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlogv : 1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) :=
    log_two_exp_ratio_ge_one hv hvd
  have hsplit : 2 * Real.exp 1 * (d : ℝ) / (u : ℝ) =
      (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) * ((v : ℝ) / (u : ℝ)) := by
    field_simp
  have hlog_eq : Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) =
      Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) + Real.log ((v : ℝ) / (u : ℝ)) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hvu_ge1 : 1 ≤ (v : ℝ) / (u : ℝ) := by
    rw [one_le_div hu_pos]; exact_mod_cast huv
  have hlog_vu : Real.log ((v : ℝ) / (u : ℝ)) ≤ 2 * Real.sqrt ((v : ℝ) / (u : ℝ)) - 2 := by
    have hrt : 0 < Real.sqrt ((v : ℝ) / (u : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hrt
    have h2 : Real.log ((v : ℝ) / (u : ℝ)) = 2 * Real.log (Real.sqrt ((v : ℝ) / (u : ℝ))) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hlog_bound : Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) ≤
      (2 * Real.sqrt ((v : ℝ) / (u : ℝ))) * Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) := by
    rw [hlog_eq]
    have hrt1 : 1 ≤ Real.sqrt ((v : ℝ) / (u : ℝ)) := Real.one_le_sqrt.mpr hvu_ge1
    have h1 : Real.log ((v : ℝ) / (u : ℝ)) ≤
        (2 * Real.sqrt ((v : ℝ) / (u : ℝ)) - 1) * Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) := by
      nlinarith
    linarith
  have hsq : (spencerH d u) ^ 2 ≤
      (Real.sqrt 2 * ((u : ℝ) / (v : ℝ)) ^ ((1 : ℝ) / 4) * spencerH d v) ^ 2 := by
    rw [spencerH_sq hu hud, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), spencerH_sq hv hvd]
    have hrpow : (((u : ℝ) / (v : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((u : ℝ) / (v : ℝ)) := by
      rw [← Real.rpow_natCast (((u : ℝ) / (v : ℝ)) ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      norm_num
    rw [hrpow]
    have hmul_rt : ((u : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (u : ℝ)) =
        Real.sqrt ((u : ℝ) / (v : ℝ)) := by
      have hdiv : Real.sqrt ((v : ℝ) / (u : ℝ)) = (Real.sqrt ((u : ℝ) / (v : ℝ)))⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
      rw [hdiv]
      have hspos : 0 < Real.sqrt ((u : ℝ) / (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      calc ((u : ℝ) / (v : ℝ)) * (Real.sqrt ((u : ℝ) / (v : ℝ)))⁻¹
          = (Real.sqrt ((u : ℝ) / (v : ℝ)) * Real.sqrt ((u : ℝ) / (v : ℝ))) *
              (Real.sqrt ((u : ℝ) / (v : ℝ)))⁻¹ := by rw [Real.mul_self_sqrt (by positivity)]
        _ = Real.sqrt ((u : ℝ) / (v : ℝ)) := by field_simp
    calc (u : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ))
        ≤ (u : ℝ) * ((2 * Real.sqrt ((v : ℝ) / (u : ℝ))) *
            Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_bound hu_pos.le
      _ = 2 * (((u : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (u : ℝ))) *
            ((v : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ))) := by field_simp
      _ = 2 * Real.sqrt ((u : ℝ) / (v : ℝ)) *
            ((v : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ))) := by rw [hmul_rt]
  have hnn : 0 ≤ Real.sqrt 2 * ((u : ℝ) / (v : ℝ)) ^ ((1 : ℝ) / 4) * spencerH d v := by
    have := spencerH_nonneg d v
    positivity
  nlinarith [spencerH_nonneg d u]

/-- Strict contraction factor `23 / 24` when `u ≤ (3/4) r` and `r ≤ d`. -/
lemma spencerH_three_quarters_le {d u r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (hur : (u : ℝ) ≤ (3 : ℝ) / 4 * (r : ℝ)) :
    spencerH d u ≤ (23 : ℝ) / 24 * spencerH d r := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [spencerH_zero]
    have := spencerH_nonneg d r
    positivity
  have hu : 1 ≤ u := by omega
  have huv : u ≤ r := by
    have : (u : ℝ) ≤ (r : ℝ) := by linarith [show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast Nat.zero_le r]
    exact_mod_cast this
  have hud : u ≤ 2 * d := by omega
  have hrd2 : r ≤ 2 * d := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let t : ℝ := (u : ℝ) / (r : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 3 / 4 := by
    dsimp only [t]
    rw [div_le_iff₀ hr_pos]
    linarith
  have hlogr : (3 : ℝ) / 2 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) :=
    log_two_exp_ratio_ge_three_halves hr hrd
  have hsplit : 2 * Real.exp 1 * (d : ℝ) / (u : ℝ) =
      (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) * (1 / t) := by
    dsimp only [t]; field_simp
  have hlog_eq : Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) =
      Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) + Real.log (1 / t) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hlog_inv_t : Real.log (1 / t) ≤ 3 / (4 * t) - 2 / 3 := by
    have hprod : 1 / t = ((4 : ℝ) / 3) * (3 / (4 * t)) := by field_simp
    rw [hprod, Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / (4 * t) by positivity)
    linarith
  have hlog_inv_nn : 0 ≤ Real.log (1 / t) := by
    refine Real.log_nonneg ?_
    rw [one_le_div ht_pos]
    linarith
  have hsq : (spencerH d u) ^ 2 ≤ ((23 : ℝ) / 24 * spencerH d r) ^ 2 := by
    rw [spencerH_sq hu hud, mul_pow, spencerH_sq hr hrd2, hlog_eq]
    have hquot : Real.log (1 / t) ≤
        ((2 : ℝ) / 3 * Real.log (1 / t)) * Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) := by
      nlinarith
    have hcomb : Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) + Real.log (1 / t) ≤
        (1 + (2 : ℝ) / 3 * Real.log (1 / t)) * Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) := by
      linarith
    have hcomb2 : t * (1 + (2 : ℝ) / 3 * Real.log (1 / t)) ≤ (11 : ℝ) / 12 := by
      have h1 : t * (1 + (2 : ℝ) / 3 * Real.log (1 / t)) ≤
          t * (1 + (2 : ℝ) / 3 * (3 / (4 * t) - 2 / 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have h2 : t * (1 + (2 : ℝ) / 3 * (3 / (4 * t) - 2 / 3)) = (5 : ℝ) / 9 * t + 1 / 2 := by
        field_simp; ring
      linarith
    have h11 : ((11 : ℝ) / 12) ≤ ((23 : ℝ) / 24) ^ 2 := by norm_num
    have hu_eq : (u : ℝ) = t * (r : ℝ) := by dsimp only [t]; field_simp
    rw [hu_eq]
    calc t * (r : ℝ) * (Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) + Real.log (1 / t))
        ≤ t * (r : ℝ) * ((1 + (2 : ℝ) / 3 * Real.log (1 / t)) *
            Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (t * (1 + (2 : ℝ) / 3 * Real.log (1 / t))) *
            ((r : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ))) := by ring
      _ ≤ ((23 : ℝ) / 24) ^ 2 *
            ((r : ℝ) * Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (hcomb2.trans h11) (by positivity)
  have hnn : 0 ≤ (23 : ℝ) / 24 * spencerH d r :=
    mul_nonneg (by norm_num) (spencerH_nonneg d r)
  nlinarith [spencerH_nonneg d u]

/-- `H_d` is monotone on `[0, 2 d]`. -/
lemma spencerH_mono {d u v : ℕ} (huv : u ≤ v) (hvd : v ≤ 2 * d) :
    spencerH d u ≤ spencerH d v := by
  by_cases hu0 : u = 0
  · subst hu0; rw [spencerH_zero]; exact spencerH_nonneg d v
  have hu : 1 ≤ u := by omega
  have hv : 1 ≤ v := hu.trans huv
  have hud : u ≤ 2 * d := huv.trans hvd
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hlogv : 1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) :=
    log_two_exp_ratio_ge_one hv hvd
  have hsplit : 2 * Real.exp 1 * (d : ℝ) / (u : ℝ) =
      (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) * ((v : ℝ) / (u : ℝ)) := by field_simp
  have hlog_eq : Real.log (2 * Real.exp 1 * (d : ℝ) / (u : ℝ)) =
      Real.log (2 * Real.exp 1 * (d : ℝ) / (v : ℝ)) + Real.log ((v : ℝ) / (u : ℝ)) := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
  have hlog_vu : Real.log ((v : ℝ) / (u : ℝ)) ≤ (v : ℝ) / (u : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hsq : (spencerH d u) ^ 2 ≤ (spencerH d v) ^ 2 := by
    rw [spencerH_sq hu hud, spencerH_sq hv hvd, hlog_eq]
    have h1 : (u : ℝ) * Real.log ((v : ℝ) / (u : ℝ)) ≤ (v : ℝ) - (u : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_vu hu_pos.le
      have hmul : (u : ℝ) * ((v : ℝ) / (u : ℝ) - 1) = (v : ℝ) - (u : ℝ) := by field_simp
      linarith
    have huv_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    nlinarith
  nlinarith [spencerH_nonneg d u, spencerH_nonneg d v]

/-- `H_d(2 s) ≤ √2 · H_d(s)` for `s ≤ d`. -/
lemma spencerH_two_mul_le {d s : ℕ} (hsd : s ≤ d) :
    spencerH d (2 * s) ≤ Real.sqrt 2 * spencerH d s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [spencerH]
  have hs : 1 ≤ s := by omega
  have h2s : 1 ≤ 2 * s := by omega
  have h2sd : 2 * s ≤ 2 * d := by omega
  have hsd2 : s ≤ 2 * d := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsq : (spencerH d (2 * s)) ^ 2 ≤ (Real.sqrt 2 * spencerH d s) ^ 2 := by
    rw [spencerH_sq h2s h2sd, mul_pow, Real.sq_sqrt (by norm_num), spencerH_sq hs hsd2]
    have hlog_le : Real.log (2 * Real.exp 1 * (d : ℝ) / ((2 * s : ℕ) : ℝ)) ≤
        Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_left (by positivity) hs_pos (by linarith)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hlog_le ⊢
    have hlog_nn : 0 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
      linarith [log_two_exp_ratio_ge_one hs hsd2]
    nlinarith
  have hnn : 0 ≤ Real.sqrt 2 * spencerH d s :=
    mul_nonneg (Real.sqrt_nonneg _) (spencerH_nonneg d s)
  nlinarith [spencerH_nonneg d (2 * s)]

/-! ### Subgaussian Moment Bound on Uniform Signings `Fin r → Bool` -/

/-- Exact product identity: `∑_{ε : Fin r → Bool} exp(t ∑_j ε_j a_j) = 2^r ∏_j cosh(t a_j)`. -/
lemma sum_exp_signOfBool {r : ℕ} (a : Fin r → ℝ) (t : ℝ) :
    ∑ ε : Fin r → Bool, Real.exp (t * ∑ j : Fin r, signOfBool (ε j) * a j) =
      (2 : ℝ) ^ r * ∏ j : Fin r, Real.cosh (t * a j) := by
  induction r with
  | zero => simp
  | succ m ih =>
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨b, g⟩ => by ext <;> simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ b : Bool, ∀ g : Fin m → Bool,
        Real.exp (t * ∑ j : Fin (m + 1), signOfBool (e (b, g) j) * a j) =
          Real.exp (t * (signOfBool b * a 0)) *
            Real.exp (t * ∑ j : Fin m, signOfBool (g j) * a j.succ) := fun b g => by
      rw [← Real.exp_add, ← mul_add, Fin.sum_univ_succ]
      rfl
    simp_rw [hterm, ← Finset.mul_sum, ih (fun j => a j.succ), ← Finset.sum_mul]
    rw [Fintype.sum_bool, Fin.prod_univ_succ, pow_succ]
    have hcosh : Real.exp (t * (signOfBool true * a 0)) +
        Real.exp (t * (signOfBool false * a 0)) = 2 * Real.cosh (t * a 0) := by
      have ht : signOfBool true = 1 := rfl
      have hf : signOfBool false = -1 := rfl
      have hneg : t * (-1 * a 0) = -(t * a 0) := by ring
      rw [ht, hf, one_mul, hneg, Real.cosh_eq]
      ring
    rw [hcosh]
    ring

/-- Elementary inequality `cosh x ≤ exp (x^2 / 2)` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  rw [Real.cosh_eq]
  have htsum_exp : ∀ y : ℝ, HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) :=
    fun y => by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
  have h1 := htsum_exp x
  have h2 := htsum_exp (-x)
  have hsum := h1.add h2
  have hhalf : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)))
      ((Real.exp x + Real.exp (-x)) / 2) := by
    have hdiv := hsum.div_const 2
    refine hdiv.congr_fun fun n => ?_
    ring
  have hrhs := htsum_exp (x ^ 2 / 2)
  have hsplit : HasSum (fun n : ℕ =>
      if Even n then (x ^ 2 / 2) ^ (n / 2) / ((n / 2).factorial : ℝ) else 0)
      (Real.exp (x ^ 2 / 2)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
    have hrange : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
        (if Even n then (x ^ 2 / 2) ^ (n / 2) / ((n / 2).factorial : ℝ) else 0) = 0 := by
      intro n hn
      have hne : ¬ Even n := by
        rintro ⟨k, hk⟩
        exact hn ⟨k, show 2 * k = n by omega⟩
      simp [hne]
    refine (Function.Injective.hasSum_iff hinj hrange).mp ?_
    refine hrhs.congr_fun fun k => ?_
    have hev : Even (2 * k) := ⟨k, show 2 * k = k + k by omega⟩
    simp [hev]
  refine hasSum_le (fun n => ?_) hhalf hsplit
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [ite_eq_left hev]
    have hdiv2 : (k + k) / 2 = k := by omega
    rw [hdiv2]
    have hneg : (-x) ^ (k + k) = x ^ (k + k) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    rw [hneg]
    have hfac_nat : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (k + k).factorial := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        have hstep : m + 1 + (m + 1) = (m + m) + 2 := by omega
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
        have hmul : 2 ^ m * 2 * ((m + 1) * m.factorial) = (2 * (m + 1)) * (2 ^ m * m.factorial) := by ring
        rw [hmul]
        calc (2 * (m + 1)) * (2 ^ m * m.factorial)
            ≤ (2 * (m + 1)) * (m + m).factorial := Nat.mul_le_mul_left _ ihm
          _ = (m + m + 2) * (1 * (m + m).factorial) := by ring
          _ ≤ (m + m + 2) * ((m + m + 1) * (m + m).factorial) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have hfac : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ ((k + k).factorial : ℝ) := by
      exact_mod_cast hfac_nat k
    have hxpow : (x ^ 2 / 2) ^ k = x ^ (k + k) / (2 : ℝ) ^ k := by
      rw [div_pow, ← pow_mul, two_mul]
    rw [hxpow]
    have hnum_nn : 0 ≤ x ^ (k + k) := by
      rw [← two_mul, pow_mul]
      exact pow_nonneg (sq_nonneg x) k
    have hlhs_eq : (x ^ (k + k) + x ^ (k + k)) / (2 * ((k + k).factorial : ℝ)) =
        x ^ (k + k) / ((k + k).factorial : ℝ) := by ring
    have hrhs_eq : x ^ (k + k) / (2 : ℝ) ^ k / (k.factorial : ℝ) =
        x ^ (k + k) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by rw [div_div]
    rw [hlhs_eq, hrhs_eq]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hfac
  · subst hk
    have hne : ¬ Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    rw [ite_eq_right hne]
    have hneg : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [hneg, add_neg_cancel, zero_div]

/-- One-sided subgaussian tail bound for uniform signs and `|a_j| ≤ 1`. -/
lemma card_sign_sum_ge_le {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℝ) (ha : ∀ j, |a j| ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun ε : Fin r → Bool =>
        u ≤ ∑ j : Fin r, signOfBool (ε j) * a j)).card : ℝ) / (2 : ℝ) ^ r ≤
      Real.exp (-(u ^ 2) / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let t : ℝ := u / (r : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  let S := Finset.univ.filter (fun ε : Fin r → Bool =>
    u ≤ ∑ j : Fin r, signOfBool (ε j) * a j)
  have hmarkov : (S.card : ℝ) * Real.exp (t * u) ≤
      ∑ ε : Fin r → Bool, Real.exp (t * ∑ j : Fin r, signOfBool (ε j) * a j) := by
    calc (S.card : ℝ) * Real.exp (t * u)
        = ∑ _ε ∈ S, Real.exp (t * u) := by simp
      _ ≤ ∑ ε ∈ S, Real.exp (t * ∑ j : Fin r, signOfBool (ε j) * a j) := by
          refine Finset.sum_le_sum fun ε hε => Real.exp_le_exp.mpr ?_
          have hmem := (Finset.mem_filter.mp hε).2
          exact mul_le_mul_of_nonneg_left hmem ht_nn
      _ ≤ ∑ ε : Fin r → Bool, Real.exp (t * ∑ j : Fin r, signOfBool (ε j) * a j) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hprod : ∏ j : Fin r, Real.cosh (t * a j) ≤ Real.exp (t ^ 2 * (r : ℝ) / 2) := by
    calc ∏ j : Fin r, Real.cosh (t * a j)
        ≤ ∏ j : Fin r, Real.exp ((t * a j) ^ 2 / 2) :=
          prod_le_prod_nn Finset.univ _ _ (fun _ _ => (Real.cosh_pos _).le)
            (fun j _ => cosh_le_exp_half_sq _)
      _ ≤ ∏ _j : Fin r, Real.exp (t ^ 2 / 2) := by
          refine prod_le_prod_nn Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
          refine Real.exp_le_exp.mpr ?_
          have hsq : (a j) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [ha j, abs_nonneg (a j)]
          have : (t * a j) ^ 2 = t ^ 2 * (a j) ^ 2 := by ring
          rw [this]
          nlinarith [sq_nonneg t]
      _ = Real.exp (t ^ 2 * (r : ℝ) / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  have htot : (S.card : ℝ) * Real.exp (t * u) ≤ (2 : ℝ) ^ r * Real.exp (t ^ 2 * (r : ℝ) / 2) := by
    rw [sum_exp_signOfBool] at hmarkov
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hexp_eq : Real.exp (t ^ 2 * (r : ℝ) / 2) / Real.exp (t * u) =
      Real.exp (-(u ^ 2) / (2 * (r : ℝ))) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [t]
    field_simp
    ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
  calc (S.card : ℝ)
      = ((S.card : ℝ) * Real.exp (t * u)) / Real.exp (t * u) := by
        rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    _ ≤ ((2 : ℝ) ^ r * Real.exp (t ^ 2 * (r : ℝ) / 2)) / Real.exp (t * u) :=
        div_le_div_of_nonneg_right htot (Real.exp_pos _).le
    _ = Real.exp (-(u ^ 2) / (2 * (r : ℝ))) * (2 : ℝ) ^ r := by
        rw [mul_div_assoc, hexp_eq, mul_comm]

/-- Two-sided subgaussian tail bound for uniform signs and `|a_j| ≤ 1`. -/
lemma card_abs_sign_sum_ge_le {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℝ) (ha : ∀ j, |a j| ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun ε : Fin r → Bool =>
        u ≤ |∑ j : Fin r, signOfBool (ε j) * a j|)).card : ℝ) / (2 : ℝ) ^ r ≤
      2 * Real.exp (-(u ^ 2) / (2 * (r : ℝ))) := by
  let Sabs := Finset.univ.filter (fun ε : Fin r → Bool =>
    u ≤ |∑ j : Fin r, signOfBool (ε j) * a j|)
  let Spos := Finset.univ.filter (fun ε : Fin r → Bool =>
    u ≤ ∑ j : Fin r, signOfBool (ε j) * a j)
  let Sneg := Finset.univ.filter (fun ε : Fin r → Bool =>
    u ≤ ∑ j : Fin r, signOfBool (ε j) * (-a j))
  have hsub : Sabs ⊆ Spos ∪ Sneg := by
    intro ε hε
    simp only [Sabs, Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    rcases le_abs.mp hε with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have heq : ∑ j : Fin r, signOfBool (ε j) * (-a j) =
          -(∑ j : Fin r, signOfBool (ε j) * a j) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      linarith
  have hcard : (Sabs.card : ℝ) ≤ (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Spos Sneg)
  have h1 := card_sign_sum_ge_le hr a ha hu
  have h2 := card_sign_sum_ge_le hr (fun j => -a j) (fun j => by simpa using ha j) hu
  calc (Sabs.card : ℝ) / (2 : ℝ) ^ r
      ≤ ((Spos.card : ℝ) + (Sneg.card : ℝ)) / (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = (Spos.card : ℝ) / (2 : ℝ) ^ r + (Sneg.card : ℝ) / (2 : ℝ) ^ r := add_div _ _ _
    _ ≤ Real.exp (-(u ^ 2) / (2 * (r : ℝ))) + Real.exp (-(u ^ 2) / (2 * (r : ℝ))) :=
        add_le_add h1 h2
    _ = 2 * Real.exp (-(u ^ 2) / (2 * (r : ℝ))) := by ring

/-- Hamming ball of radius `r / 4` around any signing `ε₀ : Fin r → Bool` has mass at most
`exp (-r / 8)`. -/
lemma hamming_ball_card_le {r : ℕ} (hr : 1 ≤ r) (ε₀ : Fin r → Bool) :
    ((Finset.univ.filter (fun ε : Fin r → Bool =>
        ((Finset.univ.filter (fun j : Fin r => ε j ≠ ε₀ j)).card : ℝ) ≤ (r : ℝ) / 4)).card : ℝ) /
        (2 : ℝ) ^ r ≤
      Real.exp (-(r : ℝ) / 8) := by
  have hsub :
      Finset.univ.filter (fun ε : Fin r → Bool =>
        ((Finset.univ.filter (fun j : Fin r => ε j ≠ ε₀ j)).card : ℝ) ≤ (r : ℝ) / 4) ⊆
      Finset.univ.filter (fun ε : Fin r → Bool =>
        (r : ℝ) / 2 ≤ ∑ j : Fin r, signOfBool (ε j) * signOfBool (ε₀ j)) := by
    intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    let D := Finset.univ.filter (fun j : Fin r => ε j ≠ ε₀ j)
    let E := Finset.univ.filter (fun j : Fin r => ¬ ε j ≠ ε₀ j)
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin r => ε j ≠ ε₀ j) (fun j => signOfBool (ε j) * signOfBool (ε₀ j))).symm
    have hD : ∑ j ∈ D, signOfBool (ε j) * signOfBool (ε₀ j) = -(D.card : ℝ) := by
      have hterm : ∀ j ∈ D, signOfBool (ε j) * signOfBool (ε₀ j) = -1 := fun j hj => by
        have hne := (Finset.mem_filter.mp hj).2
        cases h1 : ε j <;> cases h2 : ε₀ j <;> simp [signOfBool, h1, h2] at hne ⊢
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hE : ∑ j ∈ E, signOfBool (ε j) * signOfBool (ε₀ j) = (E.card : ℝ) := by
      have hterm : ∀ j ∈ E, signOfBool (ε j) * signOfBool (ε₀ j) = 1 := fun j hj => by
        have heq : ε j = ε₀ j := by simpa using (Finset.mem_filter.mp hj).2
        rw [heq, ← sq, signOfBool_sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (D.card : ℝ) + (E.card : ℝ) = (r : ℝ) := by
      have hnat : D.card + E.card = r := by
        simpa [D, E, Fintype.card_fin] using
          card_filter_add_not (Finset.univ : Finset (Fin r)) (fun j => ε j ≠ ε₀ j)
      exact_mod_cast hnat
    linarith
  have h1 := card_sign_sum_ge_le hr (fun j => signOfBool (ε₀ j))
    (fun j => by rw [abs_signOfBool]) (u := (r : ℝ) / 2) (by positivity)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp : -(((r : ℝ) / 2) ^ 2) / (2 * (r : ℝ)) = -(r : ℝ) / 8 := by field_simp; ring
  rw [hexp] at h1
  calc ((Finset.univ.filter (fun ε : Fin r → Bool =>
          ((Finset.univ.filter (fun j : Fin r => ε j ≠ ε₀ j)).card : ℝ) ≤ (r : ℝ) / 4)).card : ℝ) /
          (2 : ℝ) ^ r
      ≤ ((Finset.univ.filter (fun ε : Fin r → Bool =>
          (r : ℝ) / 2 ≤ ∑ j : Fin r, signOfBool (ε j) * signOfBool (ε₀ j))).card : ℝ) /
          (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ Real.exp (-(r : ℝ) / 8) := h1

/-! ### Partial Coloring Step via Entropy-Weighted Fiber Compression -/

/-- Layer-cake summation identity for a bounded `ℕ`-valued function on a finite type. -/
lemma sum_nat_eq_sum_card_ge {α : Type*} [Fintype α] (f : α → ℕ) (M : ℕ)
    (hM : ∀ a, f a ≤ M) :
    ∑ a : α, (f a : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, ((Finset.univ.filter (fun a : α => k ≤ f a)).card : ℝ) := by
  have hinner : ∀ a : α, (f a : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, (if k ≤ f a then (1 : ℝ) else 0) := fun a => by
    rw [Finset.sum_boole]
    have hfilt : (Finset.Icc 1 M).filter (fun k => k ≤ f a) = Finset.Icc 1 (f a) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hM a
      omega
    rw [hfilt, Nat.card_Icc]
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_boole]

/-- Finite geometric series bound `∑_{k=1}^M q^k ≤ q / (1 - q)` for `0 ≤ q < 1`. -/
lemma sum_Icc_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, q ^ k ≤ q / (1 - q) := by
  have htel : ∀ m : ℕ, (1 - q) * ∑ k ∈ Finset.Icc 1 m, q ^ k = q - q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hsp : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have h1 : (1 - q) * ∑ k ∈ Finset.Icc 1 M, q ^ k ≤ q := by
    rw [htel M]
    have : 0 ≤ q ^ (M + 1) := pow_nonneg hq0 _
    linarith
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Helper 1 for `spencer_partial_coloring_step`: geometric weight normalization on `[-M, M]`. -/
private lemma spencer_weight_bounds (M : ℕ) {lam : ℝ}
    (hq_le_third : Real.exp (-lam ^ 2 / 16) ≤ 1 / 3) :
    let q : ℝ := Real.exp (-lam ^ 2 / 16)
    let dom : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    let wt : ℤ → ℝ := fun z => Real.exp (-(lam ^ 2 / 16) * |(z : ℝ)|)
    let W : ℝ := ∑ z ∈ dom, wt z
    1 ≤ W ∧ W ≤ 1 + 3 * q := by
  intro q dom wt W
  have hq_pos : 0 < q := Real.exp_pos _
  have hW_ge1 : 1 ≤ W := by
    have h0 : (0 : ℤ) ∈ dom := by simp [dom]
    have hwt0 : wt 0 = 1 := by simp [wt]
    calc (1 : ℝ) = wt 0 := hwt0.symm
      _ ≤ ∑ z ∈ dom, wt z := Finset.single_le_sum (f := wt) (fun _ _ => (Real.exp_pos _).le) h0
  have hW_le : W ≤ 1 + 3 * q := by
    have hdom_split : W = wt 0 +
        (∑ k ∈ Finset.Icc 1 M, wt (k : ℤ)) +
        (∑ k ∈ Finset.Icc 1 M, wt (-(k : ℤ))) := by
      dsimp only [W]
      have hU : dom = insert (0 : ℤ)
          ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
           (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
        ext z
        simp only [dom, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨hlo, hhi⟩
          rcases lt_trichotomy z 0 with hlt | rfl | hgt
          · right; right
            refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left
            refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨hk1, hkM⟩, rfl⟩ | ⟨k, ⟨hk1, hkM⟩, rfl⟩) <;> omega
      have hdisj1 : (0 : ℤ) ∉ ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rintro (⟨k, ⟨hk1, _⟩, hk0⟩ | ⟨k, ⟨hk1, _⟩, hk0⟩) <;> omega
      have hdisj2 : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)))
          ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
        rcases hz1 with ⟨k1, ⟨h1, _⟩, rfl⟩
        rcases hz2 with ⟨k2, ⟨h2, _⟩, heq⟩
        omega
      rw [hU, Finset.sum_insert hdisj1, Finset.sum_union hdisj2,
        Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
        Finset.sum_image (fun a _ b _ h => by omega)]
      ring
    have hwt_k : ∀ k : ℕ, wt (k : ℤ) = q ^ k := fun k => by
      dsimp only [wt, q]
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), ← Real.exp_nat_mul]
      congr 1; ring
    have hwt_negk : ∀ k : ℕ, wt (-(k : ℤ)) = q ^ k := fun k => by
      dsimp only [wt, q]
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k),
        ← Real.exp_nat_mul]
      congr 1; ring
    rw [hdom_split]
    simp_rw [hwt_k, hwt_negk]
    have hwt0 : wt 0 = 1 := by simp [wt]
    have hgeom := sum_Icc_pow_le hq_pos.le (by linarith) M
    have hq3 : q / (1 - q) ≤ (3 : ℝ) / 2 * q := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  exact ⟨hW_ge1, hW_le⟩

/-- Helper 2 for `spencer_partial_coloring_step`: per-coordinate entropy bound. -/
private lemma spencer_coord_entropy_le {r M : ℕ} (hr : 1 ≤ r) (a : Fin r → ℝ) (ha : ∀ j, |a j| ≤ 1)
    {lam scale W : ℝ} (hscale_pos : 0 < scale) (hscale_sq : scale ^ 2 = lam ^ 2 * (r : ℝ))
    (hq_le_third : Real.exp (-lam ^ 2 / 16) ≤ 1 / 3)
    (hW_ge1 : 1 ≤ W) (hW_le : W ≤ 1 + 3 * Real.exp (-lam ^ 2 / 16))
    (hZ_bound : ∀ ε : Fin r → Bool,
      |round ((∑ j : Fin r, signOfBool (ε j) * a j) / scale)| ≤ (M : ℤ)) :
    let q : ℝ := Real.exp (-lam ^ 2 / 16)
    let p : ℤ → ℝ := fun z => Real.exp (-(lam ^ 2 / 16) * |(z : ℝ)|) / W
    (∑ ε : Fin r → Bool,
      (-Real.log (p (round ((∑ j : Fin r, signOfBool (ε j) * a j) / scale))))) / (2 : ℝ) ^ r ≤
      6 * q := by
  intro q p
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq_pos : 0 < q := Real.exp_pos _
  have hW_pos : 0 < W := by linarith
  let Z : (Fin r → Bool) → ℤ := fun ε => round ((∑ j : Fin r, signOfBool (ε j) * a j) / scale)
  have hlogp : ∀ ε : Fin r → Bool,
      -Real.log (p (Z ε)) = Real.log W + (lam ^ 2 / 16) * |(Z ε : ℝ)| := fun ε => by
    dsimp only [p]
    rw [Real.log_div (Real.exp_pos _).ne' hW_pos.ne', Real.log_exp]
    ring
  change (∑ ε : Fin r → Bool, (-Real.log (p (Z ε)))) / (2 : ℝ) ^ r ≤ 6 * q
  simp_rw [hlogp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, add_div]
  have hfirst : ((2 ^ r : ℕ) : ℝ) * Real.log W / (2 : ℝ) ^ r ≤ 3 * q := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
    calc Real.log W ≤ Real.log (1 + 3 * q) := Real.log_le_log hW_pos hW_le
      _ ≤ (1 + 3 * q) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ = 3 * q := by ring
  have hEZ : (∑ ε : Fin r → Bool, |(Z ε : ℝ)|) / (2 : ℝ) ^ r ≤ 3 * q ^ 2 := by
    have habs_nat : ∀ ε : Fin r → Bool, |(Z ε : ℝ)| = ((Z ε).natAbs : ℝ) := fun ε => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp_rw [habs_nat]
    rw [sum_nat_eq_sum_card_ge (fun ε => (Z ε).natAbs) M (fun ε => by
      have := abs_le.mp (hZ_bound ε); dsimp only [Z]; omega), Finset.sum_div]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        ((Finset.univ.filter (fun ε : Fin r → Bool => k ≤ (Z ε).natAbs)).card : ℝ) /
          (2 : ℝ) ^ r ≤ 2 * (q ^ 2) ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : Finset.univ.filter (fun ε : Fin r → Bool => k ≤ (Z ε).natAbs) ⊆
          Finset.univ.filter (fun ε : Fin r → Bool =>
            ((k : ℝ) / 2) * scale ≤ |∑ j : Fin r, signOfBool (ε j) * a j|) := by
        intro ε hε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
        have hk_le : (k : ℝ) ≤ |(Z ε : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast hε
        have hclose := abs_sub_round ((∑ j : Fin r, signOfBool (ε j) * a j) / scale)
        have htri : |(Z ε : ℝ)| - |(∑ j : Fin r, signOfBool (ε j) * a j) / scale| ≤ 1 / 2 := by
          have h1 := abs_sub_abs_le_abs_sub (Z ε : ℝ)
            ((∑ j : Fin r, signOfBool (ε j) * a j) / scale)
          rw [abs_sub_comm] at h1
          dsimp only [Z] at h1 ⊢
          linarith
        have hdiv_ge : (k : ℝ) / 2 ≤ |(∑ j : Fin r, signOfBool (ε j) * a j) / scale| := by
          have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        rw [abs_div, abs_of_pos hscale_pos, le_div_iff₀ hscale_pos] at hdiv_ge
        linarith
      have htail := card_abs_sign_sum_ge_le hr a ha (u := ((k : ℝ) / 2) * scale) (by positivity)
      have hcard_le :
          ((Finset.univ.filter (fun ε : Fin r → Bool => k ≤ (Z ε).natAbs)).card : ℝ) /
            (2 : ℝ) ^ r ≤
          2 * Real.exp (-((((k : ℝ) / 2) * scale) ^ 2) / (2 * (r : ℝ))) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (by positivity)).trans htail
      refine hcard_le.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hexp_rhs : (q ^ 2) ^ k = Real.exp (-(k : ℝ) * lam ^ 2 / 8) := by
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hexp_rhs]
      refine Real.exp_le_exp.mpr ?_
      have hlhs_eq : -((((k : ℝ) / 2) * scale) ^ 2) / (2 * (r : ℝ)) =
          -((k : ℝ) ^ 2) * lam ^ 2 / 8 := by
        rw [mul_pow, hscale_sq]; field_simp; ring
      rw [hlhs_eq]
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      nlinarith [sq_nonneg lam]
    calc ∑ k ∈ Finset.Icc 1 M,
          ((Finset.univ.filter (fun ε : Fin r → Bool => k ≤ (Z ε).natAbs)).card : ℝ) /
            (2 : ℝ) ^ r
        ≤ ∑ k ∈ Finset.Icc 1 M, 2 * (q ^ 2) ^ k := Finset.sum_le_sum hterm
      _ = 2 * ∑ k ∈ Finset.Icc 1 M, (q ^ 2) ^ k := (Finset.mul_sum ..).symm
      _ ≤ 2 * (q ^ 2 / (1 - q ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le (sq_nonneg q) (by nlinarith) M) (by norm_num)
      _ ≤ 3 * q ^ 2 := by
          have h1mq : (2 : ℝ) / 3 ≤ 1 - q ^ 2 := by nlinarith
          have hdiv : q ^ 2 / (1 - q ^ 2) ≤ (3 : ℝ) / 2 * q ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg q]
          linarith
  have hxq : (lam ^ 2 / 16) * q ≤ 1 := by
    dsimp only [q]
    have h1 : lam ^ 2 / 16 ≤ Real.exp (lam ^ 2 / 16) := by
      linarith [Real.add_one_le_exp (lam ^ 2 / 16)]
    have hinv : Real.exp (-lam ^ 2 / 16) = (Real.exp (lam ^ 2 / 16))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1
  have hsecond : (lam ^ 2 / 16) * (∑ ε : Fin r → Bool, |(Z ε : ℝ)|) / (2 : ℝ) ^ r ≤ 3 * q := by
    rw [mul_div_assoc]
    calc (lam ^ 2 / 16) * ((∑ ε : Fin r → Bool, |(Z ε : ℝ)|) / (2 : ℝ) ^ r)
        ≤ (lam ^ 2 / 16) * (3 * q ^ 2) :=
          mul_le_mul_of_nonneg_left hEZ (by positivity)
      _ = 3 * ((lam ^ 2 / 16) * q) * q := by ring
      _ ≤ 3 * 1 * q := by nlinarith [hq_pos]
      _ = 3 * q := by ring
  linarith

/-- One step of Spencer's partial coloring: given `1 ≤ r ≤ d` vectors in `[-1, 1]^d`,
produces `y : Fin r → ℝ` taking values in `{-1, 0, 1}`, nonzero on strictly more than `r / 4`
indices, with `‖∑ j, y j • v j‖_∞ ≤ 8 · H_d(r)`. -/
theorem spencer_partial_coloring_step {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (v : Fin r → Fin d → ℝ) (hv : ∀ j i, |v j i| ≤ 1) :
    ∃ y : Fin r → ℝ,
      (∀ j, y j = 1 ∨ y j = -1 ∨ y j = 0) ∧
      ((r : ℝ) / 4 < ((Finset.univ.filter (fun j : Fin r => y j ≠ 0)).card : ℝ)) ∧
      ‖∑ j : Fin r, y j • v j‖ ≤ 8 * spencerH d r := by
  have hd : 1 ≤ d := hr.trans hrd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog_ge : 1 ≤ Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ)) :=
    log_two_exp_ratio_ge_one hr (by omega)
  let L : ℝ := Real.log (2 * Real.exp 1 * (d : ℝ) / (r : ℝ))
  let lam : ℝ := 16 * Real.sqrt L
  have hlam_sq : lam ^ 2 = 256 * L := by
    dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  let scale : ℝ := lam * Real.sqrt (r : ℝ)
  have hscale_eq : scale = 16 * spencerH d r := by
    dsimp only [scale, lam, spencerH, L]
    rw [ite_eq_right (by omega), Real.sqrt_mul hr_pos.le]
    ring
  have hscale_sq : scale ^ 2 = lam ^ 2 * (r : ℝ) := by
    dsimp only [scale]; rw [mul_pow, Real.sq_sqrt hr_pos.le]
  have hscale_ge1 : 1 ≤ scale := by
    have h1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hlog_ge
    have h2 : 1 ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
    dsimp only [scale, lam]
    nlinarith
  have hscale_pos : 0 < scale := by linarith
  let M : ℕ := r + 1
  let Z : (Fin r → Bool) → Fin d → ℤ := fun ε i =>
    round ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale)
  have hZ_bound : ∀ ε i, |Z ε i| ≤ (M : ℤ) := fun ε i => by
    have hsum : |∑ j : Fin r, signOfBool (ε j) * v j i| ≤ (r : ℝ) := by
      calc |∑ j : Fin r, signOfBool (ε j) * v j i|
          ≤ ∑ j : Fin r, |signOfBool (ε j) * v j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin r, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_signOfBool, one_mul]
            exact hv j i
        _ = (r : ℝ) := by simp
    have hdiv : |(∑ j : Fin r, signOfBool (ε j) * v j i) / scale| ≤ (r : ℝ) := by
      rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos]
      nlinarith
    have hclose := abs_sub_round ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale)
    have hreal : |(Z ε i : ℝ)| ≤ (M : ℝ) := by
      dsimp only [Z, M]
      have htri : |(round ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale) : ℝ)| ≤
          |(∑ j : Fin r, signOfBool (ε j) * v j i) / scale| +
          |(∑ j : Fin r, signOfBool (ε j) * v j i) / scale -
            (round ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale) : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub
          ((round ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale) : ℝ))
          ((∑ j : Fin r, signOfBool (ε j) * v j i) / scale)
        rw [abs_sub_comm] at h1
        linarith
      push_cast
      linarith
    exact_mod_cast hreal
  let q : ℝ := Real.exp (-lam ^ 2 / 16)
  have hq_eq : q = Real.exp (-16 * L) := by
    dsimp only [q]; rw [hlam_sq]; congr 1; ring
  have hq_ratio : q = ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ (16 : ℕ) := by
    rw [hq_eq]
    have harg : -16 * L = (16 : ℕ) * Real.log ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) := by
      dsimp only [L]
      rw [Real.log_div hr_pos.ne' (by positivity), Real.log_div (by positivity) hr_pos.ne']
      push_cast; ring
    rw [harg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h2e_ge5 : (5 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbase_le : (r : ℝ) / (2 * Real.exp 1 * (d : ℝ)) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrd_r : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
    nlinarith
  have hq_le_small : q ≤ (r : ℝ) / (d : ℝ) / 1000 := by
    rw [hq_ratio]
    have h15 : ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ (15 : ℕ) ≤ (1 / 5 : ℝ) ^ (15 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hbase_le 15
    have hpow : ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ (16 : ℕ) =
        ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) *
          ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ (15 : ℕ) := by rw [pow_succ']
    rw [hpow]
    have hfirst : (r : ℝ) / (2 * Real.exp 1 * (d : ℝ)) ≤ (r : ℝ) / (d : ℝ) / 5 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by nlinarith)
    have hnum : ((1 / 5 : ℝ) ^ (15 : ℕ)) / 5 ≤ 1 / 1000 := by norm_num
    calc ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) *
            ((r : ℝ) / (2 * Real.exp 1 * (d : ℝ))) ^ (15 : ℕ)
        ≤ ((r : ℝ) / (d : ℝ) / 5) * (1 / 5 : ℝ) ^ (15 : ℕ) :=
          mul_le_mul hfirst h15 (by positivity) (by positivity)
      _ = ((r : ℝ) / (d : ℝ)) * (((1 / 5 : ℝ) ^ (15 : ℕ)) / 5) := by ring
      _ ≤ ((r : ℝ) / (d : ℝ)) * (1 / 1000) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (r : ℝ) / (d : ℝ) / 1000 := by ring
  have hq_le_third : q ≤ 1 / 3 := by
    have hrd_r : (r : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast hrd
    linarith
  let dom : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let wt : ℤ → ℝ := fun z => Real.exp (-(lam ^ 2 / 16) * |(z : ℝ)|)
  let W : ℝ := ∑ z ∈ dom, wt z
  obtain ⟨hW_ge1, hW_le⟩ := spencer_weight_bounds M hq_le_third
  have hW_pos : 0 < W := by linarith
  let p : ℤ → ℝ := fun z => wt z / W
  have hp_pos : ∀ z, 0 < p z := fun z => div_pos (Real.exp_pos _) hW_pos
  have hp_sum : ∑ z ∈ dom, p z = 1 := by
    dsimp only [p, W]
    rw [← Finset.sum_div, div_self hW_pos.ne']
  have hcoord_ent : ∀ i : Fin d,
      (∑ ε : Fin r → Bool, (-Real.log (p (Z ε i)))) / (2 : ℝ) ^ r ≤ 6 * q := fun i =>
    spencer_coord_entropy_le hr (fun j => v j i) (fun j => hv j i) hscale_pos hscale_sq
      hq_le_third hW_ge1 hW_le (fun ε => hZ_bound ε i)
  -- Product distribution Q(z) = ∏_i p(z i) on Box = Finset.pi Finset.univ (fun _ => dom)
  let Box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => dom)
  let Q : (Fin d → ℤ) → ℝ := fun z => ∏ i : Fin d, p (z i)
  have hQ_pos : ∀ z, 0 < Q z := fun z => Finset.prod_pos fun i _ => hp_pos (z i)
  have hQ_sum : ∑ z ∈ Box, Q z = 1 := by
    have hbij : ∑ z ∈ Box, Q z = ∑ z : Fin d → {a : ℤ // a ∈ dom}, ∏ i : Fin d, p (z i).1 := by
      refine Finset.sum_bij (fun z hz i => ⟨z i, (Fintype.mem_piFinset.mp hz) i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun z₁ _ z₂ _ h => by ext i; exact congrArg Subtype.val (congrFun h i))
        (fun f _ => ⟨fun i => (f i).1, Fintype.mem_piFinset.mpr fun i => (f i).2, by ext i; rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Fintype.prod_sum (fun (_ : Fin d) (a : {a : ℤ // a ∈ dom}) => p a.1)]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Finset.sum_coe_sort dom p]
    exact hp_sum
  have hZ_mem : ∀ ε : Fin r → Bool, Z ε ∈ Box := fun ε => by
    simp only [Box, Fintype.mem_piFinset, dom, Finset.mem_Icc]
    intro i
    have hb := hZ_bound ε i
    exact abs_le.mp hb
  -- Average log Q(Z ε) ≥ -r / 16
  have havg_logQ : -(r : ℝ) / 16 ≤
      (∑ ε : Fin r → Bool, Real.log (Q (Z ε))) / (2 : ℝ) ^ r := by
    have hlogQ : ∀ ε : Fin r → Bool, Real.log (Q (Z ε)) = ∑ i : Fin d, Real.log (p (Z ε i)) :=
      fun ε => Real.log_prod (fun i _ => (hp_pos (Z ε i)).ne')
    simp_rw [hlogQ]
    rw [Finset.sum_comm, Finset.sum_div]
    have hneg_le : ∑ i : Fin d, (∑ ε : Fin r → Bool, (-Real.log (p (Z ε i)))) / (2 : ℝ) ^ r ≤
        (d : ℝ) * (6 * q) := by
      calc ∑ i : Fin d, (∑ ε : Fin r → Bool, (-Real.log (p (Z ε i)))) / (2 : ℝ) ^ r
          ≤ ∑ _i : Fin d, (6 * q) := Finset.sum_le_sum fun i _ => hcoord_ent i
        _ = (d : ℝ) * (6 * q) := by simp
    have hdq : (d : ℝ) * (6 * q) ≤ (r : ℝ) / 16 := by
      have h1 := mul_le_mul_of_nonneg_left hq_le_small (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ))
      have h2 : 6 * (d : ℝ) * ((r : ℝ) / (d : ℝ) / 1000) = 6 * (r : ℝ) / 1000 := by field_simp
      linarith
    have hflip : ∑ i : Fin d, (∑ ε : Fin r → Bool, (-Real.log (p (Z ε i)))) / (2 : ℝ) ^ r =
        -(∑ i : Fin d, (∑ ε : Fin r → Bool, Real.log (p (Z ε i))) / (2 : ℝ) ^ r) := by
      simp_rw [Finset.sum_neg_distrib, neg_div, Finset.sum_neg_distrib]
    linarith
  -- Jensen: exp(-r/16) ≤ E_ε[Q(Z ε)] = ∑_{z ∈ Box} Q(z) * P(z)
  have hjensen : Real.exp (-(r : ℝ) / 16) ≤
      (∑ ε : Fin r → Bool, Q (Z ε)) / (2 : ℝ) ^ r := by
    have hconv := convexOn_exp.map_sum_le
      (t := (Finset.univ : Finset (Fin r → Bool)))
      (w := fun _ => (1 : ℝ) / (2 : ℝ) ^ r)
      (p := fun ε => Real.log (Q (Z ε)))
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, Real.exp_log (hQ_pos _)] at hconv
    have hL : ∑ ε : Fin r → Bool, 1 / (2 : ℝ) ^ r * Real.log (Q (Z ε)) =
        (∑ ε : Fin r → Bool, Real.log (Q (Z ε))) / (2 : ℝ) ^ r := by
      rw [← Finset.mul_sum]; ring
    have hR : ∑ ε : Fin r → Bool, 1 / (2 : ℝ) ^ r * Q (Z ε) =
        (∑ ε : Fin r → Bool, Q (Z ε)) / (2 : ℝ) ^ r := by
      rw [← Finset.mul_sum]; ring
    rw [hL, hR] at hconv
    exact (Real.exp_le_exp.mpr havg_logQ).trans hconv
  -- Group E_ε[Q(Z ε)] by fibers over z ∈ Box
  let fiber : (Fin d → ℤ) → Finset (Fin r → Bool) :=
    fun z => Finset.univ.filter (fun ε => Z ε = z)
  have hgroup : (∑ ε : Fin r → Bool, Q (Z ε)) / (2 : ℝ) ^ r =
      ∑ z ∈ Box, Q z * ((fiber z).card : ℝ) / (2 : ℝ) ^ r := by
    rw [← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (fun ε _ => hZ_mem ε)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst : ∑ ε ∈ fiber z, Q (Z ε) = ∑ _ε ∈ fiber z, Q z :=
      Finset.sum_congr rfl fun ε hε => by rw [(Finset.mem_filter.mp hε).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Pick z* ∈ Box with P(z*) = (fiber z*).card / 2^r ≥ exp(-r / 16)
  have hex_fiber : ∃ zstar ∈ Box, Real.exp (-(r : ℝ) / 16) ≤ ((fiber zstar).card : ℝ) / (2 : ℝ) ^ r := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ z ∈ Box, Q z * (((fiber z).card : ℝ) / (2 : ℝ) ^ r) <
        ∑ z ∈ Box, Q z * Real.exp (-(r : ℝ) / 16) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun z hz => ?_
      · exact ⟨Z (fun _ => false), hZ_mem _⟩
      · exact mul_lt_mul_of_pos_left (hnone z hz) (hQ_pos z)
    rw [← Finset.sum_mul, hQ_sum, one_mul] at hlt
    have hrew : ∑ z ∈ Box, Q z * (((fiber z).card : ℝ) / (2 : ℝ) ^ r) =
        ∑ z ∈ Box, Q z * ((fiber z).card : ℝ) / (2 : ℝ) ^ r :=
      Finset.sum_congr rfl fun _ _ => by ring
    linarith
  obtain ⟨zstar, _, hzstar⟩ := hex_fiber
  have hfib_pos : 0 < (fiber zstar).card := by
    by_contra h0
    have hc0 : (fiber zstar).card = 0 := by omega
    rw [hc0, Nat.cast_zero, zero_div] at hzstar
    linarith [Real.exp_pos (-(r : ℝ) / 16)]
  obtain ⟨ε₁, hε₁⟩ := Finset.card_pos.mp hfib_pos
  -- Since exp(-r / 8) < exp(-r / 16), fiber zstar cannot be contained in the Hamming ball of ε₁
  let Ball := Finset.univ.filter (fun ε : Fin r → Bool =>
    ((Finset.univ.filter (fun j : Fin r => ε j ≠ ε₁ j)).card : ℝ) ≤ (r : ℝ) / 4)
  have hball_lt : (Ball.card : ℝ) < ((fiber zstar).card : ℝ) := by
    have h1 := hamming_ball_card_le hr ε₁
    have hstrict : Real.exp (-(r : ℝ) / 8) < Real.exp (-(r : ℝ) / 16) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : (Ball.card : ℝ) / (2 : ℝ) ^ r < ((fiber zstar).card : ℝ) / (2 : ℝ) ^ r :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hstrict hzstar)
    exact (div_lt_div_iff_of_pos_right (by positivity)).mp h2
  have hnot_sub : ¬ (fiber zstar ⊆ Ball) := fun hsub => by
    have := Finset.card_le_card hsub
    have : ((fiber zstar).card : ℝ) ≤ (Ball.card : ℝ) := by exact_mod_cast this
    linarith
  obtain ⟨ε₂, hε₂_fib, hε₂_not_ball⟩ := Finset.not_subset.mp hnot_sub
  -- Construct partial coloring y = (ε₁ - ε₂) / 2
  let y : Fin r → ℝ := fun j => (signOfBool (ε₁ j) - signOfBool (ε₂ j)) / 2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro j
    dsimp only [y]
    rcases signOfBool_isSign (ε₁ j) with h1 | h1 <;> rcases signOfBool_isSign (ε₂ j) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · have hfilt_eq : Finset.univ.filter (fun j : Fin r => y j ≠ 0) =
        Finset.univ.filter (fun j : Fin r => ε₂ j ≠ ε₁ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
      cases ε₁ j <;> cases ε₂ j <;> simp [signOfBool]
      norm_num
    rw [hfilt_eq]
    simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hε₂_not_ball
    exact hε₂_not_ball
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (spencerH_nonneg d r))]
    intro i
    rw [Real.norm_eq_abs, Finset.sum_apply]
    have hZ1 : Z ε₁ i = zstar i := congrFun (Finset.mem_filter.mp hε₁).2 i
    have hZ2 : Z ε₂ i = zstar i := congrFun (Finset.mem_filter.mp hε₂_fib).2 i
    have hc1 := abs_sub_round ((∑ j : Fin r, signOfBool (ε₁ j) * v j i) / scale)
    have hc2 := abs_sub_round ((∑ j : Fin r, signOfBool (ε₂ j) * v j i) / scale)
    change |(∑ j : Fin r, signOfBool (ε₁ j) * v j i) / scale - (Z ε₁ i : ℝ)| ≤ 1 / 2 at hc1
    change |(∑ j : Fin r, signOfBool (ε₂ j) * v j i) / scale - (Z ε₂ i : ℝ)| ≤ 1 / 2 at hc2
    rw [hZ1] at hc1
    rw [hZ2] at hc2
    have hdiff_div : |((∑ j : Fin r, signOfBool (ε₁ j) * v j i) -
        (∑ j : Fin r, signOfBool (ε₂ j) * v j i)) / scale| ≤ 1 := by
      have heq : ((∑ j : Fin r, signOfBool (ε₁ j) * v j i) -
          (∑ j : Fin r, signOfBool (ε₂ j) * v j i)) / scale =
        ((∑ j : Fin r, signOfBool (ε₁ j) * v j i) / scale - (zstar i : ℝ)) -
        ((∑ j : Fin r, signOfBool (ε₂ j) * v j i) / scale - (zstar i : ℝ)) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos, one_mul] at hdiff_div
    have hsum_eq : ∑ j : Fin r, (y j • v j) i =
        ((∑ j : Fin r, signOfBool (ε₁ j) * v j i) -
         (∑ j : Fin r, signOfBool (ε₂ j) * v j i)) / 2 := by
      simp only [y, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hscale_eq] at hdiff_div
    linarith

/-! ### Full Spencer Discrepancy Bound by Iterating Partial Colorings -/

/-- Bounded-entry Spencer discrepancy theorem (§15.1): for every `d ≥ 1`, `r ≤ d`, and vectors
`v₁, ..., vᵣ ∈ [-1, 1]^d`, there exist signs `ε₁, ..., εᵣ ∈ {-1, 1}` such that
`‖∑ j, ε j • v j‖_∞ ≤ 200 · H_d(r)`. -/
theorem spencer_full_coloring {d : ℕ} (_hd : 1 ≤ d) :
    ∀ (r : ℕ), r ≤ d → ∀ (v : Fin r → Fin d → ℝ), (∀ j i, |v j i| ≤ 1) →
      ∃ ε : Fin r → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ‖∑ j : Fin r, ε j • v j‖ ≤ 200 * spencerH d r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hrd v hv
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      simp [spencerH_zero]
    have hr : 1 ≤ r := by omega
    obtain ⟨y, hy_val, hy_card, hy_norm⟩ := spencer_partial_coloring_step hr hrd v hv
    let Fixed : Finset (Fin r) := Finset.univ.filter (fun j => y j ≠ 0)
    let Rem : Finset (Fin r) := Finset.univ.filter (fun j => y j = 0)
    have hcard_sum : Fixed.card + Rem.card = r := by
      simpa [Fixed, Rem, Fintype.card_fin] using
        card_filter_add_not (Finset.univ : Finset (Fin r)) (fun j => y j ≠ 0)
    have hRem_lt : Rem.card < r := by
      have hpos : 0 < Fixed.card := by
        by_contra h0
        have hc0 : Fixed.card = 0 := by omega
        rw [hc0, Nat.cast_zero] at hy_card
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        linarith
      omega
    have hRem_le_34 : (Rem.card : ℝ) ≤ (3 : ℝ) / 4 * (r : ℝ) := by
      have : (Fixed.card : ℝ) + (Rem.card : ℝ) = (r : ℝ) := by exact_mod_cast hcard_sum
      linarith
    -- Re-index Rem via orderEmbOfFin
    let emb : Fin Rem.card ↪o Fin r := Rem.orderEmbOfFin rfl
    let vRem : Fin Rem.card → Fin d → ℝ := fun k => v (emb k)
    obtain ⟨εRem, hεRem_sign, hεRem_norm⟩ :=
      ih Rem.card hRem_lt (by omega) vRem (fun k i => hv (emb k) i)
    -- Map elements of Rem back to Fin Rem.card via orderIsoOfFin.symm
    let iso : Fin Rem.card ≃o {j : Fin r // j ∈ Rem} := Rem.orderIsoOfFin rfl
    let ε : Fin r → ℝ := fun j =>
      if h : j ∈ Rem then εRem (iso.symm ⟨j, h⟩) else y j
    refine ⟨ε, ?_, ?_⟩
    · intro j
      dsimp only [ε]
      split_ifs with h
      · exact hεRem_sign _
      · have hne : y j ≠ 0 := by
          simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        rcases hy_val j with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 hne
    · have hdecomp : ∑ j : Fin r, ε j • v j =
          (∑ j : Fin r, y j • v j) + (∑ k : Fin Rem.card, εRem k • vRem k) := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin r => y j = 0) (fun j => ε j • v j)).symm
        rw [hsplit, add_comm]
        congr 1
        · have hnot : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ y j = 0), ε j • v j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ y j = 0), y j • v j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnotRem : j ∉ Rem := by
              simp only [Rem, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            simp [ε, hnotRem]
          rw [hnot]
          have hzero : ∑ j ∈ Rem, y j • v j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have h0 := (Finset.mem_filter.mp hj).2
              simp [h0]
          have hysplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin r => y j = 0) (fun j => y j • v j)).symm
          rw [hysplit, show Finset.univ.filter (fun j : Fin r => y j = 0) = Rem from rfl,
            hzero, zero_add]
        · refine (Finset.sum_bij (fun (k : Fin Rem.card) _ => emb k)
            (fun k _ => Finset.orderEmbOfFin_mem Rem rfl k)
            (fun _ _ _ _ h => emb.injective h)
            (fun j hj => ⟨iso.symm ⟨j, hj⟩, Finset.mem_univ _, by
              change (iso (iso.symm ⟨j, hj⟩)).1 = j
              simp⟩)
            (fun k _ => by
              have hmem : emb k ∈ Rem := Finset.orderEmbOfFin_mem Rem rfl k
              simp only [ε, dite_eq_left hmem, vRem]
              have heq : iso.symm ⟨emb k, hmem⟩ = k := by
                apply iso.injective
                ext
                simp [iso, emb]
              rw [heq])).symm
      rw [hdecomp]
      have htri := norm_add_le (∑ j : Fin r, y j • v j) (∑ k : Fin Rem.card, εRem k • vRem k)
      have hcontr := spencerH_three_quarters_le hr hrd hRem_le_34
      linarith [spencerH_nonneg d r]
end SharpSteinitz
