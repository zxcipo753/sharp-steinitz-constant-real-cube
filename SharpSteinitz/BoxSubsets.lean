module

public import SharpSteinitz.TreeEstimates
public import SharpSteinitz.IntervalBoxSpec
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

/-!
# SharpSteinitz.BoxSubsets

Lean 4 formalization of Section 16 (Theorem 11 and Corollary 12 of `main.tex`, `v2.0.0`):
- **Unconditional** upper bound `τ(d) ≤ (C √d)^d` and attainment of `τ(d)` (Theorem 11, Part 1);
- **Unconditional** finiteness/attainment of the sign-cube Davenport constant `D({-1, 1}^d)` and
  the exact comparison `D({-1, 1}^d) - 1 ≤ τ(d)` for every `d ≥ 1` (Theorem 11, Part 2);
- **Unconditional** sufficiency of subadditivity tests through length `τ(d)` on `[-N, N]^d ∩ ℤ^d`
  and **unconditional** construction of a counterexample `(N, r, f)` passing all tests through
  length `t - 2` (with repetitions) and failing at length `t - 1` from any primitive nonnegative
  sign relation of length `t ≥ 4` (§16.1);
- **Exact algebraic reductions** from the cited classical theorem `AlonVuProp343`
  (Alon and Vũ, JCTA 1997, Proposition 3.4.3) to the numerical lower bound `(c √d)^d ≤ τ(d)`
  (Theorem 11, Part 3) and Corollary 12 (`corollaryArityFromAlonVu`).
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Part 1: Unconditional Upper Bound on `τ(d)` (Theorem 11, Part 1) -/

lemma boxTau_ge_two {d l : ℕ} (h : SpecDefs.boxSubsetProp d l) : 2 ≤ l := by
  have hv : ∀ (j : Fin 2) (i : Fin d), (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun _ _ => ⟨by norm_num, by norm_num⟩
  have hsum : ∀ i : Fin d, (∑ _j : Fin 2, (0 : Fin d → ℝ)) i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; simp
  obtain ⟨S, hS2, hSl, _⟩ := h 2 le_rfl (fun _ => 0) hv hsum
  omega

/-- Unconditional upper bound `boxSubsetProp d (2 * B^d)` via Corollary 2 and unit-cube pigeonhole. -/
theorem exists_boxSubsetProp_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ l : ℕ, SpecDefs.boxSubsetProp d l ∧ (l : ℝ) ≤ (C * Real.sqrt (d : ℝ)) ^ d := by
  obtain ⟨_, C0, hC0_pos, horders⟩ := cor_sharp_orders
  refine ⟨8 * C0 + 8, by positivity, fun d hd => ?_⟩
  let R : ℝ := 2 * C0 * Real.sqrt (d : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let B : ℕ := Nat.ceil (2 * R) + 1
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  have h2R_lt_B : 2 * R < (B : ℝ) := by
    dsimp only [B]
    have h1 := Nat.le_ceil (2 * R)
    push_cast
    linarith
  let M : ℕ := B ^ d
  refine ⟨2 * M, ?_, ?_⟩
  · intro n hn2 v hv hV
    by_cases hle : n ≤ 2 * M
    · refine ⟨Finset.univ, by simpa using hn2, by simpa using hle, hV⟩
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨π, hπ⟩ := (horders d n hd hn1 v hv).2
      have hV_norm : ‖∑ j : Fin n, v j‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
        intro i
        rw [Real.norm_eq_abs, abs_le]
        exact hV i
      -- Consider the M + 1 even prefixes P(j) for j : Fin (M + 1)
      let P : Fin (M + 1) → Fin d → ℝ := fun j =>
        ∑ r : Fin (2 * j.1), v (π (Fin.castLE (by omega) r))
      have hP_norm : ∀ j : Fin (M + 1), ‖P j‖ ≤ R := fun j => by
        have h1 := hπ (2 * j.1) (by omega)
        have htri := norm_add_le
          (P j - (((2 * j.1 : ℕ) : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i))
          ((((2 * j.1 : ℕ) : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i))
        rw [sub_add_cancel] at htri
        have hfrac : (((2 * j.1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hn1)]
          exact_mod_cast (show 2 * j.1 ≤ n by omega)
        have hsmul : ‖(((2 * j.1 : ℕ) : ℝ) / (n : ℝ)) • (∑ i : Fin n, v i)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (((2 * j.1 : ℕ) : ℝ) / (n : ℝ)) * ‖∑ i : Fin n, v i‖
              ≤ 1 * 1 := mul_le_mul hfrac hV_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        dsimp only [R]
        linarith
      -- Map each P(j) into the M = B^d grid cells
      let cell : Fin (M + 1) → Fin d → Fin B := fun j i =>
        ⟨min (Int.toNat ⌊P j i + R⌋) (B - 1), by omega⟩
      have hcard_lt : Fintype.card (Fin d → Fin B) < Fintype.card (Fin (M + 1)) := by
        simp [M]
      obtain ⟨j₁, j₂, hne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard_lt
      -- Order j₁, j₂ as a < b
      have hex_pair : ∃ a b : Fin (M + 1), a.1 < b.1 ∧ cell a = cell b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨j₁, j₂, hlt, hcell_eq⟩
        · exact ⟨j₂, j₁, hgt, hcell_eq.symm⟩
      obtain ⟨a, b, hab, hab_cell⟩ := hex_pair
      -- Build subset S = {π(r) | 2 * a ≤ r < 2 * b}
      let S : Finset (Fin n) := Finset.univ.filter (fun idx : Fin n =>
        2 * a.1 ≤ (π.symm idx).1 ∧ (π.symm idx).1 < 2 * b.1)
      have hS_card : S.card = 2 * (b.1 - a.1) := by
        have hbij : S.card = (Finset.univ.filter (fun r : Fin n => 2 * a.1 ≤ r.1 ∧ r.1 < 2 * b.1)).card := by
          refine Finset.card_bij (fun idx _ => π.symm idx)
            (fun idx hidx => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
              exact hidx)
            (fun _ _ _ _ h => π.symm.injective h)
            (fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              refine ⟨π r, ?_, π.symm_apply_apply r⟩
              simp [S, hr])
        rw [hbij]
        have hcard2 : (Finset.univ.filter (fun r : Fin n => 2 * a.1 ≤ r.1 ∧ r.1 < 2 * b.1)).card =
            (Finset.Ico (2 * a.1) (2 * b.1)).card := by
          refine Finset.card_bij (fun r _ => r.1)
            (fun r hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢
              exact hr)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => by
              simp only [Finset.mem_Ico] at hm
              refine ⟨⟨m, by omega⟩, by simp [hm], rfl⟩)
        rw [hcard2, Nat.card_Ico]
        omega
      have hS_sum : ∑ idx ∈ S, v idx = P b - P a := by
        have hPa : P a = ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < 2 * a.1), v idx := by
          refine Finset.sum_bij (fun (r : Fin (2 * a.1)) _ => π (Fin.castLE (by omega) r))
            (fun r _ => by simp [Fin.castLE])
            (fun _ _ _ _ h => Fin.castLE_injective _ (π.injective h))
            (fun idx hidx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              exact ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, by simp [Fin.castLE]⟩)
            (fun _ _ => rfl)
        have hPb : P b = ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < 2 * b.1), v idx := by
          refine Finset.sum_bij (fun (r : Fin (2 * b.1)) _ => π (Fin.castLE (by omega) r))
            (fun r _ => by simp [Fin.castLE])
            (fun _ _ _ _ h => Fin.castLE_injective _ (π.injective h))
            (fun idx hidx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              exact ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, by simp [Fin.castLE]⟩)
            (fun _ _ => rfl)
        have hadd : (∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < 2 * a.1), v idx) +
            (∑ idx ∈ S, v idx) =
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < 2 * b.1), v idx := by
          rw [← Finset.sum_union]
          · congr 1; ext idx
            simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · rw [Finset.disjoint_left]
            intro idx h1 h2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
        rw [hPa, hPb]
        exact eq_sub_of_add_eq' hadd
      refine ⟨S, by omega, by omega, fun i => ?_⟩
      rw [hS_sum, Pi.sub_apply]
      have ha_abs : |P a i| ≤ R := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P a) i).trans (hP_norm a)
      have hb_abs : |P b i| ≤ R := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P b) i).trans (hP_norm b)
      have ha_lo : 0 ≤ P a i + R := by linarith [(abs_le.mp ha_abs).1]
      have ha_hi : P a i + R < (B : ℝ) := by linarith [(abs_le.mp ha_abs).2]
      have hb_lo : 0 ≤ P b i + R := by linarith [(abs_le.mp hb_abs).1]
      have hb_hi : P b i + R < (B : ℝ) := by linarith [(abs_le.mp hb_abs).2]
      have hfa_nn : 0 ≤ ⌊P a i + R⌋ := Int.floor_nonneg.mpr ha_lo
      have hfb_nn : 0 ≤ ⌊P b i + R⌋ := Int.floor_nonneg.mpr hb_lo
      have hfa_lt : ⌊P a i + R⌋ < (B : ℤ) := Int.floor_lt.mpr ha_hi
      have hfb_lt : ⌊P b i + R⌋ < (B : ℤ) := Int.floor_lt.mpr hb_hi
      have hca_eq : (cell a i).1 = Int.toNat ⌊P a i + R⌋ := by
        dsimp only [cell]
        exact min_eq_left (by omega)
      have hcb_eq : (cell b i).1 = Int.toNat ⌊P b i + R⌋ := by
        dsimp only [cell]
        exact min_eq_left (by omega)
      have hfl_eq : ⌊P a i + R⌋ = ⌊P b i + R⌋ := by
        have hv_eq : (cell a i).1 = (cell b i).1 := congrArg Fin.val (congrFun hab_cell i)
        rw [hca_eq, hcb_eq] at hv_eq
        omega
      have ha1 := Int.floor_le (P a i + R)
      have ha2 := Int.lt_floor_add_one (P a i + R)
      have hb1 := Int.floor_le (P b i + R)
      have hb2 := Int.lt_floor_add_one (P b i + R)
      rw [hfl_eq] at ha1 ha2
      exact ⟨by linarith, by linarith⟩
  · -- Numeric bound: 2 * B^d ≤ ((8 C0 + 8) * √d)^d
    have hrt1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    have hB_le : (B : ℝ) ≤ (4 * C0 + 4) * Real.sqrt (d : ℝ) := by
      dsimp only [B, R]
      have hceil : (Nat.ceil (2 * (2 * C0 * Real.sqrt (d : ℝ) + 1)) : ℝ) <
          2 * (2 * C0 * Real.sqrt (d : ℝ) + 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      push_cast
      nlinarith
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [M]
    push_cast
    calc (2 : ℝ) * (B : ℝ) ^ d
        ≤ (2 : ℝ) ^ d * ((4 * C0 + 4) * Real.sqrt (d : ℝ)) ^ d :=
          mul_le_mul h2_le (pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le d)
            (pow_nonneg (Nat.cast_nonneg B) d) (by positivity)
      _ = (2 * ((4 * C0 + 4) * Real.sqrt (d : ℝ))) ^ d := (mul_pow _ _ d).symm
      _ = ((8 * C0 + 8) * Real.sqrt (d : ℝ)) ^ d := by ring

/-! ### Part 2: Attainment of `D({-1, 1}^d)` and Exact Comparison `D({-1, 1}^d) - 1 ≤ τ(d)` -/

lemma isMinimalZeroSumSignLen_two {d : ℕ} (hd : 1 ≤ d) : SpecDefs.IsMinimalZeroSumSignLen d 2 := by
  refine ⟨by omega, fun j _ => if j.1 = 0 then 1 else -1, ?_, ?_, ?_⟩
  · intro j _; dsimp only; split_ifs <;> simp
  · ext i; simp [Fin.sum_univ_two]
  · intro S hne hnot_univ hsum
    have h1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      have hlt : S.card < 2 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnot_univ)
        simpa using this
      omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at hsum
    have h0 := congrFun hsum ⟨0, hd⟩
    simp only [Pi.zero_apply] at h0
    split_ifs at h0 <;> norm_num at h0

lemma isMinimalZeroSumSignLen_even {d t : ℕ} (hd : 1 ≤ d)
    (ht : SpecDefs.IsMinimalZeroSumSignLen d t) : Even t := by
  obtain ⟨_, u, hu_sign, hu_sum, _⟩ := ht
  let z : Fin t → ℤ := fun j => if u j ⟨0, hd⟩ = 1 then 1 else -1
  have hz_cast : ∀ j, (z j : ℝ) = u j ⟨0, hd⟩ := fun j => by
    dsimp only [z]
    rcases hu_sign j ⟨0, hd⟩ with h | h <;> (rw [h]; norm_num)
  have hz_sum : ∑ j : Fin t, z j = 0 := by
    have hr : ((∑ j : Fin t, z j : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [hz_cast]
      simpa using congrFun hu_sum ⟨0, hd⟩
    exact_mod_cast hr
  have hmod : (∑ j : Fin t, z j) % 2 = (t : ℤ) % 2 := by
    have hdiff : ∑ j : Fin t, (z j - 1) = (∑ j : Fin t, z j) - (t : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hdvd : (2 : ℤ) ∣ ∑ j : Fin t, (z j - 1) := by
      refine Finset.dvd_sum fun j _ => ?_
      dsimp only [z]
      split_ifs <;> norm_num
    rw [hdiff] at hdvd
    omega
  rw [hz_sum] at hmod
  exact ⟨t / 2, by omega⟩

lemma isMinimalZeroSumSignLen_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {t : ℕ | SpecDefs.IsMinimalZeroSumSignLen d t} := by
  obtain ⟨_, C0, hC0_pos, horders⟩ := cor_sharp_orders
  let R : ℕ := Nat.floor (C0 * Real.sqrt (d : ℝ))
  let L : ℕ := 2 * R + 1
  refine ⟨L ^ d, ?_⟩
  intro t ht
  obtain ⟨ht1, u, hu_sign, hu_sum, hu_min⟩ := ht
  have hu_cube : ∀ j i, u j i ∈ Set.Icc (-1 : ℝ) 1 := fun j i => by
    rcases hu_sign j i with h | h <;> simp [h]
  obtain ⟨π, hπ⟩ := (horders d t hd ht1 u hu_cube).1 hu_sum
  -- Represent u as integer vectors so every prefix is an integer lattice point in [-R, R]^d
  let uZ : Fin t → Fin d → ℤ := fun j i => if u j i = 1 then 1 else -1
  have huZ_cast : ∀ j i, (uZ j i : ℝ) = u j i := fun j i => by
    dsimp only [uZ]
    rcases hu_sign j i with h | h <;> (rw [h]; norm_num)
  let PZ : Fin t → Fin d → ℤ := fun k i =>
    ∑ j : Fin k.1, uZ (π (Fin.castLE (by omega) j)) i
  have hPZ_cast : ∀ k : Fin t, ∀ i : Fin d,
      (PZ k i : ℝ) = (∑ j : Fin k.1, u (π (Fin.castLE (by omega) j))) i := fun k i => by
    dsimp only [PZ]
    rw [Int.cast_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => huZ_cast _ i
  have hPZ_bound : ∀ k : Fin t, ∀ i : Fin d, -(R : ℤ) ≤ PZ k i ∧ PZ k i ≤ (R : ℤ) := by
    intro k i
    have hnorm := hπ k.1 (by omega)
    have habs : |(PZ k i : ℝ)| ≤ C0 * Real.sqrt (d : ℝ) := by
      rw [hPZ_cast k i]
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm _ i).trans hnorm
    have hR : |PZ k i| ≤ (R : ℤ) := by
      have h1 : ((|PZ k i| : ℤ) : ℝ) ≤ C0 * Real.sqrt (d : ℝ) := by rw [Int.cast_abs]; exact habs
      have h2 : |PZ k i| ≤ ⌊C0 * Real.sqrt (d : ℝ)⌋ := Int.le_floor.mpr h1
      have h3 : ⌊C0 * Real.sqrt (d : ℝ)⌋ = (R : ℤ) :=
        (Int.natCast_floor_eq_floor (by positivity)).symm
      omega
    exact abs_le.mp hR
  -- Map each prefix k : Fin t into Fin d → Fin L; minimality makes this map injective!
  let enc : Fin t → Fin d → Fin L := fun k i =>
    ⟨Int.toNat (PZ k i + (R : ℤ)), by
      have := hPZ_bound k i; dsimp only [L]; omega⟩
  have henc_inj : Function.Injective enc := by
    intro k₁ k₂ heq
    by_contra hne
    have hpair : ∃ a b : Fin t, a.1 < b.1 ∧ PZ a = PZ b := by
      have hPZ_eq : PZ k₁ = PZ k₂ := by
        ext i
        have h1 := congrArg Fin.val (congrFun heq i)
        dsimp only [enc] at h1
        have hb1 := hPZ_bound k₁ i
        have hb2 := hPZ_bound k₂ i
        omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨k₁, k₂, hlt, hPZ_eq⟩
      · exact ⟨k₂, k₁, hgt, hPZ_eq.symm⟩
    obtain ⟨a, b, hab, hPZ_ab⟩ := hpair
    let S : Finset (Fin t) := Finset.univ.filter (fun idx : Fin t =>
      a.1 ≤ (π.symm idx).1 ∧ (π.symm idx).1 < b.1)
    have hS_ne : S.Nonempty := ⟨π a, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact ⟨le_rfl, hab⟩⟩
    have hS_proper : S ≠ Finset.univ := by
      intro huniv
      have hmem : π ⟨t - 1, by omega⟩ ∈ S := by rw [huniv]; exact Finset.mem_univ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hmem
      omega
    have hS_sum : ∑ idx ∈ S, u idx = 0 := by
      ext i
      have ha_le : a.1 ≤ t := a.2.le
      have hb_le : b.1 ≤ t := b.2.le
      have hPa : (PZ a i : ℝ) = ∑ idx ∈ Finset.univ.filter (fun idx : Fin t => (π.symm idx).1 < a.1), u idx i := by
        rw [hPZ_cast a i, Finset.sum_apply]
        refine Finset.sum_bij (fun (j : Fin a.1) _ => π (Fin.castLE ha_le j))
          (fun j _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, Fin.val_castLE]
            exact j.2)
          (fun _ _ _ _ h => Fin.castLE_injective ha_le (π.injective h))
          (fun idx hidx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            refine ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, ?_⟩
            have hcast : Fin.castLE ha_le ⟨(π.symm idx).1, hidx⟩ = π.symm idx := Fin.ext rfl
            rw [hcast, Equiv.apply_symm_apply])
          (fun _ _ => rfl)
      have hPb : (PZ b i : ℝ) = ∑ idx ∈ Finset.univ.filter (fun idx : Fin t => (π.symm idx).1 < b.1), u idx i := by
        rw [hPZ_cast b i, Finset.sum_apply]
        refine Finset.sum_bij (fun (j : Fin b.1) _ => π (Fin.castLE hb_le j))
          (fun j _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, Fin.val_castLE]
            exact j.2)
          (fun _ _ _ _ h => Fin.castLE_injective hb_le (π.injective h))
          (fun idx hidx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            refine ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, ?_⟩
            have hcast : Fin.castLE hb_le ⟨(π.symm idx).1, hidx⟩ = π.symm idx := Fin.ext rfl
            rw [hcast, Equiv.apply_symm_apply])
          (fun _ _ => rfl)
      have hadd : (∑ idx ∈ Finset.univ.filter (fun idx : Fin t => (π.symm idx).1 < a.1), u idx i) +
          (∑ idx ∈ S, u idx i) =
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin t => (π.symm idx).1 < b.1), u idx i := by
        rw [← Finset.sum_union]
        · congr 1; ext idx
          simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · rw [Finset.disjoint_left]
          intro idx h1 h2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
      rw [Finset.sum_apply, Pi.zero_apply]
      have hEq : (PZ a i : ℝ) = (PZ b i : ℝ) := by rw [hPZ_ab]
      linarith
    exact hu_min S hS_ne hS_proper hS_sum
  have hcard := Fintype.card_le_of_injective enc henc_inj
  simpa using hcard

/-- Exact parity interval lemma (`eq:parity` in §16): if `t ≥ 4`, `2 ≤ k ≤ t - 1`, and
`-(2 t) ≤ (2 t - 1) b - k ≤ 2 t`, then `b = 0 ∨ b = 1`. -/
lemma box_parity_interval {t k : ℕ} {b : ℤ} (ht : 4 ≤ t) (hk2 : 2 ≤ k) (hkt : k ≤ t - 1)
    (hlo : -(2 * (t : ℤ)) ≤ (2 * (t : ℤ) - 1) * b - (k : ℤ))
    (hhi : (2 * (t : ℤ) - 1) * b - (k : ℤ) ≤ 2 * (t : ℤ)) :
    b = 0 ∨ b = 1 := by
  have hlt2 : b < 2 := by
    by_contra hge
    have hb2 : 2 ≤ b := by omega
    have h1 : (2 * (t : ℤ) - 1) * 2 ≤ (2 * (t : ℤ) - 1) * b :=
      mul_le_mul_of_nonneg_left hb2 (by omega)
    omega
  have hgt_m1 : -1 < b := by
    by_contra hle
    have hbm1 : b ≤ -1 := by omega
    have h1 : (2 * (t : ℤ) - 1) * b ≤ (2 * (t : ℤ) - 1) * (-1) :=
      mul_le_mul_of_nonneg_left hbm1 (by omega)
    omega
  omega

/-- Direct perturbation comparison (Theorem 11, Part 2): for every minimal zero-sum sign list of
length `t` in dimension `d ≥ 1`, `t - 1 ≤ boxTau d`. -/
theorem minimal_sign_len_sub_one_le_boxTau {d t : ℕ} (hd : 1 ≤ d)
    (htau : SpecDefs.boxSubsetProp d (SpecDefs.boxTau d))
    (ht : SpecDefs.IsMinimalZeroSumSignLen d t) :
    t - 1 ≤ SpecDefs.boxTau d := by
  have htau2 : 2 ≤ SpecDefs.boxTau d := boxTau_ge_two htau
  have hev := isMinimalZeroSumSignLen_even hd ht
  obtain ⟨ht1, u, hu_sign, hu_sum, hu_min⟩ := ht
  by_cases ht_le2 : t ≤ 2
  · omega
  have ht4 : 4 ≤ t := by
    rcases hev with ⟨m, hm⟩
    omega
  -- Reflect coordinates so the last vector u(t - 1) becomes -1
  let lastIdx : Fin t := ⟨t - 1, by omega⟩
  let sgn : Fin d → ℝ := fun i => -u lastIdx i
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i => by
    dsimp only [sgn]; rcases hu_sign lastIdx i with h | h <;> simp [h]
  let u' : Fin t → Fin d → ℝ := fun j i => sgn i * u j i
  have hu'_sign : ∀ j i, u' j i = 1 ∨ u' j i = -1 := fun j i => by
    dsimp only [u', sgn]
    rcases hu_sign lastIdx i with h1 | h1 <;> rcases hu_sign j i with h2 | h2 <;> simp [h1, h2]
  have hu'_last : ∀ i, u' lastIdx i = -1 := fun i => by
    dsimp only [u', sgn]
    rcases hu_sign lastIdx i with h | h <;> simp [h]
  have hu'_sum : ∑ j : Fin t, u' j = 0 := by
    ext i
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [u', ← Finset.mul_sum]
    have h0 := congrFun hu_sum i
    rw [Finset.sum_apply, Pi.zero_apply] at h0
    rw [h0, mul_zero]
  have hu'_min : ∀ S : Finset (Fin t), S.Nonempty → S ≠ Finset.univ → ∑ j ∈ S, u' j ≠ 0 := by
    intro S hne hnu hsum
    apply hu_min S hne hnu
    ext i
    have h0 := congrFun hsum i
    rw [Finset.sum_apply, Pi.zero_apply] at h0 ⊢
    simp only [u', ← Finset.mul_sum] at h0
    have hsgn_ne : sgn i ≠ 0 := by
      dsimp only [sgn]; rcases hu_sign lastIdx i with h | h <;> norm_num [h]
    exact (mul_eq_zero.mp h0).resolve_left hsgn_ne
  -- Perturbed vectors v_j = (1 - 1/(2t)) u'_j - 1/(2t) for j : Fin (t - 1)
  let v : Fin (t - 1) → Fin d → ℝ := fun j i =>
    (1 - 1 / (2 * (t : ℝ))) * u' ⟨j.1, by omega⟩ i - 1 / (2 * (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hv_cube : ∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1 := fun j i => by
    dsimp only [v]
    have h1 : (0 : ℝ) < 1 / (2 * (t : ℝ)) := by positivity
    have h2 : 1 / (2 * (t : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * t by omega)
    rcases hu'_sign ⟨j.1, by omega⟩ i with h | h <;> rw [h] <;> constructor <;> linarith
  have hv_sum : ∀ i, (∑ j : Fin (t - 1), v j) i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    rw [Finset.sum_apply]
    have hu_prev : ∑ j : Fin (t - 1), u' ⟨j.1, by omega⟩ i = 1 := by
      have hsplit : ∑ j : Fin t, u' j i =
          (∑ j : Fin (t - 1), u' ⟨j.1, by omega⟩ i) + u' lastIdx i := by
        let eqv : Fin ((t - 1) + 1) ≃ Fin t := finCongr (by omega)
        rw [← Equiv.sum_comp eqv (fun j => u' j i), Fin.sum_univ_castSucc]
        rfl
      have h0 := congrFun hu'_sum i
      rw [Finset.sum_apply, Pi.zero_apply] at h0
      rw [h0, hu'_last i] at hsplit
      linarith
    have hcalc : ∑ j : Fin (t - 1), v j i = (1 : ℝ) / 2 := by
      dsimp only [v]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu_prev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      field_simp
      ring
    rw [hcalc]
    constructor <;> norm_num
  obtain ⟨S, hS2, hStau, hS_cube⟩ := htau (t - 1) (by omega) v hv_cube hv_sum
  -- Prove S.card = t - 1 using eq:parity
  have hS_le : S.card ≤ t - 1 := by
    have := Finset.card_le_univ S
    simpa using this
  let uZ : Fin (t - 1) → Fin d → ℤ := fun j i => if u' ⟨j.1, by omega⟩ i = 1 then 1 else -1
  have huZ_cast : ∀ j i, (uZ j i : ℝ) = u' ⟨j.1, by omega⟩ i := fun j i => by
    dsimp only [uZ]; rcases hu'_sign ⟨j.1, by omega⟩ i with h | h <;> (rw [h]; norm_num)
  let b : Fin d → ℤ := fun i => ∑ j ∈ S, uZ j i
  have hb_01 : ∀ i, b i = 0 ∨ b i = 1 := by
    intro i
    have hmem := hS_cube i
    rw [Finset.sum_apply] at hmem
    have hident : 2 * (t : ℝ) * (∑ j ∈ S, v j i) =
        (2 * (t : ℝ) - 1) * (b i : ℝ) - (S.card : ℝ) := by
      dsimp only [v, b]
      rw [Int.cast_sum]
      simp_rw [huZ_cast]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hlo_r : -(2 * (t : ℝ)) ≤ (2 * (t : ℝ) - 1) * (b i : ℝ) - (S.card : ℝ) := by
      rw [← hident]; nlinarith [hmem.1]
    have hhi_r : (2 * (t : ℝ) - 1) * (b i : ℝ) - (S.card : ℝ) ≤ 2 * (t : ℝ) := by
      rw [← hident]; nlinarith [hmem.2]
    have hlo : -(2 * (t : ℤ)) ≤ (2 * (t : ℤ) - 1) * b i - (S.card : ℤ) := by exact_mod_cast hlo_r
    have hhi : (2 * (t : ℤ) - 1) * b i - (S.card : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast hhi_r
    exact box_parity_interval ht4 hS2 hS_le hlo hhi
  have hb_parity : ∀ i, (b i - (S.card : ℤ)) % 2 = 0 := by
    intro i
    have hdvd : (2 : ℤ) ∣ b i - (S.card : ℤ) := by
      have heq : b i - (S.card : ℤ) = ∑ j ∈ S, (uZ j i - 1) := by
        dsimp only [b]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]
      refine Finset.dvd_sum fun j _ => ?_
      dsimp only [uZ]; split_ifs <;> norm_num
    omega
  -- Map S into Fin t via Fin.castLE (by omega)
  let emb : Fin (t - 1) ↪ Fin t := ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let S' : Finset (Fin t) := S.map emb
  rcases Nat.even_or_odd S.card with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- Even S.card forces b = 0, contradicting minimality of u'
    have hb0 : ∀ i, b i = 0 := fun i => by
      have hp := hb_parity i
      rcases hb_01 i with h | h <;> omega
    exfalso
    apply hu'_min S' (Finset.Nonempty.map (f := emb) (Finset.card_pos.mp (show 0 < S.card by omega)))
    · intro huniv
      have hcard : S'.card = t := by rw [huniv]; simp
      rw [Finset.card_map] at hcard
      omega
    · ext i
      rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_map]
      have hcast : (∑ j ∈ S, u' (emb j) i) = (b i : ℝ) := by
        dsimp only [b, emb]; rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => (huZ_cast j i).symm
      rw [hcast, hb0 i, Int.cast_zero]
  · -- Odd S.card forces b = 1, so S' ∪ {lastIdx} sums to 0, hence S' ∪ {lastIdx} = univ
    have hb1 : ∀ i, b i = 1 := fun i => by
      have hp := hb_parity i
      rcases hb_01 i with h | h <;> omega
    have hnot_mem : lastIdx ∉ S' := by
      intro hmem
      simp only [S', Finset.mem_map, emb] at hmem
      rcases hmem with ⟨j, _, hj⟩
      have hval : j.1 = t - 1 := congrArg Fin.val hj
      have hj_lt : j.1 < t - 1 := j.2
      omega
    have hsum_ins : ∑ j ∈ insert lastIdx S', u' j = 0 := by
      ext i
      rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_insert hnot_mem, Finset.sum_map, hu'_last i]
      have hcast : (∑ j ∈ S, u' (emb j) i) = (b i : ℝ) := by
        dsimp only [b, emb]; rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => (huZ_cast j i).symm
      rw [hcast, hb1 i, Int.cast_one]
      ring
    have huniv : insert lastIdx S' = Finset.univ := by
      by_contra hne
      exact hu'_min (insert lastIdx S') (Finset.insert_nonempty _ _) hne hsum_ins
    have hcard : (insert lastIdx S').card = t := by rw [huniv]; simp
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map] at hcard
    omega

/-- **Gate 09 (`SpecGate.boxUpperAndDavenport`)**: unconditional proof! -/
theorem thm_boxUpperAndDavenport : SpecGate.boxUpperAndDavenport := by
  obtain ⟨C, hC_pos, hupper⟩ := exists_boxSubsetProp_upper
  have htau_mem : ∀ d : ℕ, 1 ≤ d → SpecDefs.boxSubsetProp d (SpecDefs.boxTau d) := fun d hd => by
    obtain ⟨l, hl, _⟩ := hupper d hd
    exact Nat.sInf_mem (s := {l : ℕ | SpecDefs.boxSubsetProp d l}) ⟨l, hl⟩
  constructor
  · refine ⟨C, hC_pos, fun d hd => ⟨htau_mem d hd, ?_⟩⟩
    obtain ⟨l, hl, hle⟩ := hupper d hd
    have hinf_le : SpecDefs.boxTau d ≤ l := Nat.sInf_le hl
    exact (by exact_mod_cast hinf_le : (SpecDefs.boxTau d : ℝ) ≤ (l : ℝ)).trans hle
  · intro d hd
    have hne : {t : ℕ | SpecDefs.IsMinimalZeroSumSignLen d t}.Nonempty :=
      ⟨2, isMinimalZeroSumSignLen_two hd⟩
    have hbdd := isMinimalZeroSumSignLen_bddAbove hd
    have hmem : SpecDefs.IsMinimalZeroSumSignLen d (SpecDefs.signDavenport d) :=
      Nat.sSup_mem hne hbdd
    refine ⟨hmem, fun t ht => le_csSup hbdd ht, ?_⟩
    exact minimal_sign_len_sub_one_le_boxTau hd (htau_mem d hd) hmem

/-! ### Part 3: Section 16.1 Unconditional Sufficiency & Primitive-Relation Construction -/

/-- Unconditional sufficiency of subadditivity tests through length `τ(d)` (§16.1). -/
theorem subadditivity_sufficiency :
    ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N → ∀ (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
      r ∈ SpecDefs.IntBox d N → f r = 1 →
      SpecDefs.PassesSubaddTests d N (SpecDefs.boxTau d) f →
      ∀ (m : ℕ) (x : Fin m → Fin d → ℤ), 1 ≤ m →
        (∀ i, x i ∈ SpecDefs.IntBox d N) → (∑ i, x i = r) →
        (1 : ℝ) ≤ ∑ i, f (x i) := by
  intro d N hd hN r f hr_box hfr hpass m
  have htau_prop : SpecDefs.boxSubsetProp d (SpecDefs.boxTau d) :=
    (thm_boxUpperAndDavenport.1.choose_spec.2 d hd).1
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hm1 hx_box hx_sum
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      rw [Fin.sum_univ_one] at hx_sum ⊢
      rw [hx_sum, hfr]
    have hm2 : 2 ≤ m := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let v : Fin m → Fin d → ℝ := fun j i => (x j i : ℝ) / (N : ℝ)
    have hv_cube : ∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1 := fun j i => by
      dsimp only [v]
      have hxj := hx_box j i
      have hlo : -((N : ℝ)) ≤ (x j i : ℝ) := by exact_mod_cast hxj.1
      have hhi : (x j i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxj.2
      constructor
      · rw [le_div_iff₀ hN_pos]; linarith
      · rw [div_le_iff₀ hN_pos]; linarith
    have hv_sum : ∀ i, (∑ j : Fin m, v j) i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
      rw [Finset.sum_apply]
      have heq : ∑ j : Fin m, v j i = (r i : ℝ) / (N : ℝ) := by
        dsimp only [v]
        rw [← Finset.sum_div, ← hx_sum, Finset.sum_apply, Int.cast_sum]
      rw [heq]
      have hri := hr_box i
      have hlo : -((N : ℝ)) ≤ (r i : ℝ) := by exact_mod_cast hri.1
      have hhi : (r i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hri.2
      constructor
      · rw [le_div_iff₀ hN_pos]; linarith
      · rw [div_le_iff₀ hN_pos]; linarith
    obtain ⟨S, hS2, hStau, hS_cube⟩ := htau_prop m hm2 v hv_cube hv_sum
    let s : Fin d → ℤ := ∑ j ∈ S, x j
    have hs_box : s ∈ SpecDefs.IntBox d N := by
      intro i
      have hmem := hS_cube i
      rw [Finset.sum_apply] at hmem
      have heq : ∑ j ∈ S, v j i = (s i : ℝ) / (N : ℝ) := by
        dsimp only [v, s]
        rw [← Finset.sum_div, Finset.sum_apply, Int.cast_sum]
      rw [heq] at hmem
      have hlo_r : -((N : ℝ)) ≤ (s i : ℝ) := by
        have := (le_div_iff₀ hN_pos).mp hmem.1; linarith
      have hhi_r : (s i : ℝ) ≤ (N : ℝ) := by
        have := (div_le_iff₀ hN_pos).mp hmem.2; linarith
      exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
    -- Apply subadditivity test of length S.card ≤ boxTau d
    let embS : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
    have htest : f s ≤ ∑ j ∈ S, f (x j) := by
      have hsum_s : ∑ k : Fin S.card, x (embS k) = s := by
        dsimp only [s]
        refine Finset.sum_bij (fun k _ => embS k)
          (fun k _ => Finset.orderEmbOfFin_mem S rfl k)
          (fun _ _ _ _ h => embS.injective h)
          (fun j hj => ⟨(S.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩)).1 = j; simp⟩)
          (fun _ _ => rfl)
      have hsum_f : ∑ k : Fin S.card, f (x (embS k)) = ∑ j ∈ S, f (x j) := by
        refine Finset.sum_bij (fun k _ => embS k)
          (fun k _ => Finset.orderEmbOfFin_mem S rfl k)
          (fun _ _ _ _ h => embS.injective h)
          (fun j hj => ⟨(S.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
            change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩)).1 = j; simp⟩)
          (fun _ _ => rfl)
      have ht := hpass S.card (by omega) hStau (fun k => x (embS k))
        (fun k => hx_box (embS k)) (by rw [hsum_s]; exact hs_box)
      rw [hsum_s, hsum_f] at ht
      exact ht
    -- Build shorter list replacing S by single element s
    let Rset : Finset (Fin m) := Sᶜ
    have hRcard : Rset.card + S.card = m := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      dsimp only [Rset]; omega
    let m' : ℕ := Rset.card + 1
    have hm'_lt : m' < m := by dsimp only [m']; omega
    have hm'_ge1 : 1 ≤ m' := by dsimp only [m']; omega
    let embR : Fin Rset.card ↪o Fin m := Rset.orderEmbOfFin rfl
    let x' : Fin m' → Fin d → ℤ := fun k =>
      if h : k.1 < Rset.card then x (embR ⟨k.1, h⟩) else s
    have hx'_box : ∀ k, x' k ∈ SpecDefs.IntBox d N := fun k => by
      dsimp only [x']; split_ifs with h
      · exact hx_box _
      · exact hs_box
    have hx'_sum : ∑ k : Fin m', x' k = r := by
      have hsplit : ∑ k : Fin m', x' k = (∑ k : Fin Rset.card, x (embR k)) + s := by
        dsimp only [m']
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by simp [x', k.2]
        · simp [x']
      have hR_sum : ∑ k : Fin Rset.card, x (embR k) = ∑ j ∈ Rset, x j := by
        refine Finset.sum_bij (fun k _ => embR k)
          (fun k _ => Finset.orderEmbOfFin_mem Rset rfl k)
          (fun _ _ _ _ h => embR.injective h)
          (fun j hj => ⟨(Rset.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
            change ((Rset.orderIsoOfFin rfl) ((Rset.orderIsoOfFin rfl).symm ⟨j, hj⟩)).1 = j; simp⟩)
          (fun _ _ => rfl)
      rw [hsplit, hR_sum]
      dsimp only [Rset, s]
      rw [add_comm, Finset.sum_add_sum_compl, hx_sum]
    have hih := ih m' hm'_lt x' hm'_ge1 hx'_box hx'_sum
    have hf_split : ∑ k : Fin m', f (x' k) = (∑ j ∈ Rset, f (x j)) + f s := by
      dsimp only [m']
      rw [Fin.sum_univ_castSucc]
      congr 1
      · have h1 : ∑ k : Fin Rset.card, f (x' k.castSucc) = ∑ k : Fin Rset.card, f (x (embR k)) :=
          Finset.sum_congr rfl fun k _ => by simp [x', k.2]
        rw [h1]
        refine Finset.sum_bij (fun k _ => embR k)
          (fun k _ => Finset.orderEmbOfFin_mem Rset rfl k)
          (fun _ _ _ _ h => embR.injective h)
          (fun j hj => ⟨(Rset.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
            change ((Rset.orderIsoOfFin rfl) ((Rset.orderIsoOfFin rfl).symm ⟨j, hj⟩)).1 = j; simp⟩)
          (fun _ _ => rfl)
      · simp [x']
    have htot_f : ∑ j : Fin m, f (x j) = (∑ j ∈ Rset, f (x j)) + ∑ j ∈ S, f (x j) := by
      dsimp only [Rset]; rw [add_comm, Finset.sum_add_sum_compl]
    linarith

/-- Helper: expand a multiplicity vector `w : Fin m → ℕ` into an indexed tuple of length `∑ w`. -/
lemma exists_list_with_counts {m : ℕ} (w : Fin m → ℕ) :
    ∃ idx : Fin (∑ j : Fin m, w j) → Fin m,
      ∀ j : Fin m, (Finset.univ.filter (fun k => idx k = j)).card = w j := by
  induction m with
  | zero =>
    refine ⟨fun k => Fin.elim0 (by simpa using k), fun j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨idx', hidx'⟩ := ih (fun j : Fin m => w j.castSucc)
    let Sprev := ∑ j : Fin m, w j.castSucc
    have hsum : ∑ j : Fin (m + 1), w j = Sprev + w (Fin.last m) := Fin.sum_univ_castSucc w
    let idx : Fin (∑ j : Fin (m + 1), w j) → Fin (m + 1) := fun k =>
      if h : k.1 < Sprev then (idx' ⟨k.1, h⟩).castSucc else Fin.last m
    refine ⟨idx, fun j => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · have hfilt : Finset.univ.filter (fun k : Fin (∑ j : Fin (m + 1), w j) => idx k = Fin.last m) =
          Finset.univ.filter (fun k : Fin (∑ j : Fin (m + 1), w j) => Sprev ≤ k.1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
        split_ifs with h
        · exact ⟨fun heq => absurd heq (Fin.castSucc_ne_last _), fun hle => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => rfl⟩
      rw [hfilt]
      have hcard : (Finset.univ.filter (fun k : Fin (∑ j : Fin (m + 1), w j) => Sprev ≤ k.1)).card =
          (Finset.Ico Sprev (∑ j : Fin (m + 1), w j)).card := by
        refine Finset.card_bij (fun k _ => k.1)
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hk ⊢
            exact ⟨hk, k.2⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => by
            simp only [Finset.mem_Ico] at ha
            exact ⟨⟨a, ha.2⟩, by simp [ha.1], rfl⟩)
      rw [hcard, Nat.card_Ico, hsum]
      omega
    · intro j0
      have hcard : (Finset.univ.filter (fun k : Fin (∑ j : Fin (m + 1), w j) => idx k = j0.castSucc)).card =
          (Finset.univ.filter (fun k : Fin Sprev => idx' k = j0)).card := by
        refine Finset.card_bij
          (fun k hk => ⟨k.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk
            by_contra hge
            rw [dite_eq_right hge] at hk
            exact (Fin.castSucc_ne_last j0) hk.symm⟩)
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hk ⊢
            by_cases hlt : k.1 < Sprev
            · rw [dite_eq_left hlt] at hk
              exact Fin.castSucc_inj.mp hk
            · rw [dite_eq_right hlt] at hk
              exact absurd hk.symm (Fin.castSucc_ne_last j0))
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
            simp [idx, k.2, hk])
      rw [hcard, hidx' j0]

/-- Unconditional Corollary 12 construction (§16.1): any primitive nonnegative sign relation of
length `t ≥ 4` produces `(N = t, r = (t/2)·1, f)` satisfying all symmetry/boundary conditions,
passing all subadditivity tests through length `t - 2` (with repetitions), and failing on a list
of length `t - 1` summing to `r`. -/
theorem subadditivity_of_primitive_sign_relation {d m : ℕ} (hd : 1 ≤ d)
    (A : Fin d → Fin m → ℤ) (w : Fin m → ℕ)
    (hprim : SpecDefs.IsPrimitiveNonnegSignRelation d m A w)
    (ht4 : 4 ≤ ∑ j : Fin m, w j) :
    let t : ℕ := ∑ j : Fin m, w j
    ∃ (N : ℕ) (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
      1 ≤ N ∧ r ∈ SpecDefs.IntBox d N ∧ r ≠ 0 ∧ f r = 1 ∧
      (∀ j : Fin d, f (Pi.single j (-(N : ℤ))) = 0) ∧
      (∀ x : Fin d → ℤ, x ∈ SpecDefs.IntBox d N → r - x ∈ SpecDefs.IntBox d N →
        f x + f (r - x) = 1) ∧
      SpecDefs.PassesSubaddTests d N (t - 2) f ∧
      ∃ (L : ℕ) (x : Fin L → Fin d → ℤ),
        L = t - 1 ∧ (∀ i, x i ∈ SpecDefs.IntBox d N) ∧ (∑ i, x i = r) ∧
        (∑ i, f (x i)) < 1 := by
  intro t
  have ht4' : 4 ≤ t := ht4
  obtain ⟨hA_sign, hAw, _, huniq⟩ := hprim
  -- Step 1: t is even and there exists j₀ with w j₀ ≥ 1
  have ht_even : Even t := by
    have h0 := hAw ⟨0, hd⟩
    have hdiff : ∑ j : Fin m, (A ⟨0, hd⟩ j - 1) * (w j : ℤ) =
        (∑ j : Fin m, A ⟨0, hd⟩ j * (w j : ℤ)) - (t : ℤ) := by
      dsimp only [t]
      rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdvd : (2 : ℤ) ∣ ∑ j : Fin m, (A ⟨0, hd⟩ j - 1) * (w j : ℤ) := by
      refine Finset.dvd_sum fun j _ => ?_
      rcases hA_sign ⟨0, hd⟩ j with h | h <;> rw [h]
      · simp
      · exact ⟨-(w j : ℤ), by ring⟩
    rw [hdiff, h0] at hdvd
    exact ⟨t / 2, by omega⟩
  have hex_j0 : ∃ j₀ : Fin m, 1 ≤ w j₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin m, w j = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j0
  -- Reflect rows of A so that column j₀ is all -1
  let A' : Fin d → Fin m → ℤ := fun i j => (-A i j₀) * A i j
  have hA'_sign : ∀ i j, A' i j = 1 ∨ A' i j = -1 := fun i j => by
    dsimp only [A']
    rcases hA_sign i j₀ with h1 | h1 <;> rcases hA_sign i j with h2 | h2 <;> simp [h1, h2]
  have hA'_j0 : ∀ i, A' i j₀ = -1 := fun i => by
    dsimp only [A']; rcases hA_sign i j₀ with h | h <;> simp [h]
  have hA'w : ∀ i, ∑ j : Fin m, A' i j * (w j : ℤ) = 0 := fun i => by
    have heq : ∑ j : Fin m, A' i j * (w j : ℤ) = (-A i j₀) * ∑ j : Fin m, A i j * (w j : ℤ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [A']; ring
    rw [heq, hAw i, mul_zero]
  have hA'_uniq : ∀ z : Fin m → ℤ, (∀ i, ∑ j : Fin m, A' i j * z j = 0) →
      ∃ q : ℤ, ∀ j, z j = q * (w j : ℤ) := by
    intro z hz
    apply huniq z
    intro i
    have h0 := hz i
    have heq : ∑ j : Fin m, A' i j * z j = (-A i j₀) * ∑ j : Fin m, A i j * z j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [A']; ring
    rw [heq] at h0
    have hne : (-A i j₀) ≠ 0 := by rcases hA_sign i j₀ with h | h <;> omega
    exact (mul_eq_zero.mp h0).resolve_left hne
  -- No nonzero nonnegative integral relation of length < t
  have hno_short_rel : ∀ c : Fin m → ℕ, (∀ i, ∑ j : Fin m, A' i j * (c j : ℤ) = 0) →
      1 ≤ ∑ j : Fin m, c j → t ≤ ∑ j : Fin m, c j := by
    intro c hc hpos
    obtain ⟨q, hq⟩ := hA'_uniq (fun j => (c j : ℤ)) hc
    have hsum_q : ((∑ j : Fin m, c j : ℕ) : ℤ) = q * (t : ℤ) := by
      dsimp only [t]
      rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hq j
    have ht_z : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4'
    have hc_z : (1 : ℤ) ≤ ((∑ j : Fin m, c j : ℕ) : ℤ) := by exact_mod_cast hpos
    have hq_ge1 : 1 ≤ q := by nlinarith
    have hle_z : (t : ℤ) ≤ ((∑ j : Fin m, c j : ℕ) : ℤ) := by nlinarith
    exact_mod_cast hle_z
  -- Set N = t, r = (t / 2) • 1, and shifted sign vectors s_j
  let r : Fin d → ℤ := fun _ => ((t / 2 : ℕ) : ℤ)
  have h2half : 2 * (t / 2) = t := by rcases ht_even with ⟨k, hk⟩; omega
  let w' : Fin m → ℕ := fun j => if j = j₀ then w j - 1 else w j
  have hw'_sum : ∑ j : Fin m, w' j = t - 1 := by
    have hadd : (∑ j : Fin m, w' j) + 1 = t := by
      dsimp only [w', t]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ w (Finset.mem_univ j₀)]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then w j - 1 else w j) =
          ∑ j ∈ Finset.univ.erase j₀, w j :=
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [ite_eq_left rfl, hrest]
      omega
    omega
  have hA'w' : ∀ i, ∑ j : Fin m, A' i j * (w' j : ℤ) = 1 := by
    intro i
    have hdiff : (∑ j : Fin m, A' i j * (w j : ℤ)) - (∑ j : Fin m, A' i j * (w' j : ℤ)) =
        A' i j₀ := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (A' i j * (w j : ℤ) - A' i j * (w' j : ℤ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          dsimp only [w']; rw [ite_eq_right (Finset.ne_of_mem_erase hj), sub_self]
      rw [hrest, add_zero]
      dsimp only [w']; rw [ite_eq_left rfl, Nat.cast_sub hj₀, Nat.cast_one]
      ring
    rw [hA'w i, hA'_j0 i] at hdiff
    omega
  let scol : Fin m → Fin d → ℤ := fun j i => if A' i j = 1 then (t : ℤ) - 1 else -(t : ℤ)
  have hscol_id : ∀ j i, 2 * scol j i = (2 * (t : ℤ) - 1) * A' i j - 1 := fun j i => by
    dsimp only [scol]
    rcases hA'_sign i j with h | h
    · rw [h, ite_eq_left rfl]; ring
    · rw [h, ite_eq_right (by norm_num)]; ring
  have hscol_box : ∀ j, scol j ∈ SpecDefs.IntBox d t := fun j i => by
    dsimp only [scol]; split_ifs <;> omega
  have hscol_sum_r : ∀ i, ∑ j : Fin m, (w' j : ℤ) * scol j i = r i := by
    intro i
    have h2 : 2 * (∑ j : Fin m, (w' j : ℤ) * scol j i) = 2 * r i := by
      rw [Finset.mul_sum]
      have hrew : ∑ j : Fin m, 2 * ((w' j : ℤ) * scol j i) =
          (2 * (t : ℤ) - 1) * (∑ j : Fin m, A' i j * (w' j : ℤ)) - ((∑ j : Fin m, w' j : ℕ) : ℤ) := by
        rw [Finset.mul_sum, Nat.cast_sum (s := Finset.univ) (f := w'), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc 2 * ((w' j : ℤ) * scol j i) = (w' j : ℤ) * (2 * scol j i) := by ring
          _ = (w' j : ℤ) * ((2 * (t : ℤ) - 1) * A' i j - 1) := by rw [hscol_id j i]
          _ = (2 * (t : ℤ) - 1) * (A' i j * (w' j : ℤ)) - (w' j : ℤ) := by ring
      rw [hrew, hA'w' i, hw'_sum, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      dsimp only [r]
      omega
    omega
  -- Exclusion 1: no sum of 2 ≤ q ≤ t - 2 elements of {scol j} (with repetitions) lies in IntBox d t
  have hexcl1 : ∀ (c : Fin m → ℕ), 2 ≤ ∑ j, c j → ∑ j, c j ≤ t - 2 →
      ¬ (fun i => ∑ j : Fin m, (c j : ℤ) * scol j i) ∈ SpecDefs.IntBox d t := by
    intro c hc2 hct hbox
    let q : ℕ := ∑ j, c j
    let b : Fin d → ℤ := fun i => ∑ j : Fin m, A' i j * (c j : ℤ)
    have hb_01 : ∀ i, b i = 0 ∨ b i = 1 := by
      intro i
      have hbi := hbox i
      have hid : 2 * (∑ j : Fin m, (c j : ℤ) * scol j i) = (2 * (t : ℤ) - 1) * b i - (q : ℤ) := by
        dsimp only [b, q]
        rw [Finset.mul_sum, Finset.mul_sum, Nat.cast_sum (s := Finset.univ) (f := c), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc 2 * ((c j : ℤ) * scol j i) = (c j : ℤ) * (2 * scol j i) := by ring
          _ = (c j : ℤ) * ((2 * (t : ℤ) - 1) * A' i j - 1) := by rw [hscol_id j i]
          _ = (2 * (t : ℤ) - 1) * (A' i j * (c j : ℤ)) - (c j : ℤ) := by ring
      exact box_parity_interval ht4' hc2 (by omega) (by linarith [hbi.1]) (by linarith [hbi.2])
    have hb_par : ∀ i, (b i - (q : ℤ)) % 2 = 0 := by
      intro i
      have hdvd : (2 : ℤ) ∣ b i - (q : ℤ) := by
        have heq : b i - (q : ℤ) = ∑ j : Fin m, (A' i j - 1) * (c j : ℤ) := by
          dsimp only [b, q]; rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        refine Finset.dvd_sum fun j _ => ?_
        rcases hA'_sign i j with h | h <;> rw [h]
        · simp
        · exact ⟨-(c j : ℤ), by ring⟩
      omega
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hb0 : ∀ i, b i = 0 := fun i => by have := hb_par i; rcases hb_01 i with h | h <;> omega
      have hge := hno_short_rel c hb0 (by omega)
      omega
    · have hb1 : ∀ i, b i = 1 := fun i => by have := hb_par i; rcases hb_01 i with h | h <;> omega
      let c' : Fin m → ℕ := fun j => c j + if j = j₀ then 1 else 0
      have hc'_rel : ∀ i, ∑ j : Fin m, A' i j * (c' j : ℤ) = 0 := fun i => by
        have hsp : ∑ j : Fin m, A' i j * (c' j : ℤ) = b i + A' i j₀ := by
          dsimp only [c', b]
          have : ∑ j : Fin m, A' i j * ((c j + if j = j₀ then 1 else 0 : ℕ) : ℤ) =
              (∑ j : Fin m, A' i j * (c j : ℤ)) +
                ∑ j : Fin m, A' i j * (if j = j₀ then (1 : ℤ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> push_cast <;> ring
          rw [this]
          congr 1
          simp
        rw [hsp, hb1 i, hA'_j0 i]; ring
      have hc'_sum : ∑ j : Fin m, c' j = q + 1 := by
        dsimp only [c', q]
        rw [Finset.sum_add_distrib]
        simp
      have hge := hno_short_rel c' hc'_rel (by omega)
      omega
  -- Exclusion 2: no r - ∑ c_j scol_j lies in IntBox d t for 1 ≤ ∑ c_j ≤ t - 3
  have hexcl2 : ∀ (c : Fin m → ℕ), 1 ≤ ∑ j, c j → ∑ j, c j ≤ t - 3 →
      ¬ (r - fun i => ∑ j : Fin m, (c j : ℤ) * scol j i) ∈ SpecDefs.IntBox d t := by
    intro c hc1 hct hbox
    let q : ℕ := ∑ j, c j
    let k : ℕ := t - 1 - q
    have hk2 : 2 ≤ k := by dsimp only [k]; omega
    have hkt : k ≤ t - 1 := by dsimp only [k]; omega
    let z : Fin m → ℤ := fun j => (w' j : ℤ) - (c j : ℤ)
    let b : Fin d → ℤ := fun i => ∑ j : Fin m, A' i j * z j
    have hz_sum : ∑ j : Fin m, z j = (k : ℤ) := by
      dsimp only [z, k]
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hw'_sum]
      dsimp only [q] at hct ⊢
      omega
    have hb_01 : ∀ i, b i = 0 ∨ b i = 1 := by
      intro i
      have hbi := hbox i
      have hdiff_i : (r - fun i => ∑ j : Fin m, (c j : ℤ) * scol j i) i =
          ∑ j : Fin m, z j * scol j i := by
        rw [Pi.sub_apply, ← hscol_sum_r i, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [z]; ring
      rw [hdiff_i] at hbi
      have hid : 2 * (∑ j : Fin m, z j * scol j i) = (2 * (t : ℤ) - 1) * b i - (k : ℤ) := by
        dsimp only [b]
        rw [← hz_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc 2 * (z j * scol j i) = z j * (2 * scol j i) := by ring
          _ = z j * ((2 * (t : ℤ) - 1) * A' i j - 1) := by rw [hscol_id j i]
          _ = (2 * (t : ℤ) - 1) * (A' i j * z j) - z j := by ring
      exact box_parity_interval ht4' hk2 hkt (by linarith [hbi.1]) (by linarith [hbi.2])
    have hb_par : ∀ i, (b i - (k : ℤ)) % 2 = 0 := by
      intro i
      have hdvd : (2 : ℤ) ∣ b i - (k : ℤ) := by
        have heq : b i - (k : ℤ) = ∑ j : Fin m, (A' i j - 1) * z j := by
          dsimp only [b]; rw [← hz_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        refine Finset.dvd_sum fun j _ => ?_
        rcases hA'_sign i j with h | h <;> rw [h]
        · simp
        · exact ⟨-z j, by ring⟩
      omega
    have hAc_eq : ∀ i, ∑ j : Fin m, A' i j * (c j : ℤ) = 1 - b i := fun i => by
      have hsp : b i = (∑ j : Fin m, A' i j * (w' j : ℤ)) - ∑ j : Fin m, A' i j * (c j : ℤ) := by
        dsimp only [b, z]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hA'w' i] at hsp
      linarith
    rcases Nat.even_or_odd k with ⟨_, _⟩ | ⟨_, _⟩
    · have hb0 : ∀ i, b i = 0 := fun i => by have := hb_par i; rcases hb_01 i with h | h <;> omega
      let c' : Fin m → ℕ := fun j => c j + if j = j₀ then 1 else 0
      have hc'_rel : ∀ i, ∑ j : Fin m, A' i j * (c' j : ℤ) = 0 := fun i => by
        have hsp : ∑ j : Fin m, A' i j * (c' j : ℤ) = (∑ j : Fin m, A' i j * (c j : ℤ)) + A' i j₀ := by
          dsimp only [c']
          have : ∑ j : Fin m, A' i j * ((c j + if j = j₀ then 1 else 0 : ℕ) : ℤ) =
              (∑ j : Fin m, A' i j * (c j : ℤ)) +
                ∑ j : Fin m, A' i j * (if j = j₀ then (1 : ℤ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> push_cast <;> ring
          rw [this]; congr 1; simp
        rw [hsp, hAc_eq i, hb0 i, hA'_j0 i]; ring
      have hc'_sum : ∑ j : Fin m, c' j = q + 1 := by
        dsimp only [c', q]; rw [Finset.sum_add_distrib]; simp
      have hge := hno_short_rel c' hc'_rel (by omega)
      omega
    · have hb1 : ∀ i, b i = 1 := fun i => by have := hb_par i; rcases hb_01 i with h | h <;> omega
      have hc_rel : ∀ i, ∑ j : Fin m, A' i j * (c j : ℤ) = 0 := fun i => by rw [hAc_eq i, hb1 i]; ring
      have hge := hno_short_rel c hc_rel hc1
      omega
  -- Define Sset = {scol j | j : Fin m} and piecewise cost g, then affine-adjusted f
  let Sset : Set (Fin d → ℤ) := Set.range scol
  have h0_not_S : (0 : Fin d → ℤ) ∉ Sset := by
    rintro ⟨j, hj⟩
    have h0 : (if A' ⟨0, hd⟩ j = 1 then (t : ℤ) - 1 else -(t : ℤ)) = 0 := congrFun hj ⟨0, hd⟩
    have ht4z : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4'
    split_ifs at h0 <;> linarith
  have hr_not_S : r ∉ Sset := by
    rintro ⟨j, hj⟩
    have h0 : (if A' ⟨0, hd⟩ j = 1 then (t : ℤ) - 1 else -(t : ℤ)) = ((t / 2 : ℕ) : ℤ) :=
      congrFun hj ⟨0, hd⟩
    have ht4z : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4'
    have h2hz : 2 * ((t / 2 : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast h2half
    split_ifs at h0 <;> linarith
  have hr_ne0 : r ≠ 0 := by
    intro h0
    have h1 : ((t / 2 : ℕ) : ℤ) = 0 := congrFun h0 ⟨0, hd⟩
    omega
  have hr_sub_S_not_box : ∀ s ∈ Sset, r - s ∉ SpecDefs.IntBox d t := by
    rintro s ⟨j, rfl⟩
    let c : Fin m → ℕ := fun k => if k = j then 1 else 0
    have hc_sum : ∑ k : Fin m, c k = 1 := by simp [c]
    have heq : (fun i => ∑ k : Fin m, (c k : ℤ) * scol k i) = scol j := by
      ext i; simp [c]
    rw [← heq]
    exact hexcl2 c (by omega) (by omega)
  let g : (Fin d → ℤ) → ℝ := fun x =>
    if x = 0 ∨ x ∈ Sset then 0 else if x = r then 1 else (1 : ℝ) / 2
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by dsimp only [g]; split_ifs <;> norm_num
  have hg_le1 : ∀ x, g x ≤ 1 := fun x => by dsimp only [g]; split_ifs <;> norm_num
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_S : ∀ j, g (scol j) = 0 := fun j => by
    dsimp only [g]; rw [ite_eq_left (Or.inr ⟨j, rfl⟩)]
  have hg_r : g r = 1 := by
    dsimp only [g]; rw [ite_eq_right (not_or.mpr ⟨hr_ne0, hr_not_S⟩), ite_eq_left rfl]
  have hg_compl : ∀ x, x ∈ SpecDefs.IntBox d t → r - x ∈ SpecDefs.IntBox d t →
      g x + g (r - x) = 1 := by
    intro x hx hrx
    by_cases hx0 : x = 0
    · subst hx0; rw [sub_zero, hg_zero, hg_r]; ring
    by_cases hxr : x = r
    · subst hxr; rw [sub_self, hg_r, hg_zero]; ring
    have hx_notS : x ∉ Sset := fun hS => hr_sub_S_not_box x hS hrx
    have hrx_notS : r - x ∉ Sset := fun hS => by
      have hrrx : r - (r - x) = x := sub_sub_cancel r x
      exact hr_sub_S_not_box (r - x) hS (by rw [hrrx]; exact hx)
    have hrx_ne0 : r - x ≠ 0 := fun h0 => hxr (sub_eq_zero.mp h0).symm
    have hrx_ner : r - x ≠ r := fun hr' => hx0 (by
      have := congrArg (fun y => r - y) hr'
      simpa using this)
    dsimp only [g]
    rw [ite_eq_right (not_or.mpr ⟨hx0, hx_notS⟩), ite_eq_right hxr,
      ite_eq_right (not_or.mpr ⟨hrx_ne0, hrx_notS⟩), ite_eq_right hrx_ner]
    norm_num
  -- Prove g passes all subadditivity tests up to length t - 2
  have hg_pass : SpecDefs.PassesSubaddTests d t (t - 2) g := by
    intro k hk1 hkt x hx_box hy_box
    let y : Fin d → ℤ := ∑ i : Fin k, x i
    change g y ≤ ∑ i : Fin k, g (x i)
    by_cases hgy0 : g y = 0
    · rw [hgy0]; exact Finset.sum_nonneg fun i _ => hg_nonneg (x i)
    by_cases hex_r : ∃ i : Fin k, x i = r
    · obtain ⟨i₀, hi₀⟩ := hex_r
      have h1 : (1 : ℝ) ≤ ∑ i : Fin k, g (x i) := by
        calc (1 : ℝ) = g (x i₀) := by rw [hi₀, hg_r]
          _ ≤ ∑ i : Fin k, g (x i) := Finset.single_le_sum (fun i _ => hg_nonneg (x i)) (Finset.mem_univ i₀)
      exact (hg_le1 y).trans h1
    push Not at hex_r
    let P : Finset (Fin k) := Finset.univ.filter (fun i => x i ≠ 0 ∧ x i ∉ Sset)
    have hg_P : ∀ i ∈ P, g (x i) = 1 / 2 := fun i hi => by
      have hmem := (Finset.mem_filter.mp hi).2
      dsimp only [g]
      rw [ite_eq_right (not_or.mpr hmem), ite_eq_right (hex_r i)]
    have hsum_ge_P : (P.card : ℝ) * (1 / 2 : ℝ) ≤ ∑ i : Fin k, g (x i) := by
      calc (P.card : ℝ) * (1 / 2 : ℝ) = ∑ i ∈ P, g (x i) := by
            rw [Finset.sum_congr rfl hg_P, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, g (x i) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => hg_nonneg (x i)
    by_cases hP2 : 2 ≤ P.card
    · have h1 : (1 : ℝ) ≤ (P.card : ℝ) * (1 / 2 : ℝ) := by
        have : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
        linarith
      exact (hg_le1 y).trans (h1.trans hsum_ge_P)
    -- Now P.card = 0 or P.card = 1
    let Qset : Finset (Fin k) := Finset.univ.filter (fun i => x i ∈ Sset)
    have hchoose_j : ∀ i : Fin k, x i ∈ Sset → ∃ j : Fin m, scol j = x i := fun i hi => hi
    let pickJ : Fin k → Fin m := fun i =>
      if h : x i ∈ Sset then (hchoose_j i h).choose else j₀
    let c : Fin m → ℕ := fun j => (Qset.filter (fun i => pickJ i = j)).card
    have hc_sum : ∑ j : Fin m, c j = Qset.card := by
      dsimp only [c]
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp [Qset]
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    have hQ_sum_eq : ∑ i ∈ Qset, x i = fun coord => ∑ j : Fin m, (c j : ℤ) * scol j coord := by
      ext coord
      rw [Finset.sum_apply]
      have hpart : ∑ i ∈ Qset, x i coord =
          ∑ j : Fin m, ∑ i ∈ Qset.filter (fun i => pickJ i = j), x i coord := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp [Qset]
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun i h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ i ∈ Qset.filter (fun i => pickJ i = j), x i coord = scol j coord := by
        intro i hi
        have hQ : x i ∈ Sset := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hpj : pickJ i = j := (Finset.mem_filter.mp hi).2
        dsimp only [pickJ] at hpj
        rw [dite_eq_left hQ] at hpj
        rw [← hpj]
        exact (congrFun (hchoose_j i hQ).choose_spec coord).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    by_cases hP0 : P.card = 0
    · -- Every x i is 0 or in Sset, so y = ∑_{i ∈ Qset} x i
      have hy_eq : y = ∑ i ∈ Qset, x i := by
        dsimp only [y]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => x i ∈ Sset)]
        have hrem0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => x i ∉ Sset), x i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnotS := (Finset.mem_filter.mp hi).2
          by_contra hne0
          have hmemP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0, hnotS⟩
          have := Finset.card_pos.mpr ⟨i, hmemP⟩
          omega
        rw [hrem0, add_zero]
      have hQ_le : Qset.card ≤ t - 2 := (Finset.card_le_univ Qset).trans (by simpa using hkt)
      by_cases hQ0 : Qset.card = 0
      · have hQe : Qset = ∅ := Finset.card_eq_zero.mp hQ0
        rw [hQe, Finset.sum_empty] at hy_eq
        exact absurd (by rw [hy_eq, hg_zero]) hgy0
      by_cases hQ1 : Qset.card = 1
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hQ1
        rw [hi₀, Finset.sum_singleton] at hy_eq
        have hmemS : x i₀ ∈ Sset := by
          have : i₀ ∈ Qset := by rw [hi₀]; exact Finset.mem_singleton_self i₀
          exact (Finset.mem_filter.mp this).2
        have hgy_zero : g y = 0 := by dsimp only [g]; rw [ite_eq_left (Or.inr (by rw [hy_eq]; exact hmemS))]
        exact absurd hgy_zero hgy0
      -- 2 ≤ Qset.card ≤ t - 2 contradicts Exclusion 1!
      exfalso
      change y ∈ SpecDefs.IntBox d t at hy_box
      rw [hy_eq, hQ_sum_eq] at hy_box
      exact hexcl1 c (by omega) (by omega) hy_box
    · -- P.card = 1: sum of g is ≥ 1/2, so violation requires g y > 1/2, i.e., y = r
      have hP1 : P.card = 1 := by omega
      obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hP1
      by_cases hyr : y = r
      · -- Then r - ∑_{i ∈ Qset} x i = x i₁ ∈ IntBox d t, contradicting Exclusion 2!
        have hi₁_notS : x i₁ ∉ Sset := by
          have : i₁ ∈ P := by rw [hi₁]; exact Finset.mem_singleton_self i₁
          exact (Finset.mem_filter.mp this).2.2
        have hQ_disj : i₁ ∉ Qset := fun hmem => hi₁_notS (Finset.mem_filter.mp hmem).2
        have hQ_le : Qset.card ≤ t - 3 := by
          have hsub : Qset ⊆ Finset.univ.erase i₁ := by
            intro i hi
            exact Finset.mem_erase.mpr ⟨fun heq => hQ_disj (heq ▸ hi), Finset.mem_univ i⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin] at h1
          omega
        have hy_decomp : y = x i₁ + ∑ i ∈ Qset, x i := by
          dsimp only [y]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => x i ∈ Sset), add_comm]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_notS⟩)]
          have hrest0 : ∑ i ∈ (Finset.univ.filter (fun i : Fin k => x i ∉ Sset)).erase i₁, x i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
            have hnotS : x i ∉ Sset := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
            by_contra hne0
            have hmemP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0, hnotS⟩
            rw [hi₁, Finset.mem_singleton] at hmemP
            exact hne1 hmemP
          rw [hrest0, add_zero]
        by_cases hQ0 : Qset.card = 0
        · have hQe : Qset = ∅ := Finset.card_eq_zero.mp hQ0
          rw [hQe, Finset.sum_empty, add_zero, hyr] at hy_decomp
          exact absurd hy_decomp.symm (hex_r i₁)
        · exfalso
          have hrsub : r - (fun coord => ∑ j : Fin m, (c j : ℤ) * scol j coord) = x i₁ := by
            rw [← hQ_sum_eq, ← hyr, hy_decomp, add_sub_cancel_right]
          exact hexcl2 c (by omega) (by omega) (by rw [hrsub]; exact hx_box i₁)
      · -- y ≠ r and g y ≠ 0 implies g y = 1/2 ≤ (1) * (1/2) ≤ ∑ g (x i)
        have hgy_half : g y = 1 / 2 := by
          dsimp only [g] at hgy0 ⊢
          by_cases h1 : y = 0 ∨ y ∈ Sset
          · rw [ite_eq_left h1] at hgy0; exact absurd rfl hgy0
          · rw [ite_eq_right h1, ite_eq_right hyr]
        rw [hgy_half]
        rw [hP1, Nat.cast_one, one_mul] at hsum_ge_P
        exact hsum_ge_P
  -- Linear shift to enforce f(-N e_j) = 0 while preserving f(r) = 1, complementation, and all tests
  let a : Fin d → ℝ := fun j => g (Pi.single j (-(t : ℤ)))
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j => hg_nonneg _
  let denom : ℝ := 1 + (∑ j : Fin d, a j * (r j : ℝ)) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hdenom_ge1 : 1 ≤ denom := by
    dsimp only [denom]
    have hsum_nn : 0 ≤ ∑ j : Fin d, a j * (r j : ℝ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha_nonneg j) (by dsimp only [r]; exact_mod_cast Nat.zero_le _)
    have : 0 ≤ (∑ j : Fin d, a j * (r j : ℝ)) / (t : ℝ) := div_nonneg hsum_nn ht_pos.le
    linarith
  have hdenom_pos : 0 < denom := by linarith
  let lin : (Fin d → ℤ) → ℝ := fun x => (∑ j : Fin d, a j * (x j : ℝ)) / (t : ℝ)
  have hlin_add : ∀ x y : Fin d → ℤ, lin (x + y) = lin x + lin y := fun x y => by
    dsimp only [lin]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp; ring
  have hlin_sum : ∀ {k : ℕ} (x : Fin k → Fin d → ℤ), lin (∑ i : Fin k, x i) = ∑ i : Fin k, lin (x i) := by
    intro k x
    dsimp only [lin]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  let f : (Fin d → ℤ) → ℝ := fun x => (g x + lin x) / denom
  -- Build the violating list of length L = t - 1 using counts w'
  obtain ⟨idx, hidx⟩ := exists_list_with_counts w'
  let xfail : Fin (t - 1) → Fin d → ℤ := fun k => scol (idx (Fin.cast hw'_sum.symm k))
  have hxfail_box : ∀ k, xfail k ∈ SpecDefs.IntBox d t := fun k => hscol_box _
  have hxfail_sum : ∑ k : Fin (t - 1), xfail k = r := by
    ext coord
    rw [Finset.sum_apply, ← hscol_sum_r coord]
    let eqv : Fin (∑ j : Fin m, w' j) ≃ Fin (t - 1) := finCongr hw'_sum
    rw [← Equiv.sum_comp eqv (fun k => xfail k coord)]
    have hrew : ∑ k : Fin (∑ j : Fin m, w' j), xfail (eqv k) coord =
        ∑ k : Fin (∑ j : Fin m, w' j), scol (idx k) coord := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [xfail, eqv]
      congr 2
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ k ∈ Finset.univ.filter (fun k => idx k = j), scol (idx k) coord =
        ∑ _k ∈ Finset.univ.filter (fun k => idx k = j), scol j coord :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, hidx j, nsmul_eq_mul]
  have hxfail_cost : ∑ k : Fin (t - 1), f (xfail k) < 1 := by
    have h1 : ∑ k : Fin (t - 1), f (xfail k) = (0 + lin r) / denom := by
      dsimp only [f]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← hlin_sum, hxfail_sum]
      have hg0 : ∑ k : Fin (t - 1), g (xfail k) = 0 :=
        Finset.sum_eq_zero fun k _ => hg_S _
      rw [hg0]
    rw [h1, zero_add, div_lt_one hdenom_pos]
    dsimp only [denom, lin]
    linarith
  refine ⟨t, r, f, by omega, ?_, hr_ne0, ?_, ?_, ?_, ?_, t - 1, xfail, rfl, hxfail_box, hxfail_sum, hxfail_cost⟩
  · intro i; dsimp only [r]; omega
  · dsimp only [f, denom, lin]; rw [hg_r, div_self hdenom_pos.ne']
  · intro j
    dsimp only [f, lin]
    have hsum_single : ∑ i : Fin d, a i * ((Pi.single j (-(t : ℤ)) : Fin d → ℤ) i : ℝ) = -(a j * (t : ℝ)) := by
      have hterm : ∀ i : Fin d, a i * ((Pi.single j (-(t : ℤ)) : Fin d → ℤ) i : ℝ) =
          if i = j then -(a j * (t : ℝ)) else 0 := fun i => by
        by_cases h : i = j
        · subst h; rw [ite_eq_left rfl, Pi.single_eq_same]; push_cast; ring
        · rw [ite_eq_right h, Pi.single_eq_of_ne h, Int.cast_zero, mul_zero]
      simp_rw [hterm]
      simp
    rw [hsum_single]
    have hcancel : -(a j * (t : ℝ)) / (t : ℝ) = -a j := by
      rw [neg_div, mul_div_cancel_right₀ _ ht_pos.ne']
    rw [hcancel]
    change (a j + -a j) / denom = 0
    ring
  · intro x hx hrx
    dsimp only [f]
    rw [← add_div]
    have hl : lin x + lin (r - x) = lin r := by
      rw [← hlin_add, add_sub_cancel]
    have hsum_eq : g x + lin x + (g (r - x) + lin (r - x)) = 1 + lin r := by
      linarith [hg_compl x hx hrx]
    rw [hsum_eq]
    dsimp only [denom, lin]
    exact div_self hdenom_pos.ne'
  · intro k hk1 hkt x hx hy
    dsimp only [f]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← hlin_sum]
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    linarith [hg_pass k hk1 hkt x hx hy]

/-- **Gate 10 (`SpecGate.subadditivitySufficiencyAndReduction`)**: unconditional proof! -/
theorem thm_subadditivitySufficiencyAndReduction :
    SpecGate.subadditivitySufficiencyAndReduction :=
  ⟨subadditivity_sufficiency, fun _ _ hd A w hprim ht4 =>
    subadditivity_of_primitive_sign_relation hd A w hprim ht4⟩

/-! ### Part 4: Exact Algebraic Reductions from `AlonVuProp343` (Gates 11 & 12) -/

/-- Turn a rank-`d` rational kernel vector of a `d`-by-`(d + 1)` sign matrix into a primitive
nonnegative integral sign relation preserving the coordinate ratio lower bound. -/
lemma primitive_relation_of_rational_kernel {d : ℕ}
    (A : Fin d → Fin (d + 1) → ℤ) (u : Fin (d + 1) → ℚ)
    (hA_sign : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hAu : ∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * u j = 0)
    (huniq : ∀ z : Fin (d + 1) → ℚ, (∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * z j = 0) →
      ∃ q : ℚ, ∀ j, z j = q * u j)
    {j₁ j₂ : Fin (d + 1)} (hj₂ : u j₂ ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hratio : B * |(u j₂ : ℝ)| ≤ |(u j₁ : ℝ)|) :
    ∃ (A' : Fin d → Fin (d + 1) → ℤ) (w : Fin (d + 1) → ℕ),
      SpecDefs.IsPrimitiveNonnegSignRelation d (d + 1) A' w ∧
      B ≤ ((∑ j : Fin (d + 1), w j : ℕ) : ℝ) := by
  -- Step 1: Clear denominators without division: v0 j = u_j.num * ∏_{k ≠ j} u_k.den
  let D : ℕ := ∏ k : Fin (d + 1), (u k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (u k).pos
  let v0 : Fin (d + 1) → ℤ := fun j =>
    (u j).num * ∏ k ∈ Finset.univ.erase j, ((u k).den : ℤ)
  have hv0_eq : ∀ j : Fin (d + 1), (v0 j : ℚ) = (D : ℚ) * u j := fun j => by
    dsimp only [v0, D]
    rw [Int.cast_mul, Int.cast_prod, Nat.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ((u k).den : ℚ)) (Finset.mem_univ j)]
    have hmul : ((u j).den : ℚ) * u j = ((u j).num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc ((u j).num : ℚ) * ∏ k ∈ Finset.univ.erase j, ((u k).den : ℚ)
        = (((u j).den : ℚ) * u j) * ∏ k ∈ Finset.univ.erase j, ((u k).den : ℚ) := by rw [hmul]
      _ = (((u j).den : ℚ) * ∏ k ∈ Finset.univ.erase j, ((u k).den : ℚ)) * u j := by ring
  have hv0_j2_ne : v0 j₂ ≠ 0 := by
    intro h0
    have hq := hv0_eq j₂
    rw [h0, Int.cast_zero] at hq
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact hj₂ ((mul_eq_zero.mp hq.symm).resolve_left hD_ne)
  -- Step 2: Divide out g = gcd_j |v0 j|
  let g : ℕ := Finset.univ.gcd (fun j : Fin (d + 1) => (v0 j).natAbs)
  have hg_dvd : ∀ j : Fin (d + 1), g ∣ (v0 j).natAbs := fun j =>
    Finset.gcd_dvd (Finset.mem_univ j)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hdiv := hg_dvd j₂
    rw [hg0, zero_dvd_iff] at hdiv
    exact hv0_j2_ne (Int.natAbs_eq_zero.mp hdiv)
  let wZ : Fin (d + 1) → ℤ := fun j => v0 j / (g : ℤ)
  have hwZ_mul : ∀ j, (g : ℤ) * wZ j = v0 j := fun j => by
    dsimp only [wZ]
    have hdvd : (g : ℤ) ∣ v0 j := Int.natCast_dvd.mpr (hg_dvd j)
    exact Int.mul_ediv_cancel' hdvd
  have hwZ_gcd : Finset.univ.gcd (fun j : Fin (d + 1) => (wZ j).natAbs) = 1 := by
    have hg_mul : g * Finset.univ.gcd (fun j : Fin (d + 1) => (wZ j).natAbs) = g := by
      have h1 : g * Finset.univ.gcd (fun j : Fin (d + 1) => (wZ j).natAbs) =
          Finset.univ.gcd (fun j : Fin (d + 1) => g * (wZ j).natAbs) := by
        simpa [normalize_eq] using
          (Finset.gcd_mul_left (s := Finset.univ) (f := fun j : Fin (d + 1) => (wZ j).natAbs) (a := g)).symm
      rw [h1]
      have hcongr : ∀ j : Fin (d + 1), g * (wZ j).natAbs = (v0 j).natAbs := fun j => by
        have h := congrArg Int.natAbs (hwZ_mul j)
        simpa [Int.natAbs_mul] using h
      simp_rw [hcongr]
      rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hg_mul)
  have hwZ_scale : ∀ j, (wZ j : ℚ) = ((D : ℚ) / (g : ℚ)) * u j := fun j => by
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have h1 : (g : ℚ) * (wZ j : ℚ) = (D : ℚ) * u j := by
      rw [← Int.cast_natCast g, ← Int.cast_mul, hwZ_mul j, hv0_eq j]
    field_simp
    linarith
  have hDg_pos : (0 : ℚ) < (D : ℚ) / (g : ℚ) := by positivity
  -- Step 3: Flip columns where wZ j < 0 to make w nonnegative
  let A' : Fin d → Fin (d + 1) → ℤ := fun i j => if wZ j < 0 then -A i j else A i j
  let w : Fin (d + 1) → ℕ := fun j => (wZ j).natAbs
  have hA'_sign : ∀ i j, A' i j = 1 ∨ A' i j = -1 := fun i j => by
    dsimp only [A']; split_ifs <;> rcases hA_sign i j with h | h <;> simp [h]
  have hA'_prod : ∀ i j, A' i j * (w j : ℤ) = A i j * wZ j := fun i j => by
    dsimp only [A', w]
    split_ifs with hlt
    · have : ((wZ j).natAbs : ℤ) = -wZ j := by omega
      rw [this]; ring
    · have : ((wZ j).natAbs : ℤ) = wZ j := by omega
      rw [this]
  have hA'w : ∀ i, ∑ j : Fin (d + 1), A' i j * (w j : ℤ) = 0 := fun i => by
    have hq : ((∑ j : Fin (d + 1), A' i j * (w j : ℤ) : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [hA'_prod, Int.cast_mul, hwZ_scale]
      have hfac : ∑ j : Fin (d + 1), (A i j : ℚ) * ((D : ℚ) / (g : ℚ) * u j) =
          ((D : ℚ) / (g : ℚ)) * ∑ j : Fin (d + 1), (A i j : ℚ) * u j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hAu i, mul_zero]
    exact_mod_cast hq
  have hw_j2_pos : 1 ≤ w j₂ := by
    dsimp only [w]
    have hne : wZ j₂ ≠ 0 := fun h0 => by
      have := hwZ_mul j₂; rw [h0, mul_zero] at this; exact hv0_j2_ne this.symm
    omega
  have hw_sum_pos : 0 < ∑ j : Fin (d + 1), w j :=
    lt_of_lt_of_le (by omega : 0 < w j₂) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₂))
  have hA'_uniq : ∀ z : Fin (d + 1) → ℤ, (∀ i, ∑ j : Fin (d + 1), A' i j * z j = 0) →
      ∃ q : ℤ, ∀ j, z j = q * (w j : ℤ) := by
    intro z hz
    let zflip : Fin (d + 1) → ℤ := fun j => if wZ j < 0 then -z j else z j
    have hzflip_ker : ∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * (zflip j : ℚ) = 0 := fun i => by
      have h0 : ((∑ j : Fin (d + 1), A' i j * z j : ℤ) : ℚ) = 0 := by rw [hz i]; simp
      rw [Int.cast_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [A', zflip]
      split_ifs <;> push_cast <;> ring
    obtain ⟨q₀, hq₀⟩ := huniq (fun j => (zflip j : ℚ)) hzflip_ker
    let q : ℚ := q₀ / ((D : ℚ) / (g : ℚ))
    have hqz : ∀ j, (zflip j : ℚ) = q * (wZ j : ℚ) := fun j => by
      rw [hwZ_scale j, hq₀ j]; dsimp only [q]; field_simp
    -- Prove q.den = 1 using gcd_j |wZ j| = 1
    have hden_dvd : ∀ j : Fin (d + 1), q.den ∣ (wZ j).natAbs := by
      intro j
      have h1 : ((q.den : ℚ) * (zflip j : ℚ)) = (q.num : ℚ) * (wZ j : ℚ) := by
        rw [hqz j, ← mul_assoc, Rat.den_mul_eq_num]
      have h1Z : (q.den : ℤ) * zflip j = q.num * wZ j := by exact_mod_cast h1
      have h1N : q.den * (zflip j).natAbs = q.num.natAbs * (wZ j).natAbs := by
        have h := congrArg Int.natAbs h1Z
        simpa [Int.natAbs_mul] using h
      have hdvd_prod : q.den ∣ q.num.natAbs * (wZ j).natAbs := ⟨(zflip j).natAbs, h1N.symm⟩
      exact (q.reduced.symm).dvd_of_dvd_mul_left hdvd_prod
    have hden_dvd1 : q.den ∣ 1 := by
      rw [← hwZ_gcd]
      exact Finset.dvd_gcd fun j _ => hden_dvd j
    have hden1 : q.den = 1 := Nat.dvd_one.mp hden_dvd1
    have hq_int : q = (q.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hden1, Nat.cast_one, div_one]
    refine ⟨q.num, fun j => ?_⟩
    have hqZ : zflip j = q.num * wZ j := by
      have h1 : (zflip j : ℚ) = (q.num : ℚ) * (wZ j : ℚ) := by
        rw [hqz j]
        exact congrArg (· * (wZ j : ℚ)) hq_int
      exact_mod_cast h1
    dsimp only [zflip, w] at hqZ ⊢
    split_ifs at hqZ with hlt
    · have : ((wZ j).natAbs : ℤ) = -wZ j := by omega
      rw [this]; linarith
    · have : ((wZ j).natAbs : ℤ) = wZ j := by omega
      rw [this]; exact hqZ
  -- Ratio bound on ∑ w ≥ w j₁ ≥ B * w j₂ ≥ B
  have hsum_ge_B : B ≤ ((∑ j : Fin (d + 1), w j : ℕ) : ℝ) := by
    have hscale_R : ∀ j, ((w j : ℕ) : ℝ) = ((D : ℝ) / (g : ℝ)) * |(u j : ℝ)| := fun j => by
      have h1 : (wZ j : ℝ) = ((D : ℝ) / (g : ℝ)) * (u j : ℝ) := by
        have hq := hwZ_scale j
        have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at hr
        exact hr
      have h2 : ((w j : ℕ) : ℝ) = |(wZ j : ℝ)| := by
        dsimp only [w]
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [h2, h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ) / (g : ℝ))]
    have hw_ratio : B * ((w j₂ : ℕ) : ℝ) ≤ ((w j₁ : ℕ) : ℝ) := by
      rw [hscale_R j₂, hscale_R j₁]
      have := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ (D : ℝ) / (g : ℝ))
      linarith
    have hw2_ge1 : (1 : ℝ) ≤ ((w j₂ : ℕ) : ℝ) := by exact_mod_cast hw_j2_pos
    have hw1_le_sum : ((w j₁ : ℕ) : ℝ) ≤ ((∑ j : Fin (d + 1), w j : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₁)
    nlinarith
  exact ⟨A', w, ⟨hA'_sign, hA'w, hw_sum_pos, hA'_uniq⟩, hsum_ge_B⟩

/-- Every primitive nonnegative sign relation of total length `t` yields a minimal zero-sum sign
list of length `t`, hence `t ≤ signDavenport d`. -/
lemma isMinimalZeroSumSignLen_of_primitive {d m : ℕ}
    (A : Fin d → Fin m → ℤ) (w : Fin m → ℕ)
    (hprim : SpecDefs.IsPrimitiveNonnegSignRelation d m A w) :
    SpecDefs.IsMinimalZeroSumSignLen d (∑ j : Fin m, w j) := by
  obtain ⟨hA_sign, hAw, hw_pos, huniq⟩ := hprim
  let t : ℕ := ∑ j : Fin m, w j
  obtain ⟨idx, hidx⟩ := exists_list_with_counts w
  let u : Fin t → Fin d → ℝ := fun k i => (A i (idx k) : ℝ)
  refine ⟨by omega, u, ?_, ?_, ?_⟩
  · intro k i; dsimp only [u]; rcases hA_sign i (idx k) with h | h <;> simp [h]
  · ext i
    rw [Finset.sum_apply, Pi.zero_apply]
    have hZ : ∑ k : Fin t, A i (idx k) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _)]
      have hrew : ∀ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k => idx k = j), A i (idx k) =
          A i j * (w j : ℤ) := fun j => by
        have hconst : ∑ k ∈ Finset.univ.filter (fun k => idx k = j), A i (idx k) =
            ∑ _k ∈ Finset.univ.filter (fun k => idx k = j), A i j :=
          Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [hconst, Finset.sum_const, hidx j, nsmul_eq_mul, mul_comm]
      simp_rw [hrew]
      exact hAw i
    have : ((∑ k : Fin t, A i (idx k) : ℤ) : ℝ) = 0 := by rw [hZ]; simp
    simpa [u] using this
  · intro S hne hnu hsum
    let c : Fin m → ℕ := fun j => (S.filter (fun k => idx k = j)).card
    have hc_sum : ∑ j : Fin m, c j = S.card := by
      dsimp only [c]
      rw [← Finset.card_biUnion]
      · congr 1; ext k; simp
      · intro j₁ _ j₂ _ hne'
        exact Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne' (h1.2.symm.trans h2.2)
    have hAc : ∀ i, ∑ j : Fin m, A i j * (c j : ℤ) = 0 := fun i => by
      have h0 : ∑ k ∈ S, (A i (idx k) : ℝ) = 0 := by
        simpa [u] using congrFun hsum i
      have hZ0 : ∑ k ∈ S, A i (idx k) = 0 := by
        have h1 : ((∑ k ∈ S, A i (idx k) : ℤ) : ℝ) = 0 := by rw [Int.cast_sum]; exact h0
        exact_mod_cast h1
      rw [← hZ0, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∑ k ∈ S.filter (fun k => idx k = j), A i (idx k) =
          ∑ _k ∈ S.filter (fun k => idx k = j), A i j :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨q, hq⟩ := huniq (fun j => (c j : ℤ)) hAc
    have hsum_q : (S.card : ℤ) = q * (t : ℤ) := by
      rw [← hc_sum]
      dsimp only [t]
      rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hq j
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hne
    have hS_lt : S.card < t := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnu)
      simpa using this
    have hq_pos : 1 ≤ q := by nlinarith
    nlinarith

/-- **Gate 11 (`SpecGate.boxLowerFromAlonVu`)**: exact algebraic reduction from cited
`AlonVuProp343` to `(c √d)^d ≤ boxTau d` for ALL `d ≥ 1`. -/
theorem thm_boxLowerFromAlonVu : SpecGate.boxLowerFromAlonVu := by
  rintro ⟨c, d0, hc_pos, hd0, hAV⟩
  let c' : ℝ := min (c / 2) (1 / (2 * Real.sqrt (d0 : ℝ)))
  have hc'_pos : 0 < c' := lt_min (by positivity) (by positivity)
  refine ⟨c', hc'_pos, fun d hd => ?_⟩
  have htau_ge2 : 2 ≤ SpecDefs.boxTau d :=
    boxTau_ge_two (thm_boxUpperAndDavenport.1.choose_spec.2 d hd).1
  by_cases hbig : d0 ≤ d
  · obtain ⟨A, u, hA_sign, hAu, huniq, j₁, j₂, hj₂, hratio⟩ := hAV d hbig
    obtain ⟨A', w, hprim, hsum_ge⟩ :=
      primitive_relation_of_rational_kernel A u hA_sign hAu huniq hj₂ (by positivity) hratio
    let t : ℕ := ∑ j : Fin (d + 1), w j
    have ht_min : SpecDefs.IsMinimalZeroSumSignLen d t :=
      isMinimalZeroSumSignLen_of_primitive A' w hprim
    have ht_le_D : t ≤ SpecDefs.signDavenport d := (thm_boxUpperAndDavenport.2 d hd).2.1 t ht_min
    have hD_le_tau : SpecDefs.signDavenport d - 1 ≤ SpecDefs.boxTau d :=
      (thm_boxUpperAndDavenport.2 d hd).2.2
    have ht_sub : t - 1 ≤ SpecDefs.boxTau d := by omega
    by_cases ht2 : t ≤ 2
    · -- If t ≤ 2, then (c √d)^d ≤ 2, so (c' √d)^d ≤ (c/2 √d)^d = 2^(-d) (c √d)^d ≤ 1 ≤ boxTau d
      have h1 : (c' * Real.sqrt (d : ℝ)) ^ d ≤ (c / 2 * Real.sqrt (d : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) d
      have h2 : (c / 2 * Real.sqrt (d : ℝ)) ^ d = (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d := by
        rw [← mul_pow]; congr 1; ring
      have h3 : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          _ = 1 / 2 := pow_one _
      have ht_le2_r : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
      have htau_ge2_r : (2 : ℝ) ≤ (SpecDefs.boxTau d : ℝ) := by exact_mod_cast htau_ge2
      have h4 : (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d ≤ (1 / 2 : ℝ) * 2 :=
        mul_le_mul h3 (hsum_ge.trans ht_le2_r) (by positivity) (by norm_num)
      linarith
    · -- t ≥ 3 so t - 1 ≥ t / 2 ≥ 2^(-d) * t ≥ (c' √d)^d
      have h1 : (c' * Real.sqrt (d : ℝ)) ^ d ≤ (c / 2 * Real.sqrt (d : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) d
      have h2 : (c / 2 * Real.sqrt (d : ℝ)) ^ d = (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d := by
        rw [← mul_pow]; congr 1; ring
      have h3 : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          _ = 1 / 2 := pow_one _
      have hhalf_t : (1 / 2 : ℝ) * (t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
        linarith
      have htau_r : ((t - 1 : ℕ) : ℝ) ≤ (SpecDefs.boxTau d : ℝ) := by exact_mod_cast ht_sub
      have h4 : (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d ≤ (1 / 2 : ℝ) * (t : ℝ) :=
        mul_le_mul h3 hsum_ge (by positivity) (by norm_num)
      linarith
  · -- Bounded dimensions 1 ≤ d < d0: c' √d ≤ 1/2 < 1, so (c' √d)^d ≤ 1 ≤ 2 ≤ boxTau d
    have hbase : c' * Real.sqrt (d : ℝ) ≤ 1 := by
      have h1 : c' ≤ 1 / (2 * Real.sqrt (d0 : ℝ)) := min_le_right _ _
      have h2 : Real.sqrt (d : ℝ) ≤ Real.sqrt (d0 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show d ≤ d0 by omega))
      have hrt0 : 0 < Real.sqrt (d0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd0)
      calc c' * Real.sqrt (d : ℝ)
          ≤ (1 / (2 * Real.sqrt (d0 : ℝ))) * Real.sqrt (d0 : ℝ) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
        _ ≤ 1 := by norm_num
    have hpow : (c' * Real.sqrt (d : ℝ)) ^ d ≤ 1 := pow_le_one₀ (by positivity) hbase
    have htau_r : (2 : ℝ) ≤ (SpecDefs.boxTau d : ℝ) := by exact_mod_cast htau_ge2
    linarith

/-- **Gate 12 (`SpecGate.corollaryArityFromAlonVu`)**: exact algebraic reduction from cited
`AlonVuProp343` to Corollary 12 (§16.1). -/
theorem thm_corollaryArityFromAlonVu : SpecGate.corollaryArityFromAlonVu := by
  rintro ⟨c, d0, hc_pos, hd0, hAV⟩
  let d1 : ℕ := max d0 (Nat.ceil ((4 / c) ^ 2) + 1)
  have hd1_ge1 : 1 ≤ d1 := le_trans hd0 (le_max_left _ _)
  refine ⟨c / 2, d1, by positivity, hd1_ge1, fun d hd => ?_⟩
  have hd_ge_d0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd_ge1 : 1 ≤ d := hd0.trans hd_ge_d0
  obtain ⟨A, u, hA_sign, hAu, huniq, j₁, j₂, hj₂, hratio⟩ := hAV d hd_ge_d0
  obtain ⟨A', w, hprim, hsum_ge⟩ :=
    primitive_relation_of_rational_kernel A u hA_sign hAu huniq hj₂ (by positivity) hratio
  let t : ℕ := ∑ j : Fin (d + 1), w j
  have hc_rt_ge4 : 4 ≤ c * Real.sqrt (d : ℝ) := by
    have hd_r : (4 / c) ^ 2 ≤ (d : ℝ) := by
      have h1 : Nat.ceil ((4 / c) ^ 2) ≤ d := by
        have := le_trans (le_max_right d0 _) hd; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hrt : 4 / c ≤ Real.sqrt (d : ℝ) := by
      have hsq : (4 / c) ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]; exact hd_r
      nlinarith [Real.sqrt_nonneg (d : ℝ), show (0 : ℝ) < 4 / c by positivity]
    have := mul_le_mul_of_nonneg_left hrt hc_pos.le
    have hmul : c * (4 / c) = 4 := by field_simp
    linarith
  have hpow_ge4 : (4 : ℝ) ≤ (c * Real.sqrt (d : ℝ)) ^ d := by
    calc (4 : ℝ) ≤ c * Real.sqrt (d : ℝ) := hc_rt_ge4
      _ = (c * Real.sqrt (d : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ (c * Real.sqrt (d : ℝ)) ^ d := pow_le_pow_right₀ (by linarith) hd_ge1
  have ht4 : 4 ≤ t := by
    have ht_r : (4 : ℝ) ≤ (t : ℝ) := hpow_ge4.trans hsum_ge
    exact_mod_cast ht_r
  obtain ⟨N, r, f, hN1, hr_box, hr_ne0, hfr, hfe, hcompl, hpass, L, x, hL_eq, hx_box, hx_sum, hfail⟩ :=
    subadditivity_of_primitive_sign_relation hd_ge1 A' w hprim ht4
  -- Show (c/2 * √d)^d ≤ t - 2, so floor((c/2 * √d)^d) ≤ t - 2 < t - 1 = L
  have hfloor_le : Nat.floor ((c / 2 * Real.sqrt (d : ℝ)) ^ d) ≤ t - 2 := by
    have h1 : (c / 2 * Real.sqrt (d : ℝ)) ^ d = (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d := by
      rw [← mul_pow]; congr 1; ring
    have h2 : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge1
        _ = 1 / 2 := pow_one _
    have h3 : (1 / 2 : ℝ) ^ d * (c * Real.sqrt (d : ℝ)) ^ d ≤ (1 / 2 : ℝ) * (t : ℝ) :=
      mul_le_mul h2 hsum_ge (by positivity) (by norm_num)
    have h4 : (1 / 2 : ℝ) * (t : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat]
      have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
      linarith
    exact Nat.floor_le_of_le (by linarith)
  refine ⟨N, r, f, hN1, hr_box, hr_ne0, hfr, hfe, hcompl, ?_, L, x, by omega, hx_box, hx_sum, hfail⟩
  intro k hk1 hkfl y hy hy_sum
  exact hpass k hk1 (hkfl.trans hfloor_le) y hy hy_sum

end SharpSteinitz
