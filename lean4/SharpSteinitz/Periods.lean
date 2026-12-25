module

public import SharpSteinitz.Spec
public import SharpSteinitz.Hats

@[expose] public section

/-!
# Section 7: Repairing Cuts and Ordering the Interiors

Formalizes Section 7 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- Partition of `[0, 1]` into `m ≥ 1` equal periods of length `p = 1/m` and centered pieces
  `B_0, B_1, ..., B_m` around interior cuts `t_k = k p` (`1 ≤ k < m`).
- Exact compatibility of independent piece splits at consecutive cuts: at cut `t_k`, both halves of
  every earlier piece `B_j` (`j < k`) are present, so only the split of `B_k` affects the sum at `t_k`.
- Exact cut repair identity (`eq_repair`, Equation (16)):
  `a + ∑_{j ∈ B_k} ξ_j • z_j = F(t_k)` for any right inverse `R` of the piece column matrix, so the
  cumulative error at `t_k` equals the single rounding error `∑_{j ∈ B_k} (x_j - ξ_j) • z_j`.
- Exact interior interpolation identity (`eq_interior`, Equation (17)) for single and multi-part
  periods, together with the count deviation bound `|l - a θ| ≤ 2` for nearly-uniform marks.
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Part 1: Centered Pieces and Cut Repair (Eq. (16)) -/

/-- Exact cut repair identity (`eq:repair`, Section 7.1):
given any right inverse `R : E → (ι → ℝ)` of `z : ι → E` on `B : Finset ι` (meaning
`∑ j ∈ B, R u j • z j = u` for all `u`), setting `Δ = F - a - (1/2) • ∑ j ∈ B, z j` and
`ξ j = 1/2 + R Δ j` satisfies `a + ∑ j ∈ B, ξ j • z j = F`. -/
theorem eq_repair {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Finset ι) (z : ι → E) (R : E → ι → ℝ)
    (hR : ∀ u : E, ∑ j ∈ B, R u j • z j = u)
    (a F : E) :
    let Δ : E := F - a - (1 / 2 : ℝ) • ∑ j ∈ B, z j
    let ξ : ι → ℝ := fun j => (1 / 2 : ℝ) + R Δ j
    a + ∑ j ∈ B, ξ j • z j = F := by
  intro Δ ξ
  have hsum : ∑ j ∈ B, ξ j • z j = (1 / 2 : ℝ) • ∑ j ∈ B, z j + Δ := by
    dsimp only [ξ]
    simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hR Δ]
  rw [hsum]
  dsimp only [Δ]
  abel

/-- Consequence of `eq_repair`: after rounding `ξ` to `x : ι → ℝ`, the cumulative error
`(a + ∑_{j ∈ B} x_j z_j) - F` equals identically the single rounding error
`∑_{j ∈ B} (x_j - ξ_j) z_j`! -/
theorem cut_error_eq_rounding_error {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Finset ι) (z : ι → E) (R : E → ι → ℝ)
    (hR : ∀ u : E, ∑ j ∈ B, R u j • z j = u)
    (a F : E) (x : ι → ℝ) :
    let Δ : E := F - a - (1 / 2 : ℝ) • ∑ j ∈ B, z j
    let ξ : ι → ℝ := fun j => (1 / 2 : ℝ) + R Δ j
    (a + ∑ j ∈ B, x j • z j) - F = ∑ j ∈ B, (x j - ξ j) • z j := by
  intro Δ ξ
  have hrep := eq_repair B z R hR a F
  dsimp only at hrep
  have hdiff : ∑ j ∈ B, (x j - ξ j) • z j = (∑ j ∈ B, x j • z j) - ∑ j ∈ B, ξ j • z j := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [hdiff, ← hrep]
  abel

/-- Piece-to-period assignment compatibility (Section 7):
given `m + 1` disjoint pieces `piece 0, ..., piece m` of a finite set `S` and subsets
`leftHalf k ⊆ piece k` for interior cuts `1 ≤ k < m` (with `leftHalf 0 = ∅`, `leftHalf m = piece m`),
define period `r` (`0 ≤ r < m`) to receive `(piece r \ leftHalf r) ∪ leftHalf (r + 1)`
(for `r = 0`, `piece 0 ∪ leftHalf 1`; for `r = m - 1`, `(piece (m-1) \ leftHalf (m-1)) ∪ piece m`).
Then the union of the first `k` periods (`1 ≤ k < m`) is EXACTLY `(⋃_{j < k} piece j) ∪ leftHalf k`! -/
theorem periods_prefix_eq_pieces_union_leftHalf {ι E : Type*} [DecidableEq ι] [AddCommGroup E]
    {m : ℕ} (hm : 2 ≤ m)
    (piece : Fin (m + 1) → Finset ι)
    (hdisj : ∀ i j : Fin (m + 1), i ≠ j → Disjoint (piece i) (piece j))
    (leftHalf : Fin (m + 1) → Finset ι)
    (hsub : ∀ j, leftHalf j ⊆ piece j)
    (h0 : leftHalf 0 = ∅)
    (hm_last : leftHalf (Fin.last m) = piece (Fin.last m))
    (z : ι → E) :
    let period : Fin m → Finset ι := fun r =>
      (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
    (∀ k : ℕ, (hk : k ≤ m) →
      ∑ r : Fin k, ∑ j ∈ period ⟨r.1, by omega⟩, z j =
        (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
        (if hkm : k < m then ∑ j ∈ leftHalf ⟨k, by omega⟩, z j else ∑ j ∈ piece (Fin.last m), z j)) := by
  intro period k hk
  induction k with
  | zero =>
    have h0lt : 0 < m := by omega
    simp [h0lt, h0]
  | succ k ih =>
    have hk_le : k ≤ m := by omega
    have hk_lt : k < m := by omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hk_le, dite_eq_left hk_lt]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hdisj_r : Disjoint (piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩)
        (leftHalf ⟨k + 1, by omega⟩) := by
      have hne : (⟨k, by omega⟩ : Fin (m + 1)) ≠ ⟨k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      exact ((hdisj _ _ hne).mono_left Finset.sdiff_subset).mono_right (hsub _)
    have hper : ∑ j ∈ period ⟨k, hk_lt⟩, z j =
        (∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j) +
        ∑ j ∈ leftHalf ⟨k + 1, by omega⟩, z j := by
      dsimp only [period]
      exact Finset.sum_union hdisj_r
    have hsplit : ∑ j ∈ leftHalf ⟨k, by omega⟩, z j +
        ∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j =
        ∑ j ∈ piece ⟨k, by omega⟩, z j := by
      rw [add_comm]
      exact Finset.sum_sdiff (hsub ⟨k, by omega⟩)
    rw [hper]
    by_cases hk1 : k + 1 < m
    · rw [dite_eq_left hk1]
      calc (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ∑ j ∈ leftHalf ⟨k, by omega⟩, z j +
            ((∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j) +
              ∑ j ∈ leftHalf ⟨k + 1, by omega⟩, z j)
          = (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ((∑ j ∈ leftHalf ⟨k, by omega⟩, z j) +
              ∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j) +
            ∑ j ∈ leftHalf ⟨k + 1, by omega⟩, z j := by abel
        _ = (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ∑ j ∈ piece ⟨k, by omega⟩, z j +
            ∑ j ∈ leftHalf ⟨k + 1, by omega⟩, z j := by rw [hsplit]
    · have hkm : k + 1 = m := by omega
      rw [dite_eq_right hk1]
      have hlast_eq : (⟨k + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hkm])
      rw [hlast_eq, hm_last]
      calc (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ∑ j ∈ leftHalf ⟨k, by omega⟩, z j +
            ((∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j) +
              ∑ j ∈ piece (Fin.last m), z j)
          = (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ((∑ j ∈ leftHalf ⟨k, by omega⟩, z j) +
              ∑ j ∈ piece ⟨k, by omega⟩ \ leftHalf ⟨k, by omega⟩, z j) +
            ∑ j ∈ piece (Fin.last m), z j := by abel
        _ = (∑ p : Fin k, ∑ j ∈ piece ⟨p.1, by omega⟩, z j) +
            ∑ j ∈ piece ⟨k, by omega⟩, z j +
            ∑ j ∈ piece (Fin.last m), z j := by rw [hsplit]

/-! ### Part 2: Interior Interpolation Identity (Eq. (17)) and Count Deviation -/

/-- Exact interior interpolation identity (`eq:interior`, Section 7.2) for one period `[u, u + p]`
with `a > 0` columns summed to `S_0 = cum_+ - cum_-`. -/
theorem eq_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    (cumMinus cumPlus FMinus FPlus Ft prefixL S0 : E)
    (θ : ℝ) (l a : ℕ)
    (hS0 : cumPlus - cumMinus = S0) :
    let AMinus : E := cumMinus - FMinus
    let APlus : E := cumPlus - FPlus
    (cumMinus + prefixL) - Ft =
      (1 - θ) • AMinus + θ • APlus +
      (prefixL - ((l : ℝ) / (a : ℝ)) • S0) +
      (((l : ℝ) / (a : ℝ)) - θ) • S0 +
      ((1 - θ) • FMinus + θ • FPlus - Ft) := by
  intro AMinus APlus
  have h1 : (1 - θ) • AMinus + θ • APlus + ((1 - θ) • FMinus + θ • FPlus - Ft) =
      (1 - θ) • cumMinus + θ • cumPlus - Ft := by
    dsimp only [AMinus, APlus]
    rw [smul_sub, smul_sub]
    abel
  have h2 : (1 - θ) • cumMinus + θ • cumPlus = cumMinus + θ • S0 := by
    rw [← hS0, sub_smul, one_smul, smul_sub]
    abel
  have h3 : (prefixL - ((l : ℝ) / (a : ℝ)) • S0) + (((l : ℝ) / (a : ℝ)) - θ) • S0 =
      prefixL - θ • S0 := by
    rw [sub_smul]
    abel
  calc (cumMinus + prefixL) - Ft
      = ((cumMinus + θ • S0) - Ft) + (prefixL - θ • S0) := by abel
    _ = ((1 - θ) • cumMinus + θ • cumPlus - Ft) +
        ((prefixL - ((l : ℝ) / (a : ℝ)) • S0) + (((l : ℝ) / (a : ℝ)) - θ) • S0) := by
        rw [h2, h3]
    _ = ((1 - θ) • AMinus + θ • APlus + ((1 - θ) • FMinus + θ • FPlus - Ft)) +
        ((prefixL - ((l : ℝ) / (a : ℝ)) • S0) + (((l : ℝ) / (a : ℝ)) - θ) • S0) := by
        rw [h1]
    _ = (1 - θ) • AMinus + θ • APlus +
        (prefixL - ((l : ℝ) / (a : ℝ)) • S0) +
        (((l : ℝ) / (a : ℝ)) - θ) • S0 +
        ((1 - θ) • FMinus + θ • FPlus - Ft) := by abel

/-- Multi-part interior interpolation identity (Section 7.2):
when a period's assigned columns are partitioned into `M` parts with part totals `S_r` summing to
`cumPlus - cumMinus` and part prefixes `prefixL r`, the endpoint and target interpolation terms
occur only once while the centered and count terms sum over the parts! -/
theorem eq_interior_multipart {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    (cumMinus cumPlus FMinus FPlus Ft : E)
    (S : Fin M → E) (prefixL : Fin M → E) (l a : Fin M → ℕ)
    (θ : ℝ)
    (hS : ∑ r : Fin M, S r = cumPlus - cumMinus)
    (hzero : ∀ r : Fin M, a r = 0 → S r = 0 ∧ prefixL r = 0) :
    let AMinus : E := cumMinus - FMinus
    let APlus : E := cumPlus - FPlus
    (cumMinus + ∑ r : Fin M, prefixL r) - Ft =
      (1 - θ) • AMinus + θ • APlus +
      (∑ r : Fin M, (prefixL r - (if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) • S r)) +
      (∑ r : Fin M, ((if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) - θ) • S r) +
      ((1 - θ) • FMinus + θ • FPlus - Ft) := by
  intro AMinus APlus
  have h1 : (1 - θ) • AMinus + θ • APlus + ((1 - θ) • FMinus + θ • FPlus - Ft) =
      (1 - θ) • cumMinus + θ • cumPlus - Ft := by
    dsimp only [AMinus, APlus]; rw [smul_sub, smul_sub]; abel
  have h2 : (1 - θ) • cumMinus + θ • cumPlus = cumMinus + θ • ∑ r : Fin M, S r := by
    rw [hS, sub_smul, one_smul, smul_sub]; abel
  have h3 :
      (∑ r : Fin M, (prefixL r - (if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) • S r)) +
      (∑ r : Fin M, ((if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) - θ) • S r) =
      (∑ r : Fin M, prefixL r) - θ • ∑ r : Fin M, S r := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sub_smul]; abel
  have _ := hzero
  calc (cumMinus + ∑ r : Fin M, prefixL r) - Ft
      = ((cumMinus + θ • ∑ r : Fin M, S r) - Ft) +
        ((∑ r : Fin M, prefixL r) - θ • ∑ r : Fin M, S r) := by abel
    _ = ((1 - θ) • cumMinus + θ • cumPlus - Ft) +
        ((∑ r : Fin M, (prefixL r - (if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) • S r)) +
        (∑ r : Fin M, ((if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) - θ) • S r)) := by
        rw [h2, h3]
    _ = ((1 - θ) • AMinus + θ • APlus + ((1 - θ) • FMinus + θ • FPlus - Ft)) +
        ((∑ r : Fin M, (prefixL r - (if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) • S r)) +
        (∑ r : Fin M, ((if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) - θ) • S r)) := by
        rw [h1]
    _ = (1 - θ) • AMinus + θ • APlus +
        (∑ r : Fin M, (prefixL r - (if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) • S r)) +
        (∑ r : Fin M, ((if a r = 0 then (0 : ℝ) else (l r : ℝ) / (a r : ℝ)) - θ) • S r) +
        ((1 - θ) • FMinus + θ • FPlus - Ft) := by abel

/-- Count deviation for nearly uniform marks in `[u, u + p]` (Section 7.2):
if `a ≥ 1` items are placed at relative positions `τ_j` within `1 / (10 a)` of `(j + 1/2) / a`
(`0 ≤ j < a`), then `τ` is strictly increasing, lies in `(0, 1)`, and for every `θ ∈ [0, 1]`,
the count `l = #{j | τ_j ≤ θ}` satisfies `|l - a θ| ≤ 2`! -/
theorem nearly_uniform_marks_count {a : ℕ} (ha : 1 ≤ a) (τ : Fin a → ℝ)
    (hτ : ∀ j : Fin a, |τ j - ((j.1 : ℝ) + 1 / 2) / (a : ℝ)| ≤ 1 / (10 * (a : ℝ))) :
    StrictMono τ ∧
    (∀ j : Fin a, τ j ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      let l : ℕ := (Finset.univ.filter (fun j : Fin a => τ j ≤ θ)).card
      |(l : ℝ) - (a : ℝ) * θ| ≤ 2) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hstrict : StrictMono τ := by
    intro j₁ j₂ hlt
    have h1 := (abs_le.mp (hτ j₁)).2
    have h2 := (abs_le.mp (hτ j₂)).1
    have hj : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
    have hstep : ((j₁.1 : ℝ) + 1 / 2) / (a : ℝ) + 1 / (10 * (a : ℝ)) <
        ((j₂.1 : ℝ) + 1 / 2) / (a : ℝ) - 1 / (10 * (a : ℝ)) := by
      have hdiff : (((j₂.1 : ℝ) + 1 / 2) / (a : ℝ) - 1 / (10 * (a : ℝ))) -
          (((j₁.1 : ℝ) + 1 / 2) / (a : ℝ) + 1 / (10 * (a : ℝ))) =
          ((j₂.1 : ℝ) - (j₁.1 : ℝ) - 1 / 5) / (a : ℝ) := by field_simp; ring
      have hpos : 0 < ((j₂.1 : ℝ) - (j₁.1 : ℝ) - 1 / 5) / (a : ℝ) :=
        div_pos (by linarith) ha_pos
      linarith
    linarith
  refine ⟨hstrict, fun j => ?_, fun θ hθ => ?_⟩
  · have h1 := abs_le.mp (hτ j)
    have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    have hj_le : (j.1 : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast j.2
    constructor
    · have : 0 < ((j.1 : ℝ) + 1 / 2) / (a : ℝ) - 1 / (10 * (a : ℝ)) := by
        have : ((j.1 : ℝ) + 1 / 2) / (a : ℝ) - 1 / (10 * (a : ℝ)) =
            ((j.1 : ℝ) + 2 / 5) / (a : ℝ) := by field_simp; ring
        rw [this]; positivity
      linarith
    · have : ((j.1 : ℝ) + 1 / 2) / (a : ℝ) + 1 / (10 * (a : ℝ)) < 1 := by
        have : 1 - (((j.1 : ℝ) + 1 / 2) / (a : ℝ) + 1 / (10 * (a : ℝ))) =
            ((a : ℝ) - (j.1 : ℝ) - 3 / 5) / (a : ℝ) := by field_simp; ring
        have hpos : 0 < ((a : ℝ) - (j.1 : ℝ) - 3 / 5) / (a : ℝ) :=
          div_pos (by linarith) ha_pos
        linarith
      linarith
  · dsimp only
    let S := Finset.univ.filter (fun j : Fin a => τ j ≤ θ)
    -- Every `j ∈ S` has `(j + 0.4) / a ≤ θ`, so `j + 1 ≤ a θ + 1`.
    -- Every `j ∉ S` has `θ < (j + 0.6) / a`, so `a θ - 0.6 < j`.
    have hupper : ∀ j ∈ S, (j.1 : ℝ) ≤ (a : ℝ) * θ := by
      intro j hj
      have hle : τ j ≤ θ := (Finset.mem_filter.mp hj).2
      have hlow := (abs_le.mp (hτ j)).1
      have hprod : ((j.1 : ℝ) + 1 / 2) - 1 / 10 ≤ (a : ℝ) * θ := by
        have h1 : ((j.1 : ℝ) + 2 / 5) / (a : ℝ) ≤ θ := by
          have : ((j.1 : ℝ) + 1 / 2) / (a : ℝ) - 1 / (10 * (a : ℝ)) =
              ((j.1 : ℝ) + 2 / 5) / (a : ℝ) := by field_simp; ring
          linarith
        have h2 := (div_le_iff₀ ha_pos).mp h1
        linarith
      linarith
    have hlower : ∀ j : Fin a, (j.1 : ℝ) + 1 ≤ (a : ℝ) * θ → j ∈ S := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have hhi := (abs_le.mp (hτ j)).2
      have h1 : ((j.1 : ℝ) + 3 / 5) / (a : ℝ) ≤ θ := by
        rw [div_le_iff₀ ha_pos]; linarith
      have h2 : ((j.1 : ℝ) + 1 / 2) / (a : ℝ) + 1 / (10 * (a : ℝ)) =
          ((j.1 : ℝ) + 3 / 5) / (a : ℝ) := by field_simp; ring
      linarith
    rw [abs_le]
    have hSdef : (Finset.univ.filter (fun j : Fin a => τ j ≤ θ)).card = S.card := rfl
    rw [hSdef]
    constructor
    · -- Lower bound: `a * θ - 2 ≤ S.card`.
      by_cases hsmall : (a : ℝ) * θ ≤ 1
      · linarith [Nat.cast_nonneg (α := ℝ) S.card]
      · push Not at hsmall
        let m : ℕ := min a (Int.toNat ⌊(a : ℝ) * θ⌋)
        have hsub : Finset.univ.filter (fun j : Fin a => j.1 + 1 ≤ m) ⊆ S := by
          intro j hj
          have hjm : j.1 + 1 ≤ m := (Finset.mem_filter.mp hj).2
          have hle_fl : j.1 + 1 ≤ Int.toNat ⌊(a : ℝ) * θ⌋ := hjm.trans (min_le_right _ _)
          have hcast : ((j.1 + 1 : ℕ) : ℝ) ≤ (a : ℝ) * θ := by
            have hnn : (0 : ℝ) ≤ (a : ℝ) * θ := mul_nonneg ha_pos.le hθ.1
            have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (Int.toNat ⌊(a : ℝ) * θ⌋ : ℝ) := by
              exact_mod_cast hle_fl
            have h2 : (Int.toNat ⌊(a : ℝ) * θ⌋ : ℝ) = (⌊(a : ℝ) * θ⌋ : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
            linarith [Int.floor_le ((a : ℝ) * θ)]
          exact hlower j (by push_cast at hcast; linarith)
        have hcard_ge : m ≤ S.card := by
          have hm_le : m ≤ a := min_le_left _ _
          have hcard_f : (Finset.univ.filter (fun j : Fin a => j.1 + 1 ≤ m)).card = m := by
            have hbij : (Finset.univ.filter (fun j : Fin a => j.1 + 1 ≤ m)).card =
                (Finset.univ : Finset (Fin m)).card := by
              refine (Finset.card_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ : Fin a))
                (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2)
                (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
                (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          have h1 := Finset.card_le_card hsub
          omega
        have hm_ge : (a : ℝ) * θ - 1 ≤ (m : ℝ) := by
          have hm_eq : m = Int.toNat ⌊(a : ℝ) * θ⌋ := by
            apply min_eq_right
            have hle_a : (a : ℝ) * θ ≤ (a : ℝ) := by nlinarith [hθ.2]
            have hfl_le : ⌊(a : ℝ) * θ⌋ ≤ (a : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
            omega
          rw [hm_eq]
          have hnn : (0 : ℝ) ≤ (a : ℝ) * θ := mul_nonneg ha_pos.le hθ.1
          have h2 : (Int.toNat ⌊(a : ℝ) * θ⌋ : ℝ) = (⌊(a : ℝ) * θ⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
          rw [h2]; linarith [Int.lt_floor_add_one ((a : ℝ) * θ)]
        have hge_r : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
        linarith
    · -- Upper bound: `S.card ≤ a * θ + 2`.
      by_cases hEmpty : S = ∅
      · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
        linarith [mul_nonneg ha_pos.le hθ.1]
      · obtain ⟨jmax, hjmaxS, hjmax⟩ := S.exists_max_image (fun j : Fin a => j.1)
          (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hsub : S ⊆ Finset.univ.filter (fun j : Fin a => j.1 ≤ jmax.1) := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjmax j hj⟩
        have hcard_le : S.card ≤ jmax.1 + 1 := by
          have h1 := Finset.card_le_card hsub
          have h2 : (Finset.univ.filter (fun j : Fin a => j.1 ≤ jmax.1)).card = jmax.1 + 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin a => j.1 ≤ jmax.1)).card =
                (Finset.univ : Finset (Fin (jmax.1 + 1))).card := by
              refine (Finset.card_bij (fun (i : Fin (jmax.1 + 1)) _ =>
                (⟨i.1, by have := jmax.2; have := i.2; omega⟩ : Fin a))
                (fun i _ => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Nat.lt_succ_iff.mp i.2)
                (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
                (fun j hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          omega
        have hjmax_le : (jmax.1 : ℝ) ≤ (a : ℝ) * θ := hupper jmax hjmaxS
        have hcard_r : (S.card : ℝ) ≤ (jmax.1 : ℝ) + 1 := by exact_mod_cast hcard_le
        linarith

end SharpSteinitz
