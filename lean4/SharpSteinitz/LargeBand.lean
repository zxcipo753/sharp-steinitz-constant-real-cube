module

public import SharpSteinitz.Bands
public import SharpSteinitz.Prior
public import SharpSteinitz.Profiles

@[expose] public section

/-!
# Section 9.2 & Section 10 (`LargeBand`): Concrete Band Partition, Radius-2 Augmented Lifts, Two-List Split (`eq:implement`), Action-Modified Profiles (`eq:slopes`), Empirical Cut Repair (`eq:empirical`–`eq:half`), and Large-Band Realization

Formalizes the concrete band decomposition of Section 9.2 and the complete large-band assignment
machinery of Section 10:
1. **Radius-2 augmented space & chain norm stability** (`bandAugWPen`, `band_aug_lift_props`):
   using `eq_basis_extSpace` at radius `a₀ = 2` (`‖S‖_{2→*} ≤ 2 √q`), each lifted column
   `vHat j = (v j - S x_j, Z_j)` increases `extStarNorm` by at most `4 q ε + 4 q^{-3/2}`, so
   along any descending tree chain starting from unit inputs, all inputs stay in the ball of radius `2`!
2. **Concrete greedy band decomposition (`BandDecomp`, `build_band_decomp`, Section 9.2)**:
   partitions a `TwoClassExtraction` using `exists_good_window_offset` and greedy merging into
   large (`rank ≥ B`) and small (`rank < 2 B`) bands with an optional prescribed break for a
   distinguished class, proving all window, size, rank, mesh (`eq:meshes`), and slow-part bounds!
3. **Two-list split (`eq:implement`) & action-modified profiles (`eq:slopes`, Section 10.1)**:
   splits groups with `bin ≥ a + 1200` via `endpoint_round` (`Profiles.lean`), achieving
   `‖Z R' - I'‖_op + ‖E^0 R'‖_op ≤ M^{-1100}` and `∑' (4 l)^{24} cTilde_l ≤ M^{-200}`!
4. **Neumann-series empirical cut inversion (`eq:empirical`, `eq:half`, Section 10.2)** and
   **large-band cut rounding & slow/fast interior ordering (`large_band_realize`, Section 10.3)**
   via `prop_local` (`b = 1`)!
-/

namespace SharpSteinitz

open scoped BigOperators Matrix MatrixOrder

/-! ### Part 1: Radius-2 Augmented Space and Lift Norm Stability (Section 10, `eq:augmented`) -/

/-- Penalty weight `wPen(q) = q^{-4} * T(q)^{-2}` in `eq:augmented` for tree nodes (`Section 10`). -/
noncomputable def bandAugWPen (q : ℕ) : ℝ := (q : ℝ) ^ (-4 : ℤ) * (bandT q) ^ (-2 : ℤ)

lemma bandAugWPen_pos {q : ℕ} (hq : IsLargeBandDim q) : 0 < bandAugWPen q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by have := q_pos_of_largeBandDim hq; exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  unfold bandAugWPen; positivity

/-- **Radius-2 augmented space properties (`eq:augmented`, Section 10)**:
for `IsLargeBandDim q`, radius-2 basis `(coord, S)` (`‖S c‖_* ≤ 2 √q |c|_2`), and a
`TwoClassExtraction` with `k ≤ 2 q` and input norm `≤ R_in` (`1 ≤ R_in ≤ 2`), the lifts
`vHat j = augJoin (v j - S (coord (v j))) (fun a => data.Z a j)` satisfy:
1. `vHat j ∈ augSubspace Ksub (augSuffixSubspace data.blockOf (data.groupOf j))`;
2. `augPhi S Ymat (vHat j) = v j - S (fun c => data.E c j)`;
3. `extStarNorm Ehat (vHat j) ≤ R_in + 4 * (q : ℝ) * bandEps q + 4 * (q : ℝ) ^ (-3 / 2 : ℝ)`;
4. `extStarNorm Ehat (vHat j) ≤ R_in + (q : ℝ) ^ (-1 : ℤ)` (and `≤ 2` if `R_in ≤ 2 - (bandL q : ℝ)⁻¹`!). -/
theorem band_aug_lift_props {d m q n : ℕ} (hq : IsLargeBandDim q)
    (E : ExtSpace d m) {Ksub H : Submodule ℝ (Fin m → ℝ)} (_hKH : Ksub ≤ H)
    (S : (Fin q → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hS_norm : ∀ c, extStarNorm E (S c) ≤ 2 * Real.sqrt (q : ℝ) * l2Norm c)
    (v : Fin n → (Fin m → ℝ)) (hvH : ∀ j, v j ∈ H) {R_in : ℝ} (_hRin0 : 0 ≤ R_in)
    (hv_norm : ∀ j, extStarNorm E (v j) ≤ R_in)
    (coord : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hS_mod : ∀ x ∈ H, S (coord x) - x ∈ Ksub)
    {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) (fun j => coord (v j)) colClass) :
    let Ymat : Matrix (Fin q) (Fin data.k) ℝ := Matrix.of fun c a => ∑ l : Fin n, coord (v l) c * data.R l a
    let Ehat := augExtSpace E S Ymat (bandAugWPen q) (bandAugWPen_pos hq)
    let vHat : Fin n → Fin (m + data.k) → ℝ := fun j => augJoin (v j - S (coord (v j))) (fun a => data.Z a j)
    (∀ j : Fin n, vHat j ∈ augSubspace Ksub (augSuffixSubspace data.blockOf (data.groupOf j).1)) ∧
    (∀ j : Fin n, augPhi S Ymat (vHat j) = v j - S (fun c => data.E c j)) ∧
    (∀ j : Fin n, extStarNorm Ehat (vHat j) ≤ R_in + 4 * (q : ℝ) * bandEps q + 4 * (q : ℝ) ^ (-3 / 2 : ℝ)) ∧
    (∀ j : Fin n, extStarNorm Ehat (vHat j) ≤ R_in + 1 / (q : ℝ)) := by
  intro Ymat Ehat vHat
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_big : (1000 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 := (two_pow_bandL_bounds hq2).1
    have h2 : (10 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (12 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 12 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    have h3 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    exact h3.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans h1)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hPhi : ∀ j : Fin n, augPhi S Ymat (vHat j) = v j - S (fun c => data.E c j) := fun j => by
    dsimp only [vHat]; rw [augPhi_augJoin]
    have hYZ : Ymat.mulVec (fun a => data.Z a j) = coord (v j) - (fun c => data.E c j) := by
      ext c; simp only [Matrix.mulVec, dotProduct, Ymat, Matrix.of_apply, Pi.sub_apply]
      have hfac := data.factor j c; linarith only [hfac]
    rw [hYZ, map_sub]; abel
  have hSE : ∀ j : Fin n, extStarNorm E (S (fun c => data.E c j)) ≤ 4 * (q : ℝ) * bandEps q := fun j => by
    have hE2 : l2Norm (fun c => data.E c j) ≤ 2 * Real.sqrt (q : ℝ) * bandEps q := by
      unfold l2Norm
      have h1 := Real.sqrt_le_sqrt (data.E_norm j)
      have hε0 : 0 < bandEps q := (eq_ranktree_preconds hq).1
      have h2 : 4 * (q : ℝ) * (bandEps q) ^ 2 = (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      rw [h2, Real.sqrt_sq (by positivity)] at h1; exact h1
    calc extStarNorm E (S (fun c => data.E c j))
        ≤ 2 * Real.sqrt (q : ℝ) * l2Norm (fun c => data.E c j) := hS_norm _
      _ ≤ 2 * Real.sqrt (q : ℝ) * (2 * Real.sqrt (q : ℝ) * bandEps q) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = 4 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * bandEps q := by ring
      _ = 4 * (q : ℝ) * bandEps q := by rw [Real.mul_self_sqrt hq_pos.le]
  have hpen : ∀ j : Fin n, Real.sqrt (bandAugWPen q * l2NormSq (fun a => data.Z a j)) ≤ 4 * (q : ℝ) ^ (-3 / 2 : ℝ) := fun j => by
    have hZ := data.Z_full_norm j
    have hmul : bandAugWPen q * (16 * (bandT q) ^ 2 * (q : ℝ)) = 16 * (q : ℝ) ^ (-3 : ℤ) := by
      unfold bandAugWPen
      rw [show (bandT q) ^ (-2 : ℤ) = ((bandT q) ^ 2)⁻¹ by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]]
      have hq3 : (q : ℝ) ^ (-4 : ℤ) * (q : ℝ) = (q : ℝ) ^ (-3 : ℤ) := by
        conv_lhs => rhs; rw [← zpow_one (q : ℝ)]
        rw [← zpow_add₀ hq_pos.ne']; congr 1
      calc (q : ℝ) ^ (-4 : ℤ) * ((bandT q) ^ 2)⁻¹ * (16 * (bandT q) ^ 2 * (q : ℝ))
          = 16 * (((bandT q) ^ 2)⁻¹ * (bandT q) ^ 2) * ((q : ℝ) ^ (-4 : ℤ) * (q : ℝ)) := by ring
        _ = 16 * 1 * (q : ℝ) ^ (-3 : ℤ) := by rw [inv_mul_cancel₀ (sq_pos_of_pos hT_pos).ne', hq3]
        _ = 16 * (q : ℝ) ^ (-3 : ℤ) := by ring
    have hsq : (4 * (q : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 = 16 * (q : ℝ) ^ (-3 : ℤ) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-3 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le,
        show (-3 / 2 : ℝ) * (2 : ℕ) = (-3 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
    calc Real.sqrt (bandAugWPen q * l2NormSq (fun a => data.Z a j))
        ≤ Real.sqrt (bandAugWPen q * (16 * (bandT q) ^ 2 * (q : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hZ (bandAugWPen_pos hq).le)
      _ = Real.sqrt ((4 * (q : ℝ) ^ (-3 / 2 : ℝ)) ^ 2) := by rw [hmul, hsq]
      _ = 4 * (q : ℝ) ^ (-3 / 2 : ℝ) := Real.sqrt_sq (by positivity)
  have hbd : ∀ j : Fin n, extStarNorm Ehat (vHat j) ≤ R_in + 4 * (q : ℝ) * bandEps q + 4 * (q : ℝ) ^ (-3 / 2 : ℝ) := fun j => by
    have hPhi_norm : extStarNorm E (augPhi S Ymat (vHat j)) ≤ R_in + 4 * (q : ℝ) * bandEps q := by
      rw [hPhi j, sub_eq_add_neg]
      have htri := (extStarNorm_props E).2.2.1 (v j) (-S (fun c => data.E c j))
      rw [(extStarNorm_props E).2.2.2] at htri
      linarith only [htri, hv_norm j, hSE j]
    unfold extStarNorm
    refine max_le ?_ ?_
    · rw [augExtSpace_V_mulVec]
      exact ((le_max_left _ _).trans hPhi_norm).trans (by linarith only [show (0 : ℝ) ≤ 4 * (q : ℝ) ^ (-3 / 2 : ℝ) by positivity])
    · unfold extSeminorm; rw [augExtSpace_quad]
      have h1 : Real.sqrt (dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) +
            bandAugWPen q * l2NormSq (augRight (vHat j))) ≤
          extSeminorm E (augPhi S Ymat (vHat j)) + Real.sqrt (bandAugWPen q * l2NormSq (augRight (vHat j))) := by
        have ha : 0 ≤ dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) := by
          simpa only [star_trivial] using E.hΛ.dotProduct_mulVec_nonneg _
        have hb : 0 ≤ bandAugWPen q * l2NormSq (augRight (vHat j)) := mul_nonneg (bandAugWPen_pos hq).le (l2NormSq_nonneg _)
        have hsq : dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j))) +
              bandAugWPen q * l2NormSq (augRight (vHat j)) ≤
            (extSeminorm E (augPhi S Ymat (vHat j)) + Real.sqrt (bandAugWPen q * l2NormSq (augRight (vHat j)))) ^ 2 := by
          unfold extSeminorm
          have hsa := Real.sq_sqrt ha; have hsb := Real.sq_sqrt hb
          have hprod : 0 ≤ Real.sqrt (dotProduct (augPhi S Ymat (vHat j)) (E.Λ.mulVec (augPhi S Ymat (vHat j)))) *
              Real.sqrt (bandAugWPen q * l2NormSq (augRight (vHat j))) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          nlinarith only [hsa, hsb, hprod]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg ((extSeminorm_props E).1 _) (Real.sqrt_nonneg _)))
      have hr : augRight (vHat j) = fun a => data.Z a j := augRight_augJoin _ _
      rw [hr] at h1 ⊢
      have hS : extSeminorm E (augPhi S Ymat (vHat j)) ≤ R_in + 4 * (q : ℝ) * bandEps q :=
        (le_max_right _ _).trans hPhi_norm
      linarith only [h1, hS, hpen j]
  refine ⟨fun j => augJoin_mem_augSubspace.mpr ⟨by have := Ksub.neg_mem (hS_mod (v j) (hvH j)); simpa [neg_sub] using this,
    fun a hlt => data.Z_lower_tri a j hlt⟩, hPhi, hbd, fun j => ?_⟩
  refine (hbd j).trans ?_
  have h1 : 4 * (q : ℝ) * bandEps q ≤ 1 / (2 * (q : ℝ)) := by
    unfold bandEps
    have hq2_le : 8 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ (A_band : ℝ) := by
      have h8 : (8 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      have h3 : 8 * (q : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ (3 : ℕ) :=
        (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)).trans_eq (by ring)
      rw [← Real.rpow_natCast (q : ℝ) 3] at h3
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_big]) (by unfold A_band; norm_num))
    rw [Real.rpow_neg hq_pos.le, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hq2_le) (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) * (2 * (q : ℝ)))
    have hrew : 4 * (q : ℝ) * (2 * (q : ℝ)) * (8 * (q : ℝ) ^ (2 : ℕ))⁻¹ = 1 := by
      have hne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp [hne]; ring
    linarith only [hm, hrew,
      show 4 * (q : ℝ) * ((q : ℝ) ^ (A_band : ℝ))⁻¹ * (2 * (q : ℝ)) = 4 * (q : ℝ) * (2 * (q : ℝ)) * ((q : ℝ) ^ (A_band : ℝ))⁻¹ by ring]
  have h2 : 4 * (q : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / (2 * (q : ℝ)) := by
    have hrt : (8 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (8 : ℝ) ^ 2 ≤ (q : ℝ) := by linarith only [hq_big]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hm := mul_le_mul_of_nonneg_right hrt (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (-3 / 2 : ℝ))
    have hmul : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-3 / 2 : ℝ) = (q : ℝ)⁻¹ := by
      rw [← Real.rpow_add hq_pos, show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hmul] at hm
    have hdiv : 1 / (2 * (q : ℝ)) = (1 / 2 : ℝ) * (q : ℝ)⁻¹ := by field_simp [hq_pos.ne']
    linarith only [hm, hdiv]
  have hsum : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by field_simp [hq_pos.ne']; ring
  linarith only [h1, h2, hsum]

/-! ### Part 2: Concrete Greedy Band Decomposition (`BandDecomp`, Section 9.2) -/

/-- Exact data of a single band in the concrete decomposition of a `TwoClassExtraction` (`Section 9.2`). -/
structure BandSpec (m_grp : ℕ) where
  winStart : ℤ
  nextStart : Option ℤ
  isLarge : Bool
  groups : Finset (Fin m_grp)
  groups_nonempty : groups.Nonempty

/-- Complete concrete band decomposition of a `TwoClassExtraction` at `IsLargeBandDim q` (`Section 9.2`):
groups are partitioned into ordered bands `0, ..., numBands - 1`, each a single window of rank `≥ B`
(large band) or a greedy merge of consecutive windows of rank `< 2 B` (small band), with optional
prescribed break separating bins `≤ breakBin` from bins `> breakBin`! -/
structure BandDecomp {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass) where
  numBands : ℕ
  bands : Fin numBands → BandSpec data.m
  /-- Exact partition of all groups `Fin data.m`: -/
  bandOf : Fin data.m → Fin numBands
  mem_bandOf : ∀ i, i ∈ (bands (bandOf i)).groups
  band_disj : ∀ β₁ β₂ : Fin numBands, β₁ ≠ β₂ → Disjoint (bands β₁).groups (bands β₂).groups
  /-- Window starts strictly increase by multiples of `W`, and `nextStart` matches the next band's `winStart`: -/
  winStart_step : ∀ (β : Fin numBands) (hβ : β.1 + 1 < numBands),
    (bands β).winStart + (bandW q : ℤ) ≤ (bands ⟨β.1 + 1, hβ⟩).winStart ∧
    0 ≤ (bands ⟨β.1 + 1, hβ⟩).winStart
  nextStart_eq : ∀ β : Fin numBands,
    (bands β).nextStart = if h : β.1 + 1 < numBands then some (bands ⟨β.1 + 1, h⟩).winStart else none
  /-- Every group `i` in band `β` has bin in `[winStart, nextStart)` (and `< winStart + W` for a large band!): -/
  bin_ge_start : ∀ β i, i ∈ (bands β).groups → (bands β).winStart ≤ (bandBin q (data.nPre i) : ℤ)
  bin_lt_next : ∀ β e, (bands β).nextStart = some e → ∀ i ∈ (bands β).groups, (bandBin q (data.nPre i) : ℤ) < e
  large_bin_lt : ∀ β, (bands β).isLarge = true → ∀ i ∈ (bands β).groups,
    (bandBin q (data.nPre i) : ℤ) < (bands β).winStart + (bandW q : ℤ)
  /-- Rank bounds for large (`≥ B`) and small (`< 2 B`) bands: -/
  rank_large : ∀ β, (bands β).isLarge = true → bandB q ≤ ∑ i ∈ (bands β).groups, data.r i
  rank_small : ∀ β, (bands β).isLarge = false → ∑ i ∈ (bands β).groups, data.r i < 2 * bandB q
  /-- Total band count and boundary-corridor rank (`eq:classes` inputs!): -/
  numBands_le : (numBands : ℝ) ≤ 16 * (1 + (q : ℝ) / (bandB q : ℝ))
  boundaryRank_le :
    (∑ β ∈ Finset.univ.filter (fun β : Fin numBands => (bands β).nextStart.isSome),
      ∑ i ∈ Finset.univ.filter (fun i : Fin data.m =>
        ∃ e, (bands β).nextStart = some e ∧ e - 1200 ≤ (bandBin q (data.nPre i) : ℤ) ∧
          (bandBin q (data.nPre i) : ℤ) < e + 1200), (data.r i : ℝ)) ≤
    4800 * (q : ℝ) / (bandW q : ℝ)

/-- Helper: integer window index `winIdx off W j` for bin `j : ℕ` and offset `off : Fin W` (`W ≥ 1`):
`winStart = (winIdx : ℤ) * W + off - W`, giving `winStart ≤ j < winStart + W`! -/
private def bandWinIdx (W off j : ℕ) : ℕ := (j + W - off) / W

private def bandWinStart (W off idx : ℕ) : ℤ := (idx : ℤ) * (W : ℤ) + (off : ℤ) - (W : ℤ)

private lemma bandWinStart_bounds {W off j : ℕ} (hW : 1 ≤ W) (hoff : off < W) :
    bandWinStart W off (bandWinIdx W off j) ≤ (j : ℤ) ∧
    (j : ℤ) < bandWinStart W off (bandWinIdx W off j) + (W : ℤ) := by
  unfold bandWinStart bandWinIdx
  let q_nat : ℕ := (j + W - off) / W
  let r_nat : ℕ := (j + W - off) % W
  have hdiv : q_nat * W + r_nat = j + W - off := by
    dsimp only [q_nat, r_nat]; rw [mul_comm]; exact Nat.div_add_mod (j + W - off) W
  have hmod : r_nat < W := Nat.mod_lt _ (by omega)
  have hsub : ((j + W - off : ℕ) : ℤ) = (j : ℤ) + (W : ℤ) - (off : ℤ) := by omega
  have h1 : (q_nat : ℤ) * (W : ℤ) + (r_nat : ℤ) = (j : ℤ) + (W : ℤ) - (off : ℤ) := by
    have hc : ((q_nat * W + r_nat : ℕ) : ℤ) = ((j + W - off : ℕ) : ℤ) := by exact_mod_cast hdiv
    rw [Nat.cast_add, Nat.cast_mul] at hc
    linarith only [hc, hsub]
  have h2 : (0 : ℤ) ≤ (r_nat : ℤ) := Nat.cast_nonneg r_nat
  have h3 : (r_nat : ℤ) < (W : ℤ) := by exact_mod_cast hmod
  change (q_nat : ℤ) * (W : ℤ) + (off : ℤ) - (W : ℤ) ≤ (j : ℤ) ∧
    (j : ℤ) < (q_nat : ℤ) * (W : ℤ) + (off : ℤ) - (W : ℤ) + (W : ℤ)
  constructor <;> linarith only [h1, h2, h3]

/-- Top-level greedy band splitter on a sorted list of window indices (`Section 9.2`). -/
private def bandSplitAll (B : ℕ) (winRank : ℕ → ℕ) (sideOf : ℕ → Bool)
    (acc : List ℕ) (accRank : ℕ) (accSide : Bool) : List ℕ → List (Bool × List ℕ)
  | [] => if acc.isEmpty then [] else [(false, acc.reverse)]
  | w :: ws =>
      if B ≤ winRank w then
        (if acc.isEmpty then [] else [(false, acc.reverse)]) ++ (true, [w]) :: bandSplitAll B winRank sideOf [] 0 (sideOf w) ws
      else if !acc.isEmpty && (sideOf w != accSide || B ≤ accRank) then
        (false, acc.reverse) :: bandSplitAll B winRank sideOf [w] (winRank w) (sideOf w) ws
      else
        bandSplitAll B winRank sideOf (w :: acc) (accRank + winRank w) (sideOf w) ws

private def hasBothSides (sideOf : ℕ → Bool) (ls : List ℕ) : ℕ :=
  if ls.any (fun w => sideOf w == true) && ls.any (fun w => sideOf w == false) then 1 else 0

private lemma hasBothSides_le_one (sideOf : ℕ → Bool) (ls : List ℕ) : hasBothSides sideOf ls ≤ 1 := by
  unfold hasBothSides; split_ifs <;> omega

private lemma hasBothSides_mono (sideOf : ℕ → Bool) {ls₁ ls₂ : List ℕ}
    (hsub : ∀ w ∈ ls₁, w ∈ ls₂) : hasBothSides sideOf ls₁ ≤ hasBothSides sideOf ls₂ := by
  unfold hasBothSides
  by_cases h1 : (ls₁.any (fun w => sideOf w == true) && ls₁.any (fun w => sideOf w == false)) = true
  · have h2 : (ls₂.any (fun w => sideOf w == true) && ls₂.any (fun w => sideOf w == false)) = true := by
      simp only [Bool.and_eq_true, List.any_eq_true] at h1 ⊢
      exact ⟨let ⟨w, hw, hs⟩ := h1.1; ⟨w, hsub w hw, hs⟩, let ⟨w, hw, hs⟩ := h1.2; ⟨w, hsub w hw, hs⟩⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]; exact Nat.zero_le _

/-- Exact structural invariants of `bandSplitAll` by induction on `ws`. -/
private lemma bandSplitAll_inv (B : ℕ) (winRank : ℕ → ℕ) (sideOf : ℕ → Bool)
    (hside_mono : ∀ w₁ w₂, w₁ < w₂ → sideOf w₁ = true → sideOf w₂ = true) :
    ∀ (ws : List ℕ) (acc : List ℕ) (accRank : ℕ) (accSide : Bool),
      (∀ w ∈ acc, winRank w < B) →
      (∀ w ∈ acc, sideOf w = accSide) →
      (accRank = (acc.map winRank).sum) →
      (acc ≠ [] → accRank < 2 * B) →
      (acc.reverse ++ ws).Pairwise (· < ·) →
      let res := bandSplitAll B winRank sideOf acc accRank accSide ws
      (res.map Prod.snd).flatten = acc.reverse ++ ws ∧
      (∀ b ∈ res, b.2 ≠ []) ∧
      (∀ b ∈ res, b.1 = true → ∃ w, b.2 = [w] ∧ B ≤ winRank w) ∧
      (∀ b ∈ res, b.1 = false → (b.2.map winRank).sum < 2 * B ∧ ∀ w₁ ∈ b.2, ∀ w₂ ∈ b.2, sideOf w₁ = sideOf w₂) ∧
      (res.countP (fun b => decide ((b.2.map winRank).sum < B)) ≤
        res.countP (fun b => b.1) + 2 + hasBothSides sideOf (acc.reverse ++ ws)) := by
  intro ws
  induction ws with
  | nil =>
    intro acc accRank accSide _ hside hrank hlt2 _
    cases acc with
    | nil => simp [bandSplitAll]
    | cons a tl =>
      simp only [bandSplitAll, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton,
        ne_eq, List.reverse_eq_nil_iff, reduceCtorEq, not_false_eq_true, forall_eq, true_and,
        false_implies, true_implies, List.countP_cons, List.countP_nil]
      refine ⟨?_, ?_⟩
      · rw [List.map_reverse, List.sum_reverse, ← hrank]
        exact ⟨hlt2 (List.cons_ne_nil _ _), fun w₁ h1 w₂ h2 =>
          (hside w₁ (List.mem_reverse.mp h1)).trans (hside w₂ (List.mem_reverse.mp h2)).symm⟩
      · split_ifs <;> omega
  | cons w ws ih =>
    intro acc accRank accSide hacc_lt hacc_side hacc_rk hacc_lt2 hpw
    dsimp only
    rw [bandSplitAll]
    by_cases hlarge : B ≤ winRank w
    · -- Case 1: `w` is a LARGE window (`B ≤ winRank w`)!
      rw [ite_eq_left hlarge]
      have hpw_ws : ([] ++ ws).Pairwise (· < ·) := by
        simp only [List.nil_append]
        exact ((List.pairwise_append.mp hpw).2.1).tail
      have hih := ih [] 0 (sideOf w) (fun _ h => nomatch h) (fun _ h => nomatch h) rfl
        (fun h => (h rfl).elim) (by simpa using hpw_ws)
      obtain ⟨hflat, hne, hlg, hsm, hcnt⟩ := hih
      simp only [List.reverse_nil, List.nil_append] at hflat hcnt
      have hnot_lt_w : decide (winRank w < B) = false := decide_eq_false (by omega)
      cases acc with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, List.reverse_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.flatten_cons, List.singleton_append, hflat, List.mem_cons, List.countP_cons, true_and]
        refine ⟨fun b hb => hb.elim (fun h => h ▸ List.cons_ne_nil _ _) (hne b),
          fun b hb hl => hb.elim (fun h => ⟨w, h ▸ rfl, hlarge⟩) (fun h => hlg b h hl),
          fun b hb hs => hb.elim (fun h => by rw [h] at hs; simp at hs) (fun h => hsm b h hs), ?_⟩
        rw [hnot_lt_w]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := hasBothSides_mono sideOf (ls₁ := ws) (ls₂ := w :: ws) (fun _ h => List.mem_cons_of_mem _ h)
        omega
      | cons a tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.flatten_cons, hflat, List.reverse_cons, List.append_assoc,
          List.mem_cons, List.countP_cons, true_and]
        refine ⟨fun b hb => by
            rcases hb with rfl | rfl | hb'
            · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            · exact List.cons_ne_nil _ _
            · exact hne b hb',
          fun b hb hl => by
            rcases hb with rfl | rfl | hb'
            · simp at hl
            · exact ⟨w, rfl, hlarge⟩
            · exact hlg b hb' hl,
          fun b hb hs => by
            rcases hb with rfl | rfl | hb'
            · dsimp only
              have hrev : ((tl.reverse ++ [a]).map winRank).sum = accRank := by
                rw [← List.reverse_cons, List.map_reverse, List.sum_reverse, ← hacc_rk]
              rw [hrev]
              exact ⟨hacc_lt2 (List.cons_ne_nil _ _), fun w₁ h1 w₂ h2 => by
                rw [← List.reverse_cons] at h1 h2
                exact (hacc_side w₁ (List.mem_reverse.mp h1)).trans (hacc_side w₂ (List.mem_reverse.mp h2)).symm⟩
            · simp at hs
            · exact hsm b hb' hs, ?_⟩
        rw [hnot_lt_w]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := hasBothSides_mono sideOf (ls₁ := ws) (ls₂ := tl.reverse ++ a :: w :: ws)
          (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        by_cases hsm_lt : ((tl.reverse ++ [a]).map winRank).sum < B
        · rw [decide_eq_true hsm_lt, ite_eq_left rfl]; omega
        · rw [decide_eq_false hsm_lt, ite_eq_right (by decide)]; omega
    · rw [ite_eq_right hlarge]
      push Not at hlarge
      by_cases hflush : (!acc.isEmpty && (sideOf w != accSide || decide (B ≤ accRank))) = true
      · -- Case 2: `w` is small (`winRank w < B`), `acc` is nonempty, AND either `sideOf w ≠ accSide` OR `B ≤ accRank`!
        rw [ite_eq_left hflush]
        have hacc_ne : acc ≠ [] := by
          intro h0; subst h0; simp at hflush
        have hpw_next : ([w].reverse ++ ws).Pairwise (· < ·) := by
          simp only [List.reverse_singleton, List.singleton_append]
          exact (List.pairwise_append.mp hpw).2.1
        have hih := ih [w] (winRank w) (sideOf w) (fun _ h => by simp at h; rw [h]; exact hlarge)
          (fun _ h => by simp at h; rw [h]) (by simp) (fun _ => by omega) hpw_next
        obtain ⟨hflat, hne, hlg, hsm, hcnt⟩ := hih
        simp only [List.reverse_singleton, List.singleton_append] at hflat hcnt
        simp only [List.map_cons, List.flatten_cons, hflat, List.mem_cons, List.countP_cons, true_and]
        refine ⟨fun b hb => hb.elim (fun h => h ▸ List.reverse_ne_nil_iff.mpr hacc_ne) (hne b),
          fun b hb hl => hb.elim (fun h => by rw [h] at hl; simp at hl) (fun h => hlg b h hl),
          fun b hb hs => hb.elim (fun h => by
            rw [h, List.map_reverse, List.sum_reverse, ← hacc_rk]
            exact ⟨hacc_lt2 hacc_ne, fun w₁ h1 w₂ h2 =>
              (hacc_side w₁ (List.mem_reverse.mp h1)).trans (hacc_side w₂ (List.mem_reverse.mp h2)).symm⟩)
            (fun h => hsm b h hs), ?_⟩
        by_cases hgeB : B ≤ accRank
        · have hnot_lt : ¬((acc.reverse.map winRank).sum < B) := by
            rw [List.map_reverse, List.sum_reverse, ← hacc_rk]; omega
          simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hstep := hasBothSides_mono sideOf (ls₁ := w :: ws) (ls₂ := acc.reverse ++ w :: ws)
            (fun _ h => List.mem_append_right _ h)
          omega
        · have hdiff_side : sideOf w ≠ accSide := by
            have h1 := hflush
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
              Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1
            rcases h1.2 with h | h
            · exact h
            · exact absurd h hgeB
          obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil acc hacc_ne
          have ha_lt_w : a < w := (List.pairwise_append.mp hpw).2.2 a (List.mem_reverse.mpr ha_mem) w (List.mem_cons_self ..)
          have hacc_false : accSide = false := by
            cases h1 : accSide with
            | false => rfl
            | true =>
              have hw_true : sideOf w = true := hside_mono a w ha_lt_w (by rw [hacc_side a ha_mem, h1])
              exact absurd (hw_true.trans h1.symm) hdiff_side
          have hw_true : sideOf w = true := by
            cases hs : sideOf w with
            | true => rfl
            | false => exact absurd (hs.trans hacc_false.symm) hdiff_side
          have hall_true : ∀ u ∈ w :: ws, sideOf u = true := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hw_true
            · exact hside_mono w u ((List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 u hu') hw_true
          have hzero_hbs : hasBothSides sideOf (w :: ws) = 0 := by
            unfold hasBothSides
            have hnf : (w :: ws).any (fun u => sideOf u == false) = false := by
              rw [List.any_eq_false]; intro u hu; rw [hall_true u hu]; decide
            rw [hnf, Bool.and_false, ite_eq_right (by decide)]
          have hone_hbs : hasBothSides sideOf (acc.reverse ++ w :: ws) = 1 := by
            unfold hasBothSides
            have ht : (acc.reverse ++ w :: ws).any (fun u => sideOf u == true) = true :=
              List.any_eq_true.mpr ⟨w, List.mem_append_right _ (List.mem_cons_self ..), by simp [hw_true]⟩
            have hf : (acc.reverse ++ w :: ws).any (fun u => sideOf u == false) = true :=
              List.any_eq_true.mpr ⟨a, List.mem_append_left _ (List.mem_reverse.mpr ha_mem), by simp [hacc_side a ha_mem, hacc_false]⟩
            rw [ht, hf, Bool.and_self, ite_eq_left rfl]
          rw [hzero_hbs, add_zero] at hcnt
          rw [hone_hbs]
          by_cases hlt' : (acc.reverse.map winRank).sum < B
          · simp only [hlt', decide_true, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · -- Case 3: `w` is small AND we append `w` into `acc`!
        rw [ite_eq_right hflush]
        have hpw_next : ((w :: acc).reverse ++ ws).Pairwise (· < ·) := by
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hpw
        have hsame_side : ∀ u ∈ w :: acc, sideOf u = sideOf w := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · rfl
          · have hnot_diff : sideOf w = accSide := by
              by_contra hne'
              apply hflush
              cases acc with
              | nil => nomatch hu'
              | cons _ _ => simp [hne']
            rw [hacc_side u hu', hnot_diff]
        have hlt2_next : accRank + winRank w < 2 * B := by
          cases acc with
          | nil => rw [hacc_rk]; simp; omega
          | cons a tl =>
            have hltB : accRank < B := by
              by_contra hge; push Not at hge
              apply hflush; simp [hge]
            omega
        have hih := ih (w :: acc) (accRank + winRank w) (sideOf w)
          (fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hlarge) (hacc_lt u))
          hsame_side (by simp [hacc_rk]; omega) (fun _ => hlt2_next) hpw_next
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hih

/-- **Greedy band decomposition builder (`build_band_decomp`, Section 9.2)**:
given ANY `TwoClassExtraction` at `IsLargeBandDim q` and an optional prescribed break bin
`breakBin : Option ℕ`, constructs a complete `BandDecomp data` such that when `breakBin = some b0`,
no band mixes groups with `winIdx ≤ winIdx b0` and `winIdx > winIdx b0` (so all groups with
`bin ≤ b0` lie in bands whose total size is `≤ 4 * M^{W + 1} * M^{b0}`!)! -/
theorem build_band_decomp {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (breakBin : Option ℕ) :
    ∃ D : BandDecomp data,
      (∀ b0 : ℕ, breakBin = some b0 →
        ∀ (β : Fin D.numBands),
          (∃ i ∈ (D.bands β).groups, bandBin q (data.nPre i) ≤ b0) →
          ∀ i ∈ (D.bands β).groups, bandBin q (data.nPre i) ≤ b0 + bandW q) ∧
      (∀ β : Fin D.numBands, ∃ i ∈ (D.bands β).groups,
        (bandBin q (data.nPre i) : ℤ) < (D.bands β).winStart + (bandW q : ℤ)) := by
  classical
  have hW_big : 2400 ≤ bandW q := by
    have hL := bandL_ge_10_pow_100 hq
    have h1 : 2400 ≤ bandL q := le_trans (by norm_num) ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 4 ≤ 100)).trans hL)
    exact h1.trans ((pow_one (bandL q)).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
  have hW_pos : 1 ≤ bandW q := by omega
  have hB_pos : 1 ≤ bandB q := by
    have hL_pos : 0 < bandL q := lt_of_lt_of_le (Nat.pow_pos (by decide)) (bandL_ge_10_pow_100 hq)
    have hpow : ∀ k : ℕ, 1 ≤ (bandL q) ^ k := fun k => Nat.one_le_pow k (bandL q) hL_pos
    exact hpow 4000
  -- Step 1: Pick optimal window offset `off : Fin (bandW q)` via `exists_good_window_offset`!
  obtain ⟨off, hoff_bd⟩ := exists_good_window_offset hW_big (fun i => bandBin q (data.nPre i)) data.r
  -- Step 2: Partition `Fin data.m` into non-empty windows ordered by `winIdx = bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i))`!
  let wOf : Fin data.m → ℕ := fun i => bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i))
  let activeWins : Finset ℕ := Finset.univ.image wOf
  let sortedWins : List ℕ := activeWins.sort (· ≤ ·)
  have hsorted_nodup : sortedWins.Nodup := activeWins.sort_nodup (· ≤ ·)
  have hsorted_mono : sortedWins.Pairwise (· < ·) := by
    have h1 := activeWins.pairwise_sort (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle' : sortedWins[i] ≤ sortedWins[j] := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne' : sortedWins[i] ≠ sortedWins[j] := by
        simpa using (List.nodup_iff_injective_getElem.mp hsorted_nodup).ne
          (show (⟨i, hi⟩ : Fin sortedWins.length) ≠ ⟨j, hj⟩ from Fin.ne_of_val_ne (Nat.ne_of_lt hij))
      omega
  have hsorted_mem : ∀ w, w ∈ sortedWins ↔ w ∈ activeWins := fun w => activeWins.mem_sort (· ≤ ·)
  let winGrps (w : ℕ) : Finset (Fin data.m) := Finset.univ.filter fun i => wOf i = w
  let winRank (w : ℕ) : ℕ := ∑ i ∈ winGrps w, data.r i
  -- Step 3: Greedy band builder via `bandSplitAll`!
  let sideOf (w : ℕ) : Bool := match breakBin with
    | none => false
    | some b0 => decide (bandWinIdx (bandW q) off.1 b0 < w)
  have hside_mono : ∀ w₁ w₂, w₁ < w₂ → sideOf w₁ = true → sideOf w₂ = true := fun w₁ w₂ hlt h1 => by
    dsimp only [sideOf] at h1 ⊢
    cases hb : breakBin with
    | none => simp [hb] at h1
    | some b0 =>
      simp only [hb, decide_eq_true_eq] at h1 ⊢
      exact lt_trans h1 hlt
  have hinv := bandSplitAll_inv (bandB q) winRank sideOf hside_mono sortedWins [] 0 false
    (fun _ h => nomatch h) (fun _ h => nomatch h) rfl
    (fun h => (h rfl).elim) (by simpa using hsorted_mono)
  let rawBands := bandSplitAll (bandB q) winRank sideOf [] 0 false sortedWins
  obtain ⟨hflat, hne, hlg, hsm, hcnt⟩ := hinv
  change (rawBands.map Prod.snd).flatten = [] ++ sortedWins at hflat
  change ∀ b ∈ rawBands, b.2 ≠ [] at hne
  change ∀ b ∈ rawBands, b.1 = true → ∃ w, b.2 = [w] ∧ bandB q ≤ winRank w at hlg
  change ∀ b ∈ rawBands, b.1 = false → (b.2.map winRank).sum < 2 * bandB q ∧
    ∀ w₁ ∈ b.2, ∀ w₂ ∈ b.2, sideOf w₁ = sideOf w₂ at hsm
  change rawBands.countP (fun b => decide ((b.2.map winRank).sum < bandB q)) ≤
    rawBands.countP (fun b => b.1) + 2 + hasBothSides sideOf ([].reverse ++ sortedWins) at hcnt
  simp only [List.reverse_nil, List.nil_append] at hflat hcnt
  -- Helper: every `w ∈ b.2` for `b ∈ rawBands` belongs to `sortedWins`, hence `winGrps w` is nonempty!
  have hw_in_sorted : ∀ b ∈ rawBands, ∀ w ∈ b.2, w ∈ sortedWins := fun b hb w hw => by
    rw [← hflat, List.mem_flatten]
    exact ⟨b.2, List.mem_map.mpr ⟨b, hb, rfl⟩, hw⟩
  -- Build `BandDecomp data` from `rawBands`!
  let numBands : ℕ := rawBands.length
  have hband_ne_grps : ∀ β : Fin numBands, ((rawBands[β.1]).2.toFinset.biUnion winGrps).Nonempty := fun β => by
    have hb_mem : rawBands[β.1] ∈ rawBands := List.getElem_mem β.2
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (hne _ hb_mem)
    have hws := (hsorted_mem w).mp (hw_in_sorted _ hb_mem w hw)
    rcases Finset.mem_image.mp hws with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
  let wHead (β : Fin numBands) : ℕ :=
    (rawBands[β.1]).2.head (hne _ (List.getElem_mem β.2))
  let winStartOf (β : Fin numBands) : ℤ := bandWinStart (bandW q) off.1 (wHead β)
  -- Order property across bands from `hflat` + `hsorted_mono`:
  have hwin_order : ∀ (β₁ β₂ : Fin numBands), β₁.1 < β₂.1 →
      ∀ w₁ ∈ (rawBands[β₁.1]).2, ∀ w₂ ∈ (rawBands[β₂.1]).2, w₁ < w₂ := by
    intro β₁ β₂ hlt w₁ hw₁ w₂ hw₂
    -- Locate positions in `(rawBands.map Prod.snd).flatten = sortedWins`:
    have hpw_flat : (rawBands.map Prod.snd).flatten.Pairwise (· < ·) := hflat ▸ hsorted_mono
    have hpw_all := List.pairwise_flatten.mp hpw_flat
    have h12 := (List.pairwise_iff_getElem.mp hpw_all.2) β₁.1 β₂.1 (by simp [numBands])
      (by simp [numBands]) hlt
    simp only [List.getElem_map] at h12
    exact h12 w₁ hw₁ w₂ hw₂
  have hhead_le_all : ∀ (β : Fin numBands) (w : ℕ), w ∈ (rawBands[β.1]).2 → wHead β ≤ w := fun β w hw => by
    have hpw_flat : (rawBands.map Prod.snd).flatten.Pairwise (· < ·) := hflat ▸ hsorted_mono
    have hpw_b := (List.pairwise_flatten.mp hpw_flat).1 (rawBands[β.1]).2
      (List.mem_map.mpr ⟨rawBands[β.1], List.getElem_mem β.2, rfl⟩)
    cases hlist : (rawBands[β.1]).2 with
    | nil => exact absurd hlist (hne _ (List.getElem_mem β.2))
    | cons hd tl =>
      have hhd : wHead β = hd := by dsimp only [wHead]; simp [hlist]
      rw [hlist] at hw hpw_b
      rw [hhd]
      rcases List.mem_cons.mp hw with rfl | htl
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw_b).1 w htl).le
  let bands : Fin numBands → BandSpec data.m := fun β =>
    { winStart := winStartOf β
      nextStart := if h : β.1 + 1 < numBands then some (winStartOf ⟨β.1 + 1, h⟩) else none
      isLarge := (rawBands[β.1]).1
      groups := (rawBands[β.1]).2.toFinset.biUnion winGrps
      groups_nonempty := hband_ne_grps β }
  have hex_band : ∀ i : Fin data.m, ∃ β : Fin numBands, i ∈ (bands β).groups := fun i => by
    have hw_mem : wOf i ∈ (rawBands.map Prod.snd).flatten := by
      rw [hflat, hsorted_mem]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rcases List.mem_flatten.mp hw_mem with ⟨l, hl_map, hwl⟩
    rcases List.mem_map.mp hl_map with ⟨b, hb_mem, rfl⟩
    rcases List.mem_iff_getElem.mp hb_mem with ⟨idx, hidx, hb_eq⟩
    refine ⟨⟨idx, hidx⟩, Finset.mem_biUnion.mpr ⟨wOf i, List.mem_toFinset.mpr (by rw [hb_eq]; exact hwl),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  let bandOf : Fin data.m → Fin numBands := fun i => Classical.choose (hex_band i)
  have hmem_bandOf : ∀ i, i ∈ (bands (bandOf i)).groups := fun i => Classical.choose_spec (hex_band i)
  -- Rank sum of `(bands β).groups` equals `((rawBands[β.1]).2.map winRank).sum`!
  have hrank_eq : ∀ β : Fin numBands, ∑ i ∈ (bands β).groups, data.r i = ((rawBands[β.1]).2.map winRank).sum := fun β => by
    have hpw_flat : (rawBands.map Prod.snd).flatten.Pairwise (· < ·) := hflat ▸ hsorted_mono
    have hnodup_b : (rawBands[β.1]).2.Nodup :=
      ((List.pairwise_flatten.mp hpw_flat).1 (rawBands[β.1]).2
        (List.mem_map.mpr ⟨rawBands[β.1], List.getElem_mem β.2, rfl⟩)).imp (fun h => Nat.ne_of_lt h)
    dsimp only [bands]
    rw [Finset.sum_biUnion (fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    change ∑ w ∈ (rawBands[β.1]).2.toFinset, winRank w = _
    rw [List.sum_toFinset _ hnodup_b]
  -- Total rank `k ≤ 2 * q`:
  have hk_le : (data.k : ℝ) ≤ 2 * (q : ℝ) := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := by
      have := bandL_ge_10_pow_100 hq
      have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ) := by norm_num
      have h3 : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast this
      linarith only [h2, h3]
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hinv, hq_nn]
  -- Sum of all band ranks equals `data.k`:
  have hsum_all_ranks : ∑ β : Fin numBands, (∑ i ∈ (bands β).groups, data.r i) = data.k := by
    have hdisj : ∀ β₁ β₂ : Fin numBands, β₁ ≠ β₂ → Disjoint (bands β₁).groups (bands β₂).groups := fun β₁ β₂ hne => by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨w₁, hw₁, hi₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨w₂, hw₂, hi₂⟩
      have hw_eq : w₁ = w₂ := (Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2
      have hne_val : β₁.1 ≠ β₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact absurd hw_eq (Nat.ne_of_lt (hwin_order β₁ β₂ hlt w₁ (List.mem_toFinset.mp hw₁) w₂ (List.mem_toFinset.mp hw₂)))
      · exact absurd hw_eq.symm (Nat.ne_of_lt (hwin_order β₂ β₁ hgt w₂ (List.mem_toFinset.mp hw₂) w₁ (List.mem_toFinset.mp hw₁)))
    have hunion : Finset.univ.biUnion (fun β : Fin numBands => (bands β).groups) = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨bandOf i, hmem_bandOf i⟩
    rw [← Finset.sum_biUnion (fun β₁ _ β₂ _ hne => hdisj β₁ β₂ hne), hunion, data.k_eq]
  -- Count `numBands ≤ 16 * (1 + q / B)`:
  -- Let `nGe = #{β | B ≤ rank β}`, `nLt = #{β | rank β < B}`:
  -- `nGe * B ≤ data.k ≤ 2 q`, AND `nLt ≤ #large + 3 ≤ nGe + 3` ⇒ `numBands = nGe + nLt ≤ 2 nGe + 3 ≤ 4 q / B + 3 ≤ 16 (1 + q / B)`!
  have hnumBands_le : (numBands : ℝ) ≤ 16 * (1 + (q : ℝ) / (bandB q : ℝ)) := by
    let nGe : ℕ := rawBands.countP fun b => decide (bandB q ≤ (b.2.map winRank).sum)
    let nLt : ℕ := rawBands.countP fun b => decide ((b.2.map winRank).sum < bandB q)
    let nLg : ℕ := rawBands.countP fun b => b.1
    have hsplit_len : numBands = nGe + nLt := by
      have h1 : ∀ b ∈ rawBands, decide (bandB q ≤ (b.2.map winRank).sum) =
          decide (¬decide ((b.2.map winRank).sum < bandB q) = true) := fun b _ => by
        by_cases h : (b.2.map winRank).sum < bandB q
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      have hsum := List.length_eq_countP_add_countP (l := rawBands)
        (fun b : Bool × List ℕ => decide ((b.2.map winRank).sum < bandB q))
      have hge_eq : nGe = rawBands.countP (fun b => decide (¬decide ((b.2.map winRank).sum < bandB q) = true)) :=
        List.countP_congr fun b hb => by rw [h1 b hb]
      dsimp only [numBands, nLt]; omega
    have hLg_le_Ge : nLg ≤ nGe := by
      dsimp only [nLg, nGe]
      have h1 : ∀ b ∈ rawBands, b.1 = true → decide (bandB q ≤ (b.2.map winRank).sum) = true := fun b hb hl => by
        obtain ⟨w, hw, hge⟩ := hlg b hb hl
        rw [hw]; simp [hge]
      have haux : ∀ ls : List (Bool × List ℕ),
          (∀ b ∈ ls, b.1 = true → decide (bandB q ≤ (b.2.map winRank).sum) = true) →
          ls.countP (fun b => b.1) ≤ ls.countP (fun b => decide (bandB q ≤ (b.2.map winRank).sum)) := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons a tl ihtl =>
          intro hls
          simp only [List.countP_cons]
          have htl := ihtl (fun b hb hl => hls b (List.mem_cons_of_mem _ hb) hl)
          by_cases ha : a.1 = true
          · have ha2 := hls a (List.mem_cons_self ..) ha; simp [ha, ha2]; omega
          · simp [ha]; split_ifs <;> omega
      exact haux rawBands h1
    have hLt_le : nLt ≤ nLg + 3 := by
      dsimp only [nLt, nLg]
      have h1 := hasBothSides_le_one sideOf sortedWins
      omega
    have hGe_B : nGe * bandB q ≤ data.k := by
      have hlist_sum : (rawBands.map fun b => (b.2.map winRank).sum).sum = data.k := by
        rw [← hsum_all_ranks]
        simp_rw [hrank_eq]
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp [numBands]
      rw [← hlist_sum]
      have haux : ∀ ls : List (Bool × List ℕ),
          ls.countP (fun b => decide (bandB q ≤ (b.2.map winRank).sum)) * bandB q ≤
          (ls.map fun b => (b.2.map winRank).sum).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons]
          by_cases ha : bandB q ≤ (a.2.map winRank).sum
          · simp only [ha, decide_true, ↓reduceIte, add_mul, one_mul]; omega
          · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      exact haux rawBands
    have hB_posR : (0 : ℝ) < (bandB q : ℝ) := by exact_mod_cast hB_pos
    have hGe_r : (nGe : ℝ) ≤ 2 * ((q : ℝ) / (bandB q : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hB_posR]
      exact (show (nGe : ℝ) * (bandB q : ℝ) ≤ (data.k : ℝ) by exact_mod_cast hGe_B).trans hk_le
    have hnum_r : (numBands : ℝ) ≤ 2 * (nGe : ℝ) + 3 := by exact_mod_cast (show numBands ≤ 2 * nGe + 3 by omega)
    have hdiv_nn : 0 ≤ (q : ℝ) / (bandB q : ℝ) := div_nonneg (Nat.cast_nonneg _) hB_posR.le
    linarith only [hnum_r, hGe_r, hdiv_nn]
  -- Boundary-corridor rank bound `≤ 4800 * q / W` from `hoff_bd`:
  -- Every group `i` lies in the `± 1200` corridor of AT MOST ONE `e = winStartOf (β + 1)` (since consecutive `e`'s differ by `≥ W ≥ 2400`)
  -- AND every such `i` has `(bin i + W - off) % W < 1200 ∨ W - 1200 ≤ (bin i + W - off) % W`!
  have hbdry_le :
      (∑ β ∈ Finset.univ.filter (fun β : Fin numBands => (bands β).nextStart.isSome),
        ∑ i ∈ Finset.univ.filter (fun i : Fin data.m =>
          ∃ e, (bands β).nextStart = some e ∧ e - 1200 ≤ (bandBin q (data.nPre i) : ℤ) ∧
            (bandBin q (data.nPre i) : ℤ) < e + 1200), (data.r i : ℝ)) ≤
      4800 * (q : ℝ) / (bandW q : ℝ) := by
    let corrSet : Fin numBands → Finset (Fin data.m) := fun β =>
      Finset.univ.filter fun i : Fin data.m =>
        ∃ e, (bands β).nextStart = some e ∧ e - 1200 ≤ (bandBin q (data.nPre i) : ℤ) ∧
          (bandBin q (data.nPre i) : ℤ) < e + 1200
    let badAll : Finset (Fin data.m) := Finset.univ.filter fun i : Fin data.m =>
      (bandBin q (data.nPre i) + bandW q - off.1) % bandW q < 1200 ∨
      bandW q - 1200 ≤ (bandBin q (data.nPre i) + bandW q - off.1) % bandW q
    have hstep_e : ∀ (β₁ β₂ : Fin numBands) (e₁ e₂ : ℤ), β₁.1 < β₂.1 →
        (bands β₁).nextStart = some e₁ → (bands β₂).nextStart = some e₂ →
        e₁ + (bandW q : ℤ) ≤ e₂ := by
      intro β₁ β₂ e₁ e₂ hlt h1 h2
      dsimp only [bands] at h1 h2
      by_cases hb1 : β₁.1 + 1 < numBands
      · rw [dite_eq_left hb1] at h1
        by_cases hb2 : β₂.1 + 1 < numBands
        · rw [dite_eq_left hb2] at h2
          injection h1 with he1; injection h2 with he2; subst he1; subst he2
          dsimp only [winStartOf, bandWinStart]
          have hwh : wHead ⟨β₁.1 + 1, hb1⟩ < wHead ⟨β₂.1 + 1, hb2⟩ :=
            hwin_order ⟨β₁.1 + 1, hb1⟩ ⟨β₂.1 + 1, hb2⟩ (show β₁.1 + 1 < β₂.1 + 1 by omega)
              _ (List.head_mem _) _ (List.head_mem _)
          have hge1 : (wHead ⟨β₁.1 + 1, hb1⟩ : ℤ) + 1 ≤ (wHead ⟨β₂.1 + 1, hb2⟩ : ℤ) := by exact_mod_cast hwh
          have hW_nn : (0 : ℤ) ≤ (bandW q : ℤ) := by omega
          nlinarith only [hge1, hW_nn]
        · rw [dite_eq_right hb2] at h2; simp at h2
      · rw [dite_eq_right hb1] at h1; simp at h1
    have hdisj_c : ∀ β₁ ∈ Finset.univ.filter (fun β : Fin numBands => (bands β).nextStart.isSome),
        ∀ β₂ ∈ Finset.univ.filter (fun β : Fin numBands => (bands β).nextStart.isSome),
        β₁ ≠ β₂ → Disjoint (corrSet β₁) (corrSet β₂) := by
      intro β₁ _ β₂ _ hne
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨e₁, he₁, hlo₁, hhi₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨e₂, he₂, hlo₂, hhi₂⟩
      have hne_val : β₁.1 ≠ β₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hs := hstep_e β₁ β₂ e₁ e₂ hlt he₁ he₂; omega
      · have hs := hstep_e β₂ β₁ e₂ e₁ hgt he₂ he₁; omega
    have hsub_bad : ∀ β, corrSet β ⊆ badAll := by
      intro β i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨e, he, hlo, hhi⟩
      dsimp only [bands] at he
      by_cases hb : β.1 + 1 < numBands
      · rw [dite_eq_left hb] at he
        injection he with heEq; subst heEq
        dsimp only [winStartOf, bandWinStart] at hlo hhi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        let j := bandBin q (data.nPre i)
        let W := bandW q
        let k := wHead ⟨β.1 + 1, hb⟩
        have hlo' : (k : ℤ) * (W : ℤ) + (off.1 : ℤ) - (W : ℤ) - 1200 ≤ (j : ℤ) := hlo
        have hhi' : (j : ℤ) < (k : ℤ) * (W : ℤ) + (off.1 : ℤ) - (W : ℤ) + 1200 := hhi
        have hW_int : (2400 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW_big
        have hoff_lt : off.1 < W := off.2
        let r_j := (j + W - off.1) % W
        let q_j := (j + W - off.1) / W
        have hdiv : q_j * W + r_j = j + W - off.1 := by
          dsimp only [q_j, r_j]; rw [mul_comm]; exact Nat.div_add_mod _ _
        have hr_lt : r_j < W := Nat.mod_lt _ (by omega)
        have hdiff_eq : (q_j : ℤ) * (W : ℤ) + (r_j : ℤ) - (k : ℤ) * (W : ℤ) =
            (j : ℤ) - ((k : ℤ) * (W : ℤ) + (off.1 : ℤ) - (W : ℤ)) := by
          have hc : ((q_j * W + r_j : ℕ) : ℤ) = ((j + W - off.1 : ℕ) : ℤ) := by exact_mod_cast hdiv
          have hs : ((j + W - off.1 : ℕ) : ℤ) = (j : ℤ) + (W : ℤ) - (off.1 : ℤ) := by omega
          rw [Nat.cast_add, Nat.cast_mul] at hc; linarith only [hc, hs]
        change r_j < 1200 ∨ W - 1200 ≤ r_j
        by_cases hge : k ≤ q_j
        · left
          have hqk : (k : ℤ) * (W : ℤ) ≤ (q_j : ℤ) * (W : ℤ) := by
            have hk_le' : (k : ℤ) ≤ (q_j : ℤ) := by exact_mod_cast hge
            nlinarith only [hk_le', hW_int]
          have h1 : (r_j : ℤ) < 1200 := by linarith only [hdiff_eq, hhi', hqk]
          omega
        · right
          have hqk : (q_j : ℤ) + 1 ≤ (k : ℤ) := by omega
          have hmul : (q_j : ℤ) * (W : ℤ) + (W : ℤ) ≤ (k : ℤ) * (W : ℤ) := by nlinarith only [hqk, hW_int]
          have h1 : (W : ℤ) - 1200 ≤ (r_j : ℤ) := by linarith only [hdiff_eq, hlo', hmul]
          omega
      · rw [dite_eq_right hb] at he; simp at he
    have hsum_le_bad : ∑ β ∈ Finset.univ.filter (fun β : Fin numBands => (bands β).nextStart.isSome),
          ∑ i ∈ corrSet β, (data.r i : ℝ) ≤ ∑ i ∈ badAll, (data.r i : ℝ) := by
      rw [← Finset.sum_biUnion hdisj_c]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun β _ => hsub_bad β)
        (fun _ _ _ => Nat.cast_nonneg _)
    have hsum_r_eq : (∑ i : Fin data.m, (data.r i : ℝ)) = (data.k : ℝ) := by
      rw [← Nat.cast_sum, ← data.k_eq]
    have hW_posR : (0 : ℝ) < (bandW q : ℝ) := by exact_mod_cast hW_pos
    calc _ ≤ ∑ i ∈ badAll, (data.r i : ℝ) := hsum_le_bad
      _ ≤ (2400 : ℝ) * (∑ i : Fin data.m, (data.r i : ℝ)) / (bandW q : ℝ) := hoff_bd
      _ = (2400 : ℝ) * (data.k : ℝ) / (bandW q : ℝ) := by rw [hsum_r_eq]
      _ ≤ (2400 : ℝ) * (2 * (q : ℝ)) / (bandW q : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num)) hW_posR.le
      _ = 4800 * (q : ℝ) / (bandW q : ℝ) := by ring
  -- Package `BandDecomp data` and verify the `breakBin` property!
  let D : BandDecomp data := {
    numBands := numBands
    bands := bands
    bandOf := bandOf
    mem_bandOf := hmem_bandOf
    band_disj := fun β₁ β₂ hne => by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨w₁, hw₁, hi₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨w₂, hw₂, hi₂⟩
      have hw_eq : w₁ = w₂ := (Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2
      have hne_val : β₁.1 ≠ β₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact absurd hw_eq (Nat.ne_of_lt (hwin_order β₁ β₂ hlt w₁ (List.mem_toFinset.mp hw₁) w₂ (List.mem_toFinset.mp hw₂)))
      · exact absurd hw_eq.symm (Nat.ne_of_lt (hwin_order β₂ β₁ hgt w₂ (List.mem_toFinset.mp hw₂) w₁ (List.mem_toFinset.mp hw₁)))
    winStart_step := fun β hβ => by
      dsimp only [bands, winStartOf, bandWinStart]
      have hwh : wHead β < wHead ⟨β.1 + 1, hβ⟩ :=
        hwin_order β ⟨β.1 + 1, hβ⟩ (show β.1 < β.1 + 1 by omega) _ (List.head_mem _) _ (List.head_mem _)
      have hge1 : (wHead β : ℤ) + 1 ≤ (wHead ⟨β.1 + 1, hβ⟩ : ℤ) := by exact_mod_cast hwh
      have h1_le : (1 : ℤ) ≤ (wHead ⟨β.1 + 1, hβ⟩ : ℤ) := by omega
      have hW_nn : (0 : ℤ) ≤ (bandW q : ℤ) := by omega
      exact ⟨by nlinarith only [hge1, hW_nn], by nlinarith only [h1_le, hW_nn, show (0 : ℤ) ≤ (off.1 : ℤ) by omega]⟩
    nextStart_eq := fun _ => rfl
    bin_ge_start := fun β i hi => by
      rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hiw⟩
      have hwi : wOf i = w := (Finset.mem_filter.mp hiw).2
      have hle : wHead β ≤ w := hhead_le_all β w (List.mem_toFinset.mp hw)
      have h1 := (bandWinStart_bounds hW_pos off.2 (j := bandBin q (data.nPre i))).1
      rw [show bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i)) = w from hwi] at h1
      dsimp only [bands, winStartOf, bandWinStart] at h1 ⊢
      have hle_z : (wHead β : ℤ) ≤ (w : ℤ) := by exact_mod_cast hle
      have hW_nn : (0 : ℤ) ≤ (bandW q : ℤ) := by omega
      nlinarith only [h1, hle_z, hW_nn]
    bin_lt_next := fun β e he i hi => by
      dsimp only [bands] at he hi
      by_cases hb : β.1 + 1 < numBands
      · rw [dite_eq_left hb] at he
        injection he with heEq; subst heEq
        rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hiw⟩
        have hwi : wOf i = w := (Finset.mem_filter.mp hiw).2
        have hlt : w < wHead ⟨β.1 + 1, hb⟩ :=
          hwin_order β ⟨β.1 + 1, hb⟩ (show β.1 < β.1 + 1 by omega) w (List.mem_toFinset.mp hw) _ (List.head_mem _)
        have h1 := (bandWinStart_bounds hW_pos off.2 (j := bandBin q (data.nPre i))).2
        rw [show bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i)) = w from hwi] at h1
        dsimp only [winStartOf, bandWinStart] at h1 ⊢
        have hle_z : (w : ℤ) + 1 ≤ (wHead ⟨β.1 + 1, hb⟩ : ℤ) := by exact_mod_cast hlt
        have hW_nn : (0 : ℤ) ≤ (bandW q : ℤ) := by omega
        nlinarith only [h1, hle_z, hW_nn]
      · rw [dite_eq_right hb] at he; simp at he
    large_bin_lt := fun β hl i hi => by
      obtain ⟨w0, hw0, _⟩ := hlg (rawBands[β.1]) (List.getElem_mem β.2) hl
      rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hiw⟩
      have hwi : wOf i = w := (Finset.mem_filter.mp hiw).2
      have hweq : w = w0 := by rw [hw0] at hw; simpa using hw
      have hhd : wHead β = w0 := by dsimp only [wHead]; simp [hw0]
      have h1 := (bandWinStart_bounds hW_pos off.2 (j := bandBin q (data.nPre i))).2
      rw [show bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i)) = w0 from hwi.trans hweq] at h1
      dsimp only [bands, winStartOf]; rwa [hhd]
    rank_large := fun β hl => by
      rw [hrank_eq β]
      obtain ⟨w0, hw0, hge⟩ := hlg (rawBands[β.1]) (List.getElem_mem β.2) hl
      rw [hw0]; simpa using hge
    rank_small := fun β hs => by
      rw [hrank_eq β]; exact (hsm (rawBands[β.1]) (List.getElem_mem β.2) hs).1
    numBands_le := hnumBands_le
    boundaryRank_le := hbdry_le }
  refine ⟨D, ?_, ?_⟩
  · -- Verify prescribed break property!
    intro b0 hbrk β ⟨i0, hi0, hbi0⟩ i hi
    have hβ_lt : β.1 < rawBands.length := β.2
    let bCur : Bool × List ℕ := rawBands[β.1]
    have hbCur_mem : bCur ∈ rawBands := List.getElem_mem hβ_lt
    rcases Finset.mem_biUnion.mp hi0 with ⟨w0, hw0, hi0w⟩
    rcases Finset.mem_biUnion.mp hi with ⟨w, hw, hiw⟩
    have hw0_eq : wOf i0 = w0 := (Finset.mem_filter.mp hi0w).2
    have hw_eq : wOf i = w := (Finset.mem_filter.mp hiw).2
    have hw0_le : w0 ≤ bandWinIdx (bandW q) off.1 b0 := by
      rw [← hw0_eq]; dsimp only [wOf, bandWinIdx]
      exact Nat.div_le_div_right (by omega)
    have hw0_list : w0 ∈ bCur.2 := List.mem_toFinset.mp hw0
    have hw_list : w ∈ bCur.2 := List.mem_toFinset.mp hw
    have hw_le : w ≤ bandWinIdx (bandW q) off.1 b0 := by
      cases hbc : bCur.1
      · have hsame := (hsm bCur hbCur_mem hbc).2 w hw_list w0 hw0_list
        dsimp only [sideOf] at hsame; rw [hbrk] at hsame; dsimp only at hsame
        have hfalse : decide (bandWinIdx (bandW q) off.1 b0 < w0) = false := decide_eq_false (not_lt.mpr hw0_le)
        rw [hfalse] at hsame
        exact not_lt.mp (of_decide_eq_false hsame)
      · obtain ⟨w', hw', _⟩ := hlg bCur hbCur_mem hbc
        rw [hw'] at hw0_list hw_list
        simp only [List.mem_singleton] at hw0_list hw_list
        rw [hw_list, ← hw0_list]; exact hw0_le
    have h1 := (bandWinStart_bounds hW_pos off.2 (j := bandBin q (data.nPre i))).2
    have h2 := (bandWinStart_bounds hW_pos off.2 (j := b0)).1
    rw [show bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i)) = w from hw_eq] at h1
    dsimp only [bandWinStart] at h1 h2
    have hle_z : (w : ℤ) ≤ (bandWinIdx (bandW q) off.1 b0 : ℤ) := by exact_mod_cast hw_le
    have hW_nn : (0 : ℤ) ≤ (bandW q : ℤ) := by omega
    have hfinal : (bandBin q (data.nPre i) : ℤ) < (b0 : ℤ) + (bandW q : ℤ) := by nlinarith only [h1, h2, hle_z, hW_nn]
    omega
  · -- Verify every band's first window `wHead β` is nonempty (giving `bin i < winStart + W`)!
    intro β
    have hb_mem : rawBands[β.1] ∈ rawBands := List.getElem_mem β.2
    have hw_mem : wHead β ∈ (rawBands[β.1]).2 := List.head_mem _
    have hws := (hsorted_mem (wHead β)).mp (hw_in_sorted _ hb_mem (wHead β) hw_mem)
    rcases Finset.mem_image.mp hws with ⟨i, _, hi⟩
    refine ⟨i, Finset.mem_biUnion.mpr ⟨wHead β, List.mem_toFinset.mpr hw_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, ?_⟩
    have h1 := (bandWinStart_bounds hW_pos off.2 (j := bandBin q (data.nPre i))).2
    rwa [show bandWinIdx (bandW q) off.1 (bandBin q (data.nPre i)) = wHead β from hi] at h1

/-! ### Part 3: Two-List Split (`eq:implement`) and Action-Modified Profiles (`eq:slopes`, Section 10.1) -/

/-- **Balanced 2-way rounding of bounded rows (`round_half_rows`, Section 10.1)**:
applies `endpoint_round` (`Profiles.lean`) at `x = 1/2` to obtain a subset `S ⊆ Fin n` such that
BOTH `S` and `Sᶜ = Finset.univ \ S` deviate from half the total of every row `p : ℕ+` by at most
`100 * (p.1 : ℝ) ^ 10`! -/
lemma round_half_rows {n : ℕ} (v : ℕ+ → Fin n → ℝ) (hv : ∀ p j, |v p j| ≤ 1) :
    ∃ S : Finset (Fin n),
      ∀ p : ℕ+,
        |∑ j ∈ S, v p j - (1 / 2 : ℝ) * ∑ j : Fin n, v p j| ≤ 100 * (p.1 : ℝ) ^ (10 : ℕ) ∧
        |∑ j ∈ Finset.univ \ S, v p j - (1 / 2 : ℝ) * ∑ j : Fin n, v p j| ≤ 100 * (p.1 : ℝ) ^ (10 : ℕ) := by
  classical
  let z0 : ℕ+ → Fin n → ℝ := fun _ _ => 0
  have hz0 : ∀ l j, |z0 l j| ≤ 1 := fun _ _ => by simp [z0]
  obtain ⟨x', hx01, _, hG⟩ := endpoint_round hv hz0 (fun _ => (1 / 2 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩)
  let S : Finset (Fin n) := Finset.univ.filter fun j => x' j = 1
  refine ⟨S, fun p => ?_⟩
  have hsum_eq : ∑ j ∈ S, v p j - (1 / 2 : ℝ) * ∑ j : Fin n, v p j =
      ∑ j : Fin n, (x' j - (1 / 2 : ℝ)) * v p j := by
    have hS_ind : ∑ j ∈ S, v p j = ∑ j : Fin n, x' j * v p j := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
        have hne : x' j ≠ 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : x' j = 0 := (hx01 j).resolve_right hne
        rw [h0, zero_mul]]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2, one_mul]
    rw [hS_ind, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcomp_eq : ∑ j ∈ Finset.univ \ S, v p j - (1 / 2 : ℝ) * ∑ j : Fin n, v p j =
      -(∑ j ∈ S, v p j - (1 / 2 : ℝ) * ∑ j : Fin n, v p j) := by
    have htot : ∑ j ∈ Finset.univ \ S, v p j + ∑ j ∈ S, v p j = ∑ j : Fin n, v p j :=
      Finset.sum_sdiff (Finset.subset_univ S)
    linarith only [htot]
  -- Extract coordinate `α = (p, [])` from `hG : GInvNormLe (∑ j, (x' j - 1/2) • colVec ...) 1`!
  let α : PWord := (p, [])
  have hLα : pwordL α = p.1 := by simp [α, pwordL]
  have hGα : pwordG α = 100 * ((p.1 : ℝ) ^ (2 : ℕ))⁻¹ := by simp [pwordG, hLα, div_eq_mul_inv]
  have hGα_pos : 0 < pwordG α := pwordG_pos α
  have hsq : ((pwordG α)⁻¹ * (∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α) ^ 2 ≤ 1 ^ 2 :=
    (hG.2.1.le_tsum α (fun _ _ => sq_nonneg _)).trans hG.2.2
  have habs1 : |(pwordG α)⁻¹ * (∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α| ≤ 1 := by
    have h1 : |(pwordG α)⁻¹ * (∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α| ^ 2 ≤ 1 ^ 2 := by
      simpa [sq_abs] using hsq
    nlinarith only [h1, abs_nonneg ((pwordG α)⁻¹ * (∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α)]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hGα_pos)] at habs1
  have habs_y : |(∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α| ≤ pwordG α := by
    have hm := mul_le_mul_of_nonneg_left habs1 hGα_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hGα_pos.ne', one_mul, mul_one] at hm
  have hy_eval : (∑ j : Fin n, (x' j - (1 / 2 : ℝ)) • colVec v z0 hv hz0 j) α =
      ((p.1 : ℝ) ^ (12 : ℕ))⁻¹ * ∑ j : Fin n, (x' j - (1 / 2 : ℝ)) * v p j := by
    have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → ProfH), (∑ j ∈ s, f j) α = ∑ j ∈ s, f j α := fun s f => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (f a α + ·) ih
    rw [hsum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (x' j - (1 / 2 : ℝ)) * colVecCoeff v z0 j (p, []) = _
    simp only [colVecCoeff, List.map_nil, List.prod_nil, mul_one, show pwordL (p, []) = p.1 from hLα]; ring
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2
  rw [hy_eval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((p.1 : ℝ) ^ (12 : ℕ))⁻¹)] at habs_y
  have hbd : |∑ j : Fin n, (x' j - (1 / 2 : ℝ)) * v p j| ≤ 100 * (p.1 : ℝ) ^ (10 : ℕ) := by
    have hm := mul_le_mul_of_nonneg_left habs_y (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ (12 : ℕ))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hGα] at hm
    have hrew : (p.1 : ℝ) ^ (12 : ℕ) * (100 * ((p.1 : ℝ) ^ (2 : ℕ))⁻¹) = 100 * (p.1 : ℝ) ^ (10 : ℕ) := by
      field_simp [hp_pos.ne']
    linarith only [hm, hrew]
  rw [hcomp_eq, abs_neg, hsum_eq]
  exact ⟨hbd, hbd⟩

/-- **Neumann-series matrix invertibility (`neumann_matrix_inv`, Section 10.2)**:
for ANY `A : Matrix (Fin r) (Fin r) ℝ` with `∀ u, l2Norm ((A - 1).mulVec u) ≤ θ * l2Norm u`
(`0 ≤ θ ≤ 1 / 2`), `A` is invertible (`A * A⁻¹ = 1`, `A⁻¹ * A = 1`) and satisfies
`l2Norm (A⁻¹.mulVec u) ≤ 2 * l2Norm u` and `l2Norm ((A⁻¹ - 1).mulVec u) ≤ 2 * θ * l2Norm u`! -/
lemma neumann_matrix_inv {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (hA : ∀ u : Fin r → ℝ, l2Norm ((A - 1).mulVec u) ≤ θ * l2Norm u) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧
    (∀ u : Fin r → ℝ, l2Norm (A⁻¹.mulVec u) ≤ 2 * l2Norm u) ∧
    (∀ u : Fin r → ℝ, l2Norm ((A⁻¹ - 1).mulVec u) ≤ 2 * θ * l2Norm u) := by
  have hl2_tri : ∀ w₁ w₂ : Fin r → ℝ, l2Norm (w₁ + w₂) ≤ l2Norm w₁ + l2Norm w₂ := fun w₁ w₂ => by
    have hsq : l2NormSq (w₁ + w₂) ≤ (l2Norm w₁ + l2Norm w₂) ^ 2 := by
      have hexp : l2NormSq (w₁ + w₂) = l2NormSq w₁ + 2 * dotProd w₁ w₂ + l2NormSq w₂ := by
        unfold l2NormSq dotProd; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
      have hcs := (abs_le.mp (abs_dotProd_le_l2 w₁ w₂)).2
      nlinarith only [hexp, hcs, l2Norm_sq w₁, l2Norm_sq w₂]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)))
  have hlower : ∀ u : Fin r → ℝ, (1 / 2 : ℝ) * l2Norm u ≤ l2Norm (A.mulVec u) := fun u => by
    have hsplit : u = A.mulVec u + (-((A - 1).mulVec u)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hneg : l2Norm (-((A - 1).mulVec u)) = l2Norm ((A - 1).mulVec u) := by
      unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun a _ => by simp
    have h1 : l2Norm u ≤ l2Norm (A.mulVec u) + l2Norm (-((A - 1).mulVec u)) := by
      conv_lhs => rw [hsplit]
      exact hl2_tri (A.mulVec u) (-((A - 1).mulVec u))
    rw [hneg] at h1
    have h2 := (hA u).trans (mul_le_mul_of_nonneg_right hθ (l2Norm_nonneg u))
    linarith only [h1, h2]
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hAu : A.mulVec u = 0 := hu
    have hle := hlower u
    rw [hAu, show l2Norm (0 : Fin r → ℝ) = 0 by simp [l2Norm, l2NormSq]] at hle
    have hl2_0 : l2Norm u = 0 := le_antisymm (by linarith only [hle]) (l2Norm_nonneg u)
    have hsq0 : l2NormSq u = 0 := by rw [← l2Norm_sq u, hl2_0]; norm_num
    ext a
    have ha : (u a) ^ 2 ≤ 0 := by
      rw [← hsq0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _))
  have hbij : Function.Bijective (Matrix.toLin' A) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hunit : IsUnit A.det := by
    have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hu_ne (hinj (by simpa [Matrix.toLin'_apply] using hu_mul))
  have hmulR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hinv_op : ∀ v : Fin r → ℝ, l2Norm (A⁻¹.mulVec v) ≤ 2 * l2Norm v := fun v => by
    have h1 := hlower (A⁻¹.mulVec v)
    rw [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec] at h1
    linarith only [h1]
  have hdiff_op : ∀ v : Fin r → ℝ, l2Norm ((A⁻¹ - 1).mulVec v) ≤ 2 * θ * l2Norm v := fun v => by
    have hid : A⁻¹ - 1 = -((A - 1) * A⁻¹) := by
      rw [Matrix.sub_mul, Matrix.one_mul, hmulR]; abel
    rw [hid, Matrix.neg_mulVec, show l2Norm (-(((A - 1) * A⁻¹).mulVec v)) = l2Norm (((A - 1) * A⁻¹).mulVec v) by
      unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun a _ => by simp,
      ← Matrix.mulVec_mulVec]
    calc l2Norm ((A - 1).mulVec (A⁻¹.mulVec v)) ≤ θ * l2Norm (A⁻¹.mulVec v) := hA _
      _ ≤ θ * (2 * l2Norm v) := mul_le_mul_of_nonneg_left (hinv_op v) hθ0
      _ = 2 * θ * l2Norm v := by ring
  exact ⟨hmulR, hmulL, hinv_op, hdiff_op⟩

private lemma fin2_cases (ℓ : Fin 2) : ℓ = 0 ∨ ℓ = 1 := by
  rcases ℓ with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Two-list split of a large band (`large_band_two_list_split`, Section 10.1, `eq:implement`)**:
for a large band `β` starting at `a` (with `hasPrev = true` iff there is a preceding band boundary at `a`,
so `0 ≤ a`), splits every group `i ∈ bands β` with `bin ≥ a + 1200` into two balanced parts (`part1`, `part2`)
using `round_half_rows`, and puts unsplit groups into list 1.
Defines `R' 0` (list 1: `2 R_i` on `part1`, `R_i` on unsplit) and `R' 1` (list 2: `2 R_i` on `part2`, only
when `hasPrev = true`), proving `eq:implement`:
1. Each split group part has cardinality in `[nPre i / 4, 2 * nPre i]`.
2. For each list `ℓ : Fin 2`, on the blocks `avail ℓ` present in list `ℓ`:
   `l2Norm ((Z * R'_ℓ - I'_ℓ).mulVec u) + l2Norm ((E^0 * R'_ℓ).mulVec u) ≤ M^{-1100} * l2Norm u`!
3. For each group `i` in list `ℓ`, `∑ j ∈ list_ℓ, |∑ a, R'_ℓ j a * u a| ≤ 2 * l2Norm u` (`‖R'_i u‖_1 ≤ 2 |u|_2`)! -/
theorem large_band_two_list_split {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (hasPrev : Bool) (hprev_nonneg : hasPrev = true → 0 ≤ (D.bands β).winStart) :
    let a : ℤ := (D.bands β).winStart
    let isSplitGrp : Fin data.m → Bool := fun i =>
      hasPrev && decide (i ∈ (D.bands β).groups ∧ a + 1200 ≤ (bandBin q (data.nPre i) : ℤ))
    let E0 : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ (inList : Fin 2 → Finset (Fin n)),
      -- Exact partition of the columns in band `β` across lists `0` and `1`:
      Disjoint (inList 0) (inList 1) ∧
      inList 0 ∪ inList 1 = Finset.univ.filter (fun j : Fin n => data.groupOf j ∈ (D.bands β).groups) ∧
      (hasPrev = false → inList 1 = ∅) ∧
      (∀ j ∈ inList 1, isSplitGrp (data.groupOf j) = true) ∧
      -- Size bounds for every group `i` in each list:
      (∀ i ∈ (D.bands β).groups,
        (isSplitGrp i = true →
          ∀ ℓ : Fin 2, (data.nPre i : ℝ) / 8 ≤ ((inList ℓ).filter fun j => data.groupOf j = i).card ∧
            (((inList ℓ).filter fun j => data.groupOf j = i).card : ℝ) ≤ 2 * (data.nPre i : ℝ)) ∧
        (isSplitGrp i = false →
          (inList 0).filter (fun j => data.groupOf j = i) = Finset.univ.filter (fun j => data.groupOf j = i))) ∧
      -- Scaled inverse maps `R' ℓ`:
      let R' : Fin 2 → Matrix (Fin n) (Fin data.k) ℝ := fun ℓ =>
        Matrix.of fun j b =>
          if j ∈ inList ℓ then
            (if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1) * data.R j b
          else 0
      -- `eq:implement` on every available block of list `ℓ`!
      (∀ (ℓ : Fin 2) (u : Fin data.k → ℝ),
        (∀ b : Fin data.k, ¬(data.blockOf b ∈ (D.bands β).groups ∧ (ℓ = 0 ∨ isSplitGrp (data.blockOf b) = true)) → u b = 0) →
        l2Norm (fun b : Fin data.k => (∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' ℓ j b' * u b')) - u b) +
        l2Norm (fun c : Fin q => ∑ j ∈ inList ℓ, E0 c j * (∑ b' : Fin data.k, R' ℓ j b' * u b')) ≤
          (bandM q) ^ (-1100 : ℝ) * l2Norm u) ∧
      -- `‖R'_i u‖_1 ≤ 2 * |u|_2` for every group `i` and list `ℓ`:
      (∀ (ℓ : Fin 2) (i : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ i → u b = 0) →
        ∑ j ∈ inList ℓ, |∑ b : Fin data.k, R' ℓ j b * u b| ≤ 2 * l2Norm u) := by
  classical
  intro a isSplitGrp E0
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    have hL := bandL_ge_10_pow_100 hq
    unfold bandM
    have h1 : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ) := by positivity
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := by
      have := bandL_ge_10_pow_100 hq
      exact (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast this)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    have : (data.k : ℝ) ≤ 2 * (q : ℝ) := by nlinarith only [h1, hinv, hq_pos]
    exact_mod_cast this
  -- For EVERY split group `i` (`isSplitGrp i = true`), apply `round_half_rows` on its columns!
  have hsplit_grp : ∀ i : Fin data.m, isSplitGrp i = true →
      ∃ S_i : Finset (Fin n),
        S_i ⊆ Finset.univ.filter (fun j : Fin n => data.groupOf j = i) ∧
        (data.nPre i : ℝ) / 8 ≤ (S_i.card : ℝ) ∧ (S_i.card : ℝ) ≤ 2 * (data.nPre i : ℝ) ∧
        (data.nPre i : ℝ) / 8 ≤ (((Finset.univ.filter fun j : Fin n => data.groupOf j = i) \ S_i).card : ℝ) ∧
        (((Finset.univ.filter fun j : Fin n => data.groupOf j = i) \ S_i).card : ℝ) ≤ 2 * (data.nPre i : ℝ) ∧
        (∀ (b : Fin data.k) (b' : Fin data.k), data.blockOf b' = i →
          |∑ j ∈ S_i, data.Z b j * (2 * data.R j b') - (if b = b' then (1 : ℝ) else 0)| ≤
            (bandM q) ^ (-1150 : ℝ) ∧
          |∑ j ∈ (Finset.univ.filter fun j : Fin n => data.groupOf j = i) \ S_i, data.Z b j * (2 * data.R j b') - (if b = b' then (1 : ℝ) else 0)| ≤
            (bandM q) ^ (-1150 : ℝ)) ∧
        (∀ (c : Fin q) (b' : Fin data.k), data.blockOf b' = i →
          |∑ j ∈ S_i, E0 c j * (2 * data.R j b')| ≤ (bandM q) ^ (-1150 : ℝ) ∧
          |∑ j ∈ (Finset.univ.filter fun j : Fin n => data.groupOf j = i) \ S_i, E0 c j * (2 * data.R j b')| ≤
            (bandM q) ^ (-1150 : ℝ)) := by
    intro i his
    have hprev_t : hasPrev = true := by dsimp only [isSplitGrp] at his; simp at his; exact his.1
    have hbin_ge : 1200 ≤ bandBin q (data.nPre i) := by
      dsimp only [isSplitGrp] at his; simp at his
      have ha0 := hprev_nonneg hprev_t; omega
    have hni_ge : (bandM q) ^ (1200 : ℝ) ≤ (data.nPre i : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by exact_mod_cast hbin_ge)).trans (bandBin_bounds hq (data.nPre_pos i)).1
    have hni_pos : (0 : ℝ) < (data.nPre i : ℝ) := by exact_mod_cast data.nPre_pos i
    -- Enumerate columns of group `i` and block `i` coordinates!
    let Gi : Finset (Fin n) := Finset.univ.filter fun j => data.groupOf j = i
    let eG : Fin Gi.card ↪ Fin n := (Gi.orderEmbOfFin rfl).toEmbedding
    let Bi : Finset (Fin data.k) := Finset.univ.filter fun b => data.blockOf b = i
    let eB : Fin Bi.card ↪ Fin data.k := (Bi.orderEmbOfFin rfl).toEmbedding
    have hBi_le : Bi.card ≤ data.k := (Finset.card_filter_le _ _).trans_eq (by simp)
    -- Normalization factors: `ρ_i = 4 √q P / n_i`, `Z_scale = 4 T √q`!
    let ρ_i : ℝ := 4 * Real.sqrt (q : ℝ) * bandP q / (data.nPre i : ℝ)
    have hρ_pos : 0 < ρ_i := by dsimp only [ρ_i, bandP]; positivity
    let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
    have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
    have hR_entry : ∀ (u : Fin Gi.card) (b' : Fin Bi.card), |data.R (eG u) (eB b')| ≤ ρ_i := fun u b' => by
      let ebVec : Fin data.k → ℝ := Pi.single (eB b') (1 : ℝ)
      have h1 := data.R_linf i ebVec (fun b hb => by
        have hne : b ≠ eB b' := fun h => hb (h ▸ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Bi rfl b')).2)
        dsimp only [ebVec]; simp [hne]) (eG u)
      have hsum : ∑ b : Fin data.k, data.R (eG u) b * ebVec b = data.R (eG u) (eB b') := by
        dsimp only [ebVec]; simp [Pi.single_apply]
      have hn1 : l2Norm ebVec = 1 := by dsimp only [ebVec]; unfold l2Norm l2NormSq; simp [Pi.single_apply]
      rw [hsum, hn1, mul_one] at h1
      refine h1.trans ?_
      dsimp only [ρ_i]
      have hrew : 4 * Real.sqrt (q : ℝ) * bandP q / (data.nPre i : ℝ) =
          2 * (2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre i : ℝ)) := by ring
      rw [hrew]
      linarith only [show (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ) * bandP q / (data.nPre i : ℝ) by dsimp only [bandP]; positivity]
    have hZ_entry : ∀ (u : Fin Gi.card) (b : Fin data.k), |data.Z b (eG u)| ≤ Zsc := fun u b => by
      have h1 := data.Z_full_norm (eG u)
      have hsq : (data.Z b (eG u)) ^ 2 ≤ Zsc ^ 2 := by
        have hle := Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' (eG u)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        exact hle.trans (h1.trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
    have hE0_entry : ∀ (u : Fin Gi.card) (c : Fin q), |E0 c (eG u)| ≤ 1 := fun u c => by
      have hε0 : 0 < bandEps q := (eq_ranktree_preconds hq).1
      have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
      dsimp only [E0, Matrix.of_apply]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      have hsq : (data.E c (eG u)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 := by
        have hle := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' (eG u)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        exact hle.trans ((data.E_norm (eG u)).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hden_pos.le] at hrt
    -- Pack the `1 + data.k * Bi.card + q * Bi.card` rows into `vRow : ℕ+ → Fin Gi.card → ℝ`:
    -- Index `1`: count `1`
    -- Indices `2 .. 1 + data.k * Bi.card`: `(Z b / Zsc) * (R b' / ρ_i)`
    -- Indices `2 + data.k * Bi.card .. 1 + (data.k + q) * Bi.card`: `E0 c * (R b' / ρ_i)`
    let N_Z : ℕ := data.k * Bi.card
    let N_E : ℕ := q * Bi.card
    let vRow : ℕ+ → Fin Gi.card → ℝ := fun p u =>
      if p.1 = 1 then 1
      else if h1 : p.1 - 2 < N_Z then
        let idx := p.1 - 2
        have hBpos : 0 < Bi.card := Nat.pos_of_ne_zero fun h0 => by dsimp only [N_Z] at h1; rw [h0, mul_zero] at h1; omega
        (data.Z ⟨idx / Bi.card, (Nat.div_lt_iff_lt_mul hBpos).mpr (by dsimp only [N_Z] at h1; omega)⟩ (eG u) / Zsc) *
        (data.R (eG u) (eB ⟨idx % Bi.card, Nat.mod_lt _ hBpos⟩) / ρ_i)
      else if h2 : p.1 - 2 - N_Z < N_E then
        let idx := p.1 - 2 - N_Z
        have hBpos : 0 < Bi.card := Nat.pos_of_ne_zero fun h0 => by dsimp only [N_E] at h2; rw [h0, mul_zero] at h2; omega
        E0 ⟨idx / Bi.card, (Nat.div_lt_iff_lt_mul hBpos).mpr (by dsimp only [N_E] at h2; omega)⟩ (eG u) *
        (data.R (eG u) (eB ⟨idx % Bi.card, Nat.mod_lt _ hBpos⟩) / ρ_i)
      else 0
    have hvRow_le : ∀ p u, |vRow p u| ≤ 1 := fun p u => by
      dsimp only [vRow]
      split_ifs with h0 h1 h2
      · norm_num
      · rw [abs_mul, abs_div, abs_div, abs_of_pos hZsc_pos, abs_of_pos hρ_pos]
        exact (mul_le_mul ((div_le_one hZsc_pos).mpr (hZ_entry u _)) ((div_le_one hρ_pos).mpr (hR_entry u _))
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      · rw [abs_mul, abs_div, abs_of_pos hρ_pos]
        exact (mul_le_mul (hE0_entry u _) ((div_le_one hρ_pos).mpr (hR_entry u _))
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      · norm_num
    obtain ⟨S_u, hS_rows⟩ := round_half_rows vRow hvRow_le
    let S_i : Finset (Fin n) := S_u.image eG
    have hSi_sub : S_i ⊆ Gi := fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      exact Finset.orderEmbOfFin_mem Gi rfl u
    have hsum_Si : ∀ f : Fin n → ℝ, ∑ j ∈ S_i, f j = ∑ u ∈ S_u, f (eG u) := fun f =>
      Finset.sum_image fun _ _ _ _ h => eG.injective h
    have hsum_Gi : ∀ f : Fin n → ℝ, ∑ j ∈ Gi, f j = ∑ u : Fin Gi.card, f (eG u) := fun f =>
      (Finset.sum_bij (fun (u : Fin Gi.card) _ => eG u)
        (fun u _ => Finset.orderEmbOfFin_mem Gi rfl u)
        (fun _ _ _ _ h => eG.injective h)
        (fun j hj => ⟨(Gi.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
          change ((Gi.orderIsoOfFin rfl) ((Gi.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
          rw [OrderIso.apply_symm_apply]⟩)
        (fun _ _ => rfl)).symm
    have hsum_comp : ∀ f : Fin n → ℝ, ∑ j ∈ Gi \ S_i, f j = ∑ u ∈ Finset.univ \ S_u, f (eG u) := fun f => by
      have h1 := Finset.sum_sdiff hSi_sub (f := f)
      have h2 := Finset.sum_sdiff (Finset.subset_univ S_u) (f := fun u => f (eG u))
      rw [hsum_Si, hsum_Gi] at h1; linarith only [h1, h2]
    -- Check cardinalities `Gi.card ∈ [n_i / 2, 2 n_i]` and `|S_i.card - Gi.card / 2| ≤ 100`!
    have hcnt1 := hS_rows 1
    have hv1 : ∀ u, vRow 1 u = 1 := fun u => by
      change (if (1 : ℕ+).1 = 1 then (1 : ℝ) else _) = 1
      exact ite_eq_left rfl
    simp_rw [hv1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hcnt1
    have h1coe : ((1 : ℕ+).1 : ℝ) = 1 := by exact Nat.cast_one
    rw [h1coe, one_pow, mul_one] at hcnt1
    have hSi_card : S_i.card = S_u.card := Finset.card_image_of_injective _ eG.injective
    have hcomp_card : (Gi \ S_i).card = (Finset.univ \ S_u).card := by
      rw [Finset.card_sdiff_of_subset hSi_sub, Finset.card_sdiff_of_subset (Finset.subset_univ S_u), hSi_card, Finset.card_univ, Fintype.card_fin]
    have hGi_bds : (data.nPre i : ℝ) / 2 ≤ (Gi.card : ℝ) ∧ (Gi.card : ℝ) ≤ 2 * (data.nPre i : ℝ) := by
      have h := data.nPre_card_bounds i; rwa [data.grpCard_eq i] at h
    have h100_le : (100 : ℝ) ≤ (data.nPre i : ℝ) / 8 := by
      have hM100 : (800 : ℝ) ≤ (bandM q) ^ (1200 : ℝ) := by
        have hM10 : (100 : ℝ) ≤ bandM q := by
          have hL := bandL_ge_10_pow_100 hq
          unfold bandM
          have h1 : (10 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := by
            have : (10 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast hL)
            exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [this]) (by norm_num)))
          exact (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
        calc (800 : ℝ) ≤ (100 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (bandM q) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hM10 2
          _ = (bandM q) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (bandM q) ^ (1200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      linarith only [hM100, hni_ge]
    -- Max row index `p_max ≤ 1 + 6 q^2 ≤ 7 q^2`, so `2 * Zsc * ρ_i * 100 * p_max^10 ≤ M^{-1150}`!
    have herr_tiny : 2 * Zsc * ρ_i * (100 * ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ)) ≤ (bandM q) ^ (-1150 : ℝ) := by
      have hN_le : ((1 + N_Z + N_E : ℕ) : ℝ) ≤ 7 * (q : ℝ) ^ (2 : ℕ) := by
        have h1 : 1 + N_Z + N_E ≤ 1 + (2 * q) * (2 * q) + q * (2 * q) := by
          dsimp only [N_Z, N_E]
          have : data.k * Bi.card ≤ (2 * q) * (2 * q) := Nat.mul_le_mul hk_le (hBi_le.trans hk_le)
          have : q * Bi.card ≤ q * (2 * q) := Nat.mul_le_mul_left q (hBi_le.trans hk_le)
          omega
        have hq1 : 1 ≤ q := by omega
        have h2 : 1 + (2 * q) * (2 * q) + q * (2 * q) ≤ 7 * q ^ 2 := by nlinarith only [hq1]
        exact_mod_cast (h1.trans h2)
      -- Numerator without `nPre i`: `2 * (4 T √q) * (4 √q M^2) * 100 * (7 q^2)^10 = 3200 * 7^{10} * q^{21} * T * M^2 ≤ M^{50}`!
      have hnum_le : 2 * Zsc * (4 * Real.sqrt (q : ℝ) * bandP q) * (100 * ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ)) ≤
          (bandM q) ^ (50 : ℝ) := by
        have hp10 : ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ) ≤ 7 ^ 10 * (q : ℝ) ^ (20 : ℕ) := by
          calc _ ≤ (7 * (q : ℝ) ^ (2 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 10
            _ = 7 ^ 10 * (q : ℝ) ^ (20 : ℕ) := by rw [mul_pow, ← pow_mul]
        have hconst : (3200 * (7 : ℝ) ^ (10 : ℕ)) ≤ (q : ℝ) := by
          have h1 : (3200 * (7 : ℝ) ^ (10 : ℕ)) ≤ (2 : ℝ) ^ (50 : ℝ) := by
            rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          have hL := bandL_ge_two_pow_30 hq
          have h2 : (50 : ℝ) ≤ (bandL q : ℝ) - 2 := by
            have : (52 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 52 ≤ 2 ^ 30).trans hL)
            linarith only [this]
          exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
        have hq22 : (q : ℝ) ^ (22 : ℕ) ≤ bandT q := by
          rw [← Real.rpow_natCast]; exact hHier.1 22 (by norm_num) (by norm_num)
        have hT2 : (bandT q) ^ (2 : ℕ) ≤ bandM q := by
          rw [← Real.rpow_natCast]; exact hHier.2.1 2 (by norm_num) (by norm_num)
        have hM3 : (bandM q) ^ (3 : ℕ) ≤ (bandM q) ^ (50 : ℝ) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
        have hrew : 2 * Zsc * (4 * Real.sqrt (q : ℝ) * bandP q) * (100 * (7 ^ 10 * (q : ℝ) ^ (20 : ℕ))) =
            (3200 * (7 : ℝ) ^ (10 : ℕ)) * (q : ℝ) ^ (21 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) := by
          dsimp only [Zsc, bandP]
          have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
          calc _ = 3200 * (7 : ℝ) ^ (10 : ℕ) * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (20 : ℕ) * bandT q * (bandM q) ^ 2 := by ring
            _ = _ := by rw [hsq]; ring
        calc 2 * Zsc * (4 * Real.sqrt (q : ℝ) * bandP q) * (100 * ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ))
            ≤ 2 * Zsc * (4 * Real.sqrt (q : ℝ) * bandP q) * (100 * (7 ^ 10 * (q : ℝ) ^ (20 : ℕ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp10 (by norm_num)) (by dsimp only [bandP]; positivity)
          _ = (3200 * (7 : ℝ) ^ (10 : ℕ)) * (q : ℝ) ^ (21 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) := hrew
          _ ≤ (q : ℝ) * (q : ℝ) ^ (21 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) hT_pos.le) (by positivity)
          _ = (q : ℝ) ^ (22 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) := by ring
          _ ≤ bandT q * bandT q * (bandM q) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq22 hT_pos.le) (by positivity)
          _ = (bandT q) ^ (2 : ℕ) * (bandM q) ^ (2 : ℕ) := by ring
          _ ≤ bandM q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT2 (by positivity)
          _ = (bandM q) ^ (3 : ℕ) := by ring
          _ ≤ (bandM q) ^ (50 : ℝ) := hM3
      have hdiv_rew : 2 * Zsc * ρ_i * (100 * ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ)) =
          (2 * Zsc * (4 * Real.sqrt (q : ℝ) * bandP q) * (100 * ((1 + N_Z + N_E : ℕ) : ℝ) ^ (10 : ℕ))) / (data.nPre i : ℝ) := by
        dsimp only [ρ_i]; ring
      rw [hdiv_rew]
      calc _ ≤ (bandM q) ^ (50 : ℝ) / (bandM q) ^ (1200 : ℝ) :=
            div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hM_pos _) hni_ge
        _ = (bandM q) ^ (-1150 : ℝ) := by rw [← Real.rpow_sub hM_pos]; congr 1; norm_num
    have hZsc_ge1 : 1 ≤ Zsc := by
      have hT2 := (eq_ranktree_preconds hq).2.2.1
      have hq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
      dsimp only [Zsc]; nlinarith only [hT2, hq1]
    -- Verify ALL bounds for `S_i` and `Gi \ S_i`!
    refine ⟨S_i, hSi_sub,
      by rw [hSi_card]; have := (abs_le.mp hcnt1.1).1; norm_num at this; linarith only [this, hGi_bds.1, h100_le],
      by rw [hSi_card]; have := (abs_le.mp hcnt1.1).2; norm_num at this; linarith only [this, hGi_bds.2, h100_le],
      by rw [hcomp_card]; have := (abs_le.mp hcnt1.2).1; norm_num at this; linarith only [this, hGi_bds.1, h100_le],
      by rw [hcomp_card]; have := (abs_le.mp hcnt1.2).2; norm_num at this; linarith only [this, hGi_bds.2, h100_le],
      fun b b' hb' => ?_, fun c b' hb' => ?_⟩
    · -- `Z * (2 R)` error on `S_i` and `Gi \ S_i`:
      have hb'_mem : b' ∈ Bi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
      let uB : Fin Bi.card := (Bi.orderIsoOfFin rfl).symm ⟨b', hb'_mem⟩
      have huB_eq : eB uB = b' := by
        change ((Bi.orderIsoOfFin rfl) ((Bi.orderIsoOfFin rfl).symm ⟨b', hb'_mem⟩) : Fin data.k) = b'
        rw [OrderIso.apply_symm_apply]
      have hBi_pos : 0 < Bi.card := Finset.card_pos.mpr ⟨b', hb'_mem⟩
      let idx := b.1 * Bi.card + uB.1
      have hidx_lt : idx < N_Z := by
        dsimp only [idx, N_Z]; have := b.2; have := uB.2
        calc b.1 * Bi.card + uB.1 < b.1 * Bi.card + Bi.card := by omega
          _ = (b.1 + 1) * Bi.card := by ring
          _ ≤ data.k * Bi.card := Nat.mul_le_mul_right Bi.card (by omega)
      let p : ℕ+ := ⟨idx + 2, by omega⟩
      have hv_eq : ∀ u : Fin Gi.card, vRow p u = (data.Z b (eG u) / Zsc) * (data.R (eG u) b' / ρ_i) := fun u => by
        dsimp only [vRow, p]
        have hne1 : idx + 2 ≠ 1 := by omega
        have hsub : idx + 2 - 2 = idx := by omega
        rw [ite_eq_right hne1, dite_eq_left (by omega)]
        have hdiv : idx / Bi.card = b.1 := by
          dsimp only [idx]; rw [mul_comm b.1, Nat.mul_add_div hBi_pos, Nat.div_eq_of_lt uB.2, add_zero]
        have hmod : idx % Bi.card = uB.1 := by
          dsimp only [idx]; rw [mul_comm b.1, Nat.mul_add_mod, Nat.mod_eq_of_lt uB.2]
        congr 1
        · congr 2; exact Fin.ext (by simp [hsub, hdiv])
        · congr 2; exact (congrArg eB (Fin.ext (by dsimp only; rw [hsub, hmod]))).trans huB_eq
      have hfull_ZR : ∑ j ∈ Gi, data.Z b j * data.R j b' = if b = b' then 1 else 0 := by
        rw [← data.ZR_id b b']
        exact Finset.sum_subset (Finset.subset_univ Gi) fun j _ hj => by
          have hne : data.groupOf j ≠ i := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [data.R_block_diag j b' (by rw [hb']; exact hne.symm), mul_zero]
      have hp_le : (p.1 : ℝ) ≤ ((1 + N_Z + N_E : ℕ) : ℝ) := by dsimp only [p]; exact_mod_cast (show idx + 2 ≤ 1 + N_Z + N_E by omega)
      have hr := hS_rows p
      have hscale_side : ∀ (Tset : Finset (Fin n)) (Tu : Finset (Fin Gi.card)),
          (∀ f : Fin n → ℝ, ∑ j ∈ Tset, f j = ∑ u ∈ Tu, f (eG u)) →
          |∑ u ∈ Tu, vRow p u - (1 / 2 : ℝ) * ∑ u : Fin Gi.card, vRow p u| ≤ 100 * (p.1 : ℝ) ^ (10 : ℕ) →
          |∑ j ∈ Tset, data.Z b j * (2 * data.R j b') - (if b = b' then (1 : ℝ) else 0)| ≤ (bandM q) ^ (-1150 : ℝ) := fun Tset Tu hsum hbd => by
        have hrew : ∑ j ∈ Tset, data.Z b j * (2 * data.R j b') - (if b = b' then (1 : ℝ) else 0) =
            (2 * Zsc * ρ_i) * (∑ u ∈ Tu, vRow p u - (1 / 2 : ℝ) * ∑ u : Fin Gi.card, vRow p u) := by
          rw [hsum, ← hfull_ZR, hsum_Gi]
          simp_rw [hv_eq, mul_sub, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun u _ => by field_simp [hZsc_pos.ne', hρ_pos.ne']
          · refine Finset.sum_congr rfl fun u _ => by field_simp [hZsc_pos.ne', hρ_pos.ne']
        rw [hrew, abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 10) (by norm_num)))
          (by positivity)).trans herr_tiny
      exact ⟨hscale_side S_i S_u hsum_Si hr.1, hscale_side (Gi \ S_i) (Finset.univ \ S_u) hsum_comp hr.2⟩
    · -- `E0 * (2 R)` error on `S_i` and `Gi \ S_i`:
      have hb'_mem : b' ∈ Bi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩
      let uB : Fin Bi.card := (Bi.orderIsoOfFin rfl).symm ⟨b', hb'_mem⟩
      have huB_eq : eB uB = b' := by
        change ((Bi.orderIsoOfFin rfl) ((Bi.orderIsoOfFin rfl).symm ⟨b', hb'_mem⟩) : Fin data.k) = b'
        rw [OrderIso.apply_symm_apply]
      have hBi_pos : 0 < Bi.card := Finset.card_pos.mpr ⟨b', hb'_mem⟩
      let idx := c.1 * Bi.card + uB.1
      have hidx_lt : idx < N_E := by
        dsimp only [idx, N_E]; have := c.2; have := uB.2
        calc c.1 * Bi.card + uB.1 < c.1 * Bi.card + Bi.card := by omega
          _ = (c.1 + 1) * Bi.card := by ring
          _ ≤ q * Bi.card := Nat.mul_le_mul_right Bi.card (by omega)
      let p : ℕ+ := ⟨idx + N_Z + 2, by omega⟩
      have hv_eq : ∀ u : Fin Gi.card, vRow p u = E0 c (eG u) * (data.R (eG u) b' / ρ_i) := fun u => by
        dsimp only [vRow, p]
        have hne1 : idx + N_Z + 2 ≠ 1 := by omega
        have hnot1 : ¬(idx + N_Z + 2 - 2 < N_Z) := by omega
        have hsub : idx + N_Z + 2 - 2 - N_Z = idx := by omega
        rw [ite_eq_right hne1, dite_eq_right hnot1, dite_eq_left (by omega)]
        have hdiv : idx / Bi.card = c.1 := by
          dsimp only [idx]; rw [mul_comm c.1, Nat.mul_add_div hBi_pos, Nat.div_eq_of_lt uB.2, add_zero]
        have hmod : idx % Bi.card = uB.1 := by
          dsimp only [idx]; rw [mul_comm c.1, Nat.mul_add_mod, Nat.mod_eq_of_lt uB.2]
        congr 1
        · congr 1; exact Fin.ext (by dsimp only; rw [hsub, hdiv])
        · congr 2; exact (congrArg eB (Fin.ext (by dsimp only; rw [hsub, hmod]))).trans huB_eq
      have hfull_ER : ∑ j ∈ Gi, E0 c j * data.R j b' = 0 := by
        have h1 : ∑ j : Fin n, E0 c j * data.R j b' = 0 := by
          dsimp only [E0, Matrix.of_apply]
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, data.ER_zero c b', zero_div]
        rw [← h1]; exact Finset.sum_subset (Finset.subset_univ Gi) fun j _ hj => by
          have hne : data.groupOf j ≠ i := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [data.R_block_diag j b' (by rw [hb']; exact hne.symm), mul_zero]
      have hp_le : (p.1 : ℝ) ≤ ((1 + N_Z + N_E : ℕ) : ℝ) := by dsimp only [p]; exact_mod_cast (show idx + N_Z + 2 ≤ 1 + N_Z + N_E by omega)
      have hr := hS_rows p
      have hscale_side : ∀ (Tset : Finset (Fin n)) (Tu : Finset (Fin Gi.card)),
          (∀ f : Fin n → ℝ, ∑ j ∈ Tset, f j = ∑ u ∈ Tu, f (eG u)) →
          |∑ u ∈ Tu, vRow p u - (1 / 2 : ℝ) * ∑ u : Fin Gi.card, vRow p u| ≤ 100 * (p.1 : ℝ) ^ (10 : ℕ) →
          |∑ j ∈ Tset, E0 c j * (2 * data.R j b')| ≤ (bandM q) ^ (-1150 : ℝ) := fun Tset Tu hsum hbd => by
        have hrew : ∑ j ∈ Tset, E0 c j * (2 * data.R j b') =
            (2 * ρ_i) * (∑ u ∈ Tu, vRow p u - (1 / 2 : ℝ) * ∑ u : Fin Gi.card, vRow p u) := by
          rw [hsum]; have h0 : ∑ u : Fin Gi.card, vRow p u = 0 := by
            rw [Finset.sum_congr rfl fun u _ => hv_eq u]
            have hfac : ∀ u : Fin Gi.card, E0 c (eG u) * (data.R (eG u) b' / ρ_i) = (E0 c (eG u) * data.R (eG u) b') / ρ_i :=
              fun u => (mul_div_assoc _ _ _).symm
            rw [Finset.sum_congr rfl fun u _ => hfac u, ← Finset.sum_div]
            rw [← hsum_Gi (fun j => E0 c j * data.R j b'), hfull_ER, zero_div]
          rw [h0, mul_zero, sub_zero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [hv_eq u]; field_simp [hρ_pos.ne']
        rw [hrew, abs_mul, abs_of_pos (by positivity)]
        have h2ρ : 2 * ρ_i ≤ 2 * Zsc * ρ_i := by
          have hm := mul_le_mul_of_nonneg_right hZsc_ge1 (by positivity : (0 : ℝ) ≤ 2 * ρ_i)
          linarith only [hm, show Zsc * (2 * ρ_i) = 2 * Zsc * ρ_i by ring]
        exact (mul_le_mul h2ρ (hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 10) (by norm_num)))
          (abs_nonneg _) (by positivity)).trans herr_tiny
      exact ⟨hscale_side S_i S_u hsum_Si hr.1, hscale_side (Gi \ S_i) (Finset.univ \ S_u) hsum_comp hr.2⟩
  -- Choose `S_i` for each split group `i`, and assemble `inList 0` and `inList 1`!
  let splitSet : Fin data.m → Finset (Fin n) := fun i =>
    if h : isSplitGrp i = true then Classical.choose (hsplit_grp i h) else Finset.univ.filter fun j => data.groupOf j = i
  let inList : Fin 2 → Finset (Fin n) := fun ℓ =>
    if ℓ = 0 then (D.bands β).groups.biUnion splitSet
    else ((D.bands β).groups.filter fun i => isSplitGrp i = true).biUnion fun i =>
      (Finset.univ.filter fun j => data.groupOf j = i) \ splitSet i
  have hsplit_sub : ∀ i, splitSet i ⊆ Finset.univ.filter fun j => data.groupOf j = i := fun i => by
    dsimp only [splitSet]; split_ifs with h
    · exact (Classical.choose_spec (hsplit_grp i h)).1
    · exact Finset.Subset.rfl
  have hfilt_eq : ∀ (ℓ : Fin 2) (i : Fin data.m), i ∈ (D.bands β).groups →
      (inList ℓ).filter (fun j => data.groupOf j = i) =
      if ℓ = 0 then splitSet i
      else if isSplitGrp i = true then (Finset.univ.filter fun j => data.groupOf j = i) \ splitSet i else ∅ := fun ℓ i hi => by
    rcases fin2_cases ℓ with rfl | rfl
    · ext j
      dsimp only [inList]; rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨i', _, hj'⟩, hgj⟩
        have hEq : i' = i := (Finset.mem_filter.mp (hsplit_sub i' hj')).2.symm.trans hgj
        rwa [← hEq]
      · intro hj; exact ⟨⟨i, hi, hj⟩, (Finset.mem_filter.mp (hsplit_sub i hj)).2⟩
    · ext j
      dsimp only [inList]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i', ⟨_, his'⟩, ⟨hgj', hjnot⟩⟩, hgj⟩
        have hEq : i' = i := hgj'.symm.trans hgj
        subst hEq; rw [ite_eq_left his']
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩, hjnot⟩
      · intro hj; by_cases hs : isSplitGrp i = true
        · rw [ite_eq_left hs] at hj
          rcases Finset.mem_sdiff.mp hj with ⟨hgj, hjnot⟩
          exact ⟨⟨i, ⟨hi, hs⟩, (Finset.mem_filter.mp hgj).2, hjnot⟩, (Finset.mem_filter.mp hgj).2⟩
        · rw [ite_eq_right hs] at hj; exact absurd hj (Finset.notMem_empty _)
  -- Verify ALL claims!
  refine ⟨inList, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjointness
    rw [Finset.disjoint_left]; intro j h0 h1
    have h0' : ∃ i₀ ∈ (D.bands β).groups, j ∈ splitSet i₀ := by simpa [inList] using h0
    have h1' : (data.groupOf j ∈ (D.bands β).groups ∧ isSplitGrp (data.groupOf j) = true) ∧
        j ∉ splitSet (data.groupOf j) := by simpa [inList] using h1
    rcases h0' with ⟨i₀, _, hj₀⟩
    have hEq : i₀ = data.groupOf j := (Finset.mem_filter.mp (hsplit_sub i₀ hj₀)).2.symm
    exact h1'.2 (hEq ▸ hj₀)
  · -- Exact union
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | h1)
      · have h0' : ∃ i ∈ (D.bands β).groups, j ∈ splitSet i := by simpa [inList] using h0
        rcases h0' with ⟨i, hi, hj⟩
        rwa [(Finset.mem_filter.mp (hsplit_sub i hj)).2]
      · have h1' : (data.groupOf j ∈ (D.bands β).groups ∧ isSplitGrp (data.groupOf j) = true) ∧
            j ∉ splitSet (data.groupOf j) := by simpa [inList] using h1
        exact h1'.1.1
    · intro hj
      by_cases hmem : j ∈ splitSet (data.groupOf j)
      · left; dsimp only [inList]; rw [ite_eq_left rfl]
        exact Finset.mem_biUnion.mpr ⟨data.groupOf j, hj, hmem⟩
      · right
        have hs : isSplitGrp (data.groupOf j) = true := by
          by_contra hnot; apply hmem; dsimp only [splitSet]; rw [dite_eq_right hnot]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        dsimp only [inList]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        exact Finset.mem_biUnion.mpr ⟨data.groupOf j, Finset.mem_filter.mpr ⟨hj, hs⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hmem⟩⟩
  · -- `hasPrev = false → inList 1 = ∅`
    intro hnp; ext j; simp [inList, isSplitGrp, hnp]
  · -- Every `j ∈ inList 1` belongs to a split group
    intro j hj
    have h1' : (data.groupOf j ∈ (D.bands β).groups ∧ isSplitGrp (data.groupOf j) = true) ∧
        j ∉ splitSet (data.groupOf j) := by simpa [inList] using hj
    exact h1'.1.2
  · -- Group cardinalities
    intro i hi
    refine ⟨fun hs ℓ => ?_, fun hns => ?_⟩
    · rw [hfilt_eq ℓ i hi]
      have hspec := Classical.choose_spec (hsplit_grp i hs)
      rcases fin2_cases ℓ with rfl | rfl
      · rw [ite_eq_left rfl]; dsimp only [splitSet]; rw [dite_eq_left hs]; exact ⟨hspec.2.1, hspec.2.2.1⟩
      · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left hs]; dsimp only [splitSet]; rw [dite_eq_left hs]
        exact ⟨hspec.2.2.2.1, hspec.2.2.2.2.1⟩
    · rw [hfilt_eq 0 i hi]; simp [splitSet, hns]
  · -- `eq:implement`: `l2Norm ((Z R'_ℓ - I') u) + l2Norm (E0 R'_ℓ u) ≤ M^{-1100} * l2Norm u`!
    intro ℓ u hu_supp
    let R' : Matrix (Fin n) (Fin data.k) ℝ := Matrix.of fun j b =>
      if j ∈ inList ℓ then (if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1) * data.R j b else 0
    -- Entrywise bound: for EVERY `b'` in the support of `u`, `|(Z R' - I)_{b, b'}| ≤ M^{-1150}` and `|(E0 R')_{c, b'}| ≤ M^{-1150}`!
    have hZ_ent : ∀ (b b' : Fin data.k),
        (data.blockOf b' ∈ (D.bands β).groups ∧ (ℓ = 0 ∨ isSplitGrp (data.blockOf b') = true)) →
        |∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)| ≤ (bandM q) ^ (-1150 : ℝ) := fun b b' ⟨hb'B, hℓb'⟩ => by
      set i := data.blockOf b'
      have hfilt_sum : ∑ j ∈ inList ℓ, data.Z b j * R' j b' =
          ∑ j ∈ (inList ℓ).filter (fun j => data.groupOf j = i), data.Z b j * ((if isSplitGrp i = true then (2 : ℝ) else 1) * data.R j b') := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
          have hne : data.groupOf j ≠ i := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
          dsimp only [R', Matrix.of_apply]; rw [ite_eq_left hj, data.R_block_diag j b' hne.symm, mul_zero, mul_zero]]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hmem := (Finset.mem_filter.mp hj).1; have hgj := (Finset.mem_filter.mp hj).2
        dsimp only [R', Matrix.of_apply]; rw [ite_eq_left hmem, hgj]
      rw [hfilt_sum, hfilt_eq ℓ i hb'B]
      by_cases hs : isSplitGrp i = true
      · simp_rw [ite_eq_left hs]
        have hspec := (Classical.choose_spec (hsplit_grp i hs)).2.2.2.2.2.1 b b' rfl
        rcases fin2_cases ℓ with rfl | rfl
        · rw [ite_eq_left rfl]; dsimp only [splitSet]; rw [dite_eq_left hs]; exact hspec.1
        · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; dsimp only [splitSet]; rw [dite_eq_left hs]; exact hspec.2
      · have hℓ0 : ℓ = 0 := hℓb'.resolve_right hs
        subst hℓ0; rw [ite_eq_left rfl, ite_eq_right hs]
        simp_rw [one_mul]; dsimp only [splitSet]; rw [dite_eq_right hs]
        have hfull : ∑ j ∈ Finset.univ.filter (fun j => data.groupOf j = i), data.Z b j * data.R j b' = if b = b' then 1 else 0 := by
          rw [← data.ZR_id b b']; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            rw [data.R_block_diag j b' (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)), mul_zero]
        rw [hfull, sub_self, abs_zero]; positivity
    have hE_ent : ∀ (c : Fin q) (b' : Fin data.k),
        (data.blockOf b' ∈ (D.bands β).groups ∧ (ℓ = 0 ∨ isSplitGrp (data.blockOf b') = true)) →
        |∑ j ∈ inList ℓ, E0 c j * R' j b'| ≤ (bandM q) ^ (-1150 : ℝ) := fun c b' ⟨hb'B, hℓb'⟩ => by
      set i := data.blockOf b'
      have hfilt_sum : ∑ j ∈ inList ℓ, E0 c j * R' j b' =
          ∑ j ∈ (inList ℓ).filter (fun j => data.groupOf j = i), E0 c j * ((if isSplitGrp i = true then (2 : ℝ) else 1) * data.R j b') := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
          have hne : data.groupOf j ≠ i := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
          dsimp only [R', Matrix.of_apply]; rw [ite_eq_left hj, data.R_block_diag j b' hne.symm, mul_zero, mul_zero]]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hmem := (Finset.mem_filter.mp hj).1; have hgj := (Finset.mem_filter.mp hj).2
        dsimp only [R', Matrix.of_apply]; rw [ite_eq_left hmem, hgj]
      rw [hfilt_sum, hfilt_eq ℓ i hb'B]
      by_cases hs : isSplitGrp i = true
      · simp_rw [ite_eq_left hs]
        have hspec := (Classical.choose_spec (hsplit_grp i hs)).2.2.2.2.2.2 c b' rfl
        rcases fin2_cases ℓ with rfl | rfl
        · rw [ite_eq_left rfl]; dsimp only [splitSet]; rw [dite_eq_left hs]; exact hspec.1
        · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; dsimp only [splitSet]; rw [dite_eq_left hs]; exact hspec.2
      · have hℓ0 : ℓ = 0 := hℓb'.resolve_right hs
        subst hℓ0; rw [ite_eq_left rfl, ite_eq_right hs]
        simp_rw [one_mul]; dsimp only [splitSet]; rw [dite_eq_right hs]
        have hfull : ∑ j ∈ Finset.univ.filter (fun j => data.groupOf j = i), E0 c j * data.R j b' = 0 := by
          have h0 : ∑ j : Fin n, E0 c j * data.R j b' = 0 := by
            dsimp only [E0, Matrix.of_apply]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, data.ER_zero c b', zero_div]
          rw [← h0]; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            rw [data.R_block_diag j b' (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)), mul_zero]
        rw [hfull, abs_zero]; positivity
    -- Cauchy-Schwarz over `Fin data.k` (and `Fin q`): Frobenius bound `≤ (2 q) * M^{-1150} * l2Norm u`!
    have hZ_l2 : l2Norm (fun b : Fin data.k => (∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b) ≤
        (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u := by
      have hcoord : ∀ b : Fin data.k, |(∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b| ≤
          Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u := fun b => by
        have hrew : (∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b =
            dotProd (fun b' => ∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)) u := by
          unfold dotProd
          have hu_eq : u b = ∑ b' : Fin data.k, (if b = b' then (1 : ℝ) else 0) * u b' := by simp
          conv_lhs => rw [hu_eq]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [sub_mul, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        have hrow_l2 : l2Norm (fun b' => if u b' = 0 then 0 else ∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)) ≤
            Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) := by
          unfold l2Norm l2NormSq
          have hsq : ∑ b' : Fin data.k, (if u b' = 0 then (0 : ℝ) else ∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)) ^ 2 ≤
              (data.k : ℝ) * ((bandM q) ^ (-1150 : ℝ)) ^ 2 := by
            calc _ ≤ ∑ _b' : Fin data.k, ((bandM q) ^ (-1150 : ℝ)) ^ 2 := Finset.sum_le_sum fun b' _ => by
                  by_cases hu0 : u b' = 0
                  · simp [hu0, sq_nonneg]
                  · rw [ite_eq_right hu0, ← sq_abs]
                    have hok : data.blockOf b' ∈ (D.bands β).groups ∧ (ℓ = 0 ∨ isSplitGrp (data.blockOf b') = true) := by
                      by_contra hnot; exact hu0 (hu_supp b' hnot)
                    exact pow_le_pow_left₀ (abs_nonneg _) (hZ_ent b b' hok) 2
              _ = _ := by simp
          exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)])
        have hdot_eq : dotProd (fun b' => ∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)) u =
            dotProd (fun b' => if u b' = 0 then 0 else ∑ j ∈ inList ℓ, data.Z b j * R' j b' - (if b = b' then (1 : ℝ) else 0)) u := by
          unfold dotProd; refine Finset.sum_congr rfl fun b' _ => by by_cases h : u b' = 0 <;> simp [h]
        rw [hrew, hdot_eq]
        exact (abs_dotProd_le_l2 _ _).trans (mul_le_mul_of_nonneg_right hrow_l2 (l2Norm_nonneg u))
      unfold l2Norm l2NormSq
      have hsq : ∑ b : Fin data.k, ((∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b) ^ 2 ≤
          ((data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by
        calc _ ≤ ∑ _b : Fin data.k, (Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 :=
              Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
          _ = (data.k : ℝ) * (Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by simp
          _ = ((data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (l2Norm_nonneg u)))
    have hE_l2 : l2Norm (fun c : Fin q => ∑ j ∈ inList ℓ, E0 c j * (∑ b' : Fin data.k, R' j b' * u b')) ≤
        Real.sqrt (q : ℝ) * Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u := by
      have hcoord : ∀ c : Fin q, |∑ j ∈ inList ℓ, E0 c j * (∑ b' : Fin data.k, R' j b' * u b')| ≤
          Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u := fun c => by
        have hrew : ∑ j ∈ inList ℓ, E0 c j * (∑ b' : Fin data.k, R' j b' * u b') =
            dotProd (fun b' => if u b' = 0 then 0 else ∑ j ∈ inList ℓ, E0 c j * R' j b') u := by
          unfold dotProd; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hu0 : u b' = 0
          · simp [hu0]
          · rw [ite_eq_right hu0, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        have hrow_l2 : l2Norm (fun b' => if u b' = 0 then 0 else ∑ j ∈ inList ℓ, E0 c j * R' j b') ≤
            Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) := by
          unfold l2Norm l2NormSq
          have hsq : ∑ b' : Fin data.k, (if u b' = 0 then (0 : ℝ) else ∑ j ∈ inList ℓ, E0 c j * R' j b') ^ 2 ≤
              (data.k : ℝ) * ((bandM q) ^ (-1150 : ℝ)) ^ 2 := by
            calc _ ≤ ∑ _b' : Fin data.k, ((bandM q) ^ (-1150 : ℝ)) ^ 2 := Finset.sum_le_sum fun b' _ => by
                  by_cases hu0 : u b' = 0
                  · simp [hu0, sq_nonneg]
                  · rw [ite_eq_right hu0, ← sq_abs]
                    have hok : data.blockOf b' ∈ (D.bands β).groups ∧ (ℓ = 0 ∨ isSplitGrp (data.blockOf b') = true) := by
                      by_contra hnot; exact hu0 (hu_supp b' hnot)
                    exact pow_le_pow_left₀ (abs_nonneg _) (hE_ent c b' hok) 2
              _ = _ := by simp
          exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)])
        rw [hrew]; exact (abs_dotProd_le_l2 _ _).trans (mul_le_mul_of_nonneg_right hrow_l2 (l2Norm_nonneg u))
      unfold l2Norm l2NormSq
      have hsq : ∑ c : Fin q, (∑ j ∈ inList ℓ, E0 c j * (∑ b' : Fin data.k, R' j b' * u b')) ^ 2 ≤
          (Real.sqrt (q : ℝ) * Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by
        calc _ ≤ ∑ _c : Fin q, (Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 :=
              Finset.sum_le_sum fun c _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord c) 2
          _ = (q : ℝ) * (Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by simp
          _ = (Real.sqrt (q : ℝ) * Real.sqrt (data.k : ℝ) * (bandM q) ^ (-1150 : ℝ) * l2Norm u) ^ 2 := by
              symm; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (l2Norm_nonneg u)))
    have h4q_le : (data.k : ℝ) + Real.sqrt (q : ℝ) * Real.sqrt (data.k : ℝ) ≤ (bandM q) ^ (50 : ℝ) := by
      have hkr : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
      have hrt : Real.sqrt (q : ℝ) * Real.sqrt (data.k : ℝ) ≤ 2 * (q : ℝ) := by
        rw [← Real.sqrt_mul hq_pos.le]
        exact (Real.sqrt_le_sqrt (by nlinarith only [hkr, hq_pos])).trans_eq (Real.sqrt_sq (by positivity))
      have hq4 : 4 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; have hq4' : (4 : ℝ) ≤ (q : ℝ) := by
          have h2L := (two_pow_bandL_bounds hq2).1
          have hL := bandL_ge_two_pow_30 hq
          have hL4 : (4 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 4 ≤ 2 ^ 30).trans hL)
          have hL2 : (2 : ℝ) ≤ (bandL q : ℝ) - 2 := by linarith only [hL4]
          exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2).trans h2L)
        nlinarith only [hq4']
      have hTM : bandT q ≤ bandM q := by simpa using hHier.2.1 1 (by norm_num) (by norm_num)
      have hq2M : (q : ℝ) ^ (2 : ℝ) ≤ (bandM q) ^ (50 : ℝ) :=
        (hHier.1 2 (by norm_num) (by norm_num)).trans
          (hTM.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
      linarith only [hkr, hrt, hq4, hq2M]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4q_le (by positivity : (0 : ℝ) ≤ (bandM q) ^ (-1150 : ℝ))) (l2Norm_nonneg u)
    have hpow : (bandM q) ^ (50 : ℝ) * (bandM q) ^ (-1150 : ℝ) = (bandM q) ^ (-1100 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    rw [hpow] at hmul
    linarith only [hZ_l2, hE_l2, hmul]
  · -- `‖R'_i u‖_1 ≤ 2 * l2Norm u` directly from `data.R_l1`!
    intro ℓ i u hu
    calc ∑ j ∈ inList ℓ, |∑ b : Fin data.k, (if j ∈ inList ℓ then (if isSplitGrp (data.groupOf j) = true then (2 : ℝ) else 1) * data.R j b else 0) * u b|
        ≤ ∑ j ∈ inList ℓ, 2 * |∑ b : Fin data.k, data.R j b * u b| := Finset.sum_le_sum fun j hj => by
            simp only [ite_eq_left hj, mul_assoc, ← Finset.mul_sum, abs_mul]
            split_ifs
            · rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            · rw [abs_one, one_mul]; linarith only [abs_nonneg (∑ b : Fin data.k, data.R j b * u b)]
      _ = 2 * ∑ j ∈ inList ℓ, |∑ b : Fin data.k, data.R j b * u b| := (Finset.mul_sum ..).symm
      _ ≤ 2 * ∑ j : Fin n, |∑ b : Fin data.k, data.R j b * u b| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _) (by norm_num)
      _ ≤ 2 * l2Norm u := mul_le_mul_of_nonneg_left (data.R_l1 i u hu) (by norm_num)

/-! ### Part 3B: Incoming Profile Packages, Dyadic Control Masks, and Action-Modified Profiles (`eq:slopes`, Section 10.1) -/

/-- Dyadic exponent `j_H(q, a)` such that `bandMeshH q a = 2^{-j_H(q, a)}`. -/
def bandMeshExpH (q : ℕ) (a : ℤ) : ℕ :=
  Int.toNat (max 0 ((a - 1000) * ((bandL q : ℤ) ^ 8)))

/-- Dyadic exponent `j_λ(q, a)` such that `bandMeshLam q a = 2^{-j_λ(q, a)}`. -/
def bandMeshExpLam (q : ℕ) (a : ℤ) : ℕ :=
  Int.toNat (max 0 ((a - 600) * ((bandL q : ℤ) ^ 8)))

/-- Dyadic exponent `j_s(q, e)` such that `bandMeshS q e = 2^{-j_s(q, e)}` for `0 ≤ e`. -/
def bandMeshExpS (q : ℕ) (e : ℤ) : ℕ :=
  Int.toNat ((e + 100) * ((bandL q : ℤ) ^ 8))

/-- Large-band period exponent (Section 10.2):
- list `0`: `p = min 1 (M^{100 - a}) = 2^{-j_0}` (`j_0 = max(0, (a - 100) L^8)`),
- list `1`: `p = M^{-200 - a} = 2^{-j_1}` (`j_1 = (a + 200) L^8`, for `0 ≤ a`). -/
def largeBandPeriodExp (q : ℕ) (a : ℤ) (ℓ : Fin 2) : ℕ :=
  if ℓ = 0 then Int.toNat (max 0 ((a - 100) * ((bandL q : ℤ) ^ 8)))
  else Int.toNat ((a + 200) * ((bandL q : ℤ) ^ 8))

lemma bandMeshH_eq_dyadic (q : ℕ) (a : ℤ) :
    bandMeshH q a = (2 : ℝ) ^ (-(bandMeshExpH q a : ℤ)) := by
  unfold bandMeshH bandMeshExpH bandM
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
  have hL8_nn : (0 : ℤ) ≤ ((bandL q : ℤ) ^ 8) := by positivity
  by_cases ha : a ≤ 1000
  · have hmax : max (0 : ℤ) ((a - 1000) * ((bandL q : ℤ) ^ 8)) = 0 :=
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8_nn)
    rw [hmax]; simp only [Int.toNat_zero, Nat.cast_zero, neg_zero, Int.cast_zero, Real.rpow_zero]
    refine min_eq_left ?_
    have ha_r : (a : ℝ) ≤ 1000 := by exact_mod_cast ha
    have hexp : (0 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) * (1000 - (a : ℝ)) :=
      mul_nonneg (by positivity) (by linarith only [ha_r])
    exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  · push Not at ha
    have hnn : (0 : ℤ) ≤ (a - 1000) * ((bandL q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_nn
    rw [max_eq_right hnn, Int.toNat_of_nonneg hnn]
    have hle1 : (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ) * (1000 - (a : ℝ))) ≤ 1 := by
      have ha_r : (1000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
      have hexp : (bandL q : ℝ) ^ (8 : ℕ) * (1000 - (a : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [ha_r])
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_zero 2)
    rw [min_eq_right hle1]; congr 1; push_cast; ring

lemma bandMeshLam_eq_dyadic (q : ℕ) (a : ℤ) :
    bandMeshLam q a = (2 : ℝ) ^ (-(bandMeshExpLam q a : ℤ)) := by
  unfold bandMeshLam bandMeshExpLam bandM
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
  have hL8_nn : (0 : ℤ) ≤ ((bandL q : ℤ) ^ 8) := by positivity
  by_cases ha : a ≤ 600
  · have hmax : max (0 : ℤ) ((a - 600) * ((bandL q : ℤ) ^ 8)) = 0 :=
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8_nn)
    rw [hmax]; simp only [Int.toNat_zero, Nat.cast_zero, neg_zero, Int.cast_zero, Real.rpow_zero]
    refine min_eq_left ?_
    have ha_r : (a : ℝ) ≤ 600 := by exact_mod_cast ha
    have hexp : (0 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) * (600 - (a : ℝ)) :=
      mul_nonneg (by positivity) (by linarith only [ha_r])
    exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  · push Not at ha
    have hnn : (0 : ℤ) ≤ (a - 600) * ((bandL q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_nn
    rw [max_eq_right hnn, Int.toNat_of_nonneg hnn]
    have hle1 : (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ) * (600 - (a : ℝ))) ≤ 1 := by
      have ha_r : (600 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
      have hexp : (bandL q : ℝ) ^ (8 : ℕ) * (600 - (a : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [ha_r])
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_zero 2)
    rw [min_eq_right hle1]; congr 1; push_cast; ring

lemma bandMeshS_eq_dyadic (q : ℕ) {e : ℤ} (he0 : 0 ≤ e) :
    bandMeshS q e = (2 : ℝ) ^ (-(bandMeshExpS q e : ℤ)) := by
  unfold bandMeshS bandMeshExpS bandM
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
  have hnn : (0 : ℤ) ≤ (e + 100) * ((bandL q : ℤ) ^ 8) := mul_nonneg (by omega) (by positivity)
  rw [Int.toNat_of_nonneg hnn]; congr 1; push_cast; ring

lemma largeBandPeriod_eq_rpow (q : ℕ) (a : ℤ) (ℓ : Fin 2) (h1 : ℓ = 1 → 0 ≤ a) :
    (2 : ℝ) ^ (-(largeBandPeriodExp q a ℓ : ℤ)) =
      if ℓ = 0 then min 1 ((bandM q) ^ (100 - a : ℝ)) else (bandM q) ^ (-200 - a : ℝ) := by
  unfold largeBandPeriodExp bandM
  rcases fin2_cases ℓ with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
    have hL8_nn : (0 : ℤ) ≤ ((bandL q : ℤ) ^ 8) := by positivity
    by_cases ha : a ≤ 100
    · have hmax : max (0 : ℤ) ((a - 100) * ((bandL q : ℤ) ^ 8)) = 0 :=
        max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by omega) hL8_nn)
      rw [hmax]; simp only [Int.toNat_zero, Nat.cast_zero, neg_zero, Int.cast_zero, Real.rpow_zero]
      symm; refine min_eq_left ?_
      have ha_r : (a : ℝ) ≤ 100 := by exact_mod_cast ha
      have hexp : (0 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) * (100 - (a : ℝ)) :=
        mul_nonneg (by positivity) (by linarith only [ha_r])
      exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
    · push Not at ha
      have hnn : (0 : ℤ) ≤ (a - 100) * ((bandL q : ℤ) ^ 8) := mul_nonneg (by omega) hL8_nn
      rw [max_eq_right hnn, Int.toNat_of_nonneg hnn]
      have hle1 : (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ) * (100 - (a : ℝ))) ≤ 1 := by
        have ha_r : (100 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
        have hexp : (bandL q : ℝ) ^ (8 : ℕ) * (100 - (a : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [ha_r])
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_zero 2)
      rw [min_eq_right hle1]; congr 1; push_cast; ring
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have ha0 : 0 ≤ a := h1 rfl
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
    have hnn : (0 : ℤ) ≤ (a + 200) * ((bandL q : ℤ) ^ 8) := mul_nonneg (by omega) (by positivity)
    rw [Int.toNat_of_nonneg hnn]; congr 1; push_cast; ring

/-- **Incoming / modified profile package (`eq:incoming`, `eq:slopes`)** on `Fin n` with budget `budget : ℝ`. -/
structure ProfilePackage (n : ℕ) (budget : ℝ) where
  z : ℕ+ → Fin n → ℝ
  γ : ℕ+ → ℝ → ℝ
  m_l : ℕ+ → ℝ
  c_l : ℕ+ → ℝ
  hz : ∀ l j, |z l j| ≤ 1
  hγ0 : ∀ l, γ l 0 = 0
  hγ1 : ∀ l, γ l 1 = 0
  hm_ge : ∀ l, max 1 ((Finset.univ.filter fun j : Fin n => z l j ≠ 0).card : ℝ) ≤ m_l l
  hc_nn : ∀ l, 0 ≤ c_l l
  hγ_bound : ∀ (l : ℕ+) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    |γ l b - γ l a| ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ))
  hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l)
  hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ budget

/-- Evaluation `q_j(x) = x + ∑' l, z_{l,j} γ_l(x)` of a `ProfilePackage`. -/
noncomputable def ProfilePackage.eval {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n) (x : ℝ) : ℝ :=
  x + ∑' l : ℕ+, P.z l j * P.γ l x

/-- Uniform (identity) profile package `q_j(x) = x` (`z = 0, γ = 0, c = 0`) with ANY `budget ≥ 0`. -/
def ProfilePackage.uniform (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : ProfilePackage n B where
  z := fun _ _ => 0
  γ := fun _ _ => 0
  m_l := fun _ => 1
  c_l := fun _ => 0
  hz := fun _ _ => by simp
  hγ0 := fun _ => rfl
  hγ1 := fun _ => rfl
  hm_ge := fun _ => by simp
  hc_nn := fun _ => le_rfl
  hγ_bound := fun _ _ _ _ _ _ => by simp
  hc_sum := by simp
  hc_le := by simpa using hB

lemma ProfilePackage.uniform_eval (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (j : Fin n) (x : ℝ) :
    (ProfilePackage.uniform n hB).eval j x = x := by
  simp [ProfilePackage.eval, ProfilePackage.uniform]

/-- Restriction of a `ProfilePackage` to any injected sublist `emb : Fin n' ↪ Fin n` (preserving `γ, m_l, c_l, budget`!). -/
def ProfilePackage.restrict {n n' : ℕ} {B : ℝ} (P : ProfilePackage n B) (emb : Fin n' ↪ Fin n) :
    ProfilePackage n' B where
  z := fun l i => P.z l (emb i)
  γ := P.γ
  m_l := P.m_l
  c_l := P.c_l
  hz := fun l i => P.hz l (emb i)
  hγ0 := P.hγ0
  hγ1 := P.hγ1
  hm_ge := fun l => (max_le_max_left 1 (by
    have hcard : (Finset.univ.filter fun i : Fin n' => P.z l (emb i) ≠ 0).card ≤
        (Finset.univ.filter fun j : Fin n => P.z l j ≠ 0).card := by
      have h1 : (Finset.univ.filter fun i : Fin n' => P.z l (emb i) ≠ 0).card =
          ((Finset.univ.filter fun i : Fin n' => P.z l (emb i) ≠ 0).image emb).card :=
        (Finset.card_image_of_injective _ emb.injective).symm
      rw [h1]; refine Finset.card_le_card fun j hj => ?_
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    exact_mod_cast hcard)).trans (P.hm_ge l)
  hc_nn := P.hc_nn
  hγ_bound := P.hγ_bound
  hc_sum := P.hc_sum
  hc_le := P.hc_le

lemma ProfilePackage.restrict_eval {n n' : ℕ} {B : ℝ} (P : ProfilePackage n B) (emb : Fin n' ↪ Fin n)
    (i : Fin n') (x : ℝ) :
    (P.restrict emb).eval i x = P.eval (emb i) x := rfl

lemma ProfilePackage.c_summable {n : ℕ} {B : ℝ} (P : ProfilePackage n B) : Summable P.c_l := by
  refine Summable.of_nonneg_of_le P.hc_nn (fun l => ?_) P.hc_sum
  have h1 : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 24 := by
    have hl1 : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
    exact one_le_pow₀ (by linarith only [hl1])
  exact (one_mul (P.c_l l)).symm.trans_le (mul_le_mul_of_nonneg_right h1 (P.hc_nn l))

lemma ProfilePackage.tsum_c_le {n : ℕ} {B : ℝ} (P : ProfilePackage n B) :
    ∑' l : ℕ+, P.c_l l ≤ B := by
  calc ∑' l : ℕ+, P.c_l l ≤ ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * P.c_l l :=
        Summable.tsum_le_tsum (fun l => by
          have hl1 : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
          have h1 : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 24 := one_le_pow₀ (by linarith only [hl1])
          exact (one_mul (P.c_l l)).symm.trans_le (mul_le_mul_of_nonneg_right h1 (P.hc_nn l)))
          P.c_summable P.hc_sum
    _ ≤ B := P.hc_le

lemma ProfilePackage.gamma_lip {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (l : ℕ+)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |P.γ l b - P.γ l a| ≤ P.c_l l * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact (P.hγ_bound l a b ha hlt hb).trans (by
      calc P.c_l l * (b - a) * min 1 ((P.m_l l * (b - a)) ^ (-3 / 4 : ℝ))
          ≤ P.c_l l * (b - a) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (P.hc_nn l) (by linarith only [hlt]))
        _ = P.c_l l * (b - a) := mul_one _)

lemma ProfilePackage.summable_term {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable (fun l : ℕ+ => P.z l j * P.γ l x) := by
  refine Summable.of_norm_bounded (P.c_summable.mul_right x) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hγx : |P.γ l x| ≤ P.c_l l * x := by
    have := P.gamma_lip l le_rfl hx0 hx1; rwa [P.hγ0 l, sub_zero, sub_zero] at this
  exact (mul_le_mul (P.hz l j) hγx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma ProfilePackage.eval_zero {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n) :
    P.eval j 0 = 0 := by simp [ProfilePackage.eval, P.hγ0]

lemma ProfilePackage.eval_one {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n) :
    P.eval j 1 = 1 := by simp [ProfilePackage.eval, P.hγ1]

lemma ProfilePackage.slope_diff_le {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(P.eval j b - P.eval j a) - (b - a)| ≤ B * (b - a) := by
  have hsum_b := P.summable_term j (ha.trans hab) hb
  have hsum_a := P.summable_term j ha (hab.trans hb)
  have hdiff : (P.eval j b - P.eval j a) - (b - a) = ∑' l : ℕ+, P.z l j * (P.γ l b - P.γ l a) := by
    unfold ProfilePackage.eval
    have h1 : (b + ∑' l, P.z l j * P.γ l b) - (a + ∑' l, P.z l j * P.γ l a) - (b - a) =
        (∑' l, P.z l j * P.γ l b) - ∑' l, P.z l j * P.γ l a := by ring
    rw [h1, ← Summable.tsum_sub hsum_b hsum_a]
    exact tsum_congr fun l => by ring
  rw [hdiff]
  have hbd : ∀ l : ℕ+, ‖P.z l j * (P.γ l b - P.γ l a)‖ ≤ P.c_l l * (b - a) := fun l => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (P.hz l j) (P.gamma_lip l ha hab hb) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum_abs : Summable (fun l : ℕ+ => ‖P.z l j * (P.γ l b - P.γ l a)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (P.c_summable.mul_right (b - a))
  calc |∑' l : ℕ+, P.z l j * (P.γ l b - P.γ l a)|
      = ‖∑' l : ℕ+, P.z l j * (P.γ l b - P.γ l a)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' l : ℕ+, ‖P.z l j * (P.γ l b - P.γ l a)‖ := norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' l : ℕ+, P.c_l l * (b - a) := Summable.tsum_le_tsum hbd hsum_abs (P.c_summable.mul_right (b - a))
    _ = (∑' l : ℕ+, P.c_l l) * (b - a) := tsum_mul_right
    _ ≤ B * (b - a) := mul_le_mul_of_nonneg_right P.tsum_c_le (by linarith only [hab])

/-- Interpolation defect bound for ANY `ProfilePackage`: on `[a, b] ⊆ [0, 1]` and `t ∈ [a, b]`
with `θ = (t - a)/(b - a)`, `|(1 - θ) q_j(a) + θ q_j(b) - q_j(t)| ≤ 2 * B * (b - a)`! -/
lemma ProfilePackage.interp_defect_le {n : ℕ} {B : ℝ} (P : ProfilePackage n B) (j : Fin n)
    {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθt : (1 - θ) * a + θ * b = t) :
    |(1 - θ) * P.eval j a + θ * P.eval j b - P.eval j t| ≤ 2 * B * (b - a) := by
  have h1 := P.slope_diff_le j ha hat (htb.trans hb)
  have h2 := P.slope_diff_le j (ha.trans hat) htb hb
  have hid : (1 - θ) * P.eval j a + θ * P.eval j b - P.eval j t =
      -(1 - θ) * ((P.eval j t - P.eval j a) - (t - a)) + θ * ((P.eval j b - P.eval j t) - (b - t)) := by
    linarith only [hθt]
  rw [hid]
  have hta : t - a ≤ b - a := by linarith only [htb]
  have hbt : b - t ≤ b - a := by linarith only [hat]
  have hB0 : 0 ≤ B := (tsum_nonneg fun l => mul_nonneg (by positivity) (P.hc_nn l)).trans P.hc_le
  calc |-(1 - θ) * ((P.eval j t - P.eval j a) - (t - a)) + θ * ((P.eval j b - P.eval j t) - (b - t))|
      ≤ |-(1 - θ) * ((P.eval j t - P.eval j a) - (t - a))| + |θ * ((P.eval j b - P.eval j t) - (b - t))| := abs_add_le _ _
    _ = (1 - θ) * |(P.eval j t - P.eval j a) - (t - a)| + θ * |(P.eval j b - P.eval j t) - (b - t)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [hθ1]), abs_mul, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * (B * (t - a)) + θ * (B * (b - t)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith only [hθ1])) (mul_le_mul_of_nonneg_left h2 hθ0)
    _ ≤ (1 - θ) * (B * (b - a)) + θ * (B * (b - a)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hta hB0) (by linarith only [hθ1]))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt hB0) hθ0)
    _ = B * (b - a) := by ring
    _ ≤ 2 * B * (b - a) := by nlinarith only [hB0, hat, htb]

private def pnatHeadFinset (K : ℕ) : Finset ℕ+ :=
  (Finset.univ : Finset (Fin K)).image fun r => ⟨r.1 + 1, by omega⟩

private def pnatShiftEquiv (K : ℕ) : ℕ+ ≃ { x : ℕ+ // x ∉ pnatHeadFinset K } where
  toFun l := ⟨⟨l.1 + K, by have := l.2; omega⟩, by
    intro hr
    rcases Finset.mem_image.mp hr with ⟨r, _, hreq⟩
    have hval := congrArg Subtype.val hreq; dsimp only at hval; have := l.2; have := r.2; omega⟩
  invFun x := ⟨x.1.1 - K, by
    have hgt : K < x.1.1 := by
      by_contra hle; push Not at hle
      apply x.2
      exact Finset.mem_image.mpr ⟨⟨x.1.1 - 1, by have := x.1.2; omega⟩, Finset.mem_univ _,
        Subtype.ext (by have := x.1.2; dsimp only; omega)⟩
    omega⟩
  left_inv l := Subtype.ext (by dsimp only; omega)
  right_inv x := Subtype.ext (Subtype.ext (by
    have hgt : K < x.1.1 := by
      by_contra hle; push Not at hle
      apply x.2
      exact Finset.mem_image.mpr ⟨⟨x.1.1 - 1, by have := x.1.2; omega⟩, Finset.mem_univ _,
        Subtype.ext (by have := x.1.2; dsimp only; omega)⟩
    dsimp only; omega))

private lemma summable_of_pnatShift (K : ℕ) (f : ℕ+ → ℝ)
    (htail : Summable (fun l : ℕ+ => f ⟨l.1 + K, by have := l.2; omega⟩)) :
    Summable f := by
  let S : Finset ℕ+ := pnatHeadFinset K
  have hS : Summable ((S : Set ℕ+).indicator f) :=
    summable_of_ne_finset_zero (s := S) fun x hx => Set.indicator_of_notMem (by simpa using hx) f
  let eCompl : { x : ℕ+ // x ∉ S } ≃ ↥(((S : Set ℕ+)ᶜ : Set ℕ+)) :=
    { toFun := fun x => ⟨x.1, fun hx => x.2 (Finset.mem_coe.mp hx)⟩
      invFun := fun x => ⟨x.1, fun hx => x.2 (Finset.mem_coe.mpr hx)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : Summable (fun x : ↥(((S : Set ℕ+)ᶜ : Set ℕ+)) => f x.1) := by
    rw [← ((pnatShiftEquiv K).trans eCompl).summable_iff]
    exact htail
  have hC : Summable (((S : Set ℕ+)ᶜ : Set ℕ+).indicator f) :=
    summable_subtype_iff_indicator.mp hsub
  refine (hS.add hC).congr fun x => ?_
  by_cases hx : x ∈ (S : Set ℕ+)
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

/-- **Prepending `K` new masks to a `ProfilePackage` (Section 10.1 & Section 11.1)**:
shifts existing indices `l ↦ l + K` and places `K` new masks at indices `1, ..., K`, giving exact
budget `∑_{r : Fin K} (4 * (r + 1))^{24} * cNew r + (K + 1)^{24} * B_old`! -/
def ProfilePackage.prepend {n K : ℕ} {B_old B_new : ℝ} (P : ProfilePackage n B_old)
    (zNew : Fin K → Fin n → ℝ) (γNew : Fin K → ℝ → ℝ) (mNew cNew : Fin K → ℝ)
    (hzNew : ∀ r j, |zNew r j| ≤ 1)
    (hγ0New : ∀ r, γNew r 0 = 0) (hγ1New : ∀ r, γNew r 1 = 0)
    (hmNew : ∀ r, max 1 ((Finset.univ.filter fun j : Fin n => zNew r j ≠ 0).card : ℝ) ≤ mNew r)
    (hcNew_nn : ∀ r, 0 ≤ cNew r)
    (hγNew_bd : ∀ (r : Fin K) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      |γNew r b - γNew r a| ≤ cNew r * (b - a) * min 1 ((mNew r * (b - a)) ^ (-3 / 4 : ℝ)))
    (hbudget : (∑ r : Fin K, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r) +
        ((K + 1 : ℕ) : ℝ) ^ 24 * B_old ≤ B_new) :
    ProfilePackage n B_new where
  z := fun l j => if h : l.1 ≤ K then zNew ⟨l.1 - 1, by have := l.2; omega⟩ j else P.z ⟨l.1 - K, by omega⟩ j
  γ := fun l x => if h : l.1 ≤ K then γNew ⟨l.1 - 1, by have := l.2; omega⟩ x else P.γ ⟨l.1 - K, by omega⟩ x
  m_l := fun l => if h : l.1 ≤ K then mNew ⟨l.1 - 1, by have := l.2; omega⟩ else P.m_l ⟨l.1 - K, by omega⟩
  c_l := fun l => if h : l.1 ≤ K then cNew ⟨l.1 - 1, by have := l.2; omega⟩ else P.c_l ⟨l.1 - K, by omega⟩
  hz := fun l j => by split_ifs with h; exact hzNew _ j; exact P.hz _ j
  hγ0 := fun l => by split_ifs with h; exact hγ0New _; exact P.hγ0 _
  hγ1 := fun l => by split_ifs with h; exact hγ1New _; exact P.hγ1 _
  hm_ge := fun l => by
    split_ifs with h
    · simpa [h] using hmNew ⟨l.1 - 1, by have := l.2; omega⟩
    · simpa [h] using P.hm_ge ⟨l.1 - K, by omega⟩
  hc_nn := fun l => by split_ifs with h; exact hcNew_nn _; exact P.hc_nn _
  hγ_bound := fun l a b ha hab hb => by
    split_ifs with h
    · exact hγNew_bd _ a b ha hab hb
    · exact P.hγ_bound _ a b ha hab hb
  hc_sum := by
    let f : ℕ+ → ℝ := fun l => (4 * (l.1 : ℝ)) ^ 24 * (if h : l.1 ≤ K then cNew ⟨l.1 - 1, by have := l.2; omega⟩ else P.c_l ⟨l.1 - K, by omega⟩)
    refine summable_of_pnatShift K f ?_
    refine Summable.of_nonneg_of_le (fun l => by
      dsimp only [f]; rw [dite_eq_right (by have := l.2; omega)]
      exact mul_nonneg (by positivity) (P.hc_nn _))
      (fun l => ?_) (P.hc_sum.mul_left (((K + 1 : ℕ) : ℝ) ^ 24))
    dsimp only [f]
    rw [dite_eq_right (by have := l.2; omega)]
    have hsub : (⟨l.1 + K - K, by have := l.2; omega⟩ : ℕ+) = l := Subtype.ext (by dsimp only; omega)
    rw [hsub]
    have hle : (4 * ((l.1 + K : ℕ) : ℝ)) ^ 24 ≤ ((K + 1 : ℕ) : ℝ) ^ 24 * (4 * (l.1 : ℝ)) ^ 24 := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 24
      have hl1 : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      push_cast; nlinarith only [hl1, hK0]
    exact (mul_le_mul_of_nonneg_right hle (P.hc_nn l)).trans_eq (by ring)
  hc_le := by
    let f : ℕ+ → ℝ := fun l => (4 * (l.1 : ℝ)) ^ 24 * (if h : l.1 ≤ K then cNew ⟨l.1 - 1, by have := l.2; omega⟩ else P.c_l ⟨l.1 - K, by omega⟩)
    have hterm : ∀ l : ℕ+, f ⟨l.1 + K, by have := l.2; omega⟩ ≤ ((K + 1 : ℕ) : ℝ) ^ 24 * ((4 * (l.1 : ℝ)) ^ 24 * P.c_l l) := fun l => by
      dsimp only [f]; rw [dite_eq_right (by have := l.2; omega)]
      have hsub : (⟨l.1 + K - K, by have := l.2; omega⟩ : ℕ+) = l := Subtype.ext (by dsimp only; omega)
      rw [hsub]
      have hle : (4 * ((l.1 + K : ℕ) : ℝ)) ^ 24 ≤ ((K + 1 : ℕ) : ℝ) ^ 24 * (4 * (l.1 : ℝ)) ^ 24 := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 24
        have hl1 : (1 : ℝ) ≤ (l.1 : ℝ) := by exact_mod_cast l.2
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        push_cast; nlinarith only [hl1, hK0]
      exact (mul_le_mul_of_nonneg_right hle (P.hc_nn l)).trans_eq (by ring)
    have hsum_t : Summable (fun l : ℕ+ => f ⟨l.1 + K, by have := l.2; omega⟩) :=
      Summable.of_nonneg_of_le (fun l => by dsimp only [f]; rw [dite_eq_right (by have := l.2; omega)]; exact mul_nonneg (by positivity) (P.hc_nn _))
        hterm (P.hc_sum.mul_left (((K + 1 : ℕ) : ℝ) ^ 24))
    have hsum_all : Summable f := summable_of_pnatShift K f hsum_t
    rw [← Summable.sum_add_tsum_subtype_compl hsum_all (pnatHeadFinset K)]
    have hhead : ∑ l ∈ pnatHeadFinset K, f l = ∑ r : Fin K, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r := by
      have himg : ∑ l ∈ pnatHeadFinset K, f l = ∑ r : Fin K, f ⟨r.1 + 1, by omega⟩ :=
        Finset.sum_image (g := fun r : Fin K => (⟨r.1 + 1, by omega⟩ : ℕ+))
          (fun a _ b _ h => Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega))
      rw [himg]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [f]; rw [dite_eq_left (by omega)]
      congr 1
    have htail_eq : ∑' x : { x : ℕ+ // x ∉ pnatHeadFinset K }, f x.1 = ∑' l : ℕ+, f ⟨l.1 + K, by have := l.2; omega⟩ :=
      (Equiv.tsum_eq (pnatShiftEquiv K) (fun x => f x.1)).symm
    have htail_le : ∑' l : ℕ+, f ⟨l.1 + K, by have := l.2; omega⟩ ≤ ((K + 1 : ℕ) : ℝ) ^ 24 * B_old := by
      calc ∑' l : ℕ+, f ⟨l.1 + K, by have := l.2; omega⟩
          ≤ ∑' l : ℕ+, ((K + 1 : ℕ) : ℝ) ^ 24 * ((4 * (l.1 : ℝ)) ^ 24 * P.c_l l) :=
            Summable.tsum_le_tsum hterm hsum_t (P.hc_sum.mul_left _)
        _ = ((K + 1 : ℕ) : ℝ) ^ 24 * ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * P.c_l l := tsum_mul_left
        _ ≤ ((K + 1 : ℕ) : ℝ) ^ 24 * B_old := mul_le_mul_of_nonneg_left P.hc_le (by positivity)
    rw [hhead, htail_eq]; linarith only [htail_le, hbudget]

lemma ProfilePackage.prepend_eval {n K : ℕ} {B_old B_new : ℝ} (P : ProfilePackage n B_old)
    (zNew : Fin K → Fin n → ℝ) (γNew : Fin K → ℝ → ℝ) (mNew cNew : Fin K → ℝ)
    (hzNew : ∀ r j, |zNew r j| ≤ 1)
    (hγ0New : ∀ r, γNew r 0 = 0) (hγ1New : ∀ r, γNew r 1 = 0)
    (hmNew : ∀ r, max 1 ((Finset.univ.filter fun j : Fin n => zNew r j ≠ 0).card : ℝ) ≤ mNew r)
    (hcNew_nn : ∀ r, 0 ≤ cNew r)
    (hγNew_bd : ∀ (r : Fin K) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      |γNew r b - γNew r a| ≤ cNew r * (b - a) * min 1 ((mNew r * (b - a)) ^ (-3 / 4 : ℝ)))
    (hbudget : (∑ r : Fin K, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r) +
        ((K + 1 : ℕ) : ℝ) ^ 24 * B_old ≤ B_new)
    (j : Fin n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (P.prepend zNew γNew mNew cNew hzNew hγ0New hγ1New hmNew hcNew_nn hγNew_bd hbudget).eval j x =
      P.eval j x + ∑ r : Fin K, zNew r j * γNew r x := by
  let Q := P.prepend zNew γNew mNew cNew hzNew hγ0New hγ1New hmNew hcNew_nn hγNew_bd hbudget
  unfold ProfilePackage.eval
  have hsumQ := Q.summable_term j hx0 hx1
  rw [← Summable.sum_add_tsum_subtype_compl hsumQ (pnatHeadFinset K)]
  have hhead : ∑ l ∈ pnatHeadFinset K, Q.z l j * Q.γ l x = ∑ r : Fin K, zNew r j * γNew r x := by
    have himg : ∑ l ∈ pnatHeadFinset K, Q.z l j * Q.γ l x =
        ∑ r : Fin K, Q.z ⟨r.1 + 1, by omega⟩ j * Q.γ ⟨r.1 + 1, by omega⟩ x :=
      Finset.sum_image (g := fun r : Fin K => (⟨r.1 + 1, by omega⟩ : ℕ+))
        (fun a _ b _ h => Fin.ext (by have := congrArg Subtype.val h; dsimp only at this; omega))
    rw [himg]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Q, ProfilePackage.prepend]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    congr 1
  have htail : ∑' y : { x : ℕ+ // x ∉ pnatHeadFinset K }, Q.z y.1 j * Q.γ y.1 x = ∑' l : ℕ+, P.z l j * P.γ l x := by
    rw [← Equiv.tsum_eq (pnatShiftEquiv K) (fun y => Q.z y.1 j * Q.γ y.1 x)]
    refine tsum_congr fun l => ?_
    have hval : (pnatShiftEquiv K l).1 = ⟨l.1 + K, by have := l.2; omega⟩ := rfl
    rw [hval]; dsimp only [Q, ProfilePackage.prepend]
    rw [dite_eq_right (by have := l.2; omega), dite_eq_right (by have := l.2; omega)]
    have hsub : (⟨l.1 + K - K, by have := l.2; omega⟩ : ℕ+) = l := Subtype.ext (by dsimp only; omega)
    rw [hsub]
  rw [hhead, htail]; ring

/-- Shifted periodic hat interpolation `c(t) - c(0)` for nodal vector `c : Fin (2 ^ j) → ℝ` (Section 10.1 & 12.1):
vanishes at `0` and `1`, is affine on every `2^{-j}` cell, has oscillation `≤ 2 * P`, and Lipschitz constant `≤ 2 * 2^j * P`! -/
noncomputable def hatCtrlScalar (j : ℕ) (c : Fin (2 ^ j) → ℝ) (t : ℝ) : ℝ :=
  ∑ r : Fin (2 ^ j), hatWeight j t r * (c r - c ⟨0, pow_pos (by decide) j⟩)

lemma hatCtrlScalar_zero (j : ℕ) (c : Fin (2 ^ j) → ℝ) : hatCtrlScalar j c 0 = 0 := by
  unfold hatCtrlScalar hatWeight
  have hl : leftCellIdx j 0 = ⟨0, pow_pos (by decide) j⟩ := by ext; simp [leftCellIdx]
  have hf : cellFrac j 0 = 0 := by simp [cellFrac]
  simp [hl, hf]

lemma hatCtrlScalar_one (j : ℕ) (c : Fin (2 ^ j) → ℝ) : hatCtrlScalar j c 1 = 0 := by
  unfold hatCtrlScalar hatWeight
  have hl : leftCellIdx j 1 = ⟨0, pow_pos (by decide) j⟩ := by ext; simp [leftCellIdx]
  have hf : cellFrac j 1 = 0 := by simp [cellFrac]
  simp [hl, hf]

lemma hatCtrlScalar_eq_hatInterp (j : ℕ) (c : Fin (2 ^ j) → ℝ) (t : ℝ) :
    hatCtrlScalar j c t =
      (1 - cellFrac j t) * (c (leftCellIdx j t) - c ⟨0, pow_pos (by decide) j⟩) +
      cellFrac j t * (c (rightCellIdx j t) - c ⟨0, pow_pos (by decide) j⟩) := by
  unfold hatCtrlScalar hatWeight
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma hatCtrlScalar_eq_on_cell (j : ℕ) (c : Fin (2 ^ j) → ℝ) (k : Fin (2 ^ j))
    {t : ℝ} (ht_lo : (k.1 : ℝ) / (2 ^ j : ℝ) ≤ t) (ht_hi : t ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ)) :
    let u := (k.1 : ℝ) / (2 ^ j : ℝ)
    let θ := (t - u) * (2 ^ j : ℝ)
    let kR : Fin (2 ^ j) := ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩
    hatCtrlScalar j c t = (1 - θ) * (c k - c ⟨0, pow_pos (by decide) j⟩) + θ * (c kR - c ⟨0, pow_pos (by decide) j⟩) := by
  intro u θ kR
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hk_lt : (k.1 : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast k.2
  have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast k.2
  rcases eq_or_lt_of_le ht_hi with rfl | hlt
  · have hθ1 : θ = 1 := by dsimp only [θ, u]; push_cast; field_simp [hm.ne']; ring
    rw [hθ1]
    by_cases htop : k.1 + 1 = 2 ^ j
    · have ht1 : ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) = 1 := by rw [htop]; push_cast; exact div_self hm.ne'
      have hkR0 : kR = ⟨0, pow_pos (by decide) j⟩ := Fin.ext (by dsimp only [kR]; rw [htop, Nat.mod_self])
      rw [ht1, hatCtrlScalar_one, hkR0]; ring
    · have hlt2 : k.1 + 1 < 2 ^ j := by have := k.2; omega
      have hnode : ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) = dyadicNode j kR := by
        unfold dyadicNode; dsimp only [kR]; rw [Nat.mod_eq_of_lt hlt2]
      rw [hnode, hatCtrlScalar_eq_hatInterp]
      have hfr : Int.fract (dyadicNode j kR) = dyadicNode j kR :=
        Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr (by exact_mod_cast kR.2)⟩
      have hmul : Int.fract (dyadicNode j kR) * ((2 ^ j : ℕ) : ℝ) = (kR.1 : ℝ) := by
        rw [hfr, dyadicNode]; push_cast; field_simp [hm.ne']
      have hcf : cellFrac j (dyadicNode j kR) = 0 := by unfold cellFrac; rw [hmul]; exact Int.fract_natCast _
      have hl : leftCellIdx j (dyadicNode j kR) = kR := by ext; dsimp only [leftCellIdx]; rw [hmul, Int.floor_natCast]; simp
      rw [hcf, hl]; ring
  · have ht_nn : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) hm.le).trans ht_lo
    have ht_lt1 : t < 1 := hlt.trans_le ((div_le_one hm).mpr hk1_le)
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht_nn, ht_lt1⟩
    have hm_lo : (k.1 : ℝ) ≤ t * (2 ^ j : ℝ) := (div_le_iff₀ hm).mp ht_lo
    have hm_hi : t * (2 ^ j : ℝ) < (k.1 : ℝ) + 1 := by
      have := (lt_div_iff₀ hm).mp hlt; push_cast at this; linarith only [this]
    have hfl : ⌊Int.fract t * ((2 ^ j : ℕ) : ℝ)⌋ = (k.1 : ℤ) := by
      rw [hfr]; push_cast; exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hm_lo, by push_cast; exact hm_hi⟩
    have hl : leftCellIdx j t = k := by ext; dsimp only [leftCellIdx]; rw [hfl]; simp
    have hr : rightCellIdx j t = kR := by ext; dsimp only [rightCellIdx, kR]; rw [hl]
    have hcf : cellFrac j t = θ := by
      unfold cellFrac; rw [Int.fract, hfl, hfr]
      dsimp only [θ, u]; push_cast; field_simp [hm.ne']
    rw [hatCtrlScalar_eq_hatInterp, hl, hr, hcf]

/-- Oscillation and Lipschitz bounds for `hatCtrlScalar j c` when `∀ r, |c r| ≤ P` (`0 ≤ P`). -/
lemma hatCtrlScalar_osc_lip (j : ℕ) (c : Fin (2 ^ j) → ℝ) {P : ℝ} (_hP : 0 ≤ P) (hc : ∀ r, |c r| ≤ P) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤ 2 * P) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤ 2 * (2 ^ j : ℝ) * P * (b - a)) := by
  have hm : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  -- First prove the Lipschitz bound on a single cell `[k / 2^j, (k + 1) / 2^j]`:
  have hcell_lip : ∀ (k : Fin (2 ^ j)) (a b : ℝ),
      (k.1 : ℝ) / (2 ^ j : ℝ) ≤ a → a ≤ b → b ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) →
      |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤ 2 * (2 ^ j : ℝ) * P * (b - a) := fun k a b ha hab hb => by
    rw [hatCtrlScalar_eq_on_cell j c k ha (hab.trans hb), hatCtrlScalar_eq_on_cell j c k (ha.trans hab) hb]
    have hdiff : ((1 - (b - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ)) * (c k - c ⟨0, pow_pos (by decide) j⟩) +
          (b - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) * (c ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩ - c ⟨0, pow_pos (by decide) j⟩)) -
        ((1 - (a - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ)) * (c k - c ⟨0, pow_pos (by decide) j⟩) +
          (a - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) * (c ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩ - c ⟨0, pow_pos (by decide) j⟩)) =
        (c ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩ - c k) * ((2 ^ j : ℝ) * (b - a)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hm.le (by linarith only [hab]))]
    have hcd : |c ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩ - c k| ≤ 2 * P :=
      (abs_sub _ _).trans (by linarith only [hc ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩, hc k])
    exact (mul_le_mul_of_nonneg_right hcd (mul_nonneg hm.le (by linarith only [hab]))).trans_eq (by ring)
  -- Oscillation on `[0, 1]`: each value `hatCtrlScalar j c t` is a convex combination of `c r - c 0`!
  have hosc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤ 2 * P := fun a b _ _ _ => by
    have hshift : ∀ t : ℝ, hatCtrlScalar j c t + c ⟨0, pow_pos (by decide) j⟩ = ∑ r : Fin (2 ^ j), hatWeight j t r * c r := fun t => by
      unfold hatCtrlScalar; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hatWeight_sum_one, one_mul]; ring
    have hbd : ∀ t : ℝ, |∑ r : Fin (2 ^ j), hatWeight j t r * c r| ≤ P := fun t => by
      calc |∑ r : Fin (2 ^ j), hatWeight j t r * c r|
          ≤ ∑ r : Fin (2 ^ j), |hatWeight j t r * c r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin (2 ^ j), hatWeight j t r * P := Finset.sum_le_sum fun r _ => by
            rw [abs_mul, abs_of_nonneg (hatWeight_nonneg j t r)]
            exact mul_le_mul_of_nonneg_left (hc r) (hatWeight_nonneg j t r)
        _ = (∑ r : Fin (2 ^ j), hatWeight j t r) * P := (Finset.sum_mul ..).symm
        _ = P := by rw [hatWeight_sum_one, one_mul]
    have hsub : hatCtrlScalar j c b - hatCtrlScalar j c a =
        (∑ r : Fin (2 ^ j), hatWeight j b r * c r) - (∑ r : Fin (2 ^ j), hatWeight j a r * c r) := by
      linarith only [hshift a, hshift b]
    rw [hsub]; exact (abs_sub _ _).trans (by linarith only [hbd a, hbd b])
  refine ⟨hosc, fun a b ha hab hb => ?_⟩
  -- Global Lipschitz by induction on cell count `k_b - k_a`!
  have hcell_idx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ k : Fin (2 ^ j),
      (k.1 : ℝ) / (2 ^ j : ℝ) ≤ x ∧ x ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) := fun x hx0 hx1 => by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · refine ⟨⟨2 ^ j - 1, Nat.sub_lt (pow_pos (by decide) j) (by omega)⟩, ?_, ?_⟩
      · exact (div_le_one hm).mpr (by exact_mod_cast Nat.sub_le (2 ^ j) 1)
      · have h1 : 2 ^ j - 1 + 1 = 2 ^ j := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
        rw [h1]; push_cast; rw [div_self hm.ne']
    · refine ⟨leftCellIdx j x, ?_⟩
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hlt⟩
      have hk_eq : ((leftCellIdx j x).1 : ℝ) + cellFrac j x = x * (2 ^ j : ℝ) := by
        dsimp only [leftCellIdx, cellFrac]; rw [hfr]
        have hcast : ((Int.toNat ⌊x * ((2 ^ j : ℕ) : ℝ)⌋ : ℕ) : ℝ) = (⌊x * ((2 ^ j : ℕ) : ℝ)⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hx0 (by positivity)))
        rw [hcast]; have := Int.fract_add_floor (x * ((2 ^ j : ℕ) : ℝ)); push_cast at this ⊢; linarith only [this]
      constructor
      · rw [div_le_iff₀ hm]; linarith only [hk_eq, cellFrac_nonneg j x]
      · rw [le_div_iff₀ hm]; push_cast; linarith only [hk_eq, cellFrac_lt_one j x]
  obtain ⟨ka, hka_lo, hka_hi⟩ := hcell_idx a ha (hab.trans hb)
  obtain ⟨kb, hkb_lo, hkb_hi⟩ := hcell_idx b (ha.trans hab) hb
  -- Strong induction on `d := kb.1 - ka.1`:
  have hind : ∀ (d : ℕ) (ka kb : Fin (2 ^ j)) (a b : ℝ),
      kb.1 - ka.1 = d → (ka.1 : ℝ) / (2 ^ j : ℝ) ≤ a → a ≤ ((ka.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) →
      (kb.1 : ℝ) / (2 ^ j : ℝ) ≤ b → b ≤ ((kb.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) → a ≤ b →
      |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤ 2 * (2 ^ j : ℝ) * P * (b - a) := by
    intro d; induction d with
    | zero =>
      intro ka kb a b hd ha1 ha2 hb1 hb2 hab
      by_cases hle : kb.1 ≤ ka.1
      · have hle_r : ((kb.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) ≤ ((ka.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hle 1) hm.le
        exact hcell_lip ka a b ha1 hab (hb2.trans hle_r)
      · omega
    | succ d ih =>
      intro ka kb a b hd ha1 ha2 hb1 hb2 hab
      have hlt : ka.1 < kb.1 := by omega
      let mid : ℝ := ((ka.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ)
      let ka' : Fin (2 ^ j) := ⟨ka.1 + 1, by omega⟩
      have hmid_le_b : mid ≤ b := (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm.le).trans hb1
      have h1 := hcell_lip ka a mid ha1 ha2 le_rfl
      have h2 := ih ka' kb mid b (by dsimp only [ka']; omega) le_rfl
        (div_le_div_of_nonneg_right (by dsimp only [ka']; exact_mod_cast Nat.le_succ _) hm.le) hb1 hb2 hmid_le_b
      have htri : |hatCtrlScalar j c b - hatCtrlScalar j c a| ≤
          |hatCtrlScalar j c b - hatCtrlScalar j c mid| + |hatCtrlScalar j c mid - hatCtrlScalar j c a| := by
        simpa [sub_add_sub_cancel] using abs_add_le (hatCtrlScalar j c b - hatCtrlScalar j c mid) (hatCtrlScalar j c mid - hatCtrlScalar j c a)
      linarith only [htri, h1, h2]
  exact hind (kb.1 - ka.1) ka kb a b rfl hka_lo hka_hi hkb_lo hkb_hi hab

/-- If `j ≤ j'`, then `hatCtrlScalar j c` is **EXACTLY AFFINE** on every `2^{-j'}` cell
`[r / 2^{j'}, (r + 1) / 2^{j'}]`! -/
lemma hatCtrlScalar_affine_on_subcell {j j' : ℕ} (hjj' : j ≤ j') (c : Fin (2 ^ j) → ℝ)
    (r : Fin (2 ^ j')) {t : ℝ}
    (ht_lo : (r.1 : ℝ) / (2 ^ j' : ℝ) ≤ t) (ht_hi : t ≤ ((r.1 + 1 : ℕ) : ℝ) / (2 ^ j' : ℝ)) :
    let u := (r.1 : ℝ) / (2 ^ j' : ℝ)
    let v := ((r.1 + 1 : ℕ) : ℝ) / (2 ^ j' : ℝ)
    let θ := (t - u) / (v - u)
    hatCtrlScalar j c t = (1 - θ) * hatCtrlScalar j c u + θ * hatCtrlScalar j c v := by
  intro u v θ
  let q : ℕ := 2 ^ (j' - j)
  have hq_pos : 0 < q := pow_pos (by decide) _
  have hpow : 2 ^ j * q = 2 ^ j' := by dsimp only [q]; rw [← pow_add, Nat.add_sub_of_le hjj']
  let k : Fin (2 ^ j) := ⟨r.1 / q, (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpow]; exact r.2)⟩
  have hpow_r : (2 ^ j : ℝ) * (q : ℝ) = (2 ^ j' : ℝ) := by exact_mod_cast hpow
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hmj : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hmj' : (0 : ℝ) < (2 ^ j' : ℝ) := by positivity
  have hku : (k.1 : ℝ) / (2 ^ j : ℝ) ≤ u := by
    dsimp only [u, k]; rw [div_le_div_iff₀ hmj hmj', ← hpow_r]
    have hmul : (r.1 / q) * q ≤ r.1 := Nat.div_mul_le_self r.1 q
    have hmul_r : ((r.1 / q : ℕ) : ℝ) * (q : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hmul
    nlinarith only [hmul_r, hmj]
  have hvk : v ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ j : ℝ) := by
    dsimp only [v, k]; rw [div_le_div_iff₀ hmj' hmj, ← hpow_r]
    have hlt : r.1 + 1 ≤ (r.1 / q + 1) * q := Nat.succ_le_of_lt (by rw [mul_comm]; exact Nat.lt_mul_div_succ r.1 hq_pos)
    have hlt_r : ((r.1 + 1 : ℕ) : ℝ) ≤ ((r.1 / q + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hlt
    nlinarith only [hlt_r, hmj]
  have hvu : v - u = 1 / (2 ^ j' : ℝ) := by dsimp only [u, v]; push_cast; field_simp [hmj'.ne']; ring
  have htu_pos : 0 < v - u := by rw [hvu]; positivity
  have hlin : (1 - θ) * u + θ * v = t := by dsimp only [θ]; field_simp [htu_pos.ne']; ring
  rw [hatCtrlScalar_eq_on_cell j c k (hku.trans ht_lo) (ht_hi.trans hvk),
    hatCtrlScalar_eq_on_cell j c k hku ((ht_lo.trans ht_hi).trans hvk),
    hatCtrlScalar_eq_on_cell j c k (hku.trans (ht_lo.trans ht_hi)) hvk]
  have hcomb : (1 - θ) * (u - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) +
      θ * (v - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) = (t - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) := by
    have h0 : (1 - θ) * (u - (k.1 : ℝ) / (2 ^ j : ℝ)) + θ * (v - (k.1 : ℝ) / (2 ^ j : ℝ)) = t - (k.1 : ℝ) / (2 ^ j : ℝ) := by
      linarith only [hlin]
    rw [← add_mul, h0]
  set A := c k - c ⟨0, pow_pos (by decide) j⟩
  set B := c ⟨(k.1 + 1) % 2 ^ j, Nat.mod_lt _ (pow_pos (by decide) j)⟩ - c ⟨0, pow_pos (by decide) j⟩
  have hrhs : (1 - θ) * ((1 - (u - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ)) * A +
        (u - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) * B) +
      θ * ((1 - (v - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ)) * A +
        (v - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) * B) =
      (1 - ((1 - θ) * (u - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) +
        θ * (v - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ))) * A +
      ((1 - θ) * (u - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ) +
        θ * (v - (k.1 : ℝ) / (2 ^ j : ℝ)) * (2 ^ j : ℝ)) * B := by ring
  rw [hrhs, hcomb]

/-- **Centered-piece kink bound (Section 10.2)**:
for ANY `j ≤ j'` (`p = 2^{-j'}`) and interior cut `t_k = k / 2^{j'}` (`1 ≤ k < 2^{j'}`),
`|(1/2) * (hatCtrlScalar j c (t_k - p/2) + hatCtrlScalar j c (t_k + p/2)) - hatCtrlScalar j c t_k| ≤ 2 * (2^j / 2^{j'}) * P`! -/
lemma hatCtrlScalar_centered_kink {j j' : ℕ} (c : Fin (2 ^ j) → ℝ)
    {P : ℝ} (hP : 0 ≤ P) (hc : ∀ r, |c r| ≤ P)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ j') :
    let p : ℝ := (2 : ℝ) ^ (-(j' : ℤ))
    let tk : ℝ := (k : ℝ) * p
    |(1 / 2 : ℝ) * (hatCtrlScalar j c (tk - p / 2) + hatCtrlScalar j c (tk + p / 2)) - hatCtrlScalar j c tk| ≤
      2 * ((2 ^ j : ℝ) * p) * P := by
  intro p tk
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_eq : p = 1 / (2 ^ j' : ℝ) := by dsimp only [p]; rw [zpow_neg, zpow_natCast, one_div]
  have h1 : 0 ≤ tk - p / 2 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [tk]; nlinarith only [hk_r, hp_pos]
  have h2 : tk + p / 2 ≤ 1 := by
    have hk_r : (k : ℝ) + 1 ≤ (2 ^ j' : ℝ) := by exact_mod_cast hk2
    have hmul : (2 ^ j' : ℝ) * p = 1 := by rw [hp_eq]; field_simp [(by positivity : (2 ^ j' : ℝ) ≠ 0)]
    dsimp only [tk]; nlinarith only [hk_r, hmul, hp_pos]
  have hlip := (hatCtrlScalar_osc_lip j c hP hc).2
  have hL := hlip (tk - p / 2) tk h1 (by linarith only [hp_pos]) (by linarith only [h2, hp_pos])
  have hR := hlip tk (tk + p / 2) (by linarith only [h1, hp_pos]) (by linarith only [hp_pos]) h2
  have hrew : (1 / 2 : ℝ) * (hatCtrlScalar j c (tk - p / 2) + hatCtrlScalar j c (tk + p / 2)) - hatCtrlScalar j c tk =
      (1 / 2 : ℝ) * (hatCtrlScalar j c (tk + p / 2) - hatCtrlScalar j c tk) -
      (1 / 2 : ℝ) * (hatCtrlScalar j c tk - hatCtrlScalar j c (tk - p / 2)) := by ring
  rw [hrew]
  calc |(1 / 2 : ℝ) * (hatCtrlScalar j c (tk + p / 2) - hatCtrlScalar j c tk) -
        (1 / 2 : ℝ) * (hatCtrlScalar j c tk - hatCtrlScalar j c (tk - p / 2))|
      ≤ |(1 / 2 : ℝ) * (hatCtrlScalar j c (tk + p / 2) - hatCtrlScalar j c tk)| +
        |(1 / 2 : ℝ) * (hatCtrlScalar j c tk - hatCtrlScalar j c (tk - p / 2))| := abs_sub _ _
    _ = (1 / 2 : ℝ) * |hatCtrlScalar j c (tk + p / 2) - hatCtrlScalar j c tk| +
        (1 / 2 : ℝ) * |hatCtrlScalar j c tk - hatCtrlScalar j c (tk - p / 2)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (2 * (2 ^ j : ℝ) * P * (p / 2)) + (1 / 2 : ℝ) * (2 * (2 ^ j : ℝ) * P * (p / 2)) := by
        have hR' : |hatCtrlScalar j c (tk + p / 2) - hatCtrlScalar j c tk| ≤ 2 * (2 ^ j : ℝ) * P * (p / 2) := by
          simpa [add_sub_cancel_left] using hR
        have hL' : |hatCtrlScalar j c tk - hatCtrlScalar j c (tk - p / 2)| ≤ 2 * (2 ^ j : ℝ) * P * (p / 2) := by
          simpa [sub_sub_cancel] using hL
        exact add_le_add (mul_le_mul_of_nonneg_left hR' (by norm_num)) (mul_le_mul_of_nonneg_left hL' (by norm_num))
    _ = ((2 ^ j : ℝ) * p) * P := by ring
    _ ≤ 2 * ((2 ^ j : ℝ) * p) * P := by
        have hnn : 0 ≤ ((2 ^ j : ℝ) * p) * P := mul_nonneg (mul_nonneg (by positivity) hp_pos.le) hP
        linarith only [hnn]

/-- **Action-modified profiles (`eq:slopes`, Section 10.1)**:
given incoming profiles `q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ))`, a map `R' : Matrix (Fin n) (Fin data.k) ℝ`
supported on `data.groupOf j = data.blockOf b` with `|R' j b| ≤ 2 * ρ_{blockOf b}`, and `N_act ≤ 64 * q`
dyadic nodal controls `(j_α, c_α)` (`|c_α r b| ≤ (bandT q)^{100}`, `n_i * 2^{-j_α} ≥ M^{1000}` whenever `c_α` is
nonzero on block `b` of group `i`), prepending the `data.k` summed block masks yields
`qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ))` with
`qTilde.eval j t = q_in.eval j t + ∑ α, ∑ b, R' j b * hatCtrlScalar (j_α) (fun r => c_α r b) t`! -/
theorem band_action_modified_profiles {q n N_act : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ α r b, |cAct α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_mesh : ∀ α b, (∃ r, cAct α r b ≠ 0) →
      (bandM q) ^ (1000 : ℝ) ≤ (data.nPre (data.blockOf b) : ℝ) * (2 : ℝ) ^ (-(jAct α : ℤ))) :
    ∃ qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)),
      ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
        qTilde.eval j x = q_in.eval j x +
          ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x := by
  classical
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    have hL := bandL_ge_10_pow_100 hq; unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  -- Normalize each block `b : Fin data.k` by `scale b = 8 * √q * P / n_{blockOf b}`!
  let scale : Fin data.k → ℝ := fun b => 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ)
  have hscale_pos : ∀ b, 0 < scale b := fun b => by
    have hni : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    dsimp only [scale, bandP]; positivity
  let zNew : Fin data.k → Fin n → ℝ := fun b j => R' j b / scale b
  let γNew : Fin data.k → ℝ → ℝ := fun b x =>
    scale b * ∑ α : Fin N_act, hatCtrlScalar (jAct α) (fun r => cAct α r b) x
  let mNew : Fin data.k → ℝ := fun b => 2 * (data.nPre (data.blockOf b) : ℝ)
  -- `osc_b ≤ 128 q * T^{100} * scale b`, `L_b ≤ 128 q * T^{100} * (8 √q M^2) * M^{-1000} ≤ M^{-990}`!
  let L_bnd : ℝ := (bandM q) ^ (-990 : ℝ)
  let cNew : Fin data.k → ℝ := fun b =>
    max L_bnd ((L_bnd * (mNew b) ^ 3 * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ^ 3) ^ (1 / 4 : ℝ))
  have hzNew : ∀ b j, |zNew b j| ≤ 1 := fun b j => by
    dsimp only [zNew]; rw [abs_div, abs_of_pos (hscale_pos b), div_le_one (hscale_pos b)]; exact hR'_entry j b
  have hγ0New : ∀ b, γNew b 0 = 0 := fun b => by simp [γNew, hatCtrlScalar_zero]
  have hγ1New : ∀ b, γNew b 1 = 0 := fun b => by simp [γNew, hatCtrlScalar_one]
  have hmNew_ge : ∀ b, max 1 ((Finset.univ.filter fun j : Fin n => zNew b j ≠ 0).card : ℝ) ≤ mNew b := fun b => by
    have hni1 : (1 : ℝ) ≤ (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    refine max_le (by dsimp only [mNew]; linarith only [hni1]) ?_
    have hsub : (Finset.univ.filter fun j : Fin n => zNew b j ≠ 0) ⊆ Finset.univ.filter fun j : Fin n => data.groupOf j = data.blockOf b := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hne; exact hj (by dsimp only [zNew]; rw [hR'_diag j b hne, zero_div])
    have hcard := Finset.card_le_card hsub
    have hbd := (data.nPre_card_bounds (data.blockOf b)).2
    rw [data.grpCard_eq] at hbd
    exact (by exact_mod_cast hcard : ((Finset.univ.filter fun j : Fin n => zNew b j ≠ 0).card : ℝ) ≤ _).trans hbd
  -- Key parameter bound: `128 * q * 8 * √q * M^2 * T^{100} ≤ M^4`!
  have hfac_M4 : 128 * (q : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ) ≤ (bandM q) ^ (4 : ℝ) := by
    have h1024 : (1024 : ℝ) ≤ (q : ℝ) := by
      have hL := bandL_ge_two_pow_30 hq
      have h2 : (11 : ℝ) ≤ (bandL q : ℝ) - 2 := by
        have : (13 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 13 ≤ 2 ^ 30).trans hL)
        linarith only [this]
      exact (by norm_num : (1024 : ℝ) ≤ (2 : ℝ) ^ (11 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
    have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [h1024]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hq1])).trans_eq (Real.sqrt_sq hq_pos.le)
    have hq3T : (q : ℝ) ^ (3 : ℝ) ≤ bandT q := hHier.1 3 (by norm_num) (by norm_num)
    have hT101M : (bandT q) ^ (101 : ℝ) ≤ bandM q := hHier.2.1 101 (by norm_num) (by norm_num)
    have hM34 : (bandM q) ^ (3 : ℝ) ≤ (bandM q) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have hrew : 128 * (q : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ) =
        1024 * (q : ℝ) * Real.sqrt (q : ℝ) * (bandT q) ^ (100 : ℝ) * (bandM q) ^ (2 : ℕ) := by
      dsimp only [bandP]; ring
    rw [hrew]
    calc 1024 * (q : ℝ) * Real.sqrt (q : ℝ) * (bandT q) ^ (100 : ℝ) * (bandM q) ^ (2 : ℕ)
        ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * (bandT q) ^ (100 : ℝ) * (bandM q) ^ (2 : ℕ) := by
          have h1 : 1024 * (q : ℝ) * Real.sqrt (q : ℝ) ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1024 hq_pos.le) hrt (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (3 : ℝ) * (bandT q) ^ (100 : ℝ) * (bandM q) ^ (2 : ℕ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ bandT q * (bandT q) ^ (100 : ℝ) * (bandM q) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq3T (by positivity)) (by positivity)
      _ = (bandT q) ^ (101 : ℝ) * (bandM q) ^ (2 : ℕ) := by
          have : bandT q * (bandT q) ^ (100 : ℝ) = (bandT q) ^ (101 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
            rw [← Real.rpow_add hT_pos]; congr 1; norm_num
          rw [this]
      _ ≤ bandM q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT101M (by positivity)
      _ = (bandM q) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (bandM q) ^ (4 : ℝ) := hM34
  have hγNew_bd : ∀ (b : Fin data.k) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 →
      |γNew b y - γNew b x| ≤ cNew b * (y - x) * min 1 ((mNew b * (y - x)) ^ (-3 / 4 : ℝ)) := fun b x y hx hxy hy => by
    have hN_r : (N_act : ℝ) ≤ 64 * (q : ℝ) := by exact_mod_cast hN_act
    have hni_pos : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    have hLip : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 → |γNew b b₁ - γNew b a₁| ≤ L_bnd * (b₁ - a₁) := fun a₁ b₁ ha₁ hab₁ hb₁ => by
      have hrew : γNew b b₁ - γNew b a₁ =
          scale b * ∑ α : Fin N_act, (hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁) := by
        dsimp only [γNew]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, abs_mul, abs_of_pos (hscale_pos b)]
      have hsum_le : |∑ α : Fin N_act, (hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁)| ≤
          (N_act : ℝ) * (2 * ((data.nPre (data.blockOf b) : ℝ) * (bandM q) ^ (-1000 : ℝ)) * (bandT q) ^ (100 : ℝ) * (b₁ - a₁)) := by
        calc _ ≤ ∑ α : Fin N_act, |hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _α : Fin N_act, 2 * ((data.nPre (data.blockOf b) : ℝ) * (bandM q) ^ (-1000 : ℝ)) * (bandT q) ^ (100 : ℝ) * (b₁ - a₁) := by
              refine Finset.sum_le_sum fun α _ => ?_
              by_cases hnz : ∃ r, cAct α r b ≠ 0
              · have h1 := (hatCtrlScalar_osc_lip (jAct α) (fun r => cAct α r b) (by positivity) (fun r => hcAct_bd α r b)).2 a₁ b₁ ha₁ hab₁ hb₁
                have hmesh := hAct_mesh α b hnz
                have h2j : (2 ^ jAct α : ℝ) ≤ (data.nPre (data.blockOf b) : ℝ) * (bandM q) ^ (-1000 : ℝ) := by
                  have hsp : (2 : ℝ) ^ (-(jAct α : ℤ)) = ((2 ^ jAct α : ℝ))⁻¹ := by rw [zpow_neg, zpow_natCast]
                  rw [hsp] at hmesh
                  have hm1 := mul_le_mul_of_nonneg_right hmesh (by positivity : (0 : ℝ) ≤ (2 ^ jAct α : ℝ) * (bandM q) ^ (-1000 : ℝ))
                  have hL : (bandM q) ^ (1000 : ℝ) * ((2 ^ jAct α : ℝ) * (bandM q) ^ (-1000 : ℝ)) = (2 ^ jAct α : ℝ) := by
                    calc _ = ((bandM q) ^ (1000 : ℝ) * (bandM q) ^ (-1000 : ℝ)) * (2 ^ jAct α : ℝ) := by ring
                      _ = (bandM q) ^ (0 : ℝ) * (2 ^ jAct α : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
                      _ = (2 ^ jAct α : ℝ) := by simp
                  have hR : (data.nPre (data.blockOf b) : ℝ) * ((2 ^ jAct α : ℝ))⁻¹ * ((2 ^ jAct α : ℝ) * (bandM q) ^ (-1000 : ℝ)) =
                      (data.nPre (data.blockOf b) : ℝ) * (bandM q) ^ (-1000 : ℝ) := by
                    field_simp [(by positivity : (2 ^ jAct α : ℝ) ≠ 0)]
                  linarith only [hm1, hL, hR]
                exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j (by norm_num)) (by positivity)) (by linarith only [hab₁]))
              · push Not at hnz
                have h0 : ∀ t, hatCtrlScalar (jAct α) (fun r => cAct α r b) t = 0 := fun t => by simp [hatCtrlScalar, hnz]
                rw [h0, h0, sub_self, abs_zero]; exact mul_nonneg (by positivity) (by linarith only [hab₁])
          _ = _ := by simp
      calc scale b * |∑ α : Fin N_act, (hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁)|
          ≤ scale b * ((N_act : ℝ) * (2 * ((data.nPre (data.blockOf b) : ℝ) * (bandM q) ^ (-1000 : ℝ)) * (bandT q) ^ (100 : ℝ) * (b₁ - a₁))) :=
            mul_le_mul_of_nonneg_left hsum_le (hscale_pos b).le
        _ = (2 * (N_act : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ)) * (bandM q) ^ (-1000 : ℝ) * (b₁ - a₁) := by
            dsimp only [scale]; field_simp [hni_pos.ne']
        _ ≤ (128 * (q : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ)) * (bandM q) ^ (-1000 : ℝ) * (b₁ - a₁) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith only [hab₁])
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hN_r]) (by dsimp only [bandP]; positivity)) (by positivity)
        _ ≤ (bandM q) ^ (4 : ℝ) * (bandM q) ^ (-1000 : ℝ) * (b₁ - a₁) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_M4 (by positivity)) (by linarith only [hab₁])
        _ = (bandM q) ^ (-996 : ℝ) * (b₁ - a₁) := by rw [← Real.rpow_add hM_pos]; congr 2; norm_num
        _ ≤ L_bnd * (b₁ - a₁) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)) (by linarith only [hab₁])
    have hOsc : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 1 →
        |γNew b b₁ - γNew b a₁| ≤ scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ)) := fun a₁ b₁ ha₁ hab₁ hb₁ => by
      have hrew : γNew b b₁ - γNew b a₁ =
          scale b * ∑ α : Fin N_act, (hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁) := by
        dsimp only [γNew]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, abs_mul, abs_of_pos (hscale_pos b)]
      refine mul_le_mul_of_nonneg_left ?_ (hscale_pos b).le
      calc |∑ α : Fin N_act, _| ≤ ∑ α : Fin N_act, |hatCtrlScalar (jAct α) (fun r => cAct α r b) b₁ - hatCtrlScalar (jAct α) (fun r => cAct α r b) a₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin N_act, 2 * (bandT q) ^ (100 : ℝ) :=
            Finset.sum_le_sum fun α _ => (hatCtrlScalar_osc_lip (jAct α) (fun r => cAct α r b) (by positivity) (fun r => hcAct_bd α r b)).1 a₁ b₁ ha₁ hab₁ hb₁
        _ = 2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ) := by simp; ring
    have hm1 : 1 ≤ mNew b := (le_max_left _ _).trans (hmNew_ge b)
    exact eq_oscillation (by dsimp only [L_bnd]; positivity) (by have := hscale_pos b; positivity) hm1 hLip hOsc x y hx hxy hy
  -- Bound each `cNew b ≤ M^{-240}`, then total budget `≤ M^{-200}`!
  have hcNew_le : ∀ b : Fin data.k, cNew b ≤ (bandM q) ^ (-240 : ℝ) := fun b => by
    have hni_pos : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    have hN_r : (N_act : ℝ) ≤ 64 * (q : ℝ) := by exact_mod_cast hN_act
    have hmo : mNew b * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ≤ (bandM q) ^ (5 : ℝ) := by
      have hrew : mNew b * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) =
          2 * (2 * (N_act : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ)) := by
        dsimp only [mNew, scale]; field_simp [hni_pos.ne']
      rw [hrew]
      have h2M : 2 * (bandM q) ^ (4 : ℝ) ≤ (bandM q) ^ (5 : ℝ) := by
        have hM2 : (2 : ℝ) ≤ bandM q := by
          unfold bandM; have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq))
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hL1
        have hm := mul_le_mul_of_nonneg_right hM2 (by positivity : (0 : ℝ) ≤ (bandM q) ^ (4 : ℝ))
        have hadd : bandM q * (bandM q) ^ (4 : ℝ) = (bandM q) ^ (5 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (bandM q)]
          rw [← Real.rpow_add hM_pos]; congr 1; norm_num
        exact hm.trans_eq hadd
      have h1 : 2 * (N_act : ℝ) * (8 * Real.sqrt (q : ℝ) * bandP q) * (bandT q) ^ (100 : ℝ) ≤ (bandM q) ^ (4 : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hN_r]) (by dsimp only [bandP]; positivity)) (by positivity)).trans hfac_M4
      linarith only [h1, h2M]
    dsimp only [cNew]
    refine max_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)) ?_
    have hprod : L_bnd * (mNew b) ^ 3 * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ^ 3 ≤ (bandM q) ^ (-975 : ℝ) := by
      have hcube : (mNew b) ^ 3 * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ^ 3 ≤ (bandM q) ^ (15 : ℝ) := by
        rw [← mul_pow]
        calc _ ≤ ((bandM q) ^ (5 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by have := hscale_pos b; dsimp only [mNew]; positivity) hmo 3
          _ = (bandM q) ^ (15 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; norm_num
      calc L_bnd * (mNew b) ^ 3 * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ^ 3
          = (bandM q) ^ (-990 : ℝ) * ((mNew b) ^ 3 * (scale b * (2 * (N_act : ℝ) * (bandT q) ^ (100 : ℝ))) ^ 3) := by dsimp only [L_bnd]; ring
        _ ≤ (bandM q) ^ (-990 : ℝ) * (bandM q) ^ (15 : ℝ) := mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = (bandM q) ^ (-975 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    calc _ ≤ ((bandM q) ^ (-975 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by have := hscale_pos b; dsimp only [L_bnd, mNew]; positivity) hprod (by norm_num)
      _ = (bandM q) ^ (-975 / 4 : ℝ) := by rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
      _ ≤ (bandM q) ^ (-240 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
  have hbudget : (∑ r : Fin data.k, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r) +
      ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandD q) ^ (-100 : ℝ) ≤ (bandM q) ^ (-200 : ℝ) := by
    have hq_big : (16 : ℝ) ≤ (q : ℝ) := by
      have hL := bandL_ge_two_pow_30 hq
      have h2 : (4 : ℝ) ≤ (bandL q : ℝ) - 2 := by
        have : (6 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 6 ≤ 2 ^ 30).trans hL)
        linarith only [this]
      exact (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
    have hhead : ∑ r : Fin data.k, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r ≤ (1 / 2 : ℝ) * (bandM q) ^ (-200 : ℝ) := by
      have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
      have hterm : ∀ r : Fin data.k, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r ≤ (16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-240 : ℝ) := fun r => by
        have hr : 4 * ((r.1 + 1 : ℕ) : ℝ) ≤ 16 * (q : ℝ) := by
          have : r.1 + 1 ≤ 2 * q := by omega
          have : ((r.1 + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast this
          linarith only [this, hq_pos]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr 24) (hcNew_le r)
          (le_trans (by dsimp only [L_bnd]; positivity) (le_max_left _ _)) (by positivity)
      have h2qM : 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24 ≤ (bandM q) ^ (40 : ℝ) := by
        have h1 : 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24 ≤ (q : ℝ) ^ (50 : ℝ) := by
          have h16 : 16 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
          have h4 : 4 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
          calc 4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24
              ≤ (q : ℝ) ^ (2 : ℕ) * ((q : ℝ) ^ (2 : ℕ)) ^ 24 := mul_le_mul h4 (pow_le_pow_left₀ (by positivity) h16 24) (by positivity) (by positivity)
            _ = (q : ℝ) ^ (50 : ℕ) := by rw [← pow_mul, ← pow_add]
            _ = (q : ℝ) ^ (50 : ℝ) := (Real.rpow_natCast _ _).symm
        have hq50M : (q : ℝ) ^ (50 : ℝ) ≤ bandM q :=
          (hHier.1 50 (by norm_num) (by norm_num)).trans (by simpa using hHier.2.1 1 (by norm_num) (by norm_num))
        exact h1.trans (hq50M.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
      calc ∑ r : Fin data.k, (4 * ((r.1 + 1 : ℕ) : ℝ)) ^ 24 * cNew r
          ≤ ∑ _r : Fin data.k, (16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-240 : ℝ) := Finset.sum_le_sum fun r _ => hterm r
        _ = (data.k : ℝ) * ((16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-240 : ℝ)) := by simp
        _ ≤ (2 * (q : ℝ)) * ((16 * (q : ℝ)) ^ 24 * (bandM q) ^ (-240 : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_r (by positivity)
        _ = (1 / 2 : ℝ) * (4 * (q : ℝ) * (16 * (q : ℝ)) ^ 24) * (bandM q) ^ (-240 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (bandM q) ^ (40 : ℝ) * (bandM q) ^ (-240 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2qM (by norm_num)) (by positivity)
        _ = (1 / 2 : ℝ) * (bandM q) ^ (-200 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
    have htail : ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandD q) ^ (-100 : ℝ) ≤ (1 / 2 : ℝ) * (bandM q) ^ (-200 : ℝ) := by
      have hk1 : ((data.k + 1 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by
        have : data.k + 1 ≤ 4 * q := by omega
        exact_mod_cast this
      have hpow_le : 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (bandM q) ^ (100 : ℝ) := by
        have h1 : 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (q : ℝ) ^ (50 : ℝ) := by
          have h4q : 4 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℕ) := by nlinarith only [hq_big]
          calc 2 * ((data.k + 1 : ℕ) : ℝ) ^ 24 ≤ (q : ℝ) ^ (2 : ℕ) * ((q : ℝ) ^ (2 : ℕ)) ^ 24 :=
                mul_le_mul (by nlinarith only [hq_big]) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hk1.trans h4q) 24) (by positivity) (by positivity)
            _ = (q : ℝ) ^ (50 : ℕ) := by rw [← pow_mul, ← pow_add]
            _ = (q : ℝ) ^ (50 : ℝ) := (Real.rpow_natCast _ _).symm
        exact h1.trans ((hHier.1 50 (by norm_num) (by norm_num)).trans
          ((by simpa using hHier.2.1 1 (by norm_num) (by norm_num) : bandT q ≤ bandM q).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
      have hMD : (bandM q) ^ (3 : ℝ) ≤ bandD q := by
        have hW1 : (1 : ℝ) ≤ (bandW q : ℝ) := by
          have hL_pos : 0 < bandL q := lt_of_lt_of_le (Nat.pow_pos (by decide)) (bandL_ge_two_pow_30 hq)
          unfold bandW; exact_mod_cast Nat.one_le_pow 256 (bandL q) hL_pos
        exact (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [hW1])).trans (hHier.2.2.1 3 (by norm_num) (by norm_num))
      have hDinv : (bandD q) ^ (-100 : ℝ) ≤ (bandM q) ^ (-300 : ℝ) := by
        have h1 : (bandM q) ^ (300 : ℝ) ≤ (bandD q) ^ (100 : ℝ) := by
          calc (bandM q) ^ (300 : ℝ) = ((bandM q) ^ (3 : ℝ)) ^ (100 : ℝ) := by rw [← Real.rpow_mul hM_pos.le]; congr 1; norm_num
            _ ≤ (bandD q) ^ (100 : ℝ) := Real.rpow_le_rpow (by positivity) hMD (by norm_num)
        rw [Real.rpow_neg hD_pos.le, Real.rpow_neg hM_pos.le]
        exact inv_anti₀ (by positivity) h1
      calc ((data.k + 1 : ℕ) : ℝ) ^ 24 * (bandD q) ^ (-100 : ℝ)
          = (1 / 2 : ℝ) * (2 * ((data.k + 1 : ℕ) : ℝ) ^ 24) * (bandD q) ^ (-100 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (bandM q) ^ (100 : ℝ) * (bandM q) ^ (-300 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hDinv (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * (bandM q) ^ (-200 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hM_pos]; congr 2; norm_num
    linarith only [hhead, htail]
  refine ⟨q_in.prepend zNew γNew mNew cNew hzNew hγ0New hγ1New hmNew_ge
    (fun b => le_trans (by dsimp only [L_bnd]; positivity) (le_max_left _ _)) hγNew_bd hbudget,
    fun j x hx0 hx1 => ?_⟩
  rw [ProfilePackage.prepend_eval _ _ _ _ _ _ _ _ _ _ _ _ j hx0 hx1]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [zNew, γNew]
  rw [← mul_assoc, div_mul_cancel₀ _ (hscale_pos b).ne', Finset.mul_sum]

/-! ### Part 4: Empirical Cut Repair (`eq:empirical` and `eq:half`, Section 10.2) -/

/-- Helper: packing the `K_init ≤ 100 * q^2` initial test rows for Section 10.2 (`lem_support` preliminary
assignment on a list `inList_L` of a large band):
- `1`: total count `1`
- `2 .. 1 + data.m`: individual group counts `1_{groupOf j = i}`
- next `data.k`: `Z b j / (4 T √q)`
- next `q`: `E^0 c j`
- next `data.k`: `R' j b / scale b`
- next `data.k`: `|R' j b| / scale b`
- next `data.k * data.k`: `(Z b j / (4 T √q)) * (R' j b' / scale b')`
- next `q * data.k`: `E^0 c j * (R' j b' / scale b')`
- remaining indices `K_init + r`: requested auxiliary row `a_aux r j`! -/
noncomputable def largeBandInitRows {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (a_aux : ℕ+ → Fin n → ℝ) : ℕ+ → Fin n → ℝ := fun p j =>
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
  let scale : Fin data.k → ℝ := fun b => 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ)
  let idx := p.1 - 1
  if idx = 0 then 1
  else if h1 : idx - 1 < data.m then
    if data.groupOf j = ⟨idx - 1, h1⟩ then 1 else 0
  else if h2 : idx - 1 - data.m < data.k then
    data.Z ⟨idx - 1 - data.m, h2⟩ j / Zsc
  else if h3 : idx - 1 - data.m - data.k < q then
    E0 ⟨idx - 1 - data.m - data.k, h3⟩ j
  else if h4 : idx - 1 - data.m - data.k - q < data.k then
    R' j ⟨idx - 1 - data.m - data.k - q, h4⟩ / scale ⟨idx - 1 - data.m - data.k - q, h4⟩
  else if h5 : idx - 1 - data.m - data.k - q - data.k < data.k then
    |R' j ⟨idx - 1 - data.m - data.k - q - data.k, h5⟩| / scale ⟨idx - 1 - data.m - data.k - q - data.k, h5⟩
  else if h6 : idx - 1 - data.m - data.k - q - data.k - data.k < data.k * data.k then
    let t := idx - 1 - data.m - data.k - q - data.k - data.k
    have hk : 0 < data.k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h6; omega
    (data.Z ⟨t / data.k, (Nat.div_lt_iff_lt_mul hk).mpr h6⟩ j / Zsc) *
    (R' j ⟨t % data.k, Nat.mod_lt _ hk⟩ / scale ⟨t % data.k, Nat.mod_lt _ hk⟩)
  else if h7 : idx - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k < q * data.k then
    let t := idx - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k
    have hk : 0 < data.k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h7; omega
    E0 ⟨t / data.k, (Nat.div_lt_iff_lt_mul hk).mpr h7⟩ j *
    (R' j ⟨t % data.k, Nat.mod_lt _ hk⟩ / scale ⟨t % data.k, Nat.mod_lt _ hk⟩)
  else
    let r := idx - (1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k)
    a_aux ⟨r + 1, Nat.succ_pos _⟩ j

/-- Count of initial rows before `a_aux` in `largeBandInitRows`. -/
def largeBandInitCount {q n : ℕ} {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass) : ℕ :=
  1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k

lemma largeBandInitCount_le {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass) :
    largeBandInitCount data ≤ 100 * q ^ 2 := by
  have hq2 := q_pos_of_largeBandDim hq
  have hk_le : data.k ≤ 2 * q := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  have hm_le : data.m ≤ 3 * data.k + 2 := data.m_le
  unfold largeBandInitCount
  have h1 : data.k * data.k ≤ (2 * q) * (2 * q) := Nat.mul_le_mul hk_le hk_le
  have h2 : q * data.k ≤ q * (2 * q) := Nat.mul_le_mul_left q hk_le
  have hq1 : 1 ≤ q := by omega
  nlinarith only [hk_le, hm_le, h1, h2, hq1]

lemma largeBandInitRows_bound {q n : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1) :
    (∀ p j, |largeBandInitRows data R' a_aux p j| ≤ 1) ∧
    (∀ j, largeBandInitRows data R' a_aux 1 j = 1) := by
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hε_pos : 0 < bandEps q := (eq_ranktree_preconds hq).1
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hZ_div : ∀ b j, |data.Z b j / Zsc| ≤ 1 := fun b j => by
    rw [abs_div, abs_of_pos hZsc_pos, div_le_one hZsc_pos]
    have hsq : (data.Z b j) ^ 2 ≤ Zsc ^ 2 := by
      have h1 := Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      exact h1.trans ((data.Z_full_norm j).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
  have hE0_bd : ∀ c j, |data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)| ≤ 1 := fun c j => by
    have hd_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have hsq : (data.E c j) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 := by
      have h1 := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      exact h1.trans ((data.E_norm j).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd_pos.le] at hrt
  have hR_div : ∀ b j, |R' j b / (8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))| ≤ 1 := fun b j => by
    have hni : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    have hs_pos : 0 < 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ) := by unfold bandP bandM; positivity
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]; exact hR'_entry j b
  refine ⟨fun p j => ?_, fun j => by unfold largeBandInitRows; exact ite_eq_left (by decide : (1 : ℕ+).1 - 1 = 0)⟩
  unfold largeBandInitRows; dsimp only
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · exact hZ_div _ j
  · exact hE0_bd _ j
  · exact hR_div _ j
  · rw [abs_div, abs_abs]; simpa [abs_div] using hR_div _ j
  · rw [abs_mul]; exact (mul_le_mul (hZ_div _ j) (hR_div _ j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [abs_mul]; exact (mul_le_mul (hE0_bd _ j) (hR_div _ j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · exact ha_aux _ j

/-- **Empirical Cut Inversion & Repair (`eq:empirical`, `eq:half`, Section 10.2)**:
on a single list `inList_L` (nonempty, size `n_L ≥ 1`) with proper period `p = 2^{-j_p}` (`1 ≤ j_p`),
preliminary marks `tPre` satisfying the `lem_support` error bound `≤ 30004 * 2^{12} * p^{12}` on
`largeBandInitRows`, available blocks `availBlk`, `eq:implement` on `R'`, and `qTilde` from
`band_action_modified_profiles` (`p / h_α ≤ M^{-100}` for active actions):
at EVERY interior cut `t_k = k * p` (`1 ≤ k < 2^{j_p}`), setting `J_k = {j ∈ inList_L | t_k - p/2 < tPre j ≤ t_k + p/2}`:
1. The empirical matrix `A_J = p^{-1} Z_c|_{J_k} R'|_{J_k}` (on `availBlk`) satisfies `eq:empirical`:
   `l2Norm ((A_J - 1) u) + l2Norm ((p^{-1} E^0|_{J_k} R'|_{J_k}) u) ≤ M^{-80} * l2Norm u` and
   `p^{-1} * ∑_{j ∈ J_k} |∑_{b ∈ availBlk} R' j b * u b| ≤ q^3 * l2Norm u`!
2. The cut deficit `Δ` on `availBlk` has `l2Norm Δ ≤ T^3`!
3. `ξ j = 1/2 + p^{-1} (R'|_{J_k} A_J^{-1} Δ)_j` (`eq:half`) satisfies:
   - `∀ j ∈ J_k, |ξ j - 1/2| ≤ M^{-90}` (hence `1/4 ≤ ξ j ≤ 3/4`),
   - `∑_{j ∈ J_k} |ξ j - 1/2| ≤ T^4`,
   - `l2Norm (fun c => ∑_{j ∈ J_k} (ξ j - 1/2) * E^0 c j) ≤ M^{-70}`,
   - Exact `Z_c` repair (`eq:repair`):
     `∀ b ∈ availBlk, (∑_{j ∈ inList_L, tPre j ≤ t_k - p/2} Z b j) + ∑_{j ∈ J_k} ξ j * Z b j = ∑_{j ∈ inList_L} qTilde.eval j t_k * Z b j`! -/
private lemma large_band_empirical_repair_op {q n n_L : ℕ} (hq : IsLargeBandDim q) (_hn_L : 1 ≤ n_L)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (emb : Fin n_L ↪ Fin n)
    (availBlk : Finset (Fin data.k))
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (_hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ u : Fin data.k → ℝ, (∀ b, b ∉ availBlk → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ i : Fin n_L, (data.E c (emb i) / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' (emb i) b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ i : Fin n_L, |∑ b : Fin data.k, R' (emb i) b * u b| ≤ 2 * l2Norm u)
    (j_p : ℕ) (_hjp : 1 ≤ j_p)
    (hn_p_ge : ∀ i : Fin n_L, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf (emb i)) : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (a_aux : ℕ+ → Fin n → ℝ)
    (tPre : Fin n_L → ℝ)
    (htPre_err : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ i : Fin n_L, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) *
          largeBandInitRows data R' a_aux p (emb i)| ≤
        30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ j_p) :
    let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
    let tk : ℝ := (k : ℝ) * p
    let Jk : Finset (Fin n_L) := Finset.univ.filter fun i => tk - p / 2 < tPre i ∧ tPre i ≤ tk + p / 2
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    let r_av := availBlk.card
    let eBlk : Fin r_av ↪ Fin data.k := (availBlk.orderEmbOfFin rfl).toEmbedding
    let A_J : Matrix (Fin r_av) (Fin r_av) ℝ :=
      Matrix.of fun a a' => p⁻¹ * ∑ i ∈ Jk, data.Z (eBlk a) (emb i) * R' (emb i) (eBlk a')
    (∀ u : Fin r_av → ℝ,
      l2Norm ((A_J - 1).mulVec u) +
      l2Norm (fun c : Fin q => p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * u a')) ≤
        (bandM q) ^ (-80 : ℝ) * l2Norm u) ∧
    (∀ b' ∈ availBlk, p⁻¹ * ∑ i ∈ Jk, |R' (emb i) b'| ≤ 4) := by
  classical
  intro p tk Jk E0 r_av eBlk A_J
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hε_pos : 0 < bandEps q := (eq_ranktree_preconds hq).1
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_eq : p = 1 / (2 ^ j_p : ℝ) := by dsimp only [p]; rw [zpow_neg, zpow_natCast, one_div]
  have htL_nn : 0 ≤ tk - p / 2 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [tk]; nlinarith only [hk_r, hp_pos]
  have htR_le1 : tk + p / 2 ≤ 1 := by
    have hk_r : (k : ℝ) + 1 ≤ (2 ^ j_p : ℝ) := by exact_mod_cast hk2
    have hmul : (2 ^ j_p : ℝ) * p = 1 := by rw [hp_eq]; field_simp [(by positivity : (2 ^ j_p : ℝ) ≠ 0)]
    dsimp only [tk]; nlinarith only [hk_r, hmul, hp_pos]
  have htk_01 : 0 ≤ tk ∧ tk ≤ 1 := ⟨by linarith only [htL_nn, hp_pos], by linarith only [htR_le1, hp_pos]⟩
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h2 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    exact (by norm_num : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
  -- Initial row bound: for any `p : ℕ+` with `p.1 ≤ largeBandInitCount data`, `30004 * 2^{12} * p^{12} ≤ q^{40}`!
  have hinit_q40 : ∀ p : ℕ+, p.1 ≤ largeBandInitCount data →
      30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (40 : ℕ) := fun p hp => by
    have h1 : (p.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hp.trans (largeBandInitCount_le hq data))
    have h100 : 100 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith only [hq_big, hq_pos]
    have hp12 : (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 36 := by
      calc (p.1 : ℝ) ^ 12 ≤ ((q : ℝ) ^ 3) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h100) 12
        _ = (q : ℝ) ^ 36 := by rw [← pow_mul]
    have hconst : (30004 * (2 ^ 12 : ℝ)) ≤ (q : ℝ) ^ 4 := by
      have h2 : (30004 * (2 ^ 12 : ℝ)) ≤ ((10 ^ 6 : ℝ)) ^ 4 := by norm_num
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
    calc 30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ 36 :=
          mul_le_mul hconst hp12 (by positivity) (by positivity)
      _ = (q : ℝ) ^ 40 := by ring
  -- Difference helper on `Jk`: `∑_{i ∈ Jk} f i = ∑ i, (1_{t_i ≤ tk + p/2} - 1_{t_i ≤ tk - p/2}) * f i`!
  have hJk_diff : ∀ f : Fin n_L → ℝ,
      ∑ i ∈ Jk, f i =
        (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f i) -
        (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f i) := fun f => by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ i : Fin n_L,
        (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f i - (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f i =
        if i ∈ Jk then f i else 0 := fun i => by
      dsimp only [Jk]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hR : tPre i ≤ tk + p / 2 <;> by_cases hL : tPre i ≤ tk - p / 2
      · simp [hR, hL, not_lt.mpr hL]
      · have hgt : tk - p / 2 < tPre i := lt_of_not_ge hL
        simp [hR, hL, hgt]
      · exfalso; exact hR (hL.trans (by linarith only [hp_pos]))
      · simp [hR, hL]
    simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]
  have hJk_err : ∀ row : ℕ+, row.1 ≤ largeBandInitCount data →
      |∑ i ∈ Jk, largeBandInitRows data R' a_aux row (emb i) -
        ∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) *
          largeBandInitRows data R' a_aux row (emb i)| ≤ 2 * (q : ℝ) ^ (40 : ℕ) := fun row hrow => by
    rw [hJk_diff]
    have hrew : ((∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * largeBandInitRows data R' a_aux row (emb i)) -
          (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * largeBandInitRows data R' a_aux row (emb i))) -
        (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) *
          largeBandInitRows data R' a_aux row (emb i)) =
        (∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) *
          largeBandInitRows data R' a_aux row (emb i)) -
        (∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) *
          largeBandInitRows data R' a_aux row (emb i)) := by
      simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have h1 := (htPre_err (tk + p / 2) (by linarith only [htL_nn, hp_pos]) htR_le1 row).trans (hinit_q40 row hrow)
    have h2 := (htPre_err (tk - p / 2) htL_nn (by linarith only [htR_le1, hp_pos]) row).trans (hinit_q40 row hrow)
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  -- Handle `availBlk = ∅` trivially!
  by_cases hav0 : availBlk = ∅
  · refine ⟨fun u => by
        have h0 : r_av = 0 := by simp [r_av, hav0]
        have hu0 : u = 0 := funext fun a => (h0 ▸ a).elim0
        simp [hu0, l2Norm, l2NormSq],
      fun b' hb' => by rw [hav0] at hb'; exact absurd hb' (Finset.notMem_empty _)⟩
  have hk_pos : 0 < data.k := by
    obtain ⟨b, _⟩ := Finset.nonempty_iff_ne_empty.mpr hav0; exact Nat.pos_of_ne_zero fun h0 => (h0 ▸ b).elim0
  -- Scales and helper bounds:
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  let scale : Fin data.k → ℝ := fun b => 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ)
  have hscale_pos : ∀ b, 0 < scale b := fun b => by
    have hni : (0 : ℝ) < (data.nPre (data.blockOf b) : ℝ) := by exact_mod_cast data.nPre_pos _
    dsimp only [scale, bandP]; positivity
  -- Key bound for ANY `b'` with `∃ i : Fin n_L, data.groupOf (emb i) = data.blockOf b'`: `n_{blockOf b'} * p ≥ M^{100}`!
  -- Wait: if NO `i : Fin n_L` belongs to `data.blockOf b'`, then `R' (emb i) b' = 0` for ALL `i : Fin n_L`,
  -- which CANNOT happen for `b' ∈ availBlk` because `‖Z R' e_{b'} - e_{b'}‖ ≤ M^{-1100} < 1`!
  have hblk_np : ∀ b' ∈ availBlk, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.blockOf b') : ℝ) * p := fun b' hb' => by
    by_cases hex : ∃ i : Fin n_L, data.groupOf (emb i) = data.blockOf b'
    · rcases hex with ⟨i, hi⟩; rw [← hi]; exact hn_p_ge i
    · push Not at hex
      have h0 : ∀ i : Fin n_L, R' (emb i) b' = 0 := fun i => hR'_diag (emb i) b' (hex i)
      let eb : Fin data.k → ℝ := Pi.single b' (1 : ℝ)
      have him := hImpl eb (fun b hb => by
        have hne : b ≠ b' := fun h => hb (h ▸ hb'); dsimp only [eb]; simp [hne])
      have h1 : l2Norm eb = 1 := by dsimp only [eb]; unfold l2Norm l2NormSq; simp [Pi.single_apply]
      have h2 : l2Norm (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b'' : Fin data.k, R' (emb i) b'' * eb b'')) - eb b) = 1 := by
        have hfun : (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b'' : Fin data.k, R' (emb i) b'' * eb b'')) - eb b) =
            -eb := by ext b; dsimp only [eb]; simp [Pi.single_apply, h0]
        rw [hfun]; dsimp only [eb]; unfold l2Norm l2NormSq; simp [Pi.single_apply]
      rw [h1, h2, mul_one] at him
      have hlt : (bandM q) ^ (-1100 : ℝ) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hM_gt1 (by norm_num : (-1100 : ℝ) < 0)
      linarith only [him, hlt, l2Norm_nonneg (fun c : Fin q => ∑ i : Fin n_L, E0 c (emb i) * (∑ b'' : Fin data.k, R' (emb i) b'' * eb b''))]
  -- Bound `2 * Zsc * scale b' * q^{40} / p ≤ M^{-95}` for `b' ∈ availBlk`!
  have hZsc_ge1 : 1 ≤ Zsc := by
    have hT2 := (eq_ranktree_preconds hq).2.2.1
    have hq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hq_big])
    dsimp only [Zsc]; nlinarith only [hT2, hq1]
  have hpiece_tiny : ∀ b' ∈ availBlk, 2 * Zsc * scale b' * (q : ℝ) ^ (40 : ℕ) / p ≤ (bandM q) ^ (-95 : ℝ) := fun b' hb' => by
    have hnp := hblk_np b' hb'
    have hnum : 2 * Zsc * (8 * Real.sqrt (q : ℝ) * bandP q) * (q : ℝ) ^ (40 : ℕ) ≤ (bandM q) ^ (5 : ℝ) := by
      have hrew : 2 * Zsc * (8 * Real.sqrt (q : ℝ) * bandP q) * (q : ℝ) ^ (40 : ℕ) =
          64 * (q : ℝ) ^ (41 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) := by
        dsimp only [Zsc, bandP]
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
        calc _ = 64 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (q : ℝ) ^ (40 : ℕ) * bandT q * (bandM q) ^ 2 := by ring
          _ = _ := by rw [hsq]; ring
      rw [hrew]
      have h64 : (64 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      have hq42T : (q : ℝ) ^ (42 : ℝ) ≤ bandT q := hHier.1 42 (by norm_num) (by norm_num)
      have hT2M : (bandT q) ^ (2 : ℝ) ≤ bandM q := hHier.2.1 2 (by norm_num) (by norm_num)
      calc 64 * (q : ℝ) ^ (41 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ)
          ≤ (q : ℝ) * (q : ℝ) ^ (41 : ℕ) * bandT q * (bandM q) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h64 (by positivity)) hT_pos.le) (by positivity)
        _ = (q : ℝ) ^ (42 : ℝ) * bandT q * (bandM q) ^ (2 : ℕ) := by rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ bandT q * bandT q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq42T hT_pos.le) (by positivity)
        _ = (bandT q) ^ (2 : ℝ) * (bandM q) ^ (2 : ℕ) := by rw [Real.rpow_two]; ring
        _ ≤ bandM q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT2M (by positivity)
        _ = (bandM q) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (bandM q) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have hrew2 : 2 * Zsc * scale b' * (q : ℝ) ^ (40 : ℕ) / p =
        (2 * Zsc * (8 * Real.sqrt (q : ℝ) * bandP q) * (q : ℝ) ^ (40 : ℕ)) / ((data.nPre (data.blockOf b') : ℝ) * p) := by
      dsimp only [scale]; ring
    rw [hrew2]
    calc _ ≤ (bandM q) ^ (5 : ℝ) / (bandM q) ^ (100 : ℝ) := div_le_div₀ (by positivity) hnum (by positivity) hnp
      _ = (bandM q) ^ (-95 : ℝ) := by rw [← Real.rpow_sub hM_pos]; congr 1; norm_num
  -- Helper `∑ i : Fin n_L, |R' (emb i) b'| ≤ 2`:
  have hR'_col_l1 : ∀ b' : Fin data.k, ∑ i : Fin n_L, |R' (emb i) b'| ≤ 2 := fun b' => by
    have h1 := hR'_l1 (data.blockOf b') (Pi.single b' 1) (fun b hb => by
      have hne : b ≠ b' := fun h => hb (h ▸ rfl); simp [hne])
    have h2 : l2Norm (Pi.single b' (1 : ℝ)) = 1 := by unfold l2Norm l2NormSq; simp [Pi.single_apply]
    simpa [Pi.single_apply, h2] using h1
  -- Entrywise bounds for `p^{-1} (Z|_{Jk} R'|_{Jk} - Z R')`, `p^{-1} (E0|_{Jk} R'|_{Jk} - E0 R')`, and `p^{-1} ∑_{Jk} |R'|`:
  have hZ_entry : ∀ (b b' : Fin data.k), b' ∈ availBlk →
      |p⁻¹ * (∑ i ∈ Jk, data.Z b (emb i) * R' (emb i) b') - ∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b'| ≤
        2 * (bandM q) ^ (-95 : ℝ) := fun b b' hb' => by
    let idx0 := 1 + data.m + 3 * data.k + q
    let t := b.1 * data.k + b'.1
    have ht_lt : t < data.k * data.k := by
      have := b.2; have := b'.2
      calc b.1 * data.k + b'.1 < b.1 * data.k + data.k := by omega
        _ = (b.1 + 1) * data.k := by ring
        _ ≤ data.k * data.k := Nat.mul_le_mul_right data.k (by omega)
    let row : ℕ+ := ⟨idx0 + t + 1, by omega⟩
    have hrow_le : row.1 ≤ largeBandInitCount data := by dsimp only [row, idx0, largeBandInitCount]; omega
    have hrow_eq : ∀ j : Fin n, largeBandInitRows data R' a_aux row j = (data.Z b j / Zsc) * (R' j b' / scale b') := fun j => by
      dsimp only [largeBandInitRows, row, idx0]
      have h0 : idx0 + t + 1 - 1 ≠ 0 := by dsimp only [idx0]; omega
      have h1 : ¬(idx0 + t + 1 - 1 - 1 < data.m) := by dsimp only [idx0]; omega
      have h2 : ¬(idx0 + t + 1 - 1 - 1 - data.m < data.k) := by dsimp only [idx0]; omega
      have h3 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k < q) := by dsimp only [idx0]; omega
      have h4 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k - q < data.k) := by dsimp only [idx0]; omega
      have h5 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k < data.k) := by dsimp only [idx0]; omega
      have hsub : idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k = t := by dsimp only [idx0]; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5, dite_eq_left (by omega)]
      have hdiv : t / data.k = b.1 := by dsimp only [t]; rw [mul_comm b.1, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt b'.2, add_zero]
      have hmod : t % data.k = b'.1 := by dsimp only [t]; rw [mul_comm b.1, Nat.mul_add_mod, Nat.mod_eq_of_lt b'.2]
      have hfb : (⟨(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k) / data.k,
          (Nat.div_lt_iff_lt_mul hk_pos).mpr (by omega)⟩ : Fin data.k) = b := Fin.ext (by dsimp only; rw [hsub, hdiv])
      have hfb' : (⟨(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k) % data.k,
          Nat.mod_lt _ hk_pos⟩ : Fin data.k) = b' := Fin.ext (by dsimp only; rw [hsub, hmod])
      rw [hfb, hfb']
    have herr1 := hJk_err row hrow_le
    simp_rw [hrow_eq] at herr1
    -- Split `p⁻¹ ∑_{Jk} Z R' - ∑ Z R' = (p⁻¹ ∑_{Jk} Z R' - p⁻¹ ∑ Δq Z R') + ∑ (Δq/p - 1) Z R'`!
    have hsplit1 : |p⁻¹ * (∑ i ∈ Jk, data.Z b (emb i) * R' (emb i) b') -
          p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b'))| ≤
        (bandM q) ^ (-95 : ℝ) := by
      have hfac : p⁻¹ * (∑ i ∈ Jk, data.Z b (emb i) * R' (emb i) b') -
            p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b')) =
          (Zsc * scale b' / p) * ((∑ i ∈ Jk, (data.Z b (emb i) / Zsc) * (R' (emb i) b' / scale b')) -
            ∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * ((data.Z b (emb i) / Zsc) * (R' (emb i) b' / scale b'))) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne', (hscale_pos b').ne', hp_pos.ne']
        · refine Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne', (hscale_pos b').ne', hp_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (div_pos (mul_pos hZsc_pos (hscale_pos b')) hp_pos)]
      calc _ ≤ (Zsc * scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ)) :=
            mul_le_mul_of_nonneg_left herr1 (div_nonneg (mul_nonneg hZsc_pos.le (hscale_pos b').le) hp_pos.le)
        _ = 2 * Zsc * scale b' * (q : ℝ) ^ (40 : ℕ) / p := by ring
        _ ≤ (bandM q) ^ (-95 : ℝ) := hpiece_tiny b' hb'
    have hsplit2 : |p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b')) -
          ∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b'| ≤ (bandM q) ^ (-95 : ℝ) := by
      have hrew : p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b')) -
            ∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b' =
          ∑ i : Fin n_L, (p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)) * (data.Z b (emb i) * R' (emb i) b') := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by field_simp [hp_pos.ne']
      rw [hrew]
      have hZ_le : ∀ i : Fin n_L, |data.Z b (emb i)| ≤ Zsc := fun i => by
        have h1 := Finset.single_le_sum (f := fun b'' : Fin data.k => (data.Z b'' (emb i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have hsq : (data.Z b (emb i)) ^ 2 ≤ Zsc ^ 2 :=
          h1.trans ((data.Z_full_norm (emb i)).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
        have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
      have hslope : ∀ i : Fin n_L, |p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)| ≤ (bandM q) ^ (-200 : ℝ) := fun i => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
        have hs := qTilde.slope_diff_le (emb i) htL_nn (by linarith only [hp_pos]) htR_le1
        have hlen : (tk + p / 2) - (tk - p / 2) = p := by ring
        rw [hlen] at hs
        calc p⁻¹ * |(qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p|
            ≤ p⁻¹ * ((bandM q) ^ (-200 : ℝ) * p) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp_pos.le)
          _ = (bandM q) ^ (-200 : ℝ) := by field_simp [hp_pos.ne']
      have h2Zsc : 2 * Zsc ≤ (bandM q) ^ (5 : ℝ) := by
        have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
        have h8 : (8 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
        calc 2 * Zsc = 8 * Real.sqrt (q : ℝ) * bandT q := by dsimp only [Zsc]; ring
          _ ≤ (q : ℝ) * (q : ℝ) * bandT q := mul_le_mul_of_nonneg_right (mul_le_mul h8 hrt (Real.sqrt_nonneg _) hq_pos.le) hT_pos.le
          _ = (q : ℝ) ^ (2 : ℝ) * bandT q := by rw [Real.rpow_two]; ring
          _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right (hHier.1 2 (by norm_num) (by norm_num)) hT_pos.le
          _ = (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
          _ ≤ bandM q := hHier.2.1 2 (by norm_num) (by norm_num)
          _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (bandM q) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      calc |∑ i : Fin n_L, _| ≤ ∑ i : Fin n_L, |(p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)) * (data.Z b (emb i) * R' (emb i) b')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n_L, ((bandM q) ^ (-200 : ℝ) * Zsc) * |R' (emb i) b'| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul (p⁻¹ * _), abs_mul (data.Z _ _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hslope i) (hZ_le i) (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ((bandM q) ^ (-200 : ℝ) * Zsc) * ∑ i : Fin n_L, |R' (emb i) b'| := (Finset.mul_sum ..).symm
        _ ≤ ((bandM q) ^ (-200 : ℝ) * Zsc) * 2 := mul_le_mul_of_nonneg_left (hR'_col_l1 b') (by positivity)
        _ = (bandM q) ^ (-200 : ℝ) * (2 * Zsc) := by ring
        _ ≤ (bandM q) ^ (-200 : ℝ) * (bandM q) ^ (5 : ℝ) := mul_le_mul_of_nonneg_left h2Zsc (by positivity)
        _ = (bandM q) ^ (-195 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
        _ ≤ (bandM q) ^ (-95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have htri := abs_add_le
      (p⁻¹ * (∑ i ∈ Jk, data.Z b (emb i) * R' (emb i) b') - p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b')))
      (p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (data.Z b (emb i) * R' (emb i) b')) - ∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b')
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hsplit1, hsplit2]
  have hE_entry : ∀ (c : Fin q) (b' : Fin data.k), b' ∈ availBlk →
      |p⁻¹ * (∑ i ∈ Jk, E0 c (emb i) * R' (emb i) b') - ∑ i : Fin n_L, E0 c (emb i) * R' (emb i) b'| ≤
        2 * (bandM q) ^ (-95 : ℝ) := fun c b' hb' => by
    let idx0 := 1 + data.m + 3 * data.k + q + data.k * data.k
    let t := c.1 * data.k + b'.1
    have ht_lt : t < q * data.k := by
      have := c.2; have := b'.2
      calc c.1 * data.k + b'.1 < c.1 * data.k + data.k := by omega
        _ = (c.1 + 1) * data.k := by ring
        _ ≤ q * data.k := Nat.mul_le_mul_right data.k (by omega)
    let row : ℕ+ := ⟨idx0 + t + 1, by omega⟩
    have hrow_le : row.1 ≤ largeBandInitCount data := by dsimp only [row, idx0, largeBandInitCount]; omega
    have hrow_eq : ∀ j : Fin n, largeBandInitRows data R' a_aux row j = E0 c j * (R' j b' / scale b') := fun j => by
      dsimp only [largeBandInitRows, row, idx0]
      have h0 : idx0 + t + 1 - 1 ≠ 0 := by dsimp only [idx0]; omega
      have h1 : ¬(idx0 + t + 1 - 1 - 1 < data.m) := by dsimp only [idx0]; omega
      have h2 : ¬(idx0 + t + 1 - 1 - 1 - data.m < data.k) := by dsimp only [idx0]; omega
      have h3 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k < q) := by dsimp only [idx0]; omega
      have h4 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k - q < data.k) := by dsimp only [idx0]; omega
      have h5 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k < data.k) := by dsimp only [idx0]; omega
      have h6 : ¬(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k < data.k * data.k) := by dsimp only [idx0]; omega
      have hsub : idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k = t := by dsimp only [idx0]; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5, dite_eq_right h6, dite_eq_left (by omega)]
      have hdiv : t / data.k = c.1 := by dsimp only [t]; rw [mul_comm c.1, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt b'.2, add_zero]
      have hmod : t % data.k = b'.1 := by dsimp only [t]; rw [mul_comm c.1, Nat.mul_add_mod, Nat.mod_eq_of_lt b'.2]
      have hfc : (⟨(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k) / data.k,
          (Nat.div_lt_iff_lt_mul hk_pos).mpr (by omega)⟩ : Fin q) = c := Fin.ext (by dsimp only; rw [hsub, hdiv])
      have hfb' : (⟨(idx0 + t + 1 - 1 - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k) % data.k,
          Nat.mod_lt _ hk_pos⟩ : Fin data.k) = b' := Fin.ext (by dsimp only; rw [hsub, hmod])
      rw [hfc, hfb']
    have herr1 := hJk_err row hrow_le
    simp_rw [hrow_eq] at herr1
    have hsplit1 : |p⁻¹ * (∑ i ∈ Jk, E0 c (emb i) * R' (emb i) b') -
          p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b'))| ≤
        (bandM q) ^ (-95 : ℝ) := by
      have hfac : p⁻¹ * (∑ i ∈ Jk, E0 c (emb i) * R' (emb i) b') -
            p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b')) =
          (scale b' / p) * ((∑ i ∈ Jk, E0 c (emb i) * (R' (emb i) b' / scale b')) -
            ∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * (R' (emb i) b' / scale b'))) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by field_simp [(hscale_pos b').ne', hp_pos.ne']
        · refine Finset.sum_congr rfl fun i _ => by field_simp [(hscale_pos b').ne', hp_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (div_pos (hscale_pos b') hp_pos)]
      calc _ ≤ (scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ)) :=
            mul_le_mul_of_nonneg_left herr1 (div_nonneg (hscale_pos b').le hp_pos.le)
        _ ≤ Zsc * ((scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ))) := by
            have := mul_le_mul_of_nonneg_right hZsc_ge1 (by have := hscale_pos b'; positivity : 0 ≤ (scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ)))
            linarith only [this]
        _ = 2 * Zsc * scale b' * (q : ℝ) ^ (40 : ℕ) / p := by ring
        _ ≤ (bandM q) ^ (-95 : ℝ) := hpiece_tiny b' hb'
    have hsplit2 : |p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b')) -
          ∑ i : Fin n_L, E0 c (emb i) * R' (emb i) b'| ≤ (bandM q) ^ (-95 : ℝ) := by
      have hrew : p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b')) -
            ∑ i : Fin n_L, E0 c (emb i) * R' (emb i) b' =
          ∑ i : Fin n_L, (p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)) * (E0 c (emb i) * R' (emb i) b') := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by field_simp [hp_pos.ne']
      rw [hrew]
      have hE0_le : ∀ i : Fin n_L, |E0 c (emb i)| ≤ 1 := fun i => by
        have hd_pos : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
        dsimp only [E0]; rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
        have h1 := Finset.single_le_sum (f := fun c' : Fin q => (data.E c' (emb i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        have hsq : (data.E c (emb i)) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 :=
          h1.trans ((data.E_norm (emb i)).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
        have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd_pos.le] at hrt
      have hslope : ∀ i : Fin n_L, |p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)| ≤ (bandM q) ^ (-200 : ℝ) := fun i => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
        have hs := qTilde.slope_diff_le (emb i) htL_nn (by linarith only [hp_pos]) htR_le1
        have hlen : (tk + p / 2) - (tk - p / 2) = p := by ring
        rw [hlen] at hs
        calc p⁻¹ * |(qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p|
            ≤ p⁻¹ * ((bandM q) ^ (-200 : ℝ) * p) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp_pos.le)
          _ = (bandM q) ^ (-200 : ℝ) := by field_simp [hp_pos.ne']
      calc |∑ i : Fin n_L, _| ≤ ∑ i : Fin n_L, |(p⁻¹ * ((qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) - p)) * (E0 c (emb i) * R' (emb i) b')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n_L, (bandM q) ^ (-200 : ℝ) * |R' (emb i) b'| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul (p⁻¹ * _), abs_mul (E0 _ _), ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul (hslope i) (hE0_le i) (abs_nonneg _) (by positivity)) (abs_nonneg _)).trans_eq (by ring)
        _ = (bandM q) ^ (-200 : ℝ) * ∑ i : Fin n_L, |R' (emb i) b'| := (Finset.mul_sum ..).symm
        _ ≤ (bandM q) ^ (-200 : ℝ) * 2 := mul_le_mul_of_nonneg_left (hR'_col_l1 b') (by positivity)
        _ ≤ (bandM q) ^ (-200 : ℝ) * (bandM q) ^ (5 : ℝ) := by
            have h2M : (2 : ℝ) ≤ (bandM q) ^ (5 : ℝ) := by
              have hM2 : (2 : ℝ) ≤ bandM q := by
                unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                  (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
              exact hM2.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))
            exact mul_le_mul_of_nonneg_left h2M (by positivity)
        _ = (bandM q) ^ (-195 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
        _ ≤ (bandM q) ^ (-95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have htri := abs_add_le
      (p⁻¹ * (∑ i ∈ Jk, E0 c (emb i) * R' (emb i) b') - p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b')))
      (p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (E0 c (emb i) * R' (emb i) b')) - ∑ i : Fin n_L, E0 c (emb i) * R' (emb i) b')
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hsplit1, hsplit2]
  -- `|R'|` row bound: `p⁻¹ * ∑_{i ∈ Jk} |R' (emb i) b'| ≤ 4` for every `b' ∈ availBlk`!
  have habsR_col : ∀ b' ∈ availBlk, p⁻¹ * ∑ i ∈ Jk, |R' (emb i) b'| ≤ 4 := fun b' hb' => by
    let idx0 := 1 + data.m + 2 * data.k + q
    let row : ℕ+ := ⟨idx0 + b'.1 + 1, by omega⟩
    have hrow_le : row.1 ≤ largeBandInitCount data := by dsimp only [row, idx0, largeBandInitCount]; have := b'.2; omega
    have hrow_eq : ∀ j : Fin n, largeBandInitRows data R' a_aux row j = |R' j b'| / scale b' := fun j => by
      dsimp only [largeBandInitRows, row, idx0]
      have h0 : idx0 + b'.1 + 1 - 1 ≠ 0 := by dsimp only [idx0]; omega
      have h1 : ¬(idx0 + b'.1 + 1 - 1 - 1 < data.m) := by dsimp only [idx0]; omega
      have h2 : ¬(idx0 + b'.1 + 1 - 1 - 1 - data.m < data.k) := by dsimp only [idx0]; omega
      have h3 : ¬(idx0 + b'.1 + 1 - 1 - 1 - data.m - data.k < q) := by dsimp only [idx0]; omega
      have h4 : ¬(idx0 + b'.1 + 1 - 1 - 1 - data.m - data.k - q < data.k) := by dsimp only [idx0]; omega
      have hsub : idx0 + b'.1 + 1 - 1 - 1 - data.m - data.k - q - data.k = b'.1 := by dsimp only [idx0]; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left (by omega)]
      have hfb' : (⟨idx0 + b'.1 + 1 - 1 - 1 - data.m - data.k - q - data.k, by omega⟩ : Fin data.k) = b' :=
        Fin.ext (by dsimp only; exact hsub)
      rw [hfb']
    have herr := hJk_err row hrow_le
    simp_rw [hrow_eq] at herr
    have hdiff_le : |p⁻¹ * (∑ i ∈ Jk, |R' (emb i) b'|) -
          p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * |R' (emb i) b'|)| ≤ 1 := by
      have hfac : p⁻¹ * (∑ i ∈ Jk, |R' (emb i) b'|) -
            p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * |R' (emb i) b'|) =
          (scale b' / p) * ((∑ i ∈ Jk, |R' (emb i) b'| / scale b') -
            ∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * (|R' (emb i) b'| / scale b')) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by field_simp [(hscale_pos b').ne', hp_pos.ne']
        · refine Finset.sum_congr rfl fun i _ => by field_simp [(hscale_pos b').ne', hp_pos.ne']
      rw [hfac, abs_mul, abs_of_pos (div_pos (hscale_pos b') hp_pos)]
      calc _ ≤ (scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ)) :=
            mul_le_mul_of_nonneg_left herr (div_nonneg (hscale_pos b').le hp_pos.le)
        _ ≤ Zsc * ((scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ))) := by
            have := mul_le_mul_of_nonneg_right hZsc_ge1 (by have := hscale_pos b'; positivity : 0 ≤ (scale b' / p) * (2 * (q : ℝ) ^ (40 : ℕ)))
            linarith only [this]
        _ = 2 * Zsc * scale b' * (q : ℝ) ^ (40 : ℕ) / p := by ring
        _ ≤ (bandM q) ^ (-95 : ℝ) := hpiece_tiny b' hb'
        _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (-95 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
    have hmain_le : p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * |R' (emb i) b'|) ≤ 3 := by
      have hlen : (tk + p / 2) - (tk - p / 2) = p := by ring
      have hM200 : (bandM q) ^ (-200 : ℝ) ≤ 1 / 2 := by
        have hM2 : (2 : ℝ) ≤ bandM q := by
          unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
        rw [Real.rpow_neg hM_pos.le, one_div]
        exact inv_anti₀ (by norm_num) (hM2.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
      calc p⁻¹ * (∑ i : Fin n_L, (qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2)) * |R' (emb i) b'|)
          ≤ p⁻¹ * (∑ i : Fin n_L, ((3 / 2 : ℝ) * p) * |R' (emb i) b'|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hp_pos.le)
            have hs := (abs_le.mp (qTilde.slope_diff_le (emb i) htL_nn (by linarith only [hp_pos]) htR_le1)).2
            rw [hlen] at hs
            have hle : qTilde.eval (emb i) (tk + p / 2) - qTilde.eval (emb i) (tk - p / 2) ≤ (3 / 2 : ℝ) * p := by nlinarith only [hs, hM200, hp_pos]
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = (3 / 2 : ℝ) * ∑ i : Fin n_L, |R' (emb i) b'| := by rw [← Finset.mul_sum]; field_simp [hp_pos.ne']
        _ ≤ (3 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left (hR'_col_l1 b') (by norm_num)
        _ = 3 := by ring
    linarith only [(abs_le.mp hdiff_le).2, hmain_le]
  -- Define `r_av := availBlk.card`, `eBlk : Fin r_av ↪ Fin data.k`, and `A_J : Matrix (Fin r_av) (Fin r_av) ℝ`!
  have heBlk_mem : ∀ a : Fin r_av, eBlk a ∈ availBlk := fun a => Finset.orderEmbOfFin_mem availBlk rfl a
  let liftVec : (Fin r_av → ℝ) → (Fin data.k → ℝ) := fun u b =>
    if h : b ∈ availBlk then u ((availBlk.orderIsoOfFin rfl).symm ⟨b, h⟩) else 0
  have hlift_eBlk : ∀ (u : Fin r_av → ℝ) (a : Fin r_av), liftVec u (eBlk a) = u a := fun u a => by
    dsimp only [liftVec]; rw [dite_eq_left (heBlk_mem a)]; congr 1
    exact (availBlk.orderIsoOfFin rfl).symm_apply_apply a
  have hlift_l2 : ∀ u : Fin r_av → ℝ, l2Norm (liftVec u) = l2Norm u := fun u => by
    unfold l2Norm l2NormSq; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ availBlk) fun b _ hb => by simp [liftVec, hb]]
    refine Finset.sum_bij (fun b hb => (availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ h => by
        have := congrArg (fun x => ((availBlk.orderIsoOfFin rfl) x : Fin data.k)) h
        simpa using this)
      (fun a _ => ⟨eBlk a, heBlk_mem a, (availBlk.orderIsoOfFin rfl).symm_apply_apply a⟩)
      (fun b hb => by simp [liftVec, hb])
  have hlift_sum : ∀ (u : Fin r_av → ℝ) (f : Fin data.k → ℝ),
      ∑ b : Fin data.k, f b * liftVec u b = ∑ a : Fin r_av, f (eBlk a) * u a := fun u f => by
    rw [← Finset.sum_subset (Finset.subset_univ availBlk) fun b _ hb => by simp [liftVec, hb]]
    refine Finset.sum_bij (fun b hb => (availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun b₁ hb₁ b₂ hb₂ h => by
        have := congrArg (fun x => ((availBlk.orderIsoOfFin rfl) x : Fin data.k)) h
        simpa using this)
      (fun a _ => ⟨eBlk a, heBlk_mem a, (availBlk.orderIsoOfFin rfl).symm_apply_apply a⟩)
      (fun b hb => by
        dsimp only [liftVec]; rw [dite_eq_left hb]
        have hEq : eBlk ((availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩) = b := by
          change ((availBlk.orderIsoOfFin rfl) ((availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩) : Fin data.k) = b
          rw [OrderIso.apply_symm_apply]
        rw [hEq])
  -- Operator norm bound (`eq:empirical`): `l2Norm ((A_J - 1).mulVec u) + l2Norm (E_J.mulVec u) ≤ M^{-80} * l2Norm u`!
  have hEmp_op : ∀ u : Fin r_av → ℝ,
      l2Norm ((A_J - 1).mulVec u) +
      l2Norm (fun c : Fin q => p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * u a')) ≤
        (bandM q) ^ (-80 : ℝ) * l2Norm u := fun u => by
    -- Split via `eq:implement` on `liftVec u` + Frobenius bound on entrywise errors (`≤ 2 * M^{-95}`)!
    have htri : ∀ {r : ℕ} (x y : Fin r → ℝ), l2Norm (x + y) ≤ l2Norm x + l2Norm y := fun x y => by
      have hsq : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
        have hexp : l2NormSq (x + y) = l2NormSq x + 2 * dotProd x y + l2NormSq y := by
          unfold l2NormSq dotProd; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
        have hcs := (abs_le.mp (abs_dotProd_le_l2 x y)).2
        nlinarith only [hexp, hcs, l2Norm_sq x, l2Norm_sq y]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)))
    have hFrob : ∀ {r₁ r₂ : ℕ} (M : Matrix (Fin r₁) (Fin r₂) ℝ) (B : ℝ), 0 ≤ B →
        (∀ i j, |M i j| ≤ B) → ∀ v : Fin r₂ → ℝ, l2Norm (M.mulVec v) ≤ Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * B * l2Norm v := fun {r₁ r₂} M B hB hM v => by
      have hcoord : ∀ i, |M.mulVec v i| ≤ Real.sqrt (r₂ : ℝ) * B * l2Norm v := fun i => by
        have hrow : l2Norm (fun j => M i j) ≤ Real.sqrt (r₂ : ℝ) * B := by
          unfold l2Norm l2NormSq
          have hsq : ∑ j, (M i j) ^ 2 ≤ (r₂ : ℝ) * B ^ 2 := by
            calc _ ≤ ∑ _j, B ^ 2 := Finset.sum_le_sum fun j _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
              _ = _ := by simp
          exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB])
        exact (abs_dotProd_le_l2 _ _).trans (mul_le_mul_of_nonneg_right hrow (l2Norm_nonneg v))
      unfold l2Norm l2NormSq
      have hsq : ∑ i, (M.mulVec v i) ^ 2 ≤ (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * B * l2Norm v) ^ 2 := by
        calc _ ≤ ∑ _i, (Real.sqrt (r₂ : ℝ) * B * l2Norm v) ^ 2 :=
              Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (r₁ : ℝ) * (Real.sqrt (r₂ : ℝ) * B * l2Norm v) ^ 2 := by simp
          _ = (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * B * l2Norm v) ^ 2 := by
              symm; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB) (l2Norm_nonneg v)))
    -- Difference matrices `D_Z`, `D_E` have entries `≤ 2 * M^{-95}`!
    let D_Z : Matrix (Fin r_av) (Fin r_av) ℝ := Matrix.of fun a a' =>
      A_J a a' - ∑ i : Fin n_L, data.Z (eBlk a) (emb i) * R' (emb i) (eBlk a')
    let D_E : Matrix (Fin q) (Fin r_av) ℝ := Matrix.of fun c a' =>
      p⁻¹ * (∑ i ∈ Jk, E0 c (emb i) * R' (emb i) (eBlk a')) - ∑ i : Fin n_L, E0 c (emb i) * R' (emb i) (eBlk a')
    have hDZ_le := hFrob D_Z (2 * (bandM q) ^ (-95 : ℝ)) (by positivity) (fun a a' => hZ_entry (eBlk a) (eBlk a') (heBlk_mem a')) u
    have hDE_le := hFrob D_E (2 * (bandM q) ^ (-95 : ℝ)) (by positivity) (fun c a' => hE_entry c (eBlk a') (heBlk_mem a')) u
    have him := hImpl (liftVec u) (fun b hb => by simp [liftVec, hb])
    rw [hlift_l2 u] at him
    have hZ_part : l2Norm ((A_J - 1).mulVec u) ≤
        l2Norm (D_Z.mulVec u) +
        l2Norm (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) - liftVec u b) := by
      let baseZ : Fin r_av → ℝ := fun a =>
        (∑ i : Fin n_L, data.Z (eBlk a) (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) - liftVec u (eBlk a)
      have hdecomp : (A_J - 1).mulVec u = D_Z.mulVec u + baseZ := by
        ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, D_Z, Matrix.of_apply, Pi.add_apply, baseZ]
        rw [hlift_eBlk u a]; simp_rw [hlift_sum u, Finset.mul_sum]; rw [Finset.sum_comm]
        have h1 : ∑ a' : Fin r_av, (if a = a' then (1 : ℝ) else 0) * u a' = u a := by simp
        simp_rw [sub_mul, Finset.sum_sub_distrib, h1, Finset.sum_mul]
        have h2 : ∑ a' : Fin r_av, ∑ i : Fin n_L, data.Z (eBlk a) (emb i) * R' (emb i) (eBlk a') * u a' =
            ∑ a' : Fin r_av, ∑ i : Fin n_L, data.Z (eBlk a) (emb i) * (R' (emb i) (eBlk a') * u a') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [h2]; ring
      have hbase_le : l2Norm baseZ ≤ l2Norm (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) - liftVec u b) := by
        unfold l2Norm l2NormSq; refine Real.sqrt_le_sqrt ?_
        have himg : ∑ a : Fin r_av, (baseZ a) ^ 2 =
            ∑ b ∈ availBlk, ((∑ i : Fin n_L, data.Z b (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) - liftVec u b) ^ 2 :=
          Finset.sum_bij (fun a _ => eBlk a) (fun a _ => heBlk_mem a) (fun _ _ _ _ h => eBlk.injective h)
            (fun b hb => ⟨(availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩, Finset.mem_univ _, by
              change ((availBlk.orderIsoOfFin rfl) ((availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩) : Fin data.k) = b
              rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)
        rw [himg]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      rw [hdecomp]; exact (htri _ _).trans (add_le_add le_rfl hbase_le)
    have hE_part : l2Norm (fun c : Fin q => p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * u a')) ≤
        l2Norm (D_E.mulVec u) +
        l2Norm (fun c : Fin q => ∑ i : Fin n_L, E0 c (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) := by
      have hdecomp : (fun c : Fin q => p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * u a')) =
          D_E.mulVec u + (fun c : Fin q => ∑ i : Fin n_L, E0 c (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b')) := by
        ext c; simp only [Matrix.mulVec, dotProduct, D_E, Matrix.of_apply, Pi.add_apply]
        have hLHS : p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * u a') =
            ∑ a' : Fin r_av, (p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * R' (emb i) (eBlk a')) * u a' := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        have hBase : ∑ i : Fin n_L, E0 c (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * liftVec u b') =
            ∑ a' : Fin r_av, (∑ i : Fin n_L, E0 c (emb i) * R' (emb i) (eBlk a')) * u a' := by
          simp_rw [hlift_sum u, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hLHS, hBase, sub_add_cancel]
      rw [hdecomp]; exact htri _ _
    have hrav_le : (r_av : ℝ) ≤ 2 * (q : ℝ) := by
      have : r_av ≤ data.k := (Finset.card_le_univ availBlk).trans_eq (by simp)
      exact_mod_cast (this.trans hk_le)
    have hcoef_le : (Real.sqrt (r_av : ℝ) * Real.sqrt (r_av : ℝ) + Real.sqrt (q : ℝ) * Real.sqrt (r_av : ℝ)) * (2 * (bandM q) ^ (-95 : ℝ)) +
        (bandM q) ^ (-1100 : ℝ) ≤ (bandM q) ^ (-80 : ℝ) := by
      have hrt : Real.sqrt (r_av : ℝ) * Real.sqrt (r_av : ℝ) + Real.sqrt (q : ℝ) * Real.sqrt (r_av : ℝ) ≤ 4 * (q : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), ← Real.sqrt_mul hq_pos.le]
        have h2 : Real.sqrt ((q : ℝ) * (r_av : ℝ)) ≤ 2 * (q : ℝ) :=
          (Real.sqrt_le_sqrt (by nlinarith only [hrav_le, hq_pos])).trans_eq (Real.sqrt_sq (by positivity))
        linarith only [hrav_le, h2]
      have h8qM : 8 * (q : ℝ) ≤ (bandM q) ^ (5 : ℝ) := by
        have h1 : 8 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hq_big]
        exact h1.trans ((hHier.1 2 (by norm_num) (by norm_num)).trans
          ((by simpa using hHier.2.1 1 (by norm_num) (by norm_num) : bandT q ≤ bandM q).trans
            ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))))
      have ht1 : (Real.sqrt (r_av : ℝ) * Real.sqrt (r_av : ℝ) + Real.sqrt (q : ℝ) * Real.sqrt (r_av : ℝ)) * (2 * (bandM q) ^ (-95 : ℝ)) ≤
          (bandM q) ^ (-90 : ℝ) := by
        calc _ ≤ (8 * (q : ℝ)) * (bandM q) ^ (-95 : ℝ) := by nlinarith only [hrt, (by positivity : 0 ≤ (bandM q) ^ (-95 : ℝ))]
          _ ≤ (bandM q) ^ (5 : ℝ) * (bandM q) ^ (-95 : ℝ) := mul_le_mul_of_nonneg_right h8qM (by positivity)
          _ = (bandM q) ^ (-90 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
      have ht2 : (bandM q) ^ (-1100 : ℝ) ≤ (bandM q) ^ (-90 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      have h2M : 2 * (bandM q) ^ (-90 : ℝ) ≤ (bandM q) ^ (-80 : ℝ) := by
        have hM2 : (2 : ℝ) ≤ (bandM q) ^ (10 : ℝ) := by
          have : (2 : ℝ) ≤ bandM q := by
            unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
          exact this.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)))
        calc 2 * (bandM q) ^ (-90 : ℝ) ≤ (bandM q) ^ (10 : ℝ) * (bandM q) ^ (-90 : ℝ) := mul_le_mul_of_nonneg_right hM2 (by positivity)
          _ = (bandM q) ^ (-80 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
      linarith only [ht1, ht2, h2M]
    have hcomb := add_le_add hZ_part hE_part
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (l2Norm_nonneg u)
    linarith only [hcomb, hDZ_le, hDE_le, him, hmul]
  exact ⟨hEmp_op, habsR_col⟩

theorem large_band_empirical_repair {q n n_L N_act : ℕ} (hq : IsLargeBandDim q) (hn_L : 1 ≤ n_L)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (emb : Fin n_L ↪ Fin n)
    (availBlk : Finset (Fin data.k))
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ u : Fin data.k → ℝ, (∀ b, b ∉ availBlk → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ i : Fin n_L, data.Z b (emb i) * (∑ b' : Fin data.k, R' (emb i) b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ i : Fin n_L, (data.E c (emb i) / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' (emb i) b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ i : Fin n_L, |∑ b : Fin data.k, R' (emb i) b * u b| ≤ 2 * l2Norm u)
    (j_p : ℕ) (hjp : 1 ≤ j_p)
    (hn_p_ge : ∀ i : Fin n_L, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf (emb i)) : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)))
    (hcard_p_le : (n_L : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ 4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ α r b, |cAct α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_p : ∀ α b, (∃ r, cAct α r b ≠ 0) → (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (bandM q) ^ (-100 : ℝ))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      qTilde.eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x)
    (a_aux : ℕ+ → Fin n → ℝ)
    (tPre : Fin n_L → ℝ)
    (htPre_err : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ i : Fin n_L, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) *
          largeBandInitRows data R' a_aux p (emb i)| ≤
        30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ j_p) :
    let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
    let tk : ℝ := (k : ℝ) * p
    let Jk : Finset (Fin n_L) := Finset.univ.filter fun i => tk - p / 2 < tPre i ∧ tPre i ≤ tk + p / 2
    let beforeK : Finset (Fin n_L) := Finset.univ.filter fun i => tPre i ≤ tk - p / 2
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ ξ : Fin n_L → ℝ,
      (∀ i ∈ Jk, |ξ i - 1 / 2| ≤ (bandM q) ^ (-90 : ℝ)) ∧
      (∑ i ∈ Jk, |ξ i - 1 / 2| ≤ (bandT q) ^ (4 : ℝ)) ∧
      (l2Norm (fun c : Fin q => ∑ i ∈ Jk, (ξ i - 1 / 2) * E0 c (emb i)) ≤ (bandM q) ^ (-70 : ℝ)) ∧
      (∀ b ∈ availBlk,
        (∑ i ∈ beforeK, data.Z b (emb i)) + ∑ i ∈ Jk, ξ i * data.Z b (emb i) =
          ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) := by
  classical
  intro p tk Jk beforeK E0
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hε_pos : 0 < bandEps q := (eq_ranktree_preconds hq).1
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_eq : p = 1 / (2 ^ j_p : ℝ) := by dsimp only [p]; rw [zpow_neg, zpow_natCast, one_div]
  have htL_nn : 0 ≤ tk - p / 2 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [tk]; nlinarith only [hk_r, hp_pos]
  have htR_le1 : tk + p / 2 ≤ 1 := by
    have hk_r : (k : ℝ) + 1 ≤ (2 ^ j_p : ℝ) := by exact_mod_cast hk2
    have hmul : (2 ^ j_p : ℝ) * p = 1 := by rw [hp_eq]; field_simp [(by positivity : (2 ^ j_p : ℝ) ≠ 0)]
    dsimp only [tk]; nlinarith only [hk_r, hmul, hp_pos]
  have htk_01 : 0 ≤ tk ∧ tk ≤ 1 := ⟨by linarith only [htL_nn, hp_pos], by linarith only [htR_le1, hp_pos]⟩
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h2 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    exact (by norm_num : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
  -- Initial row bound: for any `p : ℕ+` with `p.1 ≤ largeBandInitCount data`, `30004 * 2^{12} * p^{12} ≤ q^{40}`!
  have hinit_q40 : ∀ p : ℕ+, p.1 ≤ largeBandInitCount data →
      30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (40 : ℕ) := fun p hp => by
    have h1 : (p.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hp.trans (largeBandInitCount_le hq data))
    have h100 : 100 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith only [hq_big, hq_pos]
    have hp12 : (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 36 := by
      calc (p.1 : ℝ) ^ 12 ≤ ((q : ℝ) ^ 3) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h100) 12
        _ = (q : ℝ) ^ 36 := by rw [← pow_mul]
    have hconst : (30004 * (2 ^ 12 : ℝ)) ≤ (q : ℝ) ^ 4 := by
      have h2 : (30004 * (2 ^ 12 : ℝ)) ≤ ((10 ^ 6 : ℝ)) ^ 4 := by norm_num
      exact h2.trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
    calc 30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ 36 :=
          mul_le_mul hconst hp12 (by positivity) (by positivity)
      _ = (q : ℝ) ^ 40 := by ring
  -- Difference helper on `Jk`: `∑_{i ∈ Jk} f i = ∑ i, (1_{t_i ≤ tk + p/2} - 1_{t_i ≤ tk - p/2}) * f i`!
  have hJk_diff : ∀ f : Fin n_L → ℝ,
      ∑ i ∈ Jk, f i =
        (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f i) -
        (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f i) := fun f => by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ i : Fin n_L,
        (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f i - (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f i =
        if i ∈ Jk then f i else 0 := fun i => by
      dsimp only [Jk]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hR : tPre i ≤ tk + p / 2 <;> by_cases hL : tPre i ≤ tk - p / 2
      · simp [hR, hL, not_lt.mpr hL]
      · have hgt : tk - p / 2 < tPre i := lt_of_not_ge hL
        simp [hR, hL, hgt]
      · exfalso; exact hR (hL.trans (by linarith only [hp_pos]))
      · simp [hR, hL]
    simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hR'_col_l1 : ∀ b' : Fin data.k, ∑ i : Fin n_L, |R' (emb i) b'| ≤ 2 := fun b' => by
    have h1 := hR'_l1 (data.blockOf b') (Pi.single b' 1) (fun b hb => by
      have hne : b ≠ b' := fun h => hb (h ▸ rfl); simp [hne])
    have h2 : l2Norm (Pi.single b' (1 : ℝ)) = 1 := by unfold l2Norm l2NormSq; simp [Pi.single_apply]
    simpa [Pi.single_apply, h2] using h1
  let r_av := availBlk.card
  let eBlk : Fin r_av ↪ Fin data.k := (availBlk.orderEmbOfFin rfl).toEmbedding
  have heBlk_mem : ∀ a : Fin r_av, eBlk a ∈ availBlk := fun a => Finset.orderEmbOfFin_mem availBlk rfl a
  let A_J : Matrix (Fin r_av) (Fin r_av) ℝ :=
    Matrix.of fun a a' => p⁻¹ * ∑ i ∈ Jk, data.Z (eBlk a) (emb i) * R' (emb i) (eBlk a')
  obtain ⟨hEmp_op, habsR_col⟩ := large_band_empirical_repair_op hq hn_L data emb availBlk R'
    hR'_diag hR'_entry hImpl hR'_l1 j_p hjp hn_p_ge qTilde a_aux tPre htPre_err k hk1 hk2
  -- Invert `A_J` via `neumann_matrix_inv`!
  have hθ_le : (bandM q) ^ (-80 : ℝ) ≤ 1 / 2 := by
    have hM2 : (2 : ℝ) ≤ bandM q := by
      unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
    rw [Real.rpow_neg hM_pos.le, one_div]
    exact inv_anti₀ (by norm_num) (hM2.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
  obtain ⟨hAJ_invR, _, hAJ_inv_op, _⟩ := neumann_matrix_inv A_J (by positivity) hθ_le fun u =>
    le_trans (le_add_of_nonneg_right (l2Norm_nonneg _)) (hEmp_op u)
  -- Define deficit `Δ : Fin r_av → ℝ` and bound `l2Norm Δ ≤ T^3`!
  let Δ : Fin r_av → ℝ := fun a =>
    (∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z (eBlk a) (emb i)) -
    (∑ i ∈ beforeK, data.Z (eBlk a) (emb i)) -
    (1 / 2 : ℝ) * ∑ i ∈ Jk, data.Z (eBlk a) (emb i)
  have hΔ_bd : l2Norm Δ ≤ (bandT q) ^ (3 : ℝ) := by
    -- Bound each coordinate `|Δ a|`!
    have hcoord : ∀ a : Fin r_av, |Δ a| ≤ Zsc * (q : ℝ) ^ (40 : ℕ) + 2 := fun a => by
      set b := eBlk a
      have hbefore_half : (∑ i ∈ beforeK, data.Z b (emb i)) + (1 / 2 : ℝ) * ∑ i ∈ Jk, data.Z b (emb i) =
          (1 / 2 : ℝ) * ((∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * data.Z b (emb i)) +
            (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * data.Z b (emb i))) := by
        rw [hJk_diff]
        have hbf : ∑ i ∈ beforeK, data.Z b (emb i) = ∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * data.Z b (emb i) := by
          dsimp only [beforeK]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [hbf]; ring
      have hΔ_split : Δ a =
          -((1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * data.Z b (emb i)) +
            (1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * data.Z b (emb i))) -
          (∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * data.Z b (emb i)) -
          (∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') *
            ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
              hatCtrlScalar (jAct α) (fun r => cAct α r b') tk)) := by
        dsimp only [Δ, b]; rw [sub_sub, hbefore_half]
        have hq_exp : ∀ x, 0 ≤ x → x ≤ 1 →
            ∑ i : Fin n_L, qTilde.eval (emb i) x * data.Z b (emb i) =
            (∑ i : Fin n_L, q_in.eval (emb i) x * data.Z b (emb i)) +
            ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') x := fun x hx0 hx1 => by
          simp_rw [hqTilde_eq _ x hx0 hx1, add_mul, Finset.sum_add_distrib]
          congr 1; simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
          exact Finset.sum_congr rfl fun i _ => by ring
        have hL := hq_exp (tk - p / 2) htL_nn (by linarith only [htR_le1, hp_pos])
        have hR := hq_exp (tk + p / 2) (by linarith only [htL_nn, hp_pos]) htR_le1
        have hM := hq_exp tk htk_01.1 htk_01.2
        have hstep1 : ∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * data.Z b (emb i) =
            (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (tk - p / 2) * data.Z b (emb i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hstep2 : ∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * data.Z b (emb i) =
            (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (tk + p / 2) * data.Z b (emb i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hstep3 : ∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * data.Z b (emb i) =
            (1 / 2 : ℝ) * (∑ i : Fin n_L, q_in.eval (emb i) (tk - p / 2) * data.Z b (emb i) + ∑ i : Fin n_L, q_in.eval (emb i) (tk + p / 2) * data.Z b (emb i)) -
            ∑ i : Fin n_L, q_in.eval (emb i) tk * data.Z b (emb i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
        have hstep4 : ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') *
              ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
                hatCtrlScalar (jAct α) (fun r => cAct α r b') tk) =
            (1 / 2 : ℝ) * ((∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2)) +
              (∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2))) -
            ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') tk := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
        rw [hstep1, hstep2, hstep3, hstep4, hL, hR, hM]; ring
      -- Term 1: preliminary Z row error `≤ Zsc * q^{40}`!
      let rowZ : ℕ+ := ⟨1 + data.m + b.1 + 1, by omega⟩
      have hrowZ_le : rowZ.1 ≤ largeBandInitCount data := by dsimp only [rowZ, largeBandInitCount]; have := b.2; omega
      have hrowZ_eq : ∀ j : Fin n, largeBandInitRows data R' a_aux rowZ j = data.Z b j / Zsc := fun j => by
        dsimp only [largeBandInitRows, rowZ]
        have h0 : 1 + data.m + b.1 + 1 - 1 ≠ 0 := by omega
        have h1 : ¬(1 + data.m + b.1 + 1 - 1 - 1 < data.m) := by omega
        have hsub : 1 + data.m + b.1 + 1 - 1 - 1 - data.m = b.1 := by omega
        rw [ite_eq_right h0, dite_eq_right h1, dite_eq_left (by omega)]
        have hfb : (⟨1 + data.m + b.1 + 1 - 1 - 1 - data.m, by omega⟩ : Fin data.k) = b :=
          Fin.ext (by dsimp only; exact hsub)
        rw [hfb]
      have hT1 : ∀ x, 0 ≤ x → x ≤ 1 → |∑ i : Fin n_L, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) * data.Z b (emb i)| ≤ Zsc * (q : ℝ) ^ (40 : ℕ) := fun x hx0 hx1 => by
        have h1 := (htPre_err x hx0 hx1 rowZ).trans (hinit_q40 rowZ hrowZ_le)
        simp_rw [hrowZ_eq] at h1
        have hrew : ∑ i : Fin n_L, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) * data.Z b (emb i) =
            Zsc * ∑ i : Fin n_L, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) * (data.Z b (emb i) / Zsc) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne']
        rw [hrew, abs_mul, abs_of_pos hZsc_pos]; exact mul_le_mul_of_nonneg_left h1 hZsc_pos.le
      -- Term 2: `q_in` midpoint defect `≤ 1`!
      have hZ_abs : ∀ i : Fin n_L, |data.Z b (emb i)| ≤ Zsc := fun i => by
        have h1 := Finset.single_le_sum (f := fun b'' : Fin data.k => (data.Z b'' (emb i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have hsq : (data.Z b (emb i)) ^ 2 ≤ Zsc ^ 2 :=
          h1.trans ((data.Z_full_norm (emb i)).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
        have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
      have hT2 : |∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * data.Z b (emb i)| ≤ 1 := by
        have h1 : ∀ i : Fin n_L, |(1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk| ≤
            2 * (bandD q) ^ (-100 : ℝ) * p := fun i => by
          have hd := q_in.interp_defect_le (emb i) (a := tk - p / 2) (b := tk + p / 2) (t := tk)
            htL_nn (by linarith only [hp_pos]) (by linarith only [hp_pos]) htR_le1
            (θ := 1 / 2) (by norm_num) (by norm_num) (by ring)
          have hrew : (1 - (1 / 2 : ℝ)) * q_in.eval (emb i) (tk - p / 2) + (1 / 2 : ℝ) * q_in.eval (emb i) (tk + p / 2) - q_in.eval (emb i) tk =
              (1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk := by ring
          have hlen : tk + p / 2 - (tk - p / 2) = p := by ring
          rwa [hrew, hlen] at hd
        have hD_dom : 8 * (bandM q) ^ ((bandW q : ℝ) + 100) * Zsc ≤ (bandD q) ^ (100 : ℝ) := by
          have hW100 : ((bandW q : ℝ) + 100) + 10 ≤ 2 * (bandW q : ℝ) := by
            have hW_big : (110 : ℝ) ≤ (bandW q : ℝ) := by
              have hL := bandL_ge_two_pow_30 hq
              have h110 : 110 ≤ bandL q := le_trans (by norm_num) hL
              have h110_w : 110 ≤ bandW q := h110.trans (by unfold bandW; exact (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
              exact_mod_cast h110_w
            linarith only [hW_big]
          have h8Zsc : 8 * Zsc ≤ (bandM q) ^ (10 : ℝ) := by
            have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
            have h32 : (32 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
            calc 8 * Zsc = 32 * Real.sqrt (q : ℝ) * bandT q := by dsimp only [Zsc]; ring
              _ ≤ (q : ℝ) * (q : ℝ) * bandT q := mul_le_mul_of_nonneg_right (mul_le_mul h32 hrt (Real.sqrt_nonneg _) hq_pos.le) hT_pos.le
              _ = (q : ℝ) ^ (2 : ℝ) * bandT q := by rw [Real.rpow_two]; ring
              _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right (hHier.1 2 (by norm_num) (by norm_num)) hT_pos.le
              _ = (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
              _ ≤ bandM q := hHier.2.1 2 (by norm_num) (by norm_num)
              _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (bandM q) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
          have hMWD : (bandM q) ^ (2 * (bandW q : ℝ)) ≤ bandD q := hHier.2.2.1 2 (by norm_num) (by norm_num)
          have hD1 : (1 : ℝ) ≤ bandD q := by
            unfold bandD; exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
          calc 8 * (bandM q) ^ ((bandW q : ℝ) + 100) * Zsc
              = (bandM q) ^ ((bandW q : ℝ) + 100) * (8 * Zsc) := by ring
            _ ≤ (bandM q) ^ ((bandW q : ℝ) + 100) * (bandM q) ^ (10 : ℝ) := mul_le_mul_of_nonneg_left h8Zsc (by positivity)
            _ = (bandM q) ^ (((bandW q : ℝ) + 100) + 10) := (Real.rpow_add hM_pos _ _).symm
            _ ≤ (bandM q) ^ (2 * (bandW q : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le hW100
            _ ≤ bandD q := hMWD
            _ = (bandD q) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (bandD q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        calc |∑ i : Fin n_L, _| ≤ ∑ i : Fin n_L, (2 * (bandD q) ^ (-100 : ℝ) * p) * Zsc :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul (h1 i) (hZ_abs i) (abs_nonneg _) (by positivity))
          _ = 2 * ((n_L : ℝ) * p) * Zsc * (bandD q) ^ (-100 : ℝ) := by simp; ring
          _ ≤ 2 * (4 * (bandM q) ^ ((bandW q : ℝ) + 100)) * Zsc * (bandD q) ^ (-100 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_p_le (by norm_num)) hZsc_pos.le) (by positivity)
          _ = (8 * (bandM q) ^ ((bandW q : ℝ) + 100) * Zsc) * (bandD q) ^ (-100 : ℝ) := by ring
          _ ≤ (bandD q) ^ (100 : ℝ) * (bandD q) ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hD_dom (by positivity)
          _ = 1 := by rw [← Real.rpow_add hD_pos]; norm_num
      -- Term 3: action kink defect `≤ 1`!
      have hT3 : |∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') *
            ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
              hatCtrlScalar (jAct α) (fun r => cAct α r b') tk)| ≤ 1 := by
        have hZR_bd : ∀ b' : Fin data.k, |∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b'| ≤ 2 * Zsc := fun b' => by
          calc |∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b'|
              ≤ ∑ i : Fin n_L, Zsc * |R' (emb i) b'| := (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hZ_abs i) (abs_nonneg _))
            _ = Zsc * ∑ i : Fin n_L, |R' (emb i) b'| := (Finset.mul_sum ..).symm
            _ ≤ Zsc * 2 := mul_le_mul_of_nonneg_left (hR'_col_l1 b') hZsc_pos.le
            _ = 2 * Zsc := by ring
        have hkink : ∀ α b', |(1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
              hatCtrlScalar (jAct α) (fun r => cAct α r b') tk| ≤ 2 * (bandM q) ^ (-100 : ℝ) * (bandT q) ^ (100 : ℝ) := fun α b' => by
          by_cases hnz : ∃ r, cAct α r b' ≠ 0
          · have h1 := hatCtrlScalar_centered_kink (j := jAct α) (j' := j_p) (fun r => cAct α r b') (by positivity) (fun r => hcAct_bd α r b') hk1 hk2
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAct_p α b' hnz) (by norm_num)) (by positivity))
          · push Not at hnz
            have h0 : ∀ t, hatCtrlScalar (jAct α) (fun r => cAct α r b') t = 0 := fun t => by simp [hatCtrlScalar, hnz]
            simp [h0]; positivity
        have hdom : (64 * (q : ℝ)) * (2 * (q : ℝ)) * (2 * Zsc) * (2 * (bandT q) ^ (100 : ℝ)) ≤ (bandM q) ^ (100 : ℝ) := by
          have hrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
          have hconst : (2048 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
          calc (64 * (q : ℝ)) * (2 * (q : ℝ)) * (2 * Zsc) * (2 * (bandT q) ^ (100 : ℝ))
              = 2048 * (q : ℝ) * (q : ℝ) * Real.sqrt (q : ℝ) * bandT q * (bandT q) ^ (100 : ℝ) := by dsimp only [Zsc]; ring
            _ ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) * bandT q * (bandT q) ^ (100 : ℝ) := by
                have h1 : 2048 * (q : ℝ) * (q : ℝ) * Real.sqrt (q : ℝ) ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hq_pos.le) hq_pos.le) hrt (Real.sqrt_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hT_pos.le) (by positivity)
            _ = (q : ℝ) ^ (4 : ℝ) * (bandT q) ^ (101 : ℝ) := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                have h101 : bandT q * (bandT q) ^ (100 : ℝ) = (bandT q) ^ (101 : ℝ) := by
                  conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
                  rw [← Real.rpow_add hT_pos]; congr 1; norm_num
                rw [mul_assoc _ (bandT q), h101]; ring
            _ ≤ bandT q * (bandT q) ^ (101 : ℝ) := mul_le_mul_of_nonneg_right (hHier.1 4 (by norm_num) (by norm_num)) (by positivity)
            _ = (bandT q) ^ (102 : ℝ) := by
                conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
                rw [← Real.rpow_add hT_pos]; congr 1; norm_num
            _ ≤ bandM q := hHier.2.1 102 (by norm_num) (by norm_num)
            _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (bandM q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
        calc |∑ α : Fin N_act, ∑ b' : Fin data.k, _|
            ≤ ∑ α : Fin N_act, ∑ b' : Fin data.k, (2 * Zsc) * (2 * (bandM q) ^ (-100 : ℝ) * (bandT q) ^ (100 : ℝ)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => by
                  rw [abs_mul]; exact mul_le_mul (hZR_bd b') (hkink α b') (abs_nonneg _) (by positivity)))
          _ = ((N_act : ℝ) * (data.k : ℝ) * (2 * Zsc) * (2 * (bandT q) ^ (100 : ℝ))) * (bandM q) ^ (-100 : ℝ) := by simp; ring
          _ ≤ ((64 * (q : ℝ)) * (2 * (q : ℝ)) * (2 * Zsc) * (2 * (bandT q) ^ (100 : ℝ))) * (bandM q) ^ (-100 : ℝ) := by
              have hN : (N_act : ℝ) ≤ 64 * (q : ℝ) := by exact_mod_cast hN_act
              have hk : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hN hk (Nat.cast_nonneg _) (by positivity)) (by positivity)) (by positivity)) (by positivity)
          _ ≤ (bandM q) ^ (100 : ℝ) * (bandM q) ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hdom (by positivity)
          _ = 1 := by rw [← Real.rpow_add hM_pos]; norm_num
      rw [hΔ_split]
      have h1 := hT1 (tk - p / 2) htL_nn (by linarith only [htR_le1, hp_pos])
      have h2 := hT1 (tk + p / 2) (by linarith only [htL_nn, hp_pos]) htR_le1
      let sL := ∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * data.Z b (emb i)
      let sR := ∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * data.Z b (emb i)
      have hT1_avg : |(1 / 2 : ℝ) * sL + (1 / 2 : ℝ) * sR| ≤ Zsc * (q : ℝ) ^ (40 : ℕ) := by
        calc |(1 / 2 : ℝ) * sL + (1 / 2 : ℝ) * sR|
            ≤ |(1 / 2 : ℝ) * sL| + |(1 / 2 : ℝ) * sR| := abs_add_le _ _
          _ = (1 / 2 : ℝ) * |sL| + (1 / 2 : ℝ) * |sR| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ)) + (1 / 2 : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ = Zsc * (q : ℝ) ^ (40 : ℕ) := by ring
      let t2 := ∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * data.Z b (emb i)
      let t3 := ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, data.Z b (emb i) * R' (emb i) b') *
        ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
          hatCtrlScalar (jAct α) (fun r => cAct α r b') tk)
      change |-((1 / 2 : ℝ) * sL + (1 / 2 : ℝ) * sR) - t2 - t3| ≤ _
      have htri1 := abs_sub (-((1 / 2 : ℝ) * sL + (1 / 2 : ℝ) * sR) - t2) t3
      have htri2 := abs_sub (-((1 / 2 : ℝ) * sL + (1 / 2 : ℝ) * sR)) t2
      rw [abs_neg] at htri2
      linarith only [htri1, htri2, hT1_avg, hT2, hT3]
    have hrav_le : (r_av : ℝ) ≤ 2 * (q : ℝ) := by
      have : r_av ≤ data.k := (Finset.card_le_univ availBlk).trans_eq (by simp)
      exact_mod_cast (this.trans hk_le)
    have hbound_T3 : Real.sqrt (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2) ≤ (bandT q) ^ (3 : ℝ) := by
      have hrt : Real.sqrt (r_av : ℝ) ≤ 2 * (q : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith only [hrav_le, hq_pos, hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have h2le : (2 : ℝ) ≤ Zsc * (q : ℝ) ^ (40 : ℕ) := by
        have hZsc_ge1 : 1 ≤ Zsc := by
          have hT2 := (eq_ranktree_preconds hq).2.2.1
          have hq1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ q))
          dsimp only [Zsc]; nlinarith only [hT2, hq1]
        have hq40 : (2 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ) := by
          have : (2 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
          exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
        nlinarith only [hZsc_ge1, hq40]
      have h16 : (16 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      calc Real.sqrt (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2)
          ≤ (2 * (q : ℝ)) * (2 * Zsc * (q : ℝ) ^ (40 : ℕ)) :=
            mul_le_mul hrt (by linarith only [h2le]) (by positivity) (by positivity)
        _ = 16 * (q : ℝ) * Real.sqrt (q : ℝ) * (q : ℝ) ^ (40 : ℕ) * bandT q := by dsimp only [Zsc]; ring
        _ ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (40 : ℕ) * bandT q := by
            have h1 : 16 * (q : ℝ) * Real.sqrt (q : ℝ) ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h16 hq_pos.le) hrtq (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hT_pos.le
        _ = (q : ℝ) ^ (43 : ℝ) * bandT q := by rw [show (43 : ℝ) = ((43 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right (hHier.1 43 (by norm_num) (by norm_num)) hT_pos.le
        _ = (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
        _ ≤ (bandT q) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num)
    unfold l2Norm l2NormSq
    have hsq : ∑ a : Fin r_av, (Δ a) ^ 2 ≤ (Real.sqrt (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2)) ^ 2 := by
      calc _ ≤ ∑ _a : Fin r_av, (Zsc * (q : ℝ) ^ (40 : ℕ) + 2) ^ 2 :=
            Finset.sum_le_sum fun a _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
        _ = (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2) ^ 2 := by simp
        _ = (Real.sqrt (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnn_rhs : 0 ≤ Real.sqrt (r_av : ℝ) * (Zsc * (q : ℝ) ^ (40 : ℕ) + 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg hZsc_pos.le (by positivity)) (by norm_num))
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn_rhs)).trans hbound_T3
  -- Set `w := A_J⁻¹.mulVec Δ` and `ξ i := 1 / 2 + p⁻¹ * ∑ a : Fin r_av, R' (emb i) (eBlk a) * w a` (`eq:half`)!
  let w : Fin r_av → ℝ := A_J⁻¹.mulVec Δ
  have hw_bd : l2Norm w ≤ 2 * (bandT q) ^ (3 : ℝ) := (hAJ_inv_op Δ).trans (mul_le_mul_of_nonneg_left hΔ_bd (by norm_num))
  let ξ : Fin n_L → ℝ := fun i => 1 / 2 + p⁻¹ * ∑ a : Fin r_av, R' (emb i) (eBlk a) * w a
  refine ⟨ξ, ?_, ?_, ?_, ?_⟩
  · -- (1) `|ξ i - 1/2| ≤ M^{-90}` for `i ∈ Jk`:
    intro i _
    have hdiff : ξ i - 1 / 2 = p⁻¹ * ∑ a : Fin r_av, R' (emb i) (eBlk a) * w a := by dsimp only [ξ]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have hcs := abs_dotProd_le_l2 (fun a : Fin r_av => R' (emb i) (eBlk a)) w
    have hrow_l2 : l2Norm (fun a : Fin r_av => R' (emb i) (eBlk a)) ≤
        Real.sqrt (2 * (q : ℝ)) * (8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf (emb i)) : ℝ)) := by
      let rBd : ℝ := 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf (emb i)) : ℝ)
      have hrBd_nn : 0 ≤ rBd := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by dsimp only [bandP]; positivity)) (Nat.cast_nonneg _)
      unfold l2Norm l2NormSq
      have hsq : ∑ a : Fin r_av, (R' (emb i) (eBlk a)) ^ 2 ≤ (2 * (q : ℝ)) * rBd ^ 2 := by
        have hrav : (r_av : ℝ) ≤ 2 * (q : ℝ) := by
          have : r_av ≤ data.k := (Finset.card_le_univ availBlk).trans_eq (by simp)
          exact_mod_cast (this.trans hk_le)
        calc ∑ a : Fin r_av, (R' (emb i) (eBlk a)) ^ 2
            ≤ ∑ _a : Fin r_av, rBd ^ 2 :=
              Finset.sum_le_sum fun a _ => by
                by_cases hg : data.groupOf (emb i) = data.blockOf (eBlk a)
                · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp only [rBd]; rw [hg]; exact hR'_entry (emb i) (eBlk a)) 2
                · rw [hR'_diag (emb i) (eBlk a) hg, zero_pow (by norm_num)]; exact sq_nonneg _
          _ = (r_av : ℝ) * rBd ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (2 * (q : ℝ)) * rBd ^ 2 := mul_le_mul_of_nonneg_right hrav (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrBd_nn])
    have hnp := hn_p_ge i
    have hnum_M10 : Real.sqrt (2 * (q : ℝ)) * (8 * Real.sqrt (q : ℝ) * bandP q) * (2 * (bandT q) ^ (3 : ℝ)) ≤ (bandM q) ^ (10 : ℝ) := by
      have hrt : Real.sqrt (2 * (q : ℝ)) * Real.sqrt (q : ℝ) ≤ 2 * (q : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact (Real.sqrt_le_sqrt (by nlinarith only [hq_pos])).trans_eq (Real.sqrt_sq (by positivity))
      have h32 : (32 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      calc Real.sqrt (2 * (q : ℝ)) * (8 * Real.sqrt (q : ℝ) * bandP q) * (2 * (bandT q) ^ (3 : ℝ))
          = 16 * (Real.sqrt (2 * (q : ℝ)) * Real.sqrt (q : ℝ)) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := by dsimp only [bandP]; ring
        _ ≤ 16 * (2 * (q : ℝ)) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by norm_num)) (by positivity)) (by positivity)
        _ = 32 * (q : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := by ring
        _ ≤ (q : ℝ) * (q : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hq_pos.le) (by positivity)) (by positivity)
        _ = (q : ℝ) ^ (2 : ℝ) * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) := by rw [Real.rpow_two]; ring
        _ ≤ bandT q * (bandT q) ^ (3 : ℝ) * (bandM q) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hHier.1 2 (by norm_num) (by norm_num)) (by positivity)) (by positivity)
        _ = (bandT q) ^ (4 : ℝ) * (bandM q) ^ (2 : ℕ) := by
            have hT4 : bandT q * (bandT q) ^ (3 : ℝ) = (bandT q) ^ (4 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
              rw [← Real.rpow_add hT_pos]; congr 1; norm_num
            rw [hT4]
        _ ≤ bandM q * (bandM q) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (hHier.2.1 4 (by norm_num) (by norm_num)) (by positivity)
        _ = (bandM q) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (bandM q) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    calc p⁻¹ * |∑ a : Fin r_av, R' (emb i) (eBlk a) * w a|
        ≤ p⁻¹ * (l2Norm (fun a : Fin r_av => R' (emb i) (eBlk a)) * l2Norm w) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hp_pos.le)
      _ ≤ p⁻¹ * ((Real.sqrt (2 * (q : ℝ)) * (8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.groupOf (emb i)) : ℝ))) * (2 * (bandT q) ^ (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrow_l2 hw_bd (l2Norm_nonneg w)
            (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by dsimp only [bandP]; positivity)) (Nat.cast_nonneg _)))) (inv_nonneg.mpr hp_pos.le)
      _ = (Real.sqrt (2 * (q : ℝ)) * (8 * Real.sqrt (q : ℝ) * bandP q) * (2 * (bandT q) ^ (3 : ℝ))) / ((data.nPre (data.groupOf (emb i)) : ℝ) * p) := by ring
      _ ≤ (bandM q) ^ (10 : ℝ) / (bandM q) ^ (100 : ℝ) := div_le_div₀ (by positivity) hnum_M10 (by positivity) hnp
      _ = (bandM q) ^ (-90 : ℝ) := by rw [← Real.rpow_sub hM_pos]; congr 1; norm_num
  · -- (2) `∑_{i ∈ Jk} |ξ i - 1/2| ≤ T^4` via `p^{-1} ‖R'|_{Jk}‖_{2→1} ≤ q^3`!
    have hl1_w : ∑ a : Fin r_av, |w a| ≤ Real.sqrt (2 * (q : ℝ)) * l2Norm w := by
      have hcs := abs_dotProd_le_l2 (fun _ : Fin r_av => (1 : ℝ)) (fun a => |w a|)
      have h1 : dotProd (fun _ : Fin r_av => (1 : ℝ)) (fun a => |w a|) = ∑ a : Fin r_av, |w a| := by simp [dotProd]
      have h2 : l2Norm (fun _ : Fin r_av => (1 : ℝ)) ≤ Real.sqrt (2 * (q : ℝ)) := by
        unfold l2Norm l2NormSq; simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : (r_av : ℝ) ≤ 2 * (q : ℝ) := by have : r_av ≤ data.k := (Finset.card_le_univ _).trans_eq (by simp); exact_mod_cast (this.trans hk_le)
        exact Real.sqrt_le_sqrt this
      have h3 : l2Norm (fun a => |w a|) = l2Norm w := by unfold l2Norm l2NormSq; congr 1; exact Finset.sum_congr rfl fun a _ => sq_abs _
      rw [h1, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), h3] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right h2 (l2Norm_nonneg w))
    have h8rt : 8 * Real.sqrt (2 * (q : ℝ)) ≤ bandT q := by
      have h1 : 8 * Real.sqrt (2 * (q : ℝ)) ≤ (q : ℝ) ^ (2 : ℝ) := by
        have hrt : Real.sqrt (2 * (q : ℝ)) ≤ 2 * (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq (by positivity))
        rw [Real.rpow_two]; nlinarith only [hrt, hq_big]
      exact h1.trans (hHier.1 2 (by norm_num) (by norm_num))
    calc ∑ i ∈ Jk, |ξ i - 1 / 2|
        = ∑ i ∈ Jk, p⁻¹ * |∑ a : Fin r_av, R' (emb i) (eBlk a) * w a| := Finset.sum_congr rfl fun i _ => by
            dsimp only [ξ]; rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
      _ ≤ ∑ i ∈ Jk, p⁻¹ * ∑ a : Fin r_av, |R' (emb i) (eBlk a)| * |w a| := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)) (inv_nonneg.mpr hp_pos.le)
      _ = ∑ a : Fin r_av, (p⁻¹ * ∑ i ∈ Jk, |R' (emb i) (eBlk a)|) * |w a| := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ a : Fin r_av, 4 * |w a| := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (habsR_col (eBlk a) (heBlk_mem a)) (abs_nonneg _)
      _ = 4 * ∑ a : Fin r_av, |w a| := (Finset.mul_sum ..).symm
      _ ≤ 4 * (Real.sqrt (2 * (q : ℝ)) * (2 * (bandT q) ^ (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hl1_w.trans (mul_le_mul_of_nonneg_left hw_bd (Real.sqrt_nonneg _))) (by norm_num)
      _ = (8 * Real.sqrt (2 * (q : ℝ))) * (bandT q) ^ (3 : ℝ) := by ring
      _ ≤ bandT q * (bandT q) ^ (3 : ℝ) := mul_le_mul_of_nonneg_right h8rt (by positivity)
      _ = (bandT q) ^ (4 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
          rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  · -- (3) Shift on `E0`: `≤ M^{-80} * (2 T^3) ≤ M^{-70}`!
    have hrew : (fun c : Fin q => ∑ i ∈ Jk, (ξ i - 1 / 2) * E0 c (emb i)) =
        fun c : Fin q => p⁻¹ * ∑ i ∈ Jk, E0 c (emb i) * (∑ a' : Fin r_av, R' (emb i) (eBlk a') * w a') := by
      ext c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [ξ]; ring
    rw [hrew]
    have h1 := le_trans (le_add_of_nonneg_left (l2Norm_nonneg _)) (hEmp_op w)
    have h2T3 : 2 * (bandT q) ^ (3 : ℝ) ≤ (bandM q) ^ (10 : ℝ) := by
      have h2 : (2 : ℝ) ≤ bandT q := (eq_ranktree_preconds hq).2.2.1
      calc 2 * (bandT q) ^ (3 : ℝ) ≤ bandT q * (bandT q) ^ (3 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (bandT q) ^ (4 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
            rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        _ ≤ bandM q := hHier.2.1 4 (by norm_num) (by norm_num)
        _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (bandM q) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    calc _ ≤ (bandM q) ^ (-80 : ℝ) * l2Norm w := h1
      _ ≤ (bandM q) ^ (-80 : ℝ) * (2 * (bandT q) ^ (3 : ℝ)) := mul_le_mul_of_nonneg_left hw_bd (by positivity)
      _ ≤ (bandM q) ^ (-80 : ℝ) * (bandM q) ^ (10 : ℝ) := mul_le_mul_of_nonneg_left h2T3 (by positivity)
      _ = (bandM q) ^ (-70 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
  · -- (4) Exact `Z_c` repair (`eq:repair`)!
    intro b hb
    let a : Fin r_av := (availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩
    have ha_eq : eBlk a = b := by
      change ((availBlk.orderIsoOfFin rfl) ((availBlk.orderIsoOfFin rfl).symm ⟨b, hb⟩) : Fin data.k) = b
      rw [OrderIso.apply_symm_apply]
    have hshift : ∑ i ∈ Jk, (ξ i - 1 / 2) * data.Z b (emb i) = Δ a := by
      have hmul : ∑ i ∈ Jk, (ξ i - 1 / 2) * data.Z b (emb i) = (A_J.mulVec w) a := by
        simp only [Matrix.mulVec, dotProduct, A_J, Matrix.of_apply, ha_eq]
        have h1 : ∀ i ∈ Jk, (ξ i - 1 / 2) * data.Z b (emb i) =
            ∑ a' : Fin r_av, p⁻¹ * (data.Z b (emb i) * R' (emb i) (eBlk a')) * w a' := fun i _ => by
          dsimp only [ξ]; rw [add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a' _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hmul]; dsimp only [w]; rw [Matrix.mulVec_mulVec, hAJ_invR, Matrix.one_mulVec]
    have hsplit : ∑ i ∈ Jk, ξ i * data.Z b (emb i) = (1 / 2 : ℝ) * ∑ i ∈ Jk, data.Z b (emb i) + ∑ i ∈ Jk, (ξ i - 1 / 2) * data.Z b (emb i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hshift]; dsimp only [Δ]; rw [ha_eq]; ring

/-! ### Part 5: Large-Band Rounding, Ordering, and Representative Decomposition (`large_band_realize`, Section 10.3) -/

/-- **Deterministic finite grid slot picker (Section 10.3)**:
given `n_tot ≥ 1`, a forbidden set `F : Finset ℝ`, and `[lo, hi] ⊆ [0, 1]` of width `≥ 1 / (20 * n_tot)`
such that at most `12` points of `F` lie in `[lo - 1/(2000 n_tot), hi + 1/(2000 n_tot)]`, picks a point `x`
in the deterministic finite grid `largeBandGrid n_tot = {k / (10000 * n_tot) | 1 ≤ k < 10000 * n_tot}`
lying in `[lo, hi]` with distance `≥ 1 / (2000 * n_tot)` from `0`, `1`, and every point of `F`! -/
noncomputable def largeBandGrid (n_tot : ℕ) : Finset ℝ :=
  (Finset.Ico 1 (10000 * n_tot)).image fun k : ℕ => (k : ℝ) / (10000 * (n_tot : ℝ))

lemma largeBandGrid_pick {n_tot : ℕ} (hn : 1 ≤ n_tot)
    (F : Finset ℝ) (lo hi : ℝ) (hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1)
    (hlen : 1 / (20 * (n_tot : ℝ)) ≤ hi - lo)
    (hF_sparse : (F.filter fun y => lo - 1 / (2000 * (n_tot : ℝ)) ≤ y ∧ y ≤ hi + 1 / (2000 * (n_tot : ℝ))).card ≤ 12) :
    ∃ x ∈ largeBandGrid n_tot,
      lo ≤ x ∧ x ≤ hi ∧
      1 / (2000 * (n_tot : ℝ)) ≤ x ∧ x ≤ 1 - 1 / (2000 * (n_tot : ℝ)) ∧
      ∀ y ∈ F, 1 / (2000 * (n_tot : ℝ)) ≤ |x - y| := by
  classical
  have hn_pos : (0 : ℝ) < (n_tot : ℝ) := by exact_mod_cast hn
  let M : ℕ := 10000 * n_tot
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let lo' : ℝ := max lo (5 / (M : ℝ))
  let hi' : ℝ := min hi (1 - 5 / (M : ℝ))
  have h5_eq : 5 / (M : ℝ) = 1 / (2000 * (n_tot : ℝ)) := by dsimp only [M]; push_cast; field_simp [hn_pos.ne']; ring
  have hlen' : 490 / (M : ℝ) ≤ hi' - lo' := by
    have h500 : 500 / (M : ℝ) = 1 / (20 * (n_tot : ℝ)) := by dsimp only [M]; push_cast; field_simp [hn_pos.ne']; ring
    have hlo_le : lo' ≤ lo + 5 / (M : ℝ) := max_le (by linarith only [show (0 : ℝ) ≤ 5 / (M : ℝ) by positivity]) (by linarith only [hlo0])
    have hhi_ge : hi - 5 / (M : ℝ) ≤ hi' := le_min (by linarith only [show (0 : ℝ) ≤ 5 / (M : ℝ) by positivity]) (by linarith only [hhi1])
    have h490 : (490 : ℝ) / (M : ℝ) = 500 / (M : ℝ) - 5 / (M : ℝ) - 5 / (M : ℝ) := by ring
    linarith only [hlen, h500, hlo_le, hhi_ge, h490]
  let kL : ℕ := Int.toNat ⌈lo' * (M : ℝ)⌉
  let kR : ℕ := Int.toNat ⌊hi' * (M : ℝ)⌋
  have hlo'_nn : 0 ≤ lo' := le_max_of_le_right (by positivity)
  have hhi'_nn : 0 ≤ hi' := by linarith only [hlo'_nn, hlen', show (0 : ℝ) ≤ 490 / (M : ℝ) by positivity]
  have hkL_ge : lo' * (M : ℝ) ≤ (kL : ℝ) := by
    have h1 : (0 : ℤ) ≤ ⌈lo' * (M : ℝ)⌉ := Int.ceil_nonneg (mul_nonneg hlo'_nn hM_r.le)
    have hcast : (kL : ℝ) = (⌈lo' * (M : ℝ)⌉ : ℝ) := by dsimp only [kL]; exact_mod_cast Int.toNat_of_nonneg h1
    rw [hcast]; exact Int.le_ceil _
  have hkL_lt : (kL : ℝ) < lo' * (M : ℝ) + 1 := by
    have h1 : (0 : ℤ) ≤ ⌈lo' * (M : ℝ)⌉ := Int.ceil_nonneg (mul_nonneg hlo'_nn hM_r.le)
    have hcast : (kL : ℝ) = (⌈lo' * (M : ℝ)⌉ : ℝ) := by dsimp only [kL]; exact_mod_cast Int.toNat_of_nonneg h1
    rw [hcast]; exact Int.ceil_lt_add_one _
  have hkR_le : (kR : ℝ) ≤ hi' * (M : ℝ) := by
    have h1 : (0 : ℤ) ≤ ⌊hi' * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hhi'_nn hM_r.le)
    have hcast : (kR : ℝ) = (⌊hi' * (M : ℝ)⌋ : ℝ) := by dsimp only [kR]; exact_mod_cast Int.toNat_of_nonneg h1
    rw [hcast]; exact Int.floor_le _
  have hkR_gt : hi' * (M : ℝ) - 1 < (kR : ℝ) := by
    have h1 : (0 : ℤ) ≤ ⌊hi' * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hhi'_nn hM_r.le)
    have hcast : (kR : ℝ) = (⌊hi' * (M : ℝ)⌋ : ℝ) := by dsimp only [kR]; exact_mod_cast Int.toNat_of_nonneg h1
    rw [hcast]; linarith only [Int.lt_floor_add_one (hi' * (M : ℝ))]
  have hdiff_M : 490 ≤ hi' * (M : ℝ) - lo' * (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlen' hM_r.le
    rw [div_mul_cancel₀ _ hM_r.ne'] at h1; linarith only [h1]
  have hIcc_card : 400 ≤ (Finset.Icc kL kR).card := by
    rw [Nat.card_Icc]
    have hk_diff : (488 : ℝ) ≤ (kR : ℝ) - (kL : ℝ) := by linarith only [hdiff_M, hkL_lt, hkR_gt]
    have : kL + 400 ≤ kR := by
      by_contra hlt; push Not at hlt
      have : (kR : ℝ) < (kL : ℝ) + 400 := by exact_mod_cast hlt
      linarith only [this, hk_diff]
    omega
  let Fnear := F.filter fun y => lo - 1 / (2000 * (n_tot : ℝ)) ≤ y ∧ y ≤ hi + 1 / (2000 * (n_tot : ℝ))
  let badFor : ℝ → Finset ℕ := fun y => (Finset.Icc kL kR).filter fun k => |(k : ℝ) / (M : ℝ) - y| < 5 / (M : ℝ)
  have hbad_card : ∀ y : ℝ, (badFor y).card ≤ 11 := fun y => by
    by_cases he : (badFor y) = ∅
    · simp [he]
    · obtain ⟨kmin, hkmin, hkmin_le⟩ := (badFor y).exists_min_image id (Finset.nonempty_iff_ne_empty.mpr he)
      have hsub : badFor y ⊆ Finset.Icc kmin (kmin + 10) := fun k hk => by
        rw [Finset.mem_Icc]
        refine ⟨hkmin_le k hk, ?_⟩
        have h1 := (Finset.mem_filter.mp hkmin).2
        have h2 := (Finset.mem_filter.mp hk).2
        have hdist : |(k : ℝ) / (M : ℝ) - (kmin : ℝ) / (M : ℝ)| < 10 / (M : ℝ) := by
          have htri := abs_sub ((k : ℝ) / (M : ℝ) - y) ((kmin : ℝ) / (M : ℝ) - y)
          rw [sub_sub_sub_cancel_right] at htri
          have h10 : (10 : ℝ) / (M : ℝ) = 5 / (M : ℝ) + 5 / (M : ℝ) := by ring
          linarith only [htri, h1, h2, h10]
        rw [← sub_div, abs_div, abs_of_pos hM_r, div_lt_div_iff_of_pos_right hM_r] at hdist
        have hge : (kmin : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkmin_le k hk
        rw [abs_of_nonneg (by linarith only [hge])] at hdist
        by_contra hgt; push Not at hgt
        have : (kmin : ℝ) + 11 ≤ (k : ℝ) := by exact_mod_cast hgt
        linarith only [this, hdist]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  let badAll : Finset ℕ := Fnear.biUnion badFor
  have hbadAll_card : badAll.card < (Finset.Icc kL kR).card := by
    calc badAll.card ≤ ∑ y ∈ Fnear, (badFor y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Fnear, 11 := Finset.sum_le_sum fun y _ => hbad_card y
      _ = Fnear.card * 11 := by simp
      _ ≤ 12 * 11 := Nat.mul_le_mul_right 11 hF_sparse
      _ < 400 := by norm_num
      _ ≤ (Finset.Icc kL kR).card := hIcc_card
  obtain ⟨k, hk_mem, hk_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadAll_card
  have hk_bounds : kL ≤ k ∧ k ≤ kR := Finset.mem_Icc.mp hk_mem
  let x : ℝ := (k : ℝ) / (M : ℝ)
  have hx_lo' : lo' ≤ x := by
    dsimp only [x]; rw [le_div_iff₀ hM_r]
    exact hkL_ge.trans (by exact_mod_cast hk_bounds.1)
  have hx_hi' : x ≤ hi' := by
    dsimp only [x]; rw [div_le_iff₀ hM_r]
    exact (by exact_mod_cast hk_bounds.2 : (k : ℝ) ≤ (kR : ℝ)).trans hkR_le
  have hk_ge1 : 1 ≤ k := by
    have h1 : (5 : ℝ) ≤ (k : ℝ) := by
      have : (5 / (M : ℝ)) * (M : ℝ) ≤ x * (M : ℝ) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hx_lo') hM_r.le
      dsimp only [x] at this; rw [div_mul_cancel₀ _ hM_r.ne', div_mul_cancel₀ _ hM_r.ne'] at this; exact this
    by_contra h0; push Not at h0; have : k = 0 := by omega
    subst this; norm_num at h1
  have hk_ltM : k < M := by
    have h1 : (k : ℝ) ≤ (M : ℝ) - 5 := by
      have : x * (M : ℝ) ≤ (1 - 5 / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right (hx_hi'.trans (min_le_right _ _)) hM_r.le
      dsimp only [x] at this; rw [div_mul_cancel₀ _ hM_r.ne', sub_mul, one_mul, div_mul_cancel₀ _ hM_r.ne'] at this; exact this
    by_contra hge; push Not at hge
    have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    linarith only [this, h1]
  refine ⟨x, Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk_ge1, hk_ltM⟩, by dsimp only [x, M]; push_cast; rfl⟩,
    (le_max_left _ _).trans hx_lo', hx_hi'.trans (min_le_left _ _),
    by rw [← h5_eq]; exact (le_max_right _ _).trans hx_lo',
    by rw [← h5_eq]; exact hx_hi'.trans (min_le_right _ _), fun y hyF => ?_⟩
  by_cases hyN : y ∈ Fnear
  · by_contra hlt; push Not at hlt
    rw [← h5_eq] at hlt
    exact hk_not_bad (Finset.mem_biUnion.mpr ⟨y, hyN, Finset.mem_filter.mpr ⟨hk_mem, hlt⟩⟩)
  · dsimp only [Fnear] at hyN; rw [Finset.mem_filter] at hyN
    have hnot : ¬(lo - 1 / (2000 * (n_tot : ℝ)) ≤ y ∧ y ≤ hi + 1 / (2000 * (n_tot : ℝ))) := fun h => hyN ⟨hyF, h⟩
    have hx_lo : lo ≤ x := (le_max_left _ _).trans hx_lo'
    have hx_hi : x ≤ hi := hx_hi'.trans (min_le_left _ _)
    by_cases h1 : y < lo - 1 / (2000 * (n_tot : ℝ))
    · rw [abs_of_pos (by linarith only [hx_lo, h1, show (0 : ℝ) < 1 / (2000 * (n_tot : ℝ)) by positivity])]; linarith only [hx_lo, h1]
    · push Not at h1
      have h2 : hi + 1 / (2000 * (n_tot : ℝ)) < y := lt_of_not_ge fun hle => hnot ⟨h1, hle⟩
      rw [abs_of_neg (by linarith only [hx_hi, h2, show (0 : ℝ) < 1 / (2000 * (n_tot : ℝ)) by positivity])]; linarith only [hx_hi, h2]

/-- **Single-prior representative term (`Section 10.3`)** in quotient `H / K` with cost parameter `b`,
seminorm scale `semBd`, pairing constant `pairC`, and prescribed priors `ν_node` on dyadic mesh `2^{-j_a}`! -/
structure SinglePriorTerm {d m : ℕ} (E : ExtSpace d m) (H K : Submodule ℝ (Fin m → ℝ))
    (b semBd pairC : ℝ) (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (t : ℝ) where
  node : Fin (2 ^ j_a)
  weight_ge : (1 / 3 : ℝ) ≤ hatWeight j_a t node
  vec : Fin m → ℝ
  mem_H : vec ∈ H
  seminorm_le : extSeminorm E vec ≤ semBd
  pair_le : ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
    |dotProduct (lawMean μ - lawMean (ν_node node)) (E.V.mulVec vec)| ≤
      pairC * costCb E b H K (ν_node node) μ / Real.sqrt (d : ℝ)

noncomputable def SinglePriorTerm.zero {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {H K : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H) {b semBd pairC : ℝ}
    (hb0 : 0 < b) (hsem : 0 ≤ semBd) (hpair : 0 ≤ pairC)
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν : ∀ k, IsProbVec (ν_node k)) (t : ℝ) :
    SinglePriorTerm E H K b semBd pairC j_a ν_node t where
  node := nearestDyadicNode j_a t
  weight_ge := hatWeight_nearest_ge_one_third j_a t t (Or.inr (by rw [sub_self, abs_zero]; positivity))
  vec := 0
  mem_H := H.zero_mem
  seminorm_le := by rw [(extSeminorm_props E).2.1]; exact hsem
  pair_le := fun {μ} hμ => by
    simp only [Matrix.mulVec_zero, dotProduct_zero, abs_zero]
    have hcost_nn := costCb_nonneg hd E hb0 hKH (hν (nearestDyadicNode j_a t)) hμ
    exact div_nonneg (mul_nonneg hpair hcost_nn) (Real.sqrt_nonneg _)

/-- Scaling a `SinglePriorTerm` by `θ ∈ [0, 1]` preserves ALL bounds! -/
noncomputable def SinglePriorTerm.smulUnit {d m : ℕ} {E : ExtSpace d m} {H K : Submodule ℝ (Fin m → ℝ)}
    {b semBd pairC : ℝ} {j_a : ℕ} {ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ} {t : ℝ}
    (T : SinglePriorTerm E H K b semBd pairC j_a ν_node t) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    SinglePriorTerm E H K b semBd pairC j_a ν_node t where
  node := T.node
  weight_ge := T.weight_ge
  vec := θ • T.vec
  mem_H := H.smul_mem θ T.mem_H
  seminorm_le := by
    rw [(extSeminorm_props E).2.2.2.1, abs_of_nonneg hθ0]
    exact (mul_le_mul_of_nonneg_right hθ1 ((extSeminorm_props E).1 _)).trans ((one_mul _).trans_le T.seminorm_le)
  pair_le := fun {μ} hμ => by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hθ0]
    exact (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)).trans ((one_mul _).trans_le (T.pair_le hμ))

/-- **Large-band error decomposition (`Section 10.3`, lines 2517–2528)**:
`≤ 8` `SinglePriorTerm`s (at `b = 1`, `semBd = 4 * C_local * √q`, `pairC = 4 * C_local`)
+ a bounded-1-norm linear combination `∑ j ∈ bandCols, c_j • vHat j` with `∑ |c_j| ≤ 20`! -/
structure LargeBandDecomp {d m n : ℕ} (Ehat : ExtSpace d m) (H_a H_e : Submodule ℝ (Fin m → ℝ))
    (q : ℕ) (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ)
    (bandCols : Finset (Fin n)) (vHat : Fin n → Fin m → ℝ) (t : ℝ) (err : Fin m → ℝ) where
  terms : Fin 8 → SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node t
  indCoeff : Fin n → ℝ
  indCoeff_supp : ∀ j, j ∉ bandCols → indCoeff j = 0
  indCoeff_l1 : ∑ j ∈ bandCols, |indCoeff j| ≤ 20
  mod_He : err - ((∑ r : Fin 8, (terms r).vec) + ∑ j ∈ bandCols, indCoeff j • vHat j) ∈ H_e

/-- **Helper**: independent parallel slot placement for ONE part (slow or fast) across `m_p` periods of
length `p = 1 / m_p`, producing marks in `largeBandGrid n_band` separated by `≥ 1 / (5 * n_scale)`
(where `n_scale ≤ n_band` is the part size bound, giving `≥ 1 / (5 * n_slow)` for slow marks and
`≥ 1 / (5 * n_band)` for fast marks!), avoiding any sparse set `F_base`! -/
private lemma place_part_marks {n_L m_p n_band n_scale : ℕ}
    (hband : 1 ≤ n_band) (hscale : 1 ≤ n_scale) (hsle : n_scale ≤ n_band)
    (_hm_p : 0 < m_p) {p : ℝ} (hp_pos : 0 < p) (hmp_p : (m_p : ℝ) * p = 1)
    (partList : Fin m_p → List (Fin n_L))
    (hpart_nodup : ∀ r, (partList r).Nodup)
    (hpart_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ partList r₁, x ∉ partList r₂)
    (hpart_step : ∀ r, 1 ≤ (partList r).length → 1 / (4 * (n_scale : ℝ)) ≤ p / ((partList r).length : ℝ))
    (F_base : Finset ℝ)
    (hF_base : ∀ u : ℝ, (F_base.filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card ≤ 6) :
    let allItems : Finset (Fin n_L) := Finset.univ.biUnion fun r => (partList r).toFinset
    ∃ tP : Fin n_L → ℝ,
      (∀ i ∈ allItems, tP i ∈ largeBandGrid n_band) ∧
      (∀ i ∈ allItems, 1 / (2000 * (n_band : ℝ)) ≤ tP i ∧ tP i ≤ 1 - 1 / (2000 * (n_band : ℝ))) ∧
      (∀ i₁ ∈ allItems, ∀ i₂ ∈ allItems, i₁ ≠ i₂ → 1 / (5 * (n_scale : ℝ)) ≤ |tP i₁ - tP i₂|) ∧
      (∀ i ∈ allItems, ∀ y ∈ F_base, 1 / (2000 * (n_band : ℝ)) ≤ |tP i - y|) ∧
      (∀ (r : Fin m_p) (u : Fin (partList r).length),
        let item := (partList r)[u.1]
        let τ := (tP item - (r.1 : ℝ) * p) / p
        |τ - ((u.1 : ℝ) + 1 / 2) / ((partList r).length : ℝ)| ≤ 1 / (10 * ((partList r).length : ℝ))) ∧
      (∀ u : ℝ, ((allItems.image tP).filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card ≤ 2) := by
  classical
  intro allItems
  have hnb_pos : (0 : ℝ) < (n_band : ℝ) := by exact_mod_cast hband
  have hns_pos : (0 : ℝ) < (n_scale : ℝ) := by exact_mod_cast hscale
  have hns_le : (n_scale : ℝ) ≤ (n_band : ℝ) := by exact_mod_cast hsle
  have hstep_band : ∀ r, 1 ≤ (partList r).length → 1 / (4 * (n_band : ℝ)) ≤ p / ((partList r).length : ℝ) := fun r hr =>
    (one_div_le_one_div_of_le (by positivity) (by linarith only [hns_le])).trans (hpart_step r hr)
  have hwin_ok : ∀ (r : Fin m_p) (u : Fin (partList r).length),
      let a := (partList r).length
      let lo := (r.1 : ℝ) * p + p * (((u.1 : ℝ) + 2 / 5) / (a : ℝ))
      let hi_s := lo + 1 / (20 * (n_band : ℝ))
      ∃ x ∈ largeBandGrid n_band,
        lo ≤ x ∧ x ≤ (r.1 : ℝ) * p + p * (((u.1 : ℝ) + 3 / 5) / (a : ℝ)) ∧
        1 / (2000 * (n_band : ℝ)) ≤ x ∧ x ≤ 1 - 1 / (2000 * (n_band : ℝ)) ∧
        ∀ y ∈ F_base, 1 / (2000 * (n_band : ℝ)) ≤ |x - y| := fun r u => by
    intro a lo hi_s
    have ha1 : 1 ≤ a := by dsimp only [a]; have := u.2; omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hstep := hstep_band r ha1
    have hhi_s_le : hi_s ≤ (r.1 : ℝ) * p + p * (((u.1 : ℝ) + 3 / 5) / (a : ℝ)) := by
      have hdiff : ((r.1 : ℝ) * p + p * (((u.1 : ℝ) + 3 / 5) / (a : ℝ))) - lo = (1 / 5 : ℝ) * (p / (a : ℝ)) := by
        dsimp only [lo]; ring
      have h20 : (1 : ℝ) / (20 * (n_band : ℝ)) = (1 / 5 : ℝ) * (1 / (4 * (n_band : ℝ))) := by ring
      dsimp only [hi_s]; linarith only [hdiff, hstep, h20]
    have hlo0 : 0 ≤ lo := by dsimp only [lo]; positivity
    have hhi1 : hi_s ≤ 1 := by
      refine hhi_s_le.trans ?_
      have hu_le : (u.1 : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast u.2
      have hfrac : ((u.1 : ℝ) + 3 / 5) / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr (by linarith only [hu_le])
      have hr_le : (r.1 : ℝ) + 1 ≤ (m_p : ℝ) := by exact_mod_cast r.2
      calc (r.1 : ℝ) * p + p * (((u.1 : ℝ) + 3 / 5) / (a : ℝ))
          ≤ (r.1 : ℝ) * p + p * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac hp_pos.le)
        _ = ((r.1 : ℝ) + 1) * p := by ring
        _ ≤ (m_p : ℝ) * p := mul_le_mul_of_nonneg_right hr_le hp_pos.le
        _ = 1 := hmp_p
    have hsub_F : (F_base.filter fun y => lo - 1 / (2000 * (n_band : ℝ)) ≤ y ∧ y ≤ hi_s + 1 / (2000 * (n_band : ℝ))) ⊆
        F_base.filter fun y => lo - 1 / (2000 * (n_band : ℝ)) ≤ y ∧ y ≤ (lo - 1 / (2000 * (n_band : ℝ))) + 1 / (10 * (n_band : ℝ)) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyF, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨hyF, h1, h2.trans ?_⟩
      dsimp only [hi_s]
      have hgap : (1 / (10 * (n_band : ℝ)) - 1 / (20 * (n_band : ℝ)) - 2 / (2000 * (n_band : ℝ))) = 49 / (1000 * (n_band : ℝ)) := by
        field_simp [hnb_pos.ne']; ring
      have hpos : 0 < 49 / (1000 * (n_band : ℝ)) := by positivity
      linarith only [hgap, hpos, show 2 / (2000 * (n_band : ℝ)) = 1 / (2000 * (n_band : ℝ)) + 1 / (2000 * (n_band : ℝ)) by ring]
    have hsparse : (F_base.filter fun y => lo - 1 / (2000 * (n_band : ℝ)) ≤ y ∧ y ≤ hi_s + 1 / (2000 * (n_band : ℝ))).card ≤ 12 :=
      (Finset.card_le_card hsub_F).trans ((hF_base _).trans (by norm_num))
    obtain ⟨x, hxG, hx1, hx2, hx3, hx4, hx5⟩ := largeBandGrid_pick hband F_base lo hi_s hlo0 hhi1 (by dsimp only [hi_s]; linarith only []) hsparse
    exact ⟨x, hxG, hx1, hx2.trans hhi_s_le, hx3, hx4, hx5⟩
  have huniq : ∀ i ∈ allItems, ∃ r : Fin m_p, ∃ u : Fin (partList r).length, (partList r)[u.1] = i := fun i hi => by
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hir) with ⟨idx, hidx, heq⟩
    exact ⟨r, ⟨idx, hidx⟩, heq⟩
  let pickPos : (r : Fin m_p) → (u : Fin (partList r).length) → ℝ := fun r u => Classical.choose (hwin_ok r u)
  let tP : Fin n_L → ℝ := fun i =>
    if h : i ∈ allItems then
      let r := Classical.choose (huniq i h)
      let u := Classical.choose (Classical.choose_spec (huniq i h))
      pickPos r u
    else 0
  have hpick_congr : ∀ (r₁ : Fin m_p) (u₁ : Fin (partList r₁).length) (r₂ : Fin m_p) (u₂ : Fin (partList r₂).length),
      (partList r₁)[u₁.1] = (partList r₂)[u₂.1] → pickPos r₁ u₁ = pickPos r₂ u₂ := fun r₁ u₁ r₂ u₂ heq => by
    have hr : r₁ = r₂ := by
      by_contra hne
      exact hpart_disj r₁ r₂ hne _ (List.getElem_mem u₁.2) (by rw [heq]; exact List.getElem_mem u₂.2)
    subst hr
    have hu : u₁ = u₂ := Fin.ext ((List.Nodup.getElem_inj_iff (hpart_nodup r₁)).mp heq)
    subst hu; rfl
  have htP_eq : ∀ (r : Fin m_p) (u : Fin (partList r).length), tP (partList r)[u.1] = pickPos r u := fun r u => by
    have hmem : (partList r)[u.1] ∈ allItems := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, List.mem_toFinset.mpr (List.getElem_mem u.2)⟩
    dsimp only [tP]; rw [dite_eq_left hmem]
    exact hpick_congr _ _ r u (Classical.choose_spec (Classical.choose_spec (huniq _ hmem)))
  have hsep_pair : ∀ (r₁ : Fin m_p) (u₁ : Fin (partList r₁).length) (r₂ : Fin m_p) (u₂ : Fin (partList r₂).length),
      (r₁.1 < r₂.1 ∨ (r₁ = r₂ ∧ u₁.1 < u₂.1)) →
      1 / (5 * (n_scale : ℝ)) ≤ pickPos r₂ u₂ - pickPos r₁ u₁ := fun r₁ u₁ r₂ u₂ hlt => by
    have h1 := Classical.choose_spec (hwin_ok r₁ u₁)
    have h2 := Classical.choose_spec (hwin_ok r₂ u₂)
    have ha1 : 1 ≤ (partList r₁).length := Nat.pos_of_ne_zero fun h0 => (h0 ▸ u₁).elim0
    have ha2 : 1 ≤ (partList r₂).length := Nat.pos_of_ne_zero fun h0 => (h0 ▸ u₂).elim0
    have hs1 := hpart_step r₁ ha1
    have hs2 := hpart_step r₂ ha2
    rcases hlt with hr_lt | ⟨rfl, hu_lt⟩
    · have hr_le : (r₁.1 : ℝ) + 1 ≤ (r₂.1 : ℝ) := by exact_mod_cast hr_lt
      have hu1_le : (u₁.1 : ℝ) + 1 ≤ ((partList r₁).length : ℝ) := by exact_mod_cast u₁.2
      have ha1_pos : (0 : ℝ) < ((partList r₁).length : ℝ) := by exact_mod_cast ha1
      have ha2_pos : (0 : ℝ) < ((partList r₂).length : ℝ) := by exact_mod_cast ha2
      have hhi1 : pickPos r₁ u₁ ≤ ((r₁.1 : ℝ) + 1) * p - (2 / 5 : ℝ) * (p / ((partList r₁).length : ℝ)) := by
        have hle := h1.2.2.1
        have hbound : (((u₁.1 : ℝ) + 3 / 5) / ((partList r₁).length : ℝ)) ≤ 1 - (2 / 5 : ℝ) / ((partList r₁).length : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one ha1_pos]; linarith only [hu1_le]
        have hm := mul_le_mul_of_nonneg_left hbound hp_pos.le
        linarith only [hle, hm, show (r₁.1 : ℝ) * p + p * (1 - (2 / 5 : ℝ) / ((partList r₁).length : ℝ)) =
          ((r₁.1 : ℝ) + 1) * p - (2 / 5 : ℝ) * (p / ((partList r₁).length : ℝ)) by ring]
      have hlo2 : (r₂.1 : ℝ) * p + (2 / 5 : ℝ) * (p / ((partList r₂).length : ℝ)) ≤ pickPos r₂ u₂ := by
        have hge := h2.2.1
        have hbound : (2 / 5 : ℝ) / ((partList r₂).length : ℝ) ≤ ((u₂.1 : ℝ) + 2 / 5) / ((partList r₂).length : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) u₂.1]) ha2_pos.le
        have hm := mul_le_mul_of_nonneg_left hbound hp_pos.le
        linarith only [hge, hm, show p * ((2 / 5 : ℝ) / ((partList r₂).length : ℝ)) = (2 / 5 : ℝ) * (p / ((partList r₂).length : ℝ)) by ring]
      have hrp : ((r₁.1 : ℝ) + 1) * p ≤ (r₂.1 : ℝ) * p := mul_le_mul_of_nonneg_right hr_le hp_pos.le
      have h5 : (1 : ℝ) / (5 * (n_scale : ℝ)) = (2 / 5 : ℝ) * (1 / (4 * (n_scale : ℝ))) + (2 / 5 : ℝ) * (1 / (4 * (n_scale : ℝ))) := by ring
      linarith only [hhi1, hlo2, hrp, hs1, hs2, h5]
    · have hu_le : (u₁.1 : ℝ) + 1 ≤ (u₂.1 : ℝ) := by exact_mod_cast hu_lt
      have ha_pos : (0 : ℝ) < ((partList r₁).length : ℝ) := by exact_mod_cast ha1
      have hdiff : ((u₂.1 : ℝ) + 2 / 5) / ((partList r₁).length : ℝ) - ((u₁.1 : ℝ) + 3 / 5) / ((partList r₁).length : ℝ) ≥
          (4 / 5 : ℝ) / ((partList r₁).length : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith only [hu_le]) ha_pos.le
      have hm := mul_le_mul_of_nonneg_left hdiff hp_pos.le
      have h1' := h1.2.2.1; have h2' := h2.2.1
      have h5 : (1 : ℝ) / (5 * (n_scale : ℝ)) = (4 / 5 : ℝ) * (1 / (4 * (n_scale : ℝ))) := by ring
      linarith only [h1', h2', hm, hs1, h5, show p * ((4 / 5 : ℝ) / ((partList r₁).length : ℝ)) = (4 / 5 : ℝ) * (p / ((partList r₁).length : ℝ)) by ring]
  have hsep_all : ∀ i₁ ∈ allItems, ∀ i₂ ∈ allItems, i₁ ≠ i₂ → 1 / (5 * (n_scale : ℝ)) ≤ |tP i₁ - tP i₂| := fun i₁ hi₁ i₂ hi₂ hne => by
    obtain ⟨r₁, u₁, rfl⟩ := huniq i₁ hi₁; obtain ⟨r₂, u₂, rfl⟩ := huniq i₂ hi₂
    rw [htP_eq, htP_eq]
    rcases lt_trichotomy r₁.1 r₂.1 with hr_lt | hr_eq | hr_gt
    · have h := hsep_pair r₁ u₁ r₂ u₂ (Or.inl hr_lt)
      rw [abs_sub_comm, abs_of_pos (by linarith only [h, show (0 : ℝ) < 1 / (5 * (n_scale : ℝ)) by positivity])]; exact h
    · have hrE : r₁ = r₂ := Fin.ext hr_eq; subst hrE
      have hune : u₁.1 ≠ u₂.1 := fun h => hne (by congr 1)
      rcases lt_or_gt_of_ne hune with hu_lt | hu_gt
      · have h := hsep_pair r₁ u₁ r₁ u₂ (Or.inr ⟨rfl, hu_lt⟩)
        rw [abs_sub_comm, abs_of_pos (by linarith only [h, show (0 : ℝ) < 1 / (5 * (n_scale : ℝ)) by positivity])]; exact h
      · have h := hsep_pair r₁ u₂ r₁ u₁ (Or.inr ⟨rfl, hu_gt⟩)
        rw [abs_of_pos (by linarith only [h, show (0 : ℝ) < 1 / (5 * (n_scale : ℝ)) by positivity])]; exact h
    · have h := hsep_pair r₂ u₂ r₁ u₁ (Or.inl hr_gt)
      rw [abs_of_pos (by linarith only [h, show (0 : ℝ) < 1 / (5 * (n_scale : ℝ)) by positivity])]; exact h
  refine ⟨tP, fun i hi => ?_, fun i hi => ?_, hsep_all, fun i hi y hy => ?_, fun r u => ?_, fun u => ?_⟩
  · obtain ⟨r, u, rfl⟩ := huniq i hi; rw [htP_eq]; exact (Classical.choose_spec (hwin_ok r u)).1
  · obtain ⟨r, u, rfl⟩ := huniq i hi; rw [htP_eq]
    have h := Classical.choose_spec (hwin_ok r u); exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  · obtain ⟨r, u, rfl⟩ := huniq i hi; rw [htP_eq]; exact (Classical.choose_spec (hwin_ok r u)).2.2.2.2.2 y hy
  · intro item τ; dsimp only [τ, item]; rw [htP_eq]
    have h := Classical.choose_spec (hwin_ok r u)
    have ha1 : 1 ≤ (partList r).length := by have := u.2; omega
    have ha_pos : (0 : ℝ) < ((partList r).length : ℝ) := by exact_mod_cast ha1
    rw [abs_le]; constructor
    · have h1 : ((u.1 : ℝ) + 2 / 5) / ((partList r).length : ℝ) ≤ (pickPos r u - (r.1 : ℝ) * p) / p :=
        (le_div_iff₀ hp_pos).mpr (by linarith only [h.2.1])
      have hdiff : -(1 / (10 * ((partList r).length : ℝ))) =
          ((u.1 : ℝ) + 2 / 5) / ((partList r).length : ℝ) - ((u.1 : ℝ) + 1 / 2) / ((partList r).length : ℝ) := by
        field_simp [ha_pos.ne']; ring
      linarith only [h1, hdiff]
    · have h2 : (pickPos r u - (r.1 : ℝ) * p) / p ≤ ((u.1 : ℝ) + 3 / 5) / ((partList r).length : ℝ) :=
        (div_le_iff₀ hp_pos).mpr (by linarith only [h.2.2.1])
      have hdiff : ((u.1 : ℝ) + 3 / 5) / ((partList r).length : ℝ) - ((u.1 : ℝ) + 1 / 2) / ((partList r).length : ℝ) =
          1 / (10 * ((partList r).length : ℝ)) := by
        field_simp [ha_pos.ne']; ring
      linarith only [h2, hdiff]
  · by_contra hgt; push Not at hgt
    have h2 : 1 < ((allItems.image tP).filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp h2
    rcases Finset.mem_filter.mp hy₁ with ⟨hy₁I, h1a, h1b⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨hy₂I, h2a, h2b⟩
    rcases Finset.mem_image.mp hy₁I with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hy₂I with ⟨i₂, hi₂, rfl⟩
    have hdist := (one_div_le_one_div_of_le (by positivity) (by linarith only [hns_le] : 5 * (n_scale : ℝ) ≤ 5 * (n_band : ℝ))).trans (hsep_all i₁ hi₁ i₂ hi₂ fun h => hne (by rw [h]))
    have hle : |tP i₁ - tP i₂| ≤ 1 / (10 * (n_band : ℝ)) := abs_le.mpr ⟨by linarith only [h1a, h2b], by linarith only [h1b, h2a]⟩
    have hlt_c : 1 / (10 * (n_band : ℝ)) < 1 / (5 * (n_band : ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith only [hnb_pos])
    linarith only [hdist, hle, hlt_c]

/-- **Single-list large-band realization helper (`large_band_list_realize`, Section 10.3)**:
realizes ONE list `inList_L` (`ℓ : Fin 2`) of a large band `β`, avoiding sparse previous marks `F_prev`
(at most `4` per `1/(10 n_band)` interval), returning final marks `tL` in `largeBandGrid n_band`,
≤ 1 slow mark per `h_e`-interval, half of the all-time raw bounds (`E^0`, `Z`, `a_aux`), and ≤ 4
`SinglePriorTerm`s + bounded-1-norm (`≤ 10`) individual combination modulo `H_e`! -/
private lemma large_band_list_pre_bounds {d m_ext q : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)}
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q) :
    (∀ (N : ℕ), 1 ≤ N → (N : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100) →
      (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (1 : ℝ) ^ 6 * (d : ℝ) ∧
      (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) ∧
      (localEll N : ℝ) ≤ 2000 * (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ^ (1 / 12 : ℝ) ∧
      (localEll N : ℝ) ≤ (bandL q : ℝ) ^ (270 : ℕ)) ∧
    C_local ≤ (q : ℝ) ∧
    (bandL q : ℝ) ^ (135 : ℕ) ≤ (q : ℝ) := by
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    have h2 : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (two_pow_bandL_bounds hq2).1)
  have hprop_local_pre : ∀ (N : ℕ), 1 ≤ N → (N : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100) →
      (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (1 : ℝ) ^ 6 * (d : ℝ) ∧
      (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) ∧
      (localEll N : ℝ) ≤ 2000 * (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ^ (1 / 12 : ℝ) ∧
      (localEll N : ℝ) ≤ (bandL q : ℝ) ^ (270 : ℕ) := fun N hN hN_le => by
    have hs_le_2d : (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (1 : ℝ) ^ 6 * (d : ℝ) := by
      have : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * d := hs_hi.trans (Nat.mul_le_mul_left 2 hqd)
      simpa using (show (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (d : ℝ) by exact_mod_cast this)
    have hL_big : (10 : ℝ) ^ (100 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast bandL_ge_10_pow_100 hq
    have hL_ge2 : 2 ≤ bandL q := by have := bandL_ge_two_pow_30 hq; omega
    have h2N_le : 2 + N ≤ 2 ^ ((bandL q) ^ 270) := by
      have hreal : (2 + N : ℝ) ≤ (2 : ℝ) ^ ((bandL q) ^ 270 : ℕ) := by
        have hM1 : (1 : ℝ) ≤ (bandM q) ^ ((bandW q : ℝ) + 100) :=
          (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by positivity))
        have h22_M : 22 * (bandM q) ^ ((bandW q : ℝ) + 100) ≤ (bandM q) ^ ((bandW q : ℝ) + 105) := by
          have hM5 : (22 : ℝ) ≤ (bandM q) ^ (5 : ℝ) := by
            have hM2 : (2 : ℝ) ≤ bandM q := by
              unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans hL_big) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
            calc (22 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
              _ ≤ (bandM q) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 5
              _ = (bandM q) ^ (5 : ℝ) := (Real.rpow_natCast _ _).symm
          calc _ ≤ (bandM q) ^ (5 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 100) := mul_le_mul_of_nonneg_right hM5 (by positivity)
            _ = (bandM q) ^ ((bandW q : ℝ) + 105) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
        have hexp : (bandL q : ℝ) ^ (8 : ℕ) * ((bandW q : ℝ) + 105) ≤ ((bandL q) ^ 270 : ℕ) := by
          unfold bandW; push_cast
          have h105 : (105 : ℝ) ≤ (bandL q : ℝ) ^ (256 : ℕ) := by
            have h10 : (105 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (105 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans hL_big
            exact h10.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [h10]) (by norm_num)))
          have h2L : (2 : ℝ) ≤ (bandL q : ℝ) ^ (6 : ℕ) := by
            exact_mod_cast hL_ge2.trans (Nat.le_self_pow (by norm_num : 6 ≠ 0) (bandL q))
          calc (bandL q : ℝ) ^ (8 : ℕ) * ((bandL q : ℝ) ^ (256 : ℕ) + 105)
              ≤ (bandL q : ℝ) ^ (8 : ℕ) * (2 * (bandL q : ℝ) ^ (256 : ℕ)) := mul_le_mul_of_nonneg_left (by linarith only [h105]) (by positivity)
            _ = 2 * (bandL q : ℝ) ^ (264 : ℕ) := by ring
            _ ≤ (bandL q : ℝ) ^ (6 : ℕ) * (bandL q : ℝ) ^ (264 : ℕ) := mul_le_mul_of_nonneg_right h2L (by positivity)
            _ = (bandL q : ℝ) ^ (270 : ℕ) := by ring
        calc (2 + (N : ℝ)) ≤ 22 * (bandM q) ^ ((bandW q : ℝ) + 100) := by linarith only [hN_le, hM1]
          _ ≤ (bandM q) ^ ((bandW q : ℝ) + 105) := h22_M
          _ = (2 : ℝ) ^ ((bandL q : ℝ) ^ (8 : ℕ) * ((bandW q : ℝ) + 105)) := by unfold bandM; rw [← Real.rpow_mul (by norm_num)]
          _ ≤ (2 : ℝ) ^ (((bandL q) ^ 270 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (2 : ℝ) ^ ((bandL q) ^ 270 : ℕ) := Real.rpow_natCast _ _
      exact_mod_cast (by simpa using hreal : ((2 + N : ℕ) : ℝ) ≤ ((2 ^ ((bandL q) ^ 270) : ℕ) : ℝ))
    have hell_r : (localEll N : ℝ) ≤ (bandL q : ℝ) ^ (270 : ℕ) := by
      unfold localEll; exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).mpr h2N_le
    have hL_log : (bandL q : ℝ) ≤ 2 + Real.logb 2 (2 * (d : ℝ)) := by
      have h1 := (two_pow_bandL_bounds hq2).1
      have h2 : (2 : ℝ) ^ ((bandL q : ℝ) - 2) ≤ 2 * (d : ℝ) := by
        have hqd_r : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
        linarith only [h1, hqd_r, hd_pos]
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      linarith only [hlog]
    have hs_r : ((bandL q : ℝ) ^ (4000 : ℕ)) ≤ (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) := by
      unfold bandB at hs_lo; exact_mod_cast hs_lo
    have hrt : (bandL q : ℝ) ^ (270 : ℕ) ≤ (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ^ (1 / 12 : ℝ) := by
      calc (bandL q : ℝ) ^ (270 : ℕ) = (bandL q : ℝ) ^ (270 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (bandL q : ℝ) ^ ((4000 : ℝ) * (1 / 12 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ bandL q)) (by norm_num)
        _ = ((bandL q : ℝ) ^ (4000 : ℕ)) ^ (1 / 12 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_cast
        _ ≤ (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ^ (1 / 12 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hs_r (by norm_num)
    exact ⟨hs_le_2d, hell_r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_log 270),
      by linarith only [hell_r, hrt, (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ^ (1 / 12 : ℝ))],
      hell_r⟩
  -- Key numerical absorptions from `eq_hierarchy`:
  have hC_loc_q : C_local ≤ (q : ℝ) := by
    have hL10000 : (2 : ℝ) ^ (10000 : ℝ) ≤ (bandL q : ℝ) := by
      have h1 : (2 : ℝ) ^ (10000 : ℕ) ≤ (bandL q : ℝ) := by exact_mod_cast bandL_ge_two_pow_10000 hq
      rwa [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp_le : (2500003 : ℝ) ^ (270 : ℕ) + 2000000 ≤ (bandL q : ℝ) - 2 := by
      have hbase : (2500003 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
      have hp1 : (2500003 : ℝ) ^ (270 : ℕ) ≤ (2 : ℝ) ^ (5940 : ℝ) := by
        calc (2500003 : ℝ) ^ (270 : ℕ) ≤ ((2 : ℝ) ^ (22 : ℕ)) ^ (270 : ℕ) := pow_le_pow_left₀ (by norm_num) hbase 270
          _ = ((2 : ℝ) ^ (22 : ℝ)) ^ (270 : ℝ) := by
              simp only [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, show (270 : ℝ) = ((270 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ = (2 : ℝ) ^ (5940 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; norm_num
      have hp2 : (2000002 : ℝ) ≤ (2 : ℝ) ^ (5940 : ℝ) := by
        calc (2000002 : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
          _ = (2 : ℝ) ^ (22 : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (2 : ℝ) ^ (5940 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsum : (2 : ℝ) ^ (5940 : ℝ) + (2 : ℝ) ^ (5940 : ℝ) ≤ (2 : ℝ) ^ (10000 : ℝ) := by
        have h2 : (2 : ℝ) ^ (5940 : ℝ) + (2 : ℝ) ^ (5940 : ℝ) = (2 : ℝ) ^ (5941 : ℝ) := by
          have : (2 : ℝ) ^ (5940 : ℝ) + (2 : ℝ) ^ (5940 : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (5940 : ℝ) := by rw [Real.rpow_one]; ring
          rw [this, ← Real.rpow_add (by norm_num)]; congr 1; norm_num
        rw [h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hcomb : (2500003 : ℝ) ^ (270 : ℕ) + 2000002 ≤ (bandL q : ℝ) :=
        (add_le_add hp1 hp2).trans (hsum.trans hL10000)
      exact le_sub_iff_add_le.mpr (by rw [add_assoc, show (2000000 : ℝ) + 2 = 2000002 by norm_num]; exact hcomb)
    unfold C_local
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans (two_pow_bandL_bounds hq2).1
  have hL_lt_q : (bandL q : ℝ) ^ (135 : ℕ) ≤ (q : ℝ) := by
    have h1 := (eq_hierarchy hq).2.2.2.1
    -- `bandL q ^ 4000 = bandB q < q^{1/4} ≤ q`!
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast (show 1 ≤ bandL q by have := bandL_ge_two_pow_30 hq; omega)
    have hpow : (bandL q : ℝ) ^ (135 : ℕ) ≤ 2 * (bandB q : ℝ) := by
      unfold bandB; push_cast
      have : (bandL q : ℝ) ^ (135 : ℕ) ≤ (bandL q : ℝ) ^ (4000 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
      linarith only [this, (by positivity : (0 : ℝ) ≤ (bandL q : ℝ) ^ (4000 : ℕ))]
    have hq4 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq_big]) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    linarith only [hpow, h1, hq4]
  exact ⟨hprop_local_pre, hC_loc_q, hL_lt_q⟩

private lemma large_band_cut_step {d m_ext q n N_act : ℕ}
    (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)} (hHeHa : H_e ≤ H_a)
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (inList_L : Finset (Fin n)) (hn_L : 1 ≤ inList_L.card)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_mem : ∀ j ∈ inList_L, vHat j ∈ H_a)
    (hvHat_norm : ∀ j ∈ inList_L, extStarNorm Ehat (vHat j) ≤ 2)
    (availBlk : Finset (Fin data.k))
    (hvHat_mod_He : ∀ c : Fin n → ℝ,
      (∀ j, j ∉ inList_L → c j = 0) →
      (∀ b ∈ availBlk, ∑ j ∈ inList_L, c j * data.Z b j = 0) →
      (∑ j ∈ inList_L, c j • vHat j) ∈ H_e)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ u : Fin data.k → ℝ, (∀ b, b ∉ availBlk → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ j ∈ inList_L, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ j ∈ inList_L, (data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' j b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ j ∈ inList_L, |∑ b : Fin data.k, R' j b * u b| ≤ 2 * l2Norm u)
    (j_p : ℕ) (hjp1 : 1 ≤ j_p)
    (hL_np : 1 ≤ j_p → ∀ j ∈ inList_L, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)))
    (hL_card_p : (inList_L.card : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ 4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ α r b, |cAct α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_p : ∀ α b, (∃ r, cAct α r b ≠ 0) →
      (j_p = 0 → jAct α = 0) ∧
      (1 ≤ j_p → (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (bandM q) ^ (-100 : ℝ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      qTilde.eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x)
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1)
    (tPre : Fin inList_L.card → ℝ)
    (htPre_err : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
      |∑ i : Fin inList_L.card, ((if tPre i ≤ x then (1 : ℝ) else 0) - qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) x) *
          largeBandInitRows data R' a_aux p ((inList_L.orderEmbOfFin rfl).toEmbedding i)| ≤
        30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12)
    (piece : Fin (2 ^ j_p + 1) → Finset (Fin inList_L.card))
    (hpiece_def : ∀ k : Fin (2 ^ j_p + 1), piece k =
      if k.1 = 0 then Finset.univ.filter fun i => tPre i ≤ (2 : ℝ) ^ (-(j_p : ℤ)) / 2
      else if k.1 < 2 ^ j_p then Finset.univ.filter fun i => (k.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) - (2 : ℝ) ^ (-(j_p : ℤ)) / 2 < tPre i ∧ tPre i ≤ (k.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) + (2 : ℝ) ^ (-(j_p : ℤ)) / 2
      else Finset.univ.filter fun i => 1 - (2 : ℝ) ^ (-(j_p : ℤ)) / 2 < tPre i)
    (hpiece_card : ∀ k : Fin (2 ^ j_p + 1), ((piece k).card : ℝ) ≤ 6 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (k : Fin (2 ^ j_p + 1)) (hk1 : 1 ≤ k.1) (hkm : k.1 < 2 ^ j_p) :
    let n_L := inList_L.card
    let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
    let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
    let tk : ℝ := (k.1 : ℝ) * p
    let beforeK : Finset (Fin n_L) := Finset.univ.filter fun i => tPre i ≤ tk - p / 2
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ (leftK : Finset (Fin n_L)) (eK : Fin m_ext → ℝ),
      leftK ⊆ piece k ∧
      eK ∈ H_a ∧
      ((∑ i ∈ beforeK, vHat (emb i)) + (∑ i ∈ leftK, vHat (emb i)) -
        ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)) - eK ∈ H_e ∧
      extSeminorm Ehat eK ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
      (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec eK)| ≤
          4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) ∧
      (∀ c : Fin q, |(∑ i ∈ beforeK, E0 c (emb i)) + (∑ i ∈ leftK, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
      l2Norm (fun b : Fin data.k => (∑ i ∈ beforeK, data.Z b (emb i)) + (∑ i ∈ leftK, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
      (∀ r : ℕ+, |(∑ i ∈ beforeK, a_aux r (emb i)) + (∑ i ∈ leftK, a_aux r (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * a_aux r (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r.1 : ℝ) ^ 12) := by
  classical
  intro n_L emb p tk beforeK E0
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (show (data.k : ℝ) ≤ 2 * (q : ℝ) by nlinarith only [h1, hinv, hq_pos])
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    have h2 : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (two_pow_bandL_bounds hq2).1)
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  have hsum_L : ∀ {E : Type} [AddCommMonoid E] (f : Fin n → E), ∑ j ∈ inList_L, f j = ∑ i : Fin n_L, f (emb i) := fun f =>
    (Finset.sum_bij (fun (i : Fin n_L) _ => emb i) (fun i _ => hemb_mem i) (fun _ _ _ _ h => emb.injective h)
      (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
        rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
  let m_p : ℕ := 2 ^ j_p
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hmp_p : (m_p : ℝ) * p = 1 := by
    dsimp only [m_p, p]; rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hZ_abs : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ Zsc := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ Zsc ^ 2 :=
      (Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
        ((data.Z_full_norm j).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
  have hE0_abs : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hε := (eq_ranktree_preconds hq).1; have hd0 : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hd0, div_le_one hd0]
    have hsq : (data.E c j) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 :=
      (Finset.single_le_sum (f := fun c' : Fin q => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans
        ((data.E_norm j).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd0.le] at hrt
  obtain ⟨hprop_local_pre, hC_loc_q, _⟩ := large_band_list_pre_bounds hd hq hqd hs_lo hs_hi
  have hrows_bd := largeBandInitRows_bound hq data R' hR'_entry a_aux ha_aux
  have hinit_q40 : ∀ row : ℕ+, row.1 ≤ largeBandInitCount data → 30004 * (2 ^ 12 : ℝ) * (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (40 : ℕ) := fun row hrow => by
    have h1 : (row.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrow.trans (largeBandInitCount_le hq data))
    have h100 : 100 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith only [hq_big, hq_pos]
    have hp12 : (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 36 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h100) 12).trans_eq (by ring)
    have hconst : (30004 * (2 ^ 12 : ℝ)) ≤ (q : ℝ) ^ 4 :=
      (by norm_num : (30004 * (2 ^ 12 : ℝ)) ≤ (10 ^ 6 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
    calc 30004 * (2 ^ 12 : ℝ) * (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ 36 := mul_le_mul hconst hp12 (by positivity) (by positivity)
      _ = (q : ℝ) ^ (40 : ℕ) := by ring
  have hpiece_eq : piece k = Finset.univ.filter fun i => tk - p / 2 < tPre i ∧ tPre i ≤ tk + p / 2 := by
    rw [hpiece_def k]; dsimp only [tk, p]; rw [ite_eq_right (by omega), ite_eq_left hkm]
  -- Empirical repair `ξ` on `piece k`:
  obtain ⟨ξ, hξ_half, hξ_l1, hξ_E0, hξ_Zc⟩ := large_band_empirical_repair hq hn_L data emb availBlk R'
    hR'_diag hR'_entry
    (fun u hu => by
      have h1 := hImpl u hu
      simp_rw [hsum_L] at h1; exact h1)
    (fun g u hu => by have h1 := hR'_l1 g u hu; rwa [hsum_L] at h1)
    j_p hjp1 (fun i => hL_np hjp1 (emb i) (hemb_mem i)) hL_card_p q_in hN_act jAct cAct hcAct_bd
    (fun α b hnz => (hAct_p α b hnz).2 hjp1) qTilde hqTilde_eq a_aux tPre htPre_err k.1 hk1 hkm
  rw [← hpiece_eq] at hξ_half hξ_l1 hξ_E0 hξ_Zc
  have hM90_le : (bandM q) ^ (-90 : ℝ) ≤ 1 / 4 := by
    have hM4 : (4 : ℝ) ≤ bandM q := by
      unfold bandM; have hL2 : (2 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := by
        have h2 : (2 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
        exact h2.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [h2]) (by norm_num)))
      exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2)
    rw [Real.rpow_neg hM_pos.le, one_div]
    exact inv_anti₀ (by norm_num) (hM4.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
  -- Apply `prop_local` endpoint rounding on `piece k` (handling `piece k = ∅` cleanly with `leftK = ∅, eK = 0`!):
  have hround : ∃ (leftK : Finset (Fin n_L)) (eK : Fin m_ext → ℝ),
      leftK ⊆ piece k ∧ eK ∈ H_a ∧
      eK - (∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) • vHat (emb i)) ∈ H_e ∧
      extSeminorm Ehat eK ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
      (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec eK)| ≤
          4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) ∧
      (∀ row : ℕ+, |∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) * largeBandInitRows data R' a_aux row (emb i)| ≤
        C_local * (row.1 : ℝ) ^ 2) := by
    by_cases hPk0 : piece k = ∅
    · let hzt := SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
        (semBd := 4 * C_local * Real.sqrt (q : ℝ)) (pairC := 4 * C_local)
        (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node tk
      refine ⟨∅, 0, by simp [hPk0], H_a.zero_mem, by simp [hPk0, H_e.zero_mem], hzt.seminorm_le,
        fun {μ} hμ => hzt.pair_le hμ,
        fun row => by simp [hPk0]; exact mul_nonneg C_local_pos.le (sq_nonneg _)⟩
    · set Nk := (piece k).card
      have hNk1 : 1 ≤ Nk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPk0)
      have hNk_le : (Nk : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100) :=
        (hpiece_card k).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      have hpre := hprop_local_pre Nk hNk1 hNk_le
      let eP : Fin Nk ↪ Fin n_L := ((piece k).orderEmbOfFin rfl).toEmbedding
      have heP_mem : ∀ u : Fin Nk, eP u ∈ piece k := fun u => Finset.orderEmbOfFin_mem (piece k) rfl u
      have hsum_P : ∀ {E : Type} [AddCommMonoid E] (f : Fin n_L → E), ∑ i ∈ piece k, f i = ∑ u : Fin Nk, f (eP u) := fun f =>
        (Finset.sum_bij (fun (u : Fin Nk) _ => eP u) (fun u _ => heP_mem u) (fun _ _ _ _ h => eP.injective h)
          (fun i hi => ⟨((piece k).orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
            change (((piece k).orderIsoOfFin rfl) (((piece k).orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin n_L) = i
            rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
      have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ (1 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num : (-1 / 32 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
      have hv_half : ∀ u : Fin Nk, extStarNorm Ehat ((1 / 2 : ℝ) • vHat (emb (eP u))) ≤ 1 := fun u => by
        rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith only [hvHat_norm (emb (eP u)) (hemb_mem _)]
      have hξ_01 : ∀ u : Fin Nk, 0 ≤ ξ (eP u) ∧ ξ (eP u) ≤ 1 := fun u => by
        have h1 := abs_le.mp ((hξ_half (eP u) (heP_mem u)).trans hM90_le)
        exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
      have hloc := (prop_local hd Ehat hHeHa hb_lo le_rfl (hν_node (nearestDyadicNode j_a tk))).2 (N := Nk)
      obtain ⟨xK, eHalf, hx01, heH, heK, heSem, hePair, heRow, _⟩ :=
        (hloc hNk1 hpre.1 hpre.2.1
          (v := fun u => (1 / 2 : ℝ) • vHat (emb (eP u))) (fun u => H_a.smul_mem _ (hvHat_mem _ (hemb_mem _))) hv_half
          (a := fun p u => largeBandInitRows data R' a_aux ⟨p + 1, Nat.succ_pos _⟩ (emb (eP u)))
          (fun p u => hrows_bd.1 ⟨p + 1, Nat.succ_pos _⟩ (emb (eP u)))).1 (fun u => ξ (eP u)) hξ_01
      let leftK : Finset (Fin n_L) := (Finset.univ.filter fun u : Fin Nk => xK u = 1).image eP
      have hleft_sub : leftK ⊆ piece k := fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩; exact heP_mem u
      have hleft_ind : ∀ u : Fin Nk, (if eP u ∈ leftK then (1 : ℝ) else 0) = xK u := fun u => by
        by_cases hx : xK u = 1
        · rw [ite_eq_left (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩), hx]
        · have hx0 : xK u = 0 := (hx01 u).resolve_right hx
          rw [ite_eq_right (fun hm => by
            rcases Finset.mem_image.mp hm with ⟨u', hu', heq⟩
            have := eP.injective heq; subst this; exact hx (Finset.mem_filter.mp hu').2), hx0]
      have hsqrt_le : 2 * C_local * Real.sqrt (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 4 * C_local * Real.sqrt (q : ℝ) := by
        have h1 : Real.sqrt (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
          have h2 : (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 4 * (q : ℝ) := by
            have : (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hs_hi
            linarith only [this, hq_pos]
          calc _ ≤ Real.sqrt (4 * (q : ℝ)) := Real.sqrt_le_sqrt h2
            _ = Real.sqrt 4 * Real.sqrt (q : ℝ) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (q : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) C_local_pos.le)
        linarith only [this]
      refine ⟨leftK, (2 : ℝ) • eHalf, hleft_sub, H_a.smul_mem 2 heH, ?_, ?_, ?_, ?_⟩
      · have hrew : (2 : ℝ) • eHalf - ∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) • vHat (emb i) =
            (2 : ℝ) • (eHalf - ∑ u : Fin Nk, (xK u - ξ (eP u)) • ((1 / 2 : ℝ) • vHat (emb (eP u)))) := by
          rw [hsum_P, smul_sub, Finset.smul_sum]; congr 1
          refine Finset.sum_congr rfl fun u _ => by rw [hleft_ind u, smul_smul, smul_smul]; ring_nf
        rw [hrew]; exact H_e.smul_mem 2 heK
      · rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left heSem (by norm_num)).trans (by linarith only [hsqrt_le])
      · intro μ hμ
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := mul_le_mul_of_nonneg_left (hePair hμ) (by norm_num : (0 : ℝ) ≤ 2)
        have hnn : 0 ≤ C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ) :=
          (abs_nonneg _).trans (hePair hμ)
        calc 2 * |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec eHalf)|
            ≤ 2 * (C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) := h1
          _ ≤ 4 * (C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) := by linarith only [hnn]
          _ = 4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ) := by ring
      · intro row
        rw [hsum_P]
        have hrew : ∑ u : Fin Nk, ((if eP u ∈ leftK then (1 : ℝ) else 0) - ξ (eP u)) * largeBandInitRows data R' a_aux row (emb (eP u)) =
            ∑ u : Fin Nk, (xK u - ξ (eP u)) * largeBandInitRows data R' a_aux ⟨(row.1 - 1) + 1, Nat.succ_pos _⟩ (emb (eP u)) :=
          Finset.sum_congr rfl fun u _ => by rw [hleft_ind u]; congr 2; exact Subtype.ext (by have := row.2; dsimp only; omega)
        rw [hrew]
        have h1 := heRow (row.1 - 1)
        have hcast : ((row.1 - 1 : ℕ) : ℝ) + 1 = (row.1 : ℝ) := by have := row.2; exact_mod_cast Nat.sub_add_cancel this
        rwa [hcast] at h1
  obtain ⟨leftK, eK, hleft_sub, heK_H, heK_mod, heK_sem, heK_pair, heK_row⟩ := hround
  -- Verify modulo `H_e` congruence using `hξ_Zc` + `hvHat_mod_He`!
  have hcum_mod_He : ((∑ i ∈ beforeK, vHat (emb i)) + (∑ i ∈ leftK, vHat (emb i)) -
      ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)) - eK ∈ H_e := by
    let cDiff : Fin n → ℝ := fun j =>
      if hj : j ∈ inList_L then
        let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
        (if i ∈ beforeK then (1 : ℝ) else 0) + (if i ∈ piece k then ξ i else 0) - qTilde.eval j tk
      else 0
    have hcDiff_sum : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin n → E),
        ∑ j ∈ inList_L, cDiff j • f j =
          (∑ i ∈ beforeK, f (emb i)) + (∑ i ∈ piece k, ξ i • f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk • f (emb i) := fun f => by
      rw [hsum_L]
      have heq : ∀ i : Fin n_L, cDiff (emb i) = (if i ∈ beforeK then (1 : ℝ) else 0) + (if i ∈ piece k then ξ i else 0) - qTilde.eval (emb i) tk := fun i => by
        dsimp only [cDiff]; rw [dite_eq_left (hemb_mem i)]
        have : (inList_L.orderIsoOfFin rfl).symm ⟨emb i, hemb_mem i⟩ = i := (inList_L.orderIsoOfFin rfl).symm_apply_apply i
        rw [this]
      simp_rw [heq, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [← Finset.sum_subset (Finset.subset_univ beforeK) (fun i _ hi => by simp [hi])]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      · rw [← Finset.sum_subset (Finset.subset_univ (piece k)) (fun i _ hi => by simp [hi])]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
    have hcDiff_Zc : ∀ b ∈ availBlk, ∑ j ∈ inList_L, cDiff j * data.Z b j = 0 := fun b hb => by
      have h1 := hcDiff_sum (E := ℝ) (fun j => data.Z b j)
      simp only [smul_eq_mul] at h1; rw [h1, hξ_Zc b hb, sub_self]
    have hmem1 : (∑ j ∈ inList_L, cDiff j • vHat j) ∈ H_e :=
      hvHat_mod_He cDiff (fun j hj => by simp [cDiff, hj]) hcDiff_Zc
    rw [hcDiff_sum vHat] at hmem1
    have hleft_eq : (∑ i ∈ leftK, vHat (emb i)) - (∑ i ∈ piece k, ξ i • vHat (emb i)) =
        ∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) • vHat (emb i) := by
      have h1 : ∑ i ∈ leftK, vHat (emb i) = ∑ i ∈ piece k, (if i ∈ leftK then (1 : ℝ) else 0) • vHat (emb i) := by
        rw [← Finset.sum_subset hleft_sub fun i _ hi => by simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [h1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]
    have hsub_id : ((∑ i ∈ beforeK, vHat (emb i)) + (∑ i ∈ leftK, vHat (emb i)) -
          ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)) - eK =
        ((∑ i ∈ beforeK, vHat (emb i)) + (∑ i ∈ piece k, ξ i • vHat (emb i)) -
          ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)) -
        (eK - ∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) • vHat (emb i)) := by
      rw [← hleft_eq]; abel
    rw [hsub_id]; exact H_e.sub_mem hmem1 heK_mod
  -- Raw cut bounds for ANY row `f : Fin n → ℝ` with `|f j| ≤ 1` (`f = E0 c`, `Z b / Zsc`, `a_aux r`)!
  have hraw_row : ∀ (row : ℕ+) (f : Fin n → ℝ), (∀ j, |f j| ≤ 1) →
      (∀ j, largeBandInitRows data R' a_aux row j = f j) →
      |(∑ i ∈ beforeK, f (emb i)) + (1 / 2 : ℝ) * (∑ i ∈ piece k, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * f (emb i)| ≤
        30004 * (2 ^ 12 : ℝ) * (row.1 : ℝ) ^ 12 + 2 := fun row f hf1 hrow_eq => by
    have htL_nn : 0 ≤ tk - p / 2 := by
      have hk1r : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
      dsimp only [tk]; nlinarith only [hk1r, hp_pos]
    have htR_le1 : tk + p / 2 ≤ 1 := by
      have hkmr : (k.1 : ℝ) + 1 ≤ (m_p : ℝ) := by exact_mod_cast hkm
      dsimp only [tk]; nlinarith only [hkmr, hmp_p, hp_pos]
    have htk01 : 0 ≤ tk ∧ tk ≤ 1 := ⟨by linarith only [htL_nn, hp_pos], by linarith only [htR_le1, hp_pos]⟩
    have hbf_half : (∑ i ∈ beforeK, f (emb i)) + (1 / 2 : ℝ) * (∑ i ∈ piece k, f (emb i)) =
        (1 / 2 : ℝ) * ((∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f (emb i)) +
          (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f (emb i))) := by
      have h1 : ∑ i ∈ beforeK, f (emb i) = ∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f (emb i) := by
        dsimp only [beforeK]; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      have h2 : ∑ i ∈ piece k, f (emb i) =
          (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f (emb i)) -
          (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f (emb i)) := by
        rw [hpiece_eq, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hR : tPre i ≤ tk + p / 2 <;> by_cases hL : tPre i ≤ tk - p / 2
        · simp [hR, hL, not_lt.mpr hL]
        · simp [hR, hL, lt_of_not_ge hL]
        · exfalso; exact hR (hL.trans (by linarith only [hp_pos]))
        · simp [hR, hL]
      rw [h1, h2]; ring
    -- Split into preliminary error + `q_in` midpoint defect (≤ 1) + action kink defect (≤ 1)!
    have hpre_L := htPre_err (tk - p / 2) htL_nn (by linarith only [htR_le1, hp_pos]) row
    have hpre_R := htPre_err (tk + p / 2) (by linarith only [htL_nn, hp_pos]) htR_le1 row
    change |∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * largeBandInitRows data R' a_aux row (emb i)| ≤ _ at hpre_L
    change |∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * largeBandInitRows data R' a_aux row (emb i)| ≤ _ at hpre_R
    simp_rw [hrow_eq] at hpre_L hpre_R
    have hqin_def : |∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * f (emb i)| ≤ 1 := by
      have h1 : ∀ i : Fin n_L, |(1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk| ≤
          2 * (bandD q) ^ (-100 : ℝ) * p := fun i => by
        have hd := q_in.interp_defect_le (emb i) (a := tk - p / 2) (b := tk + p / 2) (t := tk)
          htL_nn (by linarith only [hp_pos]) (by linarith only [hp_pos]) htR_le1
          (θ := 1 / 2) (by norm_num) (by norm_num) (by ring)
        have hrew : (1 - (1 / 2 : ℝ)) * q_in.eval (emb i) (tk - p / 2) + (1 / 2 : ℝ) * q_in.eval (emb i) (tk + p / 2) - q_in.eval (emb i) tk =
            (1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk := by ring
        have hlen : tk + p / 2 - (tk - p / 2) = p := by ring
        rwa [hrew, hlen] at hd
      have hD100 : 8 * (bandM q) ^ ((bandW q : ℝ) + 100) ≤ (bandD q) ^ (100 : ℝ) := by
        have hW100 : ((bandW q : ℝ) + 100) + 10 ≤ 2 * (bandW q : ℝ) := by
          have hL30 := bandL_ge_two_pow_30 hq
          have h110 : 110 ≤ bandL q := (by norm_num : 110 ≤ 2 ^ 30).trans hL30
          have hW110 : (110 : ℝ) ≤ (bandW q : ℝ) := by
            unfold bandW
            exact_mod_cast h110.trans ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
          linarith only [hW110]
        have h8M : (8 : ℝ) ≤ (bandM q) ^ (10 : ℝ) := by
          have hM2 : (2 : ℝ) ≤ bandM q := by
            unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (bandM q) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 3
            _ = (bandM q) ^ (3 : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (bandM q) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
        have hD1 : (1 : ℝ) ≤ bandD q := by unfold bandD; exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
        calc 8 * (bandM q) ^ ((bandW q : ℝ) + 100) ≤ (bandM q) ^ (10 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 100) := mul_le_mul_of_nonneg_right h8M (by positivity)
          _ = (bandM q) ^ (((bandW q : ℝ) + 100) + 10) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
          _ ≤ (bandM q) ^ (2 * (bandW q : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le hW100
          _ ≤ bandD q := hHier.2.2.1 2 (by norm_num) (by norm_num)
          _ = (bandD q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (bandD q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      calc |∑ i : Fin n_L, _| ≤ ∑ i : Fin n_L, 2 * (bandD q) ^ (-100 : ℝ) * p :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact (mul_le_mul (h1 i) (hf1 (emb i)) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
        _ = 2 * ((n_L : ℝ) * p) * (bandD q) ^ (-100 : ℝ) := by simp; ring
        _ ≤ 8 * (bandM q) ^ ((bandW q : ℝ) + 100) * (bandD q) ^ (-100 : ℝ) := by nlinarith only [hL_card_p, show 0 ≤ (bandD q) ^ (-100 : ℝ) by positivity]
        _ ≤ (bandD q) ^ (100 : ℝ) * (bandD q) ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hD100 (by positivity)
        _ = 1 := by rw [← Real.rpow_add hD_pos]; norm_num
    have hact_def : |∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') *
          ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
            hatCtrlScalar (jAct α) (fun r => cAct α r b') tk)| ≤ 1 := by
      have hcol : ∀ b' : Fin data.k, |∑ i : Fin n_L, f (emb i) * R' (emb i) b'| ≤ 2 := fun b' => by
        have h1 := hR'_l1 (data.blockOf b') (Pi.single b' 1) (fun b hb => by
          have hne : b ≠ b' := fun h => hb (h ▸ rfl); simp [hne])
        have h2 : l2Norm (Pi.single b' (1 : ℝ)) = 1 := by unfold l2Norm l2NormSq; simp [Pi.single_apply]
        rw [hsum_L] at h1; simp [Pi.single_apply, h2] at h1
        calc |∑ i : Fin n_L, f (emb i) * R' (emb i) b'| ≤ ∑ i : Fin n_L, |R' (emb i) b'| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
                rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hf1 (emb i)) (abs_nonneg _)).trans_eq (one_mul _))
          _ ≤ 2 := h1
      have hkink : ∀ α b', |(1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
            hatCtrlScalar (jAct α) (fun r => cAct α r b') tk| ≤ 2 * (bandM q) ^ (-100 : ℝ) * (bandT q) ^ (100 : ℝ) := fun α b' => by
        by_cases hnz : ∃ r, cAct α r b' ≠ 0
        · exact (hatCtrlScalar_centered_kink (j := jAct α) (j' := j_p) (fun r => cAct α r b') (by positivity) (fun r => hcAct_bd α r b') hk1 hkm).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hAct_p α b' hnz).2 hjp1) (by norm_num)) (by positivity))
        · push Not at hnz; have h0 : ∀ t, hatCtrlScalar (jAct α) (fun r => cAct α r b') t = 0 := fun t => by simp [hatCtrlScalar, hnz]
          simp [h0]; positivity
      have hdom : (64 * (q : ℝ)) * (2 * (q : ℝ)) * 2 * (2 * (bandT q) ^ (100 : ℝ)) ≤ (bandM q) ^ (100 : ℝ) := by
        have h512 : (512 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
        calc (64 * (q : ℝ)) * (2 * (q : ℝ)) * 2 * (2 * (bandT q) ^ (100 : ℝ))
            = 512 * (q : ℝ) * (q : ℝ) * (bandT q) ^ (100 : ℝ) := by ring
          _ ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) * (bandT q) ^ (100 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h512 hq_pos.le) hq_pos.le) (by positivity)
          _ = (q : ℝ) ^ (3 : ℝ) * (bandT q) ^ (100 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ ≤ bandT q * (bandT q) ^ (100 : ℝ) := mul_le_mul_of_nonneg_right (hHier.1 3 (by norm_num) (by norm_num)) (by positivity)
          _ = (bandT q) ^ (101 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
              rw [← Real.rpow_add hT_pos]; congr 1; norm_num
          _ ≤ bandM q := hHier.2.1 101 (by norm_num) (by norm_num)
          _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (bandM q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
      calc |∑ α : Fin N_act, ∑ b' : Fin data.k, _| ≤ ∑ _α : Fin N_act, ∑ _b' : Fin data.k, 2 * (2 * (bandM q) ^ (-100 : ℝ) * (bandT q) ^ (100 : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => by
                rw [abs_mul]; exact mul_le_mul (hcol b') (hkink α b') (abs_nonneg _) (by norm_num)))
        _ = ((N_act : ℝ) * (data.k : ℝ) * 2 * (2 * (bandT q) ^ (100 : ℝ))) * (bandM q) ^ (-100 : ℝ) := by simp; ring
        _ ≤ ((64 * (q : ℝ)) * (2 * (q : ℝ)) * 2 * (2 * (bandT q) ^ (100 : ℝ))) * (bandM q) ^ (-100 : ℝ) := by
            have hN : (N_act : ℝ) ≤ 64 * (q : ℝ) := by exact_mod_cast hN_act
            have hk : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul hN hk (Nat.cast_nonneg _) (by positivity)) (by norm_num)) (by positivity)) (by positivity)
        _ ≤ (bandM q) ^ (100 : ℝ) * (bandM q) ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hdom (by positivity)
        _ = 1 := by rw [← Real.rpow_add hM_pos]; norm_num
    have hq_exp : ∀ x, 0 ≤ x → x ≤ 1 → ∑ i : Fin n_L, qTilde.eval (emb i) x * f (emb i) =
        (∑ i : Fin n_L, q_in.eval (emb i) x * f (emb i)) +
        ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') x := fun x hx0 hx1 => by
      simp_rw [hqTilde_eq _ x hx0 hx1, add_mul, Finset.sum_add_distrib]; congr 1; simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∑ i ∈ beforeK, f (emb i)) + (1 / 2 : ℝ) * (∑ i ∈ piece k, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * f (emb i) =
        ((1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * f (emb i)) +
          (1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * f (emb i))) +
        (∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * f (emb i)) +
        (∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') *
          ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
            hatCtrlScalar (jAct α) (fun r => cAct α r b') tk)) := by
      rw [hbf_half]
      have hL := hq_exp (tk - p / 2) htL_nn (by linarith only [htR_le1, hp_pos])
      have hR := hq_exp (tk + p / 2) (by linarith only [htL_nn, hp_pos]) htR_le1
      have hM := hq_exp tk htk01.1 htk01.2
      have hsubL : ∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * f (emb i) =
          (∑ i : Fin n_L, (if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) * f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (tk - p / 2) * f (emb i) := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      have hsubR : ∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * f (emb i) =
          (∑ i : Fin n_L, (if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) * f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (tk + p / 2) * f (emb i) := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      have hqmid : ∑ i : Fin n_L, ((1 / 2 : ℝ) * (q_in.eval (emb i) (tk - p / 2) + q_in.eval (emb i) (tk + p / 2)) - q_in.eval (emb i) tk) * f (emb i) =
          (1 / 2 : ℝ) * ((∑ i : Fin n_L, q_in.eval (emb i) (tk - p / 2) * f (emb i)) + ∑ i : Fin n_L, q_in.eval (emb i) (tk + p / 2) * f (emb i)) -
          ∑ i : Fin n_L, q_in.eval (emb i) tk * f (emb i) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hactmid : ∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') *
            ((1 / 2 : ℝ) * (hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2) + hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2)) -
              hatCtrlScalar (jAct α) (fun r => cAct α r b') tk) =
          (1 / 2 : ℝ) * ((∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk - p / 2)) +
            (∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') (tk + p / 2))) -
          (∑ α : Fin N_act, ∑ b' : Fin data.k, (∑ i : Fin n_L, f (emb i) * R' (emb i) b') * hatCtrlScalar (jAct α) (fun r => cAct α r b') tk) := by
        simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b' _ => by ring
      rw [hsubL, hsubR, hqmid, hactmid, hL, hR, hM]; ring
    rw [hsplit]
    have htri3 := abs_add_le ((1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk - p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk - p / 2)) * f (emb i)))
      ((1 / 2 : ℝ) * (∑ i : Fin n_L, ((if tPre i ≤ tk + p / 2 then (1 : ℝ) else 0) - qTilde.eval (emb i) (tk + p / 2)) * f (emb i)))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri3
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add htri3 hqin_def)) hact_def).trans ?_)
    linarith only [hpre_L, hpre_R]
  -- Helper: split `(∑_{beforeK} f + ∑_{leftK} f - target)` into `mid + (ξ - 1/2) + (x - ξ)`!
  have h3split : ∀ f : Fin n → ℝ,
      (∑ i ∈ beforeK, f (emb i)) + (∑ i ∈ leftK, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * f (emb i) =
        ((∑ i ∈ beforeK, f (emb i)) + (1 / 2 : ℝ) * (∑ i ∈ piece k, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * f (emb i)) +
        (∑ i ∈ piece k, (ξ i - 1 / 2) * f (emb i)) +
        (∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) * f (emb i)) := fun f => by
    have hl : ∑ i ∈ leftK, f (emb i) = ∑ i ∈ piece k, (if i ∈ leftK then (1 : ℝ) else 0) * f (emb i) := by
      rw [← Finset.sum_subset hleft_sub fun i _ hi => by simp [hi]]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    have hsum : (1 / 2 : ℝ) * (∑ i ∈ piece k, f (emb i)) + (∑ i ∈ piece k, (ξ i - 1 / 2) * f (emb i)) +
        (∑ i ∈ piece k, ((if i ∈ leftK then (1 : ℝ) else 0) - ξ i) * f (emb i)) = ∑ i ∈ leftK, f (emb i) := by
      rw [hl, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith only [hsum]
  refine ⟨leftK, eK, hleft_sub, heK_H, hcum_mod_He, heK_sem, heK_pair, ?_, ?_, ?_⟩
  · -- `E^0 c` cut error `≤ q^{50}`!
    intro c
    let rowE : ℕ+ := ⟨1 + data.m + data.k + c.1 + 1, by omega⟩
    have hrowE_le : rowE.1 ≤ largeBandInitCount data := by dsimp only [rowE, largeBandInitCount]; have := c.2; omega
    have hrowE_eq : ∀ j, largeBandInitRows data R' a_aux rowE j = E0 c j := fun j => by
      dsimp only [largeBandInitRows, rowE]
      have h0 : 1 + data.m + data.k + c.1 + 1 - 1 ≠ 0 := by omega
      have h1 : ¬(1 + data.m + data.k + c.1 + 1 - 1 - 1 < data.m) := by omega
      have h2 : ¬(1 + data.m + data.k + c.1 + 1 - 1 - 1 - data.m < data.k) := by omega
      have hsub : 1 + data.m + data.k + c.1 + 1 - 1 - 1 - data.m - data.k = c.1 := by omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left (by omega)]
      congr 2; exact Fin.ext (by dsimp only; exact hsub)
    have h1 := (hraw_row rowE (E0 c) (hE0_abs c) hrowE_eq).trans (add_le_add (hinit_q40 rowE hrowE_le) le_rfl)
    have h2 : |∑ i ∈ piece k, (ξ i - 1 / 2) * E0 c (emb i)| ≤ 1 := by
      have hc_sq : (∑ i ∈ piece k, (ξ i - 1 / 2) * E0 c (emb i)) ^ 2 ≤ ((bandM q) ^ (-70 : ℝ)) ^ 2 := by
        have hle := Finset.single_le_sum (f := fun c' : Fin q => (∑ i ∈ piece k, (ξ i - 1 / 2) * E0 c' (emb i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        have hnorm_sq := pow_le_pow_left₀ (l2Norm_nonneg _) hξ_E0 2
        rw [l2Norm_sq] at hnorm_sq; exact hle.trans hnorm_sq
      have hrt := Real.sqrt_le_sqrt hc_sq; rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.rpow_nonneg hM_pos.le _)] at hrt
      exact hrt.trans ((Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num : (-70 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _))
    have h3 := heK_row rowE; simp_rw [hrowE_eq] at h3
    have h3_le : C_local * (rowE.1 : ℝ) ^ 2 ≤ (q : ℝ) ^ (40 : ℕ) := by
      have hr1 : (rowE.1 : ℝ) ≤ (q : ℝ) ^ 3 := by
        have : (rowE.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrowE_le.trans (largeBandInitCount_le hq data))
        nlinarith only [this, hq_big, hq_pos]
      calc C_local * (rowE.1 : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) ^ 3) ^ 2 := mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 2) (sq_nonneg _) hq_pos.le
        _ = (q : ℝ) ^ 7 := by ring
        _ ≤ (q : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)
    rw [h3split (E0 c)]
    have hq50 : 2 * (q : ℝ) ^ (40 : ℕ) + 3 ≤ (q : ℝ) ^ (50 : ℕ) := by
      have h3q : (3 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ) := (by linarith only [hq_big] : (3 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
      have h10 : (3 : ℝ) ≤ (q : ℝ) ^ (10 : ℕ) := (by linarith only [hq_big] : (3 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ))
      linarith only [h3q, hmul, show (q : ℝ) ^ (10 : ℕ) * (q : ℝ) ^ (40 : ℕ) = (q : ℝ) ^ (50 : ℕ) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (h3.trans h3_le)).trans ?_)
    linarith only [hq50]
  · -- Full `Z` cut error `l2Norm ≤ T^7`!
    have hcoord : ∀ b : Fin data.k, |(∑ i ∈ beforeK, data.Z b (emb i)) + (∑ i ∈ leftK, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)| ≤
        Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ)) := fun b => by
      let rowZ : ℕ+ := ⟨1 + data.m + b.1 + 1, by omega⟩
      have hrowZ_le : rowZ.1 ≤ largeBandInitCount data := by dsimp only [rowZ, largeBandInitCount]; have := b.2; omega
      have hrowZ_eq : ∀ j, largeBandInitRows data R' a_aux rowZ j = data.Z b j / Zsc := fun j => by
        dsimp only [largeBandInitRows, rowZ]
        have h0 : 1 + data.m + b.1 + 1 - 1 ≠ 0 := by omega
        have h1 : ¬(1 + data.m + b.1 + 1 - 1 - 1 < data.m) := by omega
        have hsub : 1 + data.m + b.1 + 1 - 1 - 1 - data.m = b.1 := by omega
        rw [ite_eq_right h0, dite_eq_right h1, dite_eq_left (by omega)]
        congr 2; exact Fin.ext (by dsimp only; omega)
      have h1 := (hraw_row rowZ (fun j => data.Z b j / Zsc) (fun j => by rw [abs_div, abs_of_pos hZsc_pos, div_le_one hZsc_pos]; exact hZ_abs b j) hrowZ_eq).trans (add_le_add (hinit_q40 rowZ hrowZ_le) le_rfl)
      have h2 : |∑ i ∈ piece k, (ξ i - 1 / 2) * (data.Z b (emb i) / Zsc)| ≤ (bandT q) ^ (4 : ℝ) := by
        calc _ ≤ ∑ i ∈ piece k, |ξ i - 1 / 2| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_div, abs_of_pos hZsc_pos]
              exact (mul_le_mul_of_nonneg_left ((div_le_one hZsc_pos).mpr (hZ_abs b (emb i))) (abs_nonneg _)).trans_eq (mul_one _))
          _ ≤ (bandT q) ^ (4 : ℝ) := hξ_l1
      have h3 := heK_row rowZ; simp_rw [hrowZ_eq] at h3
      have h3_le : C_local * (rowZ.1 : ℝ) ^ 2 ≤ (q : ℝ) ^ (40 : ℕ) := by
        have hr1 : (rowZ.1 : ℝ) ≤ (q : ℝ) ^ 3 := by
          have : (rowZ.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrowZ_le.trans (largeBandInitCount_le hq data))
          nlinarith only [this, hq_big, hq_pos]
        calc C_local * (rowZ.1 : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) ^ 3) ^ 2 := mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 2) (sq_nonneg _) hq_pos.le
          _ = (q : ℝ) ^ 7 := by ring
          _ ≤ (q : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)
      have hscale_out : (∑ i ∈ beforeK, data.Z b (emb i)) + (∑ i ∈ leftK, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i) =
          Zsc * ((∑ i ∈ beforeK, data.Z b (emb i) / Zsc) + (∑ i ∈ leftK, data.Z b (emb i) / Zsc) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * (data.Z b (emb i) / Zsc)) := by
        rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne']
        · exact Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne']
        · exact Finset.sum_congr rfl fun i _ => by field_simp [hZsc_pos.ne']
      rw [hscale_out, abs_mul, abs_of_pos hZsc_pos, h3split (fun j => data.Z b j / Zsc)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (h3.trans h3_le)).trans ?_)) hZsc_pos.le
      linarith only []
    have hT7 : Real.sqrt (data.k : ℝ) * (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ))) ≤ (bandT q) ^ (7 : ℝ) := by
      have hk_r : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
      have hrtk : Real.sqrt (data.k : ℝ) ≤ 2 * (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hk_r, hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      have hTge2 : (2 : ℝ) ≤ bandT q := (eq_ranktree_preconds hq).2.2.1
      have hq40_T : 2 * (q : ℝ) ^ (40 : ℕ) + 2 ≤ (bandT q) ^ (4 : ℝ) := by
        have hq41 : 2 * (q : ℝ) ^ (40 : ℕ) + 2 ≤ (q : ℝ) ^ (41 : ℝ) := by
          have h2 : (2 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ) := (by linarith only [hq_big] : (2 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
          have h3 : (3 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
          rw [show (41 : ℝ) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hm := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (40 : ℕ))
          linarith only [h2, hm, show (q : ℝ) * (q : ℝ) ^ (40 : ℕ) = (q : ℝ) ^ (41 : ℕ) by ring]
        exact hq41.trans ((hHier.1 41 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hTge2]) (by norm_num))))
      have h16 : (16 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
      calc Real.sqrt (data.k : ℝ) * (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ)))
          ≤ (2 * (q : ℝ)) * (4 * bandT q * (q : ℝ) * (2 * (bandT q) ^ (4 : ℝ))) := by
            have h1 : Zsc ≤ 4 * bandT q * (q : ℝ) := by dsimp only [Zsc]; exact mul_le_mul_of_nonneg_left hrtq (by positivity)
            have hnn1 : 0 ≤ 2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ) := by positivity
            exact mul_le_mul hrtk (mul_le_mul h1 (by linarith only [hq40_T]) hnn1 (by positivity)) (mul_nonneg hZsc_pos.le hnn1) (by positivity)
        _ = 16 * (q : ℝ) * (q : ℝ) * bandT q * (bandT q) ^ (4 : ℝ) := by ring
        _ ≤ (q : ℝ) ^ (3 : ℝ) * (bandT q) ^ (5 : ℝ) := by
            have h3 : 16 * (q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ, pow_two]; nlinarith only [h16, hq_pos]
            have h5 : bandT q * (bandT q) ^ (4 : ℝ) = (bandT q) ^ (5 : ℝ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
              rw [← Real.rpow_add hT_pos]; congr 1; norm_num
            rw [mul_assoc _ (bandT q), h5]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ bandT q * (bandT q) ^ (5 : ℝ) := mul_le_mul_of_nonneg_right (hHier.1 3 (by norm_num) (by norm_num)) (by positivity)
        _ = (bandT q) ^ (6 : ℝ) := by
            conv_lhs => lhs; rw [← Real.rpow_one (bandT q)]
            rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        _ ≤ (bandT q) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hTge2]) (by norm_num)
    unfold l2Norm l2NormSq
    have hsq : ∑ b : Fin data.k, ((∑ i ∈ beforeK, data.Z b (emb i)) + (∑ i ∈ leftK, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) ^ 2 ≤
        (Real.sqrt (data.k : ℝ) * (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ)))) ^ 2 := by
      calc _ ≤ ∑ _b : Fin data.k, (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
        _ = (data.k : ℝ) * (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := by rw [mul_pow (Real.sqrt (data.k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnn_z : 0 ≤ Real.sqrt (data.k : ℝ) * (Zsc * (2 * (q : ℝ) ^ (40 : ℕ) + 2 + (bandT q) ^ (4 : ℝ))) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hZsc_pos.le (by positivity))
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn_z)).trans hT7
  · -- Auxiliary row `r : ℕ+` cut error `≤ T^7 * r^{12}`!
    intro r
    let rowA : ℕ+ := ⟨largeBandInitCount data + r.1, by have := r.2; omega⟩
    have hrowA_eq : ∀ j, largeBandInitRows data R' a_aux rowA j = a_aux r j := fun j => by
      dsimp only [largeBandInitRows, rowA, largeBandInitCount]
      have h0 : 1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 ≠ 0 := by have := r.2; omega
      have h1 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 < data.m) := by have := r.2; omega
      have h2 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m < data.k) := by have := r.2; omega
      have h3 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m - data.k < q) := by have := r.2; omega
      have h4 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m - data.k - q < data.k) := by have := r.2; omega
      have h5 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m - data.k - q - data.k < data.k) := by have := r.2; omega
      have h6 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m - data.k - q - data.k - data.k < data.k * data.k) := by have := r.2; omega
      have h7 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r.1 - 1 - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k < q * data.k) := by have := r.2; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5, dite_eq_right h6, dite_eq_right h7]
      congr 1; exact Subtype.ext (by have := r.2; dsimp only; omega)
    have h1 := hraw_row rowA (a_aux r) (ha_aux r) hrowA_eq
    have h2 : |∑ i ∈ piece k, (ξ i - 1 / 2) * a_aux r (emb i)| ≤ (bandT q) ^ (4 : ℝ) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ha_aux r (emb i)) (abs_nonneg _)).trans_eq (mul_one _))).trans hξ_l1
    have h3 := heK_row rowA; simp_rw [hrowA_eq] at h3
    have hr1 : (1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2
    have hrowA_le : (rowA.1 : ℝ) ≤ (q : ℝ) ^ 3 * (r.1 : ℝ) := by
      have hK : (largeBandInitCount data : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast largeBandInitCount_le hq data
      have h100 : 100 * (q : ℝ) ^ 2 + 1 ≤ (q : ℝ) ^ 3 := by
        have hq2' : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
        nlinarith only [hq_big, hq2']
      dsimp only [rowA]; push_cast; nlinarith only [hK, h100, hr1]
    have hpre_T : 30004 * (2 ^ 12 : ℝ) * (rowA.1 : ℝ) ^ 12 ≤ (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 := by
      have hconst : 30004 * (2 ^ 12 : ℝ) ≤ (q : ℝ) ^ 4 :=
        (by norm_num : 30004 * (2 ^ 12 : ℝ) ≤ (10 ^ 6 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
      have hq40 : (q : ℝ) ^ (40 : ℕ) ≤ (bandT q) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact (hHier.1 40 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num)))
      calc 30004 * (2 ^ 12 : ℝ) * (rowA.1 : ℝ) ^ 12
          ≤ (q : ℝ) ^ 4 * ((q : ℝ) ^ 3 * (r.1 : ℝ)) ^ 12 := mul_le_mul hconst (pow_le_pow_left₀ (Nat.cast_nonneg _) hrowA_le 12) (by positivity) (by positivity)
        _ = (q : ℝ) ^ (40 : ℕ) * (r.1 : ℝ) ^ 12 := by ring
        _ ≤ (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 := mul_le_mul_of_nonneg_right hq40 (by positivity)
    have h3_T : C_local * (rowA.1 : ℝ) ^ 2 ≤ (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 := by
      have hr212 : (r.1 : ℝ) ^ 2 ≤ (r.1 : ℝ) ^ 12 := pow_le_pow_right₀ hr1 (by norm_num)
      have hq7 : (q : ℝ) ^ (7 : ℕ) ≤ (bandT q) ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact (hHier.1 7 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num)))
      calc C_local * (rowA.1 : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) ^ 3 * (r.1 : ℝ)) ^ 2 :=
            mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hrowA_le 2) (sq_nonneg _) hq_pos.le
        _ = (q : ℝ) ^ (7 : ℕ) * (r.1 : ℝ) ^ 2 := by ring
        _ ≤ (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 := mul_le_mul hq7 hr212 (by positivity) (by positivity)
    have hT47 : 4 * (bandT q) ^ (4 : ℝ) ≤ (bandT q) ^ (7 : ℝ) := by
      have hT2 : (2 : ℝ) ≤ bandT q := (eq_ranktree_preconds hq).2.2.1
      have h4T : (4 : ℝ) ≤ (bandT q) ^ (3 : ℝ) := by
        calc (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (bandT q) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hT2 3
          _ = (bandT q) ^ (3 : ℝ) := (Real.rpow_natCast _ _).symm
      calc 4 * (bandT q) ^ (4 : ℝ) ≤ (bandT q) ^ (3 : ℝ) * (bandT q) ^ (4 : ℝ) := mul_le_mul_of_nonneg_right h4T (by positivity)
        _ = (bandT q) ^ (7 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have h2leT : (2 : ℝ) ≤ (bandT q) ^ (4 : ℝ) :=
      (eq_ranktree_preconds hq).2.2.1.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [(eq_ranktree_preconds hq).2.2.1]) (by norm_num)))
    have hr12_ge1 : (1 : ℝ) ≤ (r.1 : ℝ) ^ 12 := one_le_pow₀ hr1
    rw [h3split (a_aux r)]
    have hsum_le : (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 + 2 + (bandT q) ^ (4 : ℝ) + (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 ≤
        4 * (bandT q) ^ (4 : ℝ) * (r.1 : ℝ) ^ 12 := by nlinarith only [h2leT, hr12_ge1, show 0 ≤ (bandT q) ^ (4 : ℝ) by positivity]
    have hm := mul_le_mul_of_nonneg_right hT47 (by positivity : 0 ≤ (r.1 : ℝ) ^ 12)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (h1.trans (add_le_add hpre_T le_rfl)) h2)) (h3.trans h3_T)).trans ?_)
    linarith only [hsum_le, hm]

private lemma large_band_build_periods {d m_ext q n N_act : ℕ}
    (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)} (hHeHa : H_e ≤ H_a)
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (inList_L : Finset (Fin n)) (hn_L : 1 ≤ inList_L.card)
    (hL_grp : ∀ j ∈ inList_L, data.groupOf j ∈ (D.bands β).groups)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_mem : ∀ j ∈ inList_L, vHat j ∈ H_a)
    (hvHat_norm : ∀ j ∈ inList_L, extStarNorm Ehat (vHat j) ≤ 2)
    (availBlk : Finset (Fin data.k))
    (hvHat_mod_He : ∀ c : Fin n → ℝ,
      (∀ j, j ∉ inList_L → c j = 0) →
      (∀ b ∈ availBlk, ∑ j ∈ inList_L, c j * data.Z b j = 0) →
      (∑ j ∈ inList_L, c j • vHat j) ∈ H_e)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ u : Fin data.k → ℝ, (∀ b, b ∉ availBlk → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ j ∈ inList_L, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ j ∈ inList_L, (data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' j b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ j ∈ inList_L, |∑ b : Fin data.k, R' j b * u b| ≤ 2 * l2Norm u)
    (j_p : ℕ)
    (hL_grp_size : ∀ i ∈ (D.bands β).groups, (inList_L.filter fun j => data.groupOf j = i).Nonempty →
      (data.nPre i : ℝ) / 8 ≤ ((inList_L.filter fun j => data.groupOf j = i).card : ℝ))
    (hL_np : 1 ≤ j_p → ∀ j ∈ inList_L, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)))
    (hL_card_p : (inList_L.card : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ 4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ α r b, |cAct α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_p : ∀ α b, (∃ r, cAct α r b ≠ 0) →
      (j_p = 0 → jAct α = 0) ∧
      (1 ≤ j_p → (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (bandM q) ^ (-100 : ℝ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      qTilde.eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x)
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1) :
    let n_L := inList_L.card
    let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
    let m_p : ℕ := 2 ^ j_p
    let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ (periodCols : Fin m_p → Finset (Fin n_L))
      (eCut : Fin (m_p + 1) → (Fin m_ext → ℝ)),
      (∀ r₁ r₂ : Fin m_p, r₁ ≠ r₂ → Disjoint (periodCols r₁) (periodCols r₂)) ∧
      (Finset.univ.biUnion periodCols = (Finset.univ : Finset (Fin n_L))) ∧
      (∀ (r : Fin m_p), ((periodCols r).card : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100)) ∧
      (∀ (r : Fin m_p) (g : Fin data.m),
        (((periodCols r).filter fun i => data.groupOf (emb i) = g).card : ℝ) ≤
          4 * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p) ∧
      (∀ k : Fin (m_p + 1),
        let tk : ℝ := (k.1 : ℝ) * p
        let prefSet : Finset (Fin n_L) := (Finset.univ.filter fun r : Fin m_p => r.1 < k.1).biUnion periodCols
        let errVec : Fin m_ext → ℝ := (∑ i ∈ prefSet, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)
        eCut k ∈ H_a ∧
        errVec - eCut k ∈ H_e ∧
        extSeminorm Ehat (eCut k) ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec (eCut k))| ≤
            4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) ∧
        (∀ c : Fin q, |(∑ i ∈ prefSet, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
        l2Norm (fun b : Fin data.k => (∑ i ∈ prefSet, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
        (∀ r : ℕ+, |(∑ i ∈ prefSet, a_aux r (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * a_aux r (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r.1 : ℝ) ^ 12)) := by
  classical
  intro n_L emb m_p p E0
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    have h2 : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (two_pow_bandL_bounds hq2).1)
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  have hm_p_pos : 0 < m_p := pow_pos (by decide) j_p
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hmp_p : (m_p : ℝ) * p = 1 := by
    dsimp only [m_p, p]; rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  by_cases hjp0 : j_p = 0
  · -- **Single period (`j_p = 0`, `m_p = 1`, `p = 1`)**: `periodCols 0 = univ`, `eCut = 0`, exact 0 error at `t = 0` and `t = 1`!
    have hmp1 : m_p = 1 := by dsimp only [m_p]; rw [hjp0]; norm_num
    have hp1 : p = 1 := by dsimp only [p]; rw [hjp0]; norm_num
    refine ⟨fun _ => Finset.univ, fun _ => 0,
      fun r₁ r₂ hne => absurd (Fin.ext (by have := r₁.2; have := r₂.2; omega)) hne,
      by ext i; simp [Finset.mem_biUnion],
      fun r => by
        rw [Finset.card_univ, Fintype.card_fin]
        have h1 := hL_card_p; rw [show (2 : ℝ) ^ (-(j_p : ℤ)) = 1 from hp1, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)),
      fun r g => by
        rw [hp1, mul_one]
        have hcard : (Finset.univ.filter fun i : Fin n_L => data.groupOf (emb i) = g).card =
            (inList_L.filter fun j => data.groupOf j = g).card :=
          Finset.card_bij (fun i _ => emb i)
            (fun i hi => Finset.mem_filter.mpr ⟨hemb_mem i, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => emb.injective h)
            (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hEq : emb ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) = j := by
                  change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j
                  rw [OrderIso.apply_symm_apply]
                rw [hEq]; exact (Finset.mem_filter.mp hj).2⟩, by
                change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j
                rw [OrderIso.apply_symm_apply]⟩)
        rw [hcard]; linarith only [Nat.cast_nonneg (α := ℝ) (inList_L.filter fun j => data.groupOf j = g).card],
      fun k => ?_⟩
    intro tk prefSet errVec
    have h0or1 : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
    have hzero_all : errVec = 0 ∧
        (∀ c, (∑ i ∈ prefSet, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * E0 c (emb i) = 0) ∧
        (∀ b, (∑ i ∈ prefSet, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i) = 0) ∧
        (∀ r, (∑ i ∈ prefSet, a_aux r (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * a_aux r (emb i) = 0) := by
      rcases h0or1 with hk0 | hk1
      · have htk : tk = 0 := by dsimp only [tk]; rw [hk0]; simp
        have hps : prefSet = ∅ := by ext i; simp [prefSet, hk0]
        simp [errVec, hps, htk, qTilde.eval_zero]
      · have htk : tk = 1 := by dsimp only [tk]; rw [hk1, hp1]; simp
        have hps : prefSet = Finset.univ := by
          ext i; simp only [prefSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, and_true, iff_true]
          exact ⟨⟨0, hm_p_pos⟩, by simp [hk1]⟩
        simp [errVec, hps, htk, qTilde.eval_one]
    let hzero_term := SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
      (semBd := 4 * C_local * Real.sqrt (q : ℝ)) (pairC := 4 * C_local)
      (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node tk
    refine ⟨H_a.zero_mem, by rw [hzero_all.1, sub_self]; exact H_e.zero_mem, hzero_term.seminorm_le,
      fun {μ} hμ => hzero_term.pair_le hμ,
      fun c => by rw [hzero_all.2.1 c, abs_zero]; positivity,
      by unfold l2Norm l2NormSq; simp [hzero_all.2.2.1]; positivity,
      fun r => by rw [hzero_all.2.2.2 r, abs_zero]; positivity⟩
  · -- **Multi-period (`1 ≤ j_p`, `m_p = 2^{j_p} ≥ 2`)**:
    have hjp1 : 1 ≤ j_p := by omega
    have hmp2 : 2 ≤ m_p := by dsimp only [m_p]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j_p := Nat.pow_le_pow_right (by norm_num) hjp1
    -- Step 1A: Preliminary assignment `tPre` via `lem_support` with `largeBandInitRows`!
    have hqT_budget : (bandM q) ^ (-200 : ℝ) ≤ (10 : ℝ) ^ (-9 : ℤ) := by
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
    have hrows_bd := largeBandInitRows_bound hq data R' hR'_entry a_aux ha_aux
    let qSub := qTilde.restrict emb
    obtain ⟨tPre, _, _, htPre_end, _, htPre_err⟩ := lem_support hn_L
      (fun row i => largeBandInitRows data R' a_aux row (emb i)) qSub.z
      (fun row i => hrows_bd.1 row (emb i)) (fun i => hrows_bd.2 (emb i)) qSub.hz
      qSub.γ qSub.m_l qSub.c_l qSub.hγ0 qSub.hγ1 qSub.hm_ge qSub.hc_nn qSub.hγ_bound qSub.hc_sum
      (qSub.hc_le.trans hqT_budget) ∅
    -- Define the `m_p + 1` disjoint centered pieces `piece : Fin (m_p + 1) → Finset (Fin n_L)`!
    let piece : Fin (m_p + 1) → Finset (Fin n_L) := fun k =>
      if k.1 = 0 then Finset.univ.filter fun i => tPre i ≤ p / 2
      else if k.1 < m_p then Finset.univ.filter fun i => (k.1 : ℝ) * p - p / 2 < tPre i ∧ tPre i ≤ (k.1 : ℝ) * p + p / 2
      else Finset.univ.filter fun i => 1 - p / 2 < tPre i
    have hpiece_disj : ∀ k₁ k₂ : Fin (m_p + 1), k₁ ≠ k₂ → Disjoint (piece k₁) (piece k₂) := by
      intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hsep : ∀ a b : Fin (m_p + 1), a.1 < b.1 → i ∈ piece a → i ∈ piece b → False := fun a b hab ha hb => by
        have hab_r : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hab
        have hhi_a : tPre i ≤ (a.1 : ℝ) * p + p / 2 := by
          dsimp only [piece] at ha; split_ifs at ha with ha0 ham
          · rw [ha0]; simp only [Nat.cast_zero, zero_mul, zero_add]; exact (Finset.mem_filter.mp ha).2
          · exact (Finset.mem_filter.mp ha).2.2
          · exfalso; have := b.2; omega
        have hlo_b : (b.1 : ℝ) * p - p / 2 < tPre i := by
          dsimp only [piece] at hb; split_ifs at hb with hb0 hbm
          · omega
          · exact (Finset.mem_filter.mp hb).2.1
          · have hbm_eq : b.1 = m_p := by have := b.2; omega
            rw [hbm_eq, hmp_p]; exact (Finset.mem_filter.mp hb).2
        have hle : (a.1 : ℝ) * p + p / 2 ≤ (b.1 : ℝ) * p - p / 2 := by nlinarith only [hab_r, hp_pos]
        linarith only [hhi_a, hlo_b, hle]
      rcases hlt_or with h | h
      · exact hsep k₁ k₂ h hi₁ hi₂
      · exact hsep k₂ k₁ h hi₂ hi₁
    have hpiece_union : Finset.univ.biUnion piece = (Finset.univ : Finset (Fin n_L)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : tPre i ≤ p / 2
      · exact ⟨⟨0, by omega⟩, by simp [piece, h0]⟩
      · push Not at h0
        by_cases hlast : 1 - p / 2 < tPre i
        · exact ⟨Fin.last m_p, by dsimp only [piece]; rw [ite_eq_right (by simp; omega), ite_eq_right (by simp)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
        · push Not at hlast
          -- Choose `k = Int.toNat ⌊tPre i / p + 1 / 2⌋` (Wait: if `tPre i = (k - 1/2) p`, we want strictly `< tPre i ≤`,
          -- so `k = Int.toNat ⌈tPre i / p - 1 / 2⌉`!)
          let k : ℕ := Int.toNat ⌈tPre i / p - 1 / 2⌉
          have hval_pos : 0 < tPre i / p - 1 / 2 := by
            have : 1 / 2 < tPre i / p := (lt_div_iff₀ hp_pos).mpr (by linarith only [h0])
            linarith only [this]
          have hk_eq : (k : ℝ) = (⌈tPre i / p - 1 / 2⌉ : ℝ) := by
            dsimp only [k]; exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hval_pos.le)
          have hk1 : 1 ≤ k := by
            have hk0_lt : (0 : ℝ) < (k : ℝ) := hval_pos.trans_le (by rw [hk_eq]; exact Int.le_ceil _)
            by_contra hc; push Not at hc; have hk0 : k = 0 := by omega
            rw [hk0, Nat.cast_zero] at hk0_lt; exact lt_irrefl 0 hk0_lt
          have hk_lt : k < m_p := by
            have hle : tPre i / p - 1 / 2 ≤ (m_p : ℝ) - 1 := by
              have h1 : tPre i / p ≤ (m_p : ℝ) - 1 / 2 := by
                rw [div_le_iff₀ hp_pos]; linarith only [hlast, hmp_p]
              linarith only [h1]
            have hceil : ⌈tPre i / p - 1 / 2⌉ ≤ (m_p : ℤ) - 1 := Int.ceil_le.mpr (by push_cast; exact hle)
            have : (k : ℤ) ≤ (m_p : ℤ) - 1 := by
              have hcast : (k : ℤ) = ⌈tPre i / p - 1 / 2⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hval_pos.le)
              linarith only [hcast, hceil]
            omega
          refine ⟨⟨k, by omega⟩, ?_⟩
          dsimp only [piece]; rw [ite_eq_right (by omega), ite_eq_left hk_lt]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · have hceil_lt : (k : ℝ) < (tPre i / p - 1 / 2) + 1 := by rw [hk_eq]; exact Int.ceil_lt_add_one _
            have hm := mul_lt_mul_of_pos_right hceil_lt hp_pos
            rw [add_mul, sub_mul, div_mul_cancel₀ _ hp_pos.ne'] at hm; linarith only [hm]
          · have hle_ceil : tPre i / p - 1 / 2 ≤ (k : ℝ) := by rw [hk_eq]; exact Int.le_ceil _
            have hm := mul_le_mul_of_nonneg_right hle_ceil hp_pos.le
            rw [sub_mul, div_mul_cancel₀ _ hp_pos.ne'] at hm; linarith only [hm]
    -- Helper: preliminary error `≤ q^{40}` on initial rows!
    have hinit_q40 : ∀ row : ℕ+, row.1 ≤ largeBandInitCount data →
        30004 * (2 ^ 12 : ℝ) * (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ (40 : ℕ) := fun row hrow => by
      have h1 : (row.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrow.trans (largeBandInitCount_le hq data))
      have h100 : 100 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith only [hq_big, hq_pos]
      have hp12 : (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 36 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h100) 12).trans_eq (by rw [← pow_mul])
      have hconst : (30004 * (2 ^ 12 : ℝ)) ≤ (q : ℝ) ^ 4 :=
        (by norm_num : (30004 * (2 ^ 12 : ℝ)) ≤ ((10 ^ 6 : ℝ)) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hq_big 4)
      calc 30004 * (2 ^ 12 : ℝ) * (row.1 : ℝ) ^ 12 ≤ (q : ℝ) ^ 4 * (q : ℝ) ^ 36 := mul_le_mul hconst hp12 (by positivity) (by positivity)
        _ = (q : ℝ) ^ 40 := by ring
    -- Bound every piece's group count `card(piece k ∩ g) ≤ (3/2) * m_g * p` (so period count `≤ 4 * m_g * p` and total `≤ 20 * M^{W+100}`)!
    have hpiece_grp_card : ∀ (k : Fin (m_p + 1)) (g : Fin data.m),
        (((piece k).filter fun i => data.groupOf (emb i) = g).card : ℝ) ≤
          (3 / 2 : ℝ) * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p := fun k g => by
      by_cases hge : (inList_L.filter fun j => data.groupOf j = g).card = 0
      · have hempty : (piece k).filter (fun i => data.groupOf (emb i) = g) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hgi
          have hmem : emb i ∈ inList_L.filter (fun j => data.groupOf j = g) := Finset.mem_filter.mpr ⟨hemb_mem i, hgi⟩
          exact absurd (Finset.card_pos.mpr ⟨emb i, hmem⟩) (by omega)
        simp [hempty, hge]
      · have hne : (inList_L.filter fun j => data.groupOf j = g).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hge)
        have ⟨j0, hj0⟩ := hne
        have hg_mem : g ∈ (D.bands β).groups := (Finset.mem_filter.mp hj0).2 ▸ hL_grp j0 (Finset.mem_filter.mp hj0).1
        have hmg_ge : (data.nPre g : ℝ) / 8 ≤ ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) := hL_grp_size g hg_mem hne
        have hnp : (bandM q) ^ (100 : ℝ) ≤ (data.nPre g : ℝ) * p := by
          have := hL_np hjp1 j0 (Finset.mem_filter.mp hj0).1; rwa [(Finset.mem_filter.mp hj0).2] at this
        -- Group-`g` row in `largeBandInitRows`: index `g.1 + 2`!
        let rowG : ℕ+ := ⟨g.1 + 2, by omega⟩
        have hrowG_le : rowG.1 ≤ largeBandInitCount data := by dsimp only [rowG, largeBandInitCount]; have := g.2; omega
        have hrowG_eq : ∀ j : Fin n, largeBandInitRows data R' a_aux rowG j = if data.groupOf j = g then 1 else 0 := fun j => by
          dsimp only [largeBandInitRows, rowG]
          have h0 : g.1 + 2 - 1 ≠ 0 := by omega
          have h1 : g.1 + 2 - 1 - 1 < data.m := by have := g.2; omega
          rw [ite_eq_right h0, dite_eq_left h1]
          have hfg : (⟨g.1 + 2 - 1 - 1, h1⟩ : Fin data.m) = g := Fin.ext (by dsimp only; omega)
          rw [hfg]
        -- Express `piece k` as `{tPre ≤ hi} \ {tPre ≤ lo}` with `0 ≤ lo ≤ hi ≤ 1`, `hi - lo ≤ p`!
        have htPre_gt0 : ∀ i : Fin n_L, 0 < tPre i := fun i =>
          lt_of_lt_of_le (by positivity) (htPre_end i).1
        have htPre_le1 : ∀ i : Fin n_L, tPre i ≤ 1 := fun i =>
          (htPre_end i).2.trans (by linarith only [show (0 : ℝ) < 1 / (150000 * (n_L : ℝ)) by positivity])
        have hpiece_bounds : ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ hi - lo ≤ p ∧
            (((piece k).filter fun i => data.groupOf (emb i) = g).card : ℝ) =
              (∑ i : Fin n_L, (if tPre i ≤ hi then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) -
              (∑ i : Fin n_L, (if tPre i ≤ lo then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) := by
          dsimp only [piece]
          split_ifs with hk0 hkm
          · refine ⟨0, p / 2, le_rfl, by linarith only [hp_pos], by
              have h2p : 2 * p ≤ 1 := by
                have : (2 : ℝ) ≤ (m_p : ℝ) := by exact_mod_cast hmp2
                nlinarith only [this, hmp_p, hp_pos]
              linarith only [h2p, hp_pos], by linarith only [hp_pos], ?_⟩
            have h0 : ∀ i : Fin n_L, ¬(tPre i ≤ 0) := fun i => not_le.mpr (htPre_gt0 i)
            simp only [h0, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero, Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => by by_cases h1 : tPre i ≤ p / 2 <;> by_cases h2 : data.groupOf (emb i) = g <;> simp [h1, h2]
          · have hk1 : 1 ≤ k.1 := by omega
            have hlo0 : 0 ≤ (k.1 : ℝ) * p - p / 2 := by
              have : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk1
              nlinarith only [this, hp_pos]
            have hhi1 : (k.1 : ℝ) * p + p / 2 ≤ 1 := by
              have : (k.1 : ℝ) + 1 ≤ (m_p : ℝ) := by exact_mod_cast hkm
              nlinarith only [this, hmp_p, hp_pos]
            refine ⟨(k.1 : ℝ) * p - p / 2, (k.1 : ℝ) * p + p / 2, hlo0, by linarith only [hp_pos], hhi1, by linarith only [hp_pos], ?_⟩
            rw [← Finset.sum_sub_distrib, Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : tPre i ≤ (k.1 : ℝ) * p + p / 2 <;> by_cases h2 : tPre i ≤ (k.1 : ℝ) * p - p / 2 <;> by_cases h3 : data.groupOf (emb i) = g
            · simp [h1, h2, h3, not_lt.mpr h2]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3, lt_of_not_ge h2]
            · simp [h1, h2, h3]
            · exfalso; exact h1 (h2.trans (by linarith only [hp_pos]))
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
          · have hlo0 : 0 ≤ 1 - p / 2 := by
              have h2p : 2 * p ≤ 1 := by
                have : (2 : ℝ) ≤ (m_p : ℝ) := by exact_mod_cast hmp2
                nlinarith only [this, hmp_p, hp_pos]
              linarith only [h2p, hp_pos]
            refine ⟨1 - p / 2, 1, hlo0, by linarith only [hp_pos], le_rfl, by linarith only [hp_pos], ?_⟩
            rw [← Finset.sum_sub_distrib, Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hle1 := htPre_le1 i
            by_cases h2 : tPre i ≤ 1 - p / 2 <;> by_cases h3 : data.groupOf (emb i) = g
            · simp [hle1, h2, h3, not_lt.mpr h2]
            · simp [hle1, h2, h3]
            · simp [hle1, h2, h3, lt_of_not_ge h2]
            · simp [hle1, h2, h3]
        obtain ⟨lo, hi, hlo0, hlohi, hhi1, hlen, hcard_eq⟩ := hpiece_bounds
        rw [hcard_eq]
        have h1 := (htPre_err hi (hlo0.trans hlohi) hhi1 rowG).trans (hinit_q40 rowG hrowG_le)
        have h2 := (htPre_err lo hlo0 (hlohi.trans hhi1) rowG).trans (hinit_q40 rowG hrowG_le)
        simp_rw [hrowG_eq] at h1 h2
        change |∑ i : Fin n_L, ((if tPre i ≤ hi then (1 : ℝ) else 0) - qTilde.eval (emb i) hi) * (if data.groupOf (emb i) = g then 1 else 0)| ≤ _ at h1
        change |∑ i : Fin n_L, ((if tPre i ≤ lo then (1 : ℝ) else 0) - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0)| ≤ _ at h2
        have hdiff_err : |(∑ i : Fin n_L, (if tPre i ≤ hi then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) -
              (∑ i : Fin n_L, (if tPre i ≤ lo then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) -
              ∑ i : Fin n_L, (qTilde.eval (emb i) hi - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0)| ≤
            2 * (q : ℝ) ^ (40 : ℕ) := by
          have hrew : (∑ i : Fin n_L, (if tPre i ≤ hi then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) -
                (∑ i : Fin n_L, (if tPre i ≤ lo then (1 : ℝ) else 0) * (if data.groupOf (emb i) = g then 1 else 0)) -
                ∑ i : Fin n_L, (qTilde.eval (emb i) hi - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0) =
              (∑ i : Fin n_L, ((if tPre i ≤ hi then (1 : ℝ) else 0) - qTilde.eval (emb i) hi) * (if data.groupOf (emb i) = g then 1 else 0)) -
              (∑ i : Fin n_L, ((if tPre i ≤ lo then (1 : ℝ) else 0) - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0)) := by
            simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hrew]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
        have hq_sum_le : ∑ i : Fin n_L, (qTilde.eval (emb i) hi - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0) ≤
            (5 / 4 : ℝ) * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p := by
          have hM200 : (bandM q) ^ (-200 : ℝ) ≤ 1 / 4 := by
            have hM4 : (4 : ℝ) ≤ bandM q := by
              unfold bandM; have hL2 : (2 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ) := by
                have h2 : (2 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
                exact h2.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [h2]) (by norm_num)))
              exact (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2)
            rw [Real.rpow_neg hM_pos.le, one_div]
            exact inv_anti₀ (by norm_num) (hM4.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num))))
          have hcard_g : (Finset.univ.filter fun i : Fin n_L => data.groupOf (emb i) = g).card =
              (inList_L.filter fun j => data.groupOf j = g).card :=
            Finset.card_bij (fun i _ => emb i)
              (fun i hi => Finset.mem_filter.mpr ⟨hemb_mem i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => emb.injective h)
              (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hEq : emb ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) = j := by
                    change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j
                    rw [OrderIso.apply_symm_apply]
                  rw [hEq]; exact (Finset.mem_filter.mp hj).2⟩, by
                  change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, (Finset.mem_filter.mp hj).1⟩) : Fin n) = j
                  rw [OrderIso.apply_symm_apply]⟩)
          calc ∑ i : Fin n_L, (qTilde.eval (emb i) hi - qTilde.eval (emb i) lo) * (if data.groupOf (emb i) = g then 1 else 0)
              ≤ ∑ i : Fin n_L, ((5 / 4 : ℝ) * p) * (if data.groupOf (emb i) = g then 1 else 0) :=
                Finset.sum_le_sum fun i _ => by
                  have hs := (abs_le.mp (qTilde.slope_diff_le (emb i) hlo0 hlohi hhi1)).2
                  have hle : qTilde.eval (emb i) hi - qTilde.eval (emb i) lo ≤ (5 / 4 : ℝ) * p := by nlinarith only [hs, hM200, hlen, hlohi]
                  by_cases hg' : data.groupOf (emb i) = g <;> simp [hg', hle]
            _ = (5 / 4 : ℝ) * p * ((Finset.univ.filter fun i : Fin n_L => data.groupOf (emb i) = g).card : ℝ) := by
                rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
                congr 1; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            _ = (5 / 4 : ℝ) * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p := by rw [hcard_g]; ring
        have h2q40_le : 2 * (q : ℝ) ^ (40 : ℕ) ≤ (1 / 4 : ℝ) * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p := by
          have h64 : 64 * (q : ℝ) ^ (40 : ℕ) ≤ (bandM q) ^ (100 : ℝ) := by
            have h64q : (64 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
            calc 64 * (q : ℝ) ^ (40 : ℕ) ≤ (q : ℝ) * (q : ℝ) ^ (40 : ℕ) := mul_le_mul_of_nonneg_right h64q (by positivity)
              _ = (q : ℝ) ^ (41 : ℝ) := by rw [show (41 : ℝ) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
              _ ≤ bandT q := hHier.1 41 (by norm_num) (by norm_num)
              _ ≤ bandM q := by simpa using hHier.2.1 1 (by norm_num) (by norm_num)
              _ = (bandM q) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (bandM q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
          have hm1 := mul_le_mul_of_nonneg_right hmg_ge hp_pos.le
          linarith only [h64, hnp, hm1]
        linarith only [(abs_le.mp hdiff_err).2, hq_sum_le, h2q40_le]
    -- Total size of each piece `k`: `≤ (3/2) * n_L * p ≤ 6 * M^{W + 100}`!
    have hpiece_card : ∀ k : Fin (m_p + 1), ((piece k).card : ℝ) ≤ 6 * (bandM q) ^ ((bandW q : ℝ) + 100) := fun k => by
      have hpart_piece : ((piece k).card : ℝ) = ∑ g : Fin data.m, (((piece k).filter fun i => data.groupOf (emb i) = g).card : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun i => data.groupOf (emb i)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun g _ => (Finset.card_eq_sum_ones _).symm
      have hpart_list : (n_L : ℝ) = ∑ g : Fin data.m, ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) := by
        rw [← Nat.cast_sum]; congr 1
        dsimp only [n_L]; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := data.groupOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun g _ => (Finset.card_eq_sum_ones _).symm
      calc ((piece k).card : ℝ) = ∑ g : Fin data.m, (((piece k).filter fun i => data.groupOf (emb i) = g).card : ℝ) := hpart_piece
        _ ≤ ∑ g : Fin data.m, (3 / 2 : ℝ) * ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) * p :=
            Finset.sum_le_sum fun g _ => hpiece_grp_card k g
        _ = (3 / 2 : ℝ) * ((∑ g : Fin data.m, ((inList_L.filter fun j => data.groupOf j = g).card : ℝ)) * p) := by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
        _ = (3 / 2 : ℝ) * ((n_L : ℝ) * p) := by rw [← hpart_list]
        _ ≤ (3 / 2 : ℝ) * (4 * (bandM q) ^ ((bandW q : ℝ) + 100)) := mul_le_mul_of_nonneg_left hL_card_p (by norm_num)
        _ = 6 * (bandM q) ^ ((bandW q : ℝ) + 100) := by ring
    have hcut_step : ∀ (k : Fin (m_p + 1)), 1 ≤ k.1 → k.1 < m_p →
        let tk : ℝ := (k.1 : ℝ) * p
        let beforeK : Finset (Fin n_L) := Finset.univ.filter fun i => tPre i ≤ tk - p / 2
        ∃ (leftK : Finset (Fin n_L)) (eK : Fin m_ext → ℝ),
          leftK ⊆ piece k ∧
          eK ∈ H_a ∧
          ((∑ i ∈ beforeK, vHat (emb i)) + (∑ i ∈ leftK, vHat (emb i)) -
            ∑ i : Fin n_L, qTilde.eval (emb i) tk • vHat (emb i)) - eK ∈ H_e ∧
          extSeminorm Ehat eK ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec eK)| ≤
              4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ)) ∧
          (∀ c : Fin q, |(∑ i ∈ beforeK, E0 c (emb i)) + (∑ i ∈ leftK, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
          l2Norm (fun b : Fin data.k => (∑ i ∈ beforeK, data.Z b (emb i)) + (∑ i ∈ leftK, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
          (∀ r : ℕ+, |(∑ i ∈ beforeK, a_aux r (emb i)) + (∑ i ∈ leftK, a_aux r (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * a_aux r (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r.1 : ℝ) ^ 12) :=
      fun k hk1 hkm => large_band_cut_step hd hq hqd Ehat hHeHa hs_lo hs_hi data inList_L hn_L
        vHat hvHat_mem hvHat_norm availBlk hvHat_mod_He R' hR'_diag hR'_entry hImpl hR'_l1
        j_p hjp1 hL_np hL_card_p q_in hN_act jAct cAct hcAct_bd hAct_p qTilde hqTilde_eq
        j_a ν_node hν_node a_aux ha_aux tPre htPre_err piece (fun _ => rfl) hpiece_card k hk1 hkm
    -- Assemble `leftHalf : Fin (m_p + 1) → Finset (Fin n_L)` and `periodCols : Fin m_p → Finset (Fin n_L)`!
    let leftHalf : Fin (m_p + 1) → Finset (Fin n_L) := fun k =>
      if h1 : 1 ≤ k.1 then if h2 : k.1 < m_p then Classical.choose (hcut_step k h1 h2) else piece (Fin.last m_p)
      else ∅
    let eCut : Fin (m_p + 1) → (Fin m_ext → ℝ) := fun k =>
      if h1 : 1 ≤ k.1 then if h2 : k.1 < m_p then Classical.choose (Classical.choose_spec (hcut_step k h1 h2)) else 0
      else 0
    have hleft_sub : ∀ k, leftHalf k ⊆ piece k := fun k => by
      dsimp only [leftHalf]; split_ifs with h1 h2
      · exact (Classical.choose_spec (Classical.choose_spec (hcut_step k h1 h2))).1
      · have hk_last : k = Fin.last m_p := Fin.ext (by have := k.2; simp; omega)
        rw [hk_last]
      · exact Finset.empty_subset _
    let periodCols : Fin m_p → Finset (Fin n_L) := fun r =>
      (piece r.castSucc \ leftHalf r.castSucc) ∪ leftHalf r.succ
    have hper_disj : ∀ r₁ r₂ : Fin m_p, r₁ ≠ r₂ → Disjoint (periodCols r₁) (periodCols r₂) := fun r₁ r₂ hne => by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      have hmem_piece : ∀ r, i ∈ periodCols r → (i ∈ piece r.castSucc ∧ i ∉ leftHalf r.castSucc) ∨ i ∈ leftHalf r.succ := fun r hr => by
        rcases Finset.mem_union.mp hr with ha | hb
        · exact Or.inl (Finset.mem_sdiff.mp ha)
        · exact Or.inr hb
      rcases hmem_piece r₁ hi₁ with ⟨h1a, h1n⟩ | h1b <;> rcases hmem_piece r₂ hi₂ with ⟨h2a, h2n⟩ | h2b
      · exact Finset.disjoint_left.mp (hpiece_disj r₁.castSucc r₂.castSucc (fun h => hne (Fin.ext (by have := congrArg Fin.val h; simpa using this)))) h1a h2a
      · by_cases heq : r₁.castSucc = r₂.succ
        · exact h1n (heq ▸ h2b)
        · exact Finset.disjoint_left.mp (hpiece_disj r₁.castSucc r₂.succ heq) h1a (hleft_sub _ h2b)
      · by_cases heq : r₁.succ = r₂.castSucc
        · exact h2n (heq ▸ h1b)
        · exact Finset.disjoint_left.mp (hpiece_disj r₁.succ r₂.castSucc heq) (hleft_sub _ h1b) h2a
      · exact Finset.disjoint_left.mp (hpiece_disj r₁.succ r₂.succ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))) (hleft_sub _ h1b) (hleft_sub _ h2b)
    have hper_union : Finset.univ.biUnion periodCols = (Finset.univ : Finset (Fin n_L)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hi : i ∈ Finset.univ.biUnion piece := by rw [hpiece_union]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨k, _, hik⟩
      by_cases hk0 : k.1 = 0
      · refine ⟨⟨0, hm_p_pos⟩, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
        · convert hik using 2; exact Fin.ext (by simp [hk0])
        · dsimp only [leftHalf]; simp
      · by_cases hkm : k.1 < m_p
        · by_cases hL : i ∈ leftHalf k
          · refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_union_right _ ?_⟩
            convert hL using 2; exact Fin.ext (by simp; omega)
          · refine ⟨⟨k.1, hkm⟩, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
            · convert hik using 2; exact Fin.ext rfl
            · convert hL using 2; exact congrArg leftHalf (Fin.ext rfl)
        · have hkl : k = Fin.last m_p := Fin.ext (by have := k.2; simp; omega)
          refine ⟨⟨m_p - 1, by omega⟩, Finset.mem_union_right _ ?_⟩
          have hsucc : (⟨m_p - 1, by omega⟩ : Fin m_p).succ = Fin.last m_p := Fin.ext (by simp; omega)
          rw [hsucc]; dsimp only [leftHalf]; rw [dite_eq_left (by simp; omega), dite_eq_right (by simp)]
          rwa [← hkl]
    refine ⟨periodCols, eCut, hper_disj, hper_union, ?_, ?_, ?_⟩
    · intro r
      have hsub : periodCols r ⊆ piece r.castSucc ∪ piece r.succ := Finset.union_subset_union Finset.sdiff_subset (hleft_sub _)
      have hcard : (periodCols r).card ≤ (piece r.castSucc).card + (piece r.succ).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 := hpiece_card r.castSucc; have h2 := hpiece_card r.succ
      have hcast : ((periodCols r).card : ℝ) ≤ ((piece r.castSucc).card : ℝ) + ((piece r.succ).card : ℝ) := by exact_mod_cast hcard
      linarith only [hcast, h1, h2, show (0 : ℝ) ≤ (bandM q) ^ ((bandW q : ℝ) + 100) by positivity]
    · intro r g
      have hsub : (periodCols r).filter (fun i => data.groupOf (emb i) = g) ⊆
          ((piece r.castSucc).filter fun i => data.groupOf (emb i) = g) ∪
          ((piece r.succ).filter fun i => data.groupOf (emb i) = g) := by
        intro i hi; rcases Finset.mem_filter.mp hi with ⟨hip, hgi⟩
        rcases Finset.mem_union.mp hip with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1).1, hgi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hleft_sub _ h2, hgi⟩)
      have hcard : ((periodCols r).filter fun i => data.groupOf (emb i) = g).card ≤
          ((piece r.castSucc).filter fun i => data.groupOf (emb i) = g).card +
          ((piece r.succ).filter fun i => data.groupOf (emb i) = g).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcast : (((periodCols r).filter fun i => data.groupOf (emb i) = g).card : ℝ) ≤
          (((piece r.castSucc).filter fun i => data.groupOf (emb i) = g).card : ℝ) +
          (((piece r.succ).filter fun i => data.groupOf (emb i) = g).card : ℝ) := by exact_mod_cast hcard
      linarith only [hcast, hpiece_grp_card r.castSucc g, hpiece_grp_card r.succ g,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (inList_L.filter fun j => data.groupOf j = g).card) hp_pos.le]
    · intro k tk prefSet errVec
      -- By `periods_prefix_eq_pieces_union_leftHalf`, `∑_{prefSet} f = ∑_{beforeK} f + ∑_{leftHalf k} f`!
      by_cases hk0 : k.1 = 0
      · have htk : tk = 0 := by dsimp only [tk]; rw [hk0]; simp
        have hps : prefSet = ∅ := by ext i; simp [prefSet, hk0]
        have hec : eCut k = 0 := by dsimp only [eCut]; rw [dite_eq_right (by omega)]
        let hzt := SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
          (semBd := 4 * C_local * Real.sqrt (q : ℝ)) (pairC := 4 * C_local)
          (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
          (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node tk
        refine ⟨by rw [hec]; exact H_a.zero_mem, by simp [errVec, hps, htk, hec, qTilde.eval_zero, H_e.zero_mem],
          by rw [hec]; exact hzt.seminorm_le, fun {μ} hμ => by rw [hec]; exact hzt.pair_le hμ,
          fun c => by simp [hps, htk, qTilde.eval_zero],
          by unfold l2Norm l2NormSq; simp [hps, htk, qTilde.eval_zero]; positivity,
          fun r => by simp [hps, htk, qTilde.eval_zero]; positivity⟩
      · by_cases hkm : k.1 < m_p
        · have hk1 : 1 ≤ k.1 := by omega
          have hspec := Classical.choose_spec (Classical.choose_spec (hcut_step k hk1 hkm))
          -- Identify `∑_{i ∈ prefSet} f i = ∑_{i ∈ beforeK} f i + ∑_{i ∈ leftHalf k} f i` using `periods_prefix_eq_pieces_union_leftHalf`!
          have hpref_sum : ∀ {E : Type} [AddCommGroup E] (f : Fin n_L → E),
              ∑ i ∈ prefSet, f i =
                (∑ i ∈ Finset.univ.filter (fun i => tPre i ≤ tk - p / 2), f i) +
                ∑ i ∈ Classical.choose (hcut_step k hk1 hkm), f i := fun f => by
            have h1 : ∑ i ∈ prefSet, f i = ∑ r : Fin k.1, ∑ i ∈ periodCols ⟨r.1, by omega⟩, f i := by
              dsimp only [prefSet]
              rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hper_disj r₁ r₂ hne)]
              exact Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
                (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [h1]
            have h2 := periods_prefix_eq_pieces_union_leftHalf hmp2 piece hpiece_disj leftHalf hleft_sub
              (by dsimp only [leftHalf]; simp)
              (by dsimp only [leftHalf]; rw [dite_eq_left (by simp; omega), dite_eq_right (by simp)])
              f k.1 (Nat.le_of_lt_succ k.2)
            rw [h2, dite_eq_left hkm]
            congr 1
            · have hbiu : (Finset.univ : Finset (Fin k.1)).biUnion (fun a => piece ⟨a.1, by omega⟩) =
                  Finset.univ.filter (fun i => tPre i ≤ tk - p / 2) := by
                ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                constructor
                · rintro ⟨a, hia⟩
                  have ha_le : (a.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast a.2
                  have hhi : tPre i ≤ (a.1 : ℝ) * p + p / 2 := by
                    dsimp only [piece] at hia; split_ifs at hia with ha0 ham
                    · rw [ha0]; simp only [Nat.cast_zero, zero_mul, zero_add]; exact (Finset.mem_filter.mp hia).2
                    · exact (Finset.mem_filter.mp hia).2.2
                    · omega
                  dsimp only [tk]; nlinarith only [hhi, ha_le, hp_pos]
                · intro hle
                  have hi : i ∈ Finset.univ.biUnion piece := by rw [hpiece_union]; exact Finset.mem_univ i
                  rcases Finset.mem_biUnion.mp hi with ⟨a, _, hia⟩
                  have ha_lt : a.1 < k.1 := by
                    by_contra hge; push Not at hge
                    have hge_r : (k.1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hge
                    have hlo : (a.1 : ℝ) * p - p / 2 < tPre i := by
                      dsimp only [piece] at hia; split_ifs at hia with ha0 ham
                      · omega
                      · exact (Finset.mem_filter.mp hia).2.1
                      · have : a.1 = m_p := by have := a.2; omega
                        rw [this, hmp_p]; exact (Finset.mem_filter.mp hia).2
                    dsimp only [tk] at hle; nlinarith only [hle, hlo, hge_r, hp_pos]
                  exact ⟨⟨a.1, ha_lt⟩, hia⟩
              rw [← hbiu]
              exact (Finset.sum_biUnion (fun a _ b _ hne => hpiece_disj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))))).symm
            · dsimp only [leftHalf]; rw [dite_eq_left hk1, dite_eq_left hkm]
          have hec : eCut k = Classical.choose (Classical.choose_spec (hcut_step k hk1 hkm)) := by
            dsimp only [eCut]; rw [dite_eq_left hk1, dite_eq_left hkm]
          rw [hec]
          refine ⟨hspec.2.1, ?_, hspec.2.2.2.1, hspec.2.2.2.2.1, ?_, ?_, ?_⟩
          · dsimp only [errVec]; rw [hpref_sum (fun i => vHat (emb i))]; exact hspec.2.2.1
          · intro c; rw [hpref_sum (fun i => E0 c (emb i))]; exact hspec.2.2.2.2.2.1 c
          · have heq : (fun b : Fin data.k => (∑ i ∈ prefSet, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) =
                fun b : Fin data.k => (∑ i ∈ Finset.univ.filter (fun i => tPre i ≤ tk - p / 2), data.Z b (emb i)) +
                  (∑ i ∈ Classical.choose (hcut_step k hk1 hkm), data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i) :=
              funext fun b => by rw [hpref_sum (fun i => data.Z b (emb i))]
            rw [heq]; exact hspec.2.2.2.2.2.2.1
          · intro r; rw [hpref_sum (fun i => a_aux r (emb i))]; exact hspec.2.2.2.2.2.2.2 r
        · have hkm_eq : k.1 = m_p := by have := k.2; omega
          have htk : tk = 1 := by dsimp only [tk]; rw [hkm_eq, hmp_p]
          have hps : prefSet = Finset.univ := by
            have : Finset.univ.filter (fun r : Fin m_p => r.1 < k.1) = Finset.univ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := r.2; omega
            dsimp only [prefSet]; rw [this, hper_union]
          have hec : eCut k = 0 := by dsimp only [eCut]; rw [dite_eq_left (by omega), dite_eq_right hkm]
          let hzt := SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
            (semBd := 4 * C_local * Real.sqrt (q : ℝ)) (pairC := 4 * C_local)
            (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
            (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node tk
          refine ⟨by rw [hec]; exact H_a.zero_mem, by simp [errVec, hps, htk, hec, qTilde.eval_one, H_e.zero_mem],
            by rw [hec]; exact hzt.seminorm_le, fun {μ} hμ => by rw [hec]; exact hzt.pair_le hμ,
            fun c => by simp [hps, htk, qTilde.eval_one],
            by unfold l2Norm l2NormSq; simp [hps, htk, qTilde.eval_one]; positivity,
            fun r => by simp [hps, htk, qTilde.eval_one]; positivity⟩

private lemma large_band_order_period {d m_ext q n : ℕ}
    (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)} (hHeHa : H_e ≤ H_a)
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (inList_L : Finset (Fin n))
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_mem : ∀ j ∈ inList_L, vHat j ∈ H_a)
    (hvHat_norm : ∀ j ∈ inList_L, extStarNorm Ehat (vHat j) ≤ 2)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1)
    (S : Finset (Fin inList_L.card)) (hS_card : (S.card : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (mid : ℝ) :
    let n_L := inList_L.card
    let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
    ∃ (ord : List (Fin n_L)) (ePref : Fin (ord.length + 1) → (Fin m_ext → ℝ)),
      ord.Nodup ∧ ord.toFinset = S ∧
      ∀ k : Fin (ord.length + 1),
        let prefVec : Fin m_ext → ℝ :=
          (∑ u : Fin k.1, vHat (emb ord[u.1])) -
          (if ord.length = 0 then (0 : ℝ) else (k.1 : ℝ) / (ord.length : ℝ)) • ∑ i ∈ S, vHat (emb i)
        ePref k ∈ H_a ∧
        ePref k - prefVec ∈ H_e ∧
        extSeminorm Ehat (ePref k) ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
        (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a mid))) (Ehat.V.mulVec (ePref k))| ≤
            4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ)) ∧
        (∀ row : ℕ+,
          |(∑ u : Fin k.1, largeBandInitRows data R' a_aux row (emb ord[u.1])) -
            (if ord.length = 0 then (0 : ℝ) else (k.1 : ℝ) / (ord.length : ℝ)) * ∑ i ∈ S, largeBandInitRows data R' a_aux row (emb i)| ≤
            C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ)) := by
  classical
  intro n_L emb
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  obtain ⟨hprop_local_pre, _, _⟩ := large_band_list_pre_bounds hd hq hqd hs_lo hs_hi
  by_cases hS0 : S = ∅
  · let hzt := SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
      (semBd := 4 * C_local * Real.sqrt (q : ℝ)) (pairC := 4 * C_local)
      (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node mid
    refine ⟨[], fun _ => 0, List.nodup_nil, by simp [hS0], fun k => ?_⟩
    have hk0 : k.1 = 0 := by have h := k.2; simp only [List.length_nil, zero_add] at h; omega
    refine ⟨H_a.zero_mem, by simp [hS0, H_e.zero_mem], hzt.seminorm_le,
      fun {μ} hμ => hzt.pair_le hμ,
      fun row => by simp [hS0]; exact mul_nonneg (mul_nonneg C_local_pos.le (sq_nonneg _)) (by positivity)⟩
  · set Ns := S.card
    have hNs1 : 1 ≤ Ns := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
    have hNs_le : (Ns : ℝ) ≤ 20 * (bandM q) ^ ((bandW q : ℝ) + 100) := hS_card
    have hpre := hprop_local_pre Ns hNs1 hNs_le
    let eS : Fin Ns ↪ Fin n_L := (S.orderEmbOfFin rfl).toEmbedding
    have heS_mem : ∀ u : Fin Ns, eS u ∈ S := fun u => Finset.orderEmbOfFin_mem S rfl u
    have hsum_S : ∀ {E : Type} [AddCommMonoid E] (f : Fin n_L → E), ∑ i ∈ S, f i = ∑ u : Fin Ns, f (eS u) := fun f =>
      (Finset.sum_bij (fun (u : Fin Ns) _ => eS u) (fun u _ => heS_mem u) (fun _ _ _ _ h => eS.injective h)
        (fun i hi => ⟨(S.orderIsoOfFin rfl).symm ⟨i, hi⟩, Finset.mem_univ _, by
          change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin n_L) = i
          rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
    have hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ (1 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num : (-1 / 32 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero _)
    have hrows_bd := largeBandInitRows_bound hq data R' hR'_entry a_aux ha_aux
    have hloc := (prop_local hd Ehat hHeHa hb_lo le_rfl (hν_node (nearestDyadicNode j_a mid))).2 (N := Ns)
    obtain ⟨π, eHalf, hord_spec⟩ :=
      (hloc hNs1 hpre.1 hpre.2.1
        (v := fun u => (1 / 2 : ℝ) • vHat (emb (eS u))) (fun u => H_a.smul_mem _ (hvHat_mem _ (hemb_mem _)))
        (fun u => by rw [(extStarNorm_props Ehat).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hvHat_norm (emb (eS u)) (hemb_mem (eS u))])
        (a := fun p u => largeBandInitRows data R' a_aux ⟨p + 1, Nat.succ_pos _⟩ (emb (eS u)))
        (fun p u => hrows_bd.1 ⟨p + 1, Nat.succ_pos _⟩ (emb (eS u)))).2 (Or.inr hpre.2.2.1)
    let ord : List (Fin n_L) := List.ofFn fun u : Fin Ns => eS (π u)
    have hord_len : ord.length = Ns := List.length_ofFn
    have hord_nodup : ord.Nodup := by
      dsimp only [ord]; rw [List.nodup_ofFn]
      exact eS.injective.comp π.injective
    have hord_finset : ord.toFinset = S := by
      ext i; simp only [List.mem_toFinset, ord, List.mem_ofFn]
      constructor
      · rintro ⟨u, rfl⟩; exact heS_mem (π u)
      · intro hi; refine ⟨π.symm ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩), ?_⟩
        rw [Equiv.apply_symm_apply]
        change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin n_L) = i
        rw [OrderIso.apply_symm_apply]
    have hsqrt_ell : Real.sqrt (localEll Ns : ℝ) ≤ (bandL q : ℝ) ^ (135 : ℕ) := by
      have h1 : (localEll Ns : ℝ) ≤ ((bandL q : ℝ) ^ (135 : ℕ)) ^ 2 := by
        rw [← pow_mul]; exact hpre.2.2.2
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_le : 2 * C_local * Real.sqrt (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 4 * C_local * Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
        have h2 : (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 4 * (q : ℝ) := by
          have : (Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hs_hi
          linarith only [this, hq_pos]
        calc _ ≤ Real.sqrt (4 * (q : ℝ)) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt 4 * Real.sqrt (q : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (q : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) C_local_pos.le)
      linarith only [hmul]
    have hord_len_R : (ord.length : ℝ) = (Ns : ℝ) := by exact_mod_cast hord_len
    refine ⟨ord, fun k => (2 : ℝ) • eHalf ⟨k.1, by omega⟩, hord_nodup, hord_finset, fun k => ?_⟩
    have hsp := hord_spec ⟨k.1, by omega⟩
    have hNe0 : ord.length ≠ 0 := by omega
    refine ⟨H_a.smul_mem 2 hsp.1, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right hNe0, hord_len_R, hsum_S]
      have hrew : (2 : ℝ) • eHalf ⟨k.1, by omega⟩ - ((∑ u : Fin k.1, vHat (emb ord[u.1])) - ((k.1 : ℝ) / (Ns : ℝ)) • ∑ u : Fin Ns, vHat (emb (eS u))) =
          (2 : ℝ) • (eHalf ⟨k.1, by omega⟩ - ((∑ u : Fin k.1, (1 / 2 : ℝ) • vHat (emb (eS (π (Fin.castLE (by omega) u))))) -
            ((k.1 : ℝ) / (Ns : ℝ)) • ∑ u : Fin Ns, (1 / 2 : ℝ) • vHat (emb (eS u)))) := by
        rw [smul_sub, smul_sub]
        congr 1; congr 1
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hget : ord[u.1] = eS (π (Fin.castLE (by omega) u)) := by simp [ord]; rfl
          rw [hget, smul_smul]; norm_num
        · rw [smul_comm (2 : ℝ)]
          congr 1; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [smul_smul]; norm_num
      rw [hrew]; exact H_e.smul_mem 2 hsp.2.1
    · rw [(extSeminorm_props Ehat).2.2.2.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left hsp.2.2.1 (by norm_num)).trans (by linarith only [hsqrt_le])
    · intro μ hμ
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := mul_le_mul_of_nonneg_left (hsp.2.2.2.1 hμ) (by norm_num : (0 : ℝ) ≤ 2)
      have hnn : 0 ≤ C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ) :=
        (abs_nonneg _).trans (hsp.2.2.2.1 hμ)
      calc 2 * |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a mid))) (Ehat.V.mulVec (eHalf ⟨k.1, by omega⟩))|
          ≤ 2 * (C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ)) := h1
        _ ≤ 4 * (C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ)) := by linarith only [hnn]
        _ = 4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ) := by ring
    · intro row
      rw [ite_eq_right hNe0, hord_len_R, hsum_S]
      have hrew1 : ∑ u : Fin k.1, largeBandInitRows data R' a_aux row (emb ord[u.1]) =
          ∑ u : Fin k.1, largeBandInitRows data R' a_aux ⟨(row.1 - 1) + 1, Nat.succ_pos _⟩ (emb (eS (π (Fin.castLE (by omega) u)))) :=
        Finset.sum_congr rfl fun u _ => by
          have hget : ord[u.1] = eS (π (Fin.castLE (by omega) u)) := by simp [ord]; rfl
          rw [hget]; congr 2; exact Subtype.ext (by have := row.2; dsimp only; omega)
      have hrew2 : ∑ u : Fin Ns, largeBandInitRows data R' a_aux row (emb (eS u)) =
          ∑ u : Fin Ns, largeBandInitRows data R' a_aux ⟨(row.1 - 1) + 1, Nat.succ_pos _⟩ (emb (eS u)) :=
        Finset.sum_congr rfl fun u _ => by congr 2; exact Subtype.ext (by have := row.2; dsimp only; omega)
      rw [hrew1, hrew2]
      have h1 := hsp.2.2.2.2.1 (row.1 - 1)
      have hcast : ((row.1 - 1 : ℕ) : ℝ) + 1 = (row.1 : ℝ) := by have := row.2; exact_mod_cast Nat.sub_add_cancel this
      rw [hcast] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_ell (mul_nonneg C_local_pos.le (sq_nonneg _)))

private lemma large_band_cell_eval {n_L m_p : ℕ} (hm_p_pos : 0 < m_p)
    {p : ℝ} (hp_pos : 0 < p) (hmp_p : (m_p : ℝ) * p = 1)
    (periodCols : Fin m_p → Finset (Fin n_L))
    (hper_disj : ∀ r₁ r₂ : Fin m_p, r₁ ≠ r₂ → Disjoint (periodCols r₁) (periodCols r₂))
    (hper_union : Finset.univ.biUnion periodCols = (Finset.univ : Finset (Fin n_L)))
    (isSlowIdx : Fin n_L → Bool)
    (slowList fastList : Fin m_p → List (Fin n_L))
    (hslow_nd : ∀ r, (slowList r).Nodup)
    (hslow_set : ∀ r, (slowList r).toFinset = (periodCols r).filter fun i => isSlowIdx i = true)
    (hfast_nd : ∀ r, (fastList r).Nodup)
    (hfast_set : ∀ r, (fastList r).toFinset = (periodCols r).filter fun i => isSlowIdx i = false)
    (tSlow tFast : Fin n_L → ℝ)
    (htS_unif : ∀ (r : Fin m_p) (u : Fin (slowList r).length),
      |(tSlow (slowList r)[u.1] - (r.1 : ℝ) * p) / p - ((u.1 : ℝ) + 1 / 2) / ((slowList r).length : ℝ)| ≤ 1 / (10 * ((slowList r).length : ℝ)))
    (htF_unif : ∀ (r : Fin m_p) (u : Fin (fastList r).length),
      |(tFast (fastList r)[u.1] - (r.1 : ℝ) * p) / p - ((u.1 : ℝ) + 1 / 2) / ((fastList r).length : ℝ)| ≤ 1 / (10 * ((fastList r).length : ℝ)))
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let tL_idx : Fin n_L → ℝ := fun i => if isSlowIdx i = true then tSlow i else tFast i
    ∃ (r : Fin m_p) (θ : ℝ) (ls : Fin ((slowList r).length + 1)) (lf : Fin ((fastList r).length + 1)),
      0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * ((r.1 : ℝ) * p) + θ * (((r.1 : ℝ) + 1) * p) = x ∧
      ((slowList r).length ≠ 0 → |(ls.1 : ℝ) / ((slowList r).length : ℝ) - θ| ≤ 2 / ((slowList r).length : ℝ)) ∧
      ((fastList r).length ≠ 0 → |(lf.1 : ℝ) / ((fastList r).length : ℝ) - θ| ≤ 2 / ((fastList r).length : ℝ)) ∧
      ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin n_L → E),
        ∑ i : Fin n_L, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i =
          (∑ i ∈ (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1).biUnion periodCols, f i) +
          (∑ u : Fin ls.1, f (slowList r)[u.1]) +
          (∑ u : Fin lf.1, f (fastList r)[u.1]) := by
  classical
  intro tL_idx
  let slowCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlowIdx i = true
  let fastCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlowIdx i = false
  have hper_in_Ioo : ∀ (r : Fin m_p) (i : Fin n_L), i ∈ periodCols r →
      (r.1 : ℝ) * p < tL_idx i ∧ tL_idx i < ((r.1 : ℝ) + 1) * p := fun r i hir => by
    have hcheck : ∀ (L : List (Fin n_L)) (tP : Fin n_L → ℝ),
        (∀ u : Fin L.length, |(tP L[u.1] - (r.1 : ℝ) * p) / p - ((u.1 : ℝ) + 1 / 2) / (L.length : ℝ)| ≤ 1 / (10 * (L.length : ℝ))) →
        i ∈ L.toFinset → (r.1 : ℝ) * p < tP i ∧ tP i < ((r.1 : ℝ) + 1) * p := fun L tP hunif hiL => by
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hiL) with ⟨idx, hidx, rfl⟩
      have h1 := (nearly_uniform_marks_count (Nat.pos_of_ne_zero (by omega))
        (fun u : Fin L.length => (tP L[u.1] - (r.1 : ℝ) * p) / p) hunif).2.1 ⟨idx, hidx⟩
      rcases h1 with ⟨hgt0, hlt1⟩
      have hm1 := mul_lt_mul_of_pos_right hgt0 hp_pos
      have hm2 := mul_lt_mul_of_pos_right hlt1 hp_pos
      rw [zero_mul, div_mul_cancel₀ _ hp_pos.ne'] at hm1
      rw [one_mul, div_mul_cancel₀ _ hp_pos.ne'] at hm2
      exact ⟨by linarith only [hm1], by linarith only [hm2]⟩
    dsimp only [tL_idx]
    by_cases hs : isSlowIdx i = true
    · rw [ite_eq_left hs]; exact hcheck (slowList r) tSlow (htS_unif r) ((hslow_set r).symm ▸ Finset.mem_filter.mpr ⟨hir, hs⟩)
    · have hf : isSlowIdx i = false := Bool.eq_false_iff.mpr hs
      rw [ite_eq_right hs]; exact hcheck (fastList r) tFast (htF_unif r) ((hfast_set r).symm ▸ Finset.mem_filter.mpr ⟨hir, hf⟩)
  have hr_ex : ∃ r : Fin m_p, (r.1 : ℝ) * p ≤ x ∧ x ≤ ((r.1 : ℝ) + 1) * p := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · refine ⟨⟨m_p - 1, by omega⟩, ?_, ?_⟩
      · have h1 : ((m_p - 1 : ℕ) : ℝ) + 1 = (m_p : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_p_pos
        nlinarith only [h1, hmp_p, hp_pos]
      · have h1 : ((m_p - 1 : ℕ) : ℝ) + 1 = (m_p : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_p_pos
        rw [h1, hmp_p]
    · let rN : ℕ := Int.toNat ⌊x / p⌋
      have hx_nn : 0 ≤ x / p := div_nonneg hx0 hp_pos.le
      have hr_cast : (rN : ℝ) = (⌊x / p⌋ : ℝ) := by dsimp only [rN]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx_nn)
      have hr_lt : rN < m_p := by
        have h1 : x / p < (m_p : ℝ) := (div_lt_iff₀ hp_pos).mpr (by linarith only [hlt, hmp_p])
        have h2 : (rN : ℝ) < (m_p : ℝ) := by rw [hr_cast]; exact (Int.floor_le _).trans_lt h1
        exact_mod_cast h2
      refine ⟨⟨rN, hr_lt⟩, ?_, ?_⟩
      · rw [hr_cast]; exact (le_div_iff₀ hp_pos).mp (Int.floor_le _)
      · rw [hr_cast]; exact (div_le_iff₀ hp_pos).mp (Int.lt_floor_add_one _).le
  obtain ⟨r, hr_lo, hr_hi⟩ := hr_ex
  let θ : ℝ := (x - (r.1 : ℝ) * p) / p
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hr_lo]) hp_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hp_pos).mpr (by linarith only [hr_hi])
  have hθx : (1 - θ) * ((r.1 : ℝ) * p) + θ * (((r.1 : ℝ) + 1) * p) = x := by dsimp only [θ]; field_simp [hp_pos.ne']; ring
  have hpart_count : ∀ (L : List (Fin n_L)) (hnd : L.Nodup) (tP : Fin n_L → ℝ)
      (hunif : ∀ u : Fin L.length, |(tP L[u.1] - (r.1 : ℝ) * p) / p - ((u.1 : ℝ) + 1 / 2) / (L.length : ℝ)| ≤ 1 / (10 * (L.length : ℝ))),
      ∃ l : Fin (L.length + 1),
        (L.length ≠ 0 → |(l.1 : ℝ) / (L.length : ℝ) - θ| ≤ 2 / (L.length : ℝ)) ∧
        ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin n_L → E),
          ∑ i ∈ L.toFinset, (if tP i ≤ x then (1 : ℝ) else 0) • f i = ∑ u : Fin l.1, f L[u.1] := fun L hnd tP hunif => by
    by_cases hL0 : L.length = 0
    · have hnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      refine ⟨⟨0, Nat.succ_pos _⟩, fun hne => absurd hL0 hne, fun f => by simp [hnil]⟩
    · have ha1 : 1 ≤ L.length := Nat.pos_of_ne_zero hL0
      have ha_pos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast ha1
      let τ : Fin L.length → ℝ := fun u => (tP L[u.1] - (r.1 : ℝ) * p) / p
      have hnm := nearly_uniform_marks_count ha1 τ hunif
      let S_le := Finset.univ.filter fun u : Fin L.length => τ u ≤ θ
      let l : Fin (L.length + 1) := ⟨S_le.card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩
      have hcnt := hnm.2.2 θ ⟨hθ0, hθ1⟩
      have hSle_eq : S_le = Finset.univ.filter fun u : Fin L.length => u.1 < l.1 := by
        have hdown : ∀ u₁ u₂ : Fin L.length, u₁.1 ≤ u₂.1 → u₂ ∈ S_le → u₁ ∈ S_le := fun u₁ u₂ hle hu₂ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnm.1.monotone hle).trans (Finset.mem_filter.mp hu₂).2⟩
        by_contra hne
        have hsub : S_le ⊆ Finset.univ.filter fun u : Fin L.length => u.1 < l.1 := fun u hu => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push Not at hge
          have hle_all : Finset.univ.filter (fun v : Fin L.length => v.1 ≤ u.1) ⊆ S_le := fun v hv =>
            hdown v u (Finset.mem_filter.mp hv).2 hu
          have hcard1 := Finset.card_le_card hle_all
          have hcard2 : (Finset.univ.filter fun v : Fin L.length => v.1 ≤ u.1).card = u.1 + 1 := by
            rw [show (Finset.univ.filter fun v : Fin L.length => v.1 ≤ u.1).card = (Finset.univ : Finset (Fin (u.1 + 1))).card from
              (Finset.card_bij (fun (w : Fin (u.1 + 1)) _ => (⟨w.1, by have := u.2; have := w.2; omega⟩ : Fin L.length))
                (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp w.2⟩)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun v hv => ⟨⟨v.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm,
              Finset.card_univ, Fintype.card_fin]
          dsimp only [l] at hge; omega
        have hcard_eq : (Finset.univ.filter fun u : Fin L.length => u.1 < l.1).card = S_le.card := by
          have hl_le : l.1 ≤ L.length := Nat.le_of_lt_succ l.2
          rw [show (Finset.univ.filter fun u : Fin L.length => u.1 < l.1).card = (Finset.univ : Finset (Fin l.1)).card from
            (Finset.card_bij (fun (w : Fin l.1) _ => (⟨w.1, lt_of_lt_of_le w.2 hl_le⟩ : Fin L.length))
              (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
              (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm,
            Finset.card_univ, Fintype.card_fin]
        exact hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.le)
      refine ⟨l, fun _ => ?_, fun f => ?_⟩
      · have hrew : (l.1 : ℝ) / (L.length : ℝ) - θ = ((l.1 : ℝ) - (L.length : ℝ) * θ) / (L.length : ℝ) := by field_simp [ha_pos.ne']
        rw [hrew, abs_div, abs_of_pos ha_pos]
        exact div_le_div_of_nonneg_right hcnt ha_pos.le
      · have hbij : ∑ i ∈ L.toFinset, (if tP i ≤ x then (1 : ℝ) else 0) • f i =
            ∑ u : Fin L.length, (if tP L[u.1] ≤ x then (1 : ℝ) else 0) • f L[u.1] :=
          (Finset.sum_bij (fun (u : Fin L.length) _ => L[u.1])
            (fun u _ => List.mem_toFinset.mpr (List.getElem_mem u.2))
            (fun u₁ _ u₂ _ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
            (fun i hi => by rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hi) with ⟨idx, hidx, rfl⟩; exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hbij]
        have hiff : ∀ u : Fin L.length, tP L[u.1] ≤ x ↔ u ∈ S_le := fun u => by
          simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, τ, θ]
          exact (sub_le_sub_iff_right ((r.1 : ℝ) * p)).symm.trans (div_le_div_iff_of_pos_right hp_pos).symm
        simp_rw [hiff, hSle_eq]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u : Fin L.length => u.1 < l.1)) fun u _ hu => by simp [hu]]
        refine Finset.sum_bij (fun u hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
          (fun u _ => ⟨⟨u.1, lt_of_lt_of_le u.2 (Nat.le_of_lt_succ l.2)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, Fin.ext rfl⟩)
          (fun u hu => by simp [hu])
  obtain ⟨ls, hls_cnt, hls_sum⟩ := hpart_count (slowList r) (hslow_nd r) tSlow (htS_unif r)
  obtain ⟨lf, hlf_cnt, hlf_sum⟩ := hpart_count (fastList r) (hfast_nd r) tFast (htF_unif r)
  refine ⟨r, θ, ls, lf, hθ0, hθ1, hθx, hls_cnt, hlf_cnt, fun f => ?_⟩
  -- Split `Finset.univ = (⋃ r' < r, periodCols r') ∪ periodCols r ∪ (⋃ r' > r, periodCols r')`!
  rw [← hper_union, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hper_disj r₁ r₂ hne)]
  have hsplit_r : (Finset.univ : Finset (Fin m_p)) =
      (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1) ∪ {r} ∪ (Finset.univ.filter fun r' : Fin m_p => r.1 < r'.1) := by
    ext r'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, true_iff]
    rcases lt_trichotomy r'.1 r.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Fin.ext h))
    · exact Or.inr h
  have hd1 : Disjoint (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1) {r} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hd2 : Disjoint ((Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1) ∪ {r}) (Finset.univ.filter fun r' : Fin m_p => r.1 < r'.1) := by
    rw [Finset.disjoint_left]; intro r' hr'1 hr'2
    rcases Finset.mem_union.mp hr'1 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp hr'2).2; omega
    · rw [Finset.mem_singleton.mp h2] at hr'2; exact lt_irrefl _ (Finset.mem_filter.mp hr'2).2
  conv_lhs => rw [hsplit_r, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlt_all : ∑ r' ∈ Finset.univ.filter (fun r' : Fin m_p => r'.1 < r.1), ∑ i ∈ periodCols r', (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i =
      ∑ i ∈ (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1).biUnion periodCols, f i := by
    rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hper_disj r₁ r₂ hne)]
    refine Finset.sum_congr rfl fun r' hr' => Finset.sum_congr rfl fun i hi => ?_
    have hr'_le : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr').2
    have hle : tL_idx i ≤ x := ((hper_in_Ioo r' i hi).2.le.trans (mul_le_mul_of_nonneg_right hr'_le hp_pos.le)).trans hr_lo
    simp [hle]
  have hgt_zero : ∑ r' ∈ Finset.univ.filter (fun r' : Fin m_p => r.1 < r'.1), ∑ i ∈ periodCols r', (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i = 0 := by
    refine Finset.sum_eq_zero fun r' hr' => Finset.sum_eq_zero fun i hi => ?_
    have hr'_ge : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr').2
    have hgt : x < tL_idx i := (hr_hi.trans (mul_le_mul_of_nonneg_right hr'_ge hp_pos.le)).trans_lt (hper_in_Ioo r' i hi).1
    simp [not_le.mpr hgt]
  have hcur_eq : ∑ i ∈ periodCols r, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i =
      (∑ u : Fin ls.1, f (slowList r)[u.1]) + (∑ u : Fin lf.1, f (fastList r)[u.1]) := by
    have hpart : periodCols r = slowCols r ∪ fastCols r := by
      ext i; simp only [slowCols, fastCols, Finset.mem_union, Finset.mem_filter]
      cases isSlowIdx i <;> simp
    have hdisj_sf : Disjoint (slowCols r) (fastCols r) := by
      rw [Finset.disjoint_left]; intro i h1 h2; have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [hpart, Finset.sum_union hdisj_sf]
    have hS : ∑ i ∈ slowCols r, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i = ∑ u : Fin ls.1, f (slowList r)[u.1] := by
      rw [← hls_sum f, hslow_set r]
      exact Finset.sum_congr rfl fun i hi => by simp only [tL_idx, (Finset.mem_filter.mp hi).2, ↓reduceIte]
    have hF : ∑ i ∈ fastCols r, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i = ∑ u : Fin lf.1, f (fastList r)[u.1] := by
      rw [← hlf_sum f, hfast_set r]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [tL_idx, (Finset.mem_filter.mp hi).2, Bool.false_eq_true, ↓reduceIte]
    rw [hS, hF]
  rw [hlt_all, hgt_zero, add_zero, hcur_eq, ← add_assoc]

private lemma large_band_target_interp {q n N_act : ℕ} (hq : IsLargeBandDim q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (inList_L : Finset (Fin n))
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (j_p : ℕ)
    (hL_card_p : (inList_L.card : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ 4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hAct_p : ∀ α b, (∃ r, cAct α r b ≠ 0) →
      (j_p = 0 → jAct α = 0) ∧
      (1 ≤ j_p → (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (bandM q) ^ (-100 : ℝ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      qTilde.eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x)
    (r : Fin (2 ^ j_p)) (x θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθx : (1 - θ) * ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) + θ * (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) = x) :
    let n_L := inList_L.card
    let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
    let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
    ∑ i : Fin n_L, |(1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x| ≤ 1 := by
  classical
  intro n_L emb p
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  let m_p : ℕ := 2 ^ j_p
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hmp_p : (m_p : ℝ) * p = 1 := by
    dsimp only [m_p, p]; rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  have hu0 : 0 ≤ (r.1 : ℝ) * p := by positivity
  have hv1 : ((r.1 : ℝ) + 1) * p ≤ 1 := by
    have : (r.1 : ℝ) + 1 ≤ (m_p : ℝ) := by exact_mod_cast r.2
    exact (mul_le_mul_of_nonneg_right this hp_pos.le).trans_eq hmp_p
  have hx_lo : (r.1 : ℝ) * p ≤ x := by nlinarith only [hθx, hθ0, hp_pos]
  have hx_hi : x ≤ ((r.1 : ℝ) + 1) * p := by nlinarith only [hθx, hθ1, hp_pos]
  -- Every active action `α` has `jAct α ≤ j_p`, so `hatCtrlScalar (jAct α)` is EXACTLY AFFINE on `[r*p, (r+1)*p]`!
  have hact_aff : ∀ (α : Fin N_act) (b : Fin data.k),
      (1 - θ) * hatCtrlScalar (jAct α) (fun s => cAct α s b) ((r.1 : ℝ) * p) +
      θ * hatCtrlScalar (jAct α) (fun s => cAct α s b) (((r.1 : ℝ) + 1) * p) =
      hatCtrlScalar (jAct α) (fun s => cAct α s b) x := fun α b => by
    by_cases hnz : ∃ s, cAct α s b ≠ 0
    · have hjle : jAct α ≤ j_p := by
        by_cases hjp0 : j_p = 0
        · rw [(hAct_p α b hnz).1 hjp0]; omega
        · have h1 := (hAct_p α b hnz).2 (by omega)
          have hlt1 : (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) < 1 :=
            h1.trans_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hM_gt1 (by norm_num : (-100 : ℝ) < 0))
          rw [zpow_neg, zpow_natCast, mul_inv_lt_iff₀ (by positivity), one_mul] at hlt1
          have hnat : 2 ^ jAct α < 2 ^ j_p := by exact_mod_cast hlt1
          exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat).le
      have hr_u : (r.1 : ℝ) / (2 ^ j_p : ℝ) = (r.1 : ℝ) * p := by dsimp only [p]; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
      have hr_v : ((r.1 + 1 : ℕ) : ℝ) / (2 ^ j_p : ℝ) = ((r.1 : ℝ) + 1) * p := by dsimp only [p]; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl
      have hθ_eq' : (x - (r.1 : ℝ) * p) / (((r.1 : ℝ) + 1) * p - (r.1 : ℝ) * p) = θ := by
        have hsub : ((r.1 : ℝ) + 1) * p - (r.1 : ℝ) * p = p := by ring
        rw [hsub]; field_simp [hp_pos.ne']; linarith only [hθx]
      have haff := hatCtrlScalar_affine_on_subcell hjle (fun s => cAct α s b) r (hr_u.symm ▸ hx_lo) (hr_v.symm ▸ hx_hi)
      dsimp only at haff
      rw [hr_u, hr_v, hθ_eq'] at haff; exact haff.symm
    · push Not at hnz; have h0 : ∀ t, hatCtrlScalar (jAct α) (fun s => cAct α s b) t = 0 := fun t => by simp [hatCtrlScalar, hnz]
      simp [h0]
  have hdiff_qin : ∀ i : Fin n_L,
      (1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x =
      (1 - θ) * q_in.eval (emb i) ((r.1 : ℝ) * p) + θ * q_in.eval (emb i) (((r.1 : ℝ) + 1) * p) - q_in.eval (emb i) x := fun i => by
    rw [hqTilde_eq (emb i) ((r.1 : ℝ) * p) hu0 (by linarith only [hv1, hp_pos]),
      hqTilde_eq (emb i) (((r.1 : ℝ) + 1) * p) (by linarith only [hu0, hp_pos]) hv1,
      hqTilde_eq (emb i) x (hu0.trans hx_lo) (hx_hi.trans hv1)]
    have hact_eq : (1 - θ) * (∑ α : Fin N_act, ∑ b : Fin data.k, R' (emb i) b * hatCtrlScalar (jAct α) (fun s => cAct α s b) ((r.1 : ℝ) * p)) +
          θ * (∑ α : Fin N_act, ∑ b : Fin data.k, R' (emb i) b * hatCtrlScalar (jAct α) (fun s => cAct α s b) (((r.1 : ℝ) + 1) * p)) =
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' (emb i) b * hatCtrlScalar (jAct α) (fun s => cAct α s b) x := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← hact_aff α b]; ring
    linarith only [hact_eq]
  have hD100 : 8 * (bandM q) ^ ((bandW q : ℝ) + 100) ≤ (bandD q) ^ (100 : ℝ) := by
    have hW100 : ((bandW q : ℝ) + 100) + 10 ≤ 2 * (bandW q : ℝ) := by
      have hL30 := bandL_ge_two_pow_30 hq
      have h110 : 110 ≤ bandL q := (by norm_num : 110 ≤ 2 ^ 30).trans hL30
      have hW110 : (110 : ℝ) ≤ (bandW q : ℝ) := by
        unfold bandW
        exact_mod_cast h110.trans ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 256)))
      linarith only [hW110]
    have h8M : (8 : ℝ) ≤ (bandM q) ^ (10 : ℝ) := by
      have hM2 : (2 : ℝ) ≤ bandM q := by
        unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (bandM q) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 3
        _ = (bandM q) ^ (3 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (bandM q) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have hD1 : (1 : ℝ) ≤ bandD q := by unfold bandD; exact (Real.rpow_zero 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
    calc 8 * (bandM q) ^ ((bandW q : ℝ) + 100) ≤ (bandM q) ^ (10 : ℝ) * (bandM q) ^ ((bandW q : ℝ) + 100) := mul_le_mul_of_nonneg_right h8M (by positivity)
      _ = (bandM q) ^ (((bandW q : ℝ) + 100) + 10) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
      _ ≤ (bandM q) ^ (2 * (bandW q : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le hW100
      _ ≤ bandD q := hHier.2.2.1 2 (by norm_num) (by norm_num)
      _ = (bandD q) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (bandD q) ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  calc ∑ i : Fin n_L, |(1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x|
      = ∑ i : Fin n_L, |(1 - θ) * q_in.eval (emb i) ((r.1 : ℝ) * p) + θ * q_in.eval (emb i) (((r.1 : ℝ) + 1) * p) - q_in.eval (emb i) x| :=
        Finset.sum_congr rfl fun i _ => by rw [hdiff_qin i]
    _ ≤ ∑ _i : Fin n_L, 2 * (bandD q) ^ (-100 : ℝ) * p := Finset.sum_le_sum fun i _ => by
        have hd := q_in.interp_defect_le (emb i) (a := (r.1 : ℝ) * p) (b := ((r.1 : ℝ) + 1) * p) (t := x)
          hu0 hx_lo hx_hi hv1 (θ := θ) hθ0 hθ1 hθx
        rwa [show ((r.1 : ℝ) + 1) * p - (r.1 : ℝ) * p = p by ring] at hd
    _ = 2 * ((n_L : ℝ) * p) * (bandD q) ^ (-100 : ℝ) := by simp; ring
    _ ≤ 8 * (bandM q) ^ ((bandW q : ℝ) + 100) * (bandD q) ^ (-100 : ℝ) := by nlinarith only [hL_card_p, show 0 ≤ (bandD q) ^ (-100 : ℝ) by positivity]
    _ ≤ (bandD q) ^ (100 : ℝ) * (bandD q) ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hD100 (by positivity)
    _ = 1 := by rw [← Real.rpow_add hD_pos]; norm_num

private lemma large_band_list_raw_bounds {d m_ext q n : ℕ}
    (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)}
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (inList_L : Finset (Fin n))
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (j_p : ℕ)
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1)
    (isSlow : Fin n → Bool)
    (periodCols : Fin (2 ^ j_p) → Finset (Fin inList_L.card))
    (hper_disj : ∀ r₁ r₂ : Fin (2 ^ j_p), r₁ ≠ r₂ → Disjoint (periodCols r₁) (periodCols r₂))
    (slowList fastList : Fin (2 ^ j_p) → List (Fin inList_L.card))
    (hslow_nd : ∀ r, (slowList r).Nodup)
    (hslow_set : ∀ r, (slowList r).toFinset = (periodCols r).filter fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = true)
    (hslow_row : ∀ (r : Fin (2 ^ j_p)) (k : Fin ((slowList r).length + 1)) (row : ℕ+),
      |(∑ u : Fin k.1, largeBandInitRows data R' a_aux row ((inList_L.orderEmbOfFin rfl).toEmbedding (slowList r)[u.1])) -
        (if (slowList r).length = 0 then (0 : ℝ) else (k.1 : ℝ) / ((slowList r).length : ℝ)) *
          ∑ i ∈ (periodCols r).filter (fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = true),
            largeBandInitRows data R' a_aux row ((inList_L.orderEmbOfFin rfl).toEmbedding i)| ≤
        C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ))
    (hfast_nd : ∀ r, (fastList r).Nodup)
    (hfast_set : ∀ r, (fastList r).toFinset = (periodCols r).filter fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = false)
    (hfast_row : ∀ (r : Fin (2 ^ j_p)) (k : Fin ((fastList r).length + 1)) (row : ℕ+),
      |(∑ u : Fin k.1, largeBandInitRows data R' a_aux row ((inList_L.orderEmbOfFin rfl).toEmbedding (fastList r)[u.1])) -
        (if (fastList r).length = 0 then (0 : ℝ) else (k.1 : ℝ) / ((fastList r).length : ℝ)) *
          ∑ i ∈ (periodCols r).filter (fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = false),
            largeBandInitRows data R' a_aux row ((inList_L.orderEmbOfFin rfl).toEmbedding i)| ≤
        C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ))
    (hcut_raw : ∀ k : Fin (2 ^ j_p + 1),
      let n_L := inList_L.card
      let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
      let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
      let tk : ℝ := (k.1 : ℝ) * p
      let prefSet : Finset (Fin n_L) := (Finset.univ.filter fun r : Fin (2 ^ j_p) => r.1 < k.1).biUnion periodCols
      let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
      (∀ c : Fin q, |(∑ i ∈ prefSet, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
      l2Norm (fun b : Fin data.k => (∑ i ∈ prefSet, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
      (∀ r : ℕ+, |(∑ i ∈ prefSet, a_aux r (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) tk * a_aux r (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r.1 : ℝ) ^ 12))
    (tL : Fin n → ℝ) (tL_idx : Fin inList_L.card → ℝ)
    (htL_emb : ∀ i : Fin inList_L.card, tL ((inList_L.orderEmbOfFin rfl).toEmbedding i) = tL_idx i)
    (hcell_eval : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∃ (r : Fin (2 ^ j_p)) (θ : ℝ) (ls : Fin ((slowList r).length + 1)) (lf : Fin ((fastList r).length + 1)),
        0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) + θ * (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) = x ∧
        ((slowList r).length ≠ 0 → |(ls.1 : ℝ) / ((slowList r).length : ℝ) - θ| ≤ 2 / ((slowList r).length : ℝ)) ∧
        ((fastList r).length ≠ 0 → |(lf.1 : ℝ) / ((fastList r).length : ℝ) - θ| ≤ 2 / ((fastList r).length : ℝ)) ∧
        ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin inList_L.card → E),
          ∑ i : Fin inList_L.card, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i =
            (∑ i ∈ (Finset.univ.filter fun r' : Fin (2 ^ j_p) => r'.1 < r.1).biUnion periodCols, f i) +
            (∑ u : Fin ls.1, f (slowList r)[u.1]) +
            (∑ u : Fin lf.1, f (fastList r)[u.1]))
    (htarget_interp : ∀ (r : Fin (2 ^ j_p)) (x θ : ℝ),
      0 ≤ θ → θ ≤ 1 → (1 - θ) * ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) + θ * (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) = x →
      ∑ i : Fin inList_L.card, |(1 - θ) * qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) +
        θ * qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) -
        qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) x| ≤ 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    (∀ c : Fin q, |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j| ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (100 : ℕ)) ∧
    l2Norm (fun b : Fin data.k => ∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j) ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) ∧
    (∀ r : ℕ+, |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux r j| ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) * (r.1 : ℝ) ^ 12) := by
  classical
  intro E0
  let n_L := inList_L.card
  let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  have hsum_L : ∀ {E : Type} [AddCommMonoid E] (f : Fin n → E), ∑ j ∈ inList_L, f j = ∑ i : Fin n_L, f (emb i) := fun f =>
    (Finset.sum_bij (fun (i : Fin n_L) _ => emb i) (fun i _ => hemb_mem i) (fun _ _ _ _ h => emb.injective h)
      (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
        rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (show (data.k : ℝ) ≤ 2 * (q : ℝ) by nlinarith only [h1, hinv, hq_pos])
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h1 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    have h2 : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (two_pow_bandL_bounds hq2).1)
  let m_p : ℕ := 2 ^ j_p
  let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
  let Zsc : ℝ := 4 * bandT q * Real.sqrt (q : ℝ)
  have hZsc_pos : 0 < Zsc := by dsimp only [Zsc]; positivity
  have hZ_abs : ∀ (b : Fin data.k) (j : Fin n), |data.Z b j| ≤ Zsc := fun b j => by
    have hsq : (data.Z b j) ^ 2 ≤ Zsc ^ 2 :=
      (Finset.single_le_sum (f := fun b' : Fin data.k => (data.Z b' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
        ((data.Z_full_norm j).trans_eq (by dsimp only [Zsc]; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hZsc_pos.le] at hrt
  have hE0_abs : ∀ (c : Fin q) (j : Fin n), |E0 c j| ≤ 1 := fun c j => by
    have hε := (eq_ranktree_preconds hq).1; have hd0 : 0 < 2 * Real.sqrt (q : ℝ) * bandEps q := by positivity
    dsimp only [E0]; rw [abs_div, abs_of_pos hd0, div_le_one hd0]
    have hsq : (data.E c j) ^ 2 ≤ (2 * Real.sqrt (q : ℝ) * bandEps q) ^ 2 :=
      (Finset.single_le_sum (f := fun c' : Fin q => (data.E c' j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans
        ((data.E_norm j).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring))
    have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hd0.le] at hrt
  obtain ⟨_, hC_loc_q, hL_lt_q⟩ := large_band_list_pre_bounds hd hq hqd hs_lo hs_hi
  let slowCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = true
  let fastCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = false
  obtain ⟨r, θ, ls, lf, hθ0, hθ1, hθx, hls_cnt, hlf_cnt, hsum_eval⟩ := hcell_eval x hx0 hx1
  let prefL := (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1).biUnion periodCols
  let prefR := (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1 + 1).biUnion periodCols
  have hpref_diff : ∀ {E : Type} [AddCommGroup E] (f : Fin n_L → E),
      (∑ i ∈ prefR, f i) - (∑ i ∈ prefL, f i) = (∑ i ∈ slowCols r, f i) + ∑ i ∈ fastCols r, f i := fun f => by
    have hU : prefR = prefL ∪ periodCols r := by
      ext i; simp only [prefR, prefL, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r', hr', hi⟩; by_cases heq : r' = r; exact Or.inr (heq ▸ hi); exact Or.inl ⟨r', by omega, hi⟩
      · rintro (⟨r', hr', hi⟩ | hi); exact ⟨r', by omega, hi⟩; exact ⟨r, by omega, hi⟩
    have hD : Disjoint prefL (periodCols r) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨r', hr', hi'⟩
      exact Finset.disjoint_left.mp (hper_disj r' r (by intro heq; rw [heq] at hr'; exact lt_irrefl _ (Finset.mem_filter.mp hr').2)) hi' h2
    have hSF : periodCols r = slowCols r ∪ fastCols r := by
      ext i; simp only [slowCols, fastCols, Finset.mem_union, Finset.mem_filter]; cases isSlow (emb i) <;> simp
    have hDSF : Disjoint (slowCols r) (fastCols r) := by
      rw [Finset.disjoint_left]; intro i h1 h2; have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [hU, Finset.sum_union hD, add_sub_cancel_left, hSF, Finset.sum_union hDSF]
  -- Scalar interior bound helper for ANY normalized row `f` with `|f j| ≤ 1` at `largeBandInitRows` index `row`!
  have hscalar_err : ∀ (row : ℕ+) (f : Fin n → ℝ) (hf1 : ∀ j, |f j| ≤ 1)
      (hrow_eq : ∀ j, largeBandInitRows data R' a_aux row j = f j)
      (Bcut : ℝ),
      |(∑ i ∈ prefL, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) * f (emb i)| ≤ Bcut →
      |(∑ i ∈ prefR, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * f (emb i)| ≤ Bcut →
      |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * f j| ≤
        Bcut + 2 * (C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ)) + 5 := fun row f hf1 hrow_eq Bcut hL hR => by
    rw [hsum_L]
    have hlhs : ∑ i : Fin n_L, ((if tL (emb i) ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) * f (emb i) =
        ((∑ i ∈ prefL, f (emb i)) + ((∑ u : Fin ls.1, f (emb (slowList r)[u.1])) + (∑ u : Fin lf.1, f (emb (fastList r)[u.1])))) -
          ∑ i : Fin n_L, qTilde.eval (emb i) x * f (emb i) := by
      have htL_emb' : ∀ i : Fin n_L, tL (emb i) = tL_idx i := htL_emb
      simp_rw [htL_emb', sub_mul, Finset.sum_sub_distrib]
      have h1 := hsum_eval (E := ℝ) (fun i => f (emb i))
      simp only [smul_eq_mul] at h1; rw [h1, add_assoc]
    rw [hlhs]
    have hid := eq_interior_multipart (E := ℝ) (M := 2)
      (∑ i ∈ prefL, f (emb i)) (∑ i ∈ prefR, f (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) * f (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * f (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) x * f (emb i))
      (fun c => if c = 0 then ∑ i ∈ slowCols r, f (emb i) else ∑ i ∈ fastCols r, f (emb i))
      (fun c => if c = 0 then ∑ u : Fin ls.1, f (emb (slowList r)[u.1]) else ∑ u : Fin lf.1, f (emb (fastList r)[u.1]))
      (fun c => if c = 0 then ls.1 else lf.1)
      (fun c => if c = 0 then (slowList r).length else (fastList r).length) θ
      (by rw [Fin.sum_univ_two]; simp [hpref_diff])
      (fun c hc => by
        rcases fin2_cases c with rfl | rfl
        · simp only [↓reduceIte] at hc ⊢
          have hnil : slowList r = [] := List.eq_nil_of_length_eq_zero hc
          have hs0 : slowCols r = ∅ := by dsimp only [slowCols, emb]; rw [← hslow_set r, hnil]; simp
          have hls0 : ls.1 = 0 := by have := ls.2; omega
          simp [hs0, hls0]
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hc ⊢
          have hnil : fastList r = [] := List.eq_nil_of_length_eq_zero hc
          have hf0 : fastCols r = ∅ := by dsimp only [fastCols, emb]; rw [← hfast_set r, hnil]; simp
          have hlf0 : lf.1 = 0 := by have := lf.2; omega
          simp [hf0, hlf0])
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, smul_eq_mul] at hid
    rw [hid]
    -- Bound each of the 5 pieces:
    have hcut_term : |(1 - θ) * ((∑ i ∈ prefL, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) * f (emb i)) +
          θ * ((∑ i ∈ prefR, f (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * f (emb i))| ≤ Bcut := by
      calc _ ≤ |(1 - θ) * _| + |θ * _| := abs_add_le _ _
        _ = (1 - θ) * |_| + θ * |_| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hθ1]), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * Bcut + θ * Bcut := add_le_add (mul_le_mul_of_nonneg_left hL (by linarith only [hθ1])) (mul_le_mul_of_nonneg_left hR hθ0)
        _ = Bcut := by ring
    have hcen_s : |(∑ u : Fin ls.1, f (emb (slowList r)[u.1])) - (if (slowList r).length = 0 then (0 : ℝ) else (ls.1 : ℝ) / ((slowList r).length : ℝ)) * ∑ i ∈ slowCols r, f (emb i)| ≤
        C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ) := by
      dsimp only [slowCols, emb]; simpa [hrow_eq] using hslow_row r ls row
    have hcen_f : |(∑ u : Fin lf.1, f (emb (fastList r)[u.1])) - (if (fastList r).length = 0 then (0 : ℝ) else (lf.1 : ℝ) / ((fastList r).length : ℝ)) * ∑ i ∈ fastCols r, f (emb i)| ≤
        C_local * (row.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ) := by
      dsimp only [fastCols, emb]; simpa [hrow_eq] using hfast_row r lf row
    have hcnt_s : |((if (slowList r).length = 0 then (0 : ℝ) else (ls.1 : ℝ) / ((slowList r).length : ℝ)) - θ) * ∑ i ∈ slowCols r, f (emb i)| ≤ 2 := by
      by_cases h0 : (slowList r).length = 0
      · have hs0 : slowCols r = ∅ := by dsimp only [slowCols, emb]; rw [← hslow_set r, List.eq_nil_of_length_eq_zero h0]; simp
        simp [hs0]
      · rw [ite_eq_right h0, abs_mul]
        have hsum_le : |∑ i ∈ slowCols r, f (emb i)| ≤ ((slowList r).length : ℝ) := by
          have hc : (slowCols r).card = (slowList r).length := by dsimp only [slowCols, emb]; rw [← hslow_set r, List.toFinset_card_of_nodup (hslow_nd r)]
          calc |∑ i ∈ slowCols r, f (emb i)| ≤ ∑ _i ∈ slowCols r, (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hf1 (emb i))
            _ = ((slowCols r).card : ℝ) := by simp
            _ = ((slowList r).length : ℝ) := by rw [hc]
        have ha_pos : (0 : ℝ) < ((slowList r).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        calc _ ≤ (2 / ((slowList r).length : ℝ)) * ((slowList r).length : ℝ) := mul_le_mul (hls_cnt h0) hsum_le (abs_nonneg _) (by positivity)
          _ = 2 := div_mul_cancel₀ _ ha_pos.ne'
    have hcnt_f : |((if (fastList r).length = 0 then (0 : ℝ) else (lf.1 : ℝ) / ((fastList r).length : ℝ)) - θ) * ∑ i ∈ fastCols r, f (emb i)| ≤ 2 := by
      by_cases h0 : (fastList r).length = 0
      · have hf0 : fastCols r = ∅ := by dsimp only [fastCols, emb]; rw [← hfast_set r, List.eq_nil_of_length_eq_zero h0]; simp
        simp [hf0]
      · rw [ite_eq_right h0, abs_mul]
        have hsum_le : |∑ i ∈ fastCols r, f (emb i)| ≤ ((fastList r).length : ℝ) := by
          have hc : (fastCols r).card = (fastList r).length := by dsimp only [fastCols, emb]; rw [← hfast_set r, List.toFinset_card_of_nodup (hfast_nd r)]
          calc |∑ i ∈ fastCols r, f (emb i)| ≤ ∑ _i ∈ fastCols r, (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hf1 (emb i))
            _ = ((fastCols r).card : ℝ) := by simp
            _ = ((fastList r).length : ℝ) := by rw [hc]
        have ha_pos : (0 : ℝ) < ((fastList r).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        calc _ ≤ (2 / ((fastList r).length : ℝ)) * ((fastList r).length : ℝ) := mul_le_mul (hlf_cnt h0) hsum_le (abs_nonneg _) (by positivity)
          _ = 2 := div_mul_cancel₀ _ ha_pos.ne'
    have htgt_term : |(1 - θ) * (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) * f (emb i)) +
          θ * (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * f (emb i)) -
          ∑ i : Fin n_L, qTilde.eval (emb i) x * f (emb i)| ≤ 1 := by
      have hrew : (1 - θ) * (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) * f (emb i)) +
            θ * (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * f (emb i)) -
            ∑ i : Fin n_L, qTilde.eval (emb i) x * f (emb i) =
          ∑ i : Fin n_L, ((1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x) * f (emb i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hf1 (emb i)) (abs_nonneg _)).trans_eq (mul_one _))).trans (htarget_interp r x θ hθ0 hθ1 hθx)
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hcut_term ((abs_add_le _ _).trans (add_le_add hcen_s hcen_f))))
        ((abs_add_le _ _).trans (add_le_add hcnt_s hcnt_f))))
      htgt_term).trans ?_)
    linarith only []
  have hcL := hcut_raw r.castSucc
  have hcR := hcut_raw r.succ
  have hsucc_eq : (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) = ((r.1 : ℝ) + 1) * p := by simp
  have hcR' : (∀ c : Fin q, |(∑ i ∈ prefR, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
      l2Norm (fun b : Fin data.k => (∑ i ∈ prefR, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
      (∀ r_a : ℕ+, |(∑ i ∈ prefR, a_aux r_a (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) * a_aux r_a (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r_a.1 : ℝ) ^ 12) := by
    have h := hcR
    dsimp only at h
    change (∀ c : Fin q, |(∑ i ∈ prefR, E0 c (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) * E0 c (emb i)| ≤ (q : ℝ) ^ (50 : ℕ)) ∧
      l2Norm (fun b : Fin data.k => (∑ i ∈ prefR, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) * data.Z b (emb i)) ≤ (bandT q) ^ (7 : ℝ) ∧
      (∀ r_a : ℕ+, |(∑ i ∈ prefR, a_aux r_a (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) * a_aux r_a (emb i)| ≤ (bandT q) ^ (7 : ℝ) * (r_a.1 : ℝ) ^ 12) at h
    rw [hsucc_eq] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · -- `E^0 c`: `≤ q^{50} + 2 * (q * q^6 * q) + 5 ≤ (1/2) * q^{100}`!
    intro c
    let rowE : ℕ+ := ⟨1 + data.m + data.k + c.1 + 1, by omega⟩
    have hrowE_le : rowE.1 ≤ largeBandInitCount data := by dsimp only [rowE, largeBandInitCount]; have := c.2; omega
    have hrowE_eq : ∀ j, largeBandInitRows data R' a_aux rowE j = E0 c j := fun j => by
      dsimp only [largeBandInitRows, rowE]
      have h0 : 1 + data.m + data.k + c.1 + 1 - 1 ≠ 0 := by omega
      have h1 : ¬(1 + data.m + data.k + c.1 + 1 - 1 - 1 < data.m) := by omega
      have h2 : ¬(1 + data.m + data.k + c.1 + 1 - 1 - 1 - data.m < data.k) := by omega
      have hsub : 1 + data.m + data.k + c.1 + 1 - 1 - 1 - data.m - data.k = c.1 := by omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_left (by omega)]
      congr 2; exact Fin.ext (by dsimp only; exact hsub)
    have h1 := hscalar_err rowE (E0 c) (hE0_abs c) hrowE_eq ((q : ℝ) ^ (50 : ℕ)) (hcL.1 c) (hcR'.1 c)
    have hcen_le : C_local * (rowE.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ) ≤ (q : ℝ) ^ (50 : ℕ) := by
      have hr1 : (rowE.1 : ℝ) ≤ (q : ℝ) ^ 3 := by
        have : (rowE.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrowE_le.trans (largeBandInitCount_le hq data))
        nlinarith only [this, hq_big, hq_pos]
      calc C_local * (rowE.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ)
          ≤ (q : ℝ) * ((q : ℝ) ^ 3) ^ 2 * (q : ℝ) := mul_le_mul (mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 2) (sq_nonneg _) hq_pos.le) hL_lt_q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (8 : ℕ) := by ring
        _ ≤ (q : ℝ) ^ (50 : ℕ) := pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)
    have hq100 : 3 * (q : ℝ) ^ (50 : ℕ) + 5 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (100 : ℕ) := by
      have h5 : (5 : ℝ) ≤ (q : ℝ) ^ (50 : ℕ) := (by linarith only [hq_big] : (5 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
      have h8 : (8 : ℝ) ≤ (q : ℝ) ^ (50 : ℕ) := (by linarith only [hq_big] : (8 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
      have hm := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ (q : ℝ) ^ (50 : ℕ))
      linarith only [h5, hm, show (q : ℝ) ^ (50 : ℕ) * (q : ℝ) ^ (50 : ℕ) = (q : ℝ) ^ (100 : ℕ) by ring]
    linarith only [h1, hcen_le, hq100]
  · -- Full `Z`: `l2Norm ≤ (1/2) * T^{10}`!
    have hcoord : ∀ b : Fin data.k, |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j| ≤
        Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5) := fun b => by
      let rowZ : ℕ+ := ⟨1 + data.m + b.1 + 1, by omega⟩
      have hrowZ_le : rowZ.1 ≤ largeBandInitCount data := by dsimp only [rowZ, largeBandInitCount]; have := b.2; omega
      have hrowZ_eq : ∀ j, largeBandInitRows data R' a_aux rowZ j = data.Z b j / Zsc := fun j => by
        dsimp only [largeBandInitRows, rowZ]
        have h0 : 1 + data.m + b.1 + 1 - 1 ≠ 0 := by omega
        have h1 : ¬(1 + data.m + b.1 + 1 - 1 - 1 < data.m) := by omega
        have hsub : 1 + data.m + b.1 + 1 - 1 - 1 - data.m = b.1 := by omega
        rw [ite_eq_right h0, dite_eq_right h1, dite_eq_left (by omega)]
        congr 2; exact Fin.ext (by dsimp only; omega)
      have hcut_b : ∀ (S : Finset (Fin n_L)) (t0 : ℝ),
          l2Norm (fun b' : Fin data.k => (∑ i ∈ S, data.Z b' (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * data.Z b' (emb i)) ≤ (bandT q) ^ (7 : ℝ) →
          |(∑ i ∈ S, data.Z b (emb i) / Zsc) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * (data.Z b (emb i) / Zsc)| ≤ (bandT q) ^ (7 : ℝ) / Zsc := fun S t0 hbd => by
        have hrew : (∑ i ∈ S, data.Z b (emb i) / Zsc) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * (data.Z b (emb i) / Zsc) =
            ((∑ i ∈ S, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * data.Z b (emb i)) / Zsc := by
          rw [sub_div, Finset.sum_div, Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, abs_div, abs_of_pos hZsc_pos]
        refine div_le_div_of_nonneg_right ?_ hZsc_pos.le
        have hsq : ((∑ i ∈ S, data.Z b (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * data.Z b (emb i)) ^ 2 ≤ ((bandT q) ^ (7 : ℝ)) ^ 2 := by
          have hle := Finset.single_le_sum (f := fun b' : Fin data.k => ((∑ i ∈ S, data.Z b' (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) t0 * data.Z b' (emb i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
          have hn2 := pow_le_pow_left₀ (l2Norm_nonneg _) hbd 2; rw [l2Norm_sq] at hn2; exact hle.trans hn2
        have hrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
      have h1 := hscalar_err rowZ (fun j => data.Z b j / Zsc)
        (fun j => by rw [abs_div, abs_of_pos hZsc_pos, div_le_one hZsc_pos]; exact hZ_abs b j)
        hrowZ_eq ((bandT q) ^ (7 : ℝ) / Zsc) (hcut_b prefL _ hcL.2.1) (hcut_b prefR _ hcR'.2.1)
      have hcen_le : C_local * (rowZ.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ) ≤ (q : ℝ) ^ (50 : ℕ) := by
        have hr1 : (rowZ.1 : ℝ) ≤ (q : ℝ) ^ 3 := by
          have : (rowZ.1 : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast (hrowZ_le.trans (largeBandInitCount_le hq data))
          nlinarith only [this, hq_big, hq_pos]
        calc C_local * (rowZ.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ)
            ≤ (q : ℝ) * ((q : ℝ) ^ 3) ^ 2 * (q : ℝ) := mul_le_mul (mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 2) (sq_nonneg _) hq_pos.le) hL_lt_q (by positivity) (by positivity)
          _ = (q : ℝ) ^ (8 : ℕ) := by ring
          _ ≤ (q : ℝ) ^ (50 : ℕ) := pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)
      have hscale_out : ∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j =
          Zsc * ∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * (data.Z b j / Zsc) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hZsc_pos.ne']
      rw [hscale_out, abs_mul, abs_of_pos hZsc_pos]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, hcen_le]) hZsc_pos.le
    have hT10 : Real.sqrt (data.k : ℝ) * (Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5)) ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) := by
      have hrew : Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5) =
          (bandT q) ^ (7 : ℝ) + Zsc * (2 * (q : ℝ) ^ (50 : ℕ) + 5) := by field_simp [hZsc_pos.ne']; ring
      rw [hrew]
      have hTge2 : (2 : ℝ) ≤ bandT q := (eq_ranktree_preconds hq).2.2.1
      have hrtq : Real.sqrt (q : ℝ) ≤ (q : ℝ) := (Real.sqrt_le_sqrt (by nlinarith only [hq_big])).trans_eq (Real.sqrt_sq hq_pos.le)
      have hrtk : Real.sqrt (data.k : ℝ) ≤ 2 * (q : ℝ) := by
        have : (data.k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hk_le
        exact (Real.sqrt_le_sqrt (by nlinarith only [this, hq_big])).trans_eq (Real.sqrt_sq (by positivity))
      have hsec : Zsc * (2 * (q : ℝ) ^ (50 : ℕ) + 5) ≤ (bandT q) ^ (7 : ℝ) := by
        have h5 : (5 : ℝ) ≤ (q : ℝ) ^ (50 : ℕ) := (by linarith only [hq_big] : (5 : ℝ) ≤ (q : ℝ)).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith only [hq_big]) (by norm_num)))
        have h12 : (12 : ℝ) ≤ (q : ℝ) := by linarith only [hq_big]
        calc Zsc * (2 * (q : ℝ) ^ (50 : ℕ) + 5) ≤ (4 * bandT q * (q : ℝ)) * (3 * (q : ℝ) ^ (50 : ℕ)) :=
              mul_le_mul (by dsimp only [Zsc]; exact mul_le_mul_of_nonneg_left hrtq (by positivity)) (by linarith only [h5]) (by positivity) (by positivity)
          _ = 12 * (q : ℝ) * (q : ℝ) ^ (50 : ℕ) * bandT q := by ring
          _ ≤ (q : ℝ) * (q : ℝ) * (q : ℝ) ^ (50 : ℕ) * bandT q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hq_pos.le) (by positivity)) hT_pos.le
          _ = (q : ℝ) ^ (52 : ℝ) * bandT q := by rw [show (52 : ℝ) = ((52 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ ≤ bandT q * bandT q := mul_le_mul_of_nonneg_right (hHier.1 52 (by norm_num) (by norm_num)) hT_pos.le
          _ = (bandT q) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
          _ ≤ (bandT q) ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hTge2]) (by norm_num)
      have h8q : 8 * (q : ℝ) ≤ (bandT q) ^ (3 : ℝ) := by
        have h1 : 8 * (q : ℝ) ≤ (q : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hq_big]
        exact h1.trans ((hHier.1 2 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hTge2]) (by norm_num))))
      calc Real.sqrt (data.k : ℝ) * ((bandT q) ^ (7 : ℝ) + Zsc * (2 * (q : ℝ) ^ (50 : ℕ) + 5))
          ≤ (2 * (q : ℝ)) * (2 * (bandT q) ^ (7 : ℝ)) := mul_le_mul hrtk (by linarith only [hsec]) (add_nonneg (by positivity) (mul_nonneg hZsc_pos.le (by positivity))) (by positivity)
        _ = (1 / 2 : ℝ) * (8 * (q : ℝ)) * (bandT q) ^ (7 : ℝ) := by ring
        _ ≤ (1 / 2 : ℝ) * (bandT q) ^ (3 : ℝ) * (bandT q) ^ (7 : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8q (by norm_num)) (by positivity)
        _ = (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hT_pos]; congr 2; norm_num
    unfold l2Norm l2NormSq
    have hsq : ∑ b : Fin data.k, (∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j) ^ 2 ≤
        (Real.sqrt (data.k : ℝ) * (Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5))) ^ 2 := by
      calc _ ≤ ∑ _b : Fin data.k, (Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5)) ^ 2 :=
            Finset.sum_le_sum fun b _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
        _ = (data.k : ℝ) * (Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := by rw [mul_pow (Real.sqrt (data.k : ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnn_z : 0 ≤ Real.sqrt (data.k : ℝ) * (Zsc * ((bandT q) ^ (7 : ℝ) / Zsc + 2 * (q : ℝ) ^ (50 : ℕ) + 5)) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hZsc_pos.le (add_nonneg (add_nonneg (div_nonneg (by positivity) hZsc_pos.le) (by positivity)) (by norm_num)))
    exact ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn_z)).trans hT10
  · -- Auxiliary row `row_r : ℕ+`: `≤ (1/2) * T^{10} * r^{12}`!
    intro r_aux
    let rowA : ℕ+ := ⟨largeBandInitCount data + r_aux.1, by have := r_aux.2; omega⟩
    have hrowA_eq : ∀ j, largeBandInitRows data R' a_aux rowA j = a_aux r_aux j := fun j => by
      dsimp only [largeBandInitRows, rowA, largeBandInitCount]
      have h0 : 1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 ≠ 0 := by have := r_aux.2; omega
      have h1 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 < data.m) := by have := r_aux.2; omega
      have h2 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m < data.k) := by have := r_aux.2; omega
      have h3 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m - data.k < q) := by have := r_aux.2; omega
      have h4 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m - data.k - q < data.k) := by have := r_aux.2; omega
      have h5 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m - data.k - q - data.k < data.k) := by have := r_aux.2; omega
      have h6 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m - data.k - q - data.k - data.k < data.k * data.k) := by have := r_aux.2; omega
      have h7 : ¬(1 + data.m + 3 * data.k + q + data.k * data.k + q * data.k + r_aux.1 - 1 - 1 - data.m - data.k - q - data.k - data.k - data.k * data.k < q * data.k) := by have := r_aux.2; omega
      rw [ite_eq_right h0, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5, dite_eq_right h6, dite_eq_right h7]
      congr 1; exact Subtype.ext (by have := r_aux.2; dsimp only; omega)
    have h1 := hscalar_err rowA (a_aux r_aux) (ha_aux r_aux) hrowA_eq ((bandT q) ^ (7 : ℝ) * (r_aux.1 : ℝ) ^ 12)
      (hcL.2.2 r_aux) (hcR'.2.2 r_aux)
    have hr1 : (1 : ℝ) ≤ (r_aux.1 : ℝ) := by exact_mod_cast r_aux.2
    have hr12_ge1 : (1 : ℝ) ≤ (r_aux.1 : ℝ) ^ 12 := one_le_pow₀ hr1
    have hrowA_le : (rowA.1 : ℝ) ≤ (q : ℝ) ^ 3 * (r_aux.1 : ℝ) := by
      have hK : (largeBandInitCount data : ℝ) ≤ 100 * (q : ℝ) ^ 2 := by exact_mod_cast largeBandInitCount_le hq data
      have h100 : 100 * (q : ℝ) ^ 2 + 1 ≤ (q : ℝ) ^ 3 := by
        have hq2' : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_big]
        nlinarith only [hq_big, hq2']
      dsimp only [rowA]; push_cast; nlinarith only [hK, h100, hr1]
    have hTge2 : (2 : ℝ) ≤ bandT q := (eq_ranktree_preconds hq).2.2.1
    have hcen_le : C_local * (rowA.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ) ≤ (bandT q) ^ (7 : ℝ) * (r_aux.1 : ℝ) ^ 12 := by
      have hq8 : (q : ℝ) ^ (8 : ℕ) ≤ (bandT q) ^ (7 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact (hHier.1 8 (by norm_num) (by norm_num)).trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hTge2]) (by norm_num)))
      calc C_local * (rowA.1 : ℝ) ^ 2 * (bandL q : ℝ) ^ (135 : ℕ)
          ≤ (q : ℝ) * ((q : ℝ) ^ 3 * (r_aux.1 : ℝ)) ^ 2 * (q : ℝ) :=
            mul_le_mul (mul_le_mul hC_loc_q (pow_le_pow_left₀ (Nat.cast_nonneg _) hrowA_le 2) (sq_nonneg _) hq_pos.le) hL_lt_q (by positivity) (by positivity)
        _ = (q : ℝ) ^ (8 : ℕ) * (r_aux.1 : ℝ) ^ 2 := by ring
        _ ≤ (bandT q) ^ (7 : ℝ) * (r_aux.1 : ℝ) ^ 12 := mul_le_mul hq8 (pow_le_pow_right₀ hr1 (by norm_num)) (by positivity) (by positivity)
    have h5T : (5 : ℝ) ≤ (bandT q) ^ (7 : ℝ) := by
      calc (5 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ (bandT q) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hTge2 7
        _ = (bandT q) ^ (7 : ℝ) := (Real.rpow_natCast _ _).symm
    have h8T : 4 * (bandT q) ^ (7 : ℝ) ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) := by
      have h8 : (8 : ℝ) ≤ (bandT q) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ)).le.trans (pow_le_pow_left₀ (by norm_num) hTge2 3)
      calc 4 * (bandT q) ^ (7 : ℝ) = (1 / 2 : ℝ) * (8 * (bandT q) ^ (7 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((bandT q) ^ (3 : ℝ) * (bandT q) ^ (7 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 2; norm_num
    have hm12 := mul_le_mul_of_nonneg_right h8T (by positivity : 0 ≤ (r_aux.1 : ℝ) ^ 12)
    have h5_r : (5 : ℝ) ≤ (bandT q) ^ (7 : ℝ) * (r_aux.1 : ℝ) ^ 12 := by nlinarith only [h5T, hr12_ge1]
    linarith only [h1, hcen_le, h5_r, hm12]

private lemma large_band_list_prior_terms {d m_ext q n : ℕ}
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)}
    (inList_L : Finset (Fin n))
    (vHat : Fin n → Fin m_ext → ℝ)
    (j_a : ℕ) (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ)
    (j_p : ℕ)
    (hjp_ha : 1 ≤ j_a → (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (isSlow : Fin n → Bool)
    (periodCols : Fin (2 ^ j_p) → Finset (Fin inList_L.card))
    (hper_disj : ∀ r₁ r₂ : Fin (2 ^ j_p), r₁ ≠ r₂ → Disjoint (periodCols r₁) (periodCols r₂))
    (slowList fastList : Fin (2 ^ j_p) → List (Fin inList_L.card))
    (eSlow : ∀ r : Fin (2 ^ j_p), Fin ((slowList r).length + 1) → (Fin m_ext → ℝ))
    (hslow_nd : ∀ r, (slowList r).Nodup)
    (hslow_set : ∀ r, (slowList r).toFinset = (periodCols r).filter fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = true)
    (hslow_mod : ∀ (r : Fin (2 ^ j_p)) (k : Fin ((slowList r).length + 1)),
      let emb : Fin inList_L.card ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
      let mid : ℝ := ((r.1 : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(j_p : ℤ))
      eSlow r k ∈ H_a ∧
      eSlow r k - ((∑ u : Fin k.1, vHat (emb (slowList r)[u.1])) -
        (if (slowList r).length = 0 then (0 : ℝ) else (k.1 : ℝ) / ((slowList r).length : ℝ)) •
          ∑ i ∈ (periodCols r).filter (fun i => isSlow (emb i) = true), vHat (emb i)) ∈ H_e ∧
      extSeminorm Ehat (eSlow r k) ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a mid))) (Ehat.V.mulVec (eSlow r k))| ≤
          4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ))
    (eFast : ∀ r : Fin (2 ^ j_p), Fin ((fastList r).length + 1) → (Fin m_ext → ℝ))
    (hfast_nd : ∀ r, (fastList r).Nodup)
    (hfast_set : ∀ r, (fastList r).toFinset = (periodCols r).filter fun i => isSlow ((inList_L.orderEmbOfFin rfl).toEmbedding i) = false)
    (hfast_mod : ∀ (r : Fin (2 ^ j_p)) (k : Fin ((fastList r).length + 1)),
      let emb : Fin inList_L.card ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
      let mid : ℝ := ((r.1 : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(j_p : ℤ))
      eFast r k ∈ H_a ∧
      eFast r k - ((∑ u : Fin k.1, vHat (emb (fastList r)[u.1])) -
        (if (fastList r).length = 0 then (0 : ℝ) else (k.1 : ℝ) / ((fastList r).length : ℝ)) •
          ∑ i ∈ (periodCols r).filter (fun i => isSlow (emb i) = false), vHat (emb i)) ∈ H_e ∧
      extSeminorm Ehat (eFast r k) ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a mid))) (Ehat.V.mulVec (eFast r k))| ≤
          4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a mid)) μ / Real.sqrt (d : ℝ))
    (eCut : Fin (2 ^ j_p + 1) → (Fin m_ext → ℝ))
    (hcut_mod : ∀ k : Fin (2 ^ j_p + 1),
      let emb : Fin inList_L.card ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
      let tk : ℝ := (k.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))
      let prefSet : Finset (Fin inList_L.card) := (Finset.univ.filter fun r : Fin (2 ^ j_p) => r.1 < k.1).biUnion periodCols
      eCut k ∈ H_a ∧
      ((∑ i ∈ prefSet, vHat (emb i)) - ∑ i : Fin inList_L.card, qTilde.eval (emb i) tk • vHat (emb i)) - eCut k ∈ H_e ∧
      extSeminorm Ehat (eCut k) ≤ 4 * C_local * Real.sqrt (q : ℝ) ∧
      ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
        |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a tk))) (Ehat.V.mulVec (eCut k))| ≤
          4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a tk)) μ / Real.sqrt (d : ℝ))
    (tL : Fin n → ℝ) (tL_idx : Fin inList_L.card → ℝ)
    (htL_emb : ∀ i : Fin inList_L.card, tL ((inList_L.orderEmbOfFin rfl).toEmbedding i) = tL_idx i)
    (hcell_eval : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∃ (r : Fin (2 ^ j_p)) (θ : ℝ) (ls : Fin ((slowList r).length + 1)) (lf : Fin ((fastList r).length + 1)),
        0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) + θ * (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) = x ∧
        ((slowList r).length ≠ 0 → |(ls.1 : ℝ) / ((slowList r).length : ℝ) - θ| ≤ 2 / ((slowList r).length : ℝ)) ∧
        ((fastList r).length ≠ 0 → |(lf.1 : ℝ) / ((fastList r).length : ℝ) - θ| ≤ 2 / ((fastList r).length : ℝ)) ∧
        ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin inList_L.card → E),
          ∑ i : Fin inList_L.card, (if tL_idx i ≤ x then (1 : ℝ) else 0) • f i =
            (∑ i ∈ (Finset.univ.filter fun r' : Fin (2 ^ j_p) => r'.1 < r.1).biUnion periodCols, f i) +
            (∑ u : Fin ls.1, f (slowList r)[u.1]) +
            (∑ u : Fin lf.1, f (fastList r)[u.1]))
    (htarget_interp : ∀ (r : Fin (2 ^ j_p)) (x θ : ℝ),
      0 ≤ θ → θ ≤ 1 → (1 - θ) * ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) + θ * (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) = x →
      ∑ i : Fin inList_L.card, |(1 - θ) * qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) ((r.1 : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ))) +
        θ * qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) (((r.1 : ℝ) + 1) * (2 : ℝ) ^ (-(j_p : ℤ))) -
        qTilde.eval ((inList_L.orderEmbOfFin rfl).toEmbedding i) x| ≤ 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ (terms : Fin 4 → SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x)
      (indC : Fin n → ℝ),
      (∀ j, j ∉ inList_L → indC j = 0) ∧
      (∑ j ∈ inList_L, |indC j| ≤ 10) ∧
      (∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) • vHat j) -
        ((∑ j : Fin 4, (terms j).vec) + ∑ j ∈ inList_L, indC j • vHat j) ∈ H_e := by
  classical
  let n_L := inList_L.card
  let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  have hsum_L : ∀ {E : Type} [AddCommMonoid E] (f : Fin n → E), ∑ j ∈ inList_L, f j = ∑ i : Fin n_L, f (emb i) := fun f =>
    (Finset.sum_bij (fun (i : Fin n_L) _ => emb i) (fun i _ => hemb_mem i) (fun _ _ _ _ h => emb.injective h)
      (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
        rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
  let m_p : ℕ := 2 ^ j_p
  let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  let slowCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = true
  let fastCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = false
  obtain ⟨r, θ, ls, lf, hθ0, hθ1, hθx, hls_cnt, hlf_cnt, hsum_eval⟩ := hcell_eval x hx0 hx1
  let prefL := (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1).biUnion periodCols
  let prefR := (Finset.univ.filter fun r' : Fin m_p => r'.1 < r.1 + 1).biUnion periodCols
  have hpref_diff : (∑ i ∈ prefR, vHat (emb i)) - (∑ i ∈ prefL, vHat (emb i)) =
      (∑ i ∈ slowCols r, vHat (emb i)) + ∑ i ∈ fastCols r, vHat (emb i) := by
    have hU : prefR = prefL ∪ periodCols r := by
      ext i; simp only [prefR, prefL, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r', hr', hi⟩; by_cases heq : r' = r; exact Or.inr (heq ▸ hi); exact Or.inl ⟨r', by omega, hi⟩
      · rintro (⟨r', hr', hi⟩ | hi); exact ⟨r', by omega, hi⟩; exact ⟨r, by omega, hi⟩
    have hD : Disjoint prefL (periodCols r) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨r', hr', hi'⟩
      exact Finset.disjoint_left.mp (hper_disj r' r (by intro heq; rw [heq] at hr'; exact lt_irrefl _ (Finset.mem_filter.mp hr').2)) hi' h2
    have hSF : periodCols r = slowCols r ∪ fastCols r := by
      ext i; simp only [slowCols, fastCols, Finset.mem_union, Finset.mem_filter]; cases isSlow (emb i) <;> simp
    have hDSF : Disjoint (slowCols r) (fastCols r) := by
      rw [Finset.disjoint_left]; intro i h1 h2; have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [hU, Finset.sum_union hD, add_sub_cancel_left, hSF, Finset.sum_union hDSF]
  have hwt_ok : ∀ t0 : ℝ, (r.1 : ℝ) * p ≤ t0 → t0 ≤ ((r.1 : ℝ) + 1) * p →
      (1 / 3 : ℝ) ≤ hatWeight j_a x (nearestDyadicNode j_a t0) := fun t0 ht0_lo ht0_hi => by
    by_cases hja0 : j_a = 0
    · subst hja0
      have hsum := hatWeight_sum_one 0 x
      have h1 : (∑ k : Fin (2 ^ 0), hatWeight 0 x k) = hatWeight 0 x (nearestDyadicNode 0 t0) := by
        have h0 : nearestDyadicNode 0 t0 = ⟨0, by norm_num⟩ := Fin.ext (by have := (nearestDyadicNode 0 t0).2; simp at this; omega)
        rw [h0]; simp
      linarith only [hsum, h1]
    · refine hatWeight_nearest_ge_one_third j_a t0 x (Or.inr ?_)
      have hx_lo : (r.1 : ℝ) * p ≤ x := by nlinarith only [hθx, hθ0, hp_pos]
      have hx_hi : x ≤ ((r.1 : ℝ) + 1) * p := by nlinarith only [hθx, hθ1, hp_pos]
      have hdist : |x - t0| ≤ p := abs_le.mpr ⟨by linarith only [hx_lo, ht0_hi], by linarith only [hx_hi, ht0_lo]⟩
      exact hdist.trans (hjp_ha (by omega))
  have hcL := hcut_mod r.castSucc
  have hcR := hcut_mod r.succ
  have hsucc_eq : (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) = ((r.1 : ℝ) + 1) * p := by simp
  have hcR_mod : ((∑ i ∈ prefR, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) - eCut r.succ ∈ H_e := by
    have h := hcR.2.1
    change ((∑ i ∈ prefR, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.succ : Fin (m_p + 1)).1 : ℝ) * p) • vHat (emb i)) - eCut r.succ ∈ H_e at h
    rwa [hsucc_eq] at h
  have hcR_pair : ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
      |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a (((r.1 : ℝ) + 1) * p)))) (Ehat.V.mulVec (eCut r.succ))| ≤
        4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a (((r.1 : ℝ) + 1) * p))) μ / Real.sqrt (d : ℝ) := fun {μ} hμ => by
    have h := hcR.2.2.2 hμ
    change |dotProduct (lawMean μ - lawMean (ν_node (nearestDyadicNode j_a (((r.succ : Fin (m_p + 1)).1 : ℝ) * p)))) (Ehat.V.mulVec (eCut r.succ))| ≤
        4 * C_local * costCb Ehat 1 H_a H_e (ν_node (nearestDyadicNode j_a (((r.succ : Fin (m_p + 1)).1 : ℝ) * p))) μ / Real.sqrt (d : ℝ) at h
    rwa [hsucc_eq] at h
  have hms := hslow_mod r ls
  have hmf := hfast_mod r lf
  let t0 : SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
    SinglePriorTerm.smulUnit (θ := 1 - θ)
      ⟨nearestDyadicNode j_a ((r.1 : ℝ) * p), hwt_ok _ le_rfl (by linarith only [hp_pos]),
        eCut r.castSucc, hcL.1, hcL.2.2.1, hcL.2.2.2⟩ (by linarith only [hθ1]) (by linarith only [hθ0])
  let t1 : SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
    SinglePriorTerm.smulUnit (θ := θ)
      ⟨nearestDyadicNode j_a (((r.1 : ℝ) + 1) * p), hwt_ok _ (by linarith only [hp_pos]) le_rfl,
        eCut r.succ, hcR.1, hcR.2.2.1, hcR_pair⟩ hθ0 hθ1
  let t2 : SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
    ⟨nearestDyadicNode j_a (((r.1 : ℝ) + 1 / 2) * p), hwt_ok _ (by linarith only [hp_pos]) (by linarith only [hp_pos]),
      eSlow r ls, hms.1, hms.2.2.1, hms.2.2.2⟩
  let t3 : SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
    ⟨nearestDyadicNode j_a (((r.1 : ℝ) + 1 / 2) * p), hwt_ok _ (by linarith only [hp_pos]) (by linarith only [hp_pos]),
      eFast r lf, hmf.1, hmf.2.2.1, hmf.2.2.2⟩
  let terms : Fin 4 → SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
    ![t0, t1, t2, t3]
  let cCntS : ℝ := (if (slowList r).length = 0 then (0 : ℝ) else (ls.1 : ℝ) / ((slowList r).length : ℝ)) - θ
  let cCntF : ℝ := (if (fastList r).length = 0 then (0 : ℝ) else (lf.1 : ℝ) / ((fastList r).length : ℝ)) - θ
  let indC : Fin n → ℝ := fun j =>
    if hj : j ∈ inList_L then
      let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
      (if i ∈ slowCols r then cCntS else 0) + (if i ∈ fastCols r then cCntF else 0) +
      ((1 - θ) * qTilde.eval j ((r.1 : ℝ) * p) + θ * qTilde.eval j (((r.1 : ℝ) + 1) * p) - qTilde.eval j x)
    else 0
  have hindC_emb : ∀ i : Fin n_L, indC (emb i) =
      (if i ∈ slowCols r then cCntS else 0) + (if i ∈ fastCols r then cCntF else 0) +
      ((1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x) := fun i => by
    dsimp only [indC]; rw [dite_eq_left (hemb_mem i)]
    have : (inList_L.orderIsoOfFin rfl).symm ⟨emb i, hemb_mem i⟩ = i := (inList_L.orderIsoOfFin rfl).symm_apply_apply i
    rw [this]
  refine ⟨terms, indC, fun j hj => by simp [indC, hj], ?_, ?_⟩
  · rw [hsum_L]; simp_rw [hindC_emb]
    have h1 : ∑ i : Fin n_L, |if i ∈ slowCols r then cCntS else 0| ≤ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (slowCols r)) fun i _ hi => by simp [hi]]
      by_cases h0 : (slowList r).length = 0
      · have hs0 : slowCols r = ∅ := by dsimp only [slowCols, emb]; rw [← hslow_set r, List.eq_nil_of_length_eq_zero h0]; simp
        simp [hs0]
      · have hc : (slowCols r).card = (slowList r).length := by dsimp only [slowCols, emb]; rw [← hslow_set r, List.toFinset_card_of_nodup (hslow_nd r)]
        have ha_pos : (0 : ℝ) < ((slowList r).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        calc ∑ i ∈ slowCols r, |if i ∈ slowCols r then cCntS else 0|
            = ((slowCols r).card : ℝ) * |cCntS| := by
              rw [Finset.sum_congr rfl (fun i hi => by rw [ite_eq_left hi]), Finset.sum_const, nsmul_eq_mul]
          _ = ((slowList r).length : ℝ) * |(ls.1 : ℝ) / ((slowList r).length : ℝ) - θ| := by rw [hc]; dsimp only [cCntS]; rw [ite_eq_right h0]
          _ ≤ ((slowList r).length : ℝ) * (2 / ((slowList r).length : ℝ)) := mul_le_mul_of_nonneg_left (hls_cnt h0) ha_pos.le
          _ = 2 := mul_div_cancel₀ _ ha_pos.ne'
    have h2 : ∑ i : Fin n_L, |if i ∈ fastCols r then cCntF else 0| ≤ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (fastCols r)) fun i _ hi => by simp [hi]]
      by_cases h0 : (fastList r).length = 0
      · have hf0 : fastCols r = ∅ := by dsimp only [fastCols, emb]; rw [← hfast_set r, List.eq_nil_of_length_eq_zero h0]; simp
        simp [hf0]
      · have hc : (fastCols r).card = (fastList r).length := by dsimp only [fastCols, emb]; rw [← hfast_set r, List.toFinset_card_of_nodup (hfast_nd r)]
        have ha_pos : (0 : ℝ) < ((fastList r).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        calc ∑ i ∈ fastCols r, |if i ∈ fastCols r then cCntF else 0|
            = ((fastCols r).card : ℝ) * |cCntF| := by
              rw [Finset.sum_congr rfl (fun i hi => by rw [ite_eq_left hi]), Finset.sum_const, nsmul_eq_mul]
          _ = ((fastList r).length : ℝ) * |(lf.1 : ℝ) / ((fastList r).length : ℝ) - θ| := by rw [hc]; dsimp only [cCntF]; rw [ite_eq_right h0]
          _ ≤ ((fastList r).length : ℝ) * (2 / ((fastList r).length : ℝ)) := mul_le_mul_of_nonneg_left (hlf_cnt h0) ha_pos.le
          _ = 2 := mul_div_cancel₀ _ ha_pos.ne'
    have h3 := htarget_interp r x θ hθ0 hθ1 hθx
    have htri : ∑ i : Fin n_L, |(if i ∈ slowCols r then cCntS else 0) + (if i ∈ fastCols r then cCntF else 0) +
          ((1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x)| ≤
        (∑ i : Fin n_L, |if i ∈ slowCols r then cCntS else 0|) +
        (∑ i : Fin n_L, |if i ∈ fastCols r then cCntF else 0|) +
        ∑ i : Fin n_L, |(1 - θ) * qTilde.eval (emb i) ((r.1 : ℝ) * p) + θ * qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) - qTilde.eval (emb i) x| := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [htri, h1, h2, h3]
  · rw [hsum_L, hsum_L]
    have hlhs : ∑ i : Fin n_L, ((if tL (emb i) ≤ x then (1 : ℝ) else 0) - qTilde.eval (emb i) x) • vHat (emb i) =
        ((∑ i ∈ prefL, vHat (emb i)) + ((∑ u : Fin ls.1, vHat (emb (slowList r)[u.1])) + (∑ u : Fin lf.1, vHat (emb (fastList r)[u.1])))) -
          ∑ i : Fin n_L, qTilde.eval (emb i) x • vHat (emb i) := by
      have htL_emb' : ∀ i : Fin n_L, tL (emb i) = tL_idx i := htL_emb
      simp_rw [htL_emb', sub_smul, Finset.sum_sub_distrib]
      rw [hsum_eval (fun i => vHat (emb i)), add_assoc]
    rw [hlhs]
    have hid := eq_interior_multipart (M := 2)
      (∑ i ∈ prefL, vHat (emb i)) (∑ i ∈ prefR, vHat (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i))
      (∑ i : Fin n_L, qTilde.eval (emb i) x • vHat (emb i))
      (fun c => if c = 0 then ∑ i ∈ slowCols r, vHat (emb i) else ∑ i ∈ fastCols r, vHat (emb i))
      (fun c => if c = 0 then ∑ u : Fin ls.1, vHat (emb (slowList r)[u.1]) else ∑ u : Fin lf.1, vHat (emb (fastList r)[u.1]))
      (fun c => if c = 0 then ls.1 else lf.1)
      (fun c => if c = 0 then (slowList r).length else (fastList r).length) θ
      (by rw [Fin.sum_univ_two]; simp [hpref_diff])
      (fun c hc => by
        rcases fin2_cases c with rfl | rfl
        · simp only [↓reduceIte] at hc ⊢
          have hnil : slowList r = [] := List.eq_nil_of_length_eq_zero hc
          have hs0 : slowCols r = ∅ := by dsimp only [slowCols, emb]; rw [← hslow_set r, hnil]; simp
          have hls0 : ls.1 = 0 := by have := ls.2; omega
          simp [hs0, hls0]
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hc ⊢
          have hnil : fastList r = [] := List.eq_nil_of_length_eq_zero hc
          have hf0 : fastCols r = ∅ := by dsimp only [fastCols, emb]; rw [← hfast_set r, hnil]; simp
          have hlf0 : lf.1 = 0 := by have := lf.2; omega
          simp [hf0, hlf0])
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero] at hid
    have hind_eq : ∑ i : Fin n_L, indC (emb i) • vHat (emb i) =
        (cCntS • ∑ i ∈ slowCols r, vHat (emb i)) + (cCntF • ∑ i ∈ fastCols r, vHat (emb i)) +
        ((1 - θ) • (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i)) +
          θ • (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) -
          ∑ i : Fin n_L, qTilde.eval (emb i) x • vHat (emb i)) := by
      simp_rw [hindC_emb, add_smul, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [← Finset.sum_subset (Finset.subset_univ (slowCols r)) fun i _ hi => by simp [hi], Finset.smul_sum]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      · rw [← Finset.sum_subset (Finset.subset_univ (fastCols r)) fun i _ hi => by simp [hi], Finset.smul_sum]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      · simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, add_smul, smul_smul, smul_smul]
    have hterms_eq : ∑ j : Fin 4, (terms j).vec =
        (1 - θ) • eCut r.castSucc + θ • eCut r.succ + eSlow r ls + eFast r lf := by
      dsimp only [terms, t0, t1, t2, t3, SinglePriorTerm.smulUnit]
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hid, hind_eq, hterms_eq]
    have hcomb : ((1 - θ) • ((∑ i ∈ prefL, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i)) +
            θ • ((∑ i ∈ prefR, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) +
          (((∑ u : Fin ls.1, vHat (emb (slowList r)[u.1])) - (if (slowList r).length = 0 then (0 : ℝ) else (ls.1 : ℝ) / ((slowList r).length : ℝ)) • ∑ i ∈ slowCols r, vHat (emb i)) +
            ((∑ u : Fin lf.1, vHat (emb (fastList r)[u.1])) - (if (fastList r).length = 0 then (0 : ℝ) else (lf.1 : ℝ) / ((fastList r).length : ℝ)) • ∑ i ∈ fastCols r, vHat (emb i))) +
          (cCntS • ∑ i ∈ slowCols r, vHat (emb i) + cCntF • ∑ i ∈ fastCols r, vHat (emb i)) +
          ((1 - θ) • (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i)) +
            θ • (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) -
            ∑ i : Fin n_L, qTilde.eval (emb i) x • vHat (emb i))) -
        (((1 - θ) • eCut r.castSucc + θ • eCut r.succ + eSlow r ls + eFast r lf) +
          (cCntS • ∑ i ∈ slowCols r, vHat (emb i) + cCntF • ∑ i ∈ fastCols r, vHat (emb i) +
            ((1 - θ) • (∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i)) +
              θ • (∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) -
              ∑ i : Fin n_L, qTilde.eval (emb i) x • vHat (emb i)))) =
        (1 - θ) • (((∑ i ∈ prefL, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) ((r.1 : ℝ) * p) • vHat (emb i)) - eCut r.castSucc) +
        θ • (((∑ i ∈ prefR, vHat (emb i)) - ∑ i : Fin n_L, qTilde.eval (emb i) (((r.1 : ℝ) + 1) * p) • vHat (emb i)) - eCut r.succ) -
        (eSlow r ls - ((∑ u : Fin ls.1, vHat (emb (slowList r)[u.1])) - (if (slowList r).length = 0 then (0 : ℝ) else (ls.1 : ℝ) / ((slowList r).length : ℝ)) • ∑ i ∈ slowCols r, vHat (emb i))) -
        (eFast r lf - ((∑ u : Fin lf.1, vHat (emb (fastList r)[u.1])) - (if (fastList r).length = 0 then (0 : ℝ) else (lf.1 : ℝ) / ((fastList r).length : ℝ)) • ∑ i ∈ fastCols r, vHat (emb i))) := by
      simp only [smul_sub]; abel
    rw [hcomb]
    exact H_e.sub_mem (H_e.sub_mem (H_e.add_mem (H_e.smul_mem _ hcL.2.1) (H_e.smul_mem _ hcR_mod)) hms.2.1) hmf.2.1

private theorem large_band_list_realize {d m_ext q n n_band N_act : ℕ}
    (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d) (hband : 1 ≤ n_band)
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)} (hHeHa : H_e ≤ H_a)
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (inList_L : Finset (Fin n)) (hL_le : inList_L.card ≤ n_band)
    (hL_grp : ∀ j ∈ inList_L, data.groupOf j ∈ (D.bands β).groups)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_mem : ∀ j ∈ inList_L, vHat j ∈ H_a)
    (hvHat_norm : ∀ j ∈ inList_L, extStarNorm Ehat (vHat j) ≤ 2)
    (availBlk : Finset (Fin data.k))
    (hvHat_mod_He : ∀ c : Fin n → ℝ,
      (∀ j, j ∉ inList_L → c j = 0) →
      (∀ b ∈ availBlk, ∑ j ∈ inList_L, c j * data.Z b j = 0) →
      (∑ j ∈ inList_L, c j • vHat j) ∈ H_e)
    (R' : Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ j b, data.groupOf j ≠ data.blockOf b → R' j b = 0)
    (_hR'_supp : ∀ j b, j ∉ inList_L → R' j b = 0)
    (hR'_entry : ∀ j b, |R' j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ u : Fin data.k → ℝ, (∀ b, b ∉ availBlk → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ j ∈ inList_L, data.Z b j * (∑ b' : Fin data.k, R' j b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ j ∈ inList_L, (data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' j b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ j ∈ inList_L, |∑ b : Fin data.k, R' j b * u b| ≤ 2 * l2Norm u)
    (j_p : ℕ)
    (hL_grp_size : ∀ i ∈ (D.bands β).groups, (inList_L.filter fun j => data.groupOf j = i).Nonempty →
      (data.nPre i : ℝ) / 8 ≤ ((inList_L.filter fun j => data.groupOf j = i).card : ℝ))
    (hL_np : 1 ≤ j_p → ∀ j ∈ inList_L, (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)))
    (hL_card_p : (inList_L.card : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ 4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin N_act → ℕ)
    (cAct : (α : Fin N_act) → Fin (2 ^ jAct α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ α r b, |cAct α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_p : ∀ α b, (∃ r, cAct α r b ≠ 0) →
      (j_p = 0 → jAct α = 0) ∧
      (1 ≤ j_p → (2 ^ jAct α : ℝ) * (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (bandM q) ^ (-100 : ℝ)))
    (qTilde : ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      qTilde.eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' j b * hatCtrlScalar (jAct α) (fun r => cAct α r b) x)
    (j_a : ℕ) (hjp_ha : 1 ≤ j_a → (2 : ℝ) ^ (-(j_p : ℤ)) ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)))
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1)
    (isSlow : Fin n → Bool) (hisSlow_grp : ∀ j₁ j₂, data.groupOf j₁ = data.groupOf j₂ → isSlow j₁ = isSlow j₂)
    (h_e : ℝ) (_hhe_pos : 0 < h_e)
    (hslow_small : ((inList_L.filter fun j => isSlow j = true).card : ℝ) * h_e ≤ 4 * (bandM q) ^ (-200 : ℝ))
    (F_prev : Finset ℝ)
    (hF_prev : ∀ u : ℝ, (F_prev.filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card ≤ 4) :
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ tL : Fin n → ℝ,
      (∀ j ∈ inList_L, tL j ∈ largeBandGrid n_band) ∧
      (∀ j ∈ inList_L, 1 / (2000 * (n_band : ℝ)) ≤ tL j ∧ tL j ≤ 1 - 1 / (2000 * (n_band : ℝ))) ∧
      (∀ j₁ ∈ inList_L, ∀ j₂ ∈ inList_L, j₁ ≠ j₂ → 1 / (2000 * (n_band : ℝ)) ≤ |tL j₁ - tL j₂|) ∧
      (∀ j ∈ inList_L, ∀ y ∈ F_prev, 1 / (2000 * (n_band : ℝ)) ≤ |tL j - y|) ∧
      (∀ u : ℝ, ((inList_L.image tL).filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card ≤ 4) ∧
      (∀ u : ℝ, ((inList_L.filter fun j => isSlow j = true ∧ u ≤ tL j ∧ tL j ≤ u + h_e).card : ℝ) ≤ 10) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ c : Fin q, |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * E0 c j| ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (100 : ℕ)) ∧
        l2Norm (fun b : Fin data.k => ∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * data.Z b j) ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) ∧
        (∀ r : ℕ+, |∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) * a_aux r j| ≤ (1 / 2 : ℝ) * (bandT q) ^ (10 : ℝ) * (r.1 : ℝ) ^ 12)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        ∃ (terms : Fin 4 → SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x)
          (indC : Fin n → ℝ),
          (∀ j, j ∉ inList_L → indC j = 0) ∧
          (∑ j ∈ inList_L, |indC j| ≤ 10) ∧
          (∑ j ∈ inList_L, ((if tL j ≤ x then (1 : ℝ) else 0) - qTilde.eval j x) • vHat j) -
            ((∑ r : Fin 4, (terms r).vec) + ∑ j ∈ inList_L, indC j • vHat j) ∈ H_e) := by
  classical
  intro E0
  by_cases hL0 : inList_L = ∅
  · refine ⟨fun _ => 0, fun _ hj => by rw [hL0] at hj; exact absurd hj (Finset.notMem_empty _),
      fun _ hj => by rw [hL0] at hj; exact absurd hj (Finset.notMem_empty _),
      fun _ hj => by rw [hL0] at hj; exact absurd hj (Finset.notMem_empty _),
      fun _ hj => by rw [hL0] at hj; exact absurd hj (Finset.notMem_empty _),
      fun _ => by simp [hL0], fun _ => by simp [hL0],
      fun _ _ _ => ⟨fun _ => by simp [hL0], by simp [hL0, l2Norm, l2NormSq]; unfold bandT; positivity,
        fun _ => by simp [hL0]; unfold bandT; positivity⟩,
      fun x _ _ => ⟨fun _ => SinglePriorTerm.zero hd Ehat hHeHa zero_lt_one
        (mul_nonneg (mul_nonneg (by norm_num) C_local_pos.le) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) C_local_pos.le) j_a ν_node hν_node x,
        fun _ => 0, fun _ _ => rfl, by simp [hL0], by simp [hL0, SinglePriorTerm.zero, H_e.zero_mem]⟩⟩
  -- Nonempty `inList_L`:
  set n_L : ℕ := inList_L.card
  have hn_L : 1 ≤ n_L := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL0)
  have hq2 := q_pos_of_largeBandDim hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hT_pos : 0 < bandT q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hD_pos : 0 < bandD q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hHier := eq_hierarchy hq
  have hk_le : data.k ≤ 2 * q := by
    have h1 := eq_ranktree hq data.rank_bound
    have hL1 : (1 : ℝ) ≤ (bandL q : ℝ) := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)
    have hinv : ((bandL q : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have : (bandL q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hL1] : (0 : ℝ) ≤ (bandL q : ℝ))]
    exact_mod_cast (by nlinarith only [h1, hinv, hq_pos] : (data.k : ℝ) ≤ 2 * (q : ℝ))
  have hq_big : (10 ^ 6 : ℝ) ≤ (q : ℝ) := by
    have hL := bandL_ge_two_pow_30 hq
    have h2 : (20 : ℝ) ≤ (bandL q : ℝ) - 2 := by
      have : (22 : ℝ) ≤ (bandL q : ℝ) := by exact_mod_cast ((by norm_num : 22 ≤ 2 ^ 30).trans hL)
      linarith only [this]
    exact (by norm_num : (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h2).trans (two_pow_bandL_bounds hq2).1)
  have hnb_pos : (0 : ℝ) < (n_band : ℝ) := by exact_mod_cast hband
  let emb : Fin n_L ↪ Fin n := (inList_L.orderEmbOfFin rfl).toEmbedding
  have hemb_mem : ∀ i : Fin n_L, emb i ∈ inList_L := fun i => Finset.orderEmbOfFin_mem inList_L rfl i
  have hsum_L : ∀ {E : Type} [AddCommMonoid E] (f : Fin n → E), ∑ j ∈ inList_L, f j = ∑ i : Fin n_L, f (emb i) := fun f =>
    (Finset.sum_bij (fun (i : Fin n_L) _ => emb i) (fun i _ => hemb_mem i) (fun _ _ _ _ h => emb.injective h)
      (fun j hj => ⟨(inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j
        rw [OrderIso.apply_symm_apply]⟩) (fun _ _ => rfl)).symm
  let m_p : ℕ := 2 ^ j_p
  let p : ℝ := (2 : ℝ) ^ (-(j_p : ℤ))
  have hm_p_pos : 0 < m_p := pow_pos (by decide) j_p
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hmp_p : (m_p : ℝ) * p = 1 := by
    dsimp only [m_p, p]; rw [zpow_neg, zpow_natCast]; push_cast; exact mul_inv_cancel₀ (by positivity)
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
  -- Check `prop_local` helper preconditions for any subset `S : Finset (Fin n_L)` of size `1 ≤ N ≤ 20 M^{W+100}`!
  obtain ⟨hprop_local_pre, hC_loc_q, hL_lt_q⟩ := large_band_list_pre_bounds hd hq hqd hs_lo hs_hi
  have hbuild_periods := large_band_build_periods hd hq hqd Ehat hHeHa hs_lo hs_hi data D β inList_L hn_L hL_grp vHat hvHat_mem hvHat_norm availBlk hvHat_mod_He R' hR'_diag hR'_entry hImpl hR'_l1 j_p hL_grp_size hL_np hL_card_p q_in hN_act jAct cAct hcAct_bd hAct_p qTilde hqTilde_eq j_a ν_node hν_node a_aux ha_aux
  obtain ⟨periodCols, eCut, hper_disj, hper_union, hper_card, hper_grp_card, hcut_props⟩ := hbuild_periods
  -- **Step 2**: Order slow and fast parts separately inside every period `r : Fin m_p` using `prop_local`!
  let slowCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = true
  let fastCols : Fin m_p → Finset (Fin n_L) := fun r => (periodCols r).filter fun i => isSlow (emb i) = false
  have horder_set := fun (r : Fin m_p) (S : Finset (Fin n_L)) (hS_sub : S ⊆ periodCols r) =>
    large_band_order_period hd hq hqd Ehat hHeHa hs_lo hs_hi data inList_L vHat hvHat_mem hvHat_norm R' hR'_entry j_a ν_node hν_node a_aux ha_aux S
      ((by exact_mod_cast Finset.card_le_card hS_sub : (S.card : ℝ) ≤ ((periodCols r).card : ℝ)).trans (hper_card r)) (((r.1 : ℝ) + 1 / 2) * p)
  let slowList : Fin m_p → List (Fin n_L) := fun r => Classical.choose (horder_set r (slowCols r) (Finset.filter_subset _ _))
  let eSlow : (r : Fin m_p) → Fin ((slowList r).length + 1) → (Fin m_ext → ℝ) := fun r =>
    Classical.choose (Classical.choose_spec (horder_set r (slowCols r) (Finset.filter_subset _ _)))
  let fastList : Fin m_p → List (Fin n_L) := fun r => Classical.choose (horder_set r (fastCols r) (Finset.filter_subset _ _))
  let eFast : (r : Fin m_p) → Fin ((fastList r).length + 1) → (Fin m_ext → ℝ) := fun r =>
    Classical.choose (Classical.choose_spec (horder_set r (fastCols r) (Finset.filter_subset _ _)))
  have hslow_spec := fun r => Classical.choose_spec (Classical.choose_spec (horder_set r (slowCols r) (Finset.filter_subset _ _)))
  have hfast_spec := fun r => Classical.choose_spec (Classical.choose_spec (horder_set r (fastCols r) (Finset.filter_subset _ _)))
  -- Bound `(slowList r).length ≤ 4 * n_slow_L * p` and `(fastList r).length ≤ 4 * n_band * p`!
  let n_slow_L : ℕ := (inList_L.filter fun j => isSlow j = true).card
  have hslow_len_le : ∀ r : Fin m_p, ((slowList r).length : ℝ) ≤ 4 * (n_slow_L : ℝ) * p := fun r => by
    have hcard_eq : (slowList r).length = (slowCols r).card := by
      rw [← (hslow_spec r).2.1, List.toFinset_card_of_nodup (hslow_spec r).1]
    rw [hcard_eq]
    have hpart_s : ((slowCols r).card : ℝ) = ∑ g ∈ Finset.univ.filter (fun g : Fin data.m => ∃ j ∈ inList_L, data.groupOf j = g ∧ isSlow j = true),
        (((periodCols r).filter fun i => data.groupOf (emb i) = g).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      dsimp only [slowCols]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun i => data.groupOf (emb i))
        (t := Finset.univ.filter fun g : Fin data.m => ∃ j ∈ inList_L, data.groupOf j = g ∧ isSlow j = true)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb i, hemb_mem i, rfl, (Finset.mem_filter.mp hi).2⟩)]
      refine Finset.sum_congr rfl fun g hg => ?_
      rcases (Finset.mem_filter.mp hg).2 with ⟨j0, _, hg0, hs0⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext i
      simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hip, _⟩, hgi⟩; exact ⟨hip, hgi⟩
      · rintro ⟨hip, hgi⟩; exact ⟨⟨hip, by rw [hisSlow_grp (emb i) j0 (hgi.trans hg0.symm), hs0]⟩, hgi⟩
    have hpart_tot : (n_slow_L : ℝ) = ∑ g ∈ Finset.univ.filter (fun g : Fin data.m => ∃ j ∈ inList_L, data.groupOf j = g ∧ isSlow j = true),
        ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1; dsimp only [n_slow_L]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := data.groupOf)
        (t := Finset.univ.filter fun g : Fin data.m => ∃ j ∈ inList_L, data.groupOf j = g ∧ isSlow j = true)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, (Finset.mem_filter.mp hj).1, rfl, (Finset.mem_filter.mp hj).2⟩)]
      refine Finset.sum_congr rfl fun g hg => ?_
      rcases (Finset.mem_filter.mp hg).2 with ⟨j0, _, hg0, hs0⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext j
      simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hjL, _⟩, hgj⟩; exact ⟨hjL, hgj⟩
      · rintro ⟨hjL, hgj⟩; exact ⟨⟨hjL, by rw [hisSlow_grp j j0 (hgj.trans hg0.symm), hs0]⟩, hgj⟩
    rw [hpart_s, hpart_tot, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun g _ => by have h := hper_grp_card r g; dsimp only [p, emb] at h ⊢; linarith only [h]
  have hfast_len_le : ∀ r : Fin m_p, ((fastList r).length : ℝ) ≤ 4 * (n_band : ℝ) * p := fun r => by
    have hcard_eq : (fastList r).length = (fastCols r).card := by
      rw [← (hfast_spec r).2.1, List.toFinset_card_of_nodup (hfast_spec r).1]
    rw [hcard_eq]
    have hle_per : ((fastCols r).card : ℝ) ≤ ((periodCols r).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hpart_p : ((periodCols r).card : ℝ) = ∑ g : Fin data.m, (((periodCols r).filter fun i => data.groupOf (emb i) = g).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun i => data.groupOf (emb i)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hpart_L : (n_L : ℝ) = ∑ g : Fin data.m, ((inList_L.filter fun j => data.groupOf j = g).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1; dsimp only [n_L]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := data.groupOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hper_le : ((periodCols r).card : ℝ) ≤ 4 * (n_L : ℝ) * p := by
      rw [hpart_p, hpart_L, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun g _ => by have h := hper_grp_card r g; dsimp only [p, emb] at h ⊢; linarith only [h]
    have hnL_r : (n_L : ℝ) ≤ (n_band : ℝ) := by exact_mod_cast hL_le
    nlinarith only [hle_per, hper_le, hnL_r, hp_pos]
  -- Place `slowList` marks (with scale `max 1 n_slow_L`), then `fastList` marks (with scale `n_band`)!
  let n_sc_slow : ℕ := max 1 n_slow_L
  have hn_sc_slow_le : n_sc_slow ≤ n_band := max_le hband ((Finset.card_filter_le _ _).trans hL_le)
  have hslow_disj_r : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ slowList r₁, x ∉ slowList r₂ := fun r₁ r₂ hne x hx₁ hx₂ => by
    have h1 : x ∈ periodCols r₁ := (Finset.mem_filter.mp ((hslow_spec r₁).2.1 ▸ List.mem_toFinset.mpr hx₁)).1
    have h2 : x ∈ periodCols r₂ := (Finset.mem_filter.mp ((hslow_spec r₂).2.1 ▸ List.mem_toFinset.mpr hx₂)).1
    exact Finset.disjoint_left.mp (hper_disj r₁ r₂ hne) h1 h2
  have hfast_disj_r : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ fastList r₁, x ∉ fastList r₂ := fun r₁ r₂ hne x hx₁ hx₂ => by
    have h1 : x ∈ periodCols r₁ := (Finset.mem_filter.mp ((hfast_spec r₁).2.1 ▸ List.mem_toFinset.mpr hx₁)).1
    have h2 : x ∈ periodCols r₂ := (Finset.mem_filter.mp ((hfast_spec r₂).2.1 ▸ List.mem_toFinset.mpr hx₂)).1
    exact Finset.disjoint_left.mp (hper_disj r₁ r₂ hne) h1 h2
  obtain ⟨tSlow, htS_grid, htS_end, htS_sep, htS_Fprev, htS_unif, htS_sparse⟩ :=
    place_part_marks hband (le_max_left 1 n_slow_L) hn_sc_slow_le hm_p_pos hp_pos hmp_p slowList
      (fun r => (hslow_spec r).1) hslow_disj_r
      (fun r hr1 => by
        have hlen := hslow_len_le r
        have hns_r : (n_slow_L : ℝ) ≤ (n_sc_slow : ℝ) := by exact_mod_cast le_max_right 1 n_slow_L
        have ha_pos : (0 : ℝ) < ((slowList r).length : ℝ) := by exact_mod_cast hr1
        have hsc_pos : (0 : ℝ) < (n_sc_slow : ℝ) := by exact_mod_cast (le_max_left 1 n_slow_L : 1 ≤ n_sc_slow)
        rw [div_le_div_iff₀ (by positivity) ha_pos]; nlinarith only [hlen, hns_r, hp_pos])
      F_prev (fun u => (hF_prev u).trans (by norm_num))
  let allSlow : Finset (Fin n_L) := Finset.univ.biUnion fun r => (slowList r).toFinset
  let allFast : Finset (Fin n_L) := Finset.univ.biUnion fun r => (fastList r).toFinset
  have hallSlow_eq : allSlow = Finset.univ.filter fun i : Fin n_L => isSlow (emb i) = true := by
    have hrew : allSlow = Finset.univ.biUnion slowCols := Finset.biUnion_congr rfl fun r _ => (hslow_spec r).2.1
    rw [hrew]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, slowCols, Finset.mem_filter]
    constructor
    · rintro ⟨r, _, hs⟩; exact hs
    · intro hs
      have hi : i ∈ Finset.univ.biUnion periodCols := by rw [hper_union]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩; exact ⟨r, hir, hs⟩
  have hallFast_eq : allFast = Finset.univ.filter fun i : Fin n_L => isSlow (emb i) = false := by
    have hrew : allFast = Finset.univ.biUnion fastCols := Finset.biUnion_congr rfl fun r _ => (hfast_spec r).2.1
    rw [hrew]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fastCols, Finset.mem_filter]
    constructor
    · rintro ⟨r, _, hf⟩; exact hf
    · intro hf
      have hi : i ∈ Finset.univ.biUnion periodCols := by rw [hper_union]; exact Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩; exact ⟨r, hir, hf⟩
  have hF2_sparse : ∀ u : ℝ, ((F_prev ∪ allSlow.image tSlow).filter fun y => u ≤ y ∧ y ≤ u + 1 / (10 * (n_band : ℝ))).card ≤ 6 := fun u => by
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hF_prev u) (htS_sparse u))
  obtain ⟨tFast, htF_grid, htF_end, htF_sep, htF_avoid, htF_unif, htF_sparse⟩ :=
    place_part_marks hband hband le_rfl hm_p_pos hp_pos hmp_p fastList
      (fun r => (hfast_spec r).1) hfast_disj_r
      (fun r hr1 => by
        have hlen := hfast_len_le r
        have ha_pos : (0 : ℝ) < ((fastList r).length : ℝ) := by exact_mod_cast hr1
        rw [div_le_div_iff₀ (by positivity) ha_pos]; nlinarith only [hlen, hp_pos])
      (F_prev ∪ allSlow.image tSlow) hF2_sparse
  -- Combine `tSlow` and `tFast` into `tL : Fin n → ℝ`!
  let tL_idx : Fin n_L → ℝ := fun i => if isSlow (emb i) = true then tSlow i else tFast i
  let tL : Fin n → ℝ := fun j => if hj : j ∈ inList_L then tL_idx ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0
  have htL_emb : ∀ i : Fin n_L, tL (emb i) = tL_idx i := fun i => by
    dsimp only [tL]; rw [dite_eq_left (hemb_mem i)]; congr 1
    exact (inList_L.orderIsoOfFin rfl).symm_apply_apply i
  have h15_band : ∀ n_sc : ℕ, 1 ≤ n_sc → n_sc ≤ n_band → 1 / (2000 * (n_band : ℝ)) ≤ 1 / (5 * (n_sc : ℝ)) := fun n_sc h1 h2 => by
    have h1r : (0 : ℝ) < (n_sc : ℝ) := by exact_mod_cast h1
    have h2r : (n_sc : ℝ) ≤ (n_band : ℝ) := by exact_mod_cast h2
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [h2r, hnb_pos])
  have hcell_eval := large_band_cell_eval hm_p_pos hp_pos hmp_p periodCols hper_disj hper_union (fun i => isSlow (emb i))
    slowList fastList (fun r => (hslow_spec r).1) (fun r => (hslow_spec r).2.1) (fun r => (hfast_spec r).1) (fun r => (hfast_spec r).2.1)
    tSlow tFast htS_unif htF_unif
  have htarget_interp := large_band_target_interp hq data inList_L R' j_p hL_card_p q_in jAct cAct hAct_p qTilde hqTilde_eq
  have hmemS : ∀ i : Fin n_L, isSlow (emb i) = true → i ∈ Finset.univ.biUnion fun r => (slowList r).toFinset :=
    fun i hs => by change i ∈ allSlow; rw [hallSlow_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  have hmemF : ∀ i : Fin n_L, isSlow (emb i) = false → i ∈ Finset.univ.biUnion fun r => (fastList r).toFinset :=
    fun i hf => by change i ∈ allFast; rw [hallFast_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  -- **FINAL ASSEMBLY** of all 8 properties of `large_band_list_realize`!
  refine ⟨tL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Grid membership
    intro j hj
    let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hj_eq : emb i = j := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
    rw [← hj_eq, htL_emb i]; dsimp only [tL_idx]
    by_cases hs : isSlow (emb i) = true
    · rw [ite_eq_left hs]; exact htS_grid i (hmemS i hs)
    · have hf : isSlow (emb i) = false := Bool.eq_false_iff.mpr hs
      rw [ite_eq_right hs]; exact htF_grid i (hmemF i hf)
  · -- (2) Endpoint margins
    intro j hj
    let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hj_eq : emb i = j := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
    rw [← hj_eq, htL_emb i]; dsimp only [tL_idx]
    by_cases hs : isSlow (emb i) = true
    · rw [ite_eq_left hs]; exact htS_end i (hmemS i hs)
    · have hf : isSlow (emb i) = false := Bool.eq_false_iff.mpr hs
      rw [ite_eq_right hs]; exact htF_end i (hmemF i hf)
  · -- (3) Mutual separation `≥ 1 / (2000 * n_band)`
    intro j₁ hj₁ j₂ hj₂ hne
    let i₁ := (inList_L.orderIsoOfFin rfl).symm ⟨j₁, hj₁⟩
    let i₂ := (inList_L.orderIsoOfFin rfl).symm ⟨j₂, hj₂⟩
    have h1_eq : emb i₁ = j₁ := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j₁, hj₁⟩) : Fin n) = j₁; rw [OrderIso.apply_symm_apply]
    have h2_eq : emb i₂ = j₂ := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j₂, hj₂⟩) : Fin n) = j₂; rw [OrderIso.apply_symm_apply]
    have hine : i₁ ≠ i₂ := fun h => hne (by rw [← h1_eq, ← h2_eq, h])
    rw [← h1_eq, ← h2_eq, htL_emb i₁, htL_emb i₂]; dsimp only [tL_idx]
    by_cases hs₁ : isSlow (emb i₁) = true <;> by_cases hs₂ : isSlow (emb i₂) = true
    · rw [ite_eq_left hs₁, ite_eq_left hs₂]
      exact (h15_band n_sc_slow (le_max_left 1 n_slow_L) hn_sc_slow_le).trans
        (htS_sep i₁ (hmemS i₁ hs₁) i₂ (hmemS i₂ hs₂) hine)
    · have hf₂ : isSlow (emb i₂) = false := Bool.eq_false_iff.mpr hs₂
      rw [ite_eq_left hs₁, ite_eq_right hs₂, abs_sub_comm]
      exact htF_avoid i₂ (hmemF i₂ hf₂) (tSlow i₁)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₁, hmemS i₁ hs₁, rfl⟩))
    · have hf₁ : isSlow (emb i₁) = false := Bool.eq_false_iff.mpr hs₁
      rw [ite_eq_right hs₁, ite_eq_left hs₂]
      exact htF_avoid i₁ (hmemF i₁ hf₁) (tSlow i₂)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₂, hmemS i₂ hs₂, rfl⟩))
    · have hf₁ : isSlow (emb i₁) = false := Bool.eq_false_iff.mpr hs₁
      have hf₂ : isSlow (emb i₂) = false := Bool.eq_false_iff.mpr hs₂
      rw [ite_eq_right hs₁, ite_eq_right hs₂]
      exact (h15_band n_band hband le_rfl).trans
        (htF_sep i₁ (hmemF i₁ hf₁) i₂ (hmemF i₂ hf₂) hine)
  · -- (4) Separation from `F_prev`
    intro j hj y hy
    let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hj_eq : emb i = j := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
    rw [← hj_eq, htL_emb i]; dsimp only [tL_idx]
    by_cases hs : isSlow (emb i) = true
    · rw [ite_eq_left hs]; exact htS_Fprev i (hmemS i hs) y hy
    · have hf : isSlow (emb i) = false := Bool.eq_false_iff.mpr hs
      rw [ite_eq_right hs]; exact htF_avoid i (hmemF i hf) y (Finset.mem_union_left _ hy)
  · -- (5) Sparsity of `inList_L.image tL`: `≤ 2 + 2 = 4` per `1 / (10 * n_band)` interval!
    intro u
    have hsub : inList_L.image tL ⊆ allSlow.image tSlow ∪ allFast.image tFast := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      let i := (inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩
      have hj_eq : emb i = j := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j, hj⟩) : Fin n) = j; rw [OrderIso.apply_symm_apply]
      rw [← hj_eq, htL_emb i]; dsimp only [tL_idx]
      by_cases hs : isSlow (emb i) = true
      · rw [ite_eq_left hs]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hmemS i hs, rfl⟩)
      · have hf : isSlow (emb i) = false := Bool.eq_false_iff.mpr hs
        rw [ite_eq_right hs]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hmemF i hf, rfl⟩)
    exact ((Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (by rw [Finset.filter_union]; exact Finset.card_union_le _ _)).trans
      (Nat.add_le_add (htS_sparse u) (htF_sparse u))
  · -- (6) Slow marks in ANY `[u, u + h_e]`: AT MOST `1` (≤ 10)!
    intro u
    suffices h1 : (inList_L.filter fun j => isSlow j = true ∧ u ≤ tL j ∧ tL j ≤ u + h_e).card ≤ 1 by
      exact_mod_cast (h1.trans (by norm_num : 1 ≤ 10))
    by_contra hgt; push Not at hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
    rcases Finset.mem_filter.mp hj₁ with ⟨hj₁L, hs₁, h1a, h1b⟩
    rcases Finset.mem_filter.mp hj₂ with ⟨hj₂L, hs₂, h2a, h2b⟩
    have hn_slow_pos : 1 ≤ n_slow_L := Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨hj₁L, hs₁⟩⟩
    let i₁ := (inList_L.orderIsoOfFin rfl).symm ⟨j₁, hj₁L⟩
    let i₂ := (inList_L.orderIsoOfFin rfl).symm ⟨j₂, hj₂L⟩
    have h1_eq : emb i₁ = j₁ := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j₁, hj₁L⟩) : Fin n) = j₁; rw [OrderIso.apply_symm_apply]
    have h2_eq : emb i₂ = j₂ := by change ((inList_L.orderIsoOfFin rfl) ((inList_L.orderIsoOfFin rfl).symm ⟨j₂, hj₂L⟩) : Fin n) = j₂; rw [OrderIso.apply_symm_apply]
    have hsep := htS_sep i₁ (hmemS i₁ (h1_eq.symm ▸ hs₁))
      i₂ (hmemS i₂ (h2_eq.symm ▸ hs₂))
      (fun h => hne (by rw [← h1_eq, ← h2_eq, h]))
    rw [max_eq_right hn_slow_pos] at hsep
    have ht1 : tL j₁ = tSlow i₁ := by rw [← h1_eq, htL_emb i₁]; dsimp only [tL_idx]; rw [ite_eq_left (h1_eq.symm ▸ hs₁)]
    have ht2 : tL j₂ = tSlow i₂ := by rw [← h2_eq, htL_emb i₂]; dsimp only [tL_idx]; rw [ite_eq_left (h2_eq.symm ▸ hs₂)]
    have hdist : |tSlow i₁ - tSlow i₂| ≤ h_e := by rw [← ht1, ← ht2]; exact abs_le.mpr ⟨by linarith only [h1a, h2b], by linarith only [h1b, h2a]⟩
    have hns_pos : (0 : ℝ) < (n_slow_L : ℝ) := by exact_mod_cast hn_slow_pos
    have hlt_he : h_e < 1 / (5 * (n_slow_L : ℝ)) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) hns_pos)]
      have hM200 : 20 * (bandM q) ^ (-200 : ℝ) < 1 := by
        have hM20 : (20 : ℝ) < (bandM q) ^ (200 : ℝ) := by
          have hM2 : (2 : ℝ) ≤ bandM q := by
            unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
          calc (20 : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ (bandM q) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 5
            _ = (bandM q) ^ (5 : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (bandM q) ^ (200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
        rw [Real.rpow_neg hM_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hM_pos _), one_mul]; exact hM20
      have hmul := mul_le_mul_of_nonneg_left hslow_small (by norm_num : (0 : ℝ) ≤ 5)
      linarith only [hmul, hM200, show h_e * (5 * (n_slow_L : ℝ)) = 5 * ((n_slow_L : ℝ) * h_e) by ring]
    linarith only [hsep, hdist, hlt_he]
  · -- (7) All-time raw bounds (`E^0`, full `Z`, `a_aux`) via `large_band_list_raw_bounds`!
    intro x hx0 hx1
    exact large_band_list_raw_bounds hd hq hqd hs_lo hs_hi data inList_L R' j_p qTilde a_aux ha_aux isSlow periodCols hper_disj
      slowList fastList (fun r => (hslow_spec r).1) (fun r => (hslow_spec r).2.1) (fun r k row => ((hslow_spec r).2.2 k).2.2.2.2 row)
      (fun r => (hfast_spec r).1) (fun r => (hfast_spec r).2.1) (fun r k row => ((hfast_spec r).2.2 k).2.2.2.2 row)
      (fun k => ⟨(hcut_props k).2.2.2.2.1, (hcut_props k).2.2.2.2.2.1, (hcut_props k).2.2.2.2.2.2⟩)
      tL tL_idx htL_emb hcell_eval htarget_interp x hx0 hx1
  · -- (8) 4 `SinglePriorTerm`s + individual 1-norm `≤ 10` modulo `H_e` via `large_band_list_prior_terms`!
    intro x hx0 hx1
    exact large_band_list_prior_terms Ehat inList_L vHat j_a ν_node j_p hjp_ha qTilde isSlow periodCols hper_disj
      slowList fastList eSlow (fun r => (hslow_spec r).1) (fun r => (hslow_spec r).2.1)
      (fun r k => ⟨((hslow_spec r).2.2 k).1, ((hslow_spec r).2.2 k).2.1, ((hslow_spec r).2.2 k).2.2.1, ((hslow_spec r).2.2 k).2.2.2.1⟩)
      eFast (fun r => (hfast_spec r).1) (fun r => (hfast_spec r).2.1)
      (fun r k => ⟨((hfast_spec r).2.2 k).1, ((hfast_spec r).2.2 k).2.1, ((hfast_spec r).2.2 k).2.2.1, ((hfast_spec r).2.2 k).2.2.2.1⟩)
      eCut (fun k => ⟨(hcut_props k).1, (hcut_props k).2.1, (hcut_props k).2.2.1, (hcut_props k).2.2.2.1⟩)
      tL tL_idx htL_emb hcell_eval htarget_interp x hx0 hx1

/-- **Complete Large-Band Realization (`large_band_realize`, Section 10.3)**:
combines `large_band_list_realize` on lists `0` and `1` of a large band `β`, producing final marks
drawn from the deterministic finite grid `largeBandGrid n_band`, with `1 / (2000 * n_band)` mutual
and endpoint spacing, `≤ 20` slow marks on every `h_e`-interval, all-time raw bounds
(`E^0 ≤ q^{100}`, `Z ≤ T^{10}`, `a_aux r ≤ T^{10} r^{12}`), and a complete `LargeBandDecomp`
modulo `H_e` (≤ 8 `SinglePriorTerm`s + individual 1-norm `≤ 20`)! -/
theorem large_band_realize {d m_ext q n N_act : ℕ} (hd : 1 ≤ d) (hq : IsLargeBandDim q) (hqd : q ≤ d)
    (Ehat : ExtSpace d m_ext) {H_a H_e : Submodule ℝ (Fin m_ext → ℝ)} (hHeHa : H_e ≤ H_a)
    (hs_lo : bandB q ≤ Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e))
    (hs_hi : Module.finrank ℝ ↥(H_a ⊓ euclidOrthComp H_e) ≤ 2 * q)
    {X : Fin n → Fin q → ℝ} {colClass : Fin n → Fin 2}
    (data : TwoClassExtraction q n (bandEps q) (bandT q) (bandP q) X colClass)
    (D : BandDecomp data) (β : Fin D.numBands)
    (inList : Fin 2 → Finset (Fin n))
    (hdisj_L : Disjoint (inList 0) (inList 1))
    (hunion_L : inList 0 ∪ inList 1 = Finset.univ.filter fun j : Fin n => data.groupOf j ∈ (D.bands β).groups)
    (vHat : Fin n → Fin m_ext → ℝ)
    (hvHat_mem : ∀ j, data.groupOf j ∈ (D.bands β).groups → vHat j ∈ H_a)
    (hvHat_norm : ∀ j, data.groupOf j ∈ (D.bands β).groups → extStarNorm Ehat (vHat j) ≤ 2)
    (availBlk : Fin 2 → Finset (Fin data.k))
    (hvHat_mod_He : ∀ (ℓ : Fin 2) (c : Fin n → ℝ),
      (∀ j, j ∉ inList ℓ → c j = 0) →
      (∀ b ∈ availBlk ℓ, ∑ j ∈ inList ℓ, c j * data.Z b j = 0) →
      (∑ j ∈ inList ℓ, c j • vHat j) ∈ H_e)
    (R' : Fin 2 → Matrix (Fin n) (Fin data.k) ℝ)
    (hR'_diag : ∀ ℓ j b, data.groupOf j ≠ data.blockOf b → R' ℓ j b = 0)
    (hR'_supp : ∀ ℓ j b, j ∉ inList ℓ → R' ℓ j b = 0)
    (hR'_entry : ∀ ℓ j b, |R' ℓ j b| ≤ 8 * Real.sqrt (q : ℝ) * bandP q / (data.nPre (data.blockOf b) : ℝ))
    (hImpl : ∀ (ℓ : Fin 2) (u : Fin data.k → ℝ), (∀ b, b ∉ availBlk ℓ → u b = 0) →
      l2Norm (fun b : Fin data.k => (∑ j ∈ inList ℓ, data.Z b j * (∑ b' : Fin data.k, R' ℓ j b' * u b')) - u b) +
      l2Norm (fun c : Fin q => ∑ j ∈ inList ℓ, (data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)) * (∑ b' : Fin data.k, R' ℓ j b' * u b')) ≤
        (bandM q) ^ (-1100 : ℝ) * l2Norm u)
    (hR'_l1 : ∀ (ℓ : Fin 2) (g : Fin data.m) (u : Fin data.k → ℝ), (∀ b, data.blockOf b ≠ g → u b = 0) →
      ∑ j ∈ inList ℓ, |∑ b : Fin data.k, R' ℓ j b * u b| ≤ 2 * l2Norm u)
    (hL_grp_size : ∀ ℓ i, i ∈ (D.bands β).groups → ((inList ℓ).filter fun j => data.groupOf j = i).Nonempty →
      (data.nPre i : ℝ) / 8 ≤ (((inList ℓ).filter fun j => data.groupOf j = i).card : ℝ))
    (hL_np : ∀ ℓ, 1 ≤ largeBandPeriodExp q (D.bands β).winStart ℓ → ∀ j ∈ inList ℓ,
      (bandM q) ^ (100 : ℝ) ≤ (data.nPre (data.groupOf j) : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp q (D.bands β).winStart ℓ : ℤ)))
    (hL_card_p : ∀ ℓ, ((inList ℓ).card : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp q (D.bands β).winStart ℓ : ℤ)) ≤
      4 * (bandM q) ^ ((bandW q : ℝ) + 100))
    (q_in : ProfilePackage n ((bandD q) ^ (-100 : ℝ)))
    (hN_act : N_act ≤ 64 * q)
    (jAct : Fin 2 → Fin N_act → ℕ)
    (cAct : (ℓ : Fin 2) → (α : Fin N_act) → Fin (2 ^ jAct ℓ α) → Fin data.k → ℝ)
    (hcAct_bd : ∀ ℓ α r b, |cAct ℓ α r b| ≤ (bandT q) ^ (100 : ℝ))
    (hAct_p : ∀ ℓ α b, (∃ r, cAct ℓ α r b ≠ 0) →
      (largeBandPeriodExp q (D.bands β).winStart ℓ = 0 → jAct ℓ α = 0) ∧
      (1 ≤ largeBandPeriodExp q (D.bands β).winStart ℓ →
        (2 ^ jAct ℓ α : ℝ) * (2 : ℝ) ^ (-(largeBandPeriodExp q (D.bands β).winStart ℓ : ℤ)) ≤ (bandM q) ^ (-100 : ℝ)))
    (qTilde : Fin 2 → ProfilePackage n ((bandM q) ^ (-200 : ℝ)))
    (hqTilde_eq : ∀ (ℓ : Fin 2) (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (qTilde ℓ).eval j x = q_in.eval j x +
        ∑ α : Fin N_act, ∑ b : Fin data.k, R' ℓ j b * hatCtrlScalar (jAct ℓ α) (fun r => cAct ℓ α r b) x)
    (j_a : ℕ) (hja_eq : j_a = bandMeshExpH q (D.bands β).winStart)
    (ν_node : Fin (2 ^ j_a) → Fin d × Bool → ℝ) (hν_node : ∀ k, IsProbVec (ν_node k))
    (a_aux : ℕ+ → Fin n → ℝ) (ha_aux : ∀ r j, |a_aux r j| ≤ 1)
    (isSlow : Fin n → Bool) (hisSlow_grp : ∀ j₁ j₂, data.groupOf j₁ = data.groupOf j₂ → isSlow j₁ = isSlow j₂)
    (h_e : ℝ) (hhe_pos : 0 < h_e)
    (hslow_small : (((inList 0 ∪ inList 1).filter fun j => isSlow j = true).card : ℝ) * h_e ≤ 4 * (bandM q) ^ (-200 : ℝ)) :
    let bandCols : Finset (Fin n) := inList 0 ∪ inList 1
    let n_band : ℕ := bandCols.card
    let qBand : Fin n → ℝ → ℝ := fun j x => if j ∈ inList 0 then (qTilde 0).eval j x else (qTilde 1).eval j x
    let E0 : Fin q → Fin n → ℝ := fun c j => data.E c j / (2 * Real.sqrt (q : ℝ) * bandEps q)
    ∃ t : Fin n → ℝ,
      (∀ j ∈ bandCols, t j ∈ largeBandGrid n_band) ∧
      (∀ j ∈ bandCols, 1 / (2000 * (n_band : ℝ)) ≤ t j ∧ t j ≤ 1 - 1 / (2000 * (n_band : ℝ))) ∧
      (∀ j₁ ∈ bandCols, ∀ j₂ ∈ bandCols, j₁ ≠ j₂ → 1 / (2000 * (n_band : ℝ)) ≤ |t j₁ - t j₂|) ∧
      (∀ u : ℝ, ((bandCols.filter fun j => isSlow j = true ∧ u ≤ t j ∧ t j ≤ u + h_e).card : ℝ) ≤ 20) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        (∀ c : Fin q, |∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * E0 c j| ≤ (q : ℝ) ^ (100 : ℕ)) ∧
        l2Norm (fun b : Fin data.k => ∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) ≤ (bandT q) ^ (10 : ℝ) ∧
        (∀ r : ℕ+, |∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * a_aux r j| ≤ (bandT q) ^ (10 : ℝ) * (r.1 : ℝ) ^ 12)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        Nonempty (LargeBandDecomp Ehat H_a H_e q j_a ν_node bandCols vHat x
          (∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) • vHat j))) := by
  classical
  intro bandCols n_band qBand E0
  have hM_pos : 0 < bandM q := Real.rpow_pos_of_pos (by norm_num) _
  have hM_gt1 : 1 < bandM q := by
    unfold bandM; simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by have := bandL_ge_10_pow_100 hq; positivity : (0 : ℝ) < (bandL q : ℝ) ^ (8 : ℕ))
  have hband_pos : 1 ≤ n_band := by
    obtain ⟨g0, hg0⟩ := (D.bands β).groups_nonempty
    have hgc := data.grpCard_pos g0; rw [data.grpCard_eq g0] at hgc
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hgc
    exact Finset.card_pos.mpr ⟨j0, by dsimp only [bandCols]; rw [hunion_L]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj0).2 ▸ hg0⟩⟩
  have hL_grp : ∀ ℓ j, j ∈ inList ℓ → data.groupOf j ∈ (D.bands β).groups := fun ℓ j hj => by
    have hmem : j ∈ inList 0 ∪ inList 1 := by fin_cases ℓ; exact Finset.mem_union_left _ hj; exact Finset.mem_union_right _ hj
    rw [hunion_L] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hp_le_ha6 : ∀ ℓ : Fin 2, 1 ≤ j_a →
      (2 : ℝ) ^ (-(largeBandPeriodExp q (D.bands β).winStart ℓ : ℤ)) ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ (-(j_a : ℤ)) := fun ℓ hja1 => by
    have ha_gt : 1000 < (D.bands β).winStart := by
      rw [hja_eq] at hja1; unfold bandMeshExpH at hja1
      have hpos : 0 < ((D.bands β).winStart - 1000) * ((bandL q : ℤ) ^ 8) := by omega
      have hL8 : (0 : ℤ) < (bandL q : ℤ) ^ 8 := by have := bandL_ge_two_pow_30 hq; positivity
      nlinarith only [hpos, hL8]
    rw [hja_eq, ← bandMeshH_eq_dyadic, largeBandPeriod_eq_rpow q (D.bands β).winStart ℓ (fun _ => by omega)]
    have hHa_eq : bandMeshH q (D.bands β).winStart = (bandM q) ^ (1000 - (D.bands β).winStart : ℝ) := by
      unfold bandMeshH
      have h1000 : (1000 : ℝ) < ((D.bands β).winStart : ℝ) := by exact_mod_cast ha_gt
      exact min_eq_right ((Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [h1000])).trans_eq (Real.rpow_zero _))
    rw [hHa_eq]
    have hM6 : (6 : ℝ) ≤ (bandM q) ^ (900 : ℝ) := by
      have hM2 : (2 : ℝ) ≤ bandM q := by
        unfold bandM; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (100 : ℕ)).trans (by exact_mod_cast bandL_ge_10_pow_100 hq)) : (1 : ℝ) ≤ (bandL q : ℝ) ^ (8 : ℕ))
      calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (bandM q) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hM2 3
        _ = (bandM q) ^ (3 : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (bandM q) ^ (900 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by norm_num)
    have h900 : (bandM q) ^ (100 - (D.bands β).winStart : ℝ) ≤ (1 / 6 : ℝ) * (bandM q) ^ (1000 - (D.bands β).winStart : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hM6 (by positivity : 0 ≤ (bandM q) ^ (100 - (D.bands β).winStart : ℝ))
      have hadd : (bandM q) ^ (900 : ℝ) * (bandM q) ^ (100 - (D.bands β).winStart : ℝ) = (bandM q) ^ (1000 - (D.bands β).winStart : ℝ) := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      linarith only [hm, hadd]
    rcases fin2_cases ℓ with rfl | rfl
    · simp only [↓reduceIte]; exact (min_le_right _ _).trans h900
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (by linarith only [])).trans h900
  have hslow_sub : ∀ ℓ : Fin 2, (((inList ℓ).filter fun j => isSlow j = true).card : ℝ) * h_e ≤ 4 * (bandM q) ^ (-200 : ℝ) := fun ℓ => by
    have hsub : (inList ℓ).filter (fun j => isSlow j = true) ⊆ (inList 0 ∪ inList 1).filter (fun j => isSlow j = true) :=
      Finset.filter_subset_filter _ (by fin_cases ℓ; exact Finset.subset_union_left; exact Finset.subset_union_right)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hhe_pos.le).trans hslow_small
  -- Realize list `0` (avoiding `∅`), then list `1` (avoiding `(inList 0).image t0`)!
  obtain ⟨t0, ht0_grid, ht0_end, ht0_sep, _, ht0_sparse, ht0_slow, ht0_raw, ht0_dec⟩ :=
    large_band_list_realize hd hq hqd hband_pos Ehat hHeHa hs_lo hs_hi data D β (inList 0)
      (Finset.card_le_card Finset.subset_union_left) (hL_grp 0) vHat
      (fun j hj => hvHat_mem j (hL_grp 0 j hj)) (fun j hj => hvHat_norm j (hL_grp 0 j hj))
      (availBlk 0) (hvHat_mod_He 0) (R' 0) (hR'_diag 0) (hR'_supp 0) (hR'_entry 0) (hImpl 0) (hR'_l1 0)
      (largeBandPeriodExp q (D.bands β).winStart 0) (hL_grp_size 0) (hL_np 0) (hL_card_p 0) q_in hN_act
      (jAct 0) (cAct 0) (hcAct_bd 0) (hAct_p 0) (qTilde 0) (hqTilde_eq 0) j_a (hp_le_ha6 0) ν_node hν_node
      a_aux ha_aux isSlow hisSlow_grp h_e hhe_pos (hslow_sub 0) ∅ (fun _ => by simp)
  obtain ⟨t1, ht1_grid, ht1_end, ht1_sep, ht1_avoid0, _, ht1_slow, ht1_raw, ht1_dec⟩ :=
    large_band_list_realize hd hq hqd hband_pos Ehat hHeHa hs_lo hs_hi data D β (inList 1)
      (Finset.card_le_card Finset.subset_union_right) (hL_grp 1) vHat
      (fun j hj => hvHat_mem j (hL_grp 1 j hj)) (fun j hj => hvHat_norm j (hL_grp 1 j hj))
      (availBlk 1) (hvHat_mod_He 1) (R' 1) (hR'_diag 1) (hR'_supp 1) (hR'_entry 1) (hImpl 1) (hR'_l1 1)
      (largeBandPeriodExp q (D.bands β).winStart 1) (hL_grp_size 1) (hL_np 1) (hL_card_p 1) q_in hN_act
      (jAct 1) (cAct 1) (hcAct_bd 1) (hAct_p 1) (qTilde 1) (hqTilde_eq 1) j_a (hp_le_ha6 1) ν_node hν_node
      a_aux ha_aux isSlow hisSlow_grp h_e hhe_pos (hslow_sub 1) ((inList 0).image t0) ht0_sparse
  let t : Fin n → ℝ := fun j => if j ∈ inList 0 then t0 j else t1 j
  have ht_on0 : ∀ j ∈ inList 0, t j = t0 j := fun j hj => ite_eq_left hj
  have ht_on1 : ∀ j ∈ inList 1, t j = t1 j := fun j hj => ite_eq_right (Finset.disjoint_right.mp hdisj_L hj)
  have hqB_on0 : ∀ j ∈ inList 0, ∀ x, qBand j x = (qTilde 0).eval j x := fun j hj _ => ite_eq_left hj
  have hqB_on1 : ∀ j ∈ inList 1, ∀ x, qBand j x = (qTilde 1).eval j x := fun j hj _ => ite_eq_right (Finset.disjoint_right.mp hdisj_L hj)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rcases Finset.mem_union.mp hj with h0 | h1
    · rw [ht_on0 j h0]; exact ht0_grid j h0
    · rw [ht_on1 j h1]; exact ht1_grid j h1
  · intro j hj; rcases Finset.mem_union.mp hj with h0 | h1
    · rw [ht_on0 j h0]; exact ht0_end j h0
    · rw [ht_on1 j h1]; exact ht1_end j h1
  · intro j₁ hj₁ j₂ hj₂ hne
    rcases Finset.mem_union.mp hj₁ with h10 | h11 <;> rcases Finset.mem_union.mp hj₂ with h20 | h21
    · rw [ht_on0 j₁ h10, ht_on0 j₂ h20]; exact ht0_sep j₁ h10 j₂ h20 hne
    · rw [ht_on0 j₁ h10, ht_on1 j₂ h21, abs_sub_comm]; exact ht1_avoid0 j₂ h21 (t0 j₁) (Finset.mem_image.mpr ⟨j₁, h10, rfl⟩)
    · rw [ht_on1 j₁ h11, ht_on0 j₂ h20]; exact ht1_avoid0 j₁ h11 (t0 j₂) (Finset.mem_image.mpr ⟨j₂, h20, rfl⟩)
    · rw [ht_on1 j₁ h11, ht_on1 j₂ h21]; exact ht1_sep j₁ h11 j₂ h21 hne
  · intro u
    have hsplit : bandCols.filter (fun j => isSlow j = true ∧ u ≤ t j ∧ t j ≤ u + h_e) =
        ((inList 0).filter fun j => isSlow j = true ∧ u ≤ t0 j ∧ t0 j ≤ u + h_e) ∪
        ((inList 1).filter fun j => isSlow j = true ∧ u ≤ t1 j ∧ t1 j ≤ u + h_e) := by
      ext j; simp only [bandCols, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h0 | h1, hs, ha, hb⟩
        · left; rw [ht_on0 j h0] at ha hb; exact ⟨h0, hs, ha, hb⟩
        · right; rw [ht_on1 j h1] at ha hb; exact ⟨h1, hs, ha, hb⟩
      · rintro (⟨h0, hs, ha, hb⟩ | ⟨h1, hs, ha, hb⟩)
        · exact ⟨Or.inl h0, hs, by rwa [ht_on0 j h0], by rwa [ht_on0 j h0]⟩
        · exact ⟨Or.inr h1, hs, by rwa [ht_on1 j h1], by rwa [ht_on1 j h1]⟩
    rw [hsplit]
    have hcard : (((inList 0).filter fun j => isSlow j = true ∧ u ≤ t0 j ∧ t0 j ≤ u + h_e) ∪
        ((inList 1).filter fun j => isSlow j = true ∧ u ≤ t1 j ∧ t1 j ≤ u + h_e)).card ≤
        ((inList 0).filter fun j => isSlow j = true ∧ u ≤ t0 j ∧ t0 j ≤ u + h_e).card +
        ((inList 1).filter fun j => isSlow j = true ∧ u ≤ t1 j ∧ t1 j ≤ u + h_e).card := Finset.card_union_le _ _
    have hcast : (((((inList 0).filter fun j => isSlow j = true ∧ u ≤ t0 j ∧ t0 j ≤ u + h_e) ∪
        ((inList 1).filter fun j => isSlow j = true ∧ u ≤ t1 j ∧ t1 j ≤ u + h_e)).card : ℕ) : ℝ) ≤
        (((inList 0).filter fun j => isSlow j = true ∧ u ≤ t0 j ∧ t0 j ≤ u + h_e).card : ℝ) +
        (((inList 1).filter fun j => isSlow j = true ∧ u ≤ t1 j ∧ t1 j ≤ u + h_e).card : ℝ) := by exact_mod_cast hcard
    linarith only [hcast, ht0_slow u, ht1_slow u]
  · intro x hx0 hx1
    have hr0 := ht0_raw x hx0 hx1
    have hr1 := ht1_raw x hx0 hx1
    have hsum_split : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Fin n → E),
        ∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) • f j =
          (∑ j ∈ inList 0, ((if t0 j ≤ x then (1 : ℝ) else 0) - (qTilde 0).eval j x) • f j) +
          (∑ j ∈ inList 1, ((if t1 j ≤ x then (1 : ℝ) else 0) - (qTilde 1).eval j x) • f j) := fun f => by
      dsimp only [bandCols]; rw [Finset.sum_union hdisj_L]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by rw [ht_on0 j hj, hqB_on0 j hj]
      · exact Finset.sum_congr rfl fun j hj => by rw [ht_on1 j hj, hqB_on1 j hj]
    refine ⟨fun c => ?_, ?_, fun r => ?_⟩
    · have h1 := hsum_split (E := ℝ) (E0 c); simp only [smul_eq_mul] at h1; rw [h1]
      exact (abs_add_le _ _).trans (by linarith only [hr0.1 c, hr1.1 c])
    · have htri : ∀ x y : Fin data.k → ℝ, l2Norm (x + y) ≤ l2Norm x + l2Norm y := fun x y => by
        have hsq : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
          have hexp : l2NormSq (x + y) = l2NormSq x + 2 * dotProd x y + l2NormSq y := by
            unfold l2NormSq dotProd; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
          nlinarith only [hexp, (abs_le.mp (abs_dotProd_le_l2 x y)).2, l2Norm_sq x, l2Norm_sq y]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)))
      have hvec : (fun b : Fin data.k => ∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) * data.Z b j) =
          (fun b => ∑ j ∈ inList 0, ((if t0 j ≤ x then (1 : ℝ) else 0) - (qTilde 0).eval j x) * data.Z b j) +
          (fun b => ∑ j ∈ inList 1, ((if t1 j ≤ x then (1 : ℝ) else 0) - (qTilde 1).eval j x) * data.Z b j) := by
        ext b; have h1 := hsum_split (E := ℝ) (data.Z b); simpa [smul_eq_mul] using h1
      rw [hvec]; exact (htri _ _).trans (by linarith only [hr0.2.1, hr1.2.1])
    · have h1 := hsum_split (E := ℝ) (a_aux r); simp only [smul_eq_mul] at h1; rw [h1]
      exact (abs_add_le _ _).trans (by linarith only [hr0.2.2 r, hr1.2.2 r])
  · intro x hx0 hx1
    obtain ⟨terms0, ind0, hind0_s, hind0_l1, hmod0⟩ := ht0_dec x hx0 hx1
    obtain ⟨terms1, ind1, hind1_s, hind1_l1, hmod1⟩ := ht1_dec x hx0 hx1
    let terms8 : Fin 8 → SinglePriorTerm Ehat H_a H_e 1 (4 * C_local * Real.sqrt (q : ℝ)) (4 * C_local) j_a ν_node x :=
      fun r => if h : r.1 < 4 then terms0 ⟨r.1, h⟩ else terms1 ⟨r.1 - 4, by have := r.2; omega⟩
    let indC : Fin n → ℝ := fun j => ind0 j + ind1 j
    refine ⟨⟨terms8, indC, fun j hj => by
        rw [Finset.mem_union] at hj; push Not at hj
        dsimp only [indC]; rw [hind0_s j hj.1, hind1_s j hj.2, add_zero], ?_, ?_⟩⟩
    · dsimp only [bandCols, indC]; rw [Finset.sum_union hdisj_L]
      have h0 : ∑ j ∈ inList 0, |ind0 j + ind1 j| = ∑ j ∈ inList 0, |ind0 j| :=
        Finset.sum_congr rfl fun j hj => by rw [hind1_s j (Finset.disjoint_left.mp hdisj_L hj), add_zero]
      have h1 : ∑ j ∈ inList 1, |ind0 j + ind1 j| = ∑ j ∈ inList 1, |ind1 j| :=
        Finset.sum_congr rfl fun j hj => by rw [hind0_s j (Finset.disjoint_right.mp hdisj_L hj), zero_add]
      rw [h0, h1]; linarith only [hind0_l1, hind1_l1]
    · have hsum_err : ∑ j ∈ bandCols, ((if t j ≤ x then (1 : ℝ) else 0) - qBand j x) • vHat j =
          (∑ j ∈ inList 0, ((if t0 j ≤ x then (1 : ℝ) else 0) - (qTilde 0).eval j x) • vHat j) +
          (∑ j ∈ inList 1, ((if t1 j ≤ x then (1 : ℝ) else 0) - (qTilde 1).eval j x) • vHat j) := by
        dsimp only [bandCols]; rw [Finset.sum_union hdisj_L]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by rw [ht_on0 j hj, hqB_on0 j hj]
        · exact Finset.sum_congr rfl fun j hj => by rw [ht_on1 j hj, hqB_on1 j hj]
      have hsum_terms : ∑ r : Fin 8, (terms8 r).vec = (∑ r : Fin 4, (terms0 r).vec) + ∑ r : Fin 4, (terms1 r).vec := by
        simp [Fin.sum_univ_eight, Fin.sum_univ_four, terms8]; abel
      have hsum_ind : ∑ j ∈ bandCols, indC j • vHat j = (∑ j ∈ inList 0, ind0 j • vHat j) + ∑ j ∈ inList 1, ind1 j • vHat j := by
        dsimp only [bandCols, indC]; rw [Finset.sum_union hdisj_L]
        congr 1
        · exact Finset.sum_congr rfl fun j hj => by rw [hind1_s j (Finset.disjoint_left.mp hdisj_L hj), add_zero]
        · exact Finset.sum_congr rfl fun j hj => by rw [hind0_s j (Finset.disjoint_right.mp hdisj_L hj), zero_add]
      rw [hsum_err, hsum_terms, hsum_ind]
      have hrew : ((∑ j ∈ inList 0, ((if t0 j ≤ x then (1 : ℝ) else 0) - (qTilde 0).eval j x) • vHat j) +
            (∑ j ∈ inList 1, ((if t1 j ≤ x then (1 : ℝ) else 0) - (qTilde 1).eval j x) • vHat j)) -
          (((∑ r : Fin 4, (terms0 r).vec) + ∑ r : Fin 4, (terms1 r).vec) +
            ((∑ j ∈ inList 0, ind0 j • vHat j) + ∑ j ∈ inList 1, ind1 j • vHat j)) =
          ((∑ j ∈ inList 0, ((if t0 j ≤ x then (1 : ℝ) else 0) - (qTilde 0).eval j x) • vHat j) -
            ((∑ r : Fin 4, (terms0 r).vec) + ∑ j ∈ inList 0, ind0 j • vHat j)) +
          ((∑ j ∈ inList 1, ((if t1 j ≤ x then (1 : ℝ) else 0) - (qTilde 1).eval j x) • vHat j) -
            ((∑ r : Fin 4, (terms1 r).vec) + ∑ j ∈ inList 1, ind1 j • vHat j)) := by abel
      rw [hrew]; exact H_e.add_mem hmod0 hmod1

end SharpSteinitz
