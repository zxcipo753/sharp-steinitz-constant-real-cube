module

public import SharpSteinitz
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Explicit consequences for the real cube

Here we keep track of the choice of length, the scale of an input,
and the order of quantifiers when a list is restricted.
-/

namespace SharpSteinitz

/-- Theorem 1 with the supremum on the closed interval. -/
theorem tracking_supremum :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
      ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
        (⨆ s : Set.Icc (0 : ℝ) 1,
          ‖∑ j, ((if t j ≤ s.val then (1 : ℝ) else 0) - s.val) • v j‖) ≤
            C * Real.sqrt (d : ℝ) := by
  obtain ⟨C, hC, bound⟩ := thm_tracking
  refine ⟨C, hC, fun d hd n v hv => ?_⟩
  obtain ⟨t, hi, ht, he⟩ := bound d hd n v hv
  exact ⟨t, hi, ht, (supTrackingErr_le_iff v t).2 he⟩

/-- The supremum in which the empty list is also an admissible family. -/
noncomputable def allLengthsConstant (d : ℕ) : ℝ :=
  ⨆ n : ℕ, ⨆ v : {v : Fin n → Fin d → ℝ //
    (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ j, v j = 0}, steinitzMin v.1

/-- Including length zero in Corollary 2. The same constant controls both
the supremum of the minima and the arbitrary-total ordering. -/
theorem sharp_all_lengths :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      c * Real.sqrt (d : ℝ) ≤ allLengthsConstant d ∧
      allLengthsConstant d ≤ C * Real.sqrt (d : ℝ) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ v : Fin n → Fin d → ℝ,
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ π : Equiv.Perm (Fin n), ∀ k (hk : k ≤ n),
          ‖(∑ j : Fin k, v (π (Fin.castLE hk j))) - ((k : ℝ) / n) • (∑ j, v j)‖ ≤
            2 * C * Real.sqrt (d : ℝ) := by
  obtain ⟨C, hC, bound⟩ := thm_tracking
  refine ⟨1 / (2 * Real.sqrt 2), C, by positivity, hC, fun d hd => ?_⟩
  let Lists (n : ℕ) := {v : Fin n → Fin d → ℝ // (∀ i, v i ∈ Cube d) ∧ ∑ i, v i = 0}
  have lists_nonempty (n : ℕ) : Nonempty (Lists n) :=
    ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
  have upper (n : ℕ) (w : Lists n) : steinitzMin w.val ≤ C * Real.sqrt (d : ℝ) := by
    obtain ⟨t, hi, ht, he⟩ := bound d hd n w.val w.property.1
    exact (steinitzMin_le_iff w.val).2
      (tracking_implies_perm_zero_sum w.val w.property.2 hi ht (by positivity) he)
  let M (n : ℕ) := ⨆ w : Lists n, steinitzMin w.val
  have hM (n : ℕ) : M n ≤ C * Real.sqrt (d : ℝ) := ciSup_le (upper n)
  have bounded : BddAbove (Set.range M) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  refine ⟨?_, ciSup_le hM, fun n hn v hv => (corollary_sharp_of_tracking hC bound).2 d n hd hn v hv⟩
  obtain ⟨n, _, v, hv, hz, hlow⟩ := thm_lower_bound hd
  have inner : BddAbove (Set.range (fun w : Lists n => steinitzMin w.val)) :=
    ⟨C * Real.sqrt (d : ℝ), by rintro _ ⟨w, rfl⟩; exact upper n w⟩
  calc
    _ ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by push_cast; linarith)) (by positivity)
    _ ≤ steinitzMin v := Finset.le_inf' _ _ fun π _ => hlow π
    _ ≤ M n := le_ciSup inner ⟨v, hv, hz⟩
    _ ≤ allLengthsConstant d := le_ciSup bounded n

/-- The affine-on-the-strategy-set hypothesis of Lemma 3, expressed
by the value on each chord of that set. -/
theorem lem_game_affine {E Ω : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [Fintype Ω] [Nonempty Ω]
    {B : Set E} (hBne : B.Nonempty) (hBcomp : IsCompact B) (hBconv : Convex ℝ B)
    {p : Ω → E → ℝ} (hpcont : ∀ ω, ContinuousOn (p ω) B)
    (haff : ∀ ω, ∀ x ∈ B, ∀ y ∈ B, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      p ω (a • x + b • y) = a • p ω x + b • p ω y)
    (D : (Ω → ℝ) → Finset Ω) (hDne : ∀ ρ ∈ ProbSimplex Ω, (D ρ).Nonempty)
    {R : ℝ}
    (hcons : ∀ ρ ∈ ProbSimplex Ω,
      (∀ ω : Ω, 0 < ρ ω → ρ ∈ closure {σ ∈ ProbSimplex Ω | ω ∈ D σ}) →
      gameDual B p ρ ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ : Ω → ℝ) (x : E), ρ ∈ ProbSimplex Ω ∧ x ∈ B ∧
      ∀ ω ∈ D ρ, p ω x ≤ R + δ := by
  refine lem_game hBne hBcomp hBconv hpcont (fun ω => ⟨hBconv, ?_⟩) D hDne hcons hδ
  intro x hx y hy a b ha hb hab
  exact (haff ω x hx y hy a b ha hb hab).le

/-- The normalization of the primitive used in Lemma 4. -/
theorem price_normalization : pricePhi 1 = 0 ∧ pricePhi' 1 = 0 := by
  simp [pricePhi, pricePhi', priceG]

/-- The sign of each coefficient in the support condition follows by
applying the condition on the whole interval. -/
theorem support_constant_nonneg {m c : ℝ} (hm : 1 ≤ m) {γ : ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      |γ b - γ a| ≤ c * (b - a) * min 1 ((m * (b - a)) ^ (-3 / 4 : ℝ))) :
    0 ≤ c := by
  have h0 := (abs_nonneg _).trans (h 0 1 le_rfl zero_lt_one le_rfl)
  rw [sub_zero, mul_one, mul_one] at h0
  have hp : 0 < min 1 (m ^ (-3 / 4 : ℝ)) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans_le hm) _)
  exact nonneg_of_mul_nonneg_left h0 hp

/-- For the range of parameters in Lemma 8 the bound on consecutive
ratios implies strict growth, even if one of the ranks vanishes. -/
theorem extracted_sizes_increase {q n : ℕ} {ε T P : ℝ} {X : Fin n → Fin q → ℝ}
    (hP : 4 * (1 + Real.log (1 + (q : ℝ) / ε ^ 2)) ≤ P)
    (D : ExtractionResult q n ε T P X) (i : Fin D.m) (hi : i.val + 1 < D.m) :
    D.grpCard i < D.grpCard ⟨i.val + 1, hi⟩ := by
  let L := Real.log (1 + (q : ℝ) / ε ^ 2)
  have hL : 0 ≤ L := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  change 4 * (1 + L) ≤ P at hP
  have hP0 : 0 < P := by linarith
  have hr : 2 * L / P < 1 := (div_lt_one hP0).2 (by linarith)
  have hj : 0 < (D.grpCard ⟨i.val + 1, hi⟩ : ℝ) := by
    exact_mod_cast D.grpCard_pos ⟨i.val + 1, hi⟩
  exact_mod_cast (div_lt_one hj).1 ((D.grpCard_ratio i hi).trans_lt hr)

/-- Stop at two, taking real binary logarithms until then. -/
def reachesTwo : ℕ → ℝ → Prop
  | 0, x => x ≤ 2
  | k + 1, x => x ≤ 2 ∨ reachesTwo k (Real.logb 2 x)

def binaryTower : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ binaryTower k

lemma binaryTower_ge_two (k : ℕ) : 2 ≤ binaryTower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [binaryTower]
    exact (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) ih)

lemma reachesTwo_iff_tower (k : ℕ) (x : ℝ) : reachesTwo k x ↔ x ≤ (binaryTower k : ℝ) := by
  induction k generalizing x with
  | zero => simp [reachesTwo, binaryTower]
  | succ k ih =>
    rw [reachesTwo]
    by_cases hx : x ≤ 2
    · exact iff_of_true (Or.inl hx) (hx.trans (by exact_mod_cast binaryTower_ge_two (k + 1)))
    · have hx' : 0 < x := by linarith
      rw [or_iff_right hx, ih, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx',
        Real.rpow_natCast, binaryTower]
      push_cast
      rfl

/-- Proposition 9 uses exactly the stopping count for real logarithms.
Rounding upward in the recursion does not change any threshold. -/
theorem logStar_le_iff_reachesTwo (n k : ℕ) :
    logStar n ≤ k ↔ reachesTwo k (n : ℝ) := by
  rw [reachesTwo_iff_tower, Nat.cast_le]
  induction k generalizing n with
  | zero =>
    rw [binaryTower]
    by_cases h : n ≤ 2
    · rw [logStar_le_two h]; omega
    · rw [logStar_gt_two (by omega : 2 < n)]; omega
  | succ k ih =>
    by_cases h : n ≤ 2
    · exact iff_of_true (by rw [logStar_le_two h]; omega) (h.trans (binaryTower_ge_two _))
    · rw [logStar_gt_two (by omega : 2 < n), binaryTower,
        ← Nat.clog_le_iff_le_pow (by decide : 1 < 2), ← ih]
      omega

/-- The slopes in Lemma 6 are controlled even when infinitely many
profiles contribute. -/
theorem profile_slopes {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ+ → Fin n → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (g : ℕ+ → ℝ → ℝ) (hg0 : ∀ l, g l 0 = 0)
    (hg_sum : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|))
    (hg_prof : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      let N : ℝ := (n : ℝ) * (b - a)
      (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|) ≤
        (10 : ℝ) ^ (-6 : ℤ) * min N (N ^ (1 / 4 : ℝ))) :
    let q : Fin n → ℝ → ℝ := fun j x => x + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * g l x
    ∀ j a b, 0 ≤ a → a < b → b ≤ 1 →
      q j a < q j b ∧ (q j b - q j a) / (b - a) ∈
        Set.Icc (1 - (10 : ℝ) ^ (-6 : ℤ)) (1 + (10 : ℝ) ^ (-6 : ℤ)) := by
  intro q j a b ha hab hb
  have h : |q j b - q j a - (b - a)| ≤ (10 : ℝ) ^ (-6 : ℤ) * (b - a) :=
    (lem_assign_q_err hn z hz g hg0 hg_sum hg_prof).2 j a b ha hab hb
  obtain ⟨hl, hu⟩ := abs_le.mp h
  refine ⟨?_, (le_div_iff₀ (sub_pos.mpr hab)).2 ?_, (div_le_iff₀ (sub_pos.mpr hab)).2 ?_⟩
  · norm_num at hl
    linarith
  · linarith
  · linarith

/-- An arbitrary injection of indices preserves the same masks and scale
bounds. Its marks can be chosen afresh, including on the empty list. -/
theorem lem_support_sublist {n k : ℕ} (ι : Fin k ↪ Fin n)
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hv1 : ∀ j, v 1 j = 1) (hz : ∀ l j, |z l j| ≤ 1)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0) (hγ1 : ∀ l, γ l 1 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin n => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      |γ l b - γ l a| ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ))
    (F : Finset ℝ) :
    let q : Fin k → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l (ι j) * γ l x
    ∃ t : Fin k → ℝ, Function.Injective t ∧
      (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1 ∧ t j ∉ F) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin k, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p (ι j)| ≤
          30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 := by
  intro q
  by_cases hk : 1 ≤ k
  · have hs : ∀ l : ℕ+, max 1
        ((Finset.univ.filter (fun j : Fin k => z l (ι j) ≠ 0)).card : ℝ) ≤ m_l l := by
      intro l
      refine le_trans (max_le_max le_rfl ?_) (hm_ge l)
      apply Nat.cast_le.mpr
      exact Finset.card_le_card_of_injOn ι
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => ι.injective h)
    obtain ⟨t, hi, ht, he, _, hr⟩ :=
      lem_support hk (fun p j => v p (ι j)) (fun l j => z l (ι j))
        (fun p j => hv p (ι j)) (fun j => hv1 (ι j)) (fun l j => hz l (ι j))
        γ m_l c_l hγ0 hγ1 hs hc_nn hγ_bound hc_sum hc_le F
    refine ⟨t, hi, fun j => ⟨?_, (ht j).2⟩, hr⟩
    have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < (1 : ℝ) / (150000 * (k : ℝ)) := by positivity
    exact ⟨hpos.trans_le (he j).1, (he j).2.trans_lt (sub_lt_self _ hpos)⟩
  · have hk0 : k = 0 := by omega
    subst k
    refine ⟨fun _ => 0, fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_⟩
    intro x _ _ p
    rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 j), abs_zero]
    positivity

/-- An identically zero mask can be removed by setting its profile to zero. -/
theorem omit_zero_mask {n : ℕ} (z : ℕ+ → Fin n → ℝ) (γ : ℕ+ → ℝ → ℝ)
    (r : ℕ+) (hr : ∀ j, z r j = 0) (j : Fin n) (x : ℝ) :
    (∑' l : ℕ+, z l j * γ l x) = ∑' l : ℕ+, z l j * (if l = r then 0 else γ l x) := by
  refine tsum_congr fun l => ?_
  by_cases h : l = r
  · simp [h, hr]
  · rw [ite_eq_right h]

/-- Scaling the vector inputs in Proposition 5 leaves the auxiliary rows
unchanged. The scale multiplies the two bounds on a representative. -/
theorem prop_local_scaled {A : ℝ} (hA : 0 < A) {d m : ℕ} (hd : 1 ≤ d) (E : ExtSpace d m)
    {K H : Submodule ℝ (Fin m → ℝ)} (hKH : K ≤ H)
    {b : ℝ} (hb_lo : (d : ℝ) ^ (-1 / 32 : ℝ) ≤ b) (hb1 : b ≤ 1)
    {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    let s := Module.finrank ℝ ↥(H ⊓ euclidOrthComp K)
    -- (0) Single input (`eq:one`):
    (∀ {v : Fin m → ℝ}, v ∈ H → extStarNorm E v ≤ A →
      ∃ e : Fin m → ℝ,
        e ∈ H ∧ e - v ∈ K ∧
        extSeminorm E e ≤ A * C_local ∧
        ∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
          |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
            A * C_local * costIb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
    -- (1) & (2) Short-list rounding and ordering (`eq:local`):
    (∀ {N : ℕ} (_hN : 1 ≤ N),
      (s : ℝ) ≤ 2 * b ^ 6 * (d : ℝ) →
      (localEll N : ℝ) ≤ (2 + Real.logb 2 (2 * (d : ℝ))) ^ (270 : ℕ) →
      ∀ {v : Fin N → (Fin m → ℝ)}, (∀ i, v i ∈ H) → (∀ i, extStarNorm E (v i) ≤ A) →
      ∀ {a : ℕ → Fin N → ℝ}, (∀ p i, |a p i| ≤ 1) →
      (∀ (ξ : Fin N → ℝ), (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) →
        ∃ (x : Fin N → ℝ) (e : Fin m → ℝ),
          (∀ i, x i = 0 ∨ x i = 1) ∧
          e ∈ H ∧
          e - (∑ i : Fin N, (x i - ξ i) • v i) ∈ K ∧
          extSeminorm E e ≤ A * C_local * Real.sqrt (s : ℝ) ∧
          (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
            |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec e)| ≤
              A * C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
          (∀ p : ℕ, |∑ i : Fin N, (x i - ξ i) * a p i| ≤ C_local * ((p + 1 : ℝ)) ^ 2) ∧
          (s = 0 → e = 0)) ∧
      ((s = 0 ∨ (localEll N : ℝ) ≤ 2000 * (s : ℝ) ^ (1 / 12 : ℝ)) →
        ∃ (π : Equiv.Perm (Fin N)) (e : Fin (N + 1) → (Fin m → ℝ)),
          ∀ k : Fin (N + 1),
            e k ∈ H ∧
            e k - ((∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
              ((k.1 : ℝ) / (N : ℝ)) • ∑ i : Fin N, v i) ∈ K ∧
            extSeminorm E (e k) ≤ A * C_local * Real.sqrt (s : ℝ) ∧
            (∀ {μ : Fin d × Bool → ℝ}, IsProbVec μ →
              |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (e k))| ≤
                A * C_local * costCb E b H K ν μ / Real.sqrt (d : ℝ)) ∧
            (∀ p : ℕ,
              |(∑ j : Fin k.1, a p (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))) -
                ((k.1 : ℝ) / (N : ℝ)) * ∑ i : Fin N, a p i| ≤
                C_local * ((p + 1 : ℝ)) ^ 2 * Real.sqrt (localEll N : ℝ)) ∧
            (s = 0 → e k = 0))) := by
  intro s
  have scale_norm (w : Fin m → ℝ) (hw : extStarNorm E w ≤ A) :
      extStarNorm E (A⁻¹ • w) ≤ 1 := by
    rw [(extStarNorm_props E).2.1, abs_of_pos (inv_pos.mpr hA)]
    exact (inv_mul_le_iff₀ hA).2 (by rwa [mul_one])
  have cancel (w : Fin m → ℝ) : A • A⁻¹ • w = w := by
    rw [smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have scale_pair (w : Fin m → ℝ) (μ : Fin d × Bool → ℝ) (L : ℝ)
      (hw : |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec w)| ≤
        C_local * L / Real.sqrt (d : ℝ)) :
      |dotProduct (lawMean μ - lawMean ν) (E.V.mulVec (A • w))| ≤
        A * C_local * L / Real.sqrt (d : ℝ) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hA,
        mul_assoc A C_local L, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw hA.le
  obtain ⟨single, lists⟩ := prop_local hd E hKH hb_lo hb1 hν
  constructor
  · intro v hH hv
    obtain ⟨e, he, hK, hΛ, hμ⟩ := single (H.smul_mem A⁻¹ hH) (scale_norm v hv)
    refine ⟨A • e, H.smul_mem _ he, ?_, ?_, fun {μ} h => scale_pair e μ _ (hμ h)⟩
    · simpa only [smul_sub, cancel] using K.smul_mem A hK
    · rw [(extSeminorm_props E).2.2.2.1, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left hΛ hA.le
  intro N hN hs hℓ v hH hv a ha
  let w : Fin N → (Fin m → ℝ) := fun i => A⁻¹ • v i
  have hw (i : Fin N) : A • w i = v i := cancel (v i)
  have hcw (i : Fin N) (c : ℝ) : A • c • w i = c • v i := by
    rw [smul_comm A c, hw]
  obtain ⟨rounding, ordering⟩ := lists hN hs hℓ (v := w)
    (fun i => H.smul_mem _ (hH i)) (fun i => scale_norm _ (hv i)) ha
  constructor
  · intro ξ hξ
    obtain ⟨x, e, hx, he, hK, hΛ, hμ, hr, hz⟩ := rounding ξ hξ
    refine ⟨x, A • e, hx, H.smul_mem _ he, ?_, ?_,
      fun {μ} h => scale_pair e μ _ (hμ h), hr, fun h => by simp only [hz h, smul_zero]⟩
    · simpa only [smul_sub, Finset.smul_sum, hcw] using K.smul_mem A hK
    · rw [(extSeminorm_props E).2.2.2.1, abs_of_pos hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left hΛ hA.le
  · intro horder
    obtain ⟨π, e, hπ⟩ := ordering horder
    refine ⟨π, fun k => A • e k, fun k => ?_⟩
    obtain ⟨he, hK, hΛ, hμ, hr, hz⟩ := hπ k
    refine ⟨H.smul_mem _ he, ?_, ?_, fun {μ} h => scale_pair _ μ _ (hμ h),
      hr, fun h => by simp only [hz h, smul_zero]⟩
    · simpa only [smul_sub, Finset.smul_sum, hw, hcw] using K.smul_mem A hK
    · rw [(extSeminorm_props E).2.2.2.1, abs_of_pos hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left hΛ hA.le

end SharpSteinitz
