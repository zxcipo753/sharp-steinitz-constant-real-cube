module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Core Specifications for "The Sharp Square-Root Steinitz Constant for the Real Cube"

Defines:
- The real unit cube `Cube d = [-1, 1]^d ⊆ ℝ^d`, tracking discrepancies `trackingVec` and
  `supTrackingErr`, prefix sums, permutation minima `steinitzMin`, and the Steinitz constant
  `steinitzConst d = S(ℓ_∞^d)`.
- Signed coordinate probability laws `IsProbVec`, `lawMean`, `lawUnsigned`, `lawU`, `lawNeg`.
- Scale notation `L_q = ⌈log_2(2q)⌉` and iterated binary logarithm `logStar`.
- Abstract vector-space sign-splitting identity (used both for Chobanyan transference and for the
  symmetric convex set ordering reduction in Section 4.6).
- B\'ar\'any's deleted-row Sylvester Hadamard lower bound (`thm_lower_bound`) and the deterministic
  reductions from Theorem 1 to Corollary 2 (`tracking_implies_steinitz_upper`,
  `steinitz_upper_implies_arbitrary_total`, `corollary_sharp_of_tracking`).
-/

namespace SharpSteinitz

open scoped BigOperators

theorem atLeastTwo_two : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
attribute [instance] atLeastTwo_two

theorem atLeastTwo_three : Nat.AtLeastTwo 3 := ⟨Nat.le_succ 2⟩
attribute [instance] atLeastTwo_three

theorem atLeastTwo_four : Nat.AtLeastTwo 4 := ⟨Nat.le_succ_of_le (Nat.le_succ 2)⟩
attribute [instance] atLeastTwo_four

theorem atLeastTwo_5 : Nat.AtLeastTwo 5 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))⟩
attribute [instance] atLeastTwo_5

theorem atLeastTwo_6 : Nat.AtLeastTwo 6 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))⟩
attribute [instance] atLeastTwo_6

theorem atLeastTwo_9 : Nat.AtLeastTwo 9 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 7))⟩
attribute [instance] atLeastTwo_9

theorem atLeastTwo_10 : Nat.AtLeastTwo 10 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 8))⟩
attribute [instance] atLeastTwo_10

theorem atLeastTwo_12 : Nat.AtLeastTwo 12 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 10))⟩
attribute [instance] atLeastTwo_12

theorem atLeastTwo_16 : Nat.AtLeastTwo 16 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 14))⟩
attribute [instance] atLeastTwo_16

theorem atLeastTwo_24 : Nat.AtLeastTwo 24 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 22))⟩
attribute [instance] atLeastTwo_24

theorem atLeastTwo_32 : Nat.AtLeastTwo 32 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 30))⟩
attribute [instance] atLeastTwo_32

theorem atLeastTwo_35 : Nat.AtLeastTwo 35 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 33))⟩
attribute [instance] atLeastTwo_35

theorem atLeastTwo_64 : Nat.AtLeastTwo 64 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 62))⟩
attribute [instance] atLeastTwo_64

theorem atLeastTwo_80 : Nat.AtLeastTwo 80 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 78))⟩
attribute [instance] atLeastTwo_80

theorem atLeastTwo_270 : Nat.AtLeastTwo 270 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 268))⟩
attribute [instance] atLeastTwo_270

theorem atLeastTwo_2000 : Nat.AtLeastTwo 2000 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1998))⟩
attribute [instance] atLeastTwo_2000

theorem atLeastTwo_20002 : Nat.AtLeastTwo 20002 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 20000))⟩
attribute [instance] atLeastTwo_20002

theorem atLeastTwo_30004 : Nat.AtLeastTwo 30004 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 30002))⟩
attribute [instance] atLeastTwo_30004

theorem atLeastTwo_100000 : Nat.AtLeastTwo 100000 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 99998))⟩
attribute [instance] atLeastTwo_100000

theorem atLeastTwo_150000 : Nat.AtLeastTwo 150000 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 149998))⟩
attribute [instance] atLeastTwo_150000

theorem atLeastTwo_2000000 : Nat.AtLeastTwo 2000000 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1999998))⟩
attribute [instance] atLeastTwo_2000000

theorem atLeastTwo_2500003 : Nat.AtLeastTwo 2500003 := ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2500001))⟩
attribute [instance] atLeastTwo_2500003

/-! ### Core Definitions -/

/-- The real unit cube `[-1, 1]^d ⊆ ℝ^d`. -/
def Cube (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∀ j : Fin d, v j ∈ Set.Icc (-1 : ℝ) 1}

/-- A real sign in `{-1, 1}`. -/
def IsSign (s : ℝ) : Prop := s = 1 ∨ s = -1

/-- The `ℓ_1` norm `‖x‖_1 = ∑_i |x_i|` on `ℝ^d`. -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, |x i|

/-- The standard Euclidean inner product `⟨x, y⟩ = ∑_i x_i y_i` on `ℝ^d`. -/
def dotProd {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm `|x|_2^2 = ∑_i x_i^2` on `ℝ^d`. -/
def l2NormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

/-- Euclidean norm `|x|_2 = √(∑_i x_i^2)` on `ℝ^d`. -/
noncomputable def l2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (l2NormSq x)

/-- The `k`-th prefix sum `∑_{j=0}^{k-1} v_j`. -/
def prefixSum {d n : ℕ} (v : Fin n → Fin d → ℝ) (k : ℕ) (hk : k ≤ n) : Fin d → ℝ :=
  ∑ j : Fin k, v (Fin.castLE hk j)

/-- The `k`-th prefix sum along a permutation `π` of `Fin n`. -/
def permPrefixSum {d n : ℕ} (v : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) : Fin d → ℝ :=
  ∑ j : Fin k, v (π (Fin.castLE hk j))

/-- The `k`-th signed prefix sum `∑_{j=0}^{k-1} ε_j v_j`. -/
def signedPrefixSum {d n : ℕ} (v : Fin n → Fin d → ℝ) (ε : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) : Fin d → ℝ :=
  ∑ j : Fin k, ε (Fin.castLE hk j) • v (Fin.castLE hk j)

/-- Maximum `ℓ_∞` norm over all `0 ≤ k ≤ n` prefixes of `v ∘ π`. -/
noncomputable def maxPermPrefixNorm {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => ‖permPrefixSum v π k.1 (Nat.le_of_lt_succ k.2)‖)

/-- Maximum `ℓ_∞` norm over all `0 ≤ k ≤ n` prefixes of `v`. -/
noncomputable def maxPrefixNorm {d n : ℕ} (v : Fin n → Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
    (fun k : Fin (n + 1) => ‖prefixSum v k.1 (Nat.le_of_lt_succ k.2)‖)

/-- Minimum over all permutations `π` of the maximum prefix `ℓ_∞` norm. -/
noncomputable def steinitzMin {d n : ℕ} (v : Fin n → Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨Equiv.refl _, Finset.mem_univ _⟩
    (fun π : Equiv.Perm (Fin n) => maxPermPrefixNorm v π)

/-- The Steinitz constant `S(ℓ_∞^d)` over all finite nonempty zero-sum families in `[-1, 1]^d`. -/
noncomputable def steinitzConst (d : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // 1 ≤ n},
    ⨆ v : {v : Fin n.1 → Fin d → ℝ // (∀ i, v i ∈ Cube d) ∧ ∑ i, v i = 0},
      steinitzMin v.1

/-- Tracking error vector `∑_{j=1}^n (1_{t_j ≤ s} - s) v_j` at time `s ∈ [0, 1]`. -/
noncomputable def trackingVec {d n : ℕ} (v : Fin n → Fin d → ℝ) (t : Fin n → ℝ) (s : ℝ) :
    Fin d → ℝ :=
  ∑ j : Fin n, ((if t j ≤ s then (1 : ℝ) else 0) - s) • v j

/-- Supremum tracking error `sup_{0 ≤ s ≤ 1} ‖∑_{j=1}^n (1_{t_j ≤ s} - s) v_j‖_∞`. -/
noncomputable def supTrackingErr {d n : ℕ} (v : Fin n → Fin d → ℝ) (t : Fin n → ℝ) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ) 1, ‖trackingVec v t s.1‖

/-- Probability vector predicate on a finite type `α`. -/
def IsProbVec {α : Type*} [Fintype α] (ρ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ ρ a) ∧ ∑ a : α, ρ a = 1

/-- Mean vector `m(ν)_j = ν(+e_j) - ν(-e_j)` of a law on signed coordinate vectors. -/
def lawMean {d : ℕ} (ν : Fin d × Bool → ℝ) : Fin d → ℝ :=
  fun j => ν (j, true) - ν (j, false)

/-- Unsigned coordinate probability `p_j = ν(+e_j) + ν(-e_j)`. -/
def lawUnsigned {d : ℕ} (ν : Fin d × Bool → ℝ) : Fin d → ℝ :=
  fun j => ν (j, true) + ν (j, false)

/-- Shifted coordinate weight `u_j = 2 + d p_j`. -/
def lawU {d : ℕ} (ν : Fin d × Bool → ℝ) : Fin d → ℝ :=
  fun j => 2 + (d : ℝ) * lawUnsigned ν j

/-- Sign reversal `ν̄(±e_j) = ν(∓e_j)`. -/
def lawNeg {d : ℕ} (ν : Fin d × Bool → ℝ) : Fin d × Bool → ℝ :=
  fun p => ν (p.1, !p.2)

/-- `L_q = ⌈log_2(2q)⌉`. -/
def L_q (q : ℕ) : ℕ := Nat.clog 2 (2 * q)

private lemma clog_two_lt_self {n : ℕ} (hn : 2 < n) : Nat.clog 2 n < n := by
  have hpow : n ≤ 2 ^ (n - 1) := by
    have haux : ∀ k : ℕ, 3 ≤ k → k ≤ 2 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m < 3
        · have hm2 : m = 2 := by omega
          subst hm2; norm_num
        · have h3 : 3 ≤ m := by omega
          have ihm := ih h3
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
    exact haux n hn
  have hle : Nat.clog 2 n ≤ n - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow
  omega

/-- Iterated binary logarithm `log* n`: number of `⌈log_2 ·⌉` steps to reach `≤ 2`. -/
def logStar (n : ℕ) : ℕ :=
  if h : n ≤ 2 then 0
  else 1 + logStar (Nat.clog 2 n)
termination_by n
decreasing_by exact clog_two_lt_self (Nat.lt_of_not_ge h)

lemma logStar_le_two {n : ℕ} (hn : n ≤ 2) : logStar n = 0 := by
  rw [logStar]; exact dite_eq_left hn

lemma logStar_gt_two {n : ℕ} (hn : 2 < n) : logStar n = 1 + logStar (Nat.clog 2 n) := by
  rw [logStar]; exact dite_eq_right (by omega)

/-! ### Basic Norm and Law Lemmas -/

lemma mem_cube_iff_norm_le_one {d : ℕ} {v : Fin d → ℝ} :
    v ∈ Cube d ↔ ‖v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
  simp only [Cube, Set.mem_ofPred_eq, Set.mem_Icc, Real.norm_eq_abs, abs_le]

lemma l2NormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {d : ℕ} (x : Fin d → ℝ) : (l2Norm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

lemma abs_dotProd_le_l2 {d : ℕ} (x y : Fin d → ℝ) :
    |dotProd x y| ≤ l2Norm x * l2Norm y := by
  have hcs : (dotProd x y) ^ 2 ≤ l2NormSq x * l2NormSq y := by
    unfold dotProd l2NormSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hnn : 0 ≤ l2Norm x * l2Norm y := mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)
  have hsq : |dotProd x y| ^ 2 ≤ (l2Norm x * l2Norm y) ^ 2 := by
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]
    exact hcs
  nlinarith [abs_nonneg (dotProd x y)]

lemma norm_prefixSum_le_maxPrefixNorm {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (k : ℕ) (hk : k ≤ n) :
    ‖prefixSum v k hk‖ ≤ maxPrefixNorm v := by
  unfold maxPrefixNorm
  exact Finset.le_sup' (fun j : Fin (n + 1) => ‖prefixSum v j.1 (Nat.le_of_lt_succ j.2)‖)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))

lemma maxPrefixNorm_le_iff {d n : ℕ} (v : Fin n → Fin d → ℝ) {B : ℝ} :
    maxPrefixNorm v ≤ B ↔ ∀ k : ℕ, (hk : k ≤ n) → ‖prefixSum v k hk‖ ≤ B := by
  constructor
  · intro h k hk; exact (norm_prefixSum_le_maxPrefixNorm v k hk).trans h
  · intro h; exact Finset.sup'_le _ _ fun k _ => h k.1 (Nat.le_of_lt_succ k.2)

lemma norm_permPrefixSum_le_maxPermPrefixNorm {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    ‖permPrefixSum v π k hk‖ ≤ maxPermPrefixNorm v π :=
  norm_prefixSum_le_maxPrefixNorm (v ∘ π) k hk

lemma maxPermPrefixNorm_le_iff {d n : ℕ} (v : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) {B : ℝ} :
    maxPermPrefixNorm v π ≤ B ↔ ∀ k : ℕ, (hk : k ≤ n) → ‖permPrefixSum v π k hk‖ ≤ B :=
  maxPrefixNorm_le_iff (v ∘ π)

lemma steinitzMin_le {d n : ℕ} (v : Fin n → Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    steinitzMin v ≤ maxPermPrefixNorm v π :=
  Finset.inf'_le _ (Finset.mem_univ π)

lemma exists_perm_eq_steinitzMin {d n : ℕ} (v : Fin n → Fin d → ℝ) :
    ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π = steinitzMin v := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    ⟨Equiv.refl _, Finset.mem_univ _⟩
    (fun π => maxPermPrefixNorm v π)
  exact ⟨π, hπ.symm⟩

lemma steinitzMin_le_iff {d n : ℕ} (v : Fin n → Fin d → ℝ) {B : ℝ} :
    steinitzMin v ≤ B ↔ ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π ≤ B := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_perm_eq_steinitzMin v
    exact ⟨π, hπ.le.trans h⟩
  · rintro ⟨π, hπ⟩
    exact (steinitzMin_le v π).trans hπ

lemma trackingVec_bounded {d n : ℕ} (v : Fin n → Fin d → ℝ) (t : Fin n → ℝ) :
    BddAbove (Set.range (fun s : Set.Icc (0 : ℝ) 1 => ‖trackingVec v t s.1‖)) := by
  refine ⟨∑ j : Fin n, ‖v j‖, ?_⟩
  rintro _ ⟨⟨s, hs0, hs1⟩, rfl⟩
  unfold trackingVec
  calc ‖∑ j : Fin n, ((if t j ≤ s then (1 : ℝ) else 0) - s) • v j‖
      ≤ ∑ j : Fin n, ‖((if t j ≤ s then (1 : ℝ) else 0) - s) • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖v j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |(if t j ≤ s then (1 : ℝ) else 0) - s| ≤ 1 := by
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        calc |(if t j ≤ s then (1 : ℝ) else 0) - s| * ‖v j‖
            ≤ 1 * ‖v j‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
          _ = ‖v j‖ := one_mul _

lemma supTrackingErr_le_iff {d n : ℕ} (v : Fin n → Fin d → ℝ) (t : Fin n → ℝ) {B : ℝ} :
    supTrackingErr v t ≤ B ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ B := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  constructor
  · intro h s hs
    exact (le_ciSup (trackingVec_bounded v t) ⟨s, hs⟩).trans h
  · intro h
    exact ciSup_le fun s => h s.1 s.2

lemma isProbVec_lawNeg {d : ℕ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    IsProbVec (lawNeg ν) := by
  refine ⟨fun p => hν.1 _, ?_⟩
  let e : Fin d × Bool ≃ Fin d × Bool :=
    { toFun := fun p => (p.1, !p.2)
      invFun := fun p => (p.1, !p.2)
      left_inv := fun ⟨j, b⟩ => by cases b <;> rfl
      right_inv := fun ⟨j, b⟩ => by cases b <;> rfl }
  simpa [lawNeg, e] using (Equiv.sum_comp e ν).trans hν.2

lemma lawMean_lawNeg {d : ℕ} (ν : Fin d × Bool → ℝ) :
    lawMean (lawNeg ν) = -lawMean ν := by
  ext j; simp [lawMean, lawNeg]

lemma sum_lawUnsigned {d : ℕ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    ∑ j : Fin d, lawUnsigned ν j = 1 := by
  have h := hν.2
  rw [Fintype.sum_prod_type] at h
  simpa [lawUnsigned, add_comm] using h

lemma sum_lawU {d : ℕ} {ν : Fin d × Bool → ℝ} (hν : IsProbVec ν) :
    ∑ j : Fin d, lawU ν j = 3 * (d : ℝ) := by
  unfold lawU
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_lawUnsigned hν]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ### Abstract Vector-Space Sign-Split Identity (Section 4.6 & Chobanyan) -/

/-- Abstract Chobanyan sign-split in any real vector space `E`: reading `+1` indices forward and
`-1` indices backward expresses every prefix sum as `0`, `(1/2)(P_m + S_m)`, or `-(1/2)(P_m - S_m)`
for some `m ≤ n`. -/
theorem sign_split_abstract {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin n → E) (hsum : ∑ i : Fin n, v i = 0)
    (ε : Fin n → ℝ) (hε : ∀ i, IsSign (ε i)) :
    ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
      (∑ j : Fin k, v (π (Fin.castLE hk j)) = 0) ∨
      (∃ (m : ℕ) (hm : m ≤ n),
        ∑ j : Fin k, v (π (Fin.castLE hk j)) =
          (1 / 2 : ℝ) • ((∑ i : Fin m, v (Fin.castLE hm i)) +
            (∑ i : Fin m, ε (Fin.castLE hm i) • v (Fin.castLE hm i)))) ∨
      (∃ (m : ℕ) (hm : m ≤ n),
        ∑ j : Fin k, v (π (Fin.castLE hk j)) =
          -((1 / 2 : ℝ) • ((∑ i : Fin m, v (Fin.castLE hm i)) -
            (∑ i : Fin m, ε (Fin.castLE hm i) • v (Fin.castLE hm i))))) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun i => ε i = 1)
  let M : Finset (Fin n) := Finset.univ.filter (fun i => ε i = -1)
  have hdisj : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro i hiP hiM
    simp only [P, M, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiM
    linarith
  have hunion : P ∪ M = Finset.univ := by
    ext i
    simp only [P, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hε i
  have hcard : P.card + M.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let eP : Fin P.card ↪o Fin n := P.orderEmbOfFin rfl
  let eM : Fin M.card ↪o Fin n := M.orderEmbOfFin rfl
  let f : Fin n → Fin n := fun j =>
    if h : j.1 < P.card then eP ⟨j.1, h⟩
    else eM ⟨n - 1 - j.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hEq
    dsimp only [f] at hEq
    split_ifs at hEq with h₁ h₂ h₂
    · exact Fin.ext (Fin.mk.inj (eP.injective hEq))
    · exfalso
      have hPmem : eP ⟨j₁.1, h₁⟩ ∈ P := Finset.orderEmbOfFin_mem P rfl _
      have hMmem : eM ⟨n - 1 - j₂.1, by omega⟩ ∈ M := Finset.orderEmbOfFin_mem M rfl _
      rw [hEq] at hPmem
      exact Finset.disjoint_left.mp hdisj hPmem hMmem
    · exfalso
      have hMmem : eM ⟨n - 1 - j₁.1, by omega⟩ ∈ M := Finset.orderEmbOfFin_mem M rfl _
      have hPmem : eP ⟨j₂.1, h₂⟩ ∈ P := Finset.orderEmbOfFin_mem P rfl _
      rw [hEq] at hMmem
      exact Finset.disjoint_left.mp hdisj hPmem hMmem
    · have hval : n - 1 - j₁.1 = n - 1 - j₂.1 := congrArg Fin.val (eM.injective hEq)
      ext; omega
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨π, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; left; simp
  by_cases hkn : k = n
  · subst hkn; left
    simpa using (Equiv.sum_comp π v).trans hsum
  by_cases hkP : k ≤ P.card
  · right; left
    let lastIdx : Fin n := eP ⟨k - 1, by omega⟩
    let m : ℕ := lastIdx.1 + 1
    have hm : m ≤ n := lastIdx.2
    refine ⟨m, hm, ?_⟩
    have hL :
        ∑ j : Fin k, v (π (Fin.castLE hk j)) =
          ∑ i ∈ (Finset.univ.filter (fun i : Fin m => ε (Fin.castLE hm i) = 1)),
            v (Fin.castLE hm i) := by
      refine Finset.sum_bij
        (fun (j : Fin k) _ => (⟨(eP ⟨j.1, by omega⟩).1, by
          have hle : eP ⟨j.1, by omega⟩ ≤ lastIdx := eP.monotone (by show j.1 ≤ k - 1; omega)
          exact Nat.lt_succ_of_le hle⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : eP ⟨j.1, by omega⟩ ∈ P := Finset.orderEmbOfFin_mem P rfl _
        simpa [P, Fin.castLE] using hmem
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext (Fin.mk.inj (eP.injective (Fin.ext (Fin.mk.inj hEq))))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiP : Fin.castLE hm i ∈ P := by simp [P, hi]
        have hrange : Fin.castLE hm i ∈ Set.range eP := by
          rw [Finset.range_orderEmbOfFin]; exact hiP
        rcases hrange with ⟨r, hr⟩
        have hr_lt : r.1 < k := by
          by_contra hge
          have hlt := eP.strictMono (show (⟨k - 1, by omega⟩ : Fin P.card) < r from by
            show k - 1 < r.1; omega)
          rw [hr] at hlt
          have : lastIdx.1 < i.1 := hlt
          have : i.1 < lastIdx.1 + 1 := i.2
          omega
        refine ⟨⟨r.1, hr_lt⟩, Finset.mem_univ _, ?_⟩
        ext; simpa using congrArg Fin.val hr
      · intro j _
        have hπj : π (Fin.castLE hk j) = eP ⟨j.1, by omega⟩ := by
          show f (Fin.castLE hk j) = _
          dsimp only [f]
          rw [dite_eq_left (by show j.1 < P.card; omega)]
          rfl
        rw [hπj]; rfl
    rw [hL, ← Finset.sum_add_distrib, Finset.smul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => ε (Fin.castLE hm i) = 1)]
    have hsecond :
        ∑ x ∈ Finset.univ.filter (fun i : Fin m => ¬ε (Fin.castLE hm i) = 1),
          (1 / 2 : ℝ) • (v (Fin.castLE hm x) + ε (Fin.castLE hm x) • v (Fin.castLE hm x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [(hε _).resolve_left hx]; simp
    rw [hsecond, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx, one_smul, ← two_smul ℝ, smul_smul]; norm_num
  · right; right
    let rem : ℕ := n - k
    have hrem_pos : 0 < rem := by omega
    have hrem_le : rem ≤ M.card := by omega
    let lastIdx : Fin n := eM ⟨rem - 1, by omega⟩
    let m : ℕ := lastIdx.1 + 1
    have hm : m ≤ n := lastIdx.2
    refine ⟨m, hm, ?_⟩
    have hcompl :
        ∑ j : Fin k, v (π (Fin.castLE hk j)) = -∑ r : Fin rem, v (π ⟨k + r.1, by omega⟩) := by
      have htot :
          (∑ j : Fin k, v (π (Fin.castLE hk j))) + ∑ r : Fin rem, v (π ⟨k + r.1, by omega⟩) =
            ∑ j : Fin n, v (π j) := by
        have hsplit :
            (∑ j : Fin k, v (π (Fin.castLE hk j))) + ∑ r : Fin rem, v (π ⟨k + r.1, by omega⟩) =
              ∑ j : Fin (k + rem), v (π ⟨j.1, by omega⟩) := by
          rw [Fin.sum_univ_add]; congr 1
        rw [hsplit]
        exact Equiv.sum_comp (finCongr (by omega : k + rem = n)) (fun j => v (π j))
      exact eq_neg_of_add_eq_zero_left (htot.trans ((Equiv.sum_comp π v).trans hsum))
    rw [hcompl]
    congr 1
    have hL :
        ∑ r : Fin rem, v (π ⟨k + r.1, by omega⟩) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => ε (Fin.castLE hm i) = -1),
            v (Fin.castLE hm i) := by
      refine Finset.sum_bij
        (fun (r : Fin rem) _ => (⟨(eM ⟨rem - 1 - r.1, by omega⟩).1, by
          have hle : eM ⟨rem - 1 - r.1, by omega⟩ ≤ lastIdx :=
            eM.monotone (by show rem - 1 - r.1 ≤ rem - 1; omega)
          exact Nat.lt_succ_of_le hle⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro r _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : eM ⟨rem - 1 - r.1, by omega⟩ ∈ M := Finset.orderEmbOfFin_mem M rfl _
        simpa [M, Fin.castLE] using hmem
      · intro r₁ _ r₂ _ hEq
        have hsub : rem - 1 - r₁.1 = rem - 1 - r₂.1 :=
          Fin.mk.inj (eM.injective (Fin.ext (Fin.mk.inj hEq)))
        ext; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiM : Fin.castLE hm i ∈ M := by simp [M, hi]
        have hrange : Fin.castLE hm i ∈ Set.range eM := by
          rw [Finset.range_orderEmbOfFin]; exact hiM
        rcases hrange with ⟨q, hq⟩
        have hq_lt : q.1 < rem := by
          by_contra hge
          have hlt := eM.strictMono (show (⟨rem - 1, by omega⟩ : Fin M.card) < q from by
            show rem - 1 < q.1; omega)
          rw [hq] at hlt
          have : lastIdx.1 < i.1 := hlt
          have : i.1 < lastIdx.1 + 1 := i.2
          omega
        refine ⟨⟨rem - 1 - q.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        have hidx : (⟨rem - 1 - (rem - 1 - q.1), by omega⟩ : Fin M.card) = q := by
          ext; dsimp only [rem]; omega
        simp only [hidx]
        simpa using congrArg Fin.val hq
      · intro r _
        have hπr : π ⟨k + r.1, by omega⟩ = eM ⟨rem - 1 - r.1, by omega⟩ := by
          show f ⟨k + r.1, by omega⟩ = _
          dsimp only [f]
          rw [dite_eq_right (by show ¬(k + r.1 < P.card); omega)]
          congr 1; ext; dsimp only [rem]; omega
        rw [hπr]; rfl
    rw [hL, ← Finset.sum_sub_distrib, Finset.smul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => ε (Fin.castLE hm i) = -1)]
    have hsecond :
        ∑ x ∈ Finset.univ.filter (fun i : Fin m => ¬ε (Fin.castLE hm i) = -1),
          (1 / 2 : ℝ) • (v (Fin.castLE hm x) - ε (Fin.castLE hm x) • v (Fin.castLE hm x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [(hε _).resolve_right hx]; simp
    rw [hsecond, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-! ### Sylvester Hadamard Lower Bound (Corollary 2 Lower Bound) -/

/-- Sylvester Hadamard matrix `H_{2^r}`. -/
def sylvester : (r : ℕ) → Fin (2 ^ r) → Fin (2 ^ r) → ℝ
  | 0 => fun _ _ => 1
  | r + 1 => fun i j =>
      let m := 2 ^ r
      if hi : i.1 < m then
        if hj : j.1 < m then sylvester r ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else sylvester r ⟨i.1, hi⟩
          ⟨j.1 - m, by have := lt_of_lt_of_eq j.2 (pow_succ 2 r); dsimp only [m]; omega⟩
      else
        if hj : j.1 < m then
          sylvester r
            ⟨i.1 - m, by have := lt_of_lt_of_eq i.2 (pow_succ 2 r); dsimp only [m]; omega⟩
            ⟨j.1, hj⟩
        else
          -sylvester r
            ⟨i.1 - m, by have := lt_of_lt_of_eq i.2 (pow_succ 2 r); dsimp only [m]; omega⟩
            ⟨j.1 - m, by have := lt_of_lt_of_eq j.2 (pow_succ 2 r); dsimp only [m]; omega⟩

lemma sylvester_isSign : ∀ (r : ℕ) (i j : Fin (2 ^ r)), IsSign (sylvester r i j)
  | 0, _, _ => Or.inl rfl
  | r + 1, i, j => by
    dsimp only [sylvester]
    split_ifs
    · exact sylvester_isSign r _ _
    · exact sylvester_isSign r _ _
    · exact sylvester_isSign r _ _
    · rcases sylvester_isSign r _ _ with h | h
      · right; linarith
      · left; linarith

lemma sylvester_symm : ∀ (r : ℕ) (i j : Fin (2 ^ r)), sylvester r i j = sylvester r j i
  | 0, _, _ => rfl
  | r + 1, i, j => by
    dsimp only [sylvester]
    split_ifs
    · exact sylvester_symm r _ _
    · exact sylvester_symm r _ _
    · exact sylvester_symm r _ _
    · congr 1; exact sylvester_symm r _ _

lemma sylvester_zero_row : ∀ (r : ℕ) (j : Fin (2 ^ r)),
    sylvester r ⟨0, by positivity⟩ j = 1
  | 0, _ => rfl
  | r + 1, j => by
    dsimp only [sylvester]
    have h0 : (0 : ℕ) < 2 ^ r := by positivity
    rw [dite_eq_left h0]
    split_ifs <;> exact sylvester_zero_row r _

private lemma sum_fin_pow_succ {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : Fin (2 ^ (r + 1)) → M) :
    ∑ i : Fin (2 ^ (r + 1)), f i =
      (∑ i : Fin (2 ^ r), f ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩) +
      (∑ i : Fin (2 ^ r), f ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩) := by
  have heq : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
  let e : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; exact Fin.ext (by simp [e])

lemma sylvester_orthog : ∀ (r : ℕ) (j₁ j₂ : Fin (2 ^ r)),
    ∑ i : Fin (2 ^ r), sylvester r i j₁ * sylvester r i j₂ =
      if j₁ = j₂ then (2 ^ r : ℝ) else 0
  | 0, j₁, j₂ => by
    have h1 : j₁ = j₂ := Fin.ext (by
      have h₁ := j₁.2; have h₂ := j₂.2; simp only [pow_zero] at h₁ h₂; omega)
    simp [sylvester, h1]
  | r + 1, j₁, j₂ => by
    rw [sum_fin_pow_succ]
    have hlt_add : ∀ i : Fin (2 ^ r), ¬ (i.1 + 2 ^ r < 2 ^ r) := fun i => by omega
    have hsub_add : ∀ i : Fin (2 ^ r), (⟨i.1 + 2 ^ r - 2 ^ r, by omega⟩ : Fin (2 ^ r)) = i :=
      fun i => Fin.ext (by dsimp only; omega)
    have hj₁_lt : j₁.1 < 2 ^ r * 2 := lt_of_lt_of_eq j₁.2 (pow_succ 2 r)
    have hj₂_lt : j₂.1 < 2 ^ r * 2 := lt_of_lt_of_eq j₂.2 (pow_succ 2 r)
    by_cases hj₁ : j₁.1 < 2 ^ r
    · by_cases hj₂ : j₂.1 < 2 ^ r
      · have htop :
            ∑ i : Fin (2 ^ r), sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1, hj₁⟩ * sylvester r i ⟨j₂.1, hj₂⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_left i.2, dite_eq_left hj₁, dite_eq_left i.2, dite_eq_left hj₂]
        have hbot :
            ∑ i : Fin (2 ^ r),
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1, hj₁⟩ * sylvester r i ⟨j₂.1, hj₂⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_right (hlt_add i), dite_eq_left hj₁,
              dite_eq_right (hlt_add i), dite_eq_left hj₂, hsub_add]
        rw [htop, hbot, sylvester_orthog r ⟨j₁.1, hj₁⟩ ⟨j₂.1, hj₂⟩]
        by_cases heq : j₁ = j₂
        · subst heq; simp [pow_succ]; ring
        · have hne : (⟨j₁.1, hj₁⟩ : Fin (2 ^ r)) ≠ ⟨j₂.1, hj₂⟩ := fun h => by
            have hv : (⟨j₁.1, hj₁⟩ : Fin (2 ^ r)).1 = (⟨j₂.1, hj₂⟩ : Fin (2 ^ r)).1 :=
              congrArg Fin.val h
            exact heq (Fin.ext hv)
          simp [heq, hne]
      · have htop :
            ∑ i : Fin (2 ^ r), sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1, hj₁⟩ *
              sylvester r i ⟨j₂.1 - 2 ^ r, by omega⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_left i.2, dite_eq_left hj₁, dite_eq_left i.2, dite_eq_right hj₂]
        have hbot :
            ∑ i : Fin (2 ^ r),
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            - ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1, hj₁⟩ *
              sylvester r i ⟨j₂.1 - 2 ^ r, by omega⟩ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [sylvester]
          rw [dite_eq_right (hlt_add i), dite_eq_left hj₁,
            dite_eq_right (hlt_add i), dite_eq_right hj₂, hsub_add]; ring
        have hne : j₁ ≠ j₂ := fun h => hj₂ (h ▸ hj₁)
        rw [htop, hbot, add_neg_cancel, ite_eq_right hne]
    · by_cases hj₂ : j₂.1 < 2 ^ r
      · have htop :
            ∑ i : Fin (2 ^ r), sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1 - 2 ^ r, by omega⟩ *
              sylvester r i ⟨j₂.1, hj₂⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_left i.2, dite_eq_right hj₁, dite_eq_left i.2, dite_eq_left hj₂]
        have hbot :
            ∑ i : Fin (2 ^ r),
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            - ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1 - 2 ^ r, by omega⟩ *
              sylvester r i ⟨j₂.1, hj₂⟩ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [sylvester]
          rw [dite_eq_right (hlt_add i), dite_eq_right hj₁,
            dite_eq_right (hlt_add i), dite_eq_left hj₂, hsub_add]; ring
        have hne : j₁ ≠ j₂ := fun h => hj₁ (h ▸ hj₂)
        rw [htop, hbot, add_neg_cancel, ite_eq_right hne]
      · have htop :
            ∑ i : Fin (2 ^ r), sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1 - 2 ^ r, by omega⟩ *
              sylvester r i ⟨j₂.1 - 2 ^ r, by omega⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_left i.2, dite_eq_right hj₁, dite_eq_left i.2, dite_eq_right hj₂]
        have hbot :
            ∑ i : Fin (2 ^ r),
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₁ *
              sylvester (r + 1) ⟨i.1 + 2 ^ r, by have := i.2; rw [pow_succ]; omega⟩ j₂ =
            ∑ i : Fin (2 ^ r), sylvester r i ⟨j₁.1 - 2 ^ r, by omega⟩ *
              sylvester r i ⟨j₂.1 - 2 ^ r, by omega⟩ :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [sylvester]
            rw [dite_eq_right (hlt_add i), dite_eq_right hj₁,
              dite_eq_right (hlt_add i), dite_eq_right hj₂, hsub_add]; ring
        rw [htop, hbot, sylvester_orthog r]
        by_cases heq : j₁ = j₂
        · subst heq; simp [pow_succ]; ring
        · have hne : (⟨j₁.1 - 2 ^ r, by omega⟩ : Fin (2 ^ r)) ≠ ⟨j₂.1 - 2 ^ r, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact heq (Fin.ext (by omega))
          simp [heq, hne]

lemma sylvester_row_sum_zero {r : ℕ} (i : Fin (2 ^ r)) (hi : i.1 ≠ 0) :
    ∑ j : Fin (2 ^ r), sylvester r i j = 0 := by
  have h1 := sylvester_orthog r i ⟨0, by positivity⟩
  have hne : i ≠ ⟨0, by positivity⟩ := fun h => hi (congrArg Fin.val h)
  rw [ite_eq_right hne] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sylvester_symm r j i, sylvester_symm r j ⟨0, by positivity⟩, sylvester_zero_row, mul_one]

/-- B\'ar\'any's deleted-row Sylvester Hadamard lower bound (Corollary 2 lower bound):
for every `d ≥ 1`, there is a zero-sum family in `[-1, 1]^d` whose every permutation reaches
prefix `ℓ_∞` norm at least `√(d + 1) / (2 √2)` (in fact `≥ m / (2 √(m - 1))` for `m = 2^⌊log_2(d+1)⌋`). -/
theorem thm_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (v : Fin n → Fin d → ℝ),
      (∀ i, v i ∈ Cube d) ∧
      (∑ i : Fin n, v i = 0) ∧
      ∀ π : Equiv.Perm (Fin n),
        Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ maxPermPrefixNorm v π := by
  let r : ℕ := Nat.log 2 (d + 1)
  let m : ℕ := 2 ^ r
  have hm_le : m ≤ d + 1 := Nat.pow_log_le_self 2 (by omega)
  have hm_gt : d + 1 < 2 * m := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 1)
    dsimp only [m, r]; rw [pow_succ] at this; omega
  have hr_ge1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hm1 : m = 1 := by simp [m, hr0]
    omega
  have hm_ge2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_ge1
    dsimp only [m]; omega
  -- Pad with zero rows for coordinates `c ≥ m - 1` (matches the manuscript verbatim!).
  let v : Fin m → Fin d → ℝ := fun j c =>
    if hc : c.1 + 1 < m then sylvester r ⟨c.1 + 1, hc⟩ j else 0
  refine ⟨m, by omega, v, ?_, ?_, fun π => ?_⟩
  · intro j c
    dsimp only [v]
    split_ifs with hc
    · rcases sylvester_isSign r ⟨c.1 + 1, hc⟩ j with h | h <;> simp [h]
    · simp
  · ext c
    simp only [Finset.sum_apply, Pi.zero_apply, v]
    split_ifs with hc
    · exact sylvester_row_sum_zero ⟨c.1 + 1, hc⟩ (by dsimp only; omega)
    · simp
  · let k : ℕ := m / 2
    have h2k : 2 * k = m := by
      have hpow : m = 2 * 2 ^ (r - 1) := by
        calc m = 2 ^ ((r - 1) + 1) := by dsimp only [m]; congr 1; omega
          _ = 2 * 2 ^ (r - 1) := by rw [pow_succ]; ring
      dsimp only [k]; omega
    have hk_le : k ≤ m := by omega
    let S : Fin d → ℝ := permPrefixSum v π k hk_le
    have hl2_sq :
        ∑ c : Fin (m - 1), (S ⟨c.1, by have := c.2; omega⟩) ^ 2 =
          (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      have hrow_all :
          ∑ i : Fin m, (∑ t : Fin k, sylvester r i (π (Fin.castLE hk_le t))) ^ 2 =
            (k : ℝ) * (m : ℝ) := by
        have hexp : ∀ i : Fin m,
            (∑ t : Fin k, sylvester r i (π (Fin.castLE hk_le t))) ^ 2 =
              ∑ t₁ : Fin k, ∑ t₂ : Fin k,
                sylvester r i (π (Fin.castLE hk_le t₁)) *
                  sylvester r i (π (Fin.castLE hk_le t₂)) := fun i => by
          rw [sq, Finset.sum_mul_sum]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hswap2 :
            ∑ t₁ : Fin k, ∑ i : Fin m, ∑ t₂ : Fin k,
              sylvester r i (π (Fin.castLE hk_le t₁)) *
                sylvester r i (π (Fin.castLE hk_le t₂)) =
            ∑ t₁ : Fin k, ∑ t₂ : Fin k, ∑ i : Fin m,
              sylvester r i (π (Fin.castLE hk_le t₁)) *
                sylvester r i (π (Fin.castLE hk_le t₂)) :=
          Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
        rw [hswap2]
        have horth : ∀ t₁ t₂ : Fin k,
            ∑ i : Fin m, sylvester r i (π (Fin.castLE hk_le t₁)) *
              sylvester r i (π (Fin.castLE hk_le t₂)) =
              if t₁ = t₂ then (m : ℝ) else 0 := by
          intro t₁ t₂
          rw [sylvester_orthog r]
          have hinj : (π (Fin.castLE hk_le t₁) = π (Fin.castLE hk_le t₂)) ↔ t₁ = t₂ := by
            constructor
            · intro h; exact Fin.castLE_injective hk_le (π.injective h)
            · intro h; rw [h]
          simp only [m, Nat.cast_pow, Nat.cast_ofNat]
          by_cases h : t₁ = t₂
          · rw [ite_eq_left h, ite_eq_left (hinj.mpr h)]
          · rw [ite_eq_right h, ite_eq_right (mt hinj.mp h)]
        simp_rw [horth]; simp
      have hrow0 : (∑ t : Fin k, sylvester r ⟨0, by positivity⟩ (π (Fin.castLE hk_le t))) ^ 2 =
          (k : ℝ) ^ 2 := by
        have h1 : ∀ t : Fin k, sylvester r ⟨0, by positivity⟩ (π (Fin.castLE hk_le t)) = 1 :=
          fun t => sylvester_zero_row r _
        simp_rw [h1]; simp
      have hsplit :
          ∑ i : Fin m, (∑ t : Fin k, sylvester r i (π (Fin.castLE hk_le t))) ^ 2 =
            (∑ t : Fin k, sylvester r ⟨0, by positivity⟩ (π (Fin.castLE hk_le t))) ^ 2 +
            ∑ c : Fin (m - 1),
              (∑ t : Fin k, sylvester r ⟨c.1 + 1, by omega⟩ (π (Fin.castLE hk_le t))) ^ 2 := by
        let eM : Fin (1 + (m - 1)) ≃ Fin m := finCongr (by omega)
        rw [← Equiv.sum_comp eM, Fin.sum_univ_add]
        congr 1
        · rw [Fin.sum_univ_one]; rfl
        · refine Finset.sum_congr rfl fun c _ => ?_
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          have : eM (Fin.natAdd 1 c) = ⟨c.1 + 1, by omega⟩ := Fin.ext (by simp [eM]; omega)
          rw [this]
      have hcoord_match :
          ∑ c : Fin (m - 1), (S ⟨c.1, by have := c.2; omega⟩) ^ 2 =
            ∑ c : Fin (m - 1),
              (∑ t : Fin k, sylvester r ⟨c.1 + 1, by omega⟩ (π (Fin.castLE hk_le t))) ^ 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [S, permPrefixSum]
        rw [Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [v]
        rw [dite_eq_left (show c.1 + 1 < m by omega)]
      rw [hcoord_match]; linarith
    have hupper : ∑ c : Fin (m - 1), (S ⟨c.1, by have := c.2; omega⟩) ^ 2 ≤
        ((m - 1 : ℕ) : ℝ) * ‖S‖ ^ 2 := by
      calc ∑ c : Fin (m - 1), (S ⟨c.1, by have := c.2; omega⟩) ^ 2
          ≤ ∑ _c : Fin (m - 1), ‖S‖ ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have h1 : |S ⟨c.1, by have := c.2; omega⟩| ≤ ‖S‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm S ⟨c.1, by have := c.2; omega⟩
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ((m - 1 : ℕ) : ℝ) * ‖S‖ ^ 2 := by simp
    have hnorm_ge : Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ ‖S‖ := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      have hk_r : (k : ℝ) = (m : ℝ) / 2 := by
        have : 2 * (k : ℝ) = (m : ℝ) := by exact_mod_cast h2k
        linarith
      have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hd1_lt : ((d + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_gt.le
      have hsq : (Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2)) ^ 2 ≤ ‖S‖ ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by norm_num)]
        have h1 : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - 1) * ‖S‖ ^ 2 := by
          rw [hl2_sq, hk_r] at hupper; rw [hm1_r] at hupper; linarith
        have h2 : ((m : ℝ) - 1) * ‖S‖ ^ 2 ≤ (m : ℝ) * ‖S‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h3 : (m : ℝ) / 4 ≤ ‖S‖ ^ 2 := by nlinarith
        have h4 : ((d + 1 : ℕ) : ℝ) / (2 ^ 2 * 2) ≤ (m : ℝ) / 4 := by linarith
        exact h4.trans h3
      have hnn : 0 ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) := by positivity
      nlinarith [norm_nonneg S]
    exact hnorm_ge.trans (norm_permPrefixSum_le_maxPermPrefixNorm v π k hk_le)

/-! ### Reductions from Theorem 1 (Tracking) to Corollary 2 (Steinitz & Arbitrary Totals) -/

/-- Sorting distinct times `t_j ∈ (0, 1)` turns a zero-sum tracking bound into a permutation prefix
bound with the exact same constant `B`. -/
theorem tracking_implies_perm_zero_sum {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hsum : ∑ j : Fin n, v j = 0) {t : Fin n → ℝ} (ht_inj : Function.Injective t)
    (ht_mem : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) {B : ℝ} (hB : 0 ≤ B)
    (htrack : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ B) :
    ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π ≤ B := by
  let π : Equiv.Perm (Fin n) := Tuple.sort t
  have hmono : Monotone (t ∘ π) := Tuple.monotone_sort t
  have hstrict : StrictMono (t ∘ π) :=
    hmono.strictMono_of_injective (ht_inj.comp π.injective)
  refine ⟨π, ?_⟩
  rw [maxPermPrefixNorm_le_iff]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [permPrefixSum, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact hB
  · let s : ℝ := t (π ⟨k - 1, by omega⟩)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      have h := ht_mem (π ⟨k - 1, by omega⟩)
      exact ⟨h.1.le, h.2.le⟩
    have htrack_eq : trackingVec v t s = permPrefixSum v π k hk := by
      unfold trackingVec permPrefixSum
      have hsub : ∑ j : Fin n, ((if t j ≤ s then (1 : ℝ) else 0) - s) • v j =
          ∑ j : Fin n, (if t j ≤ s then (1 : ℝ) else 0) • v j := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, smul_zero, sub_zero]
      rw [hsub, ← Equiv.sum_comp π (fun j => (if t j ≤ s then (1 : ℝ) else 0) • v j)]
      have hsplit :
          ∑ i : Fin n, (if t (π i) ≤ s then (1 : ℝ) else 0) • v (π i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), v (π i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < k)]
        have h1 :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
              (if t (π i) ≤ s then (1 : ℝ) else 0) • v (π i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), v (π i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hle : i ≤ ⟨k - 1, by omega⟩ := by
            show i.1 ≤ k - 1; omega
          have hts : t (π i) ≤ s := hmono hle
          simp [hts]
        have h2 :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.1 < k),
              (if t (π i) ≤ s then (1 : ℝ) else 0) • v (π i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hlt : (⟨k - 1, by omega⟩ : Fin n) < i := by
            show k - 1 < i.1; omega
          have hts : s < t (π i) := hstrict hlt
          simp [not_le.mpr hts]
        rw [h1, h2, add_zero]
      rw [hsplit]
      refine (Finset.sum_bij (fun (j : Fin k) _ => Fin.castLE hk j)
        (fun j _ => by simp [Fin.castLE])
        (fun j₁ _ j₂ _ h => Fin.castLE_injective hk h)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    rw [← htrack_eq]
    exact htrack s hs_mem

/-- Applying the zero-sum Steinitz bound to `(v_j - v̄) / 2` gives the arbitrary-total prefix bound
with factor `2`. -/
theorem perm_zero_sum_implies_arbitrary_total {d n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Fin d → ℝ) (hv : ∀ j, v j ∈ Cube d) {B : ℝ}
    (hzero : ∀ w : Fin n → Fin d → ℝ, (∀ j, w j ∈ Cube d) → (∑ j, w j = 0) →
      ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm w π ≤ B) :
    ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
      ‖permPrefixSum v π k hk - ((k : ℝ) / (n : ℝ)) • (∑ j : Fin n, v j)‖ ≤ 2 * B := by
  let vbar : Fin d → ℝ := ((1 : ℝ) / (n : ℝ)) • (∑ j : Fin n, v j)
  let w : Fin n → Fin d → ℝ := fun j => ((1 : ℝ) / 2) • (v j - vbar)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hvbar_cube : vbar ∈ Cube d := by
    rw [mem_cube_iff_norm_le_one]
    dsimp only [vbar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / (n : ℝ)) * ‖∑ j : Fin n, v j‖
        ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖v j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          exact mem_cube_iff_norm_le_one.mp (hv j)
      _ = 1 := by simp [ne_of_gt hn_pos]
  have hw_cube : ∀ j, w j ∈ Cube d := fun j => by
    rw [mem_cube_iff_norm_le_one]
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : ‖v j‖ ≤ 1 := mem_cube_iff_norm_le_one.mp (hv j)
    have h2 : ‖vbar‖ ≤ 1 := mem_cube_iff_norm_le_one.mp hvbar_cube
    calc (1 / 2 : ℝ) * ‖v j - vbar‖ ≤ (1 / 2 : ℝ) * (‖v j‖ + ‖vbar‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ 1 := by linarith
  have hw_sum : ∑ j : Fin n, w j = 0 := by
    dsimp only [w, vbar]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [hcancel, one_smul, sub_self, smul_zero]
  obtain ⟨π, hπ⟩ := hzero w hw_cube hw_sum
  refine ⟨π, fun k hk => ?_⟩
  have hrel : permPrefixSum v π k hk - ((k : ℝ) / (n : ℝ)) • (∑ j : Fin n, v j) =
      (2 : ℝ) • permPrefixSum w π k hk := by
    ext c
    simp only [permPrefixSum, w, vbar, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    have h1 : ∑ j : Fin k, 2 * (1 / 2 * (v (π (Fin.castLE hk j)) c -
        ∑ i : Fin n, 1 / (n : ℝ) * v i c)) =
        (∑ j : Fin k, v (π (Fin.castLE hk j)) c) -
        (k : ℝ) * ∑ i : Fin n, 1 / (n : ℝ) * v i c := by
      have hterm : ∀ j : Fin k, 2 * (1 / 2 * (v (π (Fin.castLE hk j)) c -
          ∑ i : Fin n, 1 / (n : ℝ) * v i c)) =
          v (π (Fin.castLE hk j)) c - ∑ i : Fin n, 1 / (n : ℝ) * v i c := fun _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrel, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((maxPermPrefixNorm_le_iff w π).mp hπ k hk) (by norm_num)

/-- Master deduction of Corollary 2 from Theorem 1. -/
theorem corollary_sharp_of_tracking {C : ℝ} (hC : 0 < C)
    (hthm : ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ), (∀ j, v j ∈ Cube d) →
      ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖trackingVec v t s‖ ≤ C * Real.sqrt (d : ℝ)) :
    (∀ d : ℕ, 1 ≤ d →
      (1 / (2 * Real.sqrt 2)) * Real.sqrt (d : ℝ) ≤ steinitzConst d ∧
      steinitzConst d ≤ C * Real.sqrt (d : ℝ)) ∧
    (∀ (d n : ℕ), 1 ≤ d → 1 ≤ n → ∀ (v : Fin n → Fin d → ℝ), (∀ j, v j ∈ Cube d) →
      ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
        ‖permPrefixSum v π k hk - ((k : ℝ) / (n : ℝ)) • (∑ j : Fin n, v j)‖ ≤
          2 * C * Real.sqrt (d : ℝ)) := by
  have hzero : ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (v : Fin n → Fin d → ℝ),
      (∀ j, v j ∈ Cube d) → (∑ j, v j = 0) →
      ∃ π : Equiv.Perm (Fin n), maxPermPrefixNorm v π ≤ C * Real.sqrt (d : ℝ) := by
    intro d hd n v hv hsum
    obtain ⟨t, ht_inj, ht_mem, htrack⟩ := hthm d hd n v hv
    exact tracking_implies_perm_zero_sum v hsum ht_inj ht_mem (by positivity) htrack
  constructor
  · intro d hd
    have hBddInner : ∀ m : {m : ℕ // 1 ≤ m},
        BddAbove (Set.range (fun w : {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} =>
          steinitzMin w.1)) := by
      intro m
      refine ⟨C * Real.sqrt (d : ℝ), ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [steinitzMin_le_iff]
      exact hzero d hd m.1 w.1 w.2.1 w.2.2
    have hBddOuter :
        BddAbove (Set.range (fun m : {m : ℕ // 1 ≤ m} =>
          ⨆ w : {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0},
            steinitzMin w.1)) := by
      refine ⟨C * Real.sqrt (d : ℝ), ?_⟩
      rintro _ ⟨m, rfl⟩
      have : Nonempty {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} :=
        ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
      refine ciSup_le fun w => ?_
      rw [steinitzMin_le_iff]
      exact hzero d hd m.1 w.1 w.2.1 w.2.2
    constructor
    · obtain ⟨n, hn, v, hv_cube, hsum, hlow⟩ := thm_lower_bound hd
      have hmin_ge : Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) ≤ steinitzMin v :=
        Finset.le_inf' _ _ fun π _ => hlow π
      have hle_const : steinitzMin v ≤ steinitzConst d := by
        unfold steinitzConst
        exact (le_ciSup (hBddInner ⟨n, hn⟩) ⟨v, hv_cube, hsum⟩).trans (le_ciSup hBddOuter ⟨n, hn⟩)
      have hrt : (1 / (2 * Real.sqrt 2)) * Real.sqrt (d : ℝ) ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) / (2 * Real.sqrt 2) := by
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by push_cast; linarith)) (by positivity)
      exact hrt.trans (hmin_ge.trans hle_const)
    · unfold steinitzConst
      have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
      refine ciSup_le fun m => ?_
      have : Nonempty {w : Fin m.1 → Fin d → ℝ // (∀ i, w i ∈ Cube d) ∧ ∑ i, w i = 0} :=
        ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
      refine ciSup_le fun w => ?_
      rw [steinitzMin_le_iff]
      exact hzero d hd m.1 w.1 w.2.1 w.2.2
  · intro d n hd hn v hv
    have h := perm_zero_sum_implies_arbitrary_total hn v hv (hzero d hd n)
    simpa [mul_assoc] using h

end SharpSteinitz
