module

public import SharpSteinitz.JointGame
public import SharpSteinitz.DelayedStop
public import SharpSteinitz.Feedback

@[expose] public section

namespace SharpSteinitz

/-- A single ordered list of comparisons, allowing distinct price functions
and random stopping points. Each list has its own sample space. -/
structure Comparisons (d : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  T : ℕ
  m : ℕ
  F : FiniteFiltration Ω T
  μ : Fin (T + 1) → Ω → Fin d × Bool → ℝ
  mart : IsLawMartingale F μ
  Γ : Fin (T + 1) → Ω → PriceFunc d
  known : ∀ t, IsAdapted F t (Γ t)
  decreasing : ∀ t : Fin T, ∀ ω u, (∀ j, 1 ≤ u j) →
    (Γ t.succ ω).val u ≤ (Γ t.castSucc ω).val u
  start : Fin m → Fin (T + 1)
  mono : Monotone start
  stop : Fin m → Ω → Fin (T + 1)
  stopping : ∀ i, IsStoppingTime F (stop i)
  ordered : ∀ i ω, start i ≤ stop i ω
  overlap : ∀ ω j, (Finset.univ.filter fun i : Fin m =>
    i.val < j.val ∧ (start j).val < (stop i ω).val).card < 3

attribute [local instance] Comparisons.finite

namespace Comparisons

variable {d : ℕ}

/-- The delayed list needs no separately supplied stopping-time or coloring
certificate once the mark neighborhoods are known to be separated. -/
noncomputable def delayed {Ω : Type} [Fintype Ω] {m T : ℕ} {F : FiniteFiltration Ω T}
    (s : Delayed.Schedule F m) {μ : Fin (T + 1) → Ω → Fin d × Bool → ℝ}
    (hm : IsLawMartingale F μ) (Γ : Fin (T + 1) → Ω → PriceFunc d)
    (ha : ∀ t, IsAdapted F t (Γ t))
    (hdec : ∀ t : Fin T, ∀ ω u, (∀ j, 1 ≤ u j) →
      (Γ t.succ ω).val u ≤ (Γ t.castSucc ω).val u) : Comparisons d where
  Ω := Ω
  T := T
  m := m
  F := F
  μ := μ
  mart := hm
  Γ := Γ
  known := ha
  decreasing := hdec
  start := s.start
  mono := s.mono
  stop := s.stop
  stopping := s.stopping
  ordered := fun i ω => (s.le_test i).trans (s.at_stop i ω).1
  overlap := s.overlap

noncomputable def cost (a : Comparisons d) : ℝ :=
  ∑ i, ∑ ω, a.F.p ω *
    (((a.Γ (a.start i) ω).val (lawU (a.μ (a.start i) ω)) -
      (a.Γ (a.stop i ω) ω).val (lawU (a.μ (a.start i) ω))) +
      priceEntropy (a.μ (a.start i) ω) (a.μ (a.stop i ω) ω))

theorem cost_le (a : Comparisons d) : a.cost ≤ 3 * C_summation * (d : ℝ) := by
  have h := eq_summation_k_overlap_intervals (k := 3) a.mart a.Γ a.known a.decreasing
    a.start a.mono a.stop a.stopping a.ordered a.overlap
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Comparisons

/-- One primary list for the terminal terms. At each class use lists
for clipping, residuals, the two parities, stopped jumps and the summed
post-stop errors. -/
structure CostLists (d : ℕ) where
  primary : Comparisons d
  perClass : ℕ → Fin 6 → Comparisons d

namespace CostLists

variable {d : ℕ} (a : CostLists d) (t : SubdivTree)

noncomputable def terminal : ℝ := (d : ℝ) + t.leafRankSum + a.primary.cost

noncomputable def bandCost (l : ℕ) : ℝ :=
  C_prior_final ^ (1 + logStar (2 + 2 ^ (l + 1))) *
    ((classB l) ^ (-2 : ℤ) * (t.classSum l (fun _ _ r => (r : ℝ)) +
      t.classSum l (fun _ b _ => (b : ℝ)) + t.classSum l (fun _ _ _ => 1)) +
     classB l * ∑ j, (a.perClass l j).cost)

def factor : ℝ := 3 + 18 * C_summation

lemma factor_pos : 0 < factor := by norm_num [factor, C_summation]

theorem terminal_le (ht : t.Valid) (hr : t.rootRank = d) :
    a.terminal t ≤ factor * (d : ℝ) := by
  have hle : t.leafRankSum ≤ 2 * (d : ℝ) := by
    rw [← hr]
    refine (subdivTree_leafRankSum_le t ht).trans ?_
    cases t with
    | leaf r => simp only [SubdivTree.rootRank]; linarith [Nat.cast_nonneg (α := ℝ) r]
    | node q _ _ _ =>
      unfold SubdivTree.Valid at ht
      exact mul_le_mul_of_nonneg_right (treeGain_bounds ht.1).2 (Nat.cast_nonneg _)
  have hp := a.primary.cost_le
  unfold terminal factor
  unfold C_summation at hp ⊢
  linarith only [hle, hp, Nat.cast_nonneg (α := ℝ) d]

theorem bandCost_le (ht : t.Valid) (hr : t.rootRank = d) (l : ℕ) :
    a.bandCost t l ≤ factor * classAllowance d l := by
  obtain ⟨hn, hb, hrk⟩ := eq_classes l t ht
  rw [hr] at hn hb hrk
  let r := 9600 / ((1 + l : ℕ) : ℝ) ^ (256 : ℕ) +
           64 / ((1 + l : ℕ) : ℝ) ^ (4000 : ℕ) + 2 / (2 : ℝ) ^ l
  have hrank : t.classSum l (fun _ _ k => (k : ℝ)) +
      t.classSum l (fun _ b _ => (b : ℝ)) + t.classSum l (fun _ _ _ => 1) ≤
      factor * (r * (d : ℝ)) := by
    refine (add_le_add (add_le_add hrk hb) hn).trans ?_
    have hh : 1 ≤ factor := by norm_num [factor, C_summation]
    have hr0 : 0 ≤ r := by unfold r; positivity
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hr0 (Nat.cast_nonneg d)) hh)
    unfold r
    exact le_of_eq (by ring)
  have hprice : ∑ j, (a.perClass l j).cost ≤ factor * (d : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => (a.perClass l j).cost_le).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [factor, C_summation]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hb0 : 0 < classB l := by unfold classB; positivity
  have hprior : 0 < C_prior_final := by
    have := C_prior_base_pos
    have : 0 < C_prior_step := lt_of_lt_of_le zero_lt_one C_prior_step_ge_one
    unfold C_prior_final
    positivity
  unfold bandCost
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hrank (by positivity : 0 ≤ classB l ^ (-2 : ℤ)))
    (mul_le_mul_of_nonneg_left hprice hb0.le)) (by positivity)).trans_eq ?_
  unfold classAllowance r
  ring

/-- Sum the actual stopped price differences using only the subdivision
ranks. There is no charge for the number of levels of the tree. -/
theorem total_le (hd : 1 ≤ d) (ht : t.Valid) (hr : t.rootRank = d) (L : ℕ) :
    (a.terminal t + ∑ l ∈ Finset.range L, a.bandCost t l) / Real.sqrt (d : ℝ) ≤
      factor * (1 + C_class_total) * Real.sqrt (d : ℝ) := by
  have hsum := Finset.sum_le_sum (s := Finset.range L) fun l _ => a.bandCost_le t ht hr l
  rw [← Finset.mul_sum] at hsum
  have hclass : ∑ l ∈ Finset.range L, classAllowance d l ≤ C_class_total * (d : ℝ) :=
    eq_class_sum_total L d
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity), mul_assoc (factor * (1 + C_class_total)), Real.mul_self_sqrt hp.le]
  linarith only [a.terminal_le t ht hr, hsum.trans (mul_le_mul_of_nonneg_left hclass factor_pos.le)]

end CostLists

end SharpSteinitz
