module

public import SharpSteinitz.CyclicIntervalsUpper
public import SharpSteinitz.BoxSubsets
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# SharpSteinitz.CyclicIntervalsLower

Unconditional Lean 4 formalization of:
- **Theorem 10, Part 2 (`SpecGate.cyclicIntervalsLower`, §15.2)**: simultaneous subset-sum lower
  bound for any prescribed cardinality set `L ⊆ {1, ..., n - 1}` with `|L| ≤ exp(γ d)`, plus the
  all-`0 < k < n` specialization when `n ≤ exp(γ d)`;
- **Theorem 10, Part 3 (`SpecGate.cyclicIntervalsExpLimit`, §15.2)**: exponential upper limit
  `n ≤ exp(C_η d)` for any single zero-sum family attaining lower constant `η > 0` at all sizes;
- **Remark after Theorem 10 (`SpecGate.fixedLengthSteinitzOrder`, §15)**: exact order
  `S_d(n) ≍ F_d(min{⌊n/2⌋, d})` for `n ≥ 2` and `S_d(1) = 0`.
-/

namespace SharpSteinitz

open scoped BigOperators

/-! ### Helper 1: Fourth-Moment One-Sided Rademacher Lower Tail (Paley–Zygmund) -/

/-- Exact second moment of a Rademacher sum on any finite type `ι`. -/
lemma rademacher_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) :
    (∑ s : ι → Bool, (∑ j : ι, signOfBool (s j) * y j) ^ 2) =
      (2 : ℝ) ^ (Fintype.card ι) * ∑ j : ι, (y j) ^ 2 := by
  have hsq : ∀ s : ι → Bool, (∑ j : ι, signOfBool (s j) * y j) ^ 2 =
      ∑ j₁ : ι, ∑ j₂ : ι, (signOfBool (s j₁) * signOfBool (s j₂)) * (y j₁ * y j₂) := fun s => by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∑ j₁ : ι, ∑ s : ι → Bool, ∑ j₂ : ι,
        (signOfBool (s j₁) * signOfBool (s j₂)) * (y j₁ * y j₂) =
      ∑ j₁ : ι, ∑ j₂ : ι, (∑ s : ι → Bool, signOfBool (s j₁) * signOfBool (s j₂)) * (y j₁ * y j₂) :=
    Finset.sum_congr rfl fun j₁ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₂ _ => (Finset.sum_mul ..).symm
  rw [hswap]
  have horth : ∀ j₁ j₂ : ι,
      (∑ s : ι → Bool, signOfBool (s j₁) * signOfBool (s j₂)) =
        if j₁ = j₂ then (2 : ℝ) ^ (Fintype.card ι) else 0 := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · subst h
      rw [ite_eq_left rfl]
      have h1 : ∀ s : ι → Bool, signOfBool (s j₁) * signOfBool (s j₁) = 1 := fun s => by
        rw [← sq, signOfBool_sq]
      simp_rw [h1]
      simp [Fintype.card_pi, Fintype.card_bool]
    · rw [ite_eq_right h]
      let flip : Equiv.Perm (ι → Bool) :=
        { toFun := fun s k => if k = j₁ then !(s k) else s k
          invFun := fun s k => if k = j₁ then !(s k) else s k
          left_inv := fun s => by ext k; dsimp only; split_ifs <;> simp
          right_inv := fun s => by ext k; dsimp only; split_ifs <;> simp }
      have hneg : ∑ s : ι → Bool, signOfBool (s j₁) * signOfBool (s j₂) =
          -(∑ s : ι → Bool, signOfBool (s j₁) * signOfBool (s j₂)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [flip]
        simp only [Equiv.coe_fn_mk, ite_true, ite_eq_right (Ne.symm h), signOfBool_not]
        ring
      linarith
  simp_rw [horth]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  have hinner : ∑ j₂ : ι, (if j₁ = j₂ then (2 : ℝ) ^ Fintype.card ι else 0) * (y j₁ * y j₂) =
      (2 : ℝ) ^ Fintype.card ι * (y j₁) ^ 2 := by
    have hrew : ∀ j₂ : ι, (if j₁ = j₂ then (2 : ℝ) ^ Fintype.card ι else 0) * (y j₁ * y j₂) =
        if j₂ = j₁ then (2 : ℝ) ^ Fintype.card ι * (y j₁) ^ 2 else 0 := fun j₂ => by
      by_cases h : j₂ = j₁
      · subst h; simp [sq]
      · simp [h, Ne.symm h]
    simp_rw [hrew]
    simp
  exact hinner

/-- Fourth-moment bound `E[X^4] ≤ 3 V^2` for a Rademacher sum on any finite type `ι`. -/
lemma rademacher_fourth_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) :
    (∑ s : ι → Bool, (∑ j : ι, signOfBool (s j) * y j) ^ 4) ≤
      3 * (2 : ℝ) ^ (Fintype.card ι) * (∑ j : ι, (y j) ^ 2) ^ 2 := by
  -- Induction on Fintype.card ι via Fin equivalence!
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hsum_eq : ∀ p : ℕ,
      (∑ s : ι → Bool, (∑ j : ι, signOfBool (s j) * y j) ^ p) =
      (∑ s : Fin n → Bool, (∑ j : Fin n, signOfBool (s j) * y (e j)) ^ p) := fun p => by
    let eFun : (Fin n → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
    rw [← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : eFun s (e j) = s j := by simp [eFun]
    rw [this]
  rw [hsum_eq 4, ← Equiv.sum_comp e (fun j => (y j) ^ 2)]
  -- Now prove by induction on n for a : Fin n → ℝ that
  -- ∑ s, (∑ j, ε_j a_j)^4 ≤ 3 * 2^n * (∑ j, a_j^2)^2
  suffices hfin : ∀ (m : ℕ) (a : Fin m → ℝ),
      (∑ s : Fin m → Bool, (∑ j : Fin m, signOfBool (s j) * a j) ^ 4) ≤
        3 * (2 : ℝ) ^ m * (∑ j : Fin m, (a j) ^ 2) ^ 2 by
    exact hfin n (fun j => y (e j))
  intro m
  induction m with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    let eSplit : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨b, g⟩ => by ext <;> simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type, Fintype.sum_bool]
    let a0 : ℝ := a 0
    let atail : Fin k → ℝ := fun j => a j.succ
    let S : (Fin k → Bool) → ℝ := fun g => ∑ j : Fin k, signOfBool (g j) * atail j
    have hsplit_t : ∀ g : Fin k → Bool,
        (∑ j : Fin (k + 1), signOfBool (eSplit (true, g) j) * a j) ^ 4 +
        (∑ j : Fin (k + 1), signOfBool (eSplit (false, g) j) * a j) ^ 4 =
          2 * a0 ^ 4 + 12 * a0 ^ 2 * (S g) ^ 2 + 2 * (S g) ^ 4 := fun g => by
      have h1 : ∑ j : Fin (k + 1), signOfBool (eSplit (true, g) j) * a j = a0 + S g := by
        rw [Fin.sum_univ_succ]; simp [eSplit, signOfBool, a0, S, atail]
      have h2 : ∑ j : Fin (k + 1), signOfBool (eSplit (false, g) j) * a j = -a0 + S g := by
        rw [Fin.sum_univ_succ]; simp [eSplit, signOfBool, a0, S, atail]
      rw [h1, h2]; ring
    rw [← Finset.sum_add_distrib]
    simp_rw [hsplit_t, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ _g : Fin k → Bool, a0 ^ 4 = (2 : ℝ) ^ k * a0 ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ∑ g : Fin k → Bool, (S g) ^ 2 = (2 : ℝ) ^ k * ∑ j : Fin k, (atail j) ^ 2 := by
      simpa [S, Fintype.card_fin] using rademacher_second_moment atail
    have h3 := ih atail
    have hV : ∑ j : Fin (k + 1), (a j) ^ 2 = a0 ^ 2 + ∑ j : Fin k, (atail j) ^ 2 := by
      rw [Fin.sum_univ_succ]
    rw [h1, h2, hV, pow_succ (2 : ℝ) k]
    have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith [sq_nonneg (a0 ^ 2), sq_nonneg (∑ j : Fin k, (atail j) ^ 2)]

/-- One-sided fourth-moment Paley–Zygmund bound: on any finite type `ι` and weights `y : ι → ℝ`,
at least `1 / 24` of all sign assignments `s : ι → Bool` achieve `∑ s_j y_j ≥ √(V / 2)`. -/
lemma rademacher_one_sided_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) :
    (2 : ℝ) ^ (Fintype.card ι) / 24 ≤
      ((Finset.univ.filter (fun s : ι → Bool =>
        Real.sqrt ((∑ j : ι, (y j) ^ 2) / 2) ≤ ∑ j : ι, signOfBool (s j) * y j)).card : ℝ) := by
  let V : ℝ := ∑ j : ι, (y j) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hV0 : V = 0
  · have hy0 : ∀ j : ι, y j = 0 := fun j => by
      have hle : (y j) ^ 2 ≤ V := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hsq0 : (y j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hall : Finset.univ.filter (fun s : ι → Bool =>
        Real.sqrt (V / 2) ≤ ∑ j : ι, signOfBool (s j) * y j) = Finset.univ := by
      ext s
      simp [hV0, hy0]
    rw [hall, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    linarith
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  let N : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hN_pos : 0 < N := by positivity
  let X : (ι → Bool) → ℝ := fun s => ∑ j : ι, signOfBool (s j) * y j
  let G := Finset.univ.filter (fun s : ι → Bool => V / 2 ≤ (X s) ^ 2)
  let B := Finset.univ.filter (fun s : ι → Bool => ¬ V / 2 ≤ (X s) ^ 2)
  have hsplit : ∑ s : ι → Bool, (X s) ^ 2 = (∑ s ∈ G, (X s) ^ 2) + (∑ s ∈ B, (X s) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hB_le : ∑ s ∈ B, (X s) ^ 2 ≤ N * (V / 2) := by
    calc ∑ s ∈ B, (X s) ^ 2
        ≤ ∑ _s ∈ B, (V / 2) := Finset.sum_le_sum fun s hs => by
          have := (Finset.mem_filter.mp hs).2; linarith
      _ = (B.card : ℝ) * (V / 2) := by simp
      _ ≤ N * (V / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : B.card ≤ Fintype.card (ι → Bool) := Finset.card_le_univ B
          have hcard : (Fintype.card (ι → Bool) : ℝ) = N := by
            simp [N, Fintype.card_pi, Fintype.card_bool]
          exact_mod_cast (by rw [← hcard]; exact_mod_cast hle : (B.card : ℝ) ≤ N)
  have hG_ge : N * (V / 2) ≤ ∑ s ∈ G, (X s) ^ 2 := by
    have hsec : ∑ s : ι → Bool, (X s) ^ 2 = N * V := rademacher_second_moment y
    linarith
  -- Cauchy-Schwarz on G: (∑_{s ∈ G} X^2)^2 ≤ G.card * ∑_{s ∈ G} X^4 ≤ G.card * 3 N V^2
  have hcs : (∑ s ∈ G, (X s) ^ 2) ^ 2 ≤ (G.card : ℝ) * ∑ s ∈ G, (X s) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun s => (X s) ^ 2)
    have hpow4 : ∀ s ∈ G, ((X s) ^ 2) ^ 2 = (X s) ^ 4 := fun _ _ => by ring
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl hpow4] at h
    exact h
  have h4th : ∑ s ∈ G, (X s) ^ 4 ≤ 3 * N * V ^ 2 := by
    calc ∑ s ∈ G, (X s) ^ 4
        ≤ ∑ s : ι → Bool, (X s) ^ 4 :=
          Finset.sum_le_univ_sum_of_nonneg fun s => by positivity
      _ ≤ 3 * N * V ^ 2 := rademacher_fourth_moment_le y
  have hG_card : N / 12 ≤ (G.card : ℝ) := by
    have hsq1 : (N * (V / 2)) ^ 2 ≤ (∑ s ∈ G, (X s) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hG_ge 2
    have hsq2 : (G.card : ℝ) * ∑ s ∈ G, (X s) ^ 4 ≤ (G.card : ℝ) * (3 * N * V ^ 2) :=
      mul_le_mul_of_nonneg_left h4th (Nat.cast_nonneg _)
    have hcomb : N ^ 2 * V ^ 2 / 4 ≤ (G.card : ℝ) * (3 * N * V ^ 2) := by nlinarith
    have hNV_pos : 0 < N * V ^ 2 := by positivity
    nlinarith
  -- Split G by sign symmetry (s ↦ !s) into Gpos and Gneg
  let Gpos := Finset.univ.filter (fun s : ι → Bool => Real.sqrt (V / 2) ≤ X s)
  let Gneg := Finset.univ.filter (fun s : ι → Bool => X s ≤ -Real.sqrt (V / 2))
  have hG_sub : G ⊆ Gpos ∪ Gneg := by
    intro s hs
    simp only [G, Gpos, Gneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have habs : Real.sqrt (V / 2) ≤ |X s| := by
      have hsq : (Real.sqrt (V / 2)) ^ 2 ≤ |X s| ^ 2 := by
        rw [Real.sq_sqrt (by positivity), sq_abs]; exact hs
      nlinarith [Real.sqrt_nonneg (V / 2), abs_nonneg (X s)]
    rcases le_abs.mp habs with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hsymm_card : Gneg.card = Gpos.card := by
    refine Finset.card_bij (fun s _ => fun j => !(s j))
      (fun s hs => by
        simp only [Gneg, Gpos, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hflip : X (fun j => !(s j)) = -X s := by
          dsimp only [X]; simp_rw [signOfBool_not, neg_mul, Finset.sum_neg_distrib]
        linarith)
      (fun s₁ _ s₂ _ h => by ext j; have := congrFun h j; simpa using this)
      (fun s hs => by
        refine ⟨fun j => !(s j), ?_, by ext j; simp⟩
        simp only [Gneg, Gpos, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hflip : X (fun j => !(s j)) = -X s := by
          dsimp only [X]; simp_rw [signOfBool_not, neg_mul, Finset.sum_neg_distrib]
        linarith)
  have h2Gpos : (G.card : ℝ) ≤ 2 * (Gpos.card : ℝ) := by
    have h1 := (Finset.card_le_card hG_sub).trans (Finset.card_union_le Gpos Gneg)
    rw [hsymm_card] at h1
    have h2 : G.card ≤ 2 * Gpos.card := by omega
    exact_mod_cast h2
  linarith

/-- Symmetry lower bound: at least half of all sign assignments give a nonnegative sum. -/
lemma rademacher_nonneg_half {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) :
    (2 : ℝ) ^ (Fintype.card ι) / 2 ≤
      ((Finset.univ.filter (fun s : ι → Bool => 0 ≤ ∑ j : ι, signOfBool (s j) * y j)).card : ℝ) := by
  let P := Finset.univ.filter (fun s : ι → Bool => 0 ≤ ∑ j : ι, signOfBool (s j) * y j)
  let N := Finset.univ.filter (fun s : ι → Bool => ∑ j : ι, signOfBool (s j) * y j ≤ 0)
  have hcov : Finset.univ ⊆ P ∪ N := by
    intro s _
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_total 0 _
  have hsymm : N.card = P.card := by
    refine Finset.card_bij (fun s _ => fun j => !(s j))
      (fun s hs => by
        simp only [N, P, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hflip : ∑ j : ι, signOfBool (!(s j)) * y j = -(∑ j : ι, signOfBool (s j) * y j) := by
          simp_rw [signOfBool_not, neg_mul, Finset.sum_neg_distrib]
        linarith)
      (fun s₁ _ s₂ _ h => by ext j; have := congrFun h j; simpa using this)
      (fun s hs => by
        refine ⟨fun j => !(s j), ?_, by ext j; simp⟩
        simp only [N, P, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hflip : ∑ j : ι, signOfBool (!(s j)) * y j = -(∑ j : ι, signOfBool (s j) * y j) := by
          simp_rw [signOfBool_not, neg_mul, Finset.sum_neg_distrib]
        linarith)
  have hcard : Fintype.card (ι → Bool) ≤ 2 * P.card := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le P N)
    rw [Finset.card_univ, hsymm] at h1
    omega
  have h2 : (2 : ℝ) ^ Fintype.card ι ≤ 2 * (P.card : ℝ) := by
    have hpow : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hpow] at hcard
    exact_mod_cast hcard
  linarith

/-! ### Helper 2: Stars-and-Bars Count Vector Bound & Elementary Inequalities -/

/-- Upper bound on the number of nonnegative integer count vectors `x : Fin m → ℕ` summing to `k`. -/
lemma card_count_vectors_le {m k : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ.filter (fun x : Fin m → Fin (k + 1) =>
        ∑ j : Fin m, (x j).1 = k)).card : ℝ) ≤ (Nat.choose (m + k - 1) k : ℝ) := by
  let S := Finset.univ.filter (fun x : Fin m → Fin (k + 1) => ∑ j : Fin m, (x j).1 = k)
  let barPos : (Fin m → Fin (k + 1)) → Fin (m - 1) → ℕ := fun x i =>
    (∑ j : Fin m, if j.1 ≤ i.1 then (x j).1 else 0) + i.1
  have hbar_strict : ∀ x, StrictMono (barPos x) := fun x a b hab => by
    dsimp only [barPos]
    have hle : ∑ j : Fin m, (if j.1 ≤ a.1 then (x j).1 else 0) ≤
        ∑ j : Fin m, (if j.1 ≤ b.1 then (x j).1 else 0) :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    have : a.1 < b.1 := hab
    omega
  have hbar_lt : ∀ x ∈ S, ∀ i : Fin (m - 1), barPos x i < m + k - 1 := fun x hx i => by
    have hsum : ∑ j : Fin m, (x j).1 = k := (Finset.mem_filter.mp hx).2
    have hle : ∑ j : Fin m, (if j.1 ≤ i.1 then (x j).1 else 0) ≤ ∑ j : Fin m, (x j).1 :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    dsimp only [barPos]
    omega
  let toSet : {x // x ∈ S} → Finset (Fin (m + k - 1)) := fun x =>
    Finset.univ.image (fun i : Fin (m - 1) => ⟨barPos x.1 i, hbar_lt x.1 x.2 i⟩)
  have htoSet_card : ∀ x : {x // x ∈ S}, (toSet x).card = m - 1 := fun x => by
    dsimp only [toSet]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact (hbar_strict x.1).injective (congrArg Fin.val h)
  have htoSet_inj : Function.Injective toSet := by
    intro x₁ x₂ heq
    have hpos_eq : ∀ i : Fin (m - 1), barPos x₁.1 i = barPos x₂.1 i := by
      let emb₁ : Fin (m - 1) ↪o Fin (m + k - 1) :=
        OrderEmbedding.ofStrictMono (fun i => ⟨barPos x₁.1 i, hbar_lt x₁.1 x₁.2 i⟩)
          (fun a b hab => hbar_strict x₁.1 hab)
      let emb₂ : Fin (m - 1) ↪o Fin (m + k - 1) :=
        OrderEmbedding.ofStrictMono (fun i => ⟨barPos x₂.1 i, hbar_lt x₂.1 x₂.2 i⟩)
          (fun a b hab => hbar_strict x₂.1 hab)
      have hfun_eq : (emb₁ : Fin (m - 1) → Fin (m + k - 1)) = (emb₂ : Fin (m - 1) → Fin (m + k - 1)) := by
        have h1 := Finset.orderEmbOfFin_unique (s := toSet x₁) (htoSet_card x₁)
          (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) emb₁.strictMono
        have h2 := Finset.orderEmbOfFin_unique (s := toSet x₁) (htoSet_card x₁)
          (fun i => by rw [heq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) emb₂.strictMono
        exact h1.trans h2.symm
      intro i
      exact congrArg Fin.val (congrFun hfun_eq i)
    have hpref_eq : ∀ r < m - 1,
        (∑ j : Fin m, if j.1 ≤ r then (x₁.1 j).1 else 0) =
        (∑ j : Fin m, if j.1 ≤ r then (x₂.1 j).1 else 0) := fun r hr => by
      have := hpos_eq ⟨r, hr⟩
      dsimp only [barPos] at this
      omega
    apply Subtype.ext
    ext j
    by_cases hj : j.1 < m - 1
    · by_cases hj0 : j.1 = 0
      · have h0 := hpref_eq 0 (by omega)
        have hsingle : ∀ (x : Fin m → Fin (k + 1)),
            (∑ l : Fin m, if l.1 ≤ 0 then (x l).1 else 0) = (x ⟨0, hm⟩).1 := fun x => by
          have hrew : ∀ l : Fin m, (if l.1 ≤ 0 then (x l).1 else 0) =
              if l = ⟨0, hm⟩ then (x ⟨0, hm⟩).1 else 0 := fun l => by
            by_cases hl : l = ⟨0, hm⟩
            · subst hl; simp
            · have : l.1 ≠ 0 := fun h0' => hl (Fin.ext h0')
              simp [hl, show ¬ l.1 ≤ 0 by omega]
          simp_rw [hrew]; simp
        rw [hsingle, hsingle] at h0
        have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
        rw [hj_eq]; exact h0
      · have hhi := hpref_eq j.1 hj
        have hlo := hpref_eq (j.1 - 1) (by omega)
        have hstep : ∀ (x : Fin m → Fin (k + 1)),
            (∑ l : Fin m, if l.1 ≤ j.1 then (x l).1 else 0) =
            (∑ l : Fin m, if l.1 ≤ j.1 - 1 then (x l).1 else 0) + (x j).1 := fun x => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun l : Fin m => if l.1 ≤ j.1 - 1 then (x l).1 else 0) (Finset.mem_univ j)]
          have hrest : ∑ l ∈ Finset.univ.erase j, (if l.1 ≤ j.1 then (x l).1 else 0) =
              ∑ l ∈ Finset.univ.erase j, (if l.1 ≤ j.1 - 1 then (x l).1 else 0) :=
            Finset.sum_congr rfl fun l hl => by
              have hne : l.1 ≠ j.1 := fun h => (Finset.ne_of_mem_erase hl) (Fin.ext h)
              by_cases hle : l.1 ≤ j.1 <;> simp [hle, show (l.1 ≤ j.1 - 1) ↔ l.1 ≤ j.1 by omega]
          rw [ite_eq_left le_rfl, ite_eq_right (by omega), zero_add, hrest, add_comm]
        rw [hstep, hstep] at hhi
        omega
    · -- Last index j.1 = m - 1: recovered from total sum k
      have hj_last : j.1 = m - 1 := by omega
      have htot1 : ∑ l : Fin m, (x₁.1 l).1 = k := (Finset.mem_filter.mp x₁.2).2
      have htot2 : ∑ l : Fin m, (x₂.1 l).1 = k := (Finset.mem_filter.mp x₂.2).2
      by_cases hm1 : m = 1
      · have hsingle : ∀ (x : Fin m → Fin (k + 1)), ∑ l : Fin m, (x l).1 = (x j).1 := fun x => by
          have huniv : (Finset.univ : Finset (Fin m)) = {j} := by
            ext l; simp [Fin.ext_iff]; omega
          rw [huniv, Finset.sum_singleton]
        rw [hsingle] at htot1 htot2; omega
      · have hlo := hpref_eq (m - 2) (by omega)
        have hstep : ∀ (x : Fin m → Fin (k + 1)),
            ∑ l : Fin m, (x l).1 =
            (∑ l : Fin m, if l.1 ≤ m - 2 then (x l).1 else 0) + (x j).1 := fun x => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun l : Fin m => if l.1 ≤ m - 2 then (x l).1 else 0) (Finset.mem_univ j)]
          have hrest : ∑ l ∈ Finset.univ.erase j, (x l).1 =
              ∑ l ∈ Finset.univ.erase j, (if l.1 ≤ m - 2 then (x l).1 else 0) :=
            Finset.sum_congr rfl fun l hl => by
              have hne : l.1 ≠ j.1 := fun h => (Finset.ne_of_mem_erase hl) (Fin.ext h)
              rw [ite_eq_left (by omega)]
          rw [ite_eq_right (by omega), zero_add, hrest, add_comm]
        rw [hstep] at htot1 htot2
        omega
  have hcard_le : S.card ≤ (Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + k - 1)))).card := by
    rw [← Finset.card_attach]
    exact Finset.card_le_card_of_injOn toSet
      (fun x _ => Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htoSet_card x⟩))
      (fun a _ b _ h => htoSet_inj h)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le
  have hsymm : Nat.choose (m + k - 1) (m - 1) = Nat.choose (m + k - 1) k := by
    have hsub : m + k - 1 - (m - 1) = k := by omega
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m + k - 1), hsub]
  rw [hsymm] at hcard_le
  exact_mod_cast hcard_le

/-- Elementary upper bound `choose (m + k - 1) k ≤ (2 e d / k)^k` when `1 ≤ k ≤ m ≤ d`. -/
lemma choose_le_two_exp_pow {d m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmd : m ≤ d) :
    (Nat.choose (m + k - 1) k : ℝ) ≤ (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k := by
  have hdesc : (Nat.choose (m + k - 1) k : ℝ) * (k.factorial : ℝ) ≤ ((m + k - 1 : ℕ) : ℝ) ^ k := by
    have hnat : Nat.choose (m + k - 1) k * k.factorial ≤ (m + k - 1) ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (m + k - 1) k
    exact_mod_cast hnat
  have hk_pow_le_exp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
    have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans hsum
  have hmk_le : ((m + k - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show m + k - 1 ≤ 2 * d by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  calc (Nat.choose (m + k - 1) k : ℝ)
      ≤ ((m + k - 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos]; exact hdesc
    _ ≤ (2 * (d : ℝ)) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hmk_le k) hfac_pos.le
    _ = (2 * (d : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]; field_simp
    _ ≤ (2 * (d : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_pow_le_exp (by positivity)
    _ = (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k := by
        have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [hexp, ← mul_pow]
        congr 1; ring

/-- Elementary threshold inequality: for `z ≥ 8192`, `log (2 e z) + 2 ≤ √z / 4`. -/
lemma log_two_exp_add_two_le_quarter_sqrt {z : ℝ} (hz : 8192 ≤ z) :
    Real.log (2 * Real.exp 1 * z) + 2 ≤ Real.sqrt z / 4 := by
  let w : ℝ := Real.sqrt z
  have hw90 : 90 ≤ w := by
    have hsq : (90 : ℝ) ^ 2 ≤ w ^ 2 := by
      dsimp only [w]; rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg z]
  have hw_pos : 0 < w := by linarith
  have hz_eq : z = w ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have h2e_le6 : 2 * Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  have hlog6 : Real.log 6 ≤ 2 := by
    have h6 : (6 : ℝ) ≤ (Real.exp 1) ^ 2 := by
      have he : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    calc Real.log 6 ≤ Real.log ((Real.exp 1) ^ 2) := Real.log_le_log (by norm_num) h6
      _ = 2 := by rw [Real.log_pow, Real.log_exp]; norm_num
  have hlog16 : Real.log 16 ≤ 3 := by
    have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 3 := by
      have he : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [sq_nonneg (Real.exp 1)]
    calc Real.log 16 ≤ Real.log ((Real.exp 1) ^ 3) := Real.log_le_log (by norm_num) h16
      _ = 3 := by rw [Real.log_pow, Real.log_exp]; norm_num
  have hlog_w : Real.log w ≤ 2 + w / 16 := by
    have hw_eq : w = 16 * (w / 16) := by ring
    conv_lhs => rw [hw_eq]
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w / 16 by positivity)
    linarith
  have hlog_all : Real.log (2 * Real.exp 1 * z) ≤ 2 + 2 * Real.log w := by
    calc Real.log (2 * Real.exp 1 * z)
        ≤ Real.log (6 * w ^ 2) := by
          rw [hz_eq]
          exact Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 6 + Real.log (w ^ 2) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 6 + 2 * Real.log w := by rw [Real.log_pow]; norm_num
      _ ≤ 2 + 2 * Real.log w := by linarith
  linarith

/-! ### Helper 3: Residue Pairing & Count-Selection Lemma for Large `k` -/

/-- Distance from a real number to the nearest integer is `≥ 1/48` iff `48 * min(r, n - r) ≥ n`
for rational `u * k / n`. -/
lemma dist_int_of_residue {u k n : ℕ} (hn : 1 ≤ n)
    (hres : n ≤ 48 * min ((u * k) % n) (n - (u * k) % n)) (x : ℤ) :
    (1 : ℝ) / 48 ≤ |(x : ℝ) - ((k : ℝ) / (n : ℝ)) * (u : ℝ)| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let q := (u * k) / n
  let r := (u * k) % n
  have hdiv : u * k = n * q + r := (Nat.div_add_mod (u * k) n).symm
  have hr_lt : r < n := Nat.mod_lt (u * k) hn
  have hdiff_eq : (x : ℝ) - ((k : ℝ) / (n : ℝ)) * (u : ℝ) =
      (((x - (q : ℤ)) * (n : ℤ) - (r : ℤ) : ℤ) : ℝ) / (n : ℝ) := by
    have hdivR : (u : ℝ) * (k : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    push_cast
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
  have hnum_ge : ((min r (n - r) : ℕ) : ℤ) ≤ |(x - (q : ℤ)) * (n : ℤ) - (r : ℤ)| := by
    rcases le_or_gt x (q : ℤ) with hle | hgt
    · have h1 : (x - (q : ℤ)) * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have h2 : (r : ℤ) ≤ |(x - (q : ℤ)) * (n : ℤ) - (r : ℤ)| := by
        rw [abs_of_nonpos (by omega)]; omega
      have h3 : ((min r (n - r) : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast min_le_left r (n - r)
      omega
    · have h1 : (n : ℤ) ≤ (x - (q : ℤ)) * (n : ℤ) := by nlinarith
      have h2 : ((n - r : ℕ) : ℤ) ≤ |(x - (q : ℤ)) * (n : ℤ) - (r : ℤ)| := by
        rw [abs_of_nonneg (by omega)]; omega
      have h3 : ((min r (n - r) : ℕ) : ℤ) ≤ ((n - r : ℕ) : ℤ) := by exact_mod_cast min_le_right r (n - r)
      omega
  have hresZ : (n : ℝ) ≤ 48 * ((min r (n - r) : ℕ) : ℝ) := by exact_mod_cast hres
  have hnumR : ((min r (n - r) : ℕ) : ℝ) ≤ |(((x - (q : ℤ)) * (n : ℤ) - (r : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hnum_ge
  linarith

/-- Paired residue counting lemma (§15.2, matching `verify.py:9633-9640`):
if `b ≥ 2`, `1 ≤ k`, `2 k ≤ n`, and `n ≤ 6 b k`, then at least `(b + 1) / 4` values
`u ∈ {0, ..., b}` satisfy `48 * min((u * k) % n, n - (u * k) % n) ≥ n`. -/
lemma paired_residue_quarter {n k b : ℕ} (hb2 : 2 ≤ b) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h6 : n ≤ 6 * b * k) :
    b + 1 ≤ 4 * (Finset.univ.filter (fun u : Fin (b + 1) =>
      n ≤ 48 * min ((u.1 * k) % n) (n - (u.1 * k) % n))).card := by
  have hn : 1 ≤ n := by omega
  let p : ℕ := (n + 24 * k - 1) / (24 * k)
  have hp_ge1 : 1 ≤ p := by
    dsimp only [p]
    exact Nat.div_pos (by omega) (by omega)
  have h24kp_ge : n ≤ 24 * k * p := by
    have hlt := Nat.lt_div_mul_add (a := n + 24 * k - 1) (b := 24 * k) (by omega)
    change n + 24 * k - 1 < p * (24 * k) + 24 * k at hlt
    have hcomm : 24 * k * p = p * (24 * k) := mul_comm _ _
    omega
  have h24kp_lt : 24 * k * p < n + 24 * k := by
    have hle := Nat.div_mul_le_self (n + 24 * k - 1) (24 * k)
    change p * (24 * k) ≤ n + 24 * k - 1 at hle
    have hcomm : 24 * k * p = p * (24 * k) := mul_comm _ _
    omega
  have h2p_le_b : 2 * p ≤ b := by
    by_cases hp1 : p = 1
    · omega
    · have hpm1 : 24 * k * (p - 1) < n := by
        have hstep : 24 * k * (p - 1) + 24 * k = 24 * k * p := by
          have : p - 1 + 1 = p := by omega
          calc 24 * k * (p - 1) + 24 * k = 24 * k * (p - 1 + 1) := by ring
            _ = 24 * k * p := by rw [this]
        omega
      have hmul_lt : (24 * k) * (4 * (p - 1)) < (24 * k) * b := by nlinarith
      have h4 : 4 * (p - 1) < b := Nat.lt_of_mul_lt_mul_left hmul_lt
      omega
  let good : ℕ → Prop := fun u => n ≤ 48 * min ((u * k) % n) (n - (u * k) % n)
  have hpair : ∀ u : ℕ, good u ∨ good (u + p) := by
    intro u
    by_contra hboth
    rw [not_or] at hboth
    rcases hboth with ⟨h1, h2⟩
    dsimp only [good] at h1 h2
    push Not at h1 h2
    let r1 := (u * k) % n
    let r2 := ((u + p) * k) % n
    have hpk_mod : (p * k) % n = (r2 + n - r1) % n := by
      have heq : (u + p) * k = u * k + p * k := by ring
      have h1' : (r1 + p * k) % n = r2 := by
        dsimp only [r1, r2]
        rw [Nat.mod_add_mod, ← heq]
      have h2' : ((r1 + p * k) + (n - r1)) % n = (r2 + (n - r1)) % n := by
        rw [Nat.add_mod (r1 + p * k), h1', Nat.add_mod_mod]
      have hr1_lt : r1 < n := Nat.mod_lt _ hn
      have hlhs : r1 + p * k + (n - r1) = n + p * k := by omega
      have hrhs : r2 + (n - r1) = r2 + n - r1 := by omega
      rw [hlhs, Nat.add_mod_left, hrhs] at h2'
      exact h2'
    -- Notice p * k < n (since 24 * p * k < n + 24 k ≤ 13 n < 24 n), so (p * k) % n = p * k
    have hpk_lt : p * k < n := by nlinarith
    have hpk_eq : p * k = (r2 + n - r1) % n := by
      rw [← Nat.mod_eq_of_lt hpk_lt, hpk_mod]
    have hr1_lt : r1 < n := Nat.mod_lt _ hn
    have hr2_lt : r2 < n := Nat.mod_lt _ hn
    -- From 48 * min r1 (n - r1) < n and 48 * min r2 (n - r2) < n, get |r2 - r1| mod n < n / 24
    have hc1 : 48 * r1 < n ∨ 48 * (n - r1) < n := by
      rcases le_total r1 (n - r1) with hle | hle
      · left; rw [min_eq_left hle] at h1; exact h1
      · right; rw [min_eq_right hle] at h1; exact h1
    have hc2 : 48 * r2 < n ∨ 48 * (n - r2) < n := by
      rcases le_total r2 (n - r2) with hle | hle
      · left; rw [min_eq_left hle] at h2; exact h2
      · right; rw [min_eq_right hle] at h2; exact h2
    -- In all 4 cases, (r2 + n - r1) % n is either < n / 24 or > 23 n / 24, contradicting
    -- n ≤ 24 (p * k) ≤ 13 n!
    have hpk_lo : n ≤ 24 * (p * k) := by nlinarith
    have hpk_hi : 24 * (p * k) < 13 * n := by nlinarith
    rcases hc1 with ha | ha <;> rcases hc2 with hb | hb
    · rcases le_or_gt r1 r2 with hle | hgt
      · have hm : (r2 + n - r1) % n = r2 - r1 := by
          have : r2 + n - r1 = n + (r2 - r1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hpk_eq; omega
      · have hm : (r2 + n - r1) % n = r2 + n - r1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hpk_eq; omega
    · have hm : (r2 + n - r1) % n = r2 - r1 := by
        have : r2 + n - r1 = n + (r2 - r1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm] at hpk_eq; omega
    · have hm : (r2 + n - r1) % n = r2 + n - r1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hpk_eq; omega
    · rcases le_or_gt r1 r2 with hle | hgt
      · have hm : (r2 + n - r1) % n = r2 - r1 := by
          have : r2 + n - r1 = n + (r2 - r1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hpk_eq; omega
      · have hm : (r2 + n - r1) % n = r2 + n - r1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hpk_eq; omega
  -- Count pairs (u, u + p) for u : Fin (b + 1 - p)
  let G := Finset.univ.filter (fun u : Fin (b + 1) => good u.1)
  have hsum_ge : b + 1 - p ≤
      (∑ u : Fin (b + 1 - p), (if good u.1 then 1 else 0)) +
      (∑ u : Fin (b + 1 - p), (if good (u.1 + p) then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    calc b + 1 - p = ∑ _u : Fin (b + 1 - p), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun u _ => by rcases hpair u.1 with h | h <;> simp [h]
  have h1 : (∑ u : Fin (b + 1 - p), if good u.1 then 1 else 0) ≤ G.card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_card_of_injOn (fun u : Fin (b + 1 - p) => (⟨u.1, by omega⟩ : Fin (b + 1)))
      (fun u hu => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, G] at hu ⊢
        exact hu)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
  have h2 : (∑ u : Fin (b + 1 - p), if good (u.1 + p) then 1 else 0) ≤ G.card := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_card_of_injOn (fun u : Fin (b + 1 - p) => (⟨u.1 + p, by omega⟩ : Fin (b + 1)))
      (fun u hu => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, G] at hu ⊢
        exact hu)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  change b + 1 ≤ 4 * G.card
  omega

/-- Existence of balanced pair-split counts `a : Fin m → ℕ` summing to `n` (`n > m`, `m = 2 r`)
such that for every prescribed `k ∈ L` with `m / 6 < k ≤ n / 2`, at least `r / 8` even indices
`2 i` satisfy the `1/48` residue condition, provided `|L| < exp(r / 32)`. -/
lemma exists_good_counts {n m : ℕ} (hm_even : ∃ r : ℕ, 1 ≤ r ∧ m = 2 * r) (hnm : m < n)
    (L : Finset ℕ) (hL_range : ∀ k ∈ L, m / 6 < k ∧ 2 * k ≤ n)
    (hL_card : (L.card : ℝ) < Real.exp ((m / 2 : ℕ) / (32 : ℝ))) :
    ∃ a : Fin m → ℕ,
      (∑ j : Fin m, a j = n) ∧
      (∀ j : Fin m, a j * m ≤ 3 * n) ∧
      ∀ k ∈ L, ((m / 2 : ℕ) : ℝ) / 8 ≤
        ((Finset.univ.filter (fun i : Fin (m / 2) =>
          n ≤ 48 * min ((a ⟨2 * i.1, by omega⟩ * k) % n)
            (n - (a ⟨2 * i.1, by omega⟩ * k) % n))).card : ℝ) := by
  obtain ⟨r, hr1, rfl⟩ := hm_even
  have hr_eq : (2 * r) / 2 = r := by omega
  rw [hr_eq] at hL_card
  let b : Fin r → ℕ := fun i => n / r + if i.1 < n % r then 1 else 0
  have hb_sum : ∑ i : Fin r, b i = n := by
    dsimp only [b]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]
    have hcard : (Finset.univ.filter (fun i : Fin r => i.1 < n % r)).card = n % r := by
      have hlt : n % r < r := Nat.mod_lt n hr1
      have hbij : (Finset.univ.filter (fun i : Fin r => i.1 < n % r)).card = (Finset.range (n % r)).card := by
        refine Finset.card_bij (fun i _ => i.1)
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢; exact hi)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, by simp only [Finset.mem_range] at hx; omega⟩, by simp at hx ⊢; exact hx, rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hcard]
    exact Nat.div_add_mod n r
  have hq_ge2 : 2 ≤ n / r := (Nat.le_div_iff_mul_le hr1).mpr (by omega)
  have hb_ge2 : ∀ i : Fin r, 2 ≤ b i := fun i => by dsimp only [b]; omega
  have hb_le_3n : ∀ i : Fin r, b i * (2 * r) ≤ 3 * n := fun i => by
    have hmul : (n / r) * r ≤ n := Nat.div_mul_le_self n r
    dsimp only [b]
    split_ifs <;> nlinarith
  have hb_ge_nm : ∀ i : Fin r, n ≤ b i * (2 * r) := fun i => by
    have hlt := Nat.lt_div_mul_add (a := n) (b := r) hr1
    dsimp only [b]
    split_ifs <;> nlinarith
  let Ω := ∀ i : Fin r, Fin (b i + 1)
  let cardΩ : ℝ := (Fintype.card Ω : ℝ)
  have hcardΩ_eq : cardΩ = ∏ i : Fin r, ((b i + 1 : ℕ) : ℝ) := by
    dsimp only [cardΩ, Ω]
    rw [Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hcardΩ_pos : 0 < cardΩ := by
    rw [hcardΩ_eq]
    exact Finset.prod_pos fun i _ => by positivity
  let goodI : ℕ → ∀ i : Fin r, Fin (b i + 1) → Prop := fun k i u =>
    n ≤ 48 * min ((u.1 * k) % n) (n - (u.1 * k) % n)
  let Ngood : ℕ → Ω → ℕ := fun k U =>
    (Finset.univ.filter (fun i : Fin r => goodI k i (U i))).card
  let Bad : ℕ → Finset Ω := fun k =>
    Finset.univ.filter (fun U : Ω => ((Ngood k U : ℕ) : ℝ) < (r : ℝ) / 8)
  have hbad_le : ∀ k ∈ L, ((Bad k).card : ℝ) / cardΩ ≤ Real.exp (-(r : ℝ) / 32) := by
    intro k hk
    have hk_lo := (hL_range k hk).1
    have hk_hi := (hL_range k hk).2
    have h6bk : ∀ i : Fin r, n ≤ 6 * b i * k := fun i => by
      have h1 := hb_ge_nm i
      have h6k : 2 * r ≤ 6 * k := by omega
      nlinarith
    have hmarkov : ((Bad k).card : ℝ) * Real.exp (-(r : ℝ) / 8) ≤
        ∑ U : Ω, Real.exp (-((Ngood k U : ℕ) : ℝ)) := by
      calc ((Bad k).card : ℝ) * Real.exp (-(r : ℝ) / 8)
          = ∑ _U ∈ Bad k, Real.exp (-(r : ℝ) / 8) := by simp
        _ ≤ ∑ U ∈ Bad k, Real.exp (-((Ngood k U : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun U hU => Real.exp_le_exp.mpr ?_
            have := (Finset.mem_filter.mp hU).2
            linarith
        _ ≤ ∑ U : Ω, Real.exp (-((Ngood k U : ℕ) : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hfact : ∑ U : Ω, Real.exp (-((Ngood k U : ℕ) : ℝ)) =
        ∏ i : Fin r, ∑ u : Fin (b i + 1), (if goodI k i u then Real.exp (-1) else (1 : ℝ)) := by
      have hterm : ∀ U : Ω, Real.exp (-((Ngood k U : ℕ) : ℝ)) =
          ∏ i : Fin r, (if goodI k i (U i) then Real.exp (-1) else (1 : ℝ)) := fun U => by
        have hsum_ind : -((Ngood k U : ℕ) : ℝ) =
            ∑ i : Fin r, (if goodI k i (U i) then (-1 : ℝ) else 0) := by
          dsimp only [Ngood]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          ring
        rw [hsum_ind, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      simp_rw [hterm]
      exact (Fintype.prod_sum (fun i u => if goodI k i u then Real.exp (-1) else (1 : ℝ))).symm
    have hfactor_le : ∀ i : Fin r,
        (∑ u : Fin (b i + 1), if goodI k i u then Real.exp (-1) else (1 : ℝ)) ≤
          ((b i + 1 : ℕ) : ℝ) * Real.exp (-(5 : ℝ) / 32) := by
      intro i
      let Gi := Finset.univ.filter (fun u : Fin (b i + 1) => goodI k i u)
      have hGi_quarter : ((b i + 1 : ℕ) : ℝ) ≤ 4 * (Gi.card : ℝ) := by
        exact_mod_cast paired_residue_quarter (hb_ge2 i) (by omega) hk_hi (h6bk i)
      have hsum_eq : (∑ u : Fin (b i + 1), if goodI k i u then Real.exp (-1) else (1 : ℝ)) =
          ((b i + 1 : ℕ) : ℝ) - (Gi.card : ℝ) * (1 - Real.exp (-1)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have hcard : Gi.card + (Finset.univ.filter (fun u : Fin (b i + 1) => ¬ goodI k i u)).card = b i + 1 := by
          simpa [Gi, Fintype.card_fin] using
            card_filter_add_not (Finset.univ : Finset (Fin (b i + 1))) (fun u => goodI k i u)
        have hcardR : (Gi.card : ℝ) + ((Finset.univ.filter (fun u : Fin (b i + 1) => ¬ goodI k i u)).card : ℝ) =
            ((b i + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        linarith
      have hexp_m1 : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have h1m : 1 - (5 : ℝ) / 32 ≤ Real.exp (-(5 : ℝ) / 32) := by
        linarith [Real.add_one_le_exp (-(5 : ℝ) / 32)]
      rw [hsum_eq]
      have hsub : ((b i + 1 : ℕ) : ℝ) - (Gi.card : ℝ) * (1 - Real.exp (-1)) ≤
          ((b i + 1 : ℕ) : ℝ) * (1 - 5 / 32) := by nlinarith
      nlinarith
    have hprod_le : ∑ U : Ω, Real.exp (-((Ngood k U : ℕ) : ℝ)) ≤
        cardΩ * Real.exp (-(5 : ℝ) / 32 * (r : ℝ)) := by
      rw [hfact]
      calc ∏ i : Fin r, ∑ u : Fin (b i + 1), (if goodI k i u then Real.exp (-1) else (1 : ℝ))
          ≤ ∏ i : Fin r, (((b i + 1 : ℕ) : ℝ) * Real.exp (-(5 : ℝ) / 32)) :=
            prod_le_prod_nn Finset.univ _ _
              (fun i _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              (fun i _ => hfactor_le i)
        _ = (∏ i : Fin r, ((b i + 1 : ℕ) : ℝ)) * ∏ _i : Fin r, Real.exp (-(5 : ℝ) / 32) :=
            Finset.prod_mul_distrib
        _ = cardΩ * Real.exp (-(5 : ℝ) / 32 * (r : ℝ)) := by
            rw [← hcardΩ_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_nat_mul]; congr 2; ring
    rw [div_le_iff₀ hcardΩ_pos]
    have hcomb : ((Bad k).card : ℝ) * Real.exp (-(r : ℝ) / 8) ≤
        cardΩ * Real.exp (-(5 : ℝ) / 32 * (r : ℝ)) := hmarkov.trans hprod_le
    have hdiv_exp : Real.exp (-(5 : ℝ) / 32 * (r : ℝ)) / Real.exp (-(r : ℝ) / 8) =
        Real.exp (-(r : ℝ) / 32) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc ((Bad k).card : ℝ)
        = (((Bad k).card : ℝ) * Real.exp (-(r : ℝ) / 8)) / Real.exp (-(r : ℝ) / 8) := by
          rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      _ ≤ (cardΩ * Real.exp (-(5 : ℝ) / 32 * (r : ℝ))) / Real.exp (-(r : ℝ) / 8) :=
          div_le_div_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = Real.exp (-(r : ℝ) / 32) * cardΩ := by rw [mul_div_assoc, hdiv_exp, mul_comm]
  let AllBad : Finset Ω := L.biUnion Bad
  have hAllBad_lt : (AllBad.card : ℝ) < cardΩ := by
    have h1 : (AllBad.card : ℝ) ≤ ∑ k ∈ L, ((Bad k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ k ∈ L, ((Bad k).card : ℝ) ≤ ∑ _k ∈ L, (Real.exp (-(r : ℝ) / 32) * cardΩ) :=
      Finset.sum_le_sum fun k hk => by
        have := hbad_le k hk
        rwa [div_le_iff₀ hcardΩ_pos] at this
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hexp_inv : Real.exp (-(r : ℝ) / 32) = (Real.exp ((r : ℝ) / 32))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hprod_lt : (L.card : ℝ) * Real.exp (-(r : ℝ) / 32) < 1 := by
      rw [hexp_inv, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hL_card
    have h3 : (L.card : ℝ) * (Real.exp (-(r : ℝ) / 32) * cardΩ) < 1 * cardΩ := by
      have : (L.card : ℝ) * (Real.exp (-(r : ℝ) / 32) * cardΩ) =
          ((L.card : ℝ) * Real.exp (-(r : ℝ) / 32)) * cardΩ := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hprod_lt hcardΩ_pos
    linarith
  have hnot_univ : AllBad ≠ Finset.univ := fun heq => by
    have : (AllBad.card : ℝ) = cardΩ := by rw [heq]; simp [cardΩ]
    linarith
  obtain ⟨U, hU_not_bad⟩ : ∃ U : Ω, U ∉ AllBad := by
    by_contra hall; push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  let a : Fin (2 * r) → ℕ := fun j =>
    let i : Fin r := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then (U i).1 else b i - (U i).1
  refine ⟨a, ?_, ?_, ?_⟩
  · let eqv : (Fin r × Fin 2) ≃ Fin (2 * r) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
        left_inv := fun ⟨p, q⟩ => by ext <;> simp <;> omega
        right_inv := fun j => by ext; dsimp; omega }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hpair_sum : ∀ i : Fin r, ∑ q : Fin 2, a (eqv (i, q)) = b i := fun i => by
      have ha0 : a (eqv (i, 0)) = (U i).1 := by
        dsimp only [a]
        have hmod : (eqv (i, 0)).1 % 2 = 0 := by dsimp only [eqv]; change (2 * i.1 + 0) % 2 = 0; omega
        rw [ite_eq_left hmod]
        exact congrArg (fun k : Fin r => (U k).1) (Fin.ext (by dsimp only [eqv]; change (2 * i.1 + 0) / 2 = i.1; omega))
      have ha1 : a (eqv (i, 1)) = b i - (U i).1 := by
        dsimp only [a]
        have hmod : ¬ (eqv (i, 1)).1 % 2 = 0 := by dsimp only [eqv]; change ¬ (2 * i.1 + 1) % 2 = 0; omega
        rw [ite_eq_right hmod]
        have hfin : (⟨(eqv (i, 1)).1 / 2, by omega⟩ : Fin r) = i :=
          Fin.ext (by dsimp only [eqv]; change (2 * i.1 + 1) / 2 = i.1; omega)
        rw [hfin]
      rw [Fin.sum_univ_two, ha0, ha1]
      have hUle : (U i).1 ≤ b i := by omega
      omega
    simp_rw [hpair_sum]
    exact hb_sum
  · intro j
    dsimp only [a]
    let i : Fin r := ⟨j.1 / 2, by omega⟩
    have hale : (if j.1 % 2 = 0 then (U i).1 else b i - (U i).1) ≤ b i := by
      split_ifs <;> have := (U i).2 <;> omega
    exact (Nat.mul_le_mul_right (2 * r) hale).trans (hb_le_3n i)
  · intro k hk
    have hnot : U ∉ Bad k := fun hmem => hU_not_bad (Finset.mem_biUnion.mpr ⟨k, hk, hmem⟩)
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have ha_even : ∀ (j : ℕ) (hj : j < r), a ⟨2 * j, by omega⟩ = (U ⟨j, hj⟩).1 := fun j hj => by
      dsimp only [a]
      have hmod : (2 * j) % 2 = 0 := by omega
      simp only [hmod, ite_true]
      exact congrArg (fun idx : Fin r => (U idx).1) (Fin.ext (by dsimp; omega))
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin ((2 * r) / 2) =>
          n ≤ 48 * min ((a ⟨2 * i.1, by omega⟩ * k) % n) (n - (a ⟨2 * i.1, by omega⟩ * k) % n))).card =
        (Finset.univ.filter (fun i : Fin r => goodI k i (U i))).card := by
      refine Finset.card_bij (fun i _ => (⟨i.1, by omega⟩ : Fin r))
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodI] at hi ⊢
          rwa [ha_even i.1 (by omega)] at hi)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => by
          refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodI] at hi ⊢
          rwa [ha_even i.1 i.2])
    rw [hcard_eq]
    have hlhs : (((2 * r) / 2 : ℕ) : ℝ) / 8 = (r : ℝ) / 8 := by rw [hr_eq]
    rw [hlhs]
    exact hnot

/-! ### Helper 4: Random Remaining Rows for Small Cardinalities `k ≤ m / 2` -/

/-- Single random row success probability for fixed `y : Fin m → ℝ` with `∑_{j ∈ J} y_j ≥ k / 2`
and `|J| ≤ k`: at least `√(k / d) / 2` of all rows `s : Fin m → Bool` satisfy
`∑_j s_j y_j ≥ F_d(k) / 24`. -/
lemma single_row_success_prob {d m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    (hmd : 4096 * m ≤ d) (y : Fin m → ℝ) (J : Finset (Fin m))
    (hJ_card : J.card ≤ k) (hJ_nonneg : ∀ j ∈ J, 0 ≤ y j)
    (hJ_sum : (k : ℝ) / 2 ≤ ∑ j ∈ J, y j) :
    Real.sqrt ((k : ℝ) / (d : ℝ)) / 2 * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter (fun s : Fin m → Bool =>
        SpecDefs.intervalProfile d k / 24 ≤ ∑ j : Fin m, signOfBool (s j) * y j)).card : ℝ) := by
  have hd_ge : 8192 * k ≤ d := by omega
  have hdk_ge : 8192 ≤ d / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hlog24_ge2 : 2 ≤ Nat.log 24 (d / k) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 24) (by omega)).mpr (by norm_num; omega)
  let h : ℕ := min k (Nat.log 24 (d / k) / 2)
  have hh_ge1 : 1 ≤ h := by dsimp only [h]; omega
  have hh_le_k : h ≤ k := min_le_left _ _
  have h24_pow : (24 : ℝ) ^ h ≤ Real.sqrt ((d : ℝ) / (k : ℝ)) := by
    have h2h : 2 * h ≤ Nat.log 24 (d / k) := by dsimp only [h]; omega
    have hnat : 24 ^ (2 * h) ≤ d / k :=
      (Nat.pow_le_pow_right (by decide) h2h).trans (Nat.pow_log_le_self 24 (by omega))
    have hmul : 24 ^ (2 * h) * k ≤ d := (Nat.le_div_iff_mul_le hk).mp hnat
    have hsq : ((24 : ℝ) ^ h) ^ 2 ≤ (Real.sqrt ((d : ℝ) / (k : ℝ))) ^ 2 := by
      rw [← pow_mul, mul_comm h 2, Real.sq_sqrt (by positivity), le_div_iff₀ (by exact_mod_cast hk)]
      exact_mod_cast hmul
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 24) h, Real.sqrt_nonneg ((d : ℝ) / (k : ℝ))]
  have hkh_ge_F : SpecDefs.intervalProfile d k / 24 ≤ Real.sqrt ((k : ℝ) * (h : ℝ)) / 4 := by
    by_cases hhk : h = k
    · rw [hhk, ← sq, Real.sqrt_sq (Nat.cast_nonneg k)]
      have hFle : SpecDefs.intervalProfile d k ≤ (k : ℝ) := by
        unfold SpecDefs.intervalProfile; rw [ite_eq_right (by omega)]; exact min_le_left _ _
      linarith
    · have hh_eq : h = Nat.log 24 (d / k) / 2 := by dsimp only [h] at hhk ⊢; omega
      have hlog_ge : Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ)) ≤ 32 * (h : ℝ) := by
        have hlt_pow : d / k < 24 ^ (Nat.log 24 (d / k) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 24) (d / k)
        have hdk_le : (d : ℝ) / (k : ℝ) ≤ 2 * ((d / k : ℕ) : ℝ) := by
          have h1 : d < (d / k + 1) * k := by
            have := Nat.lt_div_mul_add (a := d) (b := k) hk; rw [add_mul, one_mul]; exact this
          have h2 : d ≤ 2 * (d / k) * k := by nlinarith [hdk_ge]
          rw [div_le_iff₀ (by exact_mod_cast hk)]
          exact_mod_cast h2
        have h24_le : Real.exp 1 * (d : ℝ) / (k : ℝ) ≤ (24 : ℝ) ^ (Nat.log 24 (d / k) + 2) := by
          have h2e : Real.exp 1 * 2 ≤ 24 := by linarith [Real.exp_one_lt_d9]
          have hlt_r : ((d / k : ℕ) : ℝ) ≤ (24 : ℝ) ^ (Nat.log 24 (d / k) + 1) := by
            exact_mod_cast hlt_pow.le
          calc Real.exp 1 * (d : ℝ) / (k : ℝ) = Real.exp 1 * ((d : ℝ) / (k : ℝ)) := by ring
            _ ≤ Real.exp 1 * (2 * ((d / k : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hdk_le (Real.exp_pos 1).le
            _ = (Real.exp 1 * 2) * ((d / k : ℕ) : ℝ) := by ring
            _ ≤ 24 * (24 : ℝ) ^ (Nat.log 24 (d / k) + 1) :=
                mul_le_mul h2e hlt_r (Nat.cast_nonneg _) (by norm_num)
            _ = (24 : ℝ) ^ (Nat.log 24 (d / k) + 2) := (pow_succ' 24 (Nat.log 24 (d / k) + 1)).symm
        have hlog24 : Real.log 24 ≤ 4 := by
          have h24 : (24 : ℝ) ≤ (Real.exp 1) ^ 4 := by
            have he : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
            nlinarith
          calc Real.log 24 ≤ Real.log ((Real.exp 1) ^ 4) := Real.log_le_log (by norm_num) h24
            _ = 4 := by rw [Real.log_pow, Real.log_exp]; norm_num
        have hstep : Nat.log 24 (d / k) + 2 ≤ 8 * h := by omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        calc Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ))
            ≤ Real.log ((24 : ℝ) ^ (Nat.log 24 (d / k) + 2)) := Real.log_le_log (by positivity) h24_le
          _ = ((Nat.log 24 (d / k) + 2 : ℕ) : ℝ) * Real.log 24 := Real.log_pow _ _
          _ ≤ (8 * (h : ℝ)) * 4 :=
              mul_le_mul (by exact_mod_cast hstep) hlog24 (Real.log_nonneg (by norm_num)) (by positivity)
          _ = 32 * (h : ℝ) := by ring
      have hFle : SpecDefs.intervalProfile d k ≤
          Real.sqrt ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ))) := by
        unfold SpecDefs.intervalProfile; rw [ite_eq_right (by omega)]; exact min_le_right _ _
      have hsq : (SpecDefs.intervalProfile d k) ^ 2 ≤ (6 * Real.sqrt ((k : ℝ) * (h : ℝ))) ^ 2 := by
        have hrt_le : Real.sqrt ((k : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (k : ℝ))) ≤
            Real.sqrt ((k : ℝ) * (32 * (h : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg k))
        have hcomb : SpecDefs.intervalProfile d k ≤ Real.sqrt ((k : ℝ) * (32 * (h : ℝ))) :=
          hFle.trans hrt_le
        have hsq1 := pow_le_pow_left₀ (intervalProfile_nonneg d k) hcomb 2
        rw [Real.sq_sqrt (by positivity)] at hsq1
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) * (h : ℝ) by positivity]
      have h6 : SpecDefs.intervalProfile d k ≤ 6 * Real.sqrt ((k : ℝ) * (h : ℝ)) := by
        nlinarith [intervalProfile_nonneg d k, Real.sqrt_nonneg ((k : ℝ) * (h : ℝ))]
      linarith
  let isoJ : Fin J.card ≃o {j : Fin m // j ∈ J} := J.orderIsoOfFin rfl
  let part : Fin m → Fin (h + 1) := fun j =>
    if hj : j ∈ J then ⟨(isoJ.symm ⟨j, hj⟩).1 % h, by have := Nat.mod_lt (isoJ.symm ⟨j, hj⟩).1 hh_ge1; omega⟩
    else Fin.last h
  let Fiber : Fin (h + 1) → Type := fun p => {j : Fin m // part j = p}
  have hfib_card : ∀ p : Fin h, ((Fintype.card (Fiber p.castSucc) : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (h : ℝ) := by
    intro p
    have hnat : Fintype.card (Fiber p.castSucc) ≤ (J.card + h - 1) / h := by
      have hcard_le : Fintype.card (Fiber p.castSucc) ≤
          (Finset.univ.filter (fun idx : Fin J.card => idx.1 % h = p.1)).card := by
        have hinj : Function.Injective (fun x : Fiber p.castSucc =>
            (⟨isoJ.symm ⟨x.1, by
              have hx := x.2
              by_contra hnot
              dsimp only [part] at hx
              rw [dite_eq_right hnot] at hx
              exact (Fin.castSucc_ne_last p) hx.symm⟩, by
                have hx := x.2
                have hj : x.1 ∈ J := by
                  by_contra hnot; dsimp only [part] at hx; rw [dite_eq_right hnot] at hx
                  exact (Fin.castSucc_ne_last p) hx.symm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp only [part] at hx; rw [dite_eq_left hj] at hx
                exact congrArg Fin.val hx⟩ :
              {idx : Fin J.card // idx ∈ Finset.univ.filter (fun idx : Fin J.card => idx.1 % h = p.1)})) := by
          intro x₁ x₂ heq
          apply Subtype.ext
          have h1 := congrArg Subtype.val heq
          have h2 := congrArg (fun idx => (isoJ idx).1) h1
          simpa using h2
        exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
      have hmod_cnt : (Finset.univ.filter (fun idx : Fin J.card => idx.1 % h = p.1)).card ≤
          (J.card + h - 1) / h := by
        have hinj2 : Function.Injective (fun x : {idx : Fin J.card // idx ∈ Finset.univ.filter (fun idx : Fin J.card => idx.1 % h = p.1)} =>
            (⟨x.1.1 / h, by
              have hlt : x.1.1 < J.card := x.1.2
              have hdiv : h * (x.1.1 / h) + x.1.1 % h = x.1.1 := Nat.div_add_mod x.1.1 h
              have hmul : (x.1.1 / h + 1) * h ≤ J.card + h - 1 := by
                have hring : (x.1.1 / h + 1) * h = h * (x.1.1 / h) + h := by ring
                omega
              have hle : x.1.1 / h + 1 ≤ (J.card + h - 1) / h :=
                (Nat.le_div_iff_mul_le hh_ge1).mpr hmul
              omega⟩ : Fin ((J.card + h - 1) / h))) := by
          intro a b heq
          apply Subtype.ext; apply Fin.ext
          have hq : a.1.1 / h = b.1.1 / h := by simpa using congrArg Fin.val heq
          have ha := (Finset.mem_filter.mp a.2).2
          have hb := (Finset.mem_filter.mp b.2).2
          have hda := Nat.div_add_mod a.1.1 h
          have hdb := Nat.div_add_mod b.1.1 h
          rw [hq] at hda
          omega
        exact (Fintype.card_coe _).symm.trans_le ((Fintype.card_le_of_injective _ hinj2).trans_eq (Fintype.card_fin _))
      exact hcard_le.trans hmod_cnt
    have hle2 : ((J.card + h - 1) / h : ℕ) * h ≤ 2 * k := by
      have h1 := Nat.div_mul_le_self (J.card + h - 1) h
      omega
    rw [le_div_iff₀ (by exact_mod_cast hh_ge1)]
    calc ((Fintype.card (Fiber p.castSucc) : ℕ) : ℝ) * (h : ℝ)
        ≤ (((J.card + h - 1) / h : ℕ) : ℝ) * (h : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (Nat.cast_nonneg h)
      _ ≤ 2 * (k : ℝ) := by exact_mod_cast hle2
  let Vp : Fin h → ℝ := fun p => ∑ x : Fiber p.castSucc, (y x.1) ^ 2
  have hsum_sqrt_Vp : Real.sqrt ((k : ℝ) * (h : ℝ)) / 4 ≤ ∑ p : Fin h, Real.sqrt (Vp p / 2) := by
    have hpart_sum : ∑ j ∈ J, y j = ∑ p : Fin h, ∑ x : Fiber p.castSucc, y x.1 := by
      have hbij : ∑ p : Fin h, ∑ x : Fiber p.castSucc, y x.1 =
          ∑ p : Fin h, ∑ j ∈ J.filter (fun j => part j = p.castSucc), y j := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_bij (fun x _ => x.1)
          (fun x _ => by
            have hx := x.2
            have hj : x.1 ∈ J := by
              by_contra hnot; dsimp only [part] at hx; rw [dite_eq_right hnot] at hx
              exact (Fin.castSucc_ne_last p) hx.symm
            exact Finset.mem_filter.mpr ⟨hj, hx⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, ← Finset.sum_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hj
          refine ⟨⟨(isoJ.symm ⟨j, hj⟩).1 % h, Nat.mod_lt _ hh_ge1⟩, hj, ?_⟩
          simp [part, hj]
        · rintro ⟨_, hj, _⟩; exact hj
      · intro p₁ _ p₂ _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne (Fin.castSucc_inj.mp ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcs_each : ∀ p : Fin h,
        ∑ x : Fiber p.castSucc, y x.1 ≤ Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * Real.sqrt (Vp p) := fun p => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fiber p.castSucc))
        (fun _ => (1 : ℝ)) (fun x => y x.1)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have hsum_nn : 0 ≤ ∑ x : Fiber p.castSucc, y x.1 := Finset.sum_nonneg fun x _ => by
        apply hJ_nonneg
        have hx := x.2
        by_contra hnot; dsimp only [part] at hx; rw [dite_eq_right hnot] at hx
        exact (Fin.castSucc_ne_last p) hx.symm
      have hsq : (∑ x : Fiber p.castSucc, y x.1) ^ 2 ≤
          (Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * Real.sqrt (Vp p)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs.trans (mul_le_mul_of_nonneg_right (hfib_card p) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hprod_nn : 0 ≤ Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * Real.sqrt (Vp p) := by positivity
      nlinarith [hsum_nn, hprod_nn]
    have htot : (k : ℝ) / 2 ≤ Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * ∑ p : Fin h, Real.sqrt (Vp p) := by
      calc (k : ℝ) / 2 ≤ ∑ j ∈ J, y j := hJ_sum
        _ = ∑ p : Fin h, ∑ x : Fiber p.castSucc, y x.1 := hpart_sum
        _ ≤ ∑ p : Fin h, Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * Real.sqrt (Vp p) :=
            Finset.sum_le_sum fun p _ => hcs_each p
        _ = Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * ∑ p : Fin h, Real.sqrt (Vp p) := (Finset.mul_sum ..).symm
    have hrew : ∑ p : Fin h, Real.sqrt (Vp p / 2) = (∑ p : Fin h, Real.sqrt (Vp p)) / Real.sqrt 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _) 2
    rw [hrew]
    have hprod_rt : Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * Real.sqrt 2 =
        2 * Real.sqrt ((k : ℝ) / (h : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : 2 * (k : ℝ) / (h : ℝ) * 2 = 2 ^ 2 * ((k : ℝ) / (h : ℝ)) := by ring
      rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hmul_rt : Real.sqrt ((k : ℝ) * (h : ℝ)) * Real.sqrt ((k : ℝ) / (h : ℝ)) = (k : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
      have harg : (k : ℝ) * (h : ℝ) * ((k : ℝ) / (h : ℝ)) = (k : ℝ) ^ 2 := by field_simp
      rw [harg, Real.sqrt_sq (Nat.cast_nonneg k)]
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrtkh_pos : 0 < Real.sqrt ((k : ℝ) / (h : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hrt2_pos]
    have h1 : (k : ℝ) / 2 ≤ 2 * Real.sqrt ((k : ℝ) / (h : ℝ)) * ((∑ p : Fin h, Real.sqrt (Vp p)) / Real.sqrt 2) := by
      have : 2 * Real.sqrt ((k : ℝ) / (h : ℝ)) * ((∑ p : Fin h, Real.sqrt (Vp p)) / Real.sqrt 2) =
          Real.sqrt (2 * (k : ℝ) / (h : ℝ)) * ∑ p : Fin h, Real.sqrt (Vp p) := by
        rw [← hprod_rt]; field_simp
      linarith
    have h2 : (Real.sqrt ((k : ℝ) * (h : ℝ)) / 4) * Real.sqrt 2 * (2 * Real.sqrt ((k : ℝ) / (h : ℝ))) =
        (k : ℝ) / 2 * Real.sqrt 2 := by
      have : (Real.sqrt ((k : ℝ) * (h : ℝ)) / 4) * Real.sqrt 2 * (2 * Real.sqrt ((k : ℝ) / (h : ℝ))) =
          (Real.sqrt ((k : ℝ) * (h : ℝ)) * Real.sqrt ((k : ℝ) / (h : ℝ))) / 2 * Real.sqrt 2 := by ring
      rw [this, hmul_rt]
    have h3 : (k : ℝ) / 2 * Real.sqrt 2 ≤ (∑ p : Fin h, Real.sqrt (Vp p)) * (2 * Real.sqrt ((k : ℝ) / (h : ℝ))) := by
      have := mul_le_mul_of_nonneg_right h1 hrt2_pos.le
      have hcancel : 2 * Real.sqrt ((k : ℝ) / (h : ℝ)) * ((∑ p : Fin h, Real.sqrt (Vp p)) / Real.sqrt 2) * Real.sqrt 2 =
          (∑ p : Fin h, Real.sqrt (Vp p)) * (2 * Real.sqrt ((k : ℝ) / (h : ℝ))) := by field_simp
      linarith
    nlinarith
  let splitRow : (Fin m → Bool) ≃ ∀ p : Fin (h + 1), Fiber p → Bool :=
    { toFun := fun s p x => s x.1
      invFun := fun f j => f (part j) ⟨j, rfl⟩
      left_inv := fun s => by ext j; rfl
      right_inv := fun f => by
        ext p ⟨j, hj⟩
        subst hj; rfl }
  have hsum_parts : ∀ s : Fin m → Bool,
      ∑ j : Fin m, signOfBool (s j) * y j =
        ∑ p : Fin (h + 1), ∑ x : Fiber p, signOfBool (splitRow s p x) * y x.1 := fun s => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := part) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (Finset.sum_bij (fun x _ => x.1)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hcard_parts : ∑ p : Fin (h + 1), Fintype.card (Fiber p) = m := by
    have h1 := Fintype.card_congr (Equiv.sigmaFiberEquiv part)
    rw [Fintype.card_sigma, Fintype.card_fin] at h1
    exact h1
  let GoodF : ∀ p : Fin (h + 1), Finset (Fiber p → Bool) := fun p =>
    if hp : p.1 < h then
      Finset.univ.filter (fun f : Fiber p → Bool =>
        Real.sqrt (Vp ⟨p.1, hp⟩ / 2) ≤ ∑ x : Fiber p, signOfBool (f x) * y x.1)
    else
      Finset.univ.filter (fun f : Fiber p → Bool =>
        0 ≤ ∑ x : Fiber p, signOfBool (f x) * y x.1)
  have hGoodF_card : ∀ p : Fin (h + 1),
      (if p.1 < h then (2 : ℝ) ^ Fintype.card (Fiber p) / 24
       else (2 : ℝ) ^ Fintype.card (Fiber p) / 2) ≤ ((GoodF p).card : ℝ) := fun p => by
    dsimp only [GoodF]
    split_ifs with hp
    · exact rademacher_one_sided_tail (fun x : Fiber p => y x.1)
    · exact rademacher_nonneg_half (fun x : Fiber p => y x.1)
  let ProdGood : Finset (∀ p : Fin (h + 1), Fiber p → Bool) := Fintype.piFinset GoodF
  have hProd_sub : ∀ f ∈ ProdGood,
      SpecDefs.intervalProfile d k / 24 ≤ ∑ j : Fin m, signOfBool (splitRow.symm f j) * y j := by
    intro f hf
    rw [hsum_parts (splitRow.symm f), Fin.sum_univ_castSucc]
    have hmem : ∀ p : Fin (h + 1), f p ∈ GoodF p := Fintype.mem_piFinset.mp hf
    have hpart_ge : ∀ p : Fin h,
        Real.sqrt (Vp p / 2) ≤ ∑ x : Fiber p.castSucc, signOfBool (splitRow (splitRow.symm f) p.castSucc x) * y x.1 := by
      intro p
      rw [Equiv.apply_symm_apply]
      have h1 := hmem p.castSucc
      dsimp only [GoodF] at h1
      rw [dite_eq_left (show p.castSucc.1 < h from p.2)] at h1
      exact (Finset.mem_filter.mp h1).2
    have hlast_ge : 0 ≤ ∑ x : Fiber (Fin.last h), signOfBool (splitRow (splitRow.symm f) (Fin.last h) x) * y x.1 := by
      rw [Equiv.apply_symm_apply]
      have h1 := hmem (Fin.last h)
      dsimp only [GoodF] at h1
      rw [dite_eq_right (show ¬ (Fin.last h).1 < h by simp)] at h1
      exact (Finset.mem_filter.mp h1).2
    have hsum_h : ∑ p : Fin h, Real.sqrt (Vp p / 2) ≤
        ∑ p : Fin h, ∑ x : Fiber p.castSucc, signOfBool (splitRow (splitRow.symm f) p.castSucc x) * y x.1 :=
      Finset.sum_le_sum fun p _ => hpart_ge p
    linarith
  have hcard_ge_prod : (ProdGood.card : ℝ) ≤
      ((Finset.univ.filter (fun s : Fin m → Bool =>
        SpecDefs.intervalProfile d k / 24 ≤ ∑ j : Fin m, signOfBool (s j) * y j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun f => splitRow.symm f)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hProd_sub f hf⟩)
      (fun _ _ _ _ h => splitRow.symm.injective h)
  have hProd_card_eq : (ProdGood.card : ℝ) = ∏ p : Fin (h + 1), ((GoodF p).card : ℝ) := by
    dsimp only [ProdGood]
    rw [Fintype.card_piFinset, Nat.cast_prod]
  have hprod_ge : ((1 / 24 : ℝ) ^ h * (1 / 2 : ℝ)) * (2 : ℝ) ^ m ≤ (ProdGood.card : ℝ) := by
    rw [hProd_card_eq]
    have h1 : ∏ p : Fin (h + 1),
        (if p.1 < h then (2 : ℝ) ^ Fintype.card (Fiber p) / 24 else (2 : ℝ) ^ Fintype.card (Fiber p) / 2) ≤
        ∏ p : Fin (h + 1), ((GoodF p).card : ℝ) :=
      prod_le_prod_nn Finset.univ _ _ (fun p _ => by split_ifs <;> positivity) (fun p _ => hGoodF_card p)
    have h2 : ∏ p : Fin (h + 1),
        (if p.1 < h then (2 : ℝ) ^ Fintype.card (Fiber p) / 24 else (2 : ℝ) ^ Fintype.card (Fiber p) / 2) =
        ((1 / 24 : ℝ) ^ h * (1 / 2 : ℝ)) * (2 : ℝ) ^ m := by
      have hsplit : ∀ p : Fin (h + 1),
          (if p.1 < h then (2 : ℝ) ^ Fintype.card (Fiber p) / 24 else (2 : ℝ) ^ Fintype.card (Fiber p) / 2) =
          (if p.1 < h then (1 / 24 : ℝ) else (1 / 2 : ℝ)) * (2 : ℝ) ^ Fintype.card (Fiber p) := fun p => by
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
      have hfirst : ∏ p : Fin h, (if p.castSucc.1 < h then (1 / 24 : ℝ) else 1 / 2) = (1 / 24 : ℝ) ^ h := by
        have hrew : ∀ p : Fin h, (if p.castSucc.1 < h then (1 / 24 : ℝ) else 1 / 2) = 1 / 24 :=
          fun p => ite_eq_left p.2
        simp_rw [hrew]; simp
      have hlast : (if (Fin.last h).1 < h then (1 / 24 : ℝ) else 1 / 2) = 1 / 2 := by simp
      have hpow : ∏ p : Fin (h + 1), (2 : ℝ) ^ Fintype.card (Fiber p) = (2 : ℝ) ^ m := by
        rw [Finset.prod_pow_eq_pow_sum, hcard_parts]
      rw [hfirst, hlast, hpow]
    linarith
  have h24_inv : Real.sqrt ((k : ℝ) / (d : ℝ)) ≤ (1 / 24 : ℝ) ^ h := by
    have hrt_inv : Real.sqrt ((k : ℝ) / (d : ℝ)) = (Real.sqrt ((d : ℝ) / (k : ℝ)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hrt_inv, one_div, inv_pow]
    exact inv_anti₀ (by positivity) h24_pow
  have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  calc Real.sqrt ((k : ℝ) / (d : ℝ)) / 2 * (2 : ℝ) ^ m
      ≤ ((1 / 24 : ℝ) ^ h * (1 / 2 : ℝ)) * (2 : ℝ) ^ m := by nlinarith
    _ ≤ (ProdGood.card : ℝ) := hprod_ge
    _ ≤ _ := hcard_ge_prod

/-- Existence of `d - m` sign rows succeeding simultaneously for ALL `1 ≤ k ≤ m / 2` and ALL
count vectors `x : Fin m → ℕ` summing to `k` when `2 k a_j ≤ n` for all `j`. -/
lemma exists_remaining_rows {d n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (hmd : 4096 * m ≤ d)
    (a : Fin m → ℕ) :
    ∃ R : Fin (d - m) → Fin m → Bool,
      ∀ (k : ℕ), 1 ≤ k → 2 * k ≤ m → (∀ j : Fin m, 2 * k * a j ≤ n) →
        ∀ x : Fin m → ℕ, (∑ j : Fin m, x j = k) →
          ∃ r : Fin (d - m),
            SpecDefs.intervalProfile d k / 24 ≤
              ∑ j : Fin m, signOfBool (R r j) * ((x j : ℝ) - ((k : ℝ) / (n : ℝ)) * (a j : ℝ)) := by
  let drem := d - m
  have hdrem_ge : d ≤ 2 * drem := by dsimp only [drem]; omega
  let Ω := Fin drem → Fin m → Bool
  let cardΩ : ℝ := (Fintype.card Ω : ℝ)
  have hcardΩ_eq : cardΩ = ((2 : ℝ) ^ m) ^ drem := by
    dsimp only [cardΩ, Ω]
    simp [Fintype.card_pi, Fintype.card_bool]
  have hcardΩ_pos : 0 < cardΩ := by rw [hcardΩ_eq]; positivity
  let Kset : Finset ℕ := (Finset.Icc 1 (m / 2)).filter (fun k => ∀ j : Fin m, 2 * k * a j ≤ n)
  let Xset : ∀ k : ℕ, Finset (Fin m → Fin (k + 1)) := fun k =>
    Finset.univ.filter (fun x : Fin m → Fin (k + 1) => ∑ j : Fin m, (x j).1 = k)
  let BadR : ∀ k : ℕ, (Fin m → Fin (k + 1)) → Finset Ω := fun k x =>
    Finset.univ.filter (fun R : Ω => ∀ r : Fin drem,
      ∑ j : Fin m, signOfBool (R r j) * (((x j).1 : ℝ) - ((k : ℝ) / (n : ℝ)) * (a j : ℝ)) <
        SpecDefs.intervalProfile d k / 24)
  have hbad_single : ∀ k ∈ Kset, ∀ x ∈ Xset k,
      ((BadR k x).card : ℝ) / cardΩ ≤ Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) := by
    intro k hk x hx
    have hk_mem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_le : 2 * k ≤ m := by have := (Finset.mem_Icc.mp hk_mem.1).2; omega
    have hka : ∀ j : Fin m, 2 * k * a j ≤ n := hk_mem.2
    have hx_sum : ∑ j : Fin m, (x j).1 = k := (Finset.mem_filter.mp hx).2
    let y : Fin m → ℝ := fun j => ((x j).1 : ℝ) - ((k : ℝ) / (n : ℝ)) * (a j : ℝ)
    let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => 0 < (x j).1)
    have hJ_card : J.card ≤ k := by
      calc J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (x j).1 := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m, (x j).1 := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = k := hx_sum
    have hJ_half : ∀ j ∈ J, ((x j).1 : ℝ) / 2 ≤ y j := fun j hj => by
      have hpos : 1 ≤ (x j).1 := (Finset.mem_filter.mp hj).2
      have hta : ((k : ℝ) / (n : ℝ)) * (a j : ℝ) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hn)]
        have : 2 * (k : ℝ) * (a j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hka j
        linarith
      have hxr : (1 : ℝ) ≤ ((x j).1 : ℝ) := by exact_mod_cast hpos
      dsimp only [y]; linarith
    have hJ_nn : ∀ j ∈ J, 0 ≤ y j := fun j hj => by
      linarith [hJ_half j hj, show (0 : ℝ) ≤ ((x j).1 : ℝ) from Nat.cast_nonneg _]
    have hJ_sum : (k : ℝ) / 2 ≤ ∑ j ∈ J, y j := by
      have hsumJ : ∑ j ∈ J, (x j).1 = k := by
        trans (∑ j : Fin m, (x j).1)
        · refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
          exact hj
        · exact hx_sum
      calc (k : ℝ) / 2 = (∑ j ∈ J, ((x j).1 : ℝ)) / 2 := by rw [← Nat.cast_sum, hsumJ]
        _ = ∑ j ∈ J, ((x j).1 : ℝ) / 2 := Finset.sum_div ..
        _ ≤ ∑ j ∈ J, y j := Finset.sum_le_sum hJ_half
    let GoodRow : Finset (Fin m → Bool) := Finset.univ.filter (fun s : Fin m → Bool =>
      SpecDefs.intervalProfile d k / 24 ≤ ∑ j : Fin m, signOfBool (s j) * y j)
    let FailRow : Finset (Fin m → Bool) := Finset.univ.filter (fun s : Fin m → Bool =>
      ∑ j : Fin m, signOfBool (s j) * y j < SpecDefs.intervalProfile d k / 24)
    have hfail_eq : BadR k x = Fintype.piFinset (fun _ : Fin drem => FailRow) := by
      ext R
      rw [Fintype.mem_piFinset]
      simp only [BadR, FailRow, Finset.mem_filter, Finset.mem_univ, true_and, y]
    have hcard_bad : ((BadR k x).card : ℝ) = ((FailRow.card : ℕ) : ℝ) ^ drem := by
      rw [hfail_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
    have hgood_ge := single_row_success_prob hk1 (by omega) hk_le hmd y J hJ_card hJ_nn hJ_sum
    have hfail_plus_good : (FailRow.card : ℝ) + (GoodRow.card : ℝ) = (2 : ℝ) ^ m := by
      have hnat : FailRow.card + GoodRow.card = 2 ^ m := by
        have hcomp : FailRow = GoodRowᶜ := by ext s; simp [FailRow, GoodRow]
        rw [hcomp, Finset.card_compl, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have hle : GoodRow.card ≤ 2 ^ m := by
          have := Finset.card_le_univ GoodRow
          simpa [Fintype.card_pi, Fintype.card_bool] using this
        omega
      exact_mod_cast hnat
    have hfail_ratio : (FailRow.card : ℝ) / (2 : ℝ) ^ m ≤ Real.exp (-Real.sqrt ((k : ℝ) / (d : ℝ)) / 2) := by
      have h1 : (FailRow.card : ℝ) / (2 : ℝ) ^ m ≤ 1 - Real.sqrt ((k : ℝ) / (d : ℝ)) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h2 := Real.add_one_le_exp (-Real.sqrt ((k : ℝ) / (d : ℝ)) / 2)
      linarith
    rw [hcard_bad, hcardΩ_eq, ← div_pow]
    calc ((FailRow.card : ℝ) / (2 : ℝ) ^ m) ^ drem
        ≤ (Real.exp (-Real.sqrt ((k : ℝ) / (d : ℝ)) / 2)) ^ drem :=
          pow_le_pow_left₀ (by positivity) hfail_ratio drem
      _ = Real.exp ((drem : ℝ) * (-Real.sqrt ((k : ℝ) / (d : ℝ)) / 2)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          have hrt_eq : (d : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ)) = Real.sqrt ((k : ℝ) * (d : ℝ)) := by
            have hrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            calc (d : ℝ) * Real.sqrt ((k : ℝ) / (d : ℝ))
                = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (Real.sqrt (k : ℝ) / Real.sqrt (d : ℝ)) := by
                  rw [Real.mul_self_sqrt hd_pos.le, Real.sqrt_div (Nat.cast_nonneg k)]
              _ = Real.sqrt (k : ℝ) * Real.sqrt (d : ℝ) := by field_simp
              _ = Real.sqrt ((k : ℝ) * (d : ℝ)) := (Real.sqrt_mul (Nat.cast_nonneg k) (d : ℝ)).symm
          have hdrem_r : (d : ℝ) / 2 ≤ (drem : ℝ) := by
            have : (d : ℝ) ≤ 2 * (drem : ℝ) := by exact_mod_cast hdrem_ge
            linarith
          have hmul := mul_le_mul_of_nonneg_right hdrem_r (Real.sqrt_nonneg ((k : ℝ) / (d : ℝ)))
          linarith
  let BadK : ℕ → Finset Ω := fun k => (Xset k).biUnion (fun x => BadR k x)
  let AllBad : Finset Ω := Kset.biUnion BadK
  have hper_k : ∀ k ∈ Kset, ((BadK k).card : ℝ) / cardΩ ≤ Real.exp (-2 * (k : ℝ)) := by
    intro k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_le : 2 * k ≤ m := by have := (Finset.mem_Icc.mp hk_mem.1).2; omega
    have h1 : ((BadK k).card : ℝ) / cardΩ ≤
        ((Xset k).card : ℝ) * Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) := by
      have hn : ((BadK k).card : ℝ) ≤ ∑ x ∈ Xset k, ((BadR k x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc ((BadK k).card : ℝ) / cardΩ
          ≤ (∑ x ∈ Xset k, ((BadR k x).card : ℝ)) / cardΩ := div_le_div_of_nonneg_right hn hcardΩ_pos.le
        _ = ∑ x ∈ Xset k, ((BadR k x).card : ℝ) / cardΩ := Finset.sum_div ..
        _ ≤ ∑ _x ∈ Xset k, Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) :=
            Finset.sum_le_sum fun x hx => hbad_single k hk x hx
        _ = ((Xset k).card : ℝ) * Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) := by simp
    have hX_le : ((Xset k).card : ℝ) ≤ (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k :=
      (card_count_vectors_le (by omega)).trans (choose_le_two_exp_pow hk1 (by omega) (by omega))
    have hdk_ge : 8192 ≤ (d : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hk1)]
      exact_mod_cast (show 8192 * k ≤ d by omega)
    have hlog_bd := log_two_exp_add_two_le_quarter_sqrt hdk_ge
    have hpow_eq : (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k =
        Real.exp ((k : ℝ) * Real.log (2 * Real.exp 1 * ((d : ℝ) / (k : ℝ)))) := by
      have harg : 2 * Real.exp 1 * (d : ℝ) / (k : ℝ) = 2 * Real.exp 1 * ((d : ℝ) / (k : ℝ)) := by ring
      rw [harg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hrt_mul : (k : ℝ) * Real.sqrt ((d : ℝ) / (k : ℝ)) = Real.sqrt ((k : ℝ) * (d : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      calc (k : ℝ) * Real.sqrt ((d : ℝ) / (k : ℝ))
          = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (Real.sqrt (d : ℝ) / Real.sqrt (k : ℝ)) := by
            rw [Real.mul_self_sqrt hk_pos.le, Real.sqrt_div (Nat.cast_nonneg d)]
        _ = Real.sqrt (k : ℝ) * Real.sqrt (d : ℝ) := by field_simp
        _ = Real.sqrt ((k : ℝ) * (d : ℝ)) := (Real.sqrt_mul (Nat.cast_nonneg k) (d : ℝ)).symm
    calc ((BadK k).card : ℝ) / cardΩ
        ≤ (2 * Real.exp 1 * (d : ℝ) / (k : ℝ)) ^ k * Real.exp (-Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) :=
          h1.trans (mul_le_mul_of_nonneg_right hX_le (Real.exp_pos _).le)
      _ = Real.exp ((k : ℝ) * Real.log (2 * Real.exp 1 * ((d : ℝ) / (k : ℝ))) -
            Real.sqrt ((k : ℝ) * (d : ℝ)) / 4) := by
          rw [hpow_eq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * (k : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg k)
          linarith
  have hAllBad_lt : (AllBad.card : ℝ) < cardΩ := by
    have h1 : ((AllBad.card : ℝ) / cardΩ) ≤ ∑ k ∈ Kset, ((BadK k).card : ℝ) / cardΩ := by
      have hn : (AllBad.card : ℝ) ≤ ∑ k ∈ Kset, ((BadK k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hn hcardΩ_pos.le
    have h2 : ∑ k ∈ Kset, ((BadK k).card : ℝ) / cardΩ ≤
        ∑ k ∈ Finset.Icc 1 (m / 2), (Real.exp (-2)) ^ k := by
      calc ∑ k ∈ Kset, ((BadK k).card : ℝ) / cardΩ
          ≤ ∑ k ∈ Kset, Real.exp (-2 * (k : ℝ)) := Finset.sum_le_sum hper_k
        _ ≤ ∑ k ∈ Finset.Icc 1 (m / 2), Real.exp (-2 * (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
        _ = ∑ k ∈ Finset.Icc 1 (m / 2), (Real.exp (-2)) ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_m2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have hgeom := sum_Icc_pow_le (Real.exp_pos (-2)).le (by linarith) (m / 2)
    have hlt1 : Real.exp (-2) / (1 - Real.exp (-2)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hratio_lt1 : (AllBad.card : ℝ) / cardΩ < 1 := by linarith
    rwa [div_lt_one hcardΩ_pos] at hratio_lt1
  have hnot_univ : AllBad ≠ Finset.univ := fun heq => by
    have : (AllBad.card : ℝ) = cardΩ := by rw [heq]; simp [cardΩ]
    linarith
  obtain ⟨R, hR_not_bad⟩ : ∃ R : Ω, R ∉ AllBad := by
    by_contra hall; push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨R, fun k hk1 hk_le hka x hx_sum => ?_⟩
  have hk_mem : k ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hka⟩
  let xFin : Fin m → Fin (k + 1) := fun j =>
    ⟨x j, Nat.lt_succ_of_le (by
      rw [← hx_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  have hx_mem : xFin ∈ Xset k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sum⟩
  have hR_not : R ∉ BadR k xFin := fun hmem =>
    hR_not_bad (Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_biUnion.mpr ⟨xFin, hx_mem, hmem⟩⟩)
  simp only [BadR, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hR_not
  exact hR_not

/-! ### Proof of Gate 06 (`SpecGate.cyclicIntervalsLower`) -/

/-- **Gate 06 (`SpecGate.cyclicIntervalsLower`)**: unconditional proof! -/
theorem thm_cyclicIntervalsLower : SpecGate.cyclicIntervalsLower := by
  let c : ℝ := 1 / 40000
  let γ : ℝ := 1 / 1048576
  have hc_pos : 0 < c := by positivity
  have hγ_pos : 0 < γ := by positivity
  -- Prove the general L-set part first, then specialize to L = Finset.Ico 1 n!
  have hgeneral :
      ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
        ∀ L : Finset ℕ, (∀ k ∈ L, 1 ≤ k ∧ k < n) → (L.card : ℝ) ≤ Real.exp (γ * (d : ℝ)) →
          ∃ v : Fin n → Fin d → ℝ,
            (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
            ∀ k ∈ L, ∀ S : Finset (Fin n), S.card = k →
              c * SpecDefs.intervalProfile d (min k (min (n - k) d)) ≤ ‖∑ j ∈ S, v j‖ := by
    intro d n hd hn L hL_mem hL_card
    -- Replace L by folded set L' = image of L under k ↦ min k (n - k)
    let L' : Finset ℕ := L.image (fun k => min k (n - k))
    have hL'_card : L'.card ≤ L.card := Finset.card_image_le
    have hL'_mem : ∀ k ∈ L', 1 ≤ k ∧ 2 * k ≤ n := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
      have := hL_mem k0 hk0
      omega
    -- Complementation helper: suffices to bound all k ∈ L'
    suffices hfolded : ∃ v : Fin n → Fin d → ℝ,
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
        ∀ k ∈ L', ∀ S : Finset (Fin n), S.card = k →
          c * SpecDefs.intervalProfile d (min k d) ≤ ‖∑ j ∈ S, v j‖ by
      obtain ⟨v, hv_cube, hv_sum, hv_low⟩ := hfolded
      refine ⟨v, hv_cube, hv_sum, fun k hk S hScard => ?_⟩
      let k' := min k (n - k)
      have hk'_mem : k' ∈ L' := Finset.mem_image.mpr ⟨k, hk, rfl⟩
      have hmin_eq : min k (min (n - k) d) = min k' d := by dsimp only [k']; omega
      rw [hmin_eq]
      by_cases hle : k ≤ n - k
      · have hk'_eq : k' = k := min_eq_left hle
        rw [hk'_eq] at hk'_mem ⊢
        exact hv_low k hk'_mem S hScard
      · have hk'_eq : k' = n - k := min_eq_right (by omega)
        have hcomp_sum : ∑ j ∈ Sᶜ, v j = -(∑ j ∈ S, v j) := by
          have hadd := Finset.sum_add_sum_compl S v
          rw [hv_sum] at hadd
          exact eq_neg_of_add_eq_zero_right hadd
        have hcomp_card : Sᶜ.card = k' := by
          rw [Finset.card_compl, Fintype.card_fin, hScard, hk'_eq]
        have hlow := hv_low k' hk'_mem Sᶜ hcomp_card
        rwa [hcomp_sum, norm_neg] at hlow
    -- Split into bounded dimension (d < 8192) vs large dimension (d ≥ 8192)
    by_cases hd_small : d < 8192
    · -- Bounded dimension: exp(γ d) < 2, so L'.card ≤ 1
      have hL'_le1 : L'.card ≤ 1 := by
        have hgd : γ * (d : ℝ) < 1 / 2 := by
          dsimp only [γ]
          have : (d : ℝ) < 8192 := by exact_mod_cast hd_small
          linarith
        have hexp_lt2 : Real.exp (γ * (d : ℝ)) < 2 := by
          have h1 : Real.exp (γ * (d : ℝ)) < Real.exp ((1 : ℝ) / 2) := Real.exp_lt_exp.mpr hgd
          have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
            have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
              rw [← Real.exp_nat_mul]
              have : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
              rw [this]; linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
          linarith
        have hcard_lt2 : (L'.card : ℝ) < 2 := by
          have : (L'.card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hL'_card
          linarith
        have hnat_lt2 : L'.card < 2 := by exact_mod_cast hcard_lt2
        omega
      by_cases hL'_empty : L' = ∅
      · refine ⟨fun _ _ => 0, fun _ _ => ⟨by norm_num, by norm_num⟩, by ext i; simp, fun k hk => by simp [hL'_empty] at hk⟩
      · have hcard1 : L'.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL'_empty)
          omega
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard1
        have hk_prop := hL'_mem k (by rw [hk_eq]; exact Finset.mem_singleton_self k)
        let a : ℕ := n / (2 * k)
        have ha_ge1 : 1 ≤ a := Nat.div_pos (by omega) (by omega)
        have ha_le_n : a ≤ n := by
          have : a * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
          nlinarith
        have hka_hi : 2 * k * a ≤ n := by
          have h1 : a * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
          linarith [show 2 * k * a = a * (2 * k) by ring]
        have hka_lo : n ≤ 4 * k * a := by
          have hlt := Nat.lt_div_mul_add (a := n) (b := 2 * k) (by omega)
          change n < a * (2 * k) + 2 * k at hlt
          nlinarith [ha_ge1]
        -- v j = (1_{j < a} - a / n) • e_0
        let v : Fin n → Fin d → ℝ := fun j i =>
          if i.1 = 0 then (if j.1 < a then (1 : ℝ) else 0) - (a : ℝ) / (n : ℝ) else 0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        refine ⟨v, ?_, ?_, ?_⟩
        · intro j i
          dsimp only [v]
          split_ifs with hi hj
          · have han : (a : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast ha_le_n
            have h0 : 0 ≤ (a : ℝ) / (n : ℝ) := by positivity
            exact ⟨by linarith, by linarith⟩
          · have han : (a : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast ha_le_n
            have h0 : 0 ≤ (a : ℝ) / (n : ℝ) := by positivity
            exact ⟨by linarith, by linarith⟩
          · exact ⟨by norm_num, by norm_num⟩
        · ext i
          rw [Finset.sum_apply, Pi.zero_apply]
          dsimp only [v]
          split_ifs with hi
          · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_boole]
            have hcnt : (Finset.univ.filter (fun j : Fin n => j.1 < a)).card = a := by
              have hbij : (Finset.univ.filter (fun j : Fin n => j.1 < a)).card = (Finset.range a).card := by
                refine Finset.card_bij (fun j _ => j.1)
                  (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢; exact hj)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun x hx => ⟨⟨x, by simp only [Finset.mem_range] at hx; omega⟩, by simp at hx ⊢; exact hx, rfl⟩)
              rw [hbij, Finset.card_range]
            rw [hcnt]
            have : (n : ℝ) * ((a : ℝ) / (n : ℝ)) = (a : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
            linarith
          · simp
        · intro k' hk' S hScard
          have hk'_eq : k' = k := Finset.mem_singleton.mp (by rwa [hk_eq] at hk')
          rw [hk'_eq] at hScard ⊢
          have hcoord0 : |(∑ j ∈ S, v j) ⟨0, hd⟩| ≥ 1 / 4 := by
            rw [Finset.sum_apply]
            have hsum0 : ∑ j ∈ S, v j ⟨0, hd⟩ =
                ((S.filter (fun j : Fin n => j.1 < a)).card : ℝ) - (k : ℝ) * ((a : ℝ) / (n : ℝ)) := by
              dsimp only [v]
              simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul,
                Finset.sum_boole]
            rw [hsum0]
            let xN : ℕ := (S.filter (fun j : Fin n => j.1 < a)).card
            change |(xN : ℝ) - (k : ℝ) * ((a : ℝ) / (n : ℝ))| ≥ 1 / 4
            have hlo : (1 : ℝ) / 4 ≤ (k : ℝ) * ((a : ℝ) / (n : ℝ)) := by
              rw [mul_div_assoc', le_div_iff₀ hn_pos]
              have : (n : ℝ) ≤ 4 * (k : ℝ) * (a : ℝ) := by exact_mod_cast hka_lo
              linarith
            have hhi : (k : ℝ) * ((a : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
              rw [mul_div_assoc', div_le_iff₀ hn_pos]
              have : 2 * (k : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hka_hi
              linarith
            by_cases hx0 : xN = 0
            · rw [hx0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
              exact hlo
            · have hx1 : (1 : ℝ) ≤ (xN : ℝ) := by exact_mod_cast (show 1 ≤ xN by omega)
              rw [abs_of_nonneg (by linarith)]
              linarith
          have hnorm_ge : (1 : ℝ) / 4 ≤ ‖∑ j ∈ S, v j‖ := by
            have h1 : |(∑ j ∈ S, v j) ⟨0, hd⟩| ≤ ‖∑ j ∈ S, v j‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (∑ j ∈ S, v j) ⟨0, hd⟩
            linarith
          have hF_le : SpecDefs.intervalProfile d (min k d) ≤ 100 := by
            have hmono := intervalProfile_mono (Nat.min_le_right k d) le_rfl
            rw [intervalProfile_self hd] at hmono
            have hrt : Real.sqrt (d : ℝ) ≤ 100 := by
              have hsq : (Real.sqrt (d : ℝ)) ^ 2 ≤ 100 ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg d)]
                have : (d : ℝ) ≤ 8192 := by exact_mod_cast hd_small.le
                linarith
              nlinarith [Real.sqrt_nonneg (d : ℝ)]
            exact hmono.trans hrt
          dsimp only [c]
          linarith
    · -- Large dimension d ≥ 8192: Sylvester rows + count-splitting + random remaining rows!
      have hd_big : 8192 ≤ d := by omega
      let q : ℕ := Nat.log 2 (d / 4096)
      let m : ℕ := 2 ^ q
      have hq_ge1 : 1 ≤ q := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
      have hm_ge2 : 2 ≤ m := by
        have : 2 ^ 1 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_ge1
        dsimp only [m]; omega
      have hm_le : 4096 * m ≤ d := by
        have h1 : m ≤ d / 4096 := Nat.pow_log_le_self 2 (by omega)
        have h2 := Nat.div_mul_le_self d 4096
        omega
      have hm_gt : d < 8192 * m := by
        have hlt : d / 4096 < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d / 4096)
        have hdiv := Nat.lt_div_mul_add (a := d) (b := 4096) (by decide)
        dsimp only [m] at hlt ⊢
        rw [pow_succ] at hlt
        omega
      let r : ℕ := m / 2
      have h2r : m = 2 * r := by
        have hpow : m = 2 * 2 ^ (q - 1) := by
          dsimp only [m]; conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
          exact mul_comm _ _
        dsimp only [r]; omega
      have hr1 : 1 ≤ r := by omega
      -- Step A: choose counts a : Fin m → ℕ summing to n
      have hcounts : ∃ a : Fin m → ℕ,
          (∑ j : Fin m, a j = n) ∧
          ((n ≤ m ∧ ∀ j : Fin m, a j ≤ 1) ∨
           (m < n ∧ (∀ j : Fin m, a j * m ≤ 3 * n) ∧
             ∀ k ∈ L', m / 6 < k → (r : ℝ) / 8 ≤
               ((Finset.univ.filter (fun i : Fin r =>
                 n ≤ 48 * min ((a ⟨2 * i.1, by omega⟩ * k) % n)
                   (n - (a ⟨2 * i.1, by omega⟩ * k) % n))).card : ℝ))) := by
        by_cases hnm : n ≤ m
        · let a : Fin m → ℕ := fun j => if j.1 < n then 1 else 0
          refine ⟨a, ?_, Or.inl ⟨hnm, fun j => by dsimp only [a]; split_ifs <;> omega⟩⟩
          dsimp only [a]
          rw [Finset.sum_boole, Nat.cast_id]
          have hbij : (Finset.univ.filter (fun j : Fin m => j.1 < n)).card = (Finset.range n).card := by
            refine Finset.card_bij (fun j _ => j.1)
              (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢; exact hj)
              (fun _ _ _ _ h => Fin.ext h)
              (fun x hx => ⟨⟨x, by simp only [Finset.mem_range] at hx; omega⟩, by simp at hx ⊢; exact hx, rfl⟩)
          rw [hbij, Finset.card_range]
        · have hnm_lt : m < n := by omega
          let Lbig : Finset ℕ := L'.filter (fun k => m / 6 < k)
          have hLbig_card : (Lbig.card : ℝ) < Real.exp ((m / 2 : ℕ) / (32 : ℝ)) := by
            have h1 : (Lbig.card : ℝ) ≤ (L.card : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hL'_card
            have hgd_lt : γ * (d : ℝ) < ((m / 2 : ℕ) : ℝ) / 32 := by
              dsimp only [γ]
              have hdm : (d : ℝ) < 16384 * ((m / 2 : ℕ) : ℝ) := by
                have : d < 16384 * r := by omega
                exact_mod_cast this
              linarith
            exact lt_of_le_of_lt (h1.trans hL_card) (Real.exp_lt_exp.mpr hgd_lt)
          obtain ⟨a, ha_sum, ha_le, ha_good⟩ :=
            exists_good_counts ⟨r, hr1, h2r⟩ hnm_lt Lbig
              (fun k hk => ⟨(Finset.mem_filter.mp hk).2, (hL'_mem k (Finset.mem_filter.mp hk).1).2⟩)
              hLbig_card
          exact ⟨a, ha_sum, Or.inr ⟨hnm_lt, ha_le, fun k hk hbig =>
            ha_good k (Finset.mem_filter.mpr ⟨hk, hbig⟩)⟩⟩
      obtain ⟨a, ha_sum, ha_cases⟩ := hcounts
      -- Step B: choose the remaining d - m rows
      obtain ⟨R, hR⟩ := exists_remaining_rows hn hm_ge2 hm_le a
      -- Build the d × m sign matrix A: Sylvester in first m rows, R in remaining d - m rows
      let A : Fin d → Fin m → ℝ := fun i j =>
        if hi : i.1 < m then sylvester q ⟨i.1, hi⟩ j
        else signOfBool (R ⟨i.1 - m, by omega⟩ j)
      have hA_sign : ∀ i j, A i j = 1 ∨ A i j = -1 := fun i j => by
        dsimp only [A]; split_ifs with hi
        · exact sylvester_isSign q ⟨i.1, hi⟩ j
        · exact signOfBool_isSign _
      -- Expand counts a into an n-element index assignment idx : Fin n → Fin m
      obtain ⟨idx0, hidx0⟩ := exists_list_with_counts a
      let idx : Fin n → Fin m := fun s => idx0 (Fin.cast ha_sum.symm s)
      have hidx_cnt : ∀ j : Fin m, (Finset.univ.filter (fun s : Fin n => idx s = j)).card = a j := by
        intro j
        have hbij : (Finset.univ.filter (fun s : Fin n => idx s = j)).card =
            (Finset.univ.filter (fun s : Fin (∑ l : Fin m, a l) => idx0 s = j)).card := by
          refine Finset.card_bij (fun s _ => Fin.cast ha_sum.symm s)
            (fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hs ⊢; exact hs)
            (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun s hs => ⟨Fin.cast ha_sum s, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hs ⊢
              simpa using hs, by ext; rfl⟩)
        rw [hbij, hidx0 j]
      -- Define centered halved zero-sum cube family v_s = (1/2) (col_{idx s} - mean)
      let col : Fin m → Fin d → ℝ := fun j i => A i j
      let mean : Fin d → ℝ := fun i => (1 / (n : ℝ)) * ∑ j : Fin m, (a j : ℝ) * A i j
      let v : Fin n → Fin d → ℝ := fun s i => (1 / 2 : ℝ) * (A i (idx s) - mean i)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hv_cube : ∀ s i, v s i ∈ Set.Icc (-1 : ℝ) 1 := fun s i => by
        have hAabs : |A i (idx s)| ≤ 1 := by rcases hA_sign i (idx s) with h | h <;> simp [h]
        have hmean_abs : |mean i| ≤ 1 := by
          dsimp only [mean]
          rw [abs_mul, abs_of_pos (by positivity)]
          calc (1 / (n : ℝ)) * |∑ j : Fin m, (a j : ℝ) * A i j|
              ≤ (1 / (n : ℝ)) * ∑ j : Fin m, |(a j : ℝ) * A i j| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ = (1 / (n : ℝ)) * ∑ j : Fin m, (a j : ℝ) := by
                congr 1; refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                rcases hA_sign i j with h | h <;> simp [h]
            _ = 1 := by rw [← Nat.cast_sum, ha_sum]; field_simp
        dsimp only [v]
        have htri : |(1 / 2 : ℝ) * (A i (idx s) - mean i)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          have := abs_sub (A i (idx s)) (mean i)
          linarith
        exact abs_le.mp htri
      have hv_sum : ∑ s : Fin n, v s = 0 := by
        ext i
        rw [Finset.sum_apply, Pi.zero_apply]
        dsimp only [v]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hsumA : ∑ s : Fin n, A i (idx s) = ∑ j : Fin m, (a j : ℝ) * A i j := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ s ∈ Finset.univ.filter (fun s => idx s = j), A i (idx s) =
              ∑ _s ∈ Finset.univ.filter (fun s => idx s = j), A i j :=
            Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
          rw [hconst, Finset.sum_const, hidx_cnt j, nsmul_eq_mul]
        rw [hsumA]
        dsimp only [mean]
        rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul, sub_self, mul_zero]
      refine ⟨v, hv_cube, hv_sum, fun k hk S hScard => ?_⟩
      -- Express ∑_{s ∈ S} v s in terms of type counts x j = #{s ∈ S | idx s = j}
      let x : Fin m → ℕ := fun j => (S.filter (fun s => idx s = j)).card
      have hx_sum : ∑ j : Fin m, x j = k := by
        dsimp only [x]
        rw [← Finset.card_biUnion]
        · rw [show Finset.univ.biUnion (fun j : Fin m => S.filter (fun s => idx s = j)) = S from by
            ext s; simp]
          exact hScard
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun s h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      let y : Fin m → ℝ := fun j => (x j : ℝ) - ((k : ℝ) / (n : ℝ)) * (a j : ℝ)
      have hS_coord : ∀ i : Fin d, (∑ s ∈ S, v s) i = (1 / 2 : ℝ) * ∑ j : Fin m, A i j * y j := fun i => by
        rw [Finset.sum_apply]
        dsimp only [v]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]
        have h1 : ∑ s ∈ S, A i (idx s) = ∑ j : Fin m, A i j * (x j : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := idx) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ s ∈ S.filter (fun s => idx s = j), A i (idx s) =
              ∑ _s ∈ S.filter (fun s => idx s = j), A i j :=
            Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [h1]
        dsimp only [mean, y]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      -- Split into small k (handled by remaining rows R) vs large k (handled by Sylvester rows)
      have hsmall_branch : (2 * k ≤ m ∧ ∀ j : Fin m, 2 * k * a j ≤ n) →
          c * SpecDefs.intervalProfile d (min k d) ≤ ‖∑ s ∈ S, v s‖ := by
        rintro ⟨h2km, hka⟩
        have hk1 : 1 ≤ k := (hL'_mem k hk).1
        obtain ⟨row, hrow⟩ := hR k hk1 h2km hka x hx_sum
        let i : Fin d := ⟨m + row.1, by omega⟩
        have hi_ge : ¬ i.1 < m := by dsimp only [i]; omega
        have hi_coord : (∑ s ∈ S, v s) i =
            (1 / 2 : ℝ) * ∑ j : Fin m, signOfBool (R row j) * y j := by
          rw [hS_coord i]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [A]
          rw [dite_eq_right hi_ge]
          have hsub : (⟨i.1 - m, by omega⟩ : Fin (d - m)) = row := Fin.ext (by dsimp only [i]; omega)
          rw [hsub]
        have hnorm_ge : |(∑ s ∈ S, v s) i| ≤ ‖∑ s ∈ S, v s‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (∑ s ∈ S, v s) i
        have hmin_k : min k d = k := min_eq_left (by omega)
        rw [hmin_k]
        have hpos : 0 ≤ SpecDefs.intervalProfile d k := intervalProfile_nonneg d k
        have hval_ge : SpecDefs.intervalProfile d k / 48 ≤ |(∑ s ∈ S, v s) i| := by
          rw [hi_coord, abs_of_nonneg (by linarith)]
          linarith
        dsimp only [c]
        linarith
      rcases ha_cases with ⟨hnm, ha1⟩ | ⟨hnm_lt, ha_le, ha_good⟩
      · -- Case n ≤ m: every k ∈ L' satisfies 2 k ≤ n ≤ m and 2 k a_j ≤ 2 k ≤ n
        apply hsmall_branch
        have h2kn := (hL'_mem k hk).2
        exact ⟨h2kn.trans hnm, fun j => by have := ha1 j; nlinarith⟩
      · -- Case m < n: split on k ≤ m / 6 vs m / 6 < k
        by_cases hk_small : k ≤ m / 6
        · apply hsmall_branch
          refine ⟨by omega, fun j => ?_⟩
          have h1 := ha_le j
          have h2 : 6 * k ≤ m := by omega
          nlinarith
        · -- Large k > m / 6: use Sylvester orthogonality on the first m rows!
          have hk_big : m / 6 < k := by omega
          have hgood_cnt := ha_good k hk hk_big
          -- Orthogonality: ∑_{i < m} (∑_j sylvester i j * y j)^2 = m * ∑_j (y j)^2
          have horth_sum : ∑ i : Fin m, (∑ j : Fin m, sylvester q i j * y j) ^ 2 =
              (m : ℝ) * ∑ j : Fin m, (y j) ^ 2 := by
            have hexp : ∀ i : Fin m, (∑ j : Fin m, sylvester q i j * y j) ^ 2 =
                ∑ j₁ : Fin m, ∑ j₂ : Fin m, (sylvester q i j₁ * sylvester q i j₂) * (y j₁ * y j₂) := fun i => by
              rw [sq, Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            simp_rw [hexp]
            rw [Finset.sum_comm]
            have hswap : ∑ j₁ : Fin m, ∑ i : Fin m, ∑ j₂ : Fin m,
                  (sylvester q i j₁ * sylvester q i j₂) * (y j₁ * y j₂) =
                ∑ j₁ : Fin m, ∑ j₂ : Fin m,
                  (∑ i : Fin m, sylvester q i j₁ * sylvester q i j₂) * (y j₁ * y j₂) :=
              Finset.sum_congr rfl fun j₁ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j₂ _ => (Finset.sum_mul ..).symm
            rw [hswap]
            have horth : ∀ j₁ j₂ : Fin m,
                ∑ i : Fin m, sylvester q i j₁ * sylvester q i j₂ =
                  if j₁ = j₂ then (m : ℝ) else 0 := fun j₁ j₂ => by
              simpa [m, Nat.cast_pow, Nat.cast_ofNat] using sylvester_orthog q j₁ j₂
            simp_rw [horth]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            have hrew : ∀ j₂ : Fin m, (if j₁ = j₂ then (m : ℝ) else 0) * (y j₁ * y j₂) =
                if j₂ = j₁ then (m : ℝ) * (y j₁) ^ 2 else 0 := fun j₂ => by
              by_cases h : j₂ = j₁
              · subst h; simp [sq]
              · simp [h, Ne.symm h]
            simp_rw [hrew]; simp
          -- Upper bound ∑_{i < m} (2 * (∑ v)_i)^2 ≤ m * (2 * ‖∑ v‖)^2
          have hupper_sq : (m : ℝ) * ∑ j : Fin m, (y j) ^ 2 ≤ (m : ℝ) * (2 * ‖∑ s ∈ S, v s‖) ^ 2 := by
            rw [← horth_sum]
            calc ∑ i : Fin m, (∑ j : Fin m, sylvester q i j * y j) ^ 2
                ≤ ∑ _i : Fin m, (2 * ‖∑ s ∈ S, v s‖) ^ 2 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hcoord := hS_coord ⟨i.1, by omega⟩
                  have hA_eq : ∑ j : Fin m, A ⟨i.1, by omega⟩ j * y j =
                      ∑ j : Fin m, sylvester q i j * y j :=
                    Finset.sum_congr rfl fun j _ => by dsimp only [A]; rw [dite_eq_left i.2]
                  rw [hA_eq] at hcoord
                  have habs : |∑ j : Fin m, sylvester q i j * y j| ≤ 2 * ‖∑ s ∈ S, v s‖ := by
                    have hnorm_i : |(∑ s ∈ S, v s) ⟨i.1, by omega⟩| ≤ ‖∑ s ∈ S, v s‖ := by
                      simpa [Real.norm_eq_abs] using norm_le_pi_norm (∑ s ∈ S, v s) ⟨i.1, by omega⟩
                    rw [hcoord, abs_mul, abs_of_pos (by norm_num)] at hnorm_i
                    linarith
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = (m : ℝ) * (2 * ‖∑ s ∈ S, v s‖) ^ 2 := by simp
          have hl2_le : ∑ j : Fin m, (y j) ^ 2 ≤ 4 * ‖∑ s ∈ S, v s‖ ^ 2 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            nlinarith
          -- Lower bound ∑_j (y j)^2 ≥ (r / 8) * (1 / 48)^2
          let G := Finset.univ.filter (fun i : Fin r =>
            n ≤ 48 * min ((a ⟨2 * i.1, by omega⟩ * k) % n) (n - (a ⟨2 * i.1, by omega⟩ * k) % n))
          have hl2_ge : ((r : ℝ) / 8) * ((1 : ℝ) / 48) ^ 2 ≤ ∑ j : Fin m, (y j) ^ 2 := by
            let emb : Fin r ↪ Fin m := ⟨fun i => ⟨2 * i.1, by omega⟩,
              fun i₁ i₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
            calc ((r : ℝ) / 8) * ((1 : ℝ) / 48) ^ 2
                ≤ (G.card : ℝ) * ((1 : ℝ) / 48) ^ 2 :=
                  mul_le_mul_of_nonneg_right hgood_cnt (by positivity)
              _ = ∑ _i ∈ G, ((1 : ℝ) / 48) ^ 2 := by simp
              _ ≤ ∑ i ∈ G, (y (emb i)) ^ 2 := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hres := (Finset.mem_filter.mp hi).2
                  have hd48' : (1 : ℝ) / 48 ≤ |y (emb i)| := by
                    have hraw := dist_int_of_residue hn hres (x (emb i) : ℤ)
                    have heq_y : |((x (emb i) : ℤ) : ℝ) - ((k : ℝ) / (n : ℝ)) * (a ⟨2 * i.1, by omega⟩ : ℝ)| = |y (emb i)| := by
                      dsimp only [y, emb]
                      rw [Int.cast_natCast]
                      rfl
                    exact heq_y ▸ hraw
                  rw [← sq_abs (y (emb i))]
                  exact pow_le_pow_left₀ (by positivity) hd48' 2
              _ = ∑ j ∈ G.map emb, (y j) ^ 2 := (Finset.sum_map G emb (fun j => (y j) ^ 2)).symm
              _ ≤ ∑ j : Fin m, (y j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          have hr_gt : (d : ℝ) / 16384 ≤ (r : ℝ) := by
            have : d ≤ 16384 * r := by omega
            have : (d : ℝ) ≤ 16384 * (r : ℝ) := by exact_mod_cast this
            linarith
          have hnorm_sq : (c * Real.sqrt (d : ℝ)) ^ 2 ≤ ‖∑ s ∈ S, v s‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            dsimp only [c]
            nlinarith
          have hnorm_ge_rt : c * Real.sqrt (d : ℝ) ≤ ‖∑ s ∈ S, v s‖ := by
            nlinarith [norm_nonneg (∑ s ∈ S, v s), show 0 ≤ c * Real.sqrt (d : ℝ) by positivity]
          have hF_le_rt : SpecDefs.intervalProfile d (min k d) ≤ Real.sqrt (d : ℝ) := by
            rw [← intervalProfile_self hd]
            exact intervalProfile_mono (Nat.min_le_right k d) le_rfl
          nlinarith [hc_pos]
  -- Combine general L-set statement with specialization L = Finset.Ico 1 n!
  refine ⟨c, γ, hc_pos, hγ_pos, hgeneral, fun d n hd hn hn_exp => ?_⟩
  let L : Finset ℕ := Finset.Ico 1 n
  have hL_mem : ∀ k ∈ L, 1 ≤ k ∧ k < n := fun k hk => Finset.mem_Ico.mp hk
  have hL_card : (L.card : ℝ) ≤ Real.exp (γ * (d : ℝ)) := by
    have hc : L.card ≤ n := by simp [L]
    exact (by exact_mod_cast hc : (L.card : ℝ) ≤ (n : ℝ)).trans hn_exp
  obtain ⟨v, hv_cube, hv_sum, hv_low⟩ := hgeneral d n hd hn L hL_mem hL_card
  exact ⟨v, hv_cube, hv_sum, fun k hk1 hkn S hS => hv_low k (Finset.mem_Ico.mpr ⟨hk1, hkn⟩) S hS⟩

/-! ### Proof of Gate 07 (`SpecGate.cyclicIntervalsExpLimit`) -/

/-- **Gate 07 (`SpecGate.cyclicIntervalsExpLimit`)**: unconditional proof via Corollary 2 +
cube grid packing! -/
theorem thm_cyclicIntervalsExpLimit : SpecGate.cyclicIntervalsExpLimit := by
  obtain ⟨_, C0, hC0_pos, horders⟩ := cor_sharp_orders
  intro η hη_pos
  let B : ℕ := Nat.ceil (2 * C0 / η) + 2
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
  let Cη : ℝ := Real.log (B : ℝ) + 2
  have hCη_pos : 0 < Cη := by
    have hlog_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    dsimp only [Cη]; linarith
  refine ⟨Cη, hCη_pos, fun d n hd hn v hv hsum hlow => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  by_cases hsmall : n < 2 * d
  · -- n < 2 d ≤ exp(2 d) ≤ exp(Cη d)
    have hd_exp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    have h2_exp : (2 : ℝ) ≤ Real.exp (d : ℝ) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        _ ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hd)
    have h2d_le : 2 * (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by
      have : Real.exp (2 * (d : ℝ)) = Real.exp (d : ℝ) * Real.exp (d : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      nlinarith
    have hn_r : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hsmall.le
    have hC2 : 2 * (d : ℝ) ≤ Cη * (d : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
      dsimp only [Cη]; nlinarith
    exact hn_r.trans (h2d_le.trans (Real.exp_le_exp.mpr hC2))
  · -- n ≥ 2 d: take N = n / d ≥ 2 prefixes of lengths j * d (0 ≤ j < N)
    obtain ⟨π, hπ⟩ := (horders d n hd hn v hv).1 hsum
    let N : ℕ := n / d
    have hN_ge2 : 2 ≤ N := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    let P : Fin N → Fin d → ℝ := fun j =>
      ∑ r : Fin (j.1 * d), v (π (Fin.castLE (by
        have h1 : j.1 * d ≤ N * d := Nat.mul_le_mul_right d j.2.le
        exact h1.trans (Nat.div_mul_le_self n d)) r))
    have hP_norm : ∀ j : Fin N, ‖P j‖ ≤ C0 * Real.sqrt (d : ℝ) := fun j =>
      hπ (j.1 * d) (by
        have h1 : j.1 * d ≤ N * d := Nat.mul_le_mul_right d j.2.le
        exact h1.trans (Nat.div_mul_le_self n d))
    -- Discretize [-C0 √d, C0 √d]^d into B^d cells of side η √d (actually < η √d via step = η √d / 2?
    -- Wait: with step = η √d, floor(x / (η √d)) equal implies |x - y| < η √d strictly!)
    let step : ℝ := η * Real.sqrt (d : ℝ)
    have hstep_pos : 0 < step := by positivity
    let R : ℝ := C0 * Real.sqrt (d : ℝ)
    have h2R_lt : 2 * R < (B : ℝ) * step := by
      dsimp only [B, R, step]
      have hceil := Nat.le_ceil (2 * C0 / η)
      have h1 : 2 * C0 / η < (B : ℝ) := by dsimp only [B]; push_cast; linarith
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      nlinarith
    let cell : Fin N → Fin d → Fin B := fun j i =>
      ⟨min (Int.toNat ⌊(P j i + R) / step⌋) (B - 1), by omega⟩
    -- Any two distinct j₁ ≠ j₂ have ‖P j₂ - P j₁‖ ≥ η √d = step, so cell is INJECTIVE!
    have hcell_inj : Function.Injective cell := by
      intro j₁ j₂ hce
      by_contra hne
      have hpair : ∃ a b : Fin N, a.1 < b.1 ∧ cell a = cell b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨j₁, j₂, hlt, hce⟩
        · exact ⟨j₂, j₁, hgt, hce.symm⟩
      obtain ⟨a, b, hab, hab_cell⟩ := hpair
      -- Build subset S = {π(r) | a * d ≤ r < b * d} of size k = (b - a) * d
      let k : ℕ := (b.1 - a.1) * d
      have hk_ge_d : d ≤ k := by
        dsimp only [k]
        have : 1 ≤ b.1 - a.1 := by omega
        nlinarith
      have hk_le_nd : k ≤ n - d := by
        have hba : b.1 - a.1 ≤ N - 1 := by omega
        have h1 : k ≤ (N - 1) * d := Nat.mul_le_mul_right d hba
        have h2 : N * d ≤ n := Nat.div_mul_le_self n d
        have h3 : (N - 1) * d + d = N * d := by
          have : N - 1 + 1 = N := by omega
          nlinarith
        omega
      let S : Finset (Fin n) := Finset.univ.filter (fun idx : Fin n =>
        a.1 * d ≤ (π.symm idx).1 ∧ (π.symm idx).1 < b.1 * d)
      have hS_card : S.card = k := by
        have hbij : S.card = (Finset.univ.filter (fun r : Fin n => a.1 * d ≤ r.1 ∧ r.1 < b.1 * d)).card := by
          refine Finset.card_bij (fun idx _ => π.symm idx)
            (fun idx hidx => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢; exact hidx)
            (fun _ _ _ _ h => π.symm.injective h)
            (fun r hr => ⟨π r, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; simpa using hr,
              π.symm_apply_apply r⟩)
        rw [hbij]
        have hcard2 : (Finset.univ.filter (fun r : Fin n => a.1 * d ≤ r.1 ∧ r.1 < b.1 * d)).card =
            (Finset.Ico (a.1 * d) (b.1 * d)).card := by
          have hbd_le : b.1 * d ≤ n := (Nat.mul_le_mul_right d b.2.le).trans (Nat.div_mul_le_self n d)
          refine Finset.card_bij (fun r _ => r.1)
            (fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hr ⊢; exact hr)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by simp only [Finset.mem_Ico] at hm; omega⟩, by simp at hm ⊢; exact hm, rfl⟩)
        rw [hcard2, Nat.card_Ico]
        dsimp only [k]; rw [Nat.sub_mul]
      have hS_sum : ∑ idx ∈ S, v idx = P b - P a := by
        have ha_le : a.1 * d ≤ n := (Nat.mul_le_mul_right d a.2.le).trans (Nat.div_mul_le_self n d)
        have hb_le : b.1 * d ≤ n := (Nat.mul_le_mul_right d b.2.le).trans (Nat.div_mul_le_self n d)
        have hPa : P a = ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < a.1 * d), v idx := by
          refine Finset.sum_bij (fun (r : Fin (a.1 * d)) _ => π (Fin.castLE ha_le r))
            (fun r _ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, Fin.val_castLE]
              exact r.2)
            (fun _ _ _ _ h => Fin.castLE_injective ha_le (π.injective h))
            (fun idx hidx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              refine ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, ?_⟩
              have hcast : Fin.castLE ha_le ⟨(π.symm idx).1, hidx⟩ = π.symm idx := Fin.ext rfl
              rw [hcast, Equiv.apply_symm_apply])
            (fun _ _ => rfl)
        have hPb : P b = ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < b.1 * d), v idx := by
          refine Finset.sum_bij (fun (r : Fin (b.1 * d)) _ => π (Fin.castLE hb_le r))
            (fun r _ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, Fin.val_castLE]
              exact r.2)
            (fun _ _ _ _ h => Fin.castLE_injective hb_le (π.injective h))
            (fun idx hidx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              refine ⟨⟨(π.symm idx).1, hidx⟩, Finset.mem_univ _, ?_⟩
              have hcast : Fin.castLE hb_le ⟨(π.symm idx).1, hidx⟩ = π.symm idx := Fin.ext rfl
              rw [hcast, Equiv.apply_symm_apply])
            (fun _ _ => rfl)
        have hadd : (∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < a.1 * d), v idx) +
            (∑ idx ∈ S, v idx) =
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => (π.symm idx).1 < b.1 * d), v idx := by
          rw [← Finset.sum_union]
          · congr 1; ext idx
            simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            have : a.1 * d ≤ b.1 * d := Nat.mul_le_mul_right d hab.le
            omega
          · rw [Finset.disjoint_left]
            intro idx h1 h2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
        rw [hPa, hPb]
        exact eq_sub_of_add_eq' hadd
      have hmin_d : min k (min (n - k) d) = d := by omega
      have hnorm_ge : step ≤ ‖P b - P a‖ := by
        have h1 := hlow k (by omega) (by omega) S hS_card
        rw [hS_sum, hmin_d, intervalProfile_self hd] at h1
        exact h1
      -- On the other hand, cell a = cell b implies |P b i - P a i| < step for EVERY i : Fin d!
      have hnorm_lt : ‖P b - P a‖ < step := by
        rw [pi_norm_lt_iff hstep_pos]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        have ha_abs : |P a i| ≤ R := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P a) i).trans (hP_norm a)
        have hb_abs : |P b i| ≤ R := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (P b) i).trans (hP_norm b)
        have ha_lo : 0 ≤ (P a i + R) / step := div_nonneg (by linarith [(abs_le.mp ha_abs).1]) hstep_pos.le
        have hb_lo : 0 ≤ (P b i + R) / step := div_nonneg (by linarith [(abs_le.mp hb_abs).1]) hstep_pos.le
        have ha_hi : (P a i + R) / step < (B : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]; linarith [(abs_le.mp ha_abs).2]
        have hb_hi : (P b i + R) / step < (B : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]; linarith [(abs_le.mp hb_abs).2]
        have hfa_nn : 0 ≤ ⌊(P a i + R) / step⌋ := Int.floor_nonneg.mpr ha_lo
        have hfb_nn : 0 ≤ ⌊(P b i + R) / step⌋ := Int.floor_nonneg.mpr hb_lo
        have hfa_lt : ⌊(P a i + R) / step⌋ < (B : ℤ) := Int.floor_lt.mpr ha_hi
        have hfb_lt : ⌊(P b i + R) / step⌋ < (B : ℤ) := Int.floor_lt.mpr hb_hi
        have hca : (cell a i).1 = Int.toNat ⌊(P a i + R) / step⌋ := by
          dsimp only [cell]; exact min_eq_left (by omega)
        have hcb : (cell b i).1 = Int.toNat ⌊(P b i + R) / step⌋ := by
          dsimp only [cell]; exact min_eq_left (by omega)
        have hfl_eq : ⌊(P a i + R) / step⌋ = ⌊(P b i + R) / step⌋ := by
          have hv := congrArg Fin.val (congrFun hab_cell i)
          rw [hca, hcb] at hv; omega
        have ha1 := Int.floor_le ((P a i + R) / step)
        have ha2 := Int.lt_floor_add_one ((P a i + R) / step)
        have hb1 := Int.floor_le ((P b i + R) / step)
        have hb2 := Int.lt_floor_add_one ((P b i + R) / step)
        rw [hfl_eq] at ha1 ha2
        have hdiff_lt1 : |(P b i - P a i) / step| < 1 := by
          have heq : (P b i - P a i) / step = (P b i + R) / step - (P a i + R) / step := by ring
          rw [heq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        rwa [abs_div, abs_of_pos hstep_pos, div_lt_one hstep_pos] at hdiff_lt1
      linarith
    -- Packing bound: N ≤ B^d, hence n < (N + 1) * d ≤ 2 d * B^d ≤ exp(Cη d)
    have hN_le : N ≤ B ^ d := by
      have := Fintype.card_le_of_injective cell hcell_inj
      simpa using this
    have hn_le : (n : ℝ) ≤ 2 * (d : ℝ) * (B : ℝ) ^ d := by
      have h1 : n < (N + 1) * d := by
        have := Nat.lt_div_mul_add (a := n) (b := d) hd
        rw [add_mul, one_mul]; exact this
      have h2 : N + 1 ≤ 2 * N := by omega
      have h3 : n ≤ 2 * d * B ^ d := by nlinarith
      exact_mod_cast h3
    have h2d_exp : 2 * (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by
      have hd_exp : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
      have h2_exp : (2 : ℝ) ≤ Real.exp (d : ℝ) := by
        calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          _ ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hd)
      have : Real.exp (2 * (d : ℝ)) = Real.exp (d : ℝ) * Real.exp (d : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; nlinarith
    have hB_exp : (B : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (B : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < B by omega))]
    calc (n : ℝ) ≤ 2 * (d : ℝ) * (B : ℝ) ^ d := hn_le
      _ ≤ Real.exp (2 * (d : ℝ)) * Real.exp ((d : ℝ) * Real.log (B : ℝ)) := by
          rw [← hB_exp]; exact mul_le_mul_of_nonneg_right h2d_exp (by positivity)
      _ = Real.exp (Cη * (d : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [Cη]; ring

/-! ### Proof of Gate 08 (`SpecGate.fixedLengthSteinitzOrder`) -/

/-- **Gate 08 (`SpecGate.fixedLengthSteinitzOrder`)**: unconditional proof! -/
theorem thm_fixedLengthSteinitzOrder : SpecGate.fixedLengthSteinitzOrder := by
  constructor
  · intro d _hd
    unfold SpecDefs.fixedLengthSteinitzConst
    have hzero : ∀ v : {v : Fin 1 → Fin d → ℝ //
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0)},
        Finset.univ.inf' ⟨Equiv.refl _, Finset.mem_univ _⟩
          (fun π : Equiv.Perm (Fin 1) =>
            Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
              (fun k : Fin 2 =>
                ‖∑ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖)) = 0 := by
      intro v
      have hv0 : v.1 0 = 0 := by simpa using v.2.2
      have hsup : ∀ π : Equiv.Perm (Fin 1),
          Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
            (fun k : Fin 2 =>
              ‖∑ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖) = 0 := fun π => by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun k _ => ?_
          have h0 : ∀ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j)) = 0 := fun j => by
            rw [Subsingleton.elim (π (Fin.castLE (Nat.le_of_lt_succ k.2) j)) 0, hv0]
          simp [h0]
        · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) (norm_nonneg _)
      simp [hsup]
    have hne : Nonempty {v : Fin 1 → Fin d → ℝ //
        (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0)} :=
      ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by simp⟩⟩⟩
    simp_rw [hzero]
    exact ciSup_const
  · obtain ⟨C, hC_pos, hupper⟩ := thm_cyclicIntervalsUpper
    obtain ⟨c, γ, hc_pos, hγ_pos, hlower, _⟩ := thm_cyclicIntervalsLower
    refine ⟨c, C, hc_pos, hC_pos, fun d n hd hn2 => ?_⟩
    have hn1 : 1 ≤ n := by omega
    unfold SpecDefs.fixedLengthSteinitzConst
    let VType := {v : Fin n → Fin d → ℝ // (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0)}
    let obj : VType → ℝ := fun v =>
      Finset.univ.inf' ⟨Equiv.refl _, Finset.mem_univ _⟩
        (fun π : Equiv.Perm (Fin n) =>
          Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
            (fun k : Fin (n + 1) =>
              ‖∑ j : Fin k.1, v.1 (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖))
    have hne : Nonempty VType :=
      ⟨⟨fun _ => 0, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, by ext i; simp⟩⟩⟩
    have hall_le : ∀ v : VType, obj v ≤ C * SpecDefs.intervalProfile d (min (n / 2) d) := by
      intro v
      obtain ⟨π, hπ⟩ := hupper d n hd hn1 v.1 v.2.1
      refine (Finset.inf'_le _ (Finset.mem_univ π)).trans ?_
      refine Finset.sup'_le _ _ fun k _ => ?_
      have hk_le : k.1 ≤ n := Nat.le_of_lt_succ k.2
      have h1 := hπ 0 k.1 hk_le
      have hsum_eq : (∑ j : Fin k.1,
          (v.1 (π ⟨(0 + j.1) % n, Nat.mod_lt _ hn1⟩) -
            ((1 : ℝ) / (n : ℝ)) • (∑ i : Fin n, v.1 i))) =
          ∑ j : Fin k.1, v.1 (π (Fin.castLE hk_le j)) := by
        rw [v.2.2, smul_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sub_zero]
        exact congrArg (fun idx => v.1 (π idx)) (Fin.ext (by
          dsimp only [Fin.val_castLE]
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]))
      rw [hsum_eq] at h1
      have hmono := intervalProfile_mono (show min k.1 (min (n - k.1) d) ≤ min (n / 2) d by omega)
        (Nat.min_le_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_left hmono hC_pos.le)
    have hbdd : BddAbove (Set.range obj) :=
      ⟨C * SpecDefs.intervalProfile d (min (n / 2) d), by rintro _ ⟨v, rfl⟩; exact hall_le v⟩
    change c * SpecDefs.intervalProfile d (min (n / 2) d) ≤ ⨆ v : VType, obj v ∧
      ⨆ v : VType, obj v ≤ C * SpecDefs.intervalProfile d (min (n / 2) d)
    constructor
    · -- Lower bound via L = {n / 2}
      let k0 : ℕ := n / 2
      have hk0_ge1 : 1 ≤ k0 := by dsimp only [k0]; omega
      have hk0_lt : k0 < n := by dsimp only [k0]; omega
      have hcard_le : (({k0} : Finset ℕ).card : ℝ) ≤ Real.exp (γ * (d : ℝ)) := by
        simp only [Finset.card_singleton, Nat.cast_one]
        exact Real.one_le_exp (by positivity)
      obtain ⟨v, hv_cube, hv_sum, hv_low⟩ :=
        hlower d n hd hn1 {k0} (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact ⟨hk0_ge1, hk0_lt⟩) hcard_le
      have hmin_eq : min k0 (min (n - k0) d) = min (n / 2) d := by dsimp only [k0]; omega
      have hinf_ge : c * SpecDefs.intervalProfile d (min (n / 2) d) ≤ obj ⟨v, hv_cube, hv_sum⟩ := by
        refine Finset.le_inf' _ _ fun π _ => ?_
        let k0Fin : Fin (n + 1) := ⟨k0, by omega⟩
        let f : Fin k0Fin.1 → Fin n := fun j => π (Fin.castLE (Nat.le_of_lt_succ k0Fin.2) j)
        have hf_inj : Function.Injective f := fun a b h =>
          Fin.castLE_injective (Nat.le_of_lt_succ k0Fin.2) (π.injective h)
        let S : Finset (Fin n) := Finset.univ.image f
        have hS_card : S.card = k0 := by
          dsimp only [S]
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have hS_sum : ∑ idx ∈ S, v idx = ∑ j : Fin k0Fin.1, v (f j) :=
          Finset.sum_image fun _ _ _ _ h => hf_inj h
        have h1 := hv_low k0 (Finset.mem_singleton_self k0) S hS_card
        rw [hmin_eq, hS_sum] at h1
        have hsup_le : ‖∑ j : Fin k0Fin.1, v (f j)‖ ≤
            Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
              (fun k : Fin (n + 1) =>
                ‖∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖) :=
          Finset.le_sup' (f := fun k : Fin (n + 1) =>
            ‖∑ j : Fin k.1, v (π (Fin.castLE (Nat.le_of_lt_succ k.2) j))‖)
            (Finset.mem_univ k0Fin)
        exact h1.trans hsup_le
      exact hinf_ge.trans (le_ciSup hbdd ⟨v, hv_cube, hv_sum⟩)
    · exact ciSup_le hall_le

end SharpSteinitz
