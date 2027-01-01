module

public import SharpSteinitz.Spec
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Section 5: Assigning Columns to Moving Targets (Lemmas 6 and 7)

Formalizes Section 5 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **Hilbert space of product-word rows** `PWord := ℕ+ × List ℕ+`, weight `pwordL (p, w) = p ∏_{l ∈ w} 4l`,
  summability `∑' α, (pwordL α)^{-2} < 3`, diagonal operator `G_{p,w} = 100 L^{-2}`, and Bessel
  orthonormal bound `∑ ‖G e_i‖^2 < 30000` (Section 5.1).
- **Endpoint rounding** (`endpoint_round`, Section 5.1): rounds any fractional choices `x ∈ [0,1]^S`
  to `{0,1}^S` with `‖G^{-1} y‖_2 ≤ 1`.
- **Shift operators `T_l`** and **transfer operators `R_J`** (Section 5.2, Equation (10)–(11)).
- **Shared priority bisection & direction-discarding core** (`priority_bisection_core`, Section 5.3):
  dyadic bisection maintaining active-space bounds `|⟪f, e⟫| ≤ h(f)` and discarded-direction bounds
  `|⟪u, e⟫| ≤ 8 h(u)`, producing terminal cells of size `≤ 20002`, distinct marks in `(0, 1)` drawn
  from a **fixed finite candidate set** avoiding any prescribed finite forbidden set `F` with mutual
  and endpoint separation `≥ 1 / (150000 n)`.
- **Lemma 6 (`lem_assign`, Simultaneous row bounds)**: Equation (9) under profile condition (8).
- **Lemma 7 (`lem_support`, Restriction to sublists)**: Equation (9) under localized profile
  condition (eq:support), together with the Lipschitz–oscillation interpolation bound (eq:oscillation)
  and automatic inheritance by arbitrary sublists.
-/

namespace SharpSteinitz

open scoped BigOperators RealInnerProductSpace ENNReal

/-! ### Part 1: Product-Word Index Type, Weights, and Summability -/

/-- Helper constructing `ℕ+` explicitly without leaking raw `{n // 0 < n}` subtype terms. -/
def mkPNat (l : ℕ) (hl : 0 < l) : ℕ+ := ⟨l, hl⟩

private lemma pnat_one_le (p : ℕ+) : (1 : ℝ) ≤ (p.1 : ℝ) := by
  exact_mod_cast (p.2 : 1 ≤ p.1)

private lemma prod_map_four_pos (w : List ℕ+) : 1 ≤ (w.map (fun l : ℕ+ => 4 * l.1)).prod := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha : 1 ≤ 4 * a.1 := by have := a.2; omega
    exact Nat.mul_pos ha ih

private lemma length_le_prod_map_four (w : List ℕ+) :
    w.length ≤ (w.map (fun l : ℕ+ => 4 * l.1)).prod := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    have ha : 4 ≤ 4 * a.1 := by have := a.2; omega
    have ht1 : 1 ≤ (t.map (fun l : ℕ+ => 4 * l.1)).prod := prod_map_four_pos t
    nlinarith

/-- Index `(p, w)` of a product row: `p : ℕ+` (row index) and `w : List ℕ+` (mask word). -/
abbrev PWord := ℕ+ × List ℕ+

/-- Weight `L(p, w) = p * ∏_{l ∈ w} (4 l)`. -/
def pwordL (α : PWord) : ℕ :=
  α.1.1 * (α.2.map (fun l : ℕ+ => 4 * l.1)).prod

lemma pwordL_pos (α : PWord) : 1 ≤ pwordL α := by
  rcases α with ⟨p, w⟩
  unfold pwordL
  have hp : 1 ≤ p.1 := p.2
  have hw : 1 ≤ (w.map (fun l : ℕ+ => 4 * l.1)).prod := by
    induction w with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      have ha : 1 ≤ 4 * a.1 := by have := a.2; omega
      exact Nat.mul_pos ha ih
  exact Nat.mul_pos hp hw

lemma pwordL_cons (p l : ℕ+) (w : List ℕ+) :
    pwordL (p, l :: w) = (4 * l.1) * pwordL (p, w) := by
  simp only [pwordL, List.map_cons, List.prod_cons]
  ring

lemma pwordL_nil (p : ℕ+) : pwordL (p, []) = p.1 := by
  simp [pwordL]

/-- Diagonal test weight `G_{p,w} = 100 * L(p,w)^{-2}`. -/
noncomputable def pwordG (α : PWord) : ℝ :=
  100 / ((pwordL α : ℝ) ^ 2)

lemma pwordG_pos (α : PWord) : 0 < pwordG α := by
  unfold pwordG
  have h1 : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
  positivity

lemma pwordG_le_hundred (α : PWord) : pwordG α ≤ 100 := by
  unfold pwordG
  have h1 : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
  have hsq : (1 : ℝ) ≤ (pwordL α : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (pwordL α : ℝ) ^ 2)]
  nlinarith

/-- Elementary telescoping bound: `∑_{k=1}^M 1/k^2 ≤ 2` for all `M : ℕ`. -/
lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (n : ℝ)⁻¹ := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; norm_num
          · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
            have hmem : r + 1 ∉ Finset.Icc 1 r := by simp
            have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert hmem]
            have hih := ihr hr1
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            have hstep : (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (r : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹ := by
              push_cast
              have h1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
              have hdiff : (r : ℝ)⁻¹ - ((r : ℝ) + 1)⁻¹ = ((r : ℝ) * ((r : ℝ) + 1))⁻¹ := by
                field_simp; ring
              rw [hdiff]
              exact inv_anti₀ (by positivity) (by nlinarith)
            linarith
      have h := htele (m + 1) (by omega)
      have hpos : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith

/-- Sum of `1/p^2` over any finite subset of `ℕ+` is at most `2`. -/
lemma sum_pnat_inv_sq_le_two (F : Finset ℕ+) :
    ∑ p ∈ F, ((p.1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
  let M : ℕ := F.sup (fun p => p.1)
  have hsub : F.image (fun p : ℕ+ => p.1) ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact Finset.mem_Icc.mpr ⟨p.2, Finset.le_sup (f := fun q : ℕ+ => q.1) hp⟩
  have hinj : Set.InjOn (fun p : ℕ+ => p.1) (F : Set ℕ+) := fun a _ b _ h => PNat.eq h
  calc ∑ p ∈ F, ((p.1 : ℝ) ^ 2)⁻¹
      = ∑ k ∈ F.image (fun p : ℕ+ => p.1), ((k : ℝ) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹)
          (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 := sum_inv_sq_Icc_le_two M

/-- Weight of a word `w : List ℕ+` in the `L^{-2}` sum: `∏_{l ∈ w} (4 l)^{-2}`. -/
noncomputable def wordInvSq (w : List ℕ+) : ℝ :=
  (w.map (fun l : ℕ+ => ((4 * l.1 : ℝ) ^ 2)⁻¹)).prod

lemma wordInvSq_nonneg (w : List ℕ+) : 0 ≤ wordInvSq w := by
  unfold wordInvSq
  exact List.prod_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
    positivity

lemma pwordL_inv_sq_eq (α : PWord) :
    ((pwordL α : ℝ) ^ 2)⁻¹ = ((α.1.1 : ℝ) ^ 2)⁻¹ * wordInvSq α.2 := by
  rcases α with ⟨p, w⟩
  unfold pwordL wordInvSq
  push_cast
  rw [mul_pow, mul_inv]
  congr 1
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    push_cast
    rw [mul_pow, mul_inv, ih]

/-- All words of exact length `k` with letters in `Finset.Icc 1 M` (represented as `List ℕ+`). -/
def wordsOfLen (M : ℕ) : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | k + 1 =>
    (Finset.Icc 1 M).attach.biUnion fun l =>
      (wordsOfLen M k).image (fun w => mkPNat l.1 (Finset.mem_Icc.mp l.2).1 :: w)

lemma mem_wordsOfLen {M k : ℕ} {w : List ℕ+} :
    w ∈ wordsOfLen M k ↔ w.length = k ∧ ∀ l ∈ w, l.1 ≤ M := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact h
  | succ k ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Subtype.exists]
    constructor
    · rintro ⟨l, hl, w', hw', rfl⟩
      obtain ⟨hlen, hle⟩ := ih.mp hw'
      refine ⟨by simp [hlen], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (Finset.mem_Icc.mp hl).2
      · exact hle a ha'
    · rintro ⟨hlen, hle⟩
      cases w with
      | nil => simp at hlen
      | cons a t =>
        have haM : a.1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨a.2, hle a (List.mem_cons_self ..)⟩
        have ht : t ∈ wordsOfLen M k :=
          ih.mpr ⟨by simpa using hlen, fun l hl => hle l (List.mem_cons_of_mem a hl)⟩
        exact ⟨a.1, haM, t, ht, congrArg (· :: t) (PNat.eq rfl)⟩

lemma sum_wordInvSq_wordsOfLen_le (M k : ℕ) :
    ∑ w ∈ wordsOfLen M k, wordInvSq w ≤ (1 / 8 : ℝ) ^ k := by
  induction k with
  | zero => simp [wordsOfLen, wordInvSq]
  | succ k ih =>
    have hdisj : Set.PairwiseDisjoint ((Finset.Icc 1 M).attach : Set {x // x ∈ Finset.Icc 1 M})
        (fun l => (wordsOfLen M k).image (fun w => mkPNat l.1 (Finset.mem_Icc.mp l.2).1 :: w)) := by
      intro a _ b _ hab
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hwa hwb
      rcases Finset.mem_image.mp hwa with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hwb with ⟨w₂, _, hEq⟩
      have hhead := (List.cons.inj hEq).1
      exact hab (Subtype.ext (congrArg PNat.val hhead).symm)
    rw [wordsOfLen, Finset.sum_biUnion hdisj]
    have hcons : ∀ (p : ℕ+) (w : List ℕ+), wordInvSq (p :: w) = ((4 * (p.1 : ℝ)) ^ 2)⁻¹ * wordInvSq w :=
      fun p w => by simp [wordInvSq]
    have hinner : ∀ l : {x // x ∈ Finset.Icc 1 M},
        ∑ w ∈ (wordsOfLen M k).image (fun w => mkPNat l.1 (Finset.mem_Icc.mp l.2).1 :: w),
          wordInvSq w = ((4 * l.1 : ℝ) ^ 2)⁻¹ * ∑ w ∈ wordsOfLen M k, wordInvSq w := by
      intro l
      rw [Finset.sum_image (fun w₁ _ w₂ _ h => (List.cons.inj h).2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact hcons (mkPNat l.1 (Finset.mem_Icc.mp l.2).1) w
    simp_rw [hinner, ← Finset.sum_mul]
    have hfirst : ∑ l ∈ (Finset.Icc 1 M).attach, ((4 * (l.1 : ℝ)) ^ 2)⁻¹ ≤ 1 / 8 := by
      have heq : ∑ l ∈ (Finset.Icc 1 M).attach, ((4 * (l.1 : ℝ)) ^ 2)⁻¹ =
          (1 / 16 : ℝ) * ∑ l ∈ Finset.Icc 1 M, ((l : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        have hsum_att : ∑ l ∈ (Finset.Icc 1 M).attach, ((4 * (l.1 : ℝ)) ^ 2)⁻¹ =
            ∑ l ∈ Finset.Icc 1 M, ((4 * (l : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_attach (Finset.Icc 1 M) (fun l => ((4 * (l : ℝ)) ^ 2)⁻¹)
        rw [hsum_att]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq]
      linarith [sum_inv_sq_Icc_le_two M]
    have hnn_sum : 0 ≤ ∑ w ∈ wordsOfLen M k, wordInvSq w :=
      Finset.sum_nonneg fun w _ => wordInvSq_nonneg w
    calc (∑ l ∈ (Finset.Icc 1 M).attach, ((4 * (l.1 : ℝ)) ^ 2)⁻¹) * ∑ w ∈ wordsOfLen M k, wordInvSq w
        ≤ (1 / 8 : ℝ) * ((1 / 8 : ℝ) ^ k) :=
          mul_le_mul hfirst ih hnn_sum (by norm_num)
      _ = (1 / 8 : ℝ) ^ (k + 1) := by ring

/-- Sum of `wordInvSq w` over any finite set of words is at most `8 / 7`. -/
lemma sum_wordInvSq_le (F : Finset (List ℕ+)) :
    ∑ w ∈ F, wordInvSq w ≤ 8 / 7 := by
  let K : ℕ := F.sup List.length
  let M : ℕ := F.sup (fun w => w.foldr (fun (l : ℕ+) m => max l.1 m) 0)
  let U : Finset (List ℕ+) := (Finset.range (K + 1)).biUnion (fun k => wordsOfLen M k)
  have hsub : F ⊆ U := by
    intro w hw
    rw [Finset.mem_biUnion]
    refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)),
      mem_wordsOfLen.mpr ⟨rfl, fun l hl => ?_⟩⟩
    have hfold : ∀ (xs : List ℕ+), ∀ a ∈ xs, a.1 ≤ xs.foldr (fun (x : ℕ+) m => max x.1 m) 0 := by
      intro xs
      induction xs with
      | nil => intro _ h; simp at h
      | cons b t ih =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp [List.foldr]
        · exact (ih a ha').trans (le_max_right _ _)
    exact (hfold w l hl).trans (Finset.le_sup (f := fun xs => xs.foldr (fun (x : ℕ+) m => max x.1 m) 0) hw)
  have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) (fun k => wordsOfLen M k) := by
    intro a _ b _ hab
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwa hwb
    exact hab ((mem_wordsOfLen.mp hwa).1.symm.trans (mem_wordsOfLen.mp hwb).1)
  have hgeo : ∑ k ∈ Finset.range (K + 1), (1 / 8 : ℝ) ^ k ≤ 8 / 7 := by
    rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ (K + 1) := by positivity
    have hrew : ((1 / 8 : ℝ) ^ (K + 1) - 1) / (1 / 8 - 1) =
        (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ (K + 1)) := by ring
    rw [hrew]; linarith
  calc ∑ w ∈ F, wordInvSq w
      ≤ ∑ w ∈ U, wordInvSq w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => wordInvSq_nonneg w
    _ = ∑ k ∈ Finset.range (K + 1), ∑ w ∈ wordsOfLen M k, wordInvSq w :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range (K + 1), (1 / 8 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => sum_wordInvSq_wordsOfLen_le M k
    _ ≤ 8 / 7 := hgeo

/-- Key Section 5.1 summability estimate: `∑_{p,w} L(p,w)^{-2} ≤ 16/7 < 3`! -/
theorem summable_pwordL_inv_sq :
    Summable (fun α : PWord => ((pwordL α : ℝ) ^ 2)⁻¹) ∧
    (∑' α : PWord, ((pwordL α : ℝ) ^ 2)⁻¹) ≤ 16 / 7 := by
  have hfin : ∀ F : Finset PWord, ∑ α ∈ F, ((pwordL α : ℝ) ^ 2)⁻¹ ≤ 16 / 7 := by
    intro F
    have hsub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun α hα =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hα, Finset.mem_image_of_mem _ hα⟩
    calc ∑ α ∈ F, ((pwordL α : ℝ) ^ 2)⁻¹
        ≤ ∑ α ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ((pwordL α : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ p ∈ F.image Prod.fst, ((p.1 : ℝ) ^ 2)⁻¹) *
          (∑ w ∈ F.image Prod.snd, wordInvSq w) := by
          simp_rw [pwordL_inv_sq_eq]
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ 2 * (8 / 7) := by
          refine mul_le_mul (sum_pnat_inv_sq_le_two _) (sum_wordInvSq_le _)
            (Finset.sum_nonneg fun _ _ => wordInvSq_nonneg _) (by norm_num)
      _ = 16 / 7 := by norm_num
  have hsum : Summable (fun α : PWord => ((pwordL α : ℝ) ^ 2)⁻¹) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

lemma tsum_pwordL_inv_sq_lt_three :
    ∑' α : PWord, ((pwordL α : ℝ) ^ 2)⁻¹ < 3 := by
  linarith [summable_pwordL_inv_sq.2]

/-- Explicit finite set of all `α : PWord` with `pwordL α ≤ M`. -/
def pwordLe (M : ℕ) : Finset PWord :=
  let ps : Finset ℕ+ := (Finset.Icc 1 M).attach.image fun x => mkPNat x.1 (Finset.mem_Icc.mp x.2).1
  let ws : Finset (List ℕ+) := (Finset.range (M + 1)).biUnion (fun k => wordsOfLen M k)
  (ps ×ˢ ws).filter (fun α => pwordL α ≤ M)

lemma mem_pwordLe {M : ℕ} {α : PWord} : α ∈ pwordLe M ↔ pwordL α ≤ M := by
  rcases α with ⟨p, w⟩
  unfold pwordLe
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨⟨?_, ?_⟩, hle⟩
    · have hp_le : p.1 ≤ M := by
        have h1 : p.1 ≤ pwordL (p, w) := by
          unfold pwordL; exact Nat.le_mul_of_pos_right p.1 (prod_map_four_pos w)
        omega
      exact Finset.mem_image.mpr
        ⟨⟨p.1, Finset.mem_Icc.mpr ⟨p.2, hp_le⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩
    · have hlen_le : w.length ≤ M := by
        have h4 : w.length ≤ (w.map (fun l : ℕ+ => 4 * l.1)).prod := length_le_prod_map_four w
        have hp1 : 1 ≤ p.1 := p.2
        have : (w.map (fun l : ℕ+ => 4 * l.1)).prod ≤ pwordL (p, w) := by
          unfold pwordL; exact Nat.le_mul_of_pos_left _ hp1
        omega
      have hl_le : ∀ l ∈ w, l.1 ≤ M := by
        intro l hl
        have hdvd : 4 * l.1 ∣ pwordL (p, w) :=
          dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hl)) p.1
        have hpos : 0 < pwordL (p, w) := pwordL_pos (p, w)
        have hle' : 4 * l.1 ≤ pwordL (p, w) := Nat.le_of_dvd hpos hdvd
        omega
      exact Finset.mem_biUnion.mpr
        ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen_le), mem_wordsOfLen.mpr ⟨rfl, hl_le⟩⟩

/-- Counting small rows: `#{α | 6 * L(α)^2 < s} < s / 2` for every `s ≥ 1` (Section 5.1). -/
lemma card_small_rows_lt_half {s : ℕ} (hs : 1 ≤ s) :
    ((pwordLe s).filter (fun α => 6 * (pwordL α) ^ 2 < s)).card * 2 < s := by
  let F := (pwordLe s).filter (fun α => 6 * (pwordL α) ^ 2 < s)
  have hlt : (F.card : ℝ) < (s : ℝ) / 2 := by
    have hsum_le : ∑ α ∈ F, ((pwordL α : ℝ) ^ 2)⁻¹ < 3 :=
      (summable_pwordL_inv_sq.1.sum_le_tsum F (fun _ _ => by positivity)).trans_lt
        tsum_pwordL_inv_sq_lt_three
    have hcard_le : (F.card : ℝ) ≤ ((s : ℝ) / 6) * ∑ α ∈ F, ((pwordL α : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      calc (F.card : ℝ) = ∑ _α ∈ F, (1 : ℝ) := by simp
        _ ≤ ∑ α ∈ F, ((s : ℝ) / 6) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun α hα => ?_
            have h6 : 6 * (pwordL α) ^ 2 < s := (Finset.mem_filter.mp hα).2
            have h6r : 6 * (pwordL α : ℝ) ^ 2 < (s : ℝ) := by exact_mod_cast h6
            have hLpos : (0 : ℝ) < (pwordL α : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
              positivity
            rw [← div_eq_mul_inv, one_le_div hLpos]
            linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have h2 : ((F.card * 2 : ℕ) : ℝ) < (s : ℝ) := by push_cast; linarith
  exact_mod_cast h2

/-! ### Part 2: Hilbert Space `ℓ²(PWord)`, Column Vectors `V_j`, `G`, and `T_l` -/

/-- The Hilbert space `ℓ²(PWord, ℝ)` of square-summable product-word rows. -/
abbrev ProfH := lp (fun _ : PWord => ℝ) 2

lemma profH_norm_sq (x : ProfH) : ‖x‖ ^ 2 = ∑' α : PWord, (x α) ^ 2 := by
  have h1 : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have h2 : ⟪x, x⟫ = ∑' α : PWord, ⟪x α, x α⟫ := lp.inner_eq_tsum x x
  rw [← h1, h2]
  refine tsum_congr fun α => ?_
  simp [sq]

lemma profH_inner_eq (x y : ProfH) : ⟪x, y⟫ = ∑' α : PWord, x α * y α := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun α => by change y α * x α = x α * y α; ring

lemma profH_summable_sq (x : ProfH) : Summable (fun α : PWord => (x α) ^ 2) := by
  have h : Summable (fun α : PWord => ⟪x α, x α⟫) := lp.summable_inner x x
  exact h.congr fun α => by change x α * x α = (x α) ^ 2; ring

lemma profH_coord_abs_le_norm (x : ProfH) (α : PWord) : |x α| ≤ ‖x‖ := by
  have hsq : (x α) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [profH_norm_sq]
    exact (profH_summable_sq x).le_tsum α (fun _ _ => sq_nonneg _)
  have h1 : |x α| ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (x α), norm_nonneg x]

lemma memℓp_of_summable_sq {f : PWord → ℝ} (hf : Summable (fun α => (f α) ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  exact hf.congr fun α => by rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Construct a `ProfH` vector from a square-summable coordinate function. -/
noncomputable def mkProfH (f : PWord → ℝ) (hf : Summable (fun α => (f α) ^ 2)) : ProfH :=
  ⟨f, memℓp_of_summable_sq hf⟩

@[simp] lemma mkProfH_apply (f : PWord → ℝ) (hf : Summable (fun α => (f α) ^ 2)) (α : PWord) :
    mkProfH f hf α = f α := rfl

/-- Raw coordinates of column vector `V_j` (Section 5.1). -/
noncomputable def colVecCoeff {n : ℕ} (v z : ℕ+ → Fin n → ℝ) (j : Fin n) (α : PWord) : ℝ :=
  ((pwordL α : ℝ) ^ 12)⁻¹ * v α.1 j * (α.2.map (fun l => z l j)).prod

lemma abs_colVecCoeff_le {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1) (j : Fin n) (α : PWord) :
    |colVecCoeff v z j α| ≤ ((pwordL α : ℝ) ^ 12)⁻¹ := by
  unfold colVecCoeff
  have hL : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
  have hprod : |(α.2.map (fun l => z l j)).prod| ≤ 1 := by
    induction α.2 with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      calc |z a j| * |(t.map (fun l => z l j)).prod|
          ≤ 1 * 1 := mul_le_mul (hz a j) ih (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((pwordL α : ℝ) ^ 12)⁻¹)]
  calc ((pwordL α : ℝ) ^ 12)⁻¹ * |v α.1 j| * |(α.2.map (fun l => z l j)).prod|
      ≤ ((pwordL α : ℝ) ^ 12)⁻¹ * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hv α.1 j) (by positivity)) hprod
          (abs_nonneg _) (by positivity)
    _ = ((pwordL α : ℝ) ^ 12)⁻¹ := by ring

/-- Column vector `V_j ∈ ProfH` (Section 5.1). -/
noncomputable def colVec {n : ℕ} (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1) (j : Fin n) : ProfH :=
  mkProfH (colVecCoeff v z j) (by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_) summable_pwordL_inv_sq.1
    have h1 := abs_colVecCoeff_le hv hz j α
    have hL : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
    have hpow : (pwordL α : ℝ) ^ 2 ≤ ((pwordL α : ℝ) ^ 12) ^ 2 := by
      have : (pwordL α : ℝ) ^ 2 ≤ (pwordL α : ℝ) ^ 24 :=
        pow_le_pow_right₀ hL (by norm_num)
      linarith [show ((pwordL α : ℝ) ^ 12) ^ 2 = (pwordL α : ℝ) ^ 24 by ring]
    calc (colVecCoeff v z j α) ^ 2 = |colVecCoeff v z j α| ^ 2 := (sq_abs _).symm
      _ ≤ (((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (((pwordL α : ℝ) ^ 12) ^ 2)⁻¹ := by rw [inv_pow]
      _ ≤ ((pwordL α : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow)

/-- The positive diagonal test operator `G : ProfH →L[ℝ] ProfH` with `(G x)_α = 100 L(α)^{-2} x_α`. -/
noncomputable def diagG : ProfH →L[ℝ] ProfH :=
  have hG_sum : ∀ x : ProfH, Summable (fun α : PWord => (pwordG α * x α) ^ 2) := fun x => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_)
      ((profH_summable_sq x).mul_left (100 ^ 2))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pwordG_pos α).le (pwordG_le_hundred α) 2) (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun x => mkProfH (fun α => pwordG α * x α) (hG_sum x)
      map_add' := fun x y => by ext α; simp [mul_add]
      map_smul' := fun c x => by ext α; simp [mul_left_comm] }
    100
    (fun x => by
      change ‖mkProfH (fun α => pwordG α * x α) (hG_sum x)‖ ≤ 100 * ‖x‖
      have hsq : ‖mkProfH (fun α => pwordG α * x α) (hG_sum x)‖ ^ 2 ≤ (100 * ‖x‖) ^ 2 := by
        rw [profH_norm_sq, mul_pow, profH_norm_sq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun α => ?_)
          (hG_sum x)
          ((profH_summable_sq x).mul_left (100 ^ 2))
        simp only [mkProfH_apply, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (pwordG_pos α).le (pwordG_le_hundred α) 2) (sq_nonneg _)
      nlinarith [norm_nonneg (mkProfH (fun α => pwordG α * x α) (hG_sum x)),
        show 0 ≤ 100 * ‖x‖ by positivity])

@[simp] lemma diagG_apply (x : ProfH) (α : PWord) : diagG x α = pwordG α * x α := rfl

/-- Test seminorm `h(f) = ‖G f‖_2` (Section 5.1). -/
noncomputable def hTest (f : ProfH) : ℝ := ‖diagG f‖

lemma hTest_nonneg (f : ProfH) : 0 ≤ hTest f := norm_nonneg _

/-- Predicate `‖G⁻¹ y‖_2 ≤ r`: `∑' α, ((pwordG α)⁻¹ * y α)^2 ≤ r^2` (with summability). -/
def GInvNormLe (y : ProfH) (r : ℝ) : Prop :=
  0 ≤ r ∧ Summable (fun α : PWord => ((pwordG α)⁻¹ * y α) ^ 2) ∧
  (∑' α : PWord, ((pwordG α)⁻¹ * y α) ^ 2) ≤ r ^ 2

/-- Duality bound (Section 5.1): if `‖G⁻¹ y‖_2 ≤ r`, then `|⟪f, y⟫| ≤ r * h(f)` for all `f`. -/
lemma abs_inner_le_of_GInvNormLe {y : ProfH} {r : ℝ} (hy : GInvNormLe y r) (f : ProfH) :
    |⟪f, y⟫| ≤ r * hTest f := by
  let gInvY : ProfH := mkProfH (fun α => (pwordG α)⁻¹ * y α) hy.2.1
  have hinner : ⟪f, y⟫ = ⟪diagG f, gInvY⟫ := by
    rw [profH_inner_eq, profH_inner_eq]
    refine tsum_congr fun α => ?_
    simp only [diagG_apply, gInvY, mkProfH_apply]
    have hne : pwordG α ≠ 0 := (pwordG_pos α).ne'
    field_simp
  have hgNorm : ‖gInvY‖ ≤ r := by
    have hsq : ‖gInvY‖ ^ 2 ≤ r ^ 2 := by
      rw [profH_norm_sq]; exact hy.2.2
    nlinarith [norm_nonneg gInvY, hy.1]
  rw [hinner]
  calc |⟪diagG f, gInvY⟫|
      ≤ ‖diagG f‖ * ‖gInvY‖ := abs_real_inner_le_norm (diagG f) gInvY
    _ ≤ ‖diagG f‖ * r := mul_le_mul_of_nonneg_left hgNorm (norm_nonneg _)
    _ = r * hTest f := by rw [mul_comm]; rfl

lemma GInvNormLe_add {y₁ y₂ : ProfH} {r₁ r₂ : ℝ}
    (h1 : GInvNormLe y₁ r₁) (h2 : GInvNormLe y₂ r₂) :
    GInvNormLe (y₁ + y₂) (r₁ + r₂) := by
  let w₁ : ProfH := mkProfH (fun α => (pwordG α)⁻¹ * y₁ α) h1.2.1
  let w₂ : ProfH := mkProfH (fun α => (pwordG α)⁻¹ * y₂ α) h2.2.1
  have hpt : ∀ α : PWord, (pwordG α)⁻¹ * (y₁ + y₂) α = (w₁ + w₂) α := fun α => by
    simp [w₁, w₂, mul_add]
  have hw1 : ‖w₁‖ ≤ r₁ := by
    have : ‖w₁‖ ^ 2 ≤ r₁ ^ 2 := by rw [profH_norm_sq]; exact h1.2.2
    nlinarith [norm_nonneg w₁, h1.1]
  have hw2 : ‖w₂‖ ≤ r₂ := by
    have : ‖w₂‖ ^ 2 ≤ r₂ ^ 2 := by rw [profH_norm_sq]; exact h2.2.2
    nlinarith [norm_nonneg w₂, h2.1]
  refine ⟨by linarith [h1.1, h2.1],
    (profH_summable_sq (w₁ + w₂)).congr (fun α => by rw [hpt α]), ?_⟩
  have hnorm : ‖w₁ + w₂‖ ≤ r₁ + r₂ := (norm_add_le w₁ w₂).trans (by linarith)
  have hsq : ‖w₁ + w₂‖ ^ 2 ≤ (r₁ + r₂) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ∑' α : PWord, ((pwordG α)⁻¹ * (y₁ + y₂) α) ^ 2
      = ∑' α : PWord, ((w₁ + w₂) α) ^ 2 := tsum_congr fun α => by rw [hpt α]
    _ = ‖w₁ + w₂‖ ^ 2 := (profH_norm_sq (w₁ + w₂)).symm
    _ ≤ (r₁ + r₂) ^ 2 := hsq

/-- Bessel bound on `h(e_i)` for ANY finite orthonormal family `e : Fin k → ProfH` (Section 5.1):
`∑_i h(e_i)^2 < 30000`. -/
theorem sum_hTest_sq_orthonormal {k : ℕ} {e : Fin k → ProfH} (he : Orthonormal ℝ e) :
    ∑ i : Fin k, (hTest (e i)) ^ 2 < 30000 := by
  have hBessel : ∀ α : PWord, ∑ i : Fin k, (e i α) ^ 2 ≤ 1 := by
    intro α
    let δ : ProfH := lp.single 2 α (1 : ℝ)
    have hδ_norm : ‖δ‖ = 1 := by simp [δ, lp.norm_single]
    have hinner : ∀ i : Fin k, ⟪e i, δ⟫ = e i α := fun i => by
      simp [δ, lp.inner_single_right]
    have hnn : 0 ≤ ‖δ - ∑ i : Fin k, ⟪e i, δ⟫ • e i‖ ^ 2 := sq_nonneg _
    have hexp : ‖δ - ∑ i : Fin k, ⟪e i, δ⟫ • e i‖ ^ 2 =
        ‖δ‖ ^ 2 - ∑ i : Fin k, (⟪e i, δ⟫) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, sum_inner, inner_sum]
      have h1 : ∑ i : Fin k, ⟪⟪e i, δ⟫ • e i, δ⟫ = ∑ i : Fin k, (⟪e i, δ⟫) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, sq]
      have h2 : ∑ i : Fin k, ⟪δ, ⟪e i, δ⟫ • e i⟫ = ∑ i : Fin k, (⟪e i, δ⟫) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, real_inner_comm, sq]
      have h3 : ∑ i : Fin k, ∑ j : Fin k, ⟪⟪e i, δ⟫ • e i, ⟪e j, δ⟫ • e j⟫ =
          ∑ i : Fin k, (⟪e i, δ⟫) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm : ∀ j : Fin k, ⟪⟪e i, δ⟫ • e i, ⟪e j, δ⟫ • e j⟫ =
            if j = i then (⟪e i, δ⟫) ^ 2 else 0 := fun j => by
          rw [real_inner_smul_left, real_inner_smul_right]
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, he.1 j]; ring
          · rw [ite_eq_right hji, he.2 (Ne.symm hji)]; ring
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_sum : ⟪∑ i : Fin k, ⟪e i, δ⟫ • e i, ∑ j : Fin k, ⟪e j, δ⟫ • e j⟫ =
          ∑ i : Fin k, ∑ j : Fin k, ⟪⟪e i, δ⟫ • e i, ⟪e j, δ⟫ • e j⟫ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => inner_sum ..
      rw [h1, h2, hsum_sum, h3]; ring
    rw [hexp, hδ_norm, one_pow] at hnn
    simp_rw [← hinner]
    linarith
  have hsum_eq : ∑ i : Fin k, (hTest (e i)) ^ 2 =
      ∑' α : PWord, (pwordG α) ^ 2 * ∑ i : Fin k, (e i α) ^ 2 := by
    have h1 : ∀ i : Fin k, (hTest (e i)) ^ 2 = ∑' α : PWord, (pwordG α) ^ 2 * (e i α) ^ 2 := fun i => by
      dsimp only [hTest]; rw [profH_norm_sq]
      exact tsum_congr fun α => by simp [mul_pow]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum (fun i _ => (profH_summable_sq (diagG (e i))).congr fun α => by simp [mul_pow])]
    exact tsum_congr fun α => (Finset.mul_sum Finset.univ (fun i => (e i α) ^ 2) _).symm
  have hG2_sum : Summable (fun α : PWord => (pwordG α) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_)
      (summable_pwordL_inv_sq.1.mul_left 10000)
    unfold pwordG
    have hL : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
    have hL2 : (1 : ℝ) ≤ (pwordL α : ℝ) ^ 2 := one_le_pow₀ hL
    have hpow : (pwordL α : ℝ) ^ 2 ≤ ((pwordL α : ℝ) ^ 2) ^ 2 := by nlinarith
    rw [div_pow, div_eq_mul_inv]
    have : (100 : ℝ) ^ 2 = 10000 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)
  have hdom : Summable (fun α : PWord => (pwordG α) ^ 2 * ∑ i : Fin k, (e i α) ^ 2) :=
    Summable.of_nonneg_of_le (fun α => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun α => by simpa using mul_le_mul_of_nonneg_left (hBessel α) (sq_nonneg (pwordG α)))
      hG2_sum
  rw [hsum_eq]
  calc ∑' α : PWord, (pwordG α) ^ 2 * ∑ i : Fin k, (e i α) ^ 2
      ≤ ∑' α : PWord, (pwordG α) ^ 2 :=
        Summable.tsum_le_tsum (fun α => by simpa using mul_le_mul_of_nonneg_left (hBessel α) (sq_nonneg _))
          hdom hG2_sum
    _ ≤ ∑' α : PWord, (10000 : ℝ) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
        refine Summable.tsum_le_tsum (fun α => ?_) hG2_sum (summable_pwordL_inv_sq.1.mul_left 10000)
        unfold pwordG
        have hL : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
        have hL2 : (1 : ℝ) ≤ (pwordL α : ℝ) ^ 2 := one_le_pow₀ hL
        have hpow : (pwordL α : ℝ) ^ 2 ≤ ((pwordL α : ℝ) ^ 2) ^ 2 := by nlinarith
        rw [div_pow, div_eq_mul_inv]
        have : (100 : ℝ) ^ 2 = 10000 := by norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)
    _ = 10000 * ∑' α : PWord, ((pwordL α : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ < 30000 := by linarith [tsum_pwordL_inv_sq_lt_three]

/-- If `y ∈ U` and `U` has an orthonormal basis on which `|⟪u, y⟫| ≤ 8 h(u)`, then `‖y‖ ≤ 10000`
(Section 5.3). -/
lemma norm_le_ten_thousand_of_active_and_discarded
    {U W : Submodule ℝ ProfH} [FiniteDimensional ℝ U] (hWU : W ≤ U)
    {k : ℕ} (disc : Fin k → ProfH)
    (hdisc_on : Orthonormal ℝ disc)
    (hdisc_mem : ∀ i, disc i ∈ U)
    (hdisc_orth : ∀ i, ∀ w ∈ W, ⟪disc i, w⟫ = 0)
    (hspan : ∀ u ∈ U, (∀ i, ⟪disc i, u⟫ = 0) → u ∈ W)
    {y : ProfH} (hyU : y ∈ U)
    (hW : ∀ f ∈ W, |⟪f, y⟫| ≤ hTest f)
    (hD : ∀ i : Fin k, |⟪disc i, y⟫| ≤ 8 * hTest (disc i)) :
    ‖y‖ ≤ 10000 := by
  classical
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hWU
  let bW := stdOrthonormalBasis ℝ W
  let m := Module.finrank ℝ W
  -- Combined orthonormal family `e : Fin (m + k) → ProfH` of `bW` and `disc`.
  let e : Fin (m + k) → ProfH := Fin.addCases (fun i => (bW i : ProfH)) disc
  have he_on : Orthonormal ℝ e := by
    refine ⟨fun idx => ?_, fun idx₁ idx₂ => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · simp only [e, Fin.addCases_left, Submodule.norm_coe]; exact bW.orthonormal.1 i
      · simpa [e, Fin.addCases_right] using hdisc_on.1 i
    · refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) idx₁
      · refine Fin.addCases (fun i₂ hne => ?_) (fun i₂ _ => ?_) idx₂
        · have h12 : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
          simpa [e, Fin.addCases_left] using bW.orthonormal.2 h12
        · simp only [e, Fin.addCases_left, Fin.addCases_right]
          rw [real_inner_comm]; exact hdisc_orth i₂ (bW i₁) (bW i₁).2
      · refine Fin.addCases (fun i₂ _ => ?_) (fun i₂ hne => ?_) idx₂
        · simp only [e, Fin.addCases_left, Fin.addCases_right]
          exact hdisc_orth i₁ (bW i₂) (bW i₂).2
        · have h12 : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
          simpa [e, Fin.addCases_right] using hdisc_on.2 h12
  -- Show `y = ∑ idx, ⟪e idx, y⟫ • e idx`!
  let yProj : ProfH := ∑ idx : Fin (m + k), ⟪e idx, y⟫ • e idx
  have hy_eq : y = yProj := by
    have hr_U : y - yProj ∈ U := by
      refine U.sub_mem hyU (U.sum_mem fun idx _ => U.smul_mem _ ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · simp only [e, Fin.addCases_left]; exact hWU (bW i).2
      · simp only [e, Fin.addCases_right]; exact hdisc_mem i
    have hr_orth : ∀ idx : Fin (m + k), ⟪e idx, y - yProj⟫ = 0 := fun idx => by
      rw [inner_sub_right]
      have hsum : ⟪e idx, yProj⟫ = ⟪e idx, y⟫ := by
        dsimp only [yProj]
        rw [inner_sum]
        have hterm : ∀ j : Fin (m + k), ⟪e idx, ⟪e j, y⟫ • e j⟫ =
            if j = idx then ⟪e idx, y⟫ else 0 := fun j => by
          rw [real_inner_smul_right]
          by_cases hji : j = idx
          · subst hji; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, he_on.1 j]; ring
          · rw [ite_eq_right hji, he_on.2 (Ne.symm hji), mul_zero]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    have hr_W : y - yProj ∈ W :=
      hspan (y - yProj) hr_U fun i => by simpa [e, Fin.addCases_right] using hr_orth (Fin.natAdd m i)
    have hr_zero : (⟨y - yProj, hr_W⟩ : W) = 0 := by
      have hrepr := bW.sum_repr ⟨y - yProj, hr_W⟩
      rw [← hrepr]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcoef : bW.repr ⟨y - yProj, hr_W⟩ i = ⟪e (Fin.castAdd k i), y - yProj⟫ := by
        rw [bW.repr_apply_apply]; simp [e, Fin.addCases_left]
      rw [hcoef, hr_orth (Fin.castAdd k i), zero_smul]
    have hsub0 : y - yProj = 0 := congrArg Subtype.val hr_zero
    exact sub_eq_zero.mp hsub0
  have hnorm_sq : ‖y‖ ^ 2 = ∑ idx : Fin (m + k), (⟪e idx, y⟫) ^ 2 := by
    conv_lhs => rw [hy_eq]
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [yProj]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin (m + k), ⟪⟪e idx, y⟫ • e idx, ⟪e j, y⟫ • e j⟫ =
        if j = idx then (⟪e idx, y⟫) ^ 2 else 0 := fun j => by
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hji : j = idx
      · subst hji; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, he_on.1 j]; ring
      · rw [ite_eq_right hji, he_on.2 (Ne.symm hji)]; ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hle : ‖y‖ ^ 2 ≤ 64 * ∑ idx : Fin (m + k), (hTest (e idx)) ^ 2 := by
    rw [hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hcoef : |⟪e idx, y⟫| ≤ 8 * hTest (e idx) := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · simp only [e, Fin.addCases_left]
        exact (hW (bW i) (bW i).2).trans (by linarith [hTest_nonneg (bW i)])
      · simpa [e, Fin.addCases_right] using hD i
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoef 2
    rw [sq_abs, mul_pow] at hsq
    nlinarith
  have hB := sum_hTest_sq_orthonormal he_on
  nlinarith [norm_nonneg y]

/-! ### Part 3: Endpoint Rounding (Section 5.1) -/

/-- Endpoint rounding (`sec:rowround`, Section 5.1):
given any `x : Fin n → ℝ` with `x j ∈ [0, 1]` and column vectors `V_j = colVec v z j`, there exists
`x' : Fin n → ℝ` with `x' j ∈ {0, 1}` preserving all already-integral coordinates (`x j ∈ {0, 1}`),
such that `y = ∑_j (x' j - x j) • V_j` satisfies `‖G⁻¹ y‖_2 ≤ 1`. -/
theorem endpoint_round {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    (x : Fin n → ℝ) (hx : ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ x' : Fin n → ℝ,
      (∀ j : Fin n, x' j = 0 ∨ x' j = 1) ∧
      (∀ j : Fin n, (x j = 0 ∨ x j = 1) → x' j = x j) ∧
      GInvNormLe (∑ j : Fin n, (x' j - x j) • colVec v z hv hz j) 1 := by
  classical
  -- Strong induction on the number of fractional coordinates `s = #{j | 0 < x j ∧ x j < 1}`,
  -- maintaining the sharp coordinatewise bound `|y_α| ≤ min s (6 L(α)^2) * L(α)^{-12}`!
  have hrec : ∀ (s : ℕ) (x : Fin n → ℝ),
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      (Finset.univ.filter (fun j : Fin n => 0 < x j ∧ x j < 1)).card ≤ s →
      ∃ x' : Fin n → ℝ,
        (∀ j, x' j = 0 ∨ x' j = 1) ∧
        (∀ j, (x j = 0 ∨ x j = 1) → x' j = x j) ∧
        ∀ α : PWord,
          |∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α| ≤
            min ((Finset.univ.filter (fun j : Fin n => 0 < x j ∧ x j < 1)).card : ℝ)
                (6 * (pwordL α : ℝ) ^ 2) * ((pwordL α : ℝ) ^ 12)⁻¹ := by
    intro s
    induction s with
    | zero =>
      intro x hx hcard
      have hF0 : Finset.univ.filter (fun j : Fin n => 0 < x j ∧ x j < 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hint : ∀ j, x j = 0 ∨ x j = 1 := fun j => by
        by_contra h
        push Not at h
        have hmem : j ∈ Finset.univ.filter (fun j : Fin n => 0 < x j ∧ x j < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            lt_of_le_of_ne (hx j).1 (Ne.symm h.1), lt_of_le_of_ne (hx j).2 h.2⟩
        rw [hF0] at hmem; simp at hmem
      refine ⟨x, hint, fun _ _ => rfl, fun α => ?_⟩
      simp [hF0]
    | succ s ih =>
      intro x hx hcard
      let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < x j ∧ x j < 1)
      have hF_card_le : F.card ≤ s + 1 := hcard
      by_cases hF_le : F.card ≤ s
      · exact ih x hx hF_le
      · have hF_eq : F.card = s + 1 := by omega
        have hF_pos : 1 ≤ F.card := by omega
        -- Small rows `R = {α | 6 * L(α)^2 < F.card}` have `R.card < F.card`!
        let R : Finset PWord := (pwordLe F.card).filter (fun α => 6 * (pwordL α) ^ 2 < F.card)
        have hR_lt : R.card < F.card := by
          have h2 : R.card * 2 < F.card := card_small_rows_lt_half hF_pos
          omega
        -- Linear map `Lmap : (F → ℝ) →ₗ[ℝ] (R → ℝ)` evaluating row sums on `F`.
        let Lmap : (F → ℝ) →ₗ[ℝ] (R → ℝ) :=
          { toFun := fun d α => ∑ j : F, d j * colVecCoeff v z j.1 α.1
            map_add' := fun d₁ d₂ => by
              ext α; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c d => by
              ext α; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
        -- By rank-nullity (`finrank R < finrank F`), `ker Lmap` contains a nonzero vector `d`!
        have hex_d : ∃ d : F → ℝ, d ≠ 0 ∧ Lmap d = 0 := by
          by_contra htriv
          push Not at htriv
          have hinj : Function.Injective Lmap := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro d hd
            by_contra hd0
            exact htriv d hd0 hd
          have hfr := LinearMap.finrank_le_finrank_of_injective hinj
          simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfr
          omega
        obtain ⟨d, hd_ne, hd_ker⟩ := hex_d
        -- Find positive step `t_*` hitting a face `{0, 1}` on `F`.
        let nzF : Finset F := Finset.univ.filter (fun j : F => d j ≠ 0)
        have hnz_ne : nzF.Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty] at hEmp
          apply hd_ne; ext j
          by_contra hdj
          have : j ∈ nzF := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
          rw [hEmp] at this; simp at this
        let stepLen : F → ℝ := fun j => if 0 < d j then (1 - x j.1) / d j else x j.1 / (-d j)
        have hstep_pos : ∀ j ∈ nzF, 0 < stepLen j := fun j hj => by
          have hdj : d j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hjF := (Finset.mem_filter.mp j.2).2
          dsimp only [stepLen]
          by_cases hp : 0 < d j
          · rw [ite_eq_left hp]; exact div_pos (by linarith) hp
          · rw [ite_eq_right hp]
            have hneg : 0 < -d j := by
              have : d j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdj
              linarith
            exact div_pos hjF.1 hneg
        obtain ⟨j₀, hj₀_nz, hj₀_min⟩ := nzF.exists_min_image stepLen hnz_ne
        let t : ℝ := stepLen j₀
        have ht_pos : 0 < t := hstep_pos j₀ hj₀_nz
        let x₁ : Fin n → ℝ := fun j => if hj : j ∈ F then x j + t * d ⟨j, hj⟩ else x j
        have hx₁_range : ∀ j, 0 ≤ x₁ j ∧ x₁ j ≤ 1 := fun j => by
          dsimp only [x₁]
          by_cases hj : j ∈ F
          · rw [dite_eq_left hj]
            by_cases hdj : d ⟨j, hj⟩ = 0
            · rw [hdj, mul_zero, add_zero]; exact hx j
            · have hj_nz : (⟨j, hj⟩ : F) ∈ nzF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩
              have ht_le : t ≤ stepLen ⟨j, hj⟩ := hj₀_min ⟨j, hj⟩ hj_nz
              dsimp only [stepLen] at ht_le
              by_cases hp : 0 < d ⟨j, hj⟩
              · rw [ite_eq_left hp] at ht_le
                have h1 : t * d ⟨j, hj⟩ ≤ 1 - x j := (le_div_iff₀ hp).mp ht_le
                exact ⟨by nlinarith [(hx j).1], by linarith⟩
              · rw [ite_eq_right hp] at ht_le
                have hneg : 0 < -d ⟨j, hj⟩ := by
                  have : d ⟨j, hj⟩ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdj
                  linarith
                have h1 : t * (-d ⟨j, hj⟩) ≤ x j := (le_div_iff₀ hneg).mp ht_le
                exact ⟨by linarith, by nlinarith [(hx j).2]⟩
          · rw [dite_eq_right hj]; exact hx j
        have hx₁_int : ∀ j, (x j = 0 ∨ x j = 1) → x₁ j = x j := fun j hj => by
          have hnotF : j ∉ F := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hmem; rcases hj with h | h <;> linarith [hmem.1, hmem.2]
          simp [x₁, hnotF]
        have hx₁_j₀ : x₁ j₀.1 = 0 ∨ x₁ j₀.1 = 1 := by
          dsimp only [x₁]
          rw [dite_eq_left j₀.2]
          dsimp only [t, stepLen]
          have hdj : d j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_nz).2
          by_cases hp : 0 < d j₀
          · right; rw [ite_eq_left hp, div_mul_cancel₀ _ hp.ne']; ring
          · left; rw [ite_eq_right hp]
            have hneg : -d j₀ ≠ 0 := neg_ne_zero.mpr hdj
            have : x j₀.1 / -d j₀ * d j₀ = -x j₀.1 := by field_simp
            linarith
        let F₁ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < x₁ j ∧ x₁ j < 1)
        have hF₁_sub : F₁ ⊆ F.erase j₀.1 := by
          intro j hj
          have hj1 := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_erase]
          refine ⟨fun hEq => ?_, ?_⟩
          · rw [hEq] at hj1; rcases hx₁_j₀ with h | h <;> linarith
          · by_contra hnotF
            have heq : x₁ j = x j := by simp [x₁, hnotF]
            rw [heq] at hj1
            exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)
        have hF₁_card : F₁.card ≤ s := by
          have h1 := Finset.card_le_card hF₁_sub
          have h2 : (F.erase j₀.1).card = F.card - 1 := Finset.card_erase_of_mem j₀.2
          omega
        -- Apply IH to `x₁`!
        obtain ⟨x', hx'_bin, hx'_int, hx'_bound⟩ := ih x₁ hx₁_range hF₁_card
        refine ⟨x', hx'_bin, fun j hj => (hx'_int j (by rw [hx₁_int j hj]; exact hj)).trans (hx₁_int j hj),
          fun α => ?_⟩
        by_cases hsmall : 6 * (pwordL α) ^ 2 < F.card
        · -- Row `α` was preserved by `x → x₁`!
          have hαR : α ∈ R := Finset.mem_filter.mpr ⟨mem_pwordLe.mpr (by
            have h1 := pwordL_pos α; nlinarith), hsmall⟩
          have hstep0 : ∑ j : Fin n, (x₁ j - x j) * colVecCoeff v z j α = 0 := by
            have hsub : ∑ j : Fin n, (x₁ j - x j) * colVecCoeff v z j α =
                ∑ j ∈ F, (x₁ j - x j) * colVecCoeff v z j α := by
              symm; refine Finset.sum_subset (Finset.subset_univ F) fun j _ hj => ?_
              simp [x₁, hj]
            rw [hsub]
            have hrew : ∑ j ∈ F, (x₁ j - x j) * colVecCoeff v z j α =
                t * ∑ j : F, d j * colVecCoeff v z j.1 α := by
              rw [Finset.mul_sum, ← Finset.sum_attach F]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [x₁, dite_eq_left j.2]; ring
            rw [hrew]
            have h0 := congrFun hd_ker ⟨α, hαR⟩
            simp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
            rw [h0, mul_zero]
          have hsame : ∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α =
              ∑ j : Fin n, (x' j - x₁ j) * colVecCoeff v z j α := by
            have hsplit : ∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α =
                (∑ j : Fin n, (x' j - x₁ j) * colVecCoeff v z j α) +
                ∑ j : Fin n, (x₁ j - x j) * colVecCoeff v z j α := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hsplit, hstep0, add_zero]
          rw [hsame]
          have hmin_eq : min (F.card : ℝ) (6 * (pwordL α : ℝ) ^ 2) = 6 * (pwordL α : ℝ) ^ 2 :=
            min_eq_right (by exact_mod_cast hsmall.le)
          rw [hmin_eq]
          calc |∑ j : Fin n, (x' j - x₁ j) * colVecCoeff v z j α|
              ≤ min (F₁.card : ℝ) (6 * (pwordL α : ℝ) ^ 2) * ((pwordL α : ℝ) ^ 12)⁻¹ := hx'_bound α
            _ ≤ (6 * (pwordL α : ℝ) ^ 2) * ((pwordL α : ℝ) ^ 12)⁻¹ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        · -- Row `α` has `F.card ≤ 6 * L(α)^2`: bound directly by `F.card * L(α)^{-12}`!
          have hle_big : F.card ≤ 6 * (pwordL α) ^ 2 := Nat.le_of_not_lt hsmall
          have hmin_eq : min (F.card : ℝ) (6 * (pwordL α : ℝ) ^ 2) = (F.card : ℝ) :=
            min_eq_left (by exact_mod_cast hle_big)
          rw [hmin_eq]
          have hsub : ∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α =
              ∑ j ∈ F, (x' j - x j) * colVecCoeff v z j α := by
            symm
            refine Finset.sum_subset (Finset.subset_univ F) fun j _ hj => ?_
            have hint : x j = 0 ∨ x j = 1 := by
              by_contra hnot; push Not at hnot
              exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                lt_of_le_of_ne (hx j).1 (Ne.symm hnot.1), lt_of_le_of_ne (hx j).2 hnot.2⟩)
            have heq : x' j = x j := (hx'_int j (by rw [hx₁_int j hint]; exact hint)).trans (hx₁_int j hint)
            rw [heq, sub_self, zero_mul]
          rw [hsub]
          calc |∑ j ∈ F, (x' j - x j) * colVecCoeff v z j α|
              ≤ ∑ j ∈ F, |(x' j - x j) * colVecCoeff v z j α| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ F, ((pwordL α : ℝ) ^ 12)⁻¹ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have hdiff : |x' j - x j| ≤ 1 := by
                  rw [abs_le]
                  rcases hx'_bin j with h0 | h1 <;> constructor <;> linarith [(hx j).1, (hx j).2]
                calc |x' j - x j| * |colVecCoeff v z j α|
                    ≤ 1 * ((pwordL α : ℝ) ^ 12)⁻¹ :=
                      mul_le_mul hdiff (abs_colVecCoeff_le hv hz j α) (abs_nonneg _) zero_le_one
                  _ = ((pwordL α : ℝ) ^ 12)⁻¹ := one_mul _
            _ = (F.card : ℝ) * ((pwordL α : ℝ) ^ 12)⁻¹ := by simp
  obtain ⟨x', hx'_bin, hx'_int, hx'_b⟩ :=
    hrec n x hx ((Finset.card_le_univ _).trans (by simp))
  have hpt : ∀ α : PWord,
      ((pwordG α)⁻¹ * (∑ j : Fin n, (x' j - x j) • colVec v z hv hz j) α) ^ 2 ≤
        (36 / 10000 : ℝ) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
    intro α
    have hy_val : (∑ j : Fin n, (x' j - x j) • colVec v z hv hz j) α =
        ∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [colVec, mkProfH_apply]
    rw [hy_val]
    have h1 : |∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α| ≤
        6 * (pwordL α : ℝ) ^ 2 * ((pwordL α : ℝ) ^ 12)⁻¹ :=
      (hx'_b α).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hL : (1 : ℝ) ≤ (pwordL α : ℝ) := by exact_mod_cast pwordL_pos α
    have hGinv : (pwordG α)⁻¹ = (pwordL α : ℝ) ^ 2 / 100 := by unfold pwordG; field_simp
    rw [hGinv, mul_pow, ← sq_abs (∑ j : Fin n, _)]
    have hsq : |∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α| ^ 2 ≤
        (6 * (pwordL α : ℝ) ^ 2 * ((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hpow : (pwordL α : ℝ) ^ 2 ≤ (pwordL α : ℝ) ^ 16 := pow_le_pow_right₀ hL (by norm_num)
    have hsimp : ((pwordL α : ℝ) ^ 2 / 100) ^ 2 *
        (6 * (pwordL α : ℝ) ^ 2 * ((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 =
        (36 / 10000 : ℝ) * ((pwordL α : ℝ) ^ 16)⁻¹ := by
      have hLne : (pwordL α : ℝ) ≠ 0 := by linarith
      field_simp; ring
    calc ((pwordL α : ℝ) ^ 2 / 100) ^ 2 * |∑ j : Fin n, (x' j - x j) * colVecCoeff v z j α| ^ 2
        ≤ ((pwordL α : ℝ) ^ 2 / 100) ^ 2 * (6 * (pwordL α : ℝ) ^ 2 * ((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (36 / 10000 : ℝ) * ((pwordL α : ℝ) ^ 16)⁻¹ := hsimp
      _ ≤ (36 / 10000 : ℝ) * ((pwordL α : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
    (summable_pwordL_inv_sq.1.mul_left (36 / 10000))
  refine ⟨x', hx'_bin, hx'_int, zero_le_one, hsum, ?_⟩
  calc ∑' α : PWord, ((pwordG α)⁻¹ * (∑ j : Fin n, (x' j - x j) • colVec v z hv hz j) α) ^ 2
      ≤ ∑' α : PWord, (36 / 10000 : ℝ) * ((pwordL α : ℝ) ^ 2)⁻¹ :=
        Summable.tsum_le_tsum hpt hsum (summable_pwordL_inv_sq.1.mul_left (36 / 10000))
    _ = (36 / 10000 : ℝ) * ∑' α : PWord, ((pwordL α : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ 1 ^ 2 := by linarith [tsum_pwordL_inv_sq_lt_three]

/-! ### Part 4: Row Shift Operators `T_l` and Tail `G⁻¹` Norm Helper -/

/-- Row shift operator `(T_l x)_{p,w} = (4 l)^12 * x_{p, l :: w}` (Section 5.2). -/
noncomputable def shiftOp (l : ℕ+) : ProfH →L[ℝ] ProfH :=
  let c : ℝ := (4 * (l.1 : ℝ)) ^ 12
  have hc_nn : 0 ≤ c := by positivity
  have hsum_shift : ∀ x : ProfH, Summable (fun α : PWord => (c * x (α.1, l :: α.2)) ^ 2) ∧
      ∑' α : PWord, (c * x (α.1, l :: α.2)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    intro x
    let f : PWord → PWord := fun α => (α.1, l :: α.2)
    have hf_inj : Function.Injective f := fun ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h => by
      simp only [f, Prod.mk.injEq, List.cons.injEq] at h
      exact Prod.ext h.1 h.2.2
    have hcomp : Summable (fun α : PWord => (x (f α)) ^ 2) :=
      (profH_summable_sq x).comp_injective hf_inj
    have hcomp_le : ∑' α : PWord, (x (f α)) ^ 2 ≤ ∑' β : PWord, (x β) ^ 2 := by
      refine hcomp.tsum_le_of_sum_le fun F => ?_
      calc ∑ α ∈ F, (x (f α)) ^ 2
          = ∑ β ∈ F.image f, (x β) ^ 2 :=
            (Finset.sum_image (f := fun β : PWord => (x β) ^ 2) (fun a _ b _ h => hf_inj h)).symm
        _ ≤ ∑' β : PWord, (x β) ^ 2 :=
            (profH_summable_sq x).sum_le_tsum (F.image f) (fun _ _ => sq_nonneg _)
    refine ⟨(hcomp.mul_left (c ^ 2)).congr (fun α => by ring), ?_⟩
    calc ∑' α : PWord, (c * x (f α)) ^ 2
        = ∑' α : PWord, c ^ 2 * (x (f α)) ^ 2 := tsum_congr fun α => by ring
      _ = c ^ 2 * ∑' α : PWord, (x (f α)) ^ 2 := tsum_mul_left
      _ ≤ c ^ 2 * ∑' β : PWord, (x β) ^ 2 := mul_le_mul_of_nonneg_left hcomp_le (sq_nonneg c)
      _ = (c * ‖x‖) ^ 2 := by rw [← profH_norm_sq, mul_pow]
  LinearMap.mkContinuous
    { toFun := fun x => mkProfH (fun α => c * x (α.1, l :: α.2)) (hsum_shift x).1
      map_add' := fun x y => by ext α; simp [mul_add]
      map_smul' := fun r x => by ext α; simp [mul_left_comm] }
    c
    (fun x => by
      change ‖mkProfH (fun α => c * x (α.1, l :: α.2)) (hsum_shift x).1‖ ≤ c * ‖x‖
      have hsq : ‖mkProfH (fun α => c * x (α.1, l :: α.2)) (hsum_shift x).1‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
        rw [profH_norm_sq]; exact (hsum_shift x).2
      nlinarith [norm_nonneg (mkProfH (fun α => c * x (α.1, l :: α.2)) (hsum_shift x).1),
        mul_nonneg hc_nn (norm_nonneg x)])

@[simp] lemma shiftOp_apply (l : ℕ+) (x : ProfH) (α : PWord) :
    shiftOp l x α = (4 * (l.1 : ℝ)) ^ 12 * x (α.1, l :: α.2) := rfl

lemma norm_shiftOp_le (l : ℕ+) : ‖shiftOp l‖ ≤ (4 * (l.1 : ℝ)) ^ 12 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hsq : ‖shiftOp l x‖ ^ 2 ≤ ((4 * (l.1 : ℝ)) ^ 12 * ‖x‖) ^ 2 := by
    let f : PWord → PWord := fun α => (α.1, l :: α.2)
    have hf_inj : Function.Injective f := fun ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h => by
      simp only [f, Prod.mk.injEq, List.cons.injEq] at h
      exact Prod.ext h.1 h.2.2
    have hcomp : Summable (fun α : PWord => (x (f α)) ^ 2) :=
      (profH_summable_sq x).comp_injective hf_inj
    have hcomp_le : ∑' α : PWord, (x (f α)) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [profH_norm_sq]
      refine hcomp.tsum_le_of_sum_le fun F => ?_
      calc ∑ α ∈ F, (x (f α)) ^ 2
          = ∑ β ∈ F.image f, (x β) ^ 2 :=
            (Finset.sum_image (f := fun β : PWord => (x β) ^ 2) (fun a _ b _ h => hf_inj h)).symm
        _ ≤ ∑' β : PWord, (x β) ^ 2 :=
            (profH_summable_sq x).sum_le_tsum (F.image f) (fun _ _ => sq_nonneg _)
    rw [profH_norm_sq, mul_pow]
    calc ∑' α : PWord, (shiftOp l x α) ^ 2
        = ∑' α : PWord, ((4 * (l.1 : ℝ)) ^ 12) ^ 2 * (x (f α)) ^ 2 :=
          tsum_congr fun α => by simp [shiftOp_apply, f, mul_pow]
      _ = ((4 * (l.1 : ℝ)) ^ 12) ^ 2 * ∑' α : PWord, (x (f α)) ^ 2 := tsum_mul_left
      _ ≤ ((4 * (l.1 : ℝ)) ^ 12) ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcomp_le (sq_nonneg _)
  nlinarith [norm_nonneg (shiftOp l x),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12) (norm_nonneg x)]

/-- Eigenvector identity `T_l V_j = z_{lj} • V_j` (Section 5.2). -/
lemma shiftOp_colVec {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1) (l : ℕ+) (j : Fin n) :
    shiftOp l (colVec v z hv hz j) = z l j • colVec v z hv hz j := by
  ext ⟨p, w⟩
  simp only [shiftOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, colVec, mkProfH_apply,
    colVecCoeff, pwordL_cons, List.map_cons, List.prod_cons]
  push_cast
  have hl_pos : (0 : ℝ) < (l.1 : ℝ) := lt_of_lt_of_le zero_lt_one (pnat_one_le l)
  have hL_pos : (0 : ℝ) < (pwordL (p, w) : ℝ) := by exact_mod_cast pwordL_pos (p, w)
  have h4l : (4 * (l.1 : ℝ)) ≠ 0 := by positivity
  have hLne : (pwordL (p, w) : ℝ) ≠ 0 := hL_pos.ne'
  field_simp

/-- Tail `G⁻¹` bound for `V_j` on rows with `L(α) > B` (`B ≥ 1`):
`∑'_{L(α) > B} (G_α⁻¹ (V_j)_α)^2 ≤ (2 B^{-9} / 100)^2` (Section 5.2). -/
lemma tail_GInv_colVec_sq {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) (j : Fin n) :
    Summable (fun α : PWord => if B < (pwordL α : ℝ) then ((pwordG α)⁻¹ * colVec v z hv hz j α) ^ 2 else 0) ∧
    (∑' α : PWord, if B < (pwordL α : ℝ) then ((pwordG α)⁻¹ * colVec v z hv hz j α) ^ 2 else 0) ≤
      (2 * B ^ (-9 : ℤ) / 100) ^ 2 := by
  have hBpos : 0 < B := by linarith
  have hpt : ∀ α : PWord,
      (if B < (pwordL α : ℝ) then ((pwordG α)⁻¹ * colVec v z hv hz j α) ^ 2 else 0) ≤
        (B ^ (-18 : ℤ) / 10000) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
    intro α
    by_cases hgt : B < (pwordL α : ℝ)
    · rw [ite_eq_left hgt]
      have h1 : |colVec v z hv hz j α| ≤ ((pwordL α : ℝ) ^ 12)⁻¹ := abs_colVecCoeff_le hv hz j α
      have hGinv : (pwordG α)⁻¹ = (pwordL α : ℝ) ^ 2 / 100 := by unfold pwordG; field_simp
      rw [hGinv, mul_pow, ← sq_abs (colVec v z hv hz j α)]
      have hsq : |colVec v z hv hz j α| ^ 2 ≤ (((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hLpos : (0 : ℝ) < (pwordL α : ℝ) := by linarith
      have hpow18 : B ^ (18 : ℕ) ≤ (pwordL α : ℝ) ^ (18 : ℕ) :=
        pow_le_pow_left₀ hBpos.le hgt.le 18
      have hsimp : ((pwordL α : ℝ) ^ 2 / 100) ^ 2 * (((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 =
          (((pwordL α : ℝ) ^ (18 : ℕ))⁻¹ / 10000) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
        field_simp; ring
      have hinv18 : ((pwordL α : ℝ) ^ (18 : ℕ))⁻¹ ≤ B ^ (-18 : ℤ) := by
        rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos hBpos 18) hpow18
      calc ((pwordL α : ℝ) ^ 2 / 100) ^ 2 * |colVec v z hv hz j α| ^ 2
          ≤ ((pwordL α : ℝ) ^ 2 / 100) ^ 2 * (((pwordL α : ℝ) ^ 12)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (((pwordL α : ℝ) ^ (18 : ℕ))⁻¹ / 10000) * ((pwordL α : ℝ) ^ 2)⁻¹ := hsimp
        _ ≤ (B ^ (-18 : ℤ) / 10000) * ((pwordL α : ℝ) ^ 2)⁻¹ := by
            gcongr
    · rw [ite_eq_right hgt]; positivity
  have hsum : Summable (fun α : PWord =>
      if B < (pwordL α : ℝ) then ((pwordG α)⁻¹ * colVec v z hv hz j α) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun α => by split_ifs <;> positivity) hpt
      (summable_pwordL_inv_sq.1.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' α : PWord, (if B < (pwordL α : ℝ) then ((pwordG α)⁻¹ * colVec v z hv hz j α) ^ 2 else 0)
      ≤ ∑' α : PWord, (B ^ (-18 : ℤ) / 10000) * ((pwordL α : ℝ) ^ 2)⁻¹ :=
        Summable.tsum_le_tsum hpt hsum (summable_pwordL_inv_sq.1.mul_left _)
    _ = (B ^ (-18 : ℤ) / 10000) * ∑' α : PWord, ((pwordL α : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (B ^ (-18 : ℤ) / 10000) * 3 := by
        exact mul_le_mul_of_nonneg_left tsum_pwordL_inv_sq_lt_three.le (by positivity)
    _ ≤ (2 * B ^ (-9 : ℤ) / 100) ^ 2 := by
        have hz : (B ^ (-9 : ℤ)) ^ 2 = B ^ (-18 : ℤ) := by
          rw [← zpow_natCast, ← zpow_mul]; norm_num
        rw [div_pow, mul_pow, hz]
        have : (0 : ℝ) ≤ B ^ (-18 : ℤ) := by positivity
        nlinarith

/-- Helper splitting `GInvNormLe y (r_low + r_high)` at threshold `B ≥ 1`:
if `‖y‖ ≤ M` (giving `r_low = (B^2 / 100) * M` on `L(α) ≤ B`) and `y = ∑_j c_j V_j` with
`∑_j |c_j| ≤ S` (giving `r_high = S * (2 B^{-9} / 100)` on `L(α) > B`), then
`GInvNormLe y ((B^2 / 100) * M + S * (2 B^{-9} / 100))`! -/
lemma GInvNormLe_of_split {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    {B M S : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (y : ProfH) (c : Fin n → ℝ)
    (hy_norm : ‖y‖ ≤ M)
    (hy_eq : y = ∑ j : Fin n, c j • colVec v z hv hz j)
    (hc_sum : ∑ j : Fin n, |c j| ≤ S) :
    GInvNormLe y ((B ^ 2 / 100) * M + S * (2 * B ^ (-9 : ℤ) / 100)) := by
  let yLow : ProfH := mkProfH (fun α => if (pwordL α : ℝ) ≤ B then y α else 0) (by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_) (profH_summable_sq y)
    split_ifs <;> simp [sq_nonneg])
  let yHigh : ProfH := mkProfH (fun α => if B < (pwordL α : ℝ) then y α else 0) (by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_) (profH_summable_sq y)
    split_ifs <;> simp [sq_nonneg])
  have hy_split : y = yLow + yHigh := by
    ext α
    simp only [lp.coeFn_add, Pi.add_apply, yLow, yHigh, mkProfH_apply]
    by_cases hle : (pwordL α : ℝ) ≤ B
    · rw [ite_eq_left hle, ite_eq_right (not_lt_of_ge hle), add_zero]
    · rw [ite_eq_right hle, ite_eq_left (lt_of_not_ge hle), zero_add]
  -- Bound `yLow`: `((G_α)⁻¹ * yLow α)^2 ≤ (B^2 / 100)^2 * (y α)^2`.
  have hLow : GInvNormLe yLow ((B ^ 2 / 100) * M) := by
    have hpt : ∀ α : PWord, ((pwordG α)⁻¹ * yLow α) ^ 2 ≤ (B ^ 2 / 100) ^ 2 * (y α) ^ 2 := by
      intro α
      dsimp only [yLow, mkProfH_apply]
      by_cases hle : (pwordL α : ℝ) ≤ B
      · rw [ite_eq_left hle, mul_pow]
        have hGinv : (pwordG α)⁻¹ = (pwordL α : ℝ) ^ 2 / 100 := by unfold pwordG; field_simp
        rw [hGinv]
        have hsq : ((pwordL α : ℝ) ^ 2 / 100) ^ 2 ≤ (B ^ 2 / 100) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by gcongr) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · rw [ite_eq_right hle, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]; positivity
    have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
      ((profH_summable_sq y).mul_left _)
    refine ⟨by positivity, hsum, ?_⟩
    calc ∑' α : PWord, ((pwordG α)⁻¹ * yLow α) ^ 2
        ≤ ∑' α : PWord, (B ^ 2 / 100) ^ 2 * (y α) ^ 2 :=
          Summable.tsum_le_tsum hpt hsum ((profH_summable_sq y).mul_left _)
      _ = (B ^ 2 / 100) ^ 2 * ‖y‖ ^ 2 := by rw [tsum_mul_left, ← profH_norm_sq]
      _ ≤ (B ^ 2 / 100) ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_norm 2) (sq_nonneg _)
      _ = ((B ^ 2 / 100) * M) ^ 2 := by ring
  -- Bound `yHigh`: `G⁻¹ yHigh = ∑_j c_j • tail(G⁻¹ V_j)` in `ProfH`, apply triangle inequality!
  have hHigh : GInvNormLe yHigh (S * (2 * B ^ (-9 : ℤ) / 100)) := by
    let tailV : Fin n → ProfH := fun j =>
      mkProfH (fun α => if B < (pwordL α : ℝ) then (pwordG α)⁻¹ * colVec v z hv hz j α else 0)
        ((tail_GInv_colVec_sq hv hz hB j).1.congr fun α => by split_ifs <;> simp)
    have htail_norm : ∀ j : Fin n, ‖tailV j‖ ≤ 2 * B ^ (-9 : ℤ) / 100 := fun j => by
      have hsq : ‖tailV j‖ ^ 2 ≤ (2 * B ^ (-9 : ℤ) / 100) ^ 2 := by
        rw [profH_norm_sq]
        have h1 := (tail_GInv_colVec_sq hv hz hB j).2
        exact (tsum_congr fun α => by dsimp only [tailV, mkProfH_apply]; split_ifs <;> simp).trans_le h1
      nlinarith [norm_nonneg (tailV j), show (0 : ℝ) ≤ 2 * B ^ (-9 : ℤ) / 100 by positivity]
    let wHigh : ProfH := ∑ j : Fin n, c j • tailV j
    have hw_eq : ∀ α : PWord, (pwordG α)⁻¹ * yHigh α = wHigh α := fun α => by
      simp only [yHigh, mkProfH_apply, wHigh, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, tailV]
      by_cases hgt : B < (pwordL α : ℝ)
      · simp only [ite_eq_left hgt]
        rw [hy_eq, lp.coeFn_sum]
        simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp [hgt]
    have hw_norm : ‖wHigh‖ ≤ S * (2 * B ^ (-9 : ℤ) / 100) := by
      calc ‖wHigh‖ ≤ ∑ j : Fin n, ‖c j • tailV j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |c j| * ‖tailV j‖ :=
            Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin n, |c j| * (2 * B ^ (-9 : ℤ) / 100) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htail_norm j) (abs_nonneg _)
        _ = (∑ j : Fin n, |c j|) * (2 * B ^ (-9 : ℤ) / 100) := (Finset.sum_mul ..).symm
        _ ≤ S * (2 * B ^ (-9 : ℤ) / 100) := mul_le_mul_of_nonneg_right hc_sum (by positivity)
    refine ⟨by positivity, (profH_summable_sq wHigh).congr fun α => by rw [hw_eq α], ?_⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg wHigh) hw_norm 2
    rw [profH_norm_sq] at hsq
    exact (tsum_congr fun α => by rw [hw_eq α]).trans_le hsq
  rw [hy_split]
  exact GInvNormLe_add hLow hHigh

/-! ### Part 5: Shared Priority Bisection & Direction-Discarding Core (Section 5.3) -/

/-- Minimum-norm separation on a compact convex subset `K` of a finite-dimensional inner product
subspace `W ≤ ProfH`: if `0 ∉ K`, there exists a unit vector `u ∈ W` such that `∀ y ∈ K, 0 < ⟪u, y⟫`. -/
private lemma exists_unit_separating_zero {W : Submodule ℝ ProfH}
    {K : Set ProfH} (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKW : K ⊆ (W : Set ProfH)) (h0 : (0 : ProfH) ∉ K) :
    ∃ u ∈ W, ‖u‖ = 1 ∧ ∀ y ∈ K, 0 < ⟪u, y⟫ := by
  have hcont : ContinuousOn (fun y : ProfH => ‖y‖ ^ 2) K :=
    (continuous_norm.pow 2).continuousOn
  obtain ⟨y0, hy0K, hy0min⟩ := hKcomp.exists_isMinOn hKne hcont
  have hy0_ne : y0 ≠ 0 := fun h => h0 (h ▸ hy0K)
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0_ne
  let u : ProfH := ‖y0‖⁻¹ • y0
  have huW : u ∈ W := W.smul_mem _ (hKW hy0K)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy0_pos), inv_mul_cancel₀ hy0_pos.ne']
  refine ⟨u, huW, hu_norm, fun y hyK => ?_⟩
  -- For all `t ∈ (0, 1]`, `y0 + t (y - y0) ∈ K`, so `‖y0 + t (y - y0)‖^2 ≥ ‖y0‖^2`,
  -- giving `2 ⟪y0, y - y0⟫ + t ‖y - y0‖^2 ≥ 0`; letting `t → 0+` gives `⟪y0, y⟫ ≥ ‖y0‖^2 > 0`!
  have hge : 0 ≤ ⟪y0, y - y0⟫ := by
    by_contra hlt
    push Not at hlt
    let M : ℝ := ‖y - y0‖ ^ 2 + 1
    let t : ℝ := min 1 ((-⟪y0, y - y0⟫) / M)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hmem : y0 + t • (y - y0) ∈ K := by
      have heq : y0 + t • (y - y0) = (1 - t) • y0 + t • y := by module
      rw [heq]; exact hKconv hy0K hyK (by linarith) ht_pos.le (by ring)
    have hmin : ‖y0‖ ^ 2 ≤ ‖y0 + t • (y - y0)‖ ^ 2 := hy0min hmem
    have hexp : ‖y0 + t • (y - y0)‖ ^ 2 =
        ‖y0‖ ^ 2 + 2 * t * ⟪y0, y - y0⟫ + t ^ 2 * ‖y - y0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (y - y0) y0]
      ring
    have ht_M : t * M ≤ -⟪y0, y - y0⟫ := by
      have : t ≤ (-⟪y0, y - y0⟫) / M := min_le_right _ _
      exact (le_div_iff₀ (by positivity : 0 < M)).mp this
    have hneg : 2 * t * ⟪y0, y - y0⟫ + t ^ 2 * ‖y - y0‖ ^ 2 < 0 := by
      have h1 : t * ‖y - y0‖ ^ 2 < t * M := mul_lt_mul_of_pos_left (by dsimp only [M]; linarith) ht_pos
      nlinarith
    linarith
  have hinner_ge : ‖y0‖ ^ 2 ≤ ⟪y0, y⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hge
    linarith
  dsimp only [u]
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hy0_pos) (lt_of_lt_of_le (sq_pos_of_pos hy0_pos) hinner_ge)

/-- Fixed finite candidate set of marks avoiding any finite forbidden set `F` (Section 5.3):
for depth `D = Nat.clog 2 n` (`1 ≤ n`), inside each dyadic cell `r ∈ Fin (2^D)`, each cell size
`a ∈ {1, ..., 20002}`, and each subinterval `i ∈ Fin a`, we place `F.card + 1` evenly spaced points
inside the middle third `[(i + 1/3)/a, (i + 2/3)/a]` of the cell! -/
noncomputable def profileCandidateSet (n : ℕ) (F : Finset ℝ) : Finset ℝ :=
  let D : ℕ := Nat.clog 2 n
  let M : ℕ := F.card + 1
  (Finset.univ : Finset (Fin (2 ^ D))).biUnion fun r =>
    (Finset.Icc 1 20002).biUnion fun a =>
      (Finset.range a).biUnion fun i =>
        (Finset.range M).image fun (s : ℕ) =>
          ((r.1 : ℝ) + ((i : ℝ) + (1 / 3 : ℝ) + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)) /
            ((2 ^ D : ℕ) : ℝ)

/-- Single dyadic bisection step (Section 5.3): splits `S` at `mid = (a + b) / 2` while refining
active subspace `W' ≤ W` and extending the discarded orthonormal family `disc'`. -/
private theorem priority_bisection_step {n : ℕ}
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    (q : Fin n → ℝ → ℝ)
    (hq_mono : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 → 0 < q j b - q j a)
    (hq_mid : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 →
      (1 / 3 : ℝ) ≤ (q j ((a + b) / 2) - q j a) / (q j b - q j a) ∧
      (q j ((a + b) / 2) - q j a) / (q j b - q j a) ≤ 2 / 3)
    (htransfer : ∀ (a b t : ℝ), 0 ≤ a → a < b → b ≤ 1 → a ≤ t → t ≤ b →
      ∃ R : ProfH →L[ℝ] ProfH,
        (∀ j : Fin n, R (colVec v z hv hz j) =
          ((q j t - q j a) / (q j b - q j a)) • colVec v z hv hz j) ∧
        (∀ (S : Finset (Fin n)) (ea eb : ProfH),
          ‖ea‖ ≤ 10000 → ‖eb‖ ≤ 10000 →
          eb - ea = (∑ j ∈ S, colVec v z hv hz j) - ∑ j : Fin n, (q j b - q j a) • colVec v z hv hz j →
          GInvNormLe (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {P S : Finset (Fin n)} (hPS : Disjoint P S)
    {W : Submodule ℝ ProfH} (hWU : W ≤ Submodule.span ℝ (Set.range (colVec v z hv hz)))
    {k : ℕ} (disc : Fin k → ProfH)
    (hdisc_on : Orthonormal ℝ disc)
    (hdisc_mem : ∀ i, disc i ∈ Submodule.span ℝ (Set.range (colVec v z hv hz)))
    (hdisc_orth : ∀ i, ∀ w ∈ W, ⟪disc i, w⟫ = 0)
    (hspan : ∀ u ∈ Submodule.span ℝ (Set.range (colVec v z hv hz)),
      (∀ i, ⟪disc i, u⟫ = 0) → u ∈ W)
    (hW_ends : ∀ f ∈ W,
      |⟪f, (∑ j ∈ P, colVec v z hv hz j) - ∑ j : Fin n, q j a • colVec v z hv hz j⟫| ≤ hTest f ∧
      |⟪f, (∑ j ∈ P ∪ S, colVec v z hv hz j) - ∑ j : Fin n, q j b • colVec v z hv hz j⟫| ≤ hTest f)
    (hD_inv : ∀ i : Fin k, ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
      |⟪disc i, (∑ j ∈ P ∪ Q, colVec v z hv hz j) - ∑ j : Fin n, q j t • colVec v z hv hz j⟫| ≤
        8 * hTest (disc i)) :
    ∃ (SL : Finset (Fin n)) (W' : Submodule ℝ ProfH) (k' : ℕ) (disc' : Fin k' → ProfH),
      SL ⊆ S ∧ W' ≤ W ∧
      Orthonormal ℝ disc' ∧
      (∀ i, disc' i ∈ Submodule.span ℝ (Set.range (colVec v z hv hz))) ∧
      (∀ i, ∀ w ∈ W', ⟪disc' i, w⟫ = 0) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range (colVec v z hv hz)),
        (∀ i, ⟪disc' i, u⟫ = 0) → u ∈ W') ∧
      (∀ f ∈ W',
        |⟪f, (∑ j ∈ P ∪ SL, colVec v z hv hz j) - ∑ j : Fin n, q j ((a + b) / 2) • colVec v z hv hz j⟫| ≤
          hTest f) ∧
      (∀ i : Fin k', ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
        |⟪disc' i, (∑ j ∈ P ∪ Q, colVec v z hv hz j) - ∑ j : Fin n, q j t • colVec v z hv hz j⟫| ≤
          8 * hTest (disc' i)) := by
  classical
  let V : Fin n → ProfH := colVec v z hv hz
  let U : Submodule ℝ ProfH := Submodule.span ℝ (Set.range V)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range V)
  have hV_mem : ∀ j : Fin n, V j ∈ U := fun j => Submodule.subset_span ⟨j, rfl⟩
  let ea : ProfH := (∑ j ∈ P, V j) - ∑ j : Fin n, q j a • V j
  let eb : ProfH := (∑ j ∈ P ∪ S, V j) - ∑ j : Fin n, q j b • V j
  have hea_U : ea ∈ U := U.sub_mem (U.sum_mem fun j _ => hV_mem j) (U.sum_mem fun j _ => U.smul_mem _ (hV_mem j))
  have heb_U : eb ∈ U := U.sub_mem (U.sum_mem fun j _ => hV_mem j) (U.sum_mem fun j _ => U.smul_mem _ (hV_mem j))
  have hD_ea : ∀ i : Fin k, |⟪disc i, ea⟫| ≤ 8 * hTest (disc i) := fun i => by
    simpa [ea] using hD_inv i a ⟨le_rfl, hab.le⟩ ∅ (Finset.empty_subset S)
  have hD_eb : ∀ i : Fin k, |⟪disc i, eb⟫| ≤ 8 * hTest (disc i) := fun i => by
    simpa [eb] using hD_inv i b ⟨hab.le, le_rfl⟩ S (Finset.Subset.refl S)
  have hea_norm : ‖ea‖ ≤ 10000 :=
    norm_le_ten_thousand_of_active_and_discarded hWU disc hdisc_on hdisc_mem hdisc_orth hspan
      hea_U (fun f hf => (hW_ends f hf).1) hD_ea
  have heb_norm : ‖eb‖ ≤ 10000 :=
    norm_le_ten_thousand_of_active_and_discarded hWU disc hdisc_on hdisc_mem hdisc_orth hspan
      heb_U (fun f hf => (hW_ends f hf).2) hD_eb
  let E : ProfH := eb - ea
  have hE_eq : E = (∑ j ∈ S, V j) - ∑ j : Fin n, (q j b - q j a) • V j := by
    dsimp only [E, eb, ea]
    rw [Finset.sum_union hPS]
    have hsub_q : (∑ j : Fin n, q j b • V j) - (∑ j : Fin n, q j a • V j) =
        ∑ j : Fin n, (q j b - q j a) • V j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [← hsub_q]; abel
  let mid : ℝ := (a + b) / 2
  have ham : a ≤ mid := by dsimp only [mid]; linarith
  have hmb : mid ≤ b := by dsimp only [mid]; linarith
  obtain ⟨Rmid, hRmid_V, hRmid_err⟩ := htransfer a b mid ha hab hb ham hmb
  have hRmid_G : GInvNormLe (Rmid E - ((mid - a) / (b - a)) • E) 1 :=
    hRmid_err S ea eb hea_norm heb_norm hE_eq
  have hmid_id : ∀ (t : ℝ) (Rt : ProfH →L[ℝ] ProfH),
      (∀ j : Fin n, Rt (V j) = ((q j t - q j a) / (q j b - q j a)) • V j) →
      ∀ x : Fin n → ℝ,
        ((∑ j ∈ P, V j) + ∑ j ∈ S, x j • V j) - ∑ j : Fin n, q j t • V j =
        ea + Rt E + ∑ j ∈ S, (x j - (q j t - q j a) / (q j b - q j a)) • V j := by
    intro t Rt hRt x
    have hRtE : Rt E = (∑ j ∈ S, ((q j t - q j a) / (q j b - q j a)) • V j) -
        ∑ j : Fin n, (q j t - q j a) • V j := by
      rw [hE_eq, map_sub, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => hRt j
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hRt j, smul_smul]
        have hne : q j b - q j a ≠ 0 := (hq_mono j a b ha hab hb).ne'
        rw [mul_div_cancel₀ _ hne]
    rw [hRtE]
    have hS_comb : (∑ j ∈ S, ((q j t - q j a) / (q j b - q j a)) • V j) +
        ∑ j ∈ S, (x j - (q j t - q j a) / (q j b - q j a)) • V j = ∑ j ∈ S, x j • V j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, add_sub_cancel]
    have hq_comb : (∑ j : Fin n, q j a • V j) + ∑ j : Fin n, (q j t - q j a) • V j =
        ∑ j : Fin n, q j t • V j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, add_sub_cancel]
    dsimp only [ea]
    rw [← hS_comb, ← hq_comb]; abel
  have hbase_bound : ∀ (t : ℝ) (ht1 : a ≤ t) (ht2 : t ≤ b) (Rt : ProfH →L[ℝ] ProfH),
      GInvNormLe (Rt E - ((t - a) / (b - a)) • E) 1 →
      ∀ f ∈ W, |⟪f, ea + Rt E⟫| ≤ 2 * hTest f := by
    intro t ht1 ht2 Rt hRtG f hfW
    let θ : ℝ := (t - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hsplit : ea + Rt E = ((1 - θ) • ea + θ • eb) + (Rt E - θ • E) := by
      dsimp only [E]; module
    rw [hsplit, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : |(1 - θ) * ⟪f, ea⟫ + θ * ⟪f, eb⟫| ≤ hTest f := by
      calc |(1 - θ) * ⟪f, ea⟫ + θ * ⟪f, eb⟫|
          ≤ |(1 - θ) * ⟪f, ea⟫| + |θ * ⟪f, eb⟫| := abs_add_le _ _
        _ = (1 - θ) * |⟪f, ea⟫| + θ * |⟪f, eb⟫| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * hTest f + θ * hTest f := by
            linarith [mul_le_mul_of_nonneg_left (hW_ends f hfW).1 (by linarith : 0 ≤ 1 - θ),
                      mul_le_mul_of_nonneg_left (hW_ends f hfW).2 hθ0]
        _ = hTest f := by ring
    have h2 : |⟪f, Rt E - θ • E⟫| ≤ hTest f := by
      simpa using abs_inner_le_of_GInvNormLe hRtG f
    calc |(1 - θ) * ⟪f, ea⟫ + θ * ⟪f, eb⟫ + ⟪f, Rt E - θ • E⟫|
        ≤ |(1 - θ) * ⟪f, ea⟫ + θ * ⟪f, eb⟫| + |⟪f, Rt E - θ • E⟫| := abs_add_le _ _
      _ ≤ hTest f + hTest f := add_le_add h1 h2
      _ = 2 * hTest f := by ring
  let cube : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hcube_comp : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hcube_conv : Convex ℝ cube := convex_pi fun _ _ => convex_Icc (0 : ℝ) 1
  have hcube_ne : cube.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  let rawMid : (Fin n → ℝ) → ProfH := fun x =>
    ea + Rmid E + ∑ j ∈ S, (x j - (q j mid - q j a) / (q j b - q j a)) • V j
  have hraw_cont : Continuous rawMid := by
    unfold rawMid
    refine continuous_const.add (continuous_finsetSum S fun j _ => ?_)
    exact ((continuous_apply j).sub continuous_const).smul continuous_const
  have hloop : ∀ (dim : ℕ) (Wc : Submodule ℝ ProfH),
      Wc ≤ W → Module.finrank ℝ Wc ≤ dim →
      ∀ (kc : ℕ) (discc : Fin kc → ProfH),
        Orthonormal ℝ discc →
        (∀ i, discc i ∈ U) →
        (∀ i, ∀ w ∈ Wc, ⟪discc i, w⟫ = 0) →
        (∀ u ∈ U, (∀ i, ⟪discc i, u⟫ = 0) → u ∈ Wc) →
        (∀ i : Fin kc, ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
          |⟪discc i, (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j⟫| ≤ 8 * hTest (discc i)) →
        ∃ (SL : Finset (Fin n)) (W' : Submodule ℝ ProfH) (k' : ℕ) (disc' : Fin k' → ProfH),
          SL ⊆ S ∧ W' ≤ Wc ∧
          Orthonormal ℝ disc' ∧
          (∀ i, disc' i ∈ U) ∧
          (∀ i, ∀ w ∈ W', ⟪disc' i, w⟫ = 0) ∧
          (∀ u ∈ U, (∀ i, ⟪disc' i, u⟫ = 0) → u ∈ W') ∧
          (∀ f ∈ W', |⟪f, (∑ j ∈ P ∪ SL, V j) - ∑ j : Fin n, q j mid • V j⟫| ≤ hTest f) ∧
          (∀ i : Fin k', ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
            |⟪disc' i, (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j⟫| ≤ 8 * hTest (disc' i)) := by
    intro dim
    induction dim with
    | zero =>
      intro Wc hWcW hdim0 kc discc hdon hdmem hdorth hdspan hdinv
      have : FiniteDimensional ℝ Wc := Submodule.finiteDimensional_of_le (hWcW.trans hWU)
      have hWc_bot : Wc = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim0)
      refine ⟨∅, Wc, kc, discc, Finset.empty_subset S, le_rfl, hdon, hdmem, hdorth, hdspan,
        fun f hf => ?_, hdinv⟩
      rw [hWc_bot, Submodule.mem_bot] at hf
      subst hf; simp [hTest]
    | succ dim ih =>
      intro Wc hWcW hdim_le kc discc hdon hdmem hdorth hdspan hdinv
      have : FiniteDimensional ℝ Wc := Submodule.finiteDimensional_of_le (hWcW.trans hWU)
      have : CompleteSpace Wc := FiniteDimensional.complete ℝ Wc
      let projWc : ProfH →L[ℝ] ProfH := Wc.starProjection
      let K : Set ProfH := (fun x => projWc (rawMid x)) '' cube
      have hK_ne : K.Nonempty := hcube_ne.image _
      have hK_comp : IsCompact K := hcube_comp.image (projWc.continuous.comp hraw_cont)
      have hK_conv : Convex ℝ K := by
        intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12
        rcases hy₁ with ⟨x₁, hx₁, rfl⟩
        rcases hy₂ with ⟨x₂, hx₂, rfl⟩
        refine ⟨c₁ • x₁ + c₂ • x₂, hcube_conv hx₁ hx₂ hc₁ hc₂ hc12, ?_⟩
        dsimp only
        have haff : rawMid (c₁ • x₁ + c₂ • x₂) = c₁ • rawMid x₁ + c₂ • rawMid x₂ := by
          dsimp only [rawMid]
          have h1 : ea + Rmid E = c₁ • (ea + Rmid E) + c₂ • (ea + Rmid E) := by
            rw [← add_smul, hc12, one_smul]
          have h2 : ∑ j ∈ S, ((c₁ • x₁ + c₂ • x₂) j - (q j mid - q j a) / (q j b - q j a)) • V j =
              c₁ • (∑ j ∈ S, (x₁ j - (q j mid - q j a) / (q j b - q j a)) • V j) +
              c₂ • (∑ j ∈ S, (x₂ j - (q j mid - q j a) / (q j b - q j a)) • V j) := by
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_smul, ← add_smul]
            congr 1
            calc c₁ * x₁ j + c₂ * x₂ j - (q j mid - q j a) / (q j b - q j a)
                = c₁ * x₁ j + c₂ * x₂ j - (c₁ + c₂) * ((q j mid - q j a) / (q j b - q j a)) := by
                    rw [hc12, one_mul]
              _ = c₁ * (x₁ j - (q j mid - q j a) / (q j b - q j a)) +
                  c₂ * (x₂ j - (q j mid - q j a) / (q j b - q j a)) := by ring
          rw [h2]
          conv_lhs => rw [h1]
          simp only [smul_add]
          abel
        rw [haff, map_add, map_smul, map_smul]
      have hK_sub : K ⊆ (Wc : Set ProfH) := by
        rintro _ ⟨x, _, rfl⟩; exact Submodule.starProjection_apply_mem Wc (rawMid x)
      by_cases h0K : (0 : ProfH) ∈ K
      · rcases h0K with ⟨x, hxcube, hx0⟩
        dsimp only at hx0
        have hx_range : ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1 := fun j => hxcube j (Set.mem_univ j)
        let xS : Fin n → ℝ := fun j => if j ∈ S then x j else 0
        have hxS_range : ∀ j : Fin n, 0 ≤ xS j ∧ xS j ≤ 1 := fun j => by
          dsimp only [xS]; by_cases hj : j ∈ S
          · rw [ite_eq_left hj]; exact hx_range j
          · rw [ite_eq_right hj]; exact ⟨le_rfl, zero_le_one⟩
        obtain ⟨x', hx'_bin, hx'_int, hx'_G⟩ := endpoint_round hv hz xS hxS_range
        let SL : Finset (Fin n) := S.filter (fun j => x' j = 1)
        have hSL_sub : SL ⊆ S := Finset.filter_subset _ _
        have hx'_off : ∀ j ∉ S, x' j = 0 := fun j hj => by
          have h0 : xS j = 0 := by simp [xS, hj]
          rw [hx'_int j (Or.inl h0), h0]
        have hemid_eq : (∑ j ∈ P ∪ SL, V j) - ∑ j : Fin n, q j mid • V j =
            rawMid x + ∑ j : Fin n, (x' j - xS j) • V j := by
          have hP_SL : Disjoint P SL := hPS.mono_right hSL_sub
          have hsum_SL : ∑ j ∈ SL, V j = ∑ j ∈ S, x' j • V j := by
            rw [← Finset.sum_filter_add_sum_filter_not S (fun j => x' j = 1)]
            have h1 : ∑ j ∈ S.filter (fun j => x' j = 1), x' j • V j = ∑ j ∈ SL, V j :=
              Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2, one_smul]
            have h2 : ∑ j ∈ S.filter (fun j => ¬x' j = 1), x' j • V j = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hne := (Finset.mem_filter.mp hj).2
                rcases hx'_bin j with h0 | h1'
                · rw [h0, zero_smul]
                · exact (hne h1').elim
            rw [h1, h2, add_zero]
          have hdiff_S : ∑ j : Fin n, (x' j - xS j) • V j = ∑ j ∈ S, (x' j - x j) • V j := by
            have hsub : ∑ j : Fin n, (x' j - xS j) • V j = ∑ j ∈ S, (x' j - xS j) • V j := by
              symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
              rw [hx'_off j hj, show xS j = 0 by simp [xS, hj], sub_self, zero_smul]
            rw [hsub]
            exact Finset.sum_congr rfl fun j hj => by simp [xS, hj]
          have hmid_x' := hmid_id mid Rmid hRmid_V x'
          rw [Finset.sum_union hP_SL, hsum_SL, hmid_x', hdiff_S]
          dsimp only [rawMid]
          conv_rhs => rw [add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [← add_smul]; congr 1; ring
        refine ⟨SL, Wc, kc, discc, hSL_sub, le_rfl, hdon, hdmem, hdorth, hdspan, fun f hfWc => ?_, hdinv⟩
        have hf_raw0 : ⟪f, rawMid x⟫ = 0 := by
          have h1 : ⟪f, projWc (rawMid x)⟫ = ⟪f, rawMid x⟫ := by
            have hdiff := Submodule.inner_right_of_mem_orthogonal hfWc
              (Submodule.sub_starProjection_mem_orthogonal (K := Wc) (rawMid x))
            rw [inner_sub_right] at hdiff
            dsimp only [projWc]
            linarith
          rw [← h1, hx0, inner_zero_right]
        rw [hemid_eq, inner_add_right, hf_raw0, zero_add]
        simpa using abs_inner_le_of_GInvNormLe hx'_G f
      · obtain ⟨u, huWc, hu_norm, hu_pos⟩ :=
          exists_unit_separating_zero hK_ne hK_comp hK_conv hK_sub h0K
        have huW : u ∈ W := hWcW huWc
        have huU : u ∈ U := hWU huW
        have hu_raw_pos : ∀ x ∈ cube, 0 < ⟪u, rawMid x⟫ := fun x hx => by
          have h1 : ⟪u, projWc (rawMid x)⟫ = ⟪u, rawMid x⟫ := by
            have hdiff := Submodule.inner_right_of_mem_orthogonal huWc
              (Submodule.sub_starProjection_mem_orthogonal (K := Wc) (rawMid x))
            rw [inner_sub_right] at hdiff
            dsimp only [projWc]
            linarith
          rw [← h1]; exact hu_pos _ ⟨x, hx, rfl⟩
        let xAdv : Fin n → ℝ := fun j => if 0 < ⟪u, V j⟫ then 0 else 1
        have hxAdv_cube : xAdv ∈ cube := fun j _ => by
          dsimp only [xAdv]; split_ifs <;> constructor <;> norm_num
        have hpos_adv := hu_raw_pos xAdv hxAdv_cube
        have hsum_abs_le : ∑ j ∈ S, |⟪u, V j⟫| ≤ 6 * hTest u := by
          have hbase := hbase_bound mid ham hmb Rmid hRmid_G u huW
          have hterm : ∀ j ∈ S,
              (xAdv j - (q j mid - q j a) / (q j b - q j a)) * ⟪u, V j⟫ ≤
                -(1 / 3 : ℝ) * |⟪u, V j⟫| := fun j _ => by
            have hrm := hq_mid j a b ha hab hb
            dsimp only [xAdv]
            by_cases hp : 0 < ⟪u, V j⟫
            · rw [ite_eq_left hp, abs_of_pos hp]; nlinarith [hrm.1]
            · rw [ite_eq_right hp, abs_of_nonpos (le_of_not_gt hp)]; nlinarith [hrm.2]
          have hsum_rew : ⟪u, rawMid xAdv⟫ =
              ⟪u, ea + Rmid E⟫ + ∑ j ∈ S, (xAdv j - (q j mid - q j a) / (q j b - q j a)) * ⟪u, V j⟫ := by
            dsimp only [rawMid]
            rw [inner_add_right, inner_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ => real_inner_smul_right ..
          have hsum_le : ∑ j ∈ S, (xAdv j - (q j mid - q j a) / (q j b - q j a)) * ⟪u, V j⟫ ≤
              -(1 / 3 : ℝ) * ∑ j ∈ S, |⟪u, V j⟫| := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          have habs_base : ⟪u, ea + Rmid E⟫ ≤ 2 * hTest u := (abs_le.mp hbase).2
          linarith
        have hu_inv : ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
            |⟪u, (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j⟫| ≤ 8 * hTest u := by
          intro t ht Q hQS
          obtain ⟨Rt, hRt_V, hRt_err⟩ := htransfer a b t ha hab hb ht.1 ht.2
          have hRt_G : GInvNormLe (Rt E - ((t - a) / (b - a)) • E) 1 :=
            hRt_err S ea eb hea_norm heb_norm hE_eq
          have hbase_t := hbase_bound t ht.1 ht.2 Rt hRt_G u huW
          let xQ : Fin n → ℝ := fun j => if j ∈ Q then 1 else 0
          have hPQ : Disjoint P Q := hPS.mono_right hQS
          have hsumQ : ∑ j ∈ Q, V j = ∑ j ∈ S, xQ j • V j := by
            symm
            rw [← Finset.sum_subset hQS (fun j _ hj => by simp [xQ, hj])]
            exact Finset.sum_congr rfl fun j hj => by simp [xQ, hj]
          have hvec_eq : (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j =
              ea + Rt E + ∑ j ∈ S, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j := by
            rw [Finset.sum_union hPQ, hsumQ]
            exact hmid_id t Rt hRt_V xQ
          rw [hvec_eq, inner_add_right, inner_sum]
          have hrem_le : |∑ j ∈ S, ⟪u, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j⟫| ≤
              ∑ j ∈ S, |⟪u, V j⟫| := by
            calc |∑ j ∈ S, ⟪u, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j⟫|
                ≤ ∑ j ∈ S, |⟪u, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j⟫| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ S, |⟪u, V j⟫| := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [real_inner_smul_right, abs_mul]
                  have hden : 0 < q j b - q j a := hq_mono j a b ha hab hb
                  have hr0 : 0 ≤ (q j t - q j a) / (q j b - q j a) := by
                    apply div_nonneg _ hden.le
                    by_cases hta : a = t
                    · subst hta; simp
                    · exact (hq_mono j a t ha (lt_of_le_of_ne ht.1 hta) (ht.2.trans hb)).le
                  have hr1 : (q j t - q j a) / (q j b - q j a) ≤ 1 := by
                    rw [div_le_one hden]
                    by_cases htb : t = b
                    · subst htb; simp
                    · have := hq_mono j t b (ha.trans ht.1) (lt_of_le_of_ne ht.2 htb) hb
                      linarith
                  have hx01 : 0 ≤ xQ j ∧ xQ j ≤ 1 := by dsimp only [xQ]; split_ifs <;> norm_num
                  have habs1 : |xQ j - (q j t - q j a) / (q j b - q j a)| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith
                  calc |xQ j - (q j t - q j a) / (q j b - q j a)| * |⟪u, V j⟫|
                      ≤ 1 * |⟪u, V j⟫| := mul_le_mul_of_nonneg_right habs1 (abs_nonneg _)
                    _ = |⟪u, V j⟫| := one_mul _
          calc |⟪u, ea + Rt E⟫ + ∑ j ∈ S, ⟪u, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j⟫|
              ≤ |⟪u, ea + Rt E⟫| + |∑ j ∈ S, ⟪u, (xQ j - (q j t - q j a) / (q j b - q j a)) • V j⟫| :=
                abs_add_le _ _
            _ ≤ 2 * hTest u + 6 * hTest u := by linarith
            _ = 8 * hTest u := by ring
        let Wc' : Submodule ℝ ProfH := Wc ⊓ (Submodule.span ℝ ({u} : Set ProfH))ᗮ
        have hWc'_le : Wc' ≤ Wc := inf_le_left
        have hWc'_lt : Wc' < Wc := lt_of_le_of_ne hWc'_le fun hEq => by
          have hu_mem : u ∈ Wc' := hEq ▸ huWc
          have hu_orth : u ∈ (Submodule.span ℝ ({u} : Set ProfH))ᗮ := hu_mem.2
          have h0 : ⟪u, u⟫ = 0 := hu_orth u (Submodule.subset_span (Set.mem_singleton u))
          rw [real_inner_self_eq_norm_sq, hu_norm] at h0
          norm_num at h0
        have hdim_lt : Module.finrank ℝ Wc' < Module.finrank ℝ Wc :=
          Submodule.finrank_lt_finrank_of_lt hWc'_lt
        let discc' : Fin (kc + 1) → ProfH := Fin.snoc discc u
        have hdon' : Orthonormal ℝ discc' := by
          refine ⟨fun i => ?_, fun i₁ i₂ => ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [discc', hu_norm]
            · simpa [discc'] using hdon.1 j
          · refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
            · refine Fin.lastCases (fun h => (h rfl).elim) (fun j₂ _ => ?_) i₂
              simp only [discc', Fin.snoc_last, Fin.snoc_castSucc]
              rw [real_inner_comm]; exact hdorth j₂ u huWc
            · refine Fin.lastCases (fun _ => ?_) (fun j₂ hne' => ?_) i₂
              · simp only [discc', Fin.snoc_last, Fin.snoc_castSucc]
                exact hdorth j₁ u huWc
              · simp only [discc', Fin.snoc_castSucc]
                exact hdon.2 (fun h => hne' (by subst h; rfl))
        have hdmem' : ∀ i : Fin (kc + 1), discc' i ∈ U :=
          Fin.lastCases (by simpa [discc'] using huU) (fun j => by simpa [discc'] using hdmem j)
        have hdorth' : ∀ i : Fin (kc + 1), ∀ w ∈ Wc', ⟪discc' i, w⟫ = 0 := fun i w hw => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [discc', Fin.snoc_last]
            exact hw.2 u (Submodule.subset_span (Set.mem_singleton u))
          · simp only [discc', Fin.snoc_castSucc]
            exact hdorth j w hw.1
        have hdspan' : ∀ v ∈ U, (∀ i : Fin (kc + 1), ⟪discc' i, v⟫ = 0) → v ∈ Wc' := fun v hvU hv0 => by
          refine ⟨hdspan v hvU (fun j => by simpa [discc'] using hv0 j.castSucc), ?_⟩
          show v ∈ (Submodule.span ℝ ({u} : Set ProfH))ᗮ
          rw [Submodule.mem_orthogonal]
          intro y hy
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [real_inner_smul_left]
          have h0 : ⟪u, v⟫ = 0 := by simpa [discc'] using hv0 (Fin.last kc)
          rw [h0, mul_zero]
        have hdinv' : ∀ i : Fin (kc + 1), ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
            |⟪discc' i, (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j⟫| ≤ 8 * hTest (discc' i) :=
          Fin.lastCases (by simpa [discc'] using hu_inv) (fun j => by simpa [discc'] using hdinv j)
        obtain ⟨SL, W', k', disc', hSL, hW'le, h1, h2, h3, h4, h5, h6⟩ :=
          ih Wc' (hWc'_le.trans hWcW) (by omega) (kc + 1) discc' hdon' hdmem' hdorth' hdspan' hdinv'
        exact ⟨SL, W', k', disc', hSL, hW'le.trans hWc'_le, h1, h2, h3, h4, h5, h6⟩
  exact hloop (Module.finrank ℝ W) W le_rfl le_rfl k disc hdisc_on hdisc_mem hdisc_orth hspan hD_inv

/-- Recursive dyadic bisection tree of depth `depth` (Section 5.3). -/
private theorem priority_bisection_tree {n : ℕ}
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    (q : Fin n → ℝ → ℝ)
    (hq_mono : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 → 0 < q j b - q j a)
    (hq_mid : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 →
      (1 / 3 : ℝ) ≤ (q j ((a + b) / 2) - q j a) / (q j b - q j a) ∧
      (q j ((a + b) / 2) - q j a) / (q j b - q j a) ≤ 2 / 3)
    (htransfer : ∀ (a b t : ℝ), 0 ≤ a → a < b → b ≤ 1 → a ≤ t → t ≤ b →
      ∃ R : ProfH →L[ℝ] ProfH,
        (∀ j : Fin n, R (colVec v z hv hz j) =
          ((q j t - q j a) / (q j b - q j a)) • colVec v z hv hz j) ∧
        (∀ (S : Finset (Fin n)) (ea eb : ProfH),
          ‖ea‖ ≤ 10000 → ‖eb‖ ≤ 10000 →
          eb - ea = (∑ j ∈ S, colVec v z hv hz j) - ∑ j : Fin n, (q j b - q j a) • colVec v z hv hz j →
          GInvNormLe (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) 1))
    (depth : ℕ) :
    ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    ∀ (P S : Finset (Fin n)), Disjoint P S →
    ∀ (W : Submodule ℝ ProfH), W ≤ Submodule.span ℝ (Set.range (colVec v z hv hz)) →
    ∀ (k : ℕ) (disc : Fin k → ProfH),
      Orthonormal ℝ disc →
      (∀ i, disc i ∈ Submodule.span ℝ (Set.range (colVec v z hv hz))) →
      (∀ i, ∀ w ∈ W, ⟪disc i, w⟫ = 0) →
      (∀ u ∈ Submodule.span ℝ (Set.range (colVec v z hv hz)), (∀ i, ⟪disc i, u⟫ = 0) → u ∈ W) →
    let V := colVec v z hv hz
    let ea : ProfH := (∑ j ∈ P, V j) - ∑ j : Fin n, q j a • V j
    let eb : ProfH := (∑ j ∈ P ∪ S, V j) - ∑ j : Fin n, q j b • V j
    (∀ f ∈ W, |⟪f, ea⟫| ≤ hTest f ∧ |⟪f, eb⟫| ≤ hTest f) →
    (∀ i : Fin k, ∀ t ∈ Set.Icc a b, ∀ Q : Finset (Fin n), Q ⊆ S →
      |⟪disc i, (∑ j ∈ P ∪ Q, V j) - ∑ j : Fin n, q j t • V j⟫| ≤ 8 * hTest (disc i)) →
    ∃ cell : Fin (2 ^ depth) → Finset (Fin n),
      (∀ r₁ r₂ : Fin (2 ^ depth), r₁ ≠ r₂ → Disjoint (cell r₁) (cell r₂)) ∧
      (Finset.univ.biUnion cell = S) ∧
      (∀ r : Fin (2 ^ depth),
        let xr : ℝ := a + ((r.1 : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (b - a)
        let xr1 : ℝ := a + (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (b - a)
        let prevR : Finset (Fin n) :=
          P ∪ (Finset.univ.filter (fun r' : Fin (2 ^ depth) => r'.1 < r.1)).biUnion cell
        ‖(∑ j ∈ prevR, V j) - ∑ j : Fin n, q j xr • V j‖ ≤ 10000 ∧
        ‖(∑ j ∈ prevR ∪ cell r, V j) - ∑ j : Fin n, q j xr1 • V j‖ ≤ 10000) := by
  classical
  let V : Fin n → ProfH := colVec v z hv hz
  let U : Submodule ℝ ProfH := Submodule.span ℝ (Set.range V)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range V)
  have hV_mem : ∀ j : Fin n, V j ∈ U := fun j => Submodule.subset_span ⟨j, rfl⟩
  induction depth with
  | zero =>
    intro a b ha hab hb P S _ W hWU k disc hdon hdmem hdorth hdspan _ ea eb hW_ends hD_inv
    refine ⟨fun _ => S, fun r₁ r₂ hne => (hne (Fin.ext (by omega))).elim, by simp, fun r => ?_⟩
    have hr0 : r.1 = 0 := by omega
    have hprev : P ∪ (Finset.univ.filter (fun r' : Fin (2 ^ 0) => r'.1 < r.1)).biUnion (fun _ => S) = P := by
      have hemp : Finset.univ.filter (fun r' : Fin (2 ^ 0) => r'.1 < r.1) = ∅ := by
        ext r'; simp
      rw [hemp, Finset.biUnion_empty, Finset.union_empty]
    have hxr : a + ((r.1 : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) * (b - a) = a := by simp
    have hxr1 : a + (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) * (b - a) = b := by
      simp
    rw [hprev, hxr, hxr1]
    have hea_U : ea ∈ U := U.sub_mem (U.sum_mem fun j _ => hV_mem j) (U.sum_mem fun j _ => U.smul_mem _ (hV_mem j))
    have heb_U : eb ∈ U := U.sub_mem (U.sum_mem fun j _ => hV_mem j) (U.sum_mem fun j _ => U.smul_mem _ (hV_mem j))
    exact ⟨norm_le_ten_thousand_of_active_and_discarded hWU disc hdon hdmem hdorth hdspan hea_U
        (fun f hf => (hW_ends f hf).1)
        (fun i => by simpa [ea] using hD_inv i a ⟨le_rfl, hab.le⟩ ∅ (Finset.empty_subset S)),
      norm_le_ten_thousand_of_active_and_discarded hWU disc hdon hdmem hdorth hdspan heb_U
        (fun f hf => (hW_ends f hf).2)
        (fun i => by simpa [eb] using hD_inv i b ⟨hab.le, le_rfl⟩ S (Finset.Subset.refl S))⟩
  | succ depth ih =>
    intro a b ha hab hb P S hPS W hWU k disc hdon hdmem hdorth hdspan _ ea eb hW_ends hD_inv
    obtain ⟨SL, W', k', disc', hSL_sub, hW'_le, hdon', hdmem', hdorth', hdspan', hW'_mid, hD'_inv⟩ :=
      priority_bisection_step v z hv hz q hq_mono hq_mid htransfer
        ha hab hb hPS hWU disc hdon hdmem hdorth hdspan hW_ends hD_inv
    let mid : ℝ := (a + b) / 2
    let SR : Finset (Fin n) := S \ SL
    have hSL_SR : Disjoint SL SR := disjoint_sdiff_self_right
    have hSL_union_SR : SL ∪ SR = S := Finset.union_sdiff_of_subset hSL_sub
    have hP_SL : Disjoint P SL := hPS.mono_right hSL_sub
    have hPSL_SR : Disjoint (P ∪ SL) SR :=
      Finset.disjoint_union_left.mpr ⟨hPS.mono_right Finset.sdiff_subset, hSL_SR⟩
    obtain ⟨cellL, hdisjL, hunionL, hnormL⟩ :=
      ih a mid ha (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith)
        P SL hP_SL W' (hW'_le.trans hWU) k' disc' hdon' hdmem' hdorth' hdspan'
        (fun f hf => ⟨(hW_ends f (hW'_le hf)).1, hW'_mid f hf⟩)
        (fun i t ht Q hQ => hD'_inv i t ⟨ht.1, ht.2.trans (by dsimp only [mid]; linarith)⟩
          Q (hQ.trans hSL_sub))
    have hPS_eq : (P ∪ SL) ∪ SR = P ∪ S := by rw [Finset.union_assoc, hSL_union_SR]
    obtain ⟨cellR, hdisjR, hunionR, hnormR⟩ :=
      ih mid b (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith) hb
        (P ∪ SL) SR hPSL_SR W' (hW'_le.trans hWU) k' disc' hdon' hdmem' hdorth' hdspan'
        (fun f hf => ⟨hW'_mid f hf, by simpa [hPS_eq] using (hW_ends f (hW'_le hf)).2⟩)
        (fun i t ht Q hQ => by
          have h1 : (P ∪ SL) ∪ Q = P ∪ (SL ∪ Q) := Finset.union_assoc P SL Q
          rw [h1]
          exact hD'_inv i t ⟨(by dsimp only [mid]; linarith : a ≤ mid).trans ht.1, ht.2⟩
            (SL ∪ Q) (Finset.union_subset hSL_sub (hQ.trans Finset.sdiff_subset)))
    let half : ℕ := 2 ^ depth
    have h2pow : 2 ^ (depth + 1) = 2 * half := by dsimp only [half]; rw [pow_succ]; ring
    let cell : Fin (2 ^ (depth + 1)) → Finset (Fin n) := fun r =>
      if hr : r.1 < half then cellL ⟨r.1, hr⟩ else cellR ⟨r.1 - half, by have := r.2; omega⟩
    have hcellL_sub : ∀ r : Fin half, cellL r ⊆ SL := fun r => by
      rw [← hunionL]; exact Finset.subset_biUnion_of_mem cellL (Finset.mem_univ r)
    have hcellR_sub : ∀ r : Fin half, cellR r ⊆ SR := fun r => by
      rw [← hunionR]; exact Finset.subset_biUnion_of_mem cellR (Finset.mem_univ r)
    refine ⟨cell, ?_, ?_, ?_⟩
    · intro r₁ r₂ hne
      dsimp only [cell]
      by_cases h1 : r₁.1 < half <;> by_cases h2 : r₂.1 < half
      · rw [dite_eq_left h1, dite_eq_left h2]
        exact hdisjL ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩ fun h => hne (Fin.ext (congrArg (Fin.val (n := half)) h))
      · rw [dite_eq_left h1, dite_eq_right h2]
        exact (hSL_SR.mono_left (hcellL_sub _)).mono_right (hcellR_sub _)
      · rw [dite_eq_right h1, dite_eq_left h2]
        exact (hSL_SR.symm.mono_left (hcellR_sub _)).mono_right (hcellL_sub _)
      · rw [dite_eq_right h1, dite_eq_right h2]
        exact hdisjR ⟨r₁.1 - half, by have := r₁.2; omega⟩ ⟨r₂.1 - half, by have := r₂.2; omega⟩
          fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr⟩
        dsimp only [cell] at hr
        by_cases h1 : r.1 < half
        · rw [dite_eq_left h1] at hr; exact hSL_sub (hcellL_sub _ hr)
        · rw [dite_eq_right h1] at hr; exact Finset.sdiff_subset (hcellR_sub _ hr)
      · intro hjS
        rw [← hSL_union_SR, Finset.mem_union] at hjS
        rcases hjS with hjL | hjR
        · rw [← hunionL, Finset.mem_biUnion] at hjL
          rcases hjL with ⟨r, _, hjr⟩
          have hr_lt : r.1 < half := r.2
          refine ⟨⟨r.1, by omega⟩, ?_⟩
          simp [cell, hr_lt, hjr]
        · rw [← hunionR, Finset.mem_biUnion] at hjR
          rcases hjR with ⟨r, _, hjr⟩
          have hr_lt : r.1 < half := r.2
          refine ⟨⟨r.1 + half, by omega⟩, ?_⟩
          have hnot : ¬(r.1 + half < half) := by omega
          have hsub : r.1 + half - half = r.1 := by omega
          simp only [cell, dite_eq_right hnot]
          convert hjr using 2; exact Fin.ext hsub
    · intro r
      by_cases hr : r.1 < half
      · let r' : Fin half := ⟨r.1, hr⟩
        have hcell_r : cell r = cellL r' := by simp [cell, hr, r']
        have hprev_eq : (Finset.univ.filter (fun q : Fin (2 ^ (depth + 1)) => q.1 < r.1)).biUnion cell =
            (Finset.univ.filter (fun q : Fin half => q.1 < r'.1)).biUnion cellL := by
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨q, hqr, hjq⟩
            have hqh : q.1 < half := lt_trans hqr hr
            rw [show cell q = cellL ⟨q.1, hqh⟩ by simp [cell, hqh]] at hjq
            exact ⟨⟨q.1, hqh⟩, hqr, hjq⟩
          · rintro ⟨q, hqr, hjq⟩
            have hqh : q.1 < half := q.2
            refine ⟨⟨q.1, by omega⟩, hqr, ?_⟩
            simp [cell, hqh, hjq]
        have hxr : a + ((r.1 : ℝ) / ((2 ^ (depth + 1) : ℕ) : ℝ)) * (b - a) =
            a + ((r'.1 : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (mid - a) := by
          dsimp only [r', mid]; push_cast; ring
        have hxr1 : a + (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ (depth + 1) : ℕ) : ℝ)) * (b - a) =
            a + (((r'.1 + 1 : ℕ) : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (mid - a) := by
          dsimp only [r', mid]; push_cast; ring
        rw [hcell_r, hprev_eq, hxr, hxr1]
        exact hnormL r'
      · let r' : Fin half := ⟨r.1 - half, by have := r.2; omega⟩
        have hcell_r : cell r = cellR r' := by simp [cell, hr, r']
        have hprev_eq : P ∪ (Finset.univ.filter (fun q : Fin (2 ^ (depth + 1)) => q.1 < r.1)).biUnion cell =
            (P ∪ SL) ∪ (Finset.univ.filter (fun q : Fin half => q.1 < r'.1)).biUnion cellR := by
          ext j
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (hjP | ⟨q, hqr, hjq⟩)
            · exact Or.inl (Or.inl hjP)
            · by_cases hqh : q.1 < half
              · rw [show cell q = cellL ⟨q.1, hqh⟩ by simp [cell, hqh]] at hjq
                exact Or.inl (Or.inr (hcellL_sub _ hjq))
              · rw [show cell q = cellR ⟨q.1 - half, by have := q.2; omega⟩ by simp [cell, hqh]] at hjq
                exact Or.inr ⟨⟨q.1 - half, by have := q.2; omega⟩, by dsimp only [r']; omega, hjq⟩
          · rintro ((hjP | hjSL) | ⟨q, hqr, hjq⟩)
            · exact Or.inl hjP
            · rw [← hunionL, Finset.mem_biUnion] at hjSL
              rcases hjSL with ⟨q, _, hjq⟩
              have hqh : q.1 < half := q.2
              have hr_ge : half ≤ r.1 := le_of_not_gt hr
              right
              refine ⟨⟨q.1, by omega⟩, by dsimp only; omega, ?_⟩
              simp [cell, hqh, hjq]
            · have hqh : q.1 < half := q.2
              have hr_lt : r.1 < 2 ^ (depth + 1) := r.2
              have hr_ge : half ≤ r.1 := le_of_not_gt hr
              dsimp only [r'] at hqr
              right
              refine ⟨⟨q.1 + half, by omega⟩, by dsimp only; omega, ?_⟩
              have hnot : ¬(q.1 + half < half) := by omega
              have hsub : q.1 + half - half = q.1 := by omega
              simp only [cell, dite_eq_right hnot]
              convert hjq using 2; exact Fin.ext hsub
        have hxr : a + ((r.1 : ℝ) / ((2 ^ (depth + 1) : ℕ) : ℝ)) * (b - a) =
            mid + ((r'.1 : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (b - mid) := by
          have hr_eq : (r.1 : ℝ) = (half : ℝ) + (r'.1 : ℝ) := by
            have : r.1 = half + r'.1 := by dsimp only [r']; omega
            exact_mod_cast this
          have h2r : ((2 ^ (depth + 1) : ℕ) : ℝ) = 2 * ((2 ^ depth : ℕ) : ℝ) := by
            exact_mod_cast h2pow
          have h2ne : ((2 ^ depth : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only [mid, half] at hr_eq ⊢
          rw [h2r, hr_eq]; field_simp; ring
        have hxr1 : a + (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ (depth + 1) : ℕ) : ℝ)) * (b - a) =
            mid + (((r'.1 + 1 : ℕ) : ℝ) / ((2 ^ depth : ℕ) : ℝ)) * (b - mid) := by
          have hr_eq : ((r.1 + 1 : ℕ) : ℝ) = (half : ℝ) + ((r'.1 + 1 : ℕ) : ℝ) := by
            have : r.1 + 1 = half + (r'.1 + 1) := by dsimp only [r']; omega
            exact_mod_cast this
          have h2r : ((2 ^ (depth + 1) : ℕ) : ℝ) = 2 * ((2 ^ depth : ℕ) : ℝ) := by
            exact_mod_cast h2pow
          have h2ne : ((2 ^ depth : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only [mid, half] at hr_eq ⊢
          rw [h2r, hr_eq]; field_simp; ring
        rw [hcell_r, hprev_eq, hxr, hxr1]
        exact hnormR r'

set_option maxHeartbeats 800000 in
/-- Core Section 5.3 bisection engine shared by Lemma 6 (`lem_assign`) and Lemma 7 (`lem_support`):
given `n ≥ 1`, rows `v` (`v 1 j = 1`), masks `z`, profiles `q_j` vanishing at `0` with `q_j(1) = 1`,
and a transfer-operator guarantee (`eq:transfer` + `eq:transfererror`), produces distinct marks
`t : Fin n → ℝ` drawn from `profileCandidateSet n F`, disjoint from `F`, with mutual and endpoint
separation `≥ 1 / (150000 * n)`, and row error bound `≤ 30004 * p^{12}` for every `t ∈ [0, 1]`
and every `p : ℕ+`! -/
theorem priority_bisection_core {n : ℕ} (hn : 1 ≤ n)
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hv1 : ∀ j, v 1 j = 1) (hz : ∀ l j, |z l j| ≤ 1)
    (q : Fin n → ℝ → ℝ)
    (hq0 : ∀ j, q j 0 = 0) (hq1 : ∀ j, q j 1 = 1)
    (hq_mono : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 → 0 < q j b - q j a)
    (hq_mid : ∀ j a b, 0 ≤ a → a < b → b ≤ 1 →
      (1 / 3 : ℝ) ≤ (q j ((a + b) / 2) - q j a) / (q j b - q j a) ∧
      (q j ((a + b) / 2) - q j a) / (q j b - q j a) ≤ 2 / 3)
    (hq_small_sum : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (n : ℝ) * (b - a) ≤ 1 →
      ∑ j : Fin n, (q j b - q j a) ≤ 2)
    (htransfer : ∀ (a b t : ℝ), 0 ≤ a → a < b → b ≤ 1 → a ≤ t → t ≤ b →
      ∃ R : ProfH →L[ℝ] ProfH,
        (∀ j : Fin n, R (colVec v z hv hz j) =
          ((q j t - q j a) / (q j b - q j a)) • colVec v z hv hz j) ∧
        (∀ (S : Finset (Fin n)) (ea eb : ProfH),
          ‖ea‖ ≤ 10000 → ‖eb‖ ≤ 10000 →
          eb - ea = (∑ j ∈ S, colVec v z hv hz j) - ∑ j : Fin n, (q j b - q j a) • colVec v z hv hz j →
          GInvNormLe (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) 1))
    (F : Finset ℝ) :
    ∃ t : Fin n → ℝ,
      Function.Injective t ∧
      (∀ j : Fin n, t j ∈ profileCandidateSet n F ∧ t j ∉ F) ∧
      (∀ j : Fin n, (1 / (150000 * (n : ℝ)) : ℝ) ≤ t j ∧ t j ≤ 1 - 1 / (150000 * (n : ℝ))) ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → (1 / (150000 * (n : ℝ)) : ℝ) ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j| ≤
          30004 * (p.1 : ℝ) ^ 12) := by
  classical
  let V : Fin n → ProfH := colVec v z hv hz
  let U : Submodule ℝ ProfH := Submodule.span ℝ (Set.range V)
  let D : ℕ := Nat.clog 2 n
  have hn_le_2D : n ≤ 2 ^ D := Nat.le_pow_clog (by norm_num) n
  have h2D_lt_2n : 2 ^ D < 2 * n := by
    by_cases hD0 : D = 0
    · rw [hD0, pow_zero]; omega
    · have hpred : ¬(n ≤ 2 ^ (D - 1)) := by
        intro hle
        have hclog : D ≤ D - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        omega
      have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by
        have h1 : D = (D - 1) + 1 := by omega
        conv_lhs => rw [h1]
        rw [pow_succ, mul_comm]
      omega
  have hroot_ea : (∑ j ∈ (∅ : Finset (Fin n)), V j) - ∑ j : Fin n, q j 0 • V j = 0 := by
    simp [hq0]
  have hroot_eb : (∑ j ∈ (∅ : Finset (Fin n)) ∪ Finset.univ, V j) - ∑ j : Fin n, q j 1 • V j = 0 := by
    simp [hq1]
  obtain ⟨cell, hcell_disj, hcell_union, hcell_norm⟩ :=
    priority_bisection_tree v z hv hz q hq_mono hq_mid htransfer D
      0 1 le_rfl zero_lt_one le_rfl ∅ Finset.univ (Finset.disjoint_empty_left _)
      U le_rfl 0 Fin.elim0
      ⟨fun i => i.elim0, fun i => i.elim0⟩ (fun i => i.elim0) (fun i => i.elim0)
      (fun u hu _ => hu)
      (fun f _ => by rw [hroot_ea, hroot_eb]; simp [hTest_nonneg])
      (fun i => i.elim0)
  -- Each terminal cell `r` has `|cell r| ≤ 20002` (from the counting coordinate `(1, [])`)!
  have hcell_card_le : ∀ r : Fin (2 ^ D), (cell r).card ≤ 20002 := by
    intro r
    have hnorm := hcell_norm r
    let xr : ℝ := ((r.1 : ℝ) / ((2 ^ D : ℕ) : ℝ))
    let xr1 : ℝ := (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ))
    have hxr0 : 0 ≤ xr := by positivity
    have hxr1_le : xr1 ≤ 1 := by
      dsimp only [xr1]
      rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ))]
      exact_mod_cast r.2
    have hxr_lt : xr < xr1 := by
      dsimp only [xr, xr1]
      exact div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
    have hsmall_n : (n : ℝ) * (xr1 - xr) ≤ 1 := by
      have hdiff : xr1 - xr = 1 / ((2 ^ D : ℕ) : ℝ) := by
        dsimp only [xr, xr1]; push_cast; field_simp; ring
      rw [hdiff, mul_one_div, div_le_one (by positivity : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ))]
      exact_mod_cast hn_le_2D
    have hq_sum : ∑ j : Fin n, (q j xr1 - q j xr) ≤ 2 :=
      hq_small_sum xr xr1 hxr0 hxr_lt hxr1_le hsmall_n
    let prevR := (∅ : Finset (Fin n)) ∪ (Finset.univ.filter (fun r' : Fin (2 ^ D) => r'.1 < r.1)).biUnion cell
    have hdisj_pr : Disjoint prevR (cell r) := by
      dsimp only [prevR]; rw [Finset.empty_union, Finset.disjoint_biUnion_left]
      intro r' hr'
      have hne : r' ≠ r := fun h => by subst h; simp at hr'
      exact hcell_disj r' r hne
    have hdiff_vec : ((∑ j ∈ prevR ∪ cell r, V j) - ∑ j : Fin n, q j xr1 • V j) -
        ((∑ j ∈ prevR, V j) - ∑ j : Fin n, q j xr • V j) =
        (∑ j ∈ cell r, V j) - ∑ j : Fin n, (q j xr1 - q j xr) • V j := by
      rw [Finset.sum_union hdisj_pr]
      have hsubq : (∑ j : Fin n, q j xr1 • V j) - (∑ j : Fin n, q j xr • V j) =
          ∑ j : Fin n, (q j xr1 - q j xr) • V j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
      rw [← hsubq]; abel
    have hnorm_diff : ‖(∑ j ∈ cell r, V j) - ∑ j : Fin n, (q j xr1 - q j xr) • V j‖ ≤ 20000 := by
      rw [← hdiff_vec]
      have h1 : ‖(∑ j ∈ prevR, V j) - ∑ j : Fin n, q j xr • V j‖ ≤ 10000 := by
        simpa [xr, prevR] using hnorm.1
      have h2 : ‖(∑ j ∈ prevR ∪ cell r, V j) - ∑ j : Fin n, q j xr1 • V j‖ ≤ 10000 := by
        simpa [xr1, prevR] using hnorm.2
      exact (norm_sub_le _ _).trans (by linarith)
    have hcoord := profH_coord_abs_le_norm ((∑ j ∈ cell r, V j) - ∑ j : Fin n, (q j xr1 - q j xr) • V j) (1, [])
    have hcoord_val : ((∑ j ∈ cell r, V j) - ∑ j : Fin n, (q j xr1 - q j xr) • V j) (1, []) =
        ((cell r).card : ℝ) - ∑ j : Fin n, (q j xr1 - q j xr) := by
      have h1p : ((1 : ℕ+).1 : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
      simp only [V, colVec, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mkProfH_apply, colVecCoeff, pwordL_nil, hv1, List.map_nil,
        List.prod_nil, h1p, one_pow, inv_one, mul_one,
        Finset.sum_const, nsmul_eq_mul]
    rw [hcoord_val] at hcoord
    have hle_r : ((cell r).card : ℝ) ≤ 20002 := by linarith [(abs_le.mp (hcoord.trans hnorm_diff)).2]
    exact_mod_cast hle_r
  -- Assign each `j : Fin n` to its unique cell `rOf j` and position `posOf j < (cell (rOf j)).card`,
  -- then pick a point avoiding `F` among the `F.card + 1` candidate points in its middle third!
  have hmem_cell : ∀ j : Fin n, ∃ r : Fin (2 ^ D), j ∈ cell r := fun j => by
    have : j ∈ Finset.univ.biUnion cell := by rw [hcell_union]; exact Finset.mem_univ j
    rcases Finset.mem_biUnion.mp this with ⟨r, _, hjr⟩
    exact ⟨r, hjr⟩
  choose rOf hrOf using hmem_cell
  have hrOf_uniq : ∀ j r, j ∈ cell r → rOf j = r := fun j r hjr => by
    by_contra hne
    exact Finset.disjoint_left.mp (hcell_disj _ _ hne) (hrOf j) hjr
  let M : ℕ := F.card + 1
  -- For each `(r, a, i)` with `a ∈ [1, 20002]` and `i < a`, there exists `s < M` whose candidate
  -- point avoids `F` (by pigeonhole since the map `s ↦ point(r, a, i, s)` is injective)!
  let candPt (r : Fin (2 ^ D)) (a i s : ℕ) : ℝ :=
    ((r.1 : ℝ) + ((i : ℝ) + (1 / 3 : ℝ) + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)) /
      ((2 ^ D : ℕ) : ℝ)
  have hex_avoid : ∀ (r : Fin (2 ^ D)) (a : ℕ), 1 ≤ a → ∀ (i : ℕ),
      ∃ s ∈ Finset.range M, candPt r a i s ∉ F := by
    intro r a ha i
    by_contra hall
    push Not at hall
    have hinj : Set.InjOn (candPt r a i) (Finset.range M : Set ℕ) := by
      intro s₁ _ s₂ _ hEq
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have h2D_pos : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      dsimp only [candPt] at hEq
      have ha_ne : a ≠ 0 := by omega
      have hM_ne : M ≠ 0 := by positivity
      simpa [ha_pos.ne', h2D_pos.ne', hM_pos.ne', ha_ne, hM_ne] using hEq
    have hsub : (Finset.range M).image (candPt r a i) ⊆ F := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩; exact hall s hs
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  choose sAvoid hsAvoid_mem hsAvoid_notF using hex_avoid
  -- Position of `j` inside `cell (rOf j)` via `orderIsoOfFin`.
  let posOf (j : Fin n) : ℕ :=
    ((cell (rOf j)).orderIsoOfFin rfl |>.symm ⟨j, hrOf j⟩).1
  have hposOf_lt : ∀ j : Fin n, posOf j < (cell (rOf j)).card := fun j =>
    ((cell (rOf j)).orderIsoOfFin rfl |>.symm ⟨j, hrOf j⟩).2
  have hposOf_inj : ∀ j₁ j₂ : Fin n, rOf j₁ = rOf j₂ → posOf j₁ = posOf j₂ → j₁ = j₂ := by
    intro j₁ j₂ hr hp
    have h1 : (⟨j₁, hrOf j₁⟩ : cell (rOf j₁)) =
        ((cell (rOf j₁)).orderIsoOfFin rfl) ((cell (rOf j₁)).orderIsoOfFin rfl |>.symm ⟨j₁, hrOf j₁⟩) := by simp
    have h2 : (⟨j₂, hrOf j₂⟩ : cell (rOf j₂)) =
        ((cell (rOf j₂)).orderIsoOfFin rfl) ((cell (rOf j₂)).orderIsoOfFin rfl |>.symm ⟨j₂, hrOf j₂⟩) := by simp
    have heq_sub : ((cell (rOf j₁)).orderIsoOfFin rfl |>.symm ⟨j₁, hrOf j₁⟩).1 =
        ((cell (rOf j₂)).orderIsoOfFin rfl |>.symm ⟨j₂, hrOf j₂⟩).1 := hp
    have hsub_eq : ∀ (S : Finset (Fin n)) (x y : S),
        ((S.orderIsoOfFin rfl).symm x).1 = ((S.orderIsoOfFin rfl).symm y).1 → x = y := fun S x y h => by
      have hfin : (S.orderIsoOfFin rfl).symm x = (S.orderIsoOfFin rfl).symm y := Fin.ext h
      exact (S.orderIsoOfFin rfl).symm.injective hfin
    have hj2_mem : j₂ ∈ cell (rOf j₁) := hr ▸ hrOf j₂
    have heq2 : ((cell (rOf j₁)).orderIsoOfFin rfl |>.symm ⟨j₂, hj2_mem⟩).1 =
        ((cell (rOf j₂)).orderIsoOfFin rfl |>.symm ⟨j₂, hrOf j₂⟩).1 := by
      have hgen : ∀ (r₁ r₂ : Fin (2 ^ D)) (h : r₁ = r₂) (h1 : j₂ ∈ cell r₁) (h2 : j₂ ∈ cell r₂),
          ((cell r₁).orderIsoOfFin rfl |>.symm ⟨j₂, h1⟩).1 =
          ((cell r₂).orderIsoOfFin rfl |>.symm ⟨j₂, h2⟩).1 := by
        rintro r₁ _ rfl h1 h2; rfl
      exact hgen (rOf j₁) (rOf j₂) hr hj2_mem (hrOf j₂)
    have hxy := hsub_eq (cell (rOf j₁)) ⟨j₁, hrOf j₁⟩ ⟨j₂, hj2_mem⟩ (heq_sub.trans heq2.symm)
    exact congrArg Subtype.val hxy
  have ha_pos : ∀ j : Fin n, 1 ≤ (cell (rOf j)).card := fun j =>
    Finset.card_pos.mpr ⟨j, hrOf j⟩
  let t : Fin n → ℝ := fun j =>
    candPt (rOf j) (cell (rOf j)).card (posOf j) (sAvoid (rOf j) (cell (rOf j)).card (ha_pos j) (posOf j))
  -- Bounds on the relative offset `δ_j ∈ [1/(3a), 1 - 1/(3a)]` inside cell `rOf j`!
  have hcand_bounds : ∀ (r : Fin (2 ^ D)) (a : ℕ) (ha : 1 ≤ a) (i : ℕ) (hi : i < a) (s : ℕ) (hs : s < M),
      let off := ((i : ℝ) + (1 / 3 : ℝ) + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)
      ((i : ℝ) + 1 / 3) / (a : ℝ) < off ∧ off < ((i : ℝ) + 2 / 3) / (a : ℝ) := by
    intro r a ha i hi s hs off
    have ha_p : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hM_p : (0 : ℝ) < (M : ℝ) := by positivity
    have hs_lt : (s : ℝ) + 1 / 2 < (M : ℝ) := by
      have : (s : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hs
      linarith
    have hfrac_pos : 0 < ((s : ℝ) + 1 / 2) / (3 * (M : ℝ)) := by positivity
    have hfrac_lt : ((s : ℝ) + 1 / 2) / (3 * (M : ℝ)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    constructor
    · exact div_lt_div_of_pos_right (by linarith) ha_p
    · exact div_lt_div_of_pos_right (by linarith) ha_p
  -- Separation helper: `1 / (150000 * n) ≤ (1/3) / (20002 * 2^D)`.
  have hsep_const : (1 / (150000 * (n : ℝ)) : ℝ) ≤ (1 / 3 : ℝ) / (20002 * ((2 ^ D : ℕ) : ℝ)) := by
    have hn_p : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2D_le : ((2 ^ D : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2D_lt_2n.le
    have h2D_p : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have ht_in_cell : ∀ j : Fin n,
      ((rOf j).1 : ℝ) / ((2 ^ D : ℕ) : ℝ) + 1 / (150000 * (n : ℝ)) ≤ t j ∧
      t j ≤ (((rOf j).1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) - 1 / (150000 * (n : ℝ)) := by
    intro j
    let r := rOf j
    let a := (cell r).card
    let i := posOf j
    let s := sAvoid r a (ha_pos j) i
    have hs : s < M := Finset.mem_range.mp (hsAvoid_mem r a (ha_pos j) i)
    have hcb := hcand_bounds r a (ha_pos j) i (hposOf_lt j) s hs
    have ha_p : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos j
    have ha_le : (a : ℝ) ≤ 20002 := by exact_mod_cast hcell_card_le r
    have h2D_p : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
    have hi_le : (i : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hposOf_lt j
    have hmar : (1 / 3 : ℝ) / (20002 * ((2 ^ D : ℕ) : ℝ)) ≤ (1 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have ht_eq : t j = ((r.1 : ℝ) / ((2 ^ D : ℕ) : ℝ)) +
        (((i : ℝ) + 1 / 3 + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) := by
      dsimp only [t, candPt, r, a, i, s]; rw [add_div]
    constructor
    · have h1 : (1 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) ≤
          (((i : ℝ) + 1 / 3) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) := by
        conv_rhs => rw [div_div]
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hden_nn : (0 : ℝ) ≤ (a : ℝ) * ((2 ^ D : ℕ) : ℝ) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hden_nn
      have h2 : (((i : ℝ) + 1 / 3) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) <
          (((i : ℝ) + 1 / 3 + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hcb.1 h2D_p
      rw [ht_eq]; linarith
    · have h1 : (((i : ℝ) + 2 / 3) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) ≤
          (1 - (1 / 3 : ℝ) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ h2D_p.le
        have : (1 : ℝ) - (1 / 3 : ℝ) / (a : ℝ) = ((a : ℝ) - 1 / 3) / (a : ℝ) := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) ha_p.le
      have h2 : (((i : ℝ) + 1 / 3 + ((s : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) <
          (((i : ℝ) + 2 / 3) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hcb.2 h2D_p
      have h3 : ((r.1 : ℝ) / ((2 ^ D : ℕ) : ℝ)) + (1 - (1 / 3 : ℝ) / (a : ℝ)) / ((2 ^ D : ℕ) : ℝ) =
          (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ)) - (1 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [ht_eq]; linarith
  -- Pairwise separation: `|t j₁ - t j₂| ≥ 1 / (150000 * n)` for `j₁ ≠ j₂` (which also implies injectivity!).
  have ht_sep : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → (1 / (150000 * (n : ℝ)) : ℝ) ≤ |t j₁ - t j₂| := by
    intro j₁ j₂ hne
    have h2D_p : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
    by_cases hr : rOf j₁ = rOf j₂
    · -- Same cell `r`, distinct positions `posOf j₁ ≠ posOf j₂`!
      have hp_ne : posOf j₁ ≠ posOf j₂ := fun h => hne (hposOf_inj j₁ j₂ hr h)
      let r := rOf j₁
      let a := (cell r).card
      have ha_p : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos j₁
      have ha_le : (a : ℝ) ≤ 20002 := by exact_mod_cast hcell_card_le r
      have hcb1 := hcand_bounds r a (ha_pos j₁) (posOf j₁) (hposOf_lt j₁)
        (sAvoid r a (ha_pos j₁) (posOf j₁)) (Finset.mem_range.mp (hsAvoid_mem r a (ha_pos j₁) (posOf j₁)))
      have hpos_lt2 : posOf j₂ < a := by dsimp only [a, r]; rw [hr]; exact hposOf_lt j₂
      have hcb2 := hcand_bounds r a (ha_pos j₁) (posOf j₂) hpos_lt2
        (sAvoid r a (ha_pos j₁) (posOf j₂)) (Finset.mem_range.mp (hsAvoid_mem r a (ha_pos j₁) (posOf j₂)))
      have ht2_eq : t j₂ = candPt r a (posOf j₂) (sAvoid r a (ha_pos j₁) (posOf j₂)) := by
        have hgen : ∀ (r₁ r₂ : Fin (2 ^ D)) (h : r₁ = r₂) (ha1 : 1 ≤ (cell r₁).card) (ha2 : 1 ≤ (cell r₂).card),
            candPt r₂ (cell r₂).card (posOf j₂) (sAvoid r₂ (cell r₂).card ha2 (posOf j₂)) =
            candPt r₁ (cell r₁).card (posOf j₂) (sAvoid r₁ (cell r₁).card ha1 (posOf j₂)) := by
          rintro r₁ _ rfl ha1 ha2; rfl
        exact hgen (rOf j₁) (rOf j₂) hr (ha_pos j₁) (ha_pos j₂)
      have hmar : (1 / 3 : ℝ) / (20002 * ((2 ^ D : ℕ) : ℝ)) ≤ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) := by
        have h1 : (1 / 3 : ℝ) / (20002 * ((2 ^ D : ℕ) : ℝ)) ≤ (1 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have h2 : (1 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) ≤ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      rcases lt_or_gt_of_ne hp_ne with hlt | hgt
      · have hpos_diff : (posOf j₁ : ℝ) + 1 ≤ (posOf j₂ : ℝ) := by exact_mod_cast hlt
        have hdiff : t j₂ - t j₁ ≥ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) := by
          let off1 : ℝ := ((posOf j₁ : ℝ) + (1 / 3 : ℝ) + ((sAvoid r a (ha_pos j₁) (posOf j₁) : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)
          let off2 : ℝ := ((posOf j₂ : ℝ) + (1 / 3 : ℝ) + ((sAvoid r a (ha_pos j₁) (posOf j₂) : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)
          have ht1_eq : t j₁ = ((r.1 : ℝ) + off1) / ((2 ^ D : ℕ) : ℝ) := rfl
          have ht2_eq' : t j₂ = ((r.1 : ℝ) + off2) / ((2 ^ D : ℕ) : ℝ) := ht2_eq
          have hlo : (((posOf j₁ : ℝ) + 2 / 3) / (a : ℝ)) + (2 / 3 : ℝ) / (a : ℝ) ≤
              (((posOf j₂ : ℝ) + 1 / 3) / (a : ℝ)) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha_p.le
          have hoff_diff : (2 / 3 : ℝ) / (a : ℝ) ≤ off2 - off1 := by linarith [hcb1.2, hcb2.1]
          rw [ht2_eq', ht1_eq]
          have hsub : ((r.1 : ℝ) + off2) / ((2 ^ D : ℕ) : ℝ) - ((r.1 : ℝ) + off1) / ((2 ^ D : ℕ) : ℝ) =
              (off2 - off1) / ((2 ^ D : ℕ) : ℝ) := by ring
          rw [hsub, ge_iff_le, ← div_div]
          exact div_le_div_of_nonneg_right hoff_diff h2D_p.le
        rw [abs_sub_comm, abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) by positivity])]
        linarith
      · have hpos_diff : (posOf j₂ : ℝ) + 1 ≤ (posOf j₁ : ℝ) := by exact_mod_cast hgt
        have hdiff : t j₁ - t j₂ ≥ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) := by
          let off1 : ℝ := ((posOf j₁ : ℝ) + (1 / 3 : ℝ) + ((sAvoid r a (ha_pos j₁) (posOf j₁) : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)
          let off2 : ℝ := ((posOf j₂ : ℝ) + (1 / 3 : ℝ) + ((sAvoid r a (ha_pos j₁) (posOf j₂) : ℝ) + 1 / 2) / (3 * (M : ℝ))) / (a : ℝ)
          have ht1_eq : t j₁ = ((r.1 : ℝ) + off1) / ((2 ^ D : ℕ) : ℝ) := rfl
          have ht2_eq' : t j₂ = ((r.1 : ℝ) + off2) / ((2 ^ D : ℕ) : ℝ) := ht2_eq
          have hlo : (((posOf j₂ : ℝ) + 2 / 3) / (a : ℝ)) + (2 / 3 : ℝ) / (a : ℝ) ≤
              (((posOf j₁ : ℝ) + 1 / 3) / (a : ℝ)) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha_p.le
          have hoff_diff : (2 / 3 : ℝ) / (a : ℝ) ≤ off1 - off2 := by linarith [hcb2.2, hcb1.1]
          rw [ht1_eq, ht2_eq']
          have hsub : ((r.1 : ℝ) + off1) / ((2 ^ D : ℕ) : ℝ) - ((r.1 : ℝ) + off2) / ((2 ^ D : ℕ) : ℝ) =
              (off1 - off2) / ((2 ^ D : ℕ) : ℝ) := by ring
          rw [hsub, ge_iff_le, ← div_div]
          exact div_le_div_of_nonneg_right hoff_diff h2D_p.le
        rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) / ((a : ℝ) * ((2 ^ D : ℕ) : ℝ)) by positivity])]
        linarith
    · -- Different cells `rOf j₁ ≠ rOf j₂`: separated by at least `2 / (150000 n)`!
      have h1 := ht_in_cell j₁
      have h2 := ht_in_cell j₂
      rcases lt_or_gt_of_ne (fun h => hr (Fin.ext h)) with hlt | hgt
      · have hr_le : (((rOf j₁).1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤ ((rOf j₂).1 : ℝ) / ((2 ^ D : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2D_p.le
        have hpos : (0 : ℝ) < 1 / (150000 * (n : ℝ)) := by positivity
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have hr_le : (((rOf j₂).1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤ ((rOf j₁).1 : ℝ) / ((2 ^ D : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2D_p.le
        have hpos : (0 : ℝ) < 1 / (150000 * (n : ℝ)) := by positivity
        rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨t, ?_, ?_, ?_, ht_sep, ?_⟩
  · -- Injectivity from positive pairwise separation!
    intro j₁ j₂ hEq
    by_contra hne
    have h1 := ht_sep j₁ j₂ hne
    rw [hEq, sub_self, abs_zero] at h1
    have hpos : (0 : ℝ) < 1 / (150000 * (n : ℝ)) := by positivity
    linarith
  · -- Membership in `profileCandidateSet n F` and disjointness from `F`.
    intro j
    refine ⟨?_, hsAvoid_notF (rOf j) (cell (rOf j)).card (ha_pos j) (posOf j)⟩
    unfold profileCandidateSet
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_range,
      Finset.mem_image]
    exact ⟨rOf j, (cell (rOf j)).card, ⟨ha_pos j, hcell_card_le (rOf j)⟩, posOf j, hposOf_lt j,
      sAvoid (rOf j) (cell (rOf j)).card (ha_pos j) (posOf j),
      Finset.mem_range.mp (hsAvoid_mem (rOf j) (cell (rOf j)).card (ha_pos j) (posOf j)), rfl⟩
  · -- Endpoint separation `[1/(150000 n), 1 - 1/(150000 n)]`.
    intro j
    have h1 := ht_in_cell j
    have h2D_p : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
    have hge0 : (0 : ℝ) ≤ ((rOf j).1 : ℝ) / ((2 ^ D : ℕ) : ℝ) := by positivity
    have hle1 : (((rOf j).1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one h2D_p]; exact_mod_cast (rOf j).2
    exact ⟨by linarith, by linarith⟩
  · -- Row error bound `≤ 30004 * p^{12}` for EVERY `x ∈ [0, 1]` and EVERY `p : ℕ+`!
    intro x hx0 hx1 p
    have h2D_pos : (0 : ℝ) < ((2 ^ D : ℕ) : ℝ) := by positivity
    -- Locate cell `r : Fin (2 ^ D)` containing `x` (with `x = 1` placed in the last cell `2^D - 1`).
    have hex_r : ∃ r : Fin (2 ^ D),
        ((r.1 : ℝ) / ((2 ^ D : ℕ) : ℝ)) ≤ x ∧ x ≤ (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ)) := by
      by_cases hx_eq1 : x = 1
      · subst hx_eq1
        refine ⟨⟨2 ^ D - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) zero_lt_one⟩, ?_, ?_⟩
        · rw [div_le_one h2D_pos]; exact_mod_cast Nat.sub_le (2 ^ D) 1
        · have hsub : 2 ^ D - 1 + 1 = 2 ^ D := Nat.sub_add_cancel (Nat.one_le_two_pow)
          rw [hsub, div_self h2D_pos.ne']
      · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
        let k : ℕ := Int.toNat ⌊x * ((2 ^ D : ℕ) : ℝ)⌋
        have hk_lt : k < 2 ^ D := by
          have h2D_p' : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
          have hfl : ⌊x * ((2 ^ D : ℕ) : ℝ)⌋ < ((2 ^ D : ℕ) : ℤ) :=
            Int.floor_lt.mpr (by push_cast; nlinarith)
          have hnn : 0 ≤ ⌊x * ((2 ^ D : ℕ) : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · have hk_eq : (k : ℝ) = (⌊x * ((2 ^ D : ℕ) : ℝ)⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
          rw [div_le_iff₀ h2D_pos, hk_eq]
          exact Int.floor_le _
        · have hk_eq : (k : ℝ) = (⌊x * ((2 ^ D : ℕ) : ℝ)⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
          rw [le_div_iff₀ h2D_pos]
          have hlt_fl := (Int.lt_floor_add_one (x * ((2 ^ D : ℕ) : ℝ))).le
          rw [Nat.cast_add, Nat.cast_one, hk_eq]
          exact hlt_fl
    obtain ⟨r, hxr_le, hx_le_xr1⟩ := hex_r
    let xr : ℝ := ((r.1 : ℝ) / ((2 ^ D : ℕ) : ℝ))
    let xr1 : ℝ := (((r.1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ))
    let prevR : Finset (Fin n) :=
      (Finset.univ.filter (fun r' : Fin (2 ^ D) => r'.1 < r.1)).biUnion cell
    -- Every `j ∈ prevR` has `t j < xr ≤ x`, and every `j ∉ prevR ∪ cell r` has `x ≤ xr1 < t j`!
    have hle_split : ∀ j : Fin n,
        (if t j ≤ x then (1 : ℝ) else 0) =
          (if j ∈ prevR then (1 : ℝ) else 0) +
          (if j ∈ cell r ∧ t j ≤ x then (1 : ℝ) else 0) := by
      intro j
      have hc := ht_in_cell j
      have hpos_sep : (0 : ℝ) < 1 / (150000 * (n : ℝ)) := by positivity
      by_cases hlt : (rOf j).1 < r.1
      · have hj_prev : j ∈ prevR := Finset.mem_biUnion.mpr
          ⟨rOf j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hrOf j⟩
        have hj_not_r : j ∉ cell r := fun h => by
          have := hrOf_uniq j r h; rw [this] at hlt; omega
        have ht_le_x : t j ≤ x := by
          have : (((rOf j).1 + 1 : ℕ) : ℝ) / ((2 ^ D : ℕ) : ℝ) ≤ xr :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2D_pos.le
          linarith [hc.2]
        simp [hj_prev, hj_not_r, ht_le_x]
      · by_cases heq : (rOf j).1 = r.1
        · have hr_eq : rOf j = r := Fin.ext heq
          have hj_r : j ∈ cell r := hr_eq ▸ hrOf j
          have hj_not_prev : j ∉ prevR := by
            intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨r', hr', hjr'⟩
            have hlt' : r'.1 < r.1 := (Finset.mem_filter.mp hr').2
            have := hrOf_uniq j r' hjr'
            rw [hr_eq] at this; rw [← this] at hlt'; omega
          simp [hj_r, hj_not_prev]
        · have hgt : r.1 < (rOf j).1 := by omega
          have hj_not_prev : j ∉ prevR := by
            intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨r', hr', hjr'⟩
            have hlt' : r'.1 < r.1 := (Finset.mem_filter.mp hr').2
            have := hrOf_uniq j r' hjr'
            rw [this] at hgt; omega
          have hj_not_r : j ∉ cell r := fun h => by
            have := hrOf_uniq j r h; rw [this] at hgt; omega
          have hx_lt_t : x < t j := by
            have : xr1 ≤ ((rOf j).1 : ℝ) / ((2 ^ D : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2D_pos.le
            linarith [hc.1]
          simp [hj_not_prev, hj_not_r, not_le_of_gt hx_lt_t]
    -- Split the row sum into 3 parts: endpoint error at `xr`, cell `r` items `≤ x`, and target drift!
    have hrow_split :
        ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j =
        (∑ j ∈ prevR, v p j - ∑ j : Fin n, q j xr * v p j) +
        (∑ j ∈ (cell r).filter (fun j => t j ≤ x), v p j) -
        (∑ j : Fin n, (q j x - q j xr) * v p j) := by
      simp_rw [hle_split]
      have h1 : ∑ j : Fin n, ((if j ∈ prevR then (1 : ℝ) else 0) +
            (if j ∈ cell r ∧ t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j =
          (∑ j : Fin n, (if j ∈ prevR then (1 : ℝ) else 0) * v p j) +
          (∑ j : Fin n, (if j ∈ cell r ∧ t j ≤ x then (1 : ℝ) else 0) * v p j) -
          (∑ j : Fin n, q j x * v p j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hprev_sum : ∑ j : Fin n, (if j ∈ prevR then (1 : ℝ) else 0) * v p j = ∑ j ∈ prevR, v p j := by
        simp
      have hcell_sum : ∑ j : Fin n, (if j ∈ cell r ∧ t j ≤ x then (1 : ℝ) else 0) * v p j =
          ∑ j ∈ (cell r).filter (fun j => t j ≤ x), v p j := by
        have : Finset.univ.filter (fun j : Fin n => j ∈ cell r ∧ t j ≤ x) =
            (cell r).filter (fun j => t j ≤ x) := by ext j; simp
        simp [ite_mul, Finset.sum_ite, this]
      have hq_split : ∑ j : Fin n, q j x * v p j =
          (∑ j : Fin n, q j xr * v p j) + ∑ j : Fin n, (q j x - q j xr) * v p j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hprev_sum, hcell_sum, hq_split]; ring
    -- Bound part 1: `≤ 10000 * p^{12}` from `‖e(xr)‖ ≤ 10000` at row `(p, [])`!
    have hp12_pos : (0 : ℝ) < (p.1 : ℝ) ^ 12 := by
      have : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
      positivity
    have hpart1 : |∑ j ∈ prevR, v p j - ∑ j : Fin n, q j xr * v p j| ≤ 10000 * (p.1 : ℝ) ^ 12 := by
      have hnorm_xr : ‖(∑ j ∈ prevR, V j) - ∑ j : Fin n, q j xr • V j‖ ≤ 10000 := by
        simpa [xr, prevR] using (hcell_norm r).1
      have hc := (profH_coord_abs_le_norm _ (p, [])).trans hnorm_xr
      have hval : ((∑ j ∈ prevR, V j) - ∑ j : Fin n, q j xr • V j) (p, []) =
          ((p.1 : ℝ) ^ 12)⁻¹ * (∑ j ∈ prevR, v p j - ∑ j : Fin n, q j xr * v p j) := by
        simp only [V, colVec, mkProfH_apply, colVecCoeff, pwordL_nil, List.map_nil, List.prod_nil,
          mul_one, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hp12_pos)] at hc
      have := mul_le_mul_of_nonneg_left hc hp12_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hp12_pos.ne', one_mul] at this
      linarith
    -- Bound part 2: `≤ 20002` from `|cell r| ≤ 20002` and `|v p j| ≤ 1`.
    have hpart2 : |∑ j ∈ (cell r).filter (fun j => t j ≤ x), v p j| ≤ 20002 := by
      calc |∑ j ∈ (cell r).filter (fun j => t j ≤ x), v p j|
          ≤ ∑ j ∈ (cell r).filter (fun j => t j ≤ x), |v p j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ (cell r).filter (fun j => t j ≤ x), (1 : ℝ) := Finset.sum_le_sum fun j _ => hv p j
        _ = (((cell r).filter (fun j => t j ≤ x)).card : ℝ) := by simp
        _ ≤ ((cell r).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ 20002 := by exact_mod_cast hcell_card_le r
    -- Bound part 3: `≤ 2` from `∑_j (q j xr1 - q j xr) ≤ 2`!
    have hpart3 : |∑ j : Fin n, (q j x - q j xr) * v p j| ≤ 2 := by
      have hxr0 : 0 ≤ xr := by positivity
      have hxr1_le : xr1 ≤ 1 := by
        dsimp only [xr1]; rw [div_le_one h2D_pos]; exact_mod_cast r.2
      have hxr_lt : xr < xr1 := by
        dsimp only [xr, xr1]; exact div_lt_div_of_pos_right (by push_cast; linarith) h2D_pos
      have hsmall_n : (n : ℝ) * (xr1 - xr) ≤ 1 := by
        have hdiff : xr1 - xr = 1 / ((2 ^ D : ℕ) : ℝ) := by
          dsimp only [xr, xr1]; push_cast; field_simp; ring
        rw [hdiff, mul_one_div, div_le_one h2D_pos]
        exact_mod_cast hn_le_2D
      have hq_sum := hq_small_sum xr xr1 hxr0 hxr_lt hxr1_le hsmall_n
      calc |∑ j : Fin n, (q j x - q j xr) * v p j|
          ≤ ∑ j : Fin n, |(q j x - q j xr) * v p j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, (q j xr1 - q j xr) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h0 : 0 ≤ q j x - q j xr := by
              by_cases hEq : xr = x
              · subst hEq; simp
              · exact (hq_mono j xr x hxr0 (lt_of_le_of_ne hxr_le hEq) hx1).le
            have h1 : q j x - q j xr ≤ q j xr1 - q j xr := by
              by_cases hEq : x = xr1
              · subst hEq; simp
              · have := hq_mono j x xr1 hx0 (lt_of_le_of_ne hx_le_xr1 hEq) hxr1_le; linarith
            rw [abs_of_nonneg h0]
            calc (q j x - q j xr) * |v p j| ≤ (q j x - q j xr) * 1 :=
                  mul_le_mul_of_nonneg_left (hv p j) h0
              _ = q j x - q j xr := mul_one _
              _ ≤ q j xr1 - q j xr := h1
        _ ≤ 2 := hq_sum
    have hp12_ge1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 12 := by
      have : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2
      exact one_le_pow₀ this
    rw [hrow_split]
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-! ### Part 6: Operator Series Helper for `A_I`, `D_J`, and `(Id + A_I)⁻¹` -/

/-- Bounded linear operator `∑'_l c_l • shiftOp l` when `∑'_l |c_l| (4 l)^12 ≤ M`. -/
private lemma shiftSeries_props {n : ℕ} {v z : ℕ+ → Fin n → ℝ}
    (hv : ∀ p j, |v p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    (c : ℕ+ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hsum : Summable (fun l : ℕ+ => |c l| * (4 * (l.1 : ℝ)) ^ 12))
    (hle : ∑' l : ℕ+, |c l| * (4 * (l.1 : ℝ)) ^ 12 ≤ M) :
    let A : ProfH →L[ℝ] ProfH := ∑' l : ℕ+, c l • shiftOp l
    ‖A‖ ≤ M ∧
    (∀ j : Fin n, Summable (fun l : ℕ+ => c l * z l j) ∧
      A (colVec v z hv hz j) = (∑' l : ℕ+, c l * z l j) • colVec v z hv hz j) := by
  have hnorm_le : ∀ l : ℕ+, ‖c l • shiftOp l‖ ≤ |c l| * (4 * (l.1 : ℝ)) ^ 12 := fun l => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_shiftOp_le l) (abs_nonneg _)
  have hsum_op_norm : Summable (fun l : ℕ+ => ‖c l • shiftOp l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hsum
  have hsum_op : Summable (fun l : ℕ+ => c l • shiftOp l) :=
    Summable.of_norm hsum_op_norm
  have hnormA : ‖∑' l : ℕ+, c l • shiftOp l‖ ≤ M := by
    calc ‖∑' l : ℕ+, c l • shiftOp l‖
        ≤ ∑' l : ℕ+, ‖c l • shiftOp l‖ := norm_tsum_le_tsum_norm hsum_op_norm
      _ ≤ ∑' l : ℕ+, |c l| * (4 * (l.1 : ℝ)) ^ 12 :=
          Summable.tsum_le_tsum hnorm_le hsum_op_norm hsum
      _ ≤ M := hle
  refine ⟨hnormA, fun j => ?_⟩
  have hcz_sum : Summable (fun l : ℕ+ => c l * z l j) := by
    refine Summable.of_norm_bounded hsum fun l => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h4l : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12 := by
      have : (1 : ℝ) ≤ 4 * (l.1 : ℝ) := by linarith [pnat_one_le l]
      exact one_le_pow₀ this
    calc |c l| * |z l j| ≤ |c l| * 1 := mul_le_mul_of_nonneg_left (hz l j) (abs_nonneg _)
      _ = |c l| := mul_one _
      _ ≤ |c l| * (4 * (l.1 : ℝ)) ^ 12 := le_mul_of_one_le_right (abs_nonneg _) h4l
  refine ⟨hcz_sum, ?_⟩
  have heval : (∑' l : ℕ+, c l • shiftOp l) (colVec v z hv hz j) =
      ∑' l : ℕ+, (c l • shiftOp l) (colVec v z hv hz j) := by
    have h1 := hsum_op.hasSum.map (ContinuousLinearMap.apply ℝ ProfH (colVec v z hv hz j))
      (ContinuousLinearMap.apply ℝ ProfH (colVec v z hv hz j)).continuous
    exact h1.tsum_eq.symm
  rw [heval]
  have hterm : ∀ l : ℕ+, (c l • shiftOp l) (colVec v z hv hz j) = (c l * z l j) • colVec v z hv hz j :=
    fun l => by rw [smul_apply, shiftOp_colVec, smul_smul]
  simp_rw [hterm]
  exact (hcz_sum.hasSum.smul_const (colVec v z hv hz j)).tsum_eq

/-- Invertibility and `‖(1 + A)⁻¹‖ ≤ 2` whenever `‖A‖ ≤ 1 / 2`. -/
private lemma one_add_inv_props {A : ProfH →L[ℝ] ProfH} (hA : ‖A‖ ≤ 1 / 2) :
    ∃ invA : ProfH →L[ℝ] ProfH,
      invA.comp (1 + A) = 1 ∧ (1 + A).comp invA = 1 ∧ ‖invA‖ ≤ 2 := by
  have hneg : ‖-A‖ < 1 := by rw [norm_neg]; linarith
  let u := Units.oneSub (-A) hneg
  let invA : ProfH →L[ℝ] ProfH := ↑u⁻¹
  have hu_val : (u : ProfH →L[ℝ] ProfH) = 1 + A := by
    simp [u, Units.val_oneSub, sub_neg_eq_add]
  have hL : invA.comp (1 + A) = 1 := by
    rw [← hu_val]; exact u.inv_mul
  have hR : (1 + A).comp invA = 1 := by
    rw [← hu_val]; exact u.mul_inv
  have hnorm : ‖invA‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    have h1 : (1 + A) (invA x) = x := by
      have := congrFun (congrArg DFunLike.coe hR) x
      simpa using this
    have h2 : ‖invA x‖ - ‖A (invA x)‖ ≤ ‖(1 + A) (invA x)‖ := by
      have hadd : (1 + A) (invA x) = invA x + A (invA x) := rfl
      rw [hadd]
      have := norm_add_le (invA x + A (invA x)) (-A (invA x))
      simp only [add_neg_cancel_right, norm_neg] at this
      linarith
    have h3 : ‖A (invA x)‖ ≤ (1 / 2 : ℝ) * ‖invA x‖ :=
      (A.le_opNorm (invA x)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    rw [h1] at h2
    linarith
  exact ⟨invA, hL, hR, hnorm⟩

/-- Helper: `s ↦ s * min 1 (m * s)^{-3/4}` is monotone on `(0, ∞)` for `m > 0`. -/
private lemma mul_min_one_rpow_mono {m s₁ s₂ : ℝ} (hm : 0 < m) (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    s₁ * min 1 ((m * s₁) ^ (-3 / 4 : ℝ)) ≤ s₂ * min 1 ((m * s₂) ^ (-3 / 4 : ℝ)) := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
  rw [mul_min_of_nonneg _ _ hs₁.le, mul_min_of_nonneg _ _ hs₂.le, mul_one, mul_one]
  refine min_le_min hle ?_
  have hrew : ∀ s : ℝ, 0 < s → s * (m * s) ^ (-3 / 4 : ℝ) = m ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
    intro s hs
    rw [Real.mul_rpow hm.le hs.le, ← mul_assoc, mul_comm s, mul_assoc]
    congr 1
    have h1 : s * s ^ (-3 / 4 : ℝ) = s ^ (1 : ℝ) * s ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hs]; norm_num
  rw [hrew s₁ hs₁, hrew s₂ hs₂]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₁.le hle (by norm_num)) (by positivity)

/-! ### Part 7: Lemma 6 (`lem_assign`, Simultaneous Row Bounds) -/

/-- Helper for Lemma 6: bound `|q_j(y) - q_j(x) - (y - x)| ≤ 10^{-6} * (y - x)` and
`∑'_l |(g l y - g l x) / N| (4 l)^12 ≤ 10^{-6} * min 1 (N^{-3/4})`. -/
lemma lem_assign_q_err {n : ℕ} (hn : 1 ≤ n)
    (z : ℕ+ → Fin n → ℝ) (hz : ∀ l j, |z l j| ≤ 1)
    (g : ℕ+ → ℝ → ℝ) (hg0 : ∀ l, g l 0 = 0)
    (hg_sum : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|))
    (hg_prof : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      let N : ℝ := (n : ℝ) * (b - a)
      (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|) ≤
        (10 : ℝ) ^ (-6 : ℤ) * min N (N ^ (1 / 4 : ℝ))) :
    let q : Fin n → ℝ → ℝ := fun j x => x + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * g l x
    (∀ j x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      q j y - q j x = (y - x) + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * (g l y - g l x)) ∧
    (∀ j x y, 0 ≤ x → x < y → y ≤ 1 →
      |q j y - q j x - (y - x)| ≤ (10 : ℝ) ^ (-6 : ℤ) * (y - x)) := by
  intro q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hzg_sum : ∀ j x, 0 ≤ x → x ≤ 1 → Summable (fun l : ℕ+ => z l j * g l x) := by
    intro j x hx0 hx1
    refine Summable.of_norm_bounded (hg_sum 0 x le_rfl hx0 hx1) fun l => ?_
    rw [Real.norm_eq_abs, abs_mul, hg0 l, sub_zero]
    have h4l : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12 := one_le_pow₀ (by linarith [pnat_one_le l])
    calc |z l j| * |g l x| ≤ 1 * |g l x| := mul_le_mul_of_nonneg_right (hz l j) (abs_nonneg _)
      _ = |g l x| := one_mul _
      _ ≤ (4 * (l.1 : ℝ)) ^ 12 * |g l x| := le_mul_of_one_le_left (abs_nonneg _) h4l
  have hq_diff : ∀ j x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      q j y - q j x = (y - x) + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * (g l y - g l x) := by
    intro j x y hx hxy hy
    dsimp only [q]
    have h1 := (hzg_sum j y (hx.trans hxy) hy).tsum_sub (hzg_sum j x hx (hxy.trans hy))
    have h2 : ∑' l : ℕ+, (z l j * g l y - z l j * g l x) = ∑' l : ℕ+, z l j * (g l y - g l x) :=
      tsum_congr fun l => by ring
    rw [← h2, h1]; ring
  refine ⟨hq_diff, fun j x y hx hxy hy => ?_⟩
  rw [hq_diff j x y hx hxy.le hy, add_sub_cancel_left]
  let N : ℝ := (n : ℝ) * (y - x)
  have hsum_z : Summable (fun l : ℕ+ => z l j * (g l y - g l x)) :=
    Summable.of_norm_bounded (hg_sum x y hx hxy.le hy) fun l => by
      rw [Real.norm_eq_abs, abs_mul]
      have h4l : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12 := one_le_pow₀ (by linarith [pnat_one_le l])
      calc |z l j| * |g l y - g l x| ≤ 1 * |g l y - g l x| := mul_le_mul_of_nonneg_right (hz l j) (abs_nonneg _)
        _ = |g l y - g l x| := one_mul _
        _ ≤ (4 * (l.1 : ℝ)) ^ 12 * |g l y - g l x| := le_mul_of_one_le_left (abs_nonneg _) h4l
  have herr : |∑' l : ℕ+, z l j * (g l y - g l x)| ≤ (10 : ℝ) ^ (-6 : ℤ) * N := by
    calc |∑' l : ℕ+, z l j * (g l y - g l x)|
        ≤ ∑' l : ℕ+, ‖z l j * (g l y - g l x)‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_z.norm
      _ ≤ ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l y - g l x| := by
          refine Summable.tsum_le_tsum (fun l => ?_) hsum_z.norm (hg_sum x y hx hxy.le hy)
          rw [Real.norm_eq_abs, abs_mul]
          have h4l : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12 := one_le_pow₀ (by linarith [pnat_one_le l])
          calc |z l j| * |g l y - g l x| ≤ 1 * |g l y - g l x| := mul_le_mul_of_nonneg_right (hz l j) (abs_nonneg _)
            _ = |g l y - g l x| := one_mul _
            _ ≤ (4 * (l.1 : ℝ)) ^ 12 * |g l y - g l x| := le_mul_of_one_le_left (abs_nonneg _) h4l
      _ ≤ (10 : ℝ) ^ (-6 : ℤ) * min N (N ^ (1 / 4 : ℝ)) := hg_prof x y hx hxy hy
      _ ≤ (10 : ℝ) ^ (-6 : ℤ) * N := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc ((n : ℝ))⁻¹ * |∑' l : ℕ+, z l j * (g l y - g l x)|
      ≤ ((n : ℝ))⁻¹ * ((10 : ℝ) ^ (-6 : ℤ) * N) := mul_le_mul_of_nonneg_left herr (inv_pos.mpr hn_pos).le
    _ = (10 : ℝ) ^ (-6 : ℤ) * (y - x) := by dsimp only [N]; field_simp

/-- Transfer-operator construction for Lemma 6 (`lem_assign`), split out to keep heartbeats low. -/
private theorem lem_assign_transfer {n : ℕ} (hn : 1 ≤ n)
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hv1 : ∀ j, v 1 j = 1) (hz : ∀ l j, |z l j| ≤ 1)
    (g : ℕ+ → ℝ → ℝ) (hg0 : ∀ l, g l 0 = 0)
    (hg_sum : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|))
    (hg_prof : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      let N : ℝ := (n : ℝ) * (b - a)
      (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|) ≤
        (10 : ℝ) ^ (-6 : ℤ) * min N (N ^ (1 / 4 : ℝ))) :
    let q : Fin n → ℝ → ℝ := fun j x => x + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * g l x
    ∀ (a b t : ℝ), 0 ≤ a → a < b → b ≤ 1 → a ≤ t → t ≤ b →
      ∃ R : ProfH →L[ℝ] ProfH,
        (∀ j : Fin n, R (colVec v z hv hz j) =
          ((q j t - q j a) / (q j b - q j a)) • colVec v z hv hz j) ∧
        (∀ (S : Finset (Fin n)) (ea eb : ProfH),
          ‖ea‖ ≤ 10000 → ‖eb‖ ≤ 10000 →
          eb - ea = (∑ j ∈ S, colVec v z hv hz j) - ∑ j : Fin n, (q j b - q j a) • colVec v z hv hz j →
          GInvNormLe (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) 1) := by
  intro q a b t ha hab hb hat htb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hq_diff, hq_err⟩ := lem_assign_q_err hn z hz g hg0 hg_sum hg_prof
  let c : ℝ := (10 : ℝ) ^ (-6 : ℤ)
  have hc_val : c = 1 / 1000000 := by dsimp only [c]; norm_num
  have hc_nn : 0 ≤ c := by rw [hc_val]; norm_num
  let N : ℝ := (n : ℝ) * (b - a)
  have hN_pos : 0 < N := mul_pos hn_pos (by linarith)
  have hba_pos : 0 < b - a := by linarith
  let m : ℝ := min 1 (N ^ (-3 / 4 : ℝ))
  have hm_pos : 0 < m := lt_min zero_lt_one (by positivity)
  have hm_le1 : m ≤ 1 := min_le_left _ _
  have hsub_prof : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      (∑' l : ℕ+, |(g l y - g l x) / N| * (4 * (l.1 : ℝ)) ^ 12) ≤ c * m := by
    intro x y hax hxy hyb
    by_cases heq : x = y
    · subst heq
      have h0 : ∑' l : ℕ+, |(g l x - g l x) / N| * (4 * (l.1 : ℝ)) ^ 12 = 0 := by simp
      rw [h0]; exact mul_nonneg hc_nn hm_pos.le
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      let Nxy : ℝ := (n : ℝ) * (y - x)
      have hNxy_pos : 0 < Nxy := mul_pos hn_pos (by linarith)
      have hNxy_le : Nxy ≤ N := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
      have hmin_le : min Nxy (Nxy ^ (1 / 4 : ℝ)) ≤ min N (N ^ (1 / 4 : ℝ)) :=
        min_le_min hNxy_le (Real.rpow_le_rpow hNxy_pos.le hNxy_le (by norm_num))
      have hrew : ∑' l : ℕ+, |(g l y - g l x) / N| * (4 * (l.1 : ℝ)) ^ 12 =
          N⁻¹ * ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l y - g l x| := by
        rw [← tsum_mul_left]
        refine tsum_congr fun l => ?_
        rw [abs_div, abs_of_pos hN_pos]; ring
      have hN_min : N⁻¹ * min N (N ^ (1 / 4 : ℝ)) = m := by
        rw [mul_min_of_nonneg _ _ (inv_pos.mpr hN_pos).le, inv_mul_cancel₀ hN_pos.ne']
        congr 1
        rw [← Real.rpow_neg_one N, ← Real.rpow_add hN_pos]; norm_num
      rw [hrew, ← hN_min]
      have h1 : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l y - g l x| ≤ c * min N (N ^ (1 / 4 : ℝ)) :=
        (hg_prof x y (ha.trans hax) hlt (hyb.trans hb)).trans
          (mul_le_mul_of_nonneg_left hmin_le hc_nn)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hN_pos).le
      linarith only [h2, show N⁻¹ * (c * min N (N ^ (1 / 4 : ℝ))) = c * (N⁻¹ * min N (N ^ (1 / 4 : ℝ))) by ring]
  let θ : ℝ := (t - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
  let cA : ℕ+ → ℝ := fun l => (g l b - g l a) / N
  let cD : ℕ+ → ℝ := fun l => (g l t - g l a) / N
  have hsumA : Summable (fun l : ℕ+ => |cA l| * (4 * (l.1 : ℝ)) ^ 12) := by
    refine ((hg_sum a b ha hab.le hb).mul_left N⁻¹).congr fun l => ?_
    dsimp only [cA]; rw [abs_div, abs_of_pos hN_pos]; ring
  have hsumD : Summable (fun l : ℕ+ => |cD l| * (4 * (l.1 : ℝ)) ^ 12) := by
    refine ((hg_sum a t ha hat (htb.trans hb)).mul_left N⁻¹).congr fun l => ?_
    dsimp only [cD]; rw [abs_div, abs_of_pos hN_pos]; ring
  have hleA : ∑' l : ℕ+, |cA l| * (4 * (l.1 : ℝ)) ^ 12 ≤ c * m := hsub_prof a b le_rfl hab.le le_rfl
  have hleD : ∑' l : ℕ+, |cD l| * (4 * (l.1 : ℝ)) ^ 12 ≤ c * m := hsub_prof a t le_rfl hat htb
  obtain ⟨hA_norm, hA_V⟩ := shiftSeries_props hv hz cA (c * m) (mul_nonneg hc_nn hm_pos.le) hsumA hleA
  obtain ⟨hD_norm, hD_V⟩ := shiftSeries_props hv hz cD (c * m) (mul_nonneg hc_nn hm_pos.le) hsumD hleD
  let A : ProfH →L[ℝ] ProfH := ∑' l : ℕ+, cA l • shiftOp l
  let D : ProfH →L[ℝ] ProfH := ∑' l : ℕ+, cD l • shiftOp l
  have hA_half : ‖A‖ ≤ 1 / 2 := hA_norm.trans (by nlinarith [hc_val])
  obtain ⟨invA, hinvL, hinvR, _hinv_norm⟩ := one_add_inv_props hA_half
  let R : ProfH →L[ℝ] ProfH := (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA
  have hR_sub_eq : R - θ • 1 = (D - θ • A).comp invA := by
    dsimp only [R]
    calc (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA - θ • 1
        = (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA - (θ • (1 + A)).comp invA := by
          rw [ContinuousLinearMap.smul_comp, hinvR]
      _ = (θ • 1 + D - θ • (1 + A)).comp invA := by rw [ContinuousLinearMap.sub_comp]
      _ = (D - θ • A).comp invA := by congr 1; ext x; simp [smul_add]
  have hR_sub_norm : ‖R - θ • 1‖ ≤ 3 * c * m := by
    rw [hR_sub_eq]
    have hDA : ‖D - θ • A‖ ≤ 2 * c * m := by
      calc ‖D - θ • A‖ ≤ ‖D‖ + ‖θ • A‖ := norm_sub_le _ _
        _ = ‖D‖ + |θ| * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ c * m + 1 * (c * m) := by
            rw [abs_of_nonneg hθ0]
            have : θ * ‖A‖ ≤ 1 * (c * m) := mul_le_mul hθ1 hA_norm (norm_nonneg A) zero_le_one
            linarith
        _ = 2 * c * m := by ring
    have h1 := ContinuousLinearMap.opNorm_comp_le (D - θ • A) invA
    have hinv_tight : ‖invA‖ ≤ 3 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      have h1' : invA x + A (invA x) = x := by
        have := congrFun (congrArg DFunLike.coe hinvR) x; simpa using this
      have h2' : ‖invA x‖ - ‖A (invA x)‖ ≤ ‖x‖ := by
        have htri := norm_add_le (invA x + A (invA x)) (-A (invA x))
        rw [add_neg_cancel_right, norm_neg, h1'] at htri
        linarith
      have h3' : ‖A (invA x)‖ ≤ (1 / 3 : ℝ) * ‖invA x‖ :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA_norm.trans (by nlinarith [hc_val])) (norm_nonneg _))
      linarith
    calc ‖(D - θ • A).comp invA‖ ≤ ‖D - θ • A‖ * ‖invA‖ := h1
      _ ≤ (2 * c * m) * (3 / 2) := mul_le_mul hDA hinv_tight (norm_nonneg invA) (by positivity)
      _ = 3 * c * m := by ring
  have hq_pos : ∀ j : Fin n, 0 < q j b - q j a := fun j => by
    have := (abs_le.mp (hq_err j a b ha hab hb)).1
    linarith [hc_val]
  have hR_V : ∀ j : Fin n, R (colVec v z hv hz j) =
      ((q j t - q j a) / (q j b - q j a)) • colVec v z hv hz j := by
    intro j
    let αj : ℝ := (q j b - q j a) / (b - a)
    let βj : ℝ := (q j t - q j a) / (b - a)
    have hba_ne : b - a ≠ 0 := hba_pos.ne'
    have h1A : (1 + A) (colVec v z hv hz j) = αj • colVec v z hv hz j := by
      have hsum_eq : 1 + ∑' l : ℕ+, cA l * z l j = αj := by
        dsimp only [αj]
        rw [hq_diff j a b ha hab.le hb]
        have hrew : ∑' l : ℕ+, cA l * z l j = N⁻¹ * ∑' l : ℕ+, z l j * (g l b - g l a) := by
          rw [← tsum_mul_left]; refine tsum_congr fun l => by dsimp only [cA]; ring
        rw [hrew]; dsimp only [N]
        field_simp
      change colVec v z hv hz j + A (colVec v z hv hz j) = αj • colVec v z hv hz j
      rw [(hA_V j).2, ← hsum_eq, add_smul, one_smul]
    have hαj_ne : αj ≠ 0 := div_ne_zero (hq_pos j).ne' hba_ne
    have hinvV : invA (colVec v z hv hz j) = αj⁻¹ • colVec v z hv hz j := by
      have h1 := congrArg invA h1A
      have hL : invA ((1 + A) (colVec v z hv hz j)) = colVec v z hv hz j := by
        have := congrFun (congrArg DFunLike.coe hinvL) (colVec v z hv hz j); simpa using this
      rw [hL, map_smul] at h1
      have h2 := congrArg (αj⁻¹ • ·) h1.symm
      simpa [smul_smul, inv_mul_cancel₀ hαj_ne] using h2
    have hθD : (θ • (1 : ProfH →L[ℝ] ProfH) + D) (colVec v z hv hz j) = βj • colVec v z hv hz j := by
      have hsum_eq : θ + ∑' l : ℕ+, cD l * z l j = βj := by
        dsimp only [βj, θ]
        rw [hq_diff j a t ha hat (htb.trans hb)]
        have hrew : ∑' l : ℕ+, cD l * z l j = N⁻¹ * ∑' l : ℕ+, z l j * (g l t - g l a) := by
          rw [← tsum_mul_left]; refine tsum_congr fun l => by dsimp only [cD]; ring
        rw [hrew]; dsimp only [N]
        field_simp
      change θ • colVec v z hv hz j + D (colVec v z hv hz j) = βj • colVec v z hv hz j
      rw [(hD_V j).2, ← add_smul, hsum_eq]
    dsimp only [R]
    rw [ContinuousLinearMap.comp_apply, hinvV, map_smul, hθD, smul_smul]
    congr 1
    dsimp only [αj, βj]
    field_simp
  refine ⟨R, hR_V, fun S ea eb hea heb hE => ?_⟩
  let E := eb - ea
  have hE_norm : ‖E‖ ≤ 20000 := (norm_sub_le eb ea).trans (by linarith)
  let B : ℝ := (max 1 N) ^ (1 / 4 : ℝ)
  have hB_ge1 : 1 ≤ B := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 4 : ℝ) := (Real.one_rpow _).symm
      _ ≤ (max 1 N) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow zero_le_one (le_max_left 1 N) (by norm_num)
  have hB_pos : 0 < B := by linarith
  have hm_eq_B : m = B ^ (-3 : ℤ) := by
    dsimp only [m, B]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
    have hpow : (1 / 4 : ℝ) * (-3 : ℤ) = (-3 / 4 : ℝ) := by norm_num
    rw [hpow]
    by_cases hN1 : 1 ≤ N
    · rw [max_eq_right hN1, min_eq_right]
      rw [← Real.one_rpow (-3 / 4 : ℝ)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one hN1 (by norm_num)
    · push Not at hN1
      rw [max_eq_left hN1.le, Real.one_rpow, min_eq_left]
      rw [← Real.one_rpow (-3 / 4 : ℝ)]
      exact Real.rpow_le_rpow_of_nonpos hN_pos hN1.le (by norm_num)
  have hB4 : B ^ (4 : ℕ) = max 1 N := by
    dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  let coef : Fin n → ℝ := fun j =>
    ((if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)) * ((q j t - q j a) / (q j b - q j a) - θ)
  have hRE_eq : (R - θ • 1) E = ∑ j : Fin n, coef j • colVec v z hv hz j := by
    have hE_rew : E = ∑ j : Fin n, ((if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)) • colVec v z hv hz j := by
      dsimp only [E]; rw [hE]
      have hS_ite : ∑ j ∈ S, colVec v z hv hz j =
          ∑ j : Fin n, (if j ∈ S then (1 : ℝ) else 0) • colVec v z hv hz j := by
        simp [ite_smul]
      rw [hS_ite, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [hE_rew, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change ((if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)) • (R (colVec v z hv hz j) - θ • colVec v z hv hz j) = _
    rw [hR_V j, ← sub_smul, smul_smul]
  have hr_diff : ∀ j : Fin n, |(q j t - q j a) / (q j b - q j a) - θ| ≤ 3 * c * m := by
    intro j
    have hVj_pos : 0 < ‖colVec v z hv hz j‖ := by
      have h1 : |(colVec v z hv hz j) (1, [])| ≤ ‖colVec v z hv hz j‖ := profH_coord_abs_le_norm _ _
      have h2 : (colVec v z hv hz j) (1, []) = 1 := by
        have h1p : ((1 : ℕ+).1 : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
        simp [colVec, mkProfH_apply, colVecCoeff, pwordL_nil, hv1, h1p]
      rw [h2, abs_one] at h1; linarith
    have hact : (R - θ • 1) (colVec v z hv hz j) =
        ((q j t - q j a) / (q j b - q j a) - θ) • colVec v z hv hz j := by
      change R (colVec v z hv hz j) - θ • colVec v z hv hz j = _
      rw [hR_V j, ← sub_smul]
    have h1 := (R - θ • 1).le_opNorm (colVec v z hv hz j)
    rw [hact, norm_smul, Real.norm_eq_abs] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hR_sub_norm (norm_nonneg _))
    exact le_of_mul_le_mul_right h2 hVj_pos
  have hq_sum_le : ∑ j : Fin n, (q j b - q j a) ≤ (1 + c) * N := by
    calc ∑ j : Fin n, (q j b - q j a)
        ≤ ∑ _j : Fin n, (1 + c) * (b - a) :=
          Finset.sum_le_sum fun j _ => by
            have h1 := (abs_le.mp (hq_err j a b ha hab hb)).2
            change q j b - q j a - (b - a) ≤ c * (b - a) at h1
            linarith only [h1]
      _ = (1 + c) * N := by simp [N]; ring
  have hS_card_le : (S.card : ℝ) ≤ (1 + c) * N + 20000 := by
    have hc := (profH_coord_abs_le_norm E (1, [])).trans hE_norm
    have hval : E (1, []) = (S.card : ℝ) - ∑ j : Fin n, (q j b - q j a) := by
      have h1p : ((1 : ℕ+).1 : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; norm_num
      dsimp only [E]; rw [hE]
      simp only [colVec, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mkProfH_apply, colVecCoeff, pwordL_nil, hv1, List.map_nil,
        List.prod_nil, h1p, one_pow, inv_one, mul_one,
        Finset.sum_const, nsmul_eq_mul]
    rw [hval] at hc
    linarith [(abs_le.mp hc).2]
  have hcoef_sum : ∑ j : Fin n, |coef j| ≤ 3 * c * m * (2 * (1 + c) * N + 20000) := by
    calc ∑ j : Fin n, |coef j|
        ≤ ∑ j : Fin n, ((if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a)) * (3 * c * m) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [coef]; rw [abs_mul]
          have hite_nn : (0 : ℝ) ≤ if j ∈ S then 1 else 0 := by split_ifs <;> norm_num
          have habs1 : |(if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)| ≤
              (if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_pos (hq_pos j), abs_of_nonneg hite_nn]
          exact mul_le_mul habs1 (hr_diff j) (abs_nonneg _) (add_nonneg hite_nn (hq_pos j).le)
      _ = (S.card + ∑ j : Fin n, (q j b - q j a)) * (3 * c * m) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
          simp
      _ ≤ 3 * c * m * (2 * (1 + c) * N + 20000) := by
          have h3cm : 0 ≤ 3 * c * m := by positivity
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith only [hS_card_le, hq_sum_le]) h3cm
  have hsplit_G := GInvNormLe_of_split hv hz hB_ge1
    (by positivity : 0 ≤ 3 * c * m * 20000)
    (by positivity : 0 ≤ 3 * c * m * (2 * (1 + c) * N + 20000))
    ((R - θ • 1) E) coef
    (((R - θ • 1).le_opNorm E).trans (mul_le_mul hR_sub_norm hE_norm (norm_nonneg E) (by positivity)))
    hRE_eq hcoef_sum
  have hrad_le1 :
      (B ^ 2 / 100) * (3 * c * m * 20000) +
      (3 * c * m * (2 * (1 + c) * N + 20000)) * (2 * B ^ (-9 : ℤ) / 100) ≤ 1 := by
    have hB2m : B ^ 2 * m ≤ 1 := by
      rw [hm_eq_B]
      have : B ^ 2 * B ^ (-3 : ℤ) = B⁻¹ := by
        rw [← zpow_natCast B 2, ← zpow_add₀ hB_pos.ne']; norm_num
      rw [this]; exact inv_le_one_of_one_le₀ hB_ge1
    have hB12 : m * B ^ (-9 : ℤ) = B ^ (-12 : ℤ) := by
      rw [hm_eq_B, ← zpow_add₀ hB_pos.ne']; norm_num
    have hB12_le1 : B ^ (-12 : ℤ) ≤ 1 := by
      rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hB_ge1)
    have hNB12 : N * B ^ (-12 : ℤ) ≤ 1 := by
      have hN_le_B4 : N ≤ B ^ (4 : ℕ) := by rw [hB4]; exact le_max_right 1 N
      have hB4_le_B12 : B ^ (4 : ℕ) ≤ B ^ (12 : ℕ) := pow_le_pow_right₀ hB_ge1 (by norm_num)
      rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        mul_inv_le_iff₀ (pow_pos hB_pos 12), one_mul]
      linarith only [hN_le_B4, hB4_le_B12]
    have hterm1 : (B ^ 2 / 100) * (3 * c * m * 20000) ≤ 600 * c := by
      have : (B ^ 2 / 100) * (3 * c * m * 20000) = 600 * c * (B ^ 2 * m) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hB2m (by linarith only [hc_nn])).trans_eq (mul_one _)
    have hterm2 : (3 * c * m * (2 * (1 + c) * N + 20000)) * (2 * B ^ (-9 : ℤ) / 100) ≤
        (6 / 100 : ℝ) * c * (2 * (1 + c) + 20000) := by
      have : (3 * c * m * (2 * (1 + c) * N + 20000)) * (2 * B ^ (-9 : ℤ) / 100) =
          (6 / 100 : ℝ) * c * (2 * (1 + c) * (N * B ^ (-12 : ℤ)) + 20000 * B ^ (-12 : ℤ)) := by
        rw [← hB12]; ring
      rw [this]
      have hc0 : 0 ≤ (6 / 100 : ℝ) * c := by linarith only [hc_nn]
      have h1 : 2 * (1 + c) * (N * B ^ (-12 : ℤ)) ≤ 2 * (1 + c) :=
        (mul_le_mul_of_nonneg_left hNB12 (by linarith only [hc_nn])).trans_eq (mul_one _)
      have h2 : 20000 * B ^ (-12 : ℤ) ≤ 20000 := by linarith only [hB12_le1]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hc0
    rw [hc_val] at hterm1 hterm2
    linarith only [hterm1, hterm2]
  refine ⟨zero_le_one, hsplit_G.2.1, hsplit_G.2.2.trans ?_⟩
  exact pow_le_pow_left₀ hsplit_G.1 hrad_le1 2

/-- Lemma 6 (`lem:assign`, Simultaneous row bounds, Section 5):
given `n ≥ 1`, rows `v_{p,j} ∈ [-1, 1]` (`v_{1,j} = 1`), masks `z_{l,j} ∈ [-1, 1]`, and profile
functions `g_l` vanishing at `0, 1` satisfying `eq:profile`, together with any finite forbidden set
`F`, there exist distinct marks `t_j ∈ (0, 1) \ F` drawn from the fixed finite set
`profileCandidateSet n F` with mutual and endpoint separation `≥ 1 / (150000 n)` such that for all
`x ∈ [0, 1]` and all `p : ℕ+`,
`|∑_j (1_{t_j ≤ x} - q_j(x)) v_{p,j}| ≤ 30004 * p^{12}` (Equation (9)). -/
theorem lem_assign {n : ℕ} (hn : 1 ≤ n)
    (v z : ℕ+ → Fin n → ℝ)
    (hv : ∀ p j, |v p j| ≤ 1) (hv1 : ∀ j, v 1 j = 1) (hz : ∀ l j, |z l j| ≤ 1)
    (g : ℕ+ → ℝ → ℝ)
    (hg0 : ∀ l, g l 0 = 0) (hg1 : ∀ l, g l 1 = 0)
    (hg_sum : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|))
    (hg_prof : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      let N : ℝ := (n : ℝ) * (b - a)
      (∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 12 * |g l b - g l a|) ≤
        (10 : ℝ) ^ (-6 : ℤ) * min N (N ^ (1 / 4 : ℝ)))
    (F : Finset ℝ) :
    let q : Fin n → ℝ → ℝ := fun j x => x + ((n : ℝ))⁻¹ * ∑' l : ℕ+, z l j * g l x
    ∃ t : Fin n → ℝ,
      Function.Injective t ∧
      (∀ j : Fin n, t j ∈ profileCandidateSet n F ∧ t j ∉ F) ∧
      (∀ j : Fin n, (1 / (150000 * (n : ℝ)) : ℝ) ≤ t j ∧ t j ≤ 1 - 1 / (150000 * (n : ℝ))) ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → (1 / (150000 * (n : ℝ)) : ℝ) ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j| ≤
          30004 * (p.1 : ℝ) ^ 12) := by
  intro q
  obtain ⟨_, hq_err⟩ := lem_assign_q_err hn z hz g hg0 hg_sum hg_prof
  have hc_val : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
  refine priority_bisection_core hn v z hv hv1 hz q
    (fun j => by simp [q, hg0])
    (fun j => by simp [q, hg1])
    (fun j a b ha hab hb => by
      have h1 := (abs_le.mp (hq_err j a b ha hab hb)).1
      rw [hc_val] at h1
      linarith)
    (fun j a b ha hab hb => by
      let mid : ℝ := (a + b) / 2
      have h1 := abs_le.mp (hq_err j a b ha hab hb)
      have h2 := abs_le.mp (hq_err j a mid ha (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith))
      have hma : mid - a = (b - a) / 2 := by dsimp only [mid]; ring
      rw [hma, hc_val] at h2
      rw [hc_val] at h1
      dsimp only [mid] at h2
      have hden_pos : 0 < q j b - q j a := by linarith
      rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
      constructor <;> nlinarith)
    (fun a b ha hab hb hN1 => by
      have hN0 : 0 ≤ (n : ℝ) * (b - a) := by positivity
      calc ∑ j : Fin n, (q j b - q j a)
          ≤ ∑ _j : Fin n, (1 + (10 : ℝ) ^ (-6 : ℤ)) * (b - a) :=
            Finset.sum_le_sum fun j _ => by
              have h2 := (abs_le.mp (hq_err j a b ha hab hb)).2
              rw [hc_val] at h2 ⊢; linarith
        _ = (1 + (10 : ℝ) ^ (-6 : ℤ)) * ((n : ℝ) * (b - a)) := by simp; ring
        _ ≤ 2 := by rw [hc_val]; linarith)
    (lem_assign_transfer hn v z hv hv1 hz g hg0 hg_sum hg_prof) F

/-! ### Part 8: Lemma 7 (`lem_support`, Restriction to Sublists) & Eq. (oscillation) -/

/-- Auxiliary transfer-operator bound for `lem_support` (extracted to stay well under default heartbeats). -/
private lemma lem_support_transfer {n : ℕ}
    (v' z : ℕ+ → Fin n → ℝ)
    (hv'_b : ∀ p j, |v' p j| ≤ 1) (hz : ∀ l j, |z l j| ≤ 1)
    (hv'_even : ∀ (l : ℕ+) (j : Fin n),
      v' ⟨2 * l.1, by have := l.2; omega⟩ j = if z l j ≠ 0 then 1 else 0)
    (γ : ℕ+ → ℝ → ℝ) (m_l c_l : ℕ+ → ℝ)
    (hγ0 : ∀ l, γ l 0 = 0)
    (hm_ge : ∀ l : ℕ+, max 1 ((Finset.univ.filter (fun j : Fin n => z l j ≠ 0)).card : ℝ) ≤ m_l l)
    (hc_nn : ∀ l : ℕ+, 0 ≤ c_l l)
    (hγ_bound : ∀ (l : ℕ+) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      |γ l b - γ l a| ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ)))
    (hc_sum : Summable (fun l : ℕ+ => (4 * (l.1 : ℝ)) ^ 24 * c_l l))
    (hc_le : ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l ≤ (10 : ℝ) ^ (-9 : ℤ)) :
    let q : Fin n → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l j * γ l x
    ∀ (a b t : ℝ), 0 ≤ a → a < b → b ≤ 1 → a ≤ t → t ≤ b →
      ∃ R : ProfH →L[ℝ] ProfH,
        (∀ j : Fin n, R (colVec v' z hv'_b hz j) =
          ((q j t - q j a) / (q j b - q j a)) • colVec v' z hv'_b hz j) ∧
        (∀ (S : Finset (Fin n)) (ea eb : ProfH),
          ‖ea‖ ≤ 10000 → ‖eb‖ ≤ 10000 →
          eb - ea = (∑ j ∈ S, colVec v' z hv'_b hz j) - ∑ j : Fin n, (q j b - q j a) • colVec v' z hv'_b hz j →
          GInvNormLe (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) 1) := by
  classical
  intro q
  -- Elementary summability and bound helpers.
  have h1_le_4l : ∀ l : ℕ+, (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 12 ∧ (4 * (l.1 : ℝ)) ^ 12 ≤ (4 * (l.1 : ℝ)) ^ 24 := fun l => by
    have h4 : (1 : ℝ) ≤ 4 * (l.1 : ℝ) := by linarith [pnat_one_le l]
    exact ⟨one_le_pow₀ h4, pow_le_pow_right₀ h4 (by norm_num)⟩
  have hγ_le_c : ∀ (l : ℕ+) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      |γ l b - γ l a| ≤ c_l l * (b - a) := fun l a b ha hab hb => by
    by_cases hEq : a = b
    · subst hEq; simp
    · calc |γ l b - γ l a|
          ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ)) :=
            hγ_bound l a b ha (lt_of_le_of_ne hab hEq) hb
        _ ≤ c_l l * (b - a) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hc_nn l) (by linarith))
        _ = c_l l * (b - a) := mul_one _
  have hγ_le_sub : ∀ (l : ℕ+) (a b x y : ℝ), 0 ≤ a → a ≤ x → x ≤ y → y ≤ b → b ≤ 1 → a < b →
      |γ l y - γ l x| ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ)) := by
    intro l a b x y ha hax hxy hyb hb hab
    have hm_pos : 0 < m_l l := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (hm_ge l))
    by_cases hEq : x = y
    · subst hEq; rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (hc_nn l) (by linarith)) (le_min zero_le_one (by positivity))
    · have hlt : x < y := lt_of_le_of_ne hxy hEq
      have h1 := hγ_bound l x y (ha.trans hax) hlt (hyb.trans hb)
      have h2 := mul_min_one_rpow_mono hm_pos (by linarith : 0 < y - x) (by linarith : y - x ≤ b - a)
      rw [mul_assoc] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (hc_nn l))
  have hc_sum_plain : Summable c_l ∧ ∑' l : ℕ+, c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    have hle' : ∀ l : ℕ+, c_l l ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := fun l =>
      le_mul_of_one_le_left (hc_nn l) ((h1_le_4l l).1.trans (h1_le_4l l).2)
    have hs := Summable.of_nonneg_of_le hc_nn hle' hc_sum
    exact ⟨hs, (Summable.tsum_le_tsum hle' hs hc_sum).trans hc_le⟩
  have hzγ_sum : ∀ j x, 0 ≤ x → x ≤ 1 → Summable (fun l : ℕ+ => z l j * γ l x) := fun j x hx0 hx1 => by
    refine Summable.of_norm_bounded hc_sum_plain.1 fun l => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |γ l x| ≤ c_l l := by
      have := hγ_le_c l 0 x le_rfl hx0 hx1
      rw [hγ0 l, sub_zero, sub_zero] at this
      exact this.trans (by nlinarith [hc_nn l])
    calc |z l j| * |γ l x| ≤ 1 * c_l l := mul_le_mul (hz l j) h1 (abs_nonneg _) zero_le_one
      _ = c_l l := one_mul _
  have hq_diff : ∀ j x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      q j y - q j x = (y - x) + ∑' l : ℕ+, z l j * (γ l y - γ l x) := by
    intro j x y hx hxy hy
    dsimp only [q]
    have h1 := (hzγ_sum j y (hx.trans hxy) hy).tsum_sub (hzγ_sum j x hx (hxy.trans hy))
    have h2 : ∑' l : ℕ+, (z l j * γ l y - z l j * γ l x) = ∑' l : ℕ+, z l j * (γ l y - γ l x) :=
      tsum_congr fun l => by ring
    rw [← h2, h1]; ring
  have hq_err_bound : ∀ j x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |q j y - q j x - (y - x)| ≤ (10 : ℝ) ^ (-9 : ℤ) * (y - x) := by
    intro j x y hx hxy hy
    rw [hq_diff j x y hx hxy hy, add_sub_cancel_left]
    have hsum_z : Summable (fun l : ℕ+ => z l j * (γ l y - γ l x)) :=
      Summable.of_norm_bounded (hc_sum_plain.1.mul_right (y - x)) fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hz l j) (hγ_le_c l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    calc |∑' l : ℕ+, z l j * (γ l y - γ l x)|
        ≤ ∑' l : ℕ+, |z l j * (γ l y - γ l x)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_z.norm
      _ ≤ ∑' l : ℕ+, c_l l * (y - x) :=
          Summable.tsum_le_tsum (fun l => by
            rw [abs_mul]
            exact (mul_le_mul (hz l j) (hγ_le_c l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
            hsum_z.norm (hc_sum_plain.1.mul_right _)
      _ = (∑' l : ℕ+, c_l l) * (y - x) := tsum_mul_right
      _ ≤ (10 : ℝ) ^ (-9 : ℤ) * (y - x) := mul_le_mul_of_nonneg_right hc_sum_plain.2 (by linarith)
  exact fun a b t ha hab hb hat htb => by
    have hba_pos : 0 < b - a := by linarith
    let θ : ℝ := (t - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (by linarith)
    let cA : ℕ+ → ℝ := fun l => (γ l b - γ l a) / (b - a)
    let cD : ℕ+ → ℝ := fun l => (γ l t - γ l a) / (b - a)
    have hcA_b : ∀ l : ℕ+, |cA l| * (4 * (l.1 : ℝ)) ^ 12 ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := fun l => by
      dsimp only [cA]
      rw [abs_div, abs_of_pos hba_pos]
      have h1 : |γ l b - γ l a| / (b - a) ≤ c_l l := (div_le_iff₀ hba_pos).mpr (hγ_le_c l a b ha hab.le hb)
      calc |γ l b - γ l a| / (b - a) * (4 * (l.1 : ℝ)) ^ 12
          ≤ c_l l * (4 * (l.1 : ℝ)) ^ 24 :=
            mul_le_mul h1 (h1_le_4l l).2 (by positivity) (hc_nn l)
        _ = (4 * (l.1 : ℝ)) ^ 24 * c_l l := mul_comm _ _
    have hcD_b : ∀ l : ℕ+, |cD l| * (4 * (l.1 : ℝ)) ^ 12 ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := fun l => by
      dsimp only [cD]
      rw [abs_div, abs_of_pos hba_pos]
      have h1 : |γ l t - γ l a| / (b - a) ≤ c_l l := by
        rw [div_le_iff₀ hba_pos]
        exact (hγ_le_c l a t ha hat (htb.trans hb)).trans (mul_le_mul_of_nonneg_left (by linarith) (hc_nn l))
      calc |γ l t - γ l a| / (b - a) * (4 * (l.1 : ℝ)) ^ 12
          ≤ c_l l * (4 * (l.1 : ℝ)) ^ 24 :=
            mul_le_mul h1 (h1_le_4l l).2 (by positivity) (hc_nn l)
        _ = (4 * (l.1 : ℝ)) ^ 24 * c_l l := mul_comm _ _
    have hsumA := Summable.of_nonneg_of_le (fun _ => by positivity) hcA_b hc_sum
    have hsumD := Summable.of_nonneg_of_le (fun _ => by positivity) hcD_b hc_sum
    have hleA : ∑' l : ℕ+, |cA l| * (4 * (l.1 : ℝ)) ^ 12 ≤ (10 : ℝ) ^ (-9 : ℤ) :=
      (Summable.tsum_le_tsum hcA_b hsumA hc_sum).trans hc_le
    have hleD : ∑' l : ℕ+, |cD l| * (4 * (l.1 : ℝ)) ^ 12 ≤ (10 : ℝ) ^ (-9 : ℤ) :=
      (Summable.tsum_le_tsum hcD_b hsumD hc_sum).trans hc_le
    obtain ⟨hA_norm, hA_V⟩ := shiftSeries_props hv'_b hz cA ((10 : ℝ) ^ (-9 : ℤ)) (by positivity) hsumA hleA
    obtain ⟨hD_norm, hD_V⟩ := shiftSeries_props hv'_b hz cD ((10 : ℝ) ^ (-9 : ℤ)) (by positivity) hsumD hleD
    let A : ProfH →L[ℝ] ProfH := ∑' l : ℕ+, cA l • shiftOp l
    let D : ProfH →L[ℝ] ProfH := ∑' l : ℕ+, cD l • shiftOp l
    have hA_half : ‖A‖ ≤ 1 / 2 := hA_norm.trans (by norm_num)
    obtain ⟨invA, hinvL, hinvR, hinv_norm⟩ := one_add_inv_props hA_half
    let R : ProfH →L[ℝ] ProfH := (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA
    -- Eigenvector identity `invA (V' j) = ((b - a) / (q j b - q j a)) • V' j` and `R (V' j) = r_j • V' j`!
    have hinvV : ∀ j : Fin n, invA (colVec v' z hv'_b hz j) =
        ((b - a) / (q j b - q j a)) • colVec v' z hv'_b hz j := by
      intro j
      let αj : ℝ := (q j b - q j a) / (b - a)
      have h1A : (1 + A) (colVec v' z hv'_b hz j) = αj • colVec v' z hv'_b hz j := by
        have hsum_eq : 1 + ∑' l : ℕ+, cA l * z l j = αj := by
          dsimp only [αj]
          rw [hq_diff j a b ha hab.le hb]
          have hrew : ∑' l : ℕ+, cA l * z l j = (b - a)⁻¹ * ∑' l : ℕ+, z l j * (γ l b - γ l a) := by
            rw [← tsum_mul_left]; refine tsum_congr fun l => by dsimp only [cA]; ring
          rw [hrew]; field_simp
        change colVec v' z hv'_b hz j + A (colVec v' z hv'_b hz j) = αj • colVec v' z hv'_b hz j
        rw [(hA_V j).2, ← hsum_eq, add_smul, one_smul]
      have hαj_pos : 0 < αj := by
        have h1 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).1
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        rw [h9] at h1
        exact div_pos (by linarith) hba_pos
      have h1 := congrArg invA h1A
      have hL : invA ((1 + A) (colVec v' z hv'_b hz j)) = colVec v' z hv'_b hz j := by
        have := congrFun (congrArg DFunLike.coe hinvL) (colVec v' z hv'_b hz j); simpa using this
      rw [hL, map_smul] at h1
      have h2 := congrArg (αj⁻¹ • ·) h1.symm
      have hinv_α : αj⁻¹ = (b - a) / (q j b - q j a) := by dsimp only [αj]; rw [inv_div]
      rw [smul_smul, inv_mul_cancel₀ hαj_pos.ne', one_smul, hinv_α] at h2
      exact h2
    have hR_V : ∀ j : Fin n, R (colVec v' z hv'_b hz j) =
        ((q j t - q j a) / (q j b - q j a)) • colVec v' z hv'_b hz j := by
      intro j
      let βj : ℝ := (q j t - q j a) / (b - a)
      have hθD : (θ • (1 : ProfH →L[ℝ] ProfH) + D) (colVec v' z hv'_b hz j) = βj • colVec v' z hv'_b hz j := by
        have hsum_eq : θ + ∑' l : ℕ+, cD l * z l j = βj := by
          dsimp only [βj, θ]
          rw [hq_diff j a t ha hat (htb.trans hb)]
          have hrew : ∑' l : ℕ+, cD l * z l j = (b - a)⁻¹ * ∑' l : ℕ+, z l j * (γ l t - γ l a) := by
            rw [← tsum_mul_left]; refine tsum_congr fun l => by dsimp only [cD]; ring
          rw [hrew]; field_simp
        change θ • colVec v' z hv'_b hz j + D (colVec v' z hv'_b hz j) = βj • colVec v' z hv'_b hz j
        rw [(hD_V j).2, ← add_smul, hsum_eq]
      dsimp only [R]
      rw [ContinuousLinearMap.comp_apply, hinvV j, map_smul, hθD, smul_smul]
      congr 1; dsimp only [βj]; field_simp
    refine ⟨R, hR_V, fun S ea eb hea heb hE => ?_⟩
    let E := eb - ea
    have hE_norm : ‖E‖ ≤ 20000 := (norm_sub_le eb ea).trans (by linarith)
    let b_l : ℕ+ → ℝ := fun l => cD l - θ * cA l
    have hDA_eq : D - θ • A = ∑' l : ℕ+, b_l l • shiftOp l := by
      have hsum_opA : Summable (fun l : ℕ+ => cA l • shiftOp l) :=
        Summable.of_norm_bounded hsumA fun l => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_shiftOp_le l) (abs_nonneg _)
      have hsum_opD : Summable (fun l : ℕ+ => cD l • shiftOp l) :=
        Summable.of_norm_bounded hsumD fun l => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_shiftOp_le l) (abs_nonneg _)
      dsimp only [D, A, b_l]
      have hsm : θ • (∑' l : ℕ+, cA l • shiftOp l) = ∑' l : ℕ+, (θ * cA l) • shiftOp l := by
        have h1 : HasSum (fun l : ℕ+ => θ • (cA l • shiftOp l)) (θ • ∑' l : ℕ+, cA l • shiftOp l) :=
          hsum_opA.hasSum.const_smul θ
        rw [← h1.tsum_eq]
        exact tsum_congr fun l => smul_smul θ (cA l) (shiftOp l)
      have hsum_sm : Summable (fun l : ℕ+ => (θ * cA l) • shiftOp l) :=
        (hsum_opA.hasSum.const_smul θ).summable.congr fun l => smul_smul θ (cA l) (shiftOp l)
      rw [hsm, ← hsum_opD.tsum_sub hsum_sm]
      exact tsum_congr fun l => (sub_smul _ _ _).symm
    have hR_sub_eq : R - θ • 1 = (D - θ • A).comp invA := by
      dsimp only [R]
      calc (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA - θ • 1
          = (θ • (1 : ProfH →L[ℝ] ProfH) + D).comp invA - (θ • (1 + A)).comp invA := by
            rw [ContinuousLinearMap.smul_comp, hinvR]
        _ = (θ • 1 + D - θ • (1 + A)).comp invA := by rw [ContinuousLinearMap.sub_comp]
        _ = (D - θ • A).comp invA := by congr 1; ext x; simp [smul_add]
    let y_l : ℕ+ → ProfH := fun l => b_l l • shiftOp l (invA E)
    have hsum_opB : Summable (fun l : ℕ+ => b_l l • shiftOp l) := by
      refine Summable.of_norm_bounded (hc_sum.mul_left 2) fun l => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hb_abs : |b_l l| ≤ |cD l| + |cA l| := by
        dsimp only [b_l]
        calc |cD l - θ * cA l| ≤ |cD l| + |θ * cA l| := abs_sub _ _
          _ = |cD l| + θ * |cA l| := by rw [abs_mul, abs_of_nonneg hθ0]
          _ ≤ |cD l| + 1 * |cA l| := by linarith [mul_le_mul_of_nonneg_right hθ1 (abs_nonneg (cA l))]
          _ = |cD l| + |cA l| := by ring
      calc |b_l l| * ‖shiftOp l‖ ≤ (|cD l| + |cA l|) * (4 * (l.1 : ℝ)) ^ 12 :=
            mul_le_mul hb_abs (norm_shiftOp_le l) (norm_nonneg _) (by positivity)
        _ = |cD l| * (4 * (l.1 : ℝ)) ^ 12 + |cA l| * (4 * (l.1 : ℝ)) ^ 12 := by ring
        _ ≤ 2 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := by linarith [hcD_b l, hcA_b l]
    have hRE_tsum : (R - θ • 1) E = ∑' l : ℕ+, y_l l := by
      rw [hR_sub_eq, ContinuousLinearMap.comp_apply, hDA_eq]
      have h1 := hsum_opB.hasSum.map (ContinuousLinearMap.apply ℝ ProfH (invA E))
        (ContinuousLinearMap.apply ℝ ProfH (invA E)).continuous
      exact h1.tsum_eq.symm
    have hyl_G : ∀ l : ℕ+, GInvNormLe (y_l l) (2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l)) := by
      intro l
      let Nl : ℝ := m_l l * (b - a)
      have hm_ge1 : 1 ≤ m_l l := (le_max_left _ _).trans (hm_ge l)
      have hNl_pos : 0 < Nl := mul_pos (by linarith) hba_pos
      let Bl : ℝ := (max 1 Nl) ^ (1 / 4 : ℝ)
      have hBl_ge1 : 1 ≤ Bl :=
        calc (1 : ℝ) = (1 : ℝ) ^ (1 / 4 : ℝ) := (Real.one_rpow _).symm
          _ ≤ (max 1 Nl) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow zero_le_one (le_max_left 1 Nl) (by norm_num)
      have hBl_pos : 0 < Bl := by linarith
      have hBl4 : Bl ^ (4 : ℕ) = max 1 Nl := by
        dsimp only [Bl]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hmin_Bl : min 1 (Nl ^ (-3 / 4 : ℝ)) = Bl ^ (-3 : ℤ) := by
        dsimp only [Bl]
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
        have hpow : (1 / 4 : ℝ) * (-3 : ℤ) = (-3 / 4 : ℝ) := by norm_num
        rw [hpow]
        by_cases hN1 : 1 ≤ Nl
        · rw [max_eq_right hN1, min_eq_right]
          rw [← Real.one_rpow (-3 / 4 : ℝ)]
          exact Real.rpow_le_rpow_of_nonpos zero_lt_one hN1 (by norm_num)
        · push Not at hN1
          rw [max_eq_left hN1.le, Real.one_rpow, min_eq_left]
          rw [← Real.one_rpow (-3 / 4 : ℝ)]
          exact Real.rpow_le_rpow_of_nonpos hNl_pos hN1.le (by norm_num)
      have hb_le : |b_l l| ≤ 2 * c_l l * Bl ^ (-3 : ℤ) := by
        dsimp only [b_l, cD, cA]
        have h1 : |γ l t - γ l a| / (b - a) ≤ c_l l * Bl ^ (-3 : ℤ) := by
          rw [div_le_iff₀ hba_pos, ← hmin_Bl]
          have := hγ_le_sub l a b a t ha le_rfl hat htb hb hab
          linarith
        have h2 : |γ l b - γ l a| / (b - a) ≤ c_l l * Bl ^ (-3 : ℤ) := by
          rw [div_le_iff₀ hba_pos, ← hmin_Bl]
          have := hγ_bound l a b ha hab hb
          linarith
        calc |(γ l t - γ l a) / (b - a) - θ * ((γ l b - γ l a) / (b - a))|
            ≤ |(γ l t - γ l a) / (b - a)| + |θ * ((γ l b - γ l a) / (b - a))| := abs_sub _ _
          _ = |γ l t - γ l a| / (b - a) + θ * (|γ l b - γ l a| / (b - a)) := by
              rw [abs_div, abs_of_pos hba_pos, abs_mul, abs_of_nonneg hθ0, abs_div, abs_of_pos hba_pos]
          _ ≤ c_l l * Bl ^ (-3 : ℤ) + 1 * (c_l l * Bl ^ (-3 : ℤ)) := by
              linarith [mul_le_mul hθ1 h2 (by positivity) zero_le_one]
          _ = 2 * c_l l * Bl ^ (-3 : ℤ) := by ring
      have hyl_norm : ‖y_l l‖ ≤ 80000 * c_l l * Bl ^ (-3 : ℤ) * (4 * (l.1 : ℝ)) ^ 12 := by
        dsimp only [y_l]
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖shiftOp l (invA E)‖ ≤ (4 * (l.1 : ℝ)) ^ 12 * (2 * 20000) := by
          calc ‖shiftOp l (invA E)‖ ≤ ‖shiftOp l‖ * ‖invA E‖ := (shiftOp l).le_opNorm _
            _ ≤ (4 * (l.1 : ℝ)) ^ 12 * (‖invA‖ * ‖E‖) :=
                mul_le_mul (norm_shiftOp_le l) (invA.le_opNorm E) (norm_nonneg _) (by positivity)
            _ ≤ (4 * (l.1 : ℝ)) ^ 12 * (2 * 20000) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hinv_norm hE_norm (norm_nonneg E) (by norm_num)) (by positivity)
        calc |b_l l| * ‖shiftOp l (invA E)‖
            ≤ (2 * c_l l * Bl ^ (-3 : ℤ)) * ((4 * (l.1 : ℝ)) ^ 12 * (2 * 20000)) :=
              mul_le_mul hb_le h1 (norm_nonneg _) (by have := hc_nn l; positivity)
          _ = 80000 * c_l l * Bl ^ (-3 : ℤ) * (4 * (l.1 : ℝ)) ^ 12 := by ring
      let coef_l : Fin n → ℝ := fun j =>
        b_l l * (((if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)) *
          ((b - a) / (q j b - q j a)) * z l j)
      have hyl_eq : y_l l = ∑ j : Fin n, coef_l j • colVec v' z hv'_b hz j := by
        have hE_rew : E = ∑ j : Fin n, ((if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)) • colVec v' z hv'_b hz j := by
          dsimp only [E]; rw [hE]
          have hS_ite : ∑ j ∈ S, colVec v' z hv'_b hz j =
              ∑ j : Fin n, (if j ∈ S then (1 : ℝ) else 0) • colVec v' z hv'_b hz j := by
            simp [ite_smul]
          rw [hS_ite, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
        dsimp only [y_l]
        rw [hE_rew, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, hinvV j, map_smul, shiftOp_colVec, smul_smul, smul_smul, smul_smul]
        congr 1; dsimp only [coef_l]; ring
      let suppL : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => z l j ≠ 0)
      have hq_supp : ∑ j ∈ suppL, (q j b - q j a) ≤ (3 / 2 : ℝ) * Nl := by
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        have hcard_le : (suppL.card : ℝ) ≤ m_l l := (le_max_right _ _).trans (hm_ge l)
        calc ∑ j ∈ suppL, (q j b - q j a)
            ≤ ∑ _j ∈ suppL, (3 / 2 : ℝ) * (b - a) :=
              Finset.sum_le_sum fun j _ => by
                have h2 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).2
                rw [h9] at h2; linarith
          _ = (suppL.card : ℝ) * ((3 / 2 : ℝ) * (b - a)) := by simp
          _ ≤ m_l l * ((3 / 2 : ℝ) * (b - a)) := mul_le_mul_of_nonneg_right hcard_le (by linarith)
          _ = (3 / 2 : ℝ) * Nl := by dsimp only [Nl]; ring
      have hS_supp : ((S ∩ suppL).card : ℝ) ≤ (3 / 2 : ℝ) * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12 := by
        let pEven : ℕ+ := ⟨2 * l.1, by have := l.2; omega⟩
        have hc := (profH_coord_abs_le_norm E (pEven, [])).trans hE_norm
        have hp12_pos : (0 : ℝ) < (2 * (l.1 : ℝ)) ^ 12 := by
          have hl_pos : (0 : ℝ) < (l.1 : ℝ) := by exact_mod_cast l.2
          positivity
        have hval : E (pEven, []) =
            ((2 * (l.1 : ℝ)) ^ 12)⁻¹ * (((S ∩ suppL).card : ℝ) - ∑ j ∈ suppL, (q j b - q j a)) := by
          dsimp only [E]; rw [hE]
          have hpL : ((pwordL (pEven, []) : ℕ) : ℝ) = 2 * (l.1 : ℝ) := by
            simp [pwordL, pEven]
          simp only [colVec, lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_smul, Pi.sub_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, mkProfH_apply, colVecCoeff, hpL, List.map_nil,
            List.prod_nil, mul_one]
          have h1 : ∑ j ∈ S, ((2 * (l.1 : ℝ)) ^ 12)⁻¹ * v' pEven j =
              ((2 * (l.1 : ℝ)) ^ 12)⁻¹ * ((S ∩ suppL).card : ℝ) := by
            rw [← Finset.mul_sum]; congr 1
            have hev : ∀ j, v' pEven j = if z l j ≠ 0 then 1 else 0 := fun j => hv'_even l j
            simp_rw [hev]
            have hflt : S.filter (fun j => z l j ≠ 0) = S ∩ suppL := by ext j; simp [suppL]
            simp [Finset.sum_ite, hflt]
          have h2 : ∑ j : Fin n, (q j b - q j a) * (((2 * (l.1 : ℝ)) ^ 12)⁻¹ * v' pEven j) =
              ((2 * (l.1 : ℝ)) ^ 12)⁻¹ * ∑ j ∈ suppL, (q j b - q j a) := by
            rw [Finset.mul_sum]
            have hrew : ∀ j : Fin n, (q j b - q j a) * (((2 * (l.1 : ℝ)) ^ 12)⁻¹ * v' pEven j) =
                if j ∈ suppL then ((2 * (l.1 : ℝ)) ^ 12)⁻¹ * (q j b - q j a) else 0 := fun j => by
              have hev : v' pEven j = if z l j ≠ 0 then 1 else 0 := hv'_even l j
              rw [hev]; by_cases hj : z l j ≠ 0
              · have hjm : j ∈ suppL := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
                rw [ite_eq_left hj, ite_eq_left hjm]; ring
              · have hjm : j ∉ suppL := fun h => hj (Finset.mem_filter.mp h).2
                rw [ite_eq_right hj, ite_eq_right hjm]; ring
            simp_rw [hrew]; simp
          rw [h1, h2, mul_sub]
        rw [hval, abs_mul, abs_of_pos (inv_pos.mpr hp12_pos)] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hp12_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hp12_pos.ne', one_mul] at hmul
        linarith [(abs_le.mp hmul).2]
      have hcoef_l_sum : ∑ j : Fin n, |coef_l j| ≤
          4 * c_l l * Bl ^ (-3 : ℤ) * (3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12) := by
        have hsub : ∑ j : Fin n, |coef_l j| = ∑ j ∈ suppL, |coef_l j| := by
          symm; refine Finset.sum_subset (Finset.subset_univ suppL) fun j _ hj => ?_
          have hz0 : z l j = 0 := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [coef_l, hz0]
        rw [hsub]
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        calc ∑ j ∈ suppL, |coef_l j|
            ≤ ∑ j ∈ suppL, 2 * |b_l l| * ((if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              dsimp only [coef_l]
              rw [abs_mul, abs_mul, abs_mul]
              have hq_pos : 0 < q j b - q j a := by
                have h1 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).1
                rw [h9] at h1; linarith
              have hratio : |(b - a) / (q j b - q j a)| ≤ 2 := by
                rw [abs_of_pos (div_pos hba_pos hq_pos), div_le_iff₀ hq_pos]
                have h1 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).1
                rw [h9] at h1; linarith
              have hite_nn : (0 : ℝ) ≤ if j ∈ S then 1 else 0 := by split_ifs <;> norm_num
              have habs_diff : |(if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)| ≤
                  (if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a) := by
                refine (abs_sub _ _).trans ?_
                rw [abs_of_pos hq_pos, abs_of_nonneg hite_nn]
              have hprod2 : |(if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)| *
                  |(b - a) / (q j b - q j a)| * |z l j| ≤
                  ((if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a)) * 2 * 1 := by
                refine mul_le_mul (mul_le_mul habs_diff hratio (abs_nonneg _) (add_nonneg hite_nn hq_pos.le))
                  (hz l j) (abs_nonneg _) (mul_nonneg (add_nonneg hite_nn hq_pos.le) (by norm_num))
              calc |b_l l| * (|(if j ∈ S then (1 : ℝ) else 0) - (q j b - q j a)| *
                      |(b - a) / (q j b - q j a)| * |z l j|)
                  ≤ |b_l l| * (((if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a)) * 2 * 1) :=
                    mul_le_mul_of_nonneg_left hprod2 (abs_nonneg _)
                _ = 2 * |b_l l| * ((if j ∈ S then (1 : ℝ) else 0) + (q j b - q j a)) := by ring
          _ = 2 * |b_l l| * (((S ∩ suppL).card : ℝ) + ∑ j ∈ suppL, (q j b - q j a)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              congr 2
              simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
          _ ≤ 4 * c_l l * Bl ^ (-3 : ℤ) * (3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12) := by
              have h1 : 2 * |b_l l| ≤ 4 * c_l l * Bl ^ (-3 : ℤ) := by linarith only [hb_le]
              have h2 : ((S ∩ suppL).card : ℝ) + ∑ j ∈ suppL, (q j b - q j a) ≤
                  3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12 := by linarith only [hS_supp, hq_supp]
              have hq_supp_nn : 0 ≤ ∑ j ∈ suppL, (q j b - q j a) :=
                Finset.sum_nonneg fun j _ => by
                  have h1' := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).1
                  rw [h9] at h1'; linarith
              exact mul_le_mul h1 h2 (add_nonneg (Nat.cast_nonneg _) hq_supp_nn) (by have := hc_nn l; positivity)
      have hG_l := GInvNormLe_of_split hv'_b hz hBl_ge1
        (by have := hc_nn l; positivity)
        (by have := hc_nn l; positivity)
        (y_l l) coef_l hyl_norm hyl_eq hcoef_l_sum
      have hrad_l :
          (Bl ^ 2 / 100) * (80000 * c_l l * Bl ^ (-3 : ℤ) * (4 * (l.1 : ℝ)) ^ 12) +
          (4 * c_l l * Bl ^ (-3 : ℤ) * (3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12)) *
            (2 * Bl ^ (-9 : ℤ) / 100) ≤
          2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := by
        have hB23 : Bl ^ 2 * Bl ^ (-3 : ℤ) ≤ 1 := by
          have : Bl ^ 2 * Bl ^ (-3 : ℤ) = Bl⁻¹ := by
            rw [← zpow_natCast Bl 2, ← zpow_add₀ hBl_pos.ne']; norm_num
          rw [this]; exact inv_le_one_of_one_le₀ hBl_ge1
        have hB39 : Bl ^ (-3 : ℤ) * Bl ^ (-9 : ℤ) = Bl ^ (-12 : ℤ) := by
          rw [← zpow_add₀ hBl_pos.ne']; norm_num
        have hB12_le1 : Bl ^ (-12 : ℤ) ≤ 1 := by
          rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hBl_ge1)
        have hNlB12 : Nl * Bl ^ (-12 : ℤ) ≤ 1 := by
          have hNl_le : Nl ≤ Bl ^ (4 : ℕ) := by rw [hBl4]; exact le_max_right 1 Nl
          have hB4_le : Bl ^ (4 : ℕ) ≤ Bl ^ (12 : ℕ) := pow_le_pow_right₀ hBl_ge1 (by norm_num)
          rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
            mul_inv_le_iff₀ (pow_pos hBl_pos 12), one_mul]
          linarith only [hNl_le, hB4_le]
        have h2l_le : (2 * (l.1 : ℝ)) ^ 12 ≤ (4 * (l.1 : ℝ)) ^ 24 := by
          have h1 : (2 * (l.1 : ℝ)) ^ 12 ≤ (4 * (l.1 : ℝ)) ^ 12 :=
            pow_le_pow_left₀ (by positivity) (by have : (0 : ℝ) ≤ (l.1 : ℝ) := Nat.cast_nonneg _; linarith) 12
          exact h1.trans (h1_le_4l l).2
        have hcl_nn : 0 ≤ c_l l := hc_nn l
        have ht1 : (Bl ^ 2 / 100) * (80000 * c_l l * Bl ^ (-3 : ℤ) * (4 * (l.1 : ℝ)) ^ 12) ≤
            800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := by
          have heq : (Bl ^ 2 / 100) * (80000 * c_l l * Bl ^ (-3 : ℤ) * (4 * (l.1 : ℝ)) ^ 12) =
              800 * (Bl ^ 2 * Bl ^ (-3 : ℤ)) * ((4 * (l.1 : ℝ)) ^ 12 * c_l l) := by ring
          rw [heq]
          have h1 : 800 * (Bl ^ 2 * Bl ^ (-3 : ℤ)) * ((4 * (l.1 : ℝ)) ^ 12 * c_l l) ≤
              800 * 1 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) :=
            mul_le_mul (by linarith only [hB23]) (mul_le_mul_of_nonneg_right (h1_le_4l l).2 hcl_nn)
              (by positivity) (by norm_num)
          linarith only [h1]
        have ht2 : (4 * c_l l * Bl ^ (-3 : ℤ) * (3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12)) *
              (2 * Bl ^ (-9 : ℤ) / 100) ≤ 2000 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := by
          have heq : (4 * c_l l * Bl ^ (-3 : ℤ) * (3 * Nl + 20000 * (2 * (l.1 : ℝ)) ^ 12)) *
                (2 * Bl ^ (-9 : ℤ) / 100) =
              (8 / 100 : ℝ) * c_l l * (3 * (Nl * Bl ^ (-12 : ℤ)) + 20000 * (2 * (l.1 : ℝ)) ^ 12 * Bl ^ (-12 : ℤ)) := by
            rw [← hB39]; ring
          rw [heq]
          have h4_ge1 : (1 : ℝ) ≤ (4 * (l.1 : ℝ)) ^ 24 := (h1_le_4l l).1.trans (h1_le_4l l).2
          have h1 : 3 * (Nl * Bl ^ (-12 : ℤ)) ≤ 3 * (4 * (l.1 : ℝ)) ^ 24 := by linarith only [hNlB12, h4_ge1]
          have h2 : 20000 * (2 * (l.1 : ℝ)) ^ 12 * Bl ^ (-12 : ℤ) ≤ 20000 * (4 * (l.1 : ℝ)) ^ 24 := by
            have h2a : 20000 * (2 * (l.1 : ℝ)) ^ 12 * Bl ^ (-12 : ℤ) ≤ 20000 * (2 * (l.1 : ℝ)) ^ 12 * 1 :=
              mul_le_mul_of_nonneg_left hB12_le1 (by positivity)
            linarith only [h2a, h2l_le]
          have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
            3 * (Nl * Bl ^ (-12 : ℤ)) + 20000 * (2 * (l.1 : ℝ)) ^ 12 * Bl ^ (-12 : ℤ) ≤
              20003 * (4 * (l.1 : ℝ)) ^ 24) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 100) hcl_nn)
          have h4 : (8 / 100 : ℝ) * c_l l * (20003 * (4 * (l.1 : ℝ)) ^ 24) ≤ 2000 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := by
            have hnn : 0 ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := by positivity
            linarith only [hnn, show (8 / 100 : ℝ) * c_l l * (20003 * (4 * (l.1 : ℝ)) ^ 24) =
              (160024 / 100 : ℝ) * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) by ring]
          linarith only [h3, h4]
        linarith only [ht1, ht2]
      exact ⟨by have := hc_nn l; positivity, hG_l.2.1,
        hG_l.2.2.trans (pow_le_pow_left₀ hG_l.1 hrad_l 2)⟩
    let w_l : ℕ+ → ProfH := fun l => mkProfH (fun α => (pwordG α)⁻¹ * y_l l α) (hyl_G l).2.1
    have hw_norm : ∀ l : ℕ+, ‖w_l l‖ ≤ 2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) := fun l => by
      have hsq : ‖w_l l‖ ^ 2 ≤ (2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l)) ^ 2 := by
        rw [profH_norm_sq]; exact (hyl_G l).2.2
      nlinarith only [hsq, norm_nonneg (w_l l), show 0 ≤ 2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) by have := hc_nn l; positivity]
    have hw_norm_sum : Summable (fun l : ℕ+ => ‖w_l l‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw_norm (hc_sum.mul_left 2800)
    have hw_sum : Summable w_l := Summable.of_norm hw_norm_sum
    let wTot : ProfH := ∑' l : ℕ+, w_l l
    have hwTot_norm : ‖wTot‖ ≤ 1 := by
      have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
      calc ‖wTot‖ ≤ ∑' l : ℕ+, ‖w_l l‖ := norm_tsum_le_tsum_norm hw_norm_sum
        _ ≤ ∑' l : ℕ+, 2800 * ((4 * (l.1 : ℝ)) ^ 24 * c_l l) :=
            Summable.tsum_le_tsum hw_norm hw_norm_sum (hc_sum.mul_left 2800)
        _ = 2800 * ∑' l : ℕ+, (4 * (l.1 : ℝ)) ^ 24 * c_l l := tsum_mul_left
        _ ≤ 2800 * (10 : ℝ) ^ (-9 : ℤ) := mul_le_mul_of_nonneg_left hc_le (by norm_num)
        _ ≤ 1 := by rw [h9]; norm_num
    have hcoord_eq : ∀ α : PWord, (pwordG α)⁻¹ * ((R - θ • 1) E) α = wTot α := fun α => by
      let ev : ProfH →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun x : ProfH => x α
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun x => by change |x α| ≤ 1 * ‖x‖; rw [one_mul]; exact profH_coord_abs_le_norm x α)
      have hy_sum : Summable y_l := by
        have h1 := hsum_opB.hasSum.map (ContinuousLinearMap.apply ℝ ProfH (invA E))
          (ContinuousLinearMap.apply ℝ ProfH (invA E)).continuous
        exact h1.summable
      have hL : ((R - θ • 1) E) α = ∑' l : ℕ+, y_l l α := by
        rw [hRE_tsum]
        exact (hy_sum.hasSum.map ev ev.continuous).tsum_eq.symm
      have hR : wTot α = ∑' l : ℕ+, w_l l α :=
        (hw_sum.hasSum.map ev ev.continuous).tsum_eq.symm
      rw [hL, hR, ← tsum_mul_left]
      rfl
    have hcoord_eq' : ∀ α : PWord, (pwordG α)⁻¹ * (R (eb - ea) - ((t - a) / (b - a)) • (eb - ea)) α = wTot α :=
      fun α => by simpa [E, θ] using hcoord_eq α
    refine ⟨zero_le_one, (profH_summable_sq wTot).congr (fun α => by rw [hcoord_eq' α]), ?_⟩
    have hsq : ‖wTot‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg wTot) hwTot_norm 2
    rw [profH_norm_sq] at hsq
    exact (tsum_congr fun α => by rw [hcoord_eq' α]).trans_le hsq

/-- Lemma 7 (`lem:support`, Restriction to sublists, Section 5.4):
given `n ≥ 1`, rows `v_{p,j} ∈ [-1, 1]` (`v_{1,j} = 1`), masks `z_{l,j} ∈ [-1, 1]`, support bounds
`m_l ≥ max(1, #{j | z_{l,j} ≠ 0})`, and profile functions `γ_l` vanishing at `0, 1` satisfying
`eq:support` (`|δ_I γ_l| ≤ c_l |I| min(1, (m_l |I|)^{-3/4})` and `∑ (4 l)^{24} c_l ≤ 10^{-9}`),
together with any finite forbidden set `F`, there exist distinct marks `t_j ∈ (0, 1) \ F` drawn
from `profileCandidateSet n F` with mutual and endpoint separation `≥ 1 / (150000 n)` such that for
all `x ∈ [0, 1]` and all `p : ℕ+`,
`|∑_j (1_{t_j ≤ x} - q_j(x)) v_{p,j}| ≤ 30004 * 2^{12} * p^{12}`!
Note: the hypotheses are automatically inherited by EVERY sublist (keeping `γ_l, c_l, m_l` unchanged)! -/
theorem lem_support {n : ℕ} (hn : 1 ≤ n)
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
    let q : Fin n → ℝ → ℝ := fun j x => x + ∑' l : ℕ+, z l j * γ l x
    ∃ t : Fin n → ℝ,
      Function.Injective t ∧
      (∀ j : Fin n, t j ∈ profileCandidateSet n F ∧ t j ∉ F) ∧
      (∀ j : Fin n, (1 / (150000 * (n : ℝ)) : ℝ) ≤ t j ∧ t j ≤ 1 - 1 / (150000 * (n : ℝ))) ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → (1 / (150000 * (n : ℝ)) : ℝ) ≤ |t j₁ - t j₂|) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ p : ℕ+,
        |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j| ≤
          30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12) := by
  classical
  intro q
  let v' : ℕ+ → Fin n → ℝ := fun p j =>
    if hodd : p.1 % 2 = 1 then
      v ⟨(p.1 + 1) / 2, by have := p.2; omega⟩ j
    else
      if z ⟨p.1 / 2, by have := p.2; omega⟩ j ≠ 0 then 1 else 0
  have hv'_b : ∀ p j, |v' p j| ≤ 1 := fun p j => by
    dsimp only [v']
    split_ifs
    · exact hv _ j
    · norm_num
    · norm_num
  have hv'_1 : ∀ j, v' 1 j = 1 := fun j => by dsimp only [v']; exact hv1 j
  have hv'_odd : ∀ (p : ℕ+) (j : Fin n),
      v' ⟨2 * p.1 - 1, by have := p.2; omega⟩ j = v p j := fun p j => by
    have hodd : (2 * p.1 - 1) % 2 = 1 := by have := p.2; omega
    have hdiv : (2 * p.1 - 1 + 1) / 2 = p.1 := by have := p.2; omega
    dsimp only [v']; rw [dite_eq_left hodd]; congr 1; exact PNat.eq hdiv
  have hv'_even : ∀ (l : ℕ+) (j : Fin n),
      v' ⟨2 * l.1, by have := l.2; omega⟩ j = if z l j ≠ 0 then 1 else 0 := fun l j => by
    have heven : (2 * l.1) % 2 ≠ 1 := by omega
    have hdiv : (2 * l.1) / 2 = l.1 := by omega
    dsimp only [v']; rw [dite_eq_right heven]
    have hdiv' : (⟨2 * l.1 / 2, by have := l.2; omega⟩ : ℕ+) = l := PNat.eq hdiv
    rw [hdiv']
  have hγ_le_c : ∀ (l : ℕ+) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      |γ l b - γ l a| ≤ c_l l * (b - a) := fun l a b ha hab hb => by
    by_cases hEq : a = b
    · subst hEq; simp
    · calc |γ l b - γ l a|
          ≤ c_l l * (b - a) * min 1 ((m_l l * (b - a)) ^ (-3 / 4 : ℝ)) :=
            hγ_bound l a b ha (lt_of_le_of_ne hab hEq) hb
        _ ≤ c_l l * (b - a) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hc_nn l) (by linarith))
        _ = c_l l * (b - a) := mul_one _
  have hc_sum_plain : Summable c_l ∧ ∑' l : ℕ+, c_l l ≤ (10 : ℝ) ^ (-9 : ℤ) := by
    have hle' : ∀ l : ℕ+, c_l l ≤ (4 * (l.1 : ℝ)) ^ 24 * c_l l := fun l =>
      le_mul_of_one_le_left (hc_nn l) (one_le_pow₀ (by linarith [pnat_one_le l] : (1 : ℝ) ≤ 4 * (l.1 : ℝ)))
    have hs := Summable.of_nonneg_of_le hc_nn hle' hc_sum
    exact ⟨hs, (Summable.tsum_le_tsum hle' hs hc_sum).trans hc_le⟩
  have hzγ_sum : ∀ j x, 0 ≤ x → x ≤ 1 → Summable (fun l : ℕ+ => z l j * γ l x) := fun j x hx0 hx1 => by
    refine Summable.of_norm_bounded hc_sum_plain.1 fun l => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |γ l x| ≤ c_l l := by
      have := hγ_le_c l 0 x le_rfl hx0 hx1; rw [hγ0 l, sub_zero, sub_zero] at this
      exact this.trans (by nlinarith [hc_nn l])
    calc |z l j| * |γ l x| ≤ 1 * c_l l := mul_le_mul (hz l j) h1 (abs_nonneg _) zero_le_one
      _ = c_l l := one_mul _
  have hq_err_bound : ∀ j x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |q j y - q j x - (y - x)| ≤ (10 : ℝ) ^ (-9 : ℤ) * (y - x) := by
    intro j x y hx hxy hy
    have hq_diff : q j y - q j x = (y - x) + ∑' l : ℕ+, z l j * (γ l y - γ l x) := by
      dsimp only [q]
      have h1 := (hzγ_sum j y (hx.trans hxy) hy).tsum_sub (hzγ_sum j x hx (hxy.trans hy))
      have h2 : ∑' l : ℕ+, (z l j * γ l y - z l j * γ l x) = ∑' l : ℕ+, z l j * (γ l y - γ l x) :=
        tsum_congr fun l => by ring
      rw [← h2, h1]; ring
    rw [hq_diff, add_sub_cancel_left]
    have hsum_z : Summable (fun l : ℕ+ => z l j * (γ l y - γ l x)) :=
      Summable.of_norm_bounded (hc_sum_plain.1.mul_right (y - x)) fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hz l j) (hγ_le_c l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    calc |∑' l : ℕ+, z l j * (γ l y - γ l x)|
        ≤ ∑' l : ℕ+, |z l j * (γ l y - γ l x)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_z.norm
      _ ≤ ∑' l : ℕ+, c_l l * (y - x) :=
          Summable.tsum_le_tsum (fun l => by
            rw [abs_mul]
            exact (mul_le_mul (hz l j) (hγ_le_c l x y hx hxy hy) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
            hsum_z.norm (hc_sum_plain.1.mul_right _)
      _ = (∑' l : ℕ+, c_l l) * (y - x) := tsum_mul_right
      _ ≤ (10 : ℝ) ^ (-9 : ℤ) * (y - x) := mul_le_mul_of_nonneg_right hc_sum_plain.2 (by linarith)
  have htransfer := lem_support_transfer v' z hv'_b hz hv'_even γ m_l c_l hγ0 hm_ge hc_nn hγ_bound hc_sum hc_le
  -- Apply `priority_bisection_core` to the enlarged rows `v'`!
  obtain ⟨t, ht_inj, ht_cand, ht_end, ht_sep, ht_row⟩ :=
    priority_bisection_core hn v' z hv'_b hv'_1 hz q
      (fun j => by simp [q, hγ0])
      (fun j => by simp [q, hγ1])
      (fun j a b ha hab hb => by
        have h1 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).1
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        rw [h9] at h1
        linarith)
      (fun j a b ha hab hb => by
        let mid : ℝ := (a + b) / 2
        have h1 := abs_le.mp (hq_err_bound j a b ha hab.le hb)
        have h2 := abs_le.mp (hq_err_bound j a mid ha (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith))
        have hma : mid - a = (b - a) / 2 := by dsimp only [mid]; ring
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        rw [hma, h9] at h2
        rw [h9] at h1
        dsimp only [mid] at h2
        have hden : 0 < q j b - q j a := by linarith
        rw [le_div_iff₀ hden, div_le_iff₀ hden]
        constructor <;> nlinarith)
      (fun a b ha hab hb hN1 => by
        have h9 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000000000 := by norm_num
        have hN0 : 0 ≤ (n : ℝ) * (b - a) := by positivity
        calc ∑ j : Fin n, (q j b - q j a)
            ≤ ∑ _j : Fin n, (1 + (10 : ℝ) ^ (-9 : ℤ)) * (b - a) :=
              Finset.sum_le_sum fun j _ => by
                have h2 := (abs_le.mp (hq_err_bound j a b ha hab.le hb)).2
                rw [h9] at h2 ⊢; linarith
          _ = (1 + (10 : ℝ) ^ (-9 : ℤ)) * ((n : ℝ) * (b - a)) := by simp; ring
          _ ≤ 2 := by rw [h9]; linarith)
      htransfer F
  refine ⟨t, ht_inj, ht_cand, ht_end, ht_sep, fun x hx0 hx1 p => ?_⟩
  let p' : ℕ+ := ⟨2 * p.1 - 1, by have := p.2; omega⟩
  have h1 := ht_row x hx0 hx1 p'
  have heq : ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v p j =
      ∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v' p' j :=
    Finset.sum_congr rfl fun j _ => by rw [hv'_odd p j]
  rw [heq]
  have hp_le : (p'.1 : ℝ) ≤ 2 * (p.1 : ℝ) := by
    have : 2 * p.1 - 1 ≤ 2 * p.1 := Nat.sub_le _ _
    exact_mod_cast this
  have hp12 : (p'.1 : ℝ) ^ 12 ≤ (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 12
  calc |∑ j : Fin n, ((if t j ≤ x then (1 : ℝ) else 0) - q j x) * v' p' j|
      ≤ 30004 * (p'.1 : ℝ) ^ 12 := h1
    _ ≤ 30004 * ((2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12) := by gcongr
    _ = 30004 * (2 ^ 12 : ℝ) * (p.1 : ℝ) ^ 12 := by ring

/-- Lipschitz–oscillation interpolation bound (`eq:oscillation`, Section 5.4):
if `|γ b - γ a| ≤ L * (b - a)` and `|γ b - γ a| ≤ osc` on `[0, 1]`, then for any `m ≥ 1`,
`|γ b - γ a| ≤ max L ((L * m^3 * osc^3)^{1/4}) * (b - a) * min 1 ((m * (b - a))^{-3/4})`! -/
theorem eq_oscillation {γ : ℝ → ℝ} {L osc m : ℝ} (hL : 0 ≤ L) (hosc : 0 ≤ osc) (hm : 1 ≤ m)
    (hLip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |γ b - γ a| ≤ L * (b - a))
    (hOsc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → |γ b - γ a| ≤ osc) :
    let c := max L ((L * m ^ 3 * osc ^ 3) ^ (1 / 4 : ℝ))
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      |γ b - γ a| ≤ c * (b - a) * min 1 ((m * (b - a)) ^ (-3 / 4 : ℝ)) := by
  intro c a b ha hab hb
  have hba : 0 < b - a := by linarith
  have hm_pos : 0 < m := by linarith
  have h1 := hLip a b ha hab.le hb
  have h2 := hOsc a b ha hab.le hb
  rw [mul_min_of_nonneg _ _ (mul_nonneg (le_trans hL (le_max_left _ _)) hba.le), mul_one]
  refine le_min ?_ ?_
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hba.le)
  · have h4 : |γ b - γ a| ^ (4 : ℕ) ≤ (L * (b - a)) * osc ^ (3 : ℕ) := by
      have : |γ b - γ a| ^ (4 : ℕ) = |γ b - γ a| * |γ b - γ a| ^ (3 : ℕ) := by ring
      rw [this]
      exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 3) (pow_nonneg (abs_nonneg _) 3)
        (mul_nonneg hL hba.le)
    have hpow : ((L * (b - a)) * osc ^ (3 : ℕ)) ^ (1 / 4 : ℝ) =
        (L * m ^ 3 * osc ^ 3) ^ (1 / 4 : ℝ) * ((b - a) * (m * (b - a)) ^ (-3 / 4 : ℝ)) := by
      have hmba : 0 < m * (b - a) := mul_pos hm_pos hba
      rw [Real.mul_rpow hm_pos.le hba.le]
      have hleft : (L * (b - a)) * osc ^ 3 = (L * m ^ 3 * osc ^ 3) * ((b - a) * m ^ (-3 : ℤ)) := by
        rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; field_simp
      rw [hleft, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow hba.le (by positivity), ← Real.rpow_intCast m (-3),
        ← Real.rpow_mul hm_pos.le]
      have h14 : (b - a) ^ (1 / 4 : ℝ) = (b - a) * (b - a) ^ (-3 / 4 : ℝ) := by
        have h1 : (b - a) * (b - a) ^ (-3 / 4 : ℝ) = (b - a) ^ (1 : ℝ) * (b - a) ^ (-3 / 4 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hba]; norm_num
      rw [h14]; norm_num; ring
    have hroot : |γ b - γ a| ≤ ((L * (b - a)) * osc ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
      have h0 : |γ b - γ a| = (|γ b - γ a| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
      rw [h0]
      exact Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) 4) h4 (by norm_num)
    rw [hpow] at hroot
    rw [mul_assoc]
    exact hroot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SharpSteinitz

