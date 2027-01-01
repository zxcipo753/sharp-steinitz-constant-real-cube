module

public import SharpSteinitz.Spec
public import SharpSteinitz.PriceScalar
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Section 4 (Part A): 3-Copy Stationary Coupling, Prékopa–Leindler, Fiber Minimization, and Brascamp–Lieb

Formalizes Sections 4.1–4.2 of *"The Sharp Square-Root Steinitz Constant for the Real Cube"*:
- **Section 4.1 (`stationary_three_copy_walk`)**: The 6-case 3-copy Metropolis coupling table
  (`AAA`–`CCC`), full 27-vertex symmetry & mixture kernel, second-difference criterion
  `F(x + v) + F(x - v) - 2 F(x) ≤ 1/2 → a + b ≥ 1/3`, and a Giry-monad-free proof of the
  stationary 3-copy walk union bound on `Fin m → ℝ`.
- **Section 4.2 (`prekopa_leindler_nd`)**: 1D transport proof of Prékopa–Leindler via inverse CDFs
  and `integral_image_eq_integral_abs_deriv_smul`, lifted to `Fin n → ℝ` by induction on `n` for
  strictly positive continuous functions with Gaussian decay, plus monotone-limit log-concavity
  of fiber marginals (`even_logconcave_max_at_zero`).
- **Section 4.2 (`fiberMin_derivative`, Equation (eq:derivative))**: Strong-convexity fiber
  minimization `F(y) = min_{e ∈ H, Q e = y} f(e)`, `C¹` regularity of `e(y)` via the Implicit
  Function Theorem, `Jᵀ B J = F''(y)`, and `J (F'')⁻¹ Jᵀ = P(H, B) - P(H', B)`.
- **Section 4.2 (`brascamp_lieb_variance`, Equation (eq:variance) & `lq_hypercontractivity_tail`)**:
  Brascamp–Lieb variance inequality via Prékopa–Leindler for `C²_c` functions, extension via smooth
  bump cutoff and mollification to locally Lipschitz functions with polynomial growth, and the
  dyadic `L^q` bootstrap (`‖X‖_q ≤ C q b`) and Markov exponential tail bound (`≤ e^{-p}`).
-/

namespace SharpSteinitz

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 6 : ℝ)); linarith
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hp : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 5 / 6) hp).mp h1
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc Real.exp (1 / 6 : ℝ) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma integrable_fin_prod {n : ℕ} {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {f : Fin n → E → ℝ} (hf : ∀ i : Fin n, Integrable (f i)) :
    Integrable (fun x : Fin n → E => ∏ i : Fin n, f i (x i)) := by
  induction n with
  | zero =>
    have h1 : (fun _ : Fin 0 → E => (1 : ℝ)) = fun x : Fin 0 → E => ∏ i : Fin 0, f i (x i) := by
      funext x; simp
    rw [← h1]
    have hvol : (volume : Measure (Fin 0 → E)) Set.univ ≠ ⊤ := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure E)) Set.univ ≠ ⊤
      rw [Measure.pi_univ]; simp
    exact integrableOn_univ.mp (integrableOn_const hvol)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have hprod : Integrable (fun p : E × (Fin n → E) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
      (hf 0).mul_prod (ih (fun j => hf j.succ))
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    change f 0 (x 0) * ∏ j : Fin n, f j.succ (Fin.removeNth 0 x j) = ∏ i : Fin (n + 1), f i (x i)
    rw [Fin.prod_univ_succ]; rfl

private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma integral_fin_prod {n : ℕ} {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (f : Fin n → E → ℝ) :
    ∫ x : Fin n → E, (∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∫ y : E, f i y := by
  induction n with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → E)).real Set.univ = 1 := by
      rw [Measure.real_def]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure E)) Set.univ).toReal = 1
      rw [Measure.pi_univ]; simp
    have h1 : ∀ x : Fin 0 → E, (∏ i : Fin 0, f i (x i)) = 1 := fun _ => Finset.prod_eq_one fun i _ => i.elim0
    have h2 : (∏ i : Fin 0, ∫ y : E, f i y) = 1 := Finset.prod_eq_one fun i _ => i.elim0
    simp_rw [h1]
    rw [h2, integral_const, hvol, one_smul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E) 0
    have h1 : (fun x : Fin (n + 1) → E => ∏ i : Fin (n + 1), f i (x i)) =
        fun x => (fun p : E × (Fin n → E) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) (e x) := by
      funext x
      change ∏ i : Fin (n + 1), f i (x i) = f 0 (x 0) * ∏ j : Fin n, f j.succ (Fin.removeNth 0 x j)
      rw [Fin.prod_univ_succ]; rfl
    rw [h1, hmp.integral_comp' (g := fun p : E × (Fin n → E) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))]
    have hpm := MeasureTheory.integral_prod_mul (μ := (volume : Measure E))
      (ν := (volume : Measure (Fin n → E))) (f 0) (fun y : Fin n → E => ∏ j : Fin n, f j.succ (y j))
    change ∫ p : E × (Fin n → E), f 0 p.1 * (∏ j : Fin n, f j.succ (p.2 j)) ∂(volume.prod volume) = _
    rw [hpm, ih (fun j => f j.succ), Fin.prod_univ_succ]

private lemma continuousAt_matrix_inv_tr {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hdet : M.det ≠ 0) :
    ContinuousAt (fun A : Matrix (Fin r) (Fin r) ℝ => A⁻¹) M := by
  have hopen : IsOpen {A : Matrix (Fin r) (Fin r) ℝ | A.det ≠ 0} :=
    isOpen_ne.preimage continuous_id.matrix_det
  have hmem : {A : Matrix (Fin r) (Fin r) ℝ | A.det ≠ 0} ∈ nhds M :=
    hopen.mem_nhds hdet
  have heq : (fun A : Matrix (Fin r) (Fin r) ℝ => A⁻¹) =ᶠ[nhds M]
      (fun A : Matrix (Fin r) (Fin r) ℝ => (A.det)⁻¹ • A.adjugate) := by
    filter_upwards [hmem] with A _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [continuousAt_congr heq]
  have hadj : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => A.adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hrew : (fun A : Matrix (Fin r) (Fin r) ℝ => A.adjugate i j) =
        fun A => (Matrix.of fun a b => if a = j then Pi.single i (1 : ℝ) b else A a b).det := by
      ext A; rw [Matrix.adjugate_apply]; congr 1; ext a b
      by_cases h : a = j
      · subst h; simp [Matrix.updateRow_self]
      · simp [h]
    rw [hrew]
    refine continuous_id.matrix_det.comp (continuous_pi fun a => continuous_pi fun b => ?_)
    by_cases haj : a = j
    · simp only [Matrix.of_apply, haj, ↓reduceIte]; exact continuous_const
    · simp only [Matrix.of_apply, haj, ↓reduceIte]; exact (continuous_apply b).comp (continuous_apply a)
  exact ((continuous_id.matrix_det.continuousAt.inv₀ hdet).smul hadj.continuousAt)

/-! ### Part 1: 3-Copy Stationary Metropolis Coupling (Section 4.1) -/

/-- The three vertices of the triangle `{(a, b) | 0 ≤ a, b ≤ 1/3, a + b ≥ 1/3}`:
`A = (1/3, 0)`, `B = (0, 1/3)`, `C = (1/3, 1/3)`. -/
inductive Vertex3 : Type
  | A | B | C
  deriving DecidableEq, Repr

instance : Fintype Vertex3 where
  elems := {.A, .B, .C}
  complete := by rintro (_ | _ | _) <;> simp

/-- Raw 6-position lookup table for the 6 canonical vertex triples (Section 4.1, lines 708–713). -/
def canonicalTable6 : Vertex3 → Vertex3 → Vertex3 → Fin 6 → Fin 3 → ℤ
  | .A, .A, .A, k, c =>
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
      | 1, 4 => 1 | 1, 5 => 1 | 1, _ => 0
      | _, 1 => 1 | _, 2 => 1 | _, _ => 0
  | .A, .A, .B, k, c =>
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
      | 1, 4 => 1 | 1, 5 => 1 | 1, _ => 0
      | _, 1 => -1 | _, 2 => -1 | _, _ => 0
  | .A, .A, .C, k, c =>
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
      | 1, 3 => 1 | 1, 5 => 1 | 1, _ => 0
      | _, 1 => -1 | _, 2 => 1 | _, 3 => -1 | _, 4 => 1 | _, _ => 0
  | .A, .B, .C, k, c =>
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
      | 1, 0 => -1 | 1, 1 => -1 | 1, _ => 0
      | _, 0 => -1 | _, 2 => -1 | _, 4 => 1 | _, 5 => 1 | _, _ => 0
  | .A, .C, .C, k, c =>
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
      | 1, 0 => -1 | 1, 1 => -1 | 1, 3 => 1 | 1, 5 => 1 | 1, _ => 0
      | _, 0 => -1 | _, 2 => 1 | _, 3 => -1 | _, 4 => 1 | _, _ => 0
  | _, _, _, k, c => -- CCC (default for canonical cases)
      match c.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 3 => 1 | 0, 4 => -1 | 0, _ => 0
      | 1, 0 => -1 | 1, 1 => -1 | 1, 4 => 1 | 1, 5 => 1 | 1, _ => 0
      | _, 0 => -1 | _, 1 => 1 | _, 2 => -1 | _, 4 => 1 | _, _ => 0

/-- Flip `A ↔ B` while keeping `C` fixed (corresponds to negating all steps). -/
def Vertex3.flip : Vertex3 → Vertex3
  | .A => .B
  | .B => .A
  | .C => .C

/-- Numeric rank `A ↦ 0, B ↦ 1, C ↦ 2` for sorting a triple of vertices. -/
def Vertex3.rank : Vertex3 → ℕ
  | .A => 0
  | .B => 1
  | .C => 2

/-- Sorting permutation of a 3-tuple of ranks `(r0, r1, r2)` as a function `Fin 3 → Fin 3`
giving the source index of each sorted slot (`slot ↦ original copy`). -/
def sortPerm3 (v : Fin 3 → Vertex3) : Fin 3 → Fin 3 :=
  let r0 := (v 0).rank
  let r1 := (v 1).rank
  let r2 := (v 2).rank
  if r0 ≤ r1 then
    if r1 ≤ r2 then ![0, 1, 2]
    else if r0 ≤ r2 then ![0, 2, 1]
    else ![2, 0, 1]
  else
    if r0 ≤ r2 then ![1, 0, 2]
    else if r1 ≤ r2 then ![1, 2, 0]
    else ![2, 1, 0]

/-- Inverse of `sortPerm3 v`: maps each original copy `c : Fin 3` to its sorted slot. -/
def sortInv3 (v : Fin 3 → Vertex3) (c : Fin 3) : Fin 3 :=
  let p := sortPerm3 v
  if p 0 = c then 0 else if p 1 = c then 1 else 2

/-- Explicit 3-argument coupling table for fast kernel reduction over all `27` triples. -/
def couplingTableAux (v0 v1 v2 : Vertex3) (k : Fin 6) (c : Fin 3) : ℤ :=
  let v : Fin 3 → Vertex3 := ![v0, v1, v2]
  let nA := (if v0 = .A then 1 else 0) + (if v1 = .A then 1 else 0) + (if v2 = .A then 1 else 0)
  let nB := (if v0 = .B then 1 else 0) + (if v1 = .B then 1 else 0) + (if v2 = .B then 1 else 0)
  if nA < nB then
    let vf : Fin 3 → Vertex3 := fun i => (v i).flip
    let p := sortPerm3 vf
    Int.neg (canonicalTable6 (vf (p 0)) (vf (p 1)) (vf (p 2)) k (sortInv3 vf c))
  else
    let p := sortPerm3 v
    canonicalTable6 (v (p 0)) (v (p 1)) (v (p 2)) k (sortInv3 v c)

/-- Full 27-vertex coupling table `couplingTable v k c ∈ {-1, 0, 1}` for any `v : Fin 3 → Vertex3`,
position `k : Fin 6`, and copy `c : Fin 3`. -/
def couplingTable (v : Fin 3 → Vertex3) (k : Fin 6) (c : Fin 3) : ℤ :=
  couplingTableAux (v 0) (v 1) (v 2) k c

private lemma couplingTableAux_mem (v0 v1 v2 : Vertex3) (k : Fin 6) (c : Fin 3) :
    couplingTableAux v0 v1 v2 k c = -1 ∨ couplingTableAux v0 v1 v2 k c = 0 ∨
      couplingTableAux v0 v1 v2 k c = 1 := by
  cases v0 <;> cases v1 <;> cases v2 <;> revert k c <;> decide

lemma couplingTable_mem (v : Fin 3 → Vertex3) (k : Fin 6) (c : Fin 3) :
    couplingTable v k c = -1 ∨ couplingTable v k c = 0 ∨ couplingTable v k c = 1 :=
  couplingTableAux_mem (v 0) (v 1) (v 2) k c

private lemma couplingTableAux_sum_sign (v0 v1 v2 : Vertex3) (k : Fin 6) :
    couplingTableAux v0 v1 v2 k 0 + couplingTableAux v0 v1 v2 k 1 + couplingTableAux v0 v1 v2 k 2 = 1 ∨
    couplingTableAux v0 v1 v2 k 0 + couplingTableAux v0 v1 v2 k 1 + couplingTableAux v0 v1 v2 k 2 = -1 := by
  cases v0 <;> cases v1 <;> cases v2 <;> revert k <;> decide

lemma couplingTable_sum_sign (v : Fin 3 → Vertex3) (k : Fin 6) :
    couplingTable v k 0 + couplingTable v k 1 + couplingTable v k 2 = 1 ∨
    couplingTable v k 0 + couplingTable v k 1 + couplingTable v k 2 = -1 :=
  couplingTableAux_sum_sign (v 0) (v 1) (v 2) k

private lemma couplingTableAux_marginal_pos (v0 v1 v2 : Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTableAux v0 v1 v2 k c = 1)).card =
      if (![v0, v1, v2] c) = .A ∨ (![v0, v1, v2] c) = .C then 2 else 0 := by
  cases v0 <;> cases v1 <;> cases v2 <;> revert c <;> decide

lemma couplingTable_marginal_pos (v : Fin 3 → Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTable v k c = 1)).card =
      if v c = .A ∨ v c = .C then 2 else 0 := by
  have hv : ![v 0, v 1, v 2] c = v c := by fin_cases c <;> rfl
  have h := couplingTableAux_marginal_pos (v 0) (v 1) (v 2) c
  rw [hv] at h
  exact h

private lemma couplingTableAux_marginal_neg (v0 v1 v2 : Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTableAux v0 v1 v2 k c = -1)).card =
      if (![v0, v1, v2] c) = .B ∨ (![v0, v1, v2] c) = .C then 2 else 0 := by
  cases v0 <;> cases v1 <;> cases v2 <;> revert c <;> decide

lemma couplingTable_marginal_neg (v : Fin 3 → Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTable v k c = -1)).card =
      if v c = .B ∨ v c = .C then 2 else 0 := by
  have hv : ![v 0, v 1, v 2] c = v c := by fin_cases c <;> rfl
  have h := couplingTableAux_marginal_neg (v 0) (v 1) (v 2) c
  rw [hv] at h
  exact h

private lemma couplingTableAux_marginal_zero (v0 v1 v2 : Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTableAux v0 v1 v2 k c = 0)).card =
      if (![v0, v1, v2] c) = .C then 2 else 4 := by
  cases v0 <;> cases v1 <;> cases v2 <;> revert c <;> decide

lemma couplingTable_marginal_zero (v : Fin 3 → Vertex3) (c : Fin 3) :
    (Finset.univ.filter (fun k : Fin 6 => couplingTable v k c = 0)).card =
      if v c = .C then 2 else 4 := by
  have hv : ![v 0, v 1, v 2] c = v c := by fin_cases c <;> rfl
  have h := couplingTableAux_marginal_zero (v 0) (v 1) (v 2) c
  rw [hv] at h
  exact h

/-- The finite set of single-copy moves `{-1, 0, 1} ⊆ ℤ`. -/
def stepSet1 : Finset ℤ := {-1, 0, 1}

/-- The finite set of 3-copy moves `{-1, 0, 1}^3` (represented via `Fin 3 → Fin 3` mapped to `{-1, 0, 1}`). -/
def moveVal : Fin 3 → ℤ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

lemma moveVal_injective : Function.Injective moveVal := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [moveVal] at h ⊢

/-- Vertex mixture weights `(1 - 3b, 1 - 3a, 3(a + b) - 1)` for `(a, b)` in the triangle. -/
def vertexWeight (a b : ℝ) : Vertex3 → ℝ
  | .A => 1 - 3 * b
  | .B => 1 - 3 * a
  | .C => 3 * (a + b) - 1

lemma vertexWeight_nonneg {a b : ℝ} (ha : a ≤ 1 / 3) (hb : b ≤ 1 / 3) (hab : 1 / 3 ≤ a + b)
    (u : Vertex3) : 0 ≤ vertexWeight a b u := by
  cases u <;> simp only [vertexWeight] <;> linarith

lemma vertexWeight_sum_one (a b : ℝ) : ∑ u : Vertex3, vertexWeight a b u = 1 := by
  have : (Finset.univ : Finset Vertex3) = {.A, .B, .C} := rfl
  rw [this]; simp [vertexWeight]; ring

/-- Single-copy Metropolis transition probabilities for positive density `ρ : E → ℝ` and step `v : E`. -/
noncomputable def metroA {E : Type*} [AddGroup E] (ρ : E → ℝ) (v x : E) : ℝ :=
  (1 / 3 : ℝ) * min 1 (ρ (x + v) / ρ x)

noncomputable def metroB {E : Type*} [AddGroup E] (ρ : E → ℝ) (v x : E) : ℝ :=
  (1 / 3 : ℝ) * min 1 (ρ (x - v) / ρ x)

noncomputable def metroProb {E : Type*} [AddGroup E] (ρ : E → ℝ) (v x : E) : Fin 3 → ℝ
  | ⟨0, _⟩ => metroB ρ v x
  | ⟨1, _⟩ => 1 - metroA ρ v x - metroB ρ v x
  | ⟨2, _⟩ => metroA ρ v x

lemma metroA_bounds {E : Type*} [AddGroup E] {ρ : E → ℝ} (hρ : ∀ x, 0 < ρ x) (v x : E) :
    0 ≤ metroA ρ v x ∧ metroA ρ v x ≤ 1 / 3 := by
  unfold metroA
  have hdiv : 0 ≤ ρ (x + v) / ρ x := div_nonneg (hρ _).le (hρ _).le
  exact ⟨mul_nonneg (by norm_num) (le_min zero_le_one hdiv),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (mul_one _)⟩

lemma metroB_bounds {E : Type*} [AddGroup E] {ρ : E → ℝ} (hρ : ∀ x, 0 < ρ x) (v x : E) :
    0 ≤ metroB ρ v x ∧ metroB ρ v x ≤ 1 / 3 := by
  unfold metroB
  have hdiv : 0 ≤ ρ (x - v) / ρ x := div_nonneg (hρ _).le (hρ _).le
  exact ⟨mul_nonneg (by norm_num) (le_min zero_le_one hdiv),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (mul_one _)⟩

lemma metroProb_nonneg {E : Type*} [AddGroup E] {ρ : E → ℝ} (hρ : ∀ x, 0 < ρ x)
    (v x : E) (δ : Fin 3) : 0 ≤ metroProb ρ v x δ := by
  have ha := metroA_bounds hρ v x
  have hb := metroB_bounds hρ v x
  fin_cases δ <;> simp only [metroProb] <;> linarith

lemma metroProb_sum_one {E : Type*} [AddGroup E] (ρ : E → ℝ) (v x : E) :
    ∑ δ : Fin 3, metroProb ρ v x δ = 1 := by
  rw [Fin.sum_univ_three]; simp only [metroProb]; ring

/-- Second-difference criterion (Section 4.1, line 692):
if `ρ(x) = c * exp(-F(x))` with `c > 0` and `F(x + v) + F(x - v) - 2 F(x) ≤ 1/2`,
then `metroA ρ v x + metroB ρ v x ≥ 1/3`. -/
lemma metropolis_sum_ge_one_third {E : Type*} [AddGroup E] {F : E → ℝ} {c : ℝ} (hc : 0 < c)
    {v x : E} (hdiff : F (x + v) + F (x - v) - 2 * F x ≤ 1 / 2) :
    (1 / 3 : ℝ) ≤ metroA (fun y => c * Real.exp (-F y)) v x +
      metroB (fun y => c * Real.exp (-F y)) v x := by
  unfold metroA metroB
  have hrp : c * Real.exp (-F (x + v)) / (c * Real.exp (-F x)) = Real.exp (F x - F (x + v)) := by
    rw [mul_div_mul_left _ _ hc.ne', ← Real.exp_sub]; congr 1; ring
  have hrm : c * Real.exp (-F (x - v)) / (c * Real.exp (-F x)) = Real.exp (F x - F (x - v)) := by
    rw [mul_div_mul_left _ _ hc.ne', ← Real.exp_sub]; congr 1; ring
  rw [hrp, hrm]
  set r₁ := Real.exp (F x - F (x + v))
  set r₂ := Real.exp (F x - F (x - v))
  have hr1_pos : 0 < r₁ := Real.exp_pos _
  have hr2_pos : 0 < r₂ := Real.exp_pos _
  by_cases h1 : 1 ≤ r₁
  · rw [min_eq_left h1]
    have : 0 ≤ min 1 r₂ := le_min zero_le_one hr2_pos.le
    linarith
  · by_cases h2 : 1 ≤ r₂
    · rw [min_eq_left h2]
      have : 0 ≤ min 1 r₁ := le_min zero_le_one hr1_pos.le
      linarith
    · push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le]
      -- `r₁ * r₂ = exp(2 F(x) - F(x+v) - F(x-v)) ≥ exp(-1/2) ≥ 1/4`, so `r₁ + r₂ ≥ 2 √(r₁ r₂) ≥ 1`!
      have hprod : (1 / 4 : ℝ) ≤ r₁ * r₂ := by
        have h1' : r₁ * r₂ = Real.exp (-(F (x + v) + F (x - v) - 2 * F x)) := by
          dsimp only [r₁, r₂]; rw [← Real.exp_add]; congr 1; ring
        rw [h1']
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 4 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have he : Real.exp 1 ≤ 3 := exp_one_lt_three.le
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hinv : (1 / 4 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) hexp_half
        exact hinv.trans (Real.exp_le_exp.mpr (by linarith))
      have hsum : 1 ≤ r₁ + r₂ := by
        nlinarith [sq_nonneg (r₁ - r₂)]
      linarith

/-- Predicate that all three copies satisfy the triangle condition `a + b ≥ 1/3`. -/
def GoodStep3 {E : Type*} [AddGroup E] (ρ : E → ℝ) (v : E) (x : Fin 3 → E) : Prop :=
  ∀ c : Fin 3, (1 / 3 : ℝ) ≤ metroA ρ v (x c) + metroB ρ v (x c)

/-- Coupled 3-copy transition kernel on `s : Fin 3 → Fin 3` (with move vector `c ↦ moveVal (s c)`).
Uses the 6-position table mixture when `GoodStep3 ρ v x` holds, and independent transitions otherwise. -/
noncomputable def stepKernel3 {E : Type*} [AddGroup E] (ρ : E → ℝ) (v : E)
    (x : Fin 3 → E) (s : Fin 3 → Fin 3) : ℝ := by
  classical
  exact if GoodStep3 ρ v x then
    ∑ u : Fin 3 → Vertex3,
      (∏ c : Fin 3, vertexWeight (metroA ρ v (x c)) (metroB ρ v (x c)) (u c)) *
      ((1 / 6 : ℝ) * ∑ k : Fin 6, if (∀ c : Fin 3, couplingTable u k c = moveVal (s c)) then 1 else 0)
  else
    ∏ c : Fin 3, metroProb ρ v (x c) (s c)

lemma stepKernel3_nonneg {E : Type*} [AddGroup E] {ρ : E → ℝ} (hρ : ∀ y, 0 < ρ y)
    (v : E) (x : Fin 3 → E) (s : Fin 3 → Fin 3) : 0 ≤ stepKernel3 ρ v x s := by
  classical
  unfold stepKernel3
  split_ifs with hgood
  · refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun c _ =>
        vertexWeight_nonneg (metroA_bounds hρ v (x c)).2 (metroB_bounds hρ v (x c)).2 (hgood c) (u c)
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)
      split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun c _ => metroProb_nonneg hρ v (x c) (s c)

/-- Helper: for any `u` and `k`, there is a unique `s : Fin 3 → Fin 3` matching `couplingTable u k`. -/
private lemma existsUnique_moveVal_eq (u : Fin 3 → Vertex3) (k : Fin 6) :
    ∃! s : Fin 3 → Fin 3, ∀ c : Fin 3, couplingTable u k c = moveVal (s c) := by
  have hex : ∀ c : Fin 3, ∃ d : Fin 3, couplingTable u k c = moveVal d := fun c => by
    rcases couplingTable_mem u k c with h | h | h
    · exact ⟨0, by simp [moveVal, h]⟩
    · exact ⟨1, by simp [moveVal, h]⟩
    · exact ⟨2, by simp [moveVal, h]⟩
  choose s hs using hex
  refine ⟨s, hs, fun s' hs' => funext fun c => moveVal_injective ((hs' c).symm.trans (hs c))⟩

lemma stepKernel3_sum_one {E : Type*} [AddGroup E] (ρ : E → ℝ) (v : E) (x : Fin 3 → E) :
    ∑ s : Fin 3 → Fin 3, stepKernel3 ρ v x s = 1 := by
  classical
  unfold stepKernel3
  split_ifs with hgood
  · rw [Finset.sum_comm]
    have hinner : ∀ u : Fin 3 → Vertex3,
        ∑ s : Fin 3 → Fin 3,
          (∏ c : Fin 3, vertexWeight (metroA ρ v (x c)) (metroB ρ v (x c)) (u c)) *
            ((1 / 6 : ℝ) * ∑ k : Fin 6, if (∀ c : Fin 3, couplingTable u k c = moveVal (s c)) then 1 else 0) =
          ∏ c : Fin 3, vertexWeight (metroA ρ v (x c)) (metroB ρ v (x c)) (u c) := by
      intro u
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      have hk1 : ∀ k : Fin 6,
          ∑ s : Fin 3 → Fin 3, (if (∀ c : Fin 3, couplingTable u k c = moveVal (s c)) then (1 : ℝ) else 0) = 1 := by
        intro k
        obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_moveVal_eq u k
        rw [Finset.sum_eq_single s₀]
        · rw [ite_eq_left hs₀]
        · intro s _ hne; rw [ite_eq_right (fun h => hne (huniq s h))]
        · intro h; exact (h (Finset.mem_univ s₀)).elim
      simp_rw [hk1]
      simp
    simp_rw [hinner]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => vertexWeight_sum_one _ _
  · rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => metroProb_sum_one ρ v (x c)

/-- Exact marginal preservation: summing `stepKernel3 ρ v x s` over all 3-copy moves with `s c = δ`
recovers the single-copy Metropolis probability `metroProb ρ v (x c) δ`! -/
lemma stepKernel3_marginal {E : Type*} [AddGroup E] (ρ : E → ℝ) (v : E) (x : Fin 3 → E)
    (c : Fin 3) (δ : Fin 3) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ), stepKernel3 ρ v x s =
      metroProb ρ v (x c) δ := by
  classical
  unfold stepKernel3
  split_ifs with hgood
  · rw [Finset.sum_comm]
    have hinner : ∀ u : Fin 3 → Vertex3,
        ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ),
          (∏ i : Fin 3, vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (u i)) *
            ((1 / 6 : ℝ) * ∑ k : Fin 6, if (∀ i : Fin 3, couplingTable u k i = moveVal (s i)) then 1 else 0) =
          (∏ i : Fin 3, vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (u i)) *
            ((Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal δ)).card / 6 : ℝ) := by
      intro u
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hk_eq : ∀ k : Fin 6,
          ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ),
            (if (∀ i : Fin 3, couplingTable u k i = moveVal (s i)) then (1 : ℝ) else 0) =
          if couplingTable u k c = moveVal δ then 1 else 0 := by
        intro k
        obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_moveVal_eq u k
        by_cases hkc : couplingTable u k c = moveVal δ
        · rw [ite_eq_left hkc]
          have hs₀_mem : s₀ ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, moveVal_injective ((hs₀ c).symm.trans hkc)⟩
          rw [Finset.sum_eq_single s₀]
          · rw [ite_eq_left hs₀]
          · intro s _ hne; rw [ite_eq_right (fun h => hne (huniq s h))]
          · intro h; exact (h hs₀_mem).elim
        · rw [ite_eq_right hkc]
          refine Finset.sum_eq_zero fun s hs => ite_eq_right fun h => hkc ?_
          rw [h c, (Finset.mem_filter.mp hs).2]
      simp_rw [hk_eq, Finset.sum_boole]
      ring
    simp_rw [hinner]
    -- Factor out copy `c`'s weight from the product over `u : Fin 3 → Vertex3`!
    let f : Fin 3 → Vertex3 → ℝ := fun i ui =>
      if i = c then
        vertexWeight (metroA ρ v (x c)) (metroB ρ v (x c)) ui *
          (match δ.1, ui with
            | 0, .B => (1 / 3 : ℝ) | 0, .C => 1 / 3 | 0, .A => 0
            | 1, .C => 1 / 3 | 1, _ => 2 / 3
            | _, .A => 1 / 3 | _, .C => 1 / 3 | _, .B => 0)
      else
        vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (ui)
    have hmatch : ∀ u : Fin 3 → Vertex3,
        (∏ i : Fin 3, vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (u i)) *
          ((Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal δ)).card / 6 : ℝ) =
        ∏ i : Fin 3, f i (u i) := by
      intro u
      have hcard : ((Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal δ)).card / 6 : ℝ) =
          (match δ.1, u c with
            | 0, .B => (1 / 3 : ℝ) | 0, .C => 1 / 3 | 0, .A => 0
            | 1, .C => 1 / 3 | 1, _ => 2 / 3
            | _, .A => 1 / 3 | _, .C => 1 / 3 | _, .B => 0) := by
        rcases δ with ⟨δ, hδ⟩
        interval_cases δ
        · have h1 : (Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal ⟨0, hδ⟩)).card =
              if u c = .B ∨ u c = .C then 2 else 0 := by
            convert couplingTable_marginal_neg u c; rfl
          rw [h1]; cases u c <;> norm_num
        · have h1 : (Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal ⟨1, hδ⟩)).card =
              if u c = .C then 2 else 4 := by
            convert couplingTable_marginal_zero u c; rfl
          rw [h1]; cases u c <;> norm_num
        · have h1 : (Finset.univ.filter (fun k : Fin 6 => couplingTable u k c = moveVal ⟨2, hδ⟩)).card =
              if u c = .A ∨ u c = .C then 2 else 0 := by
            convert couplingTable_marginal_pos u c; rfl
          rw [h1]; cases u c <;> norm_num
      rw [hcard]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (u i)) (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ (fun i => f i (u i)) (Finset.mem_univ c)]
      have hrest : ∏ i ∈ Finset.univ.erase c, f i (u i) =
          ∏ i ∈ Finset.univ.erase c, vertexWeight (metroA ρ v (x i)) (metroB ρ v (x i)) (u i) :=
        Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp only [f, ↓reduceIte]; ring
    simp_rw [hmatch]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have hothers : ∏ i ∈ Finset.univ.erase c, ∑ ui : Vertex3, f i ui = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [f, ite_eq_right (Finset.mem_erase.mp hi).1]
        exact vertexWeight_sum_one _ _
    rw [hothers, mul_one]
    have huniv : (Finset.univ : Finset Vertex3) = {.A, .B, .C} := rfl
    rw [huniv]
    fin_cases δ <;> simp [f, vertexWeight, metroProb] <;> ring
  · -- Independent transitions case: product factors over `i ≠ c` and `i = c`!
    let g : Fin 3 → Fin 3 → ℝ := fun i di =>
      if i = c then (if di = δ then metroProb ρ v (x c) δ else 0)
      else metroProb ρ v (x i) di
    have hrew : ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ),
          ∏ i : Fin 3, metroProb ρ v (x i) (s i) =
        ∑ s : Fin 3 → Fin 3, ∏ i : Fin 3, g i (s i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsc : s c = δ
      · rw [ite_eq_left hsc]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hic : i = c
        · subst hic; simp [g, hsc]
        · simp [g, hic]
      · rw [ite_eq_right hsc]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [g, hsc])
    rw [hrew, ← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have hothers : ∏ i ∈ Finset.univ.erase c, ∑ di : Fin 3, g i di = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [g, ite_eq_right (Finset.mem_erase.mp hi).1]
        exact metroProb_sum_one ρ v (x i)
    rw [hothers, mul_one]
    simp [g]

/-- When `GoodStep3 ρ v x` holds and `stepKernel3 ρ v x s > 0`, the three copy moves sum to `± 1`! -/
lemma stepKernel3_sign_sum {E : Type*} [AddGroup E] {ρ : E → ℝ} (_hρ : ∀ y, 0 < ρ y)
    {v : E} {x : Fin 3 → E} (hgood : GoodStep3 ρ v x) {s : Fin 3 → Fin 3}
    (hpos : 0 < stepKernel3 ρ v x s) :
    moveVal (s 0) + moveVal (s 1) + moveVal (s 2) = 1 ∨
    moveVal (s 0) + moveVal (s 1) + moveVal (s 2) = -1 := by
  classical
  unfold stepKernel3 at hpos
  rw [ite_eq_left hgood] at hpos
  have hex : ∃ u : Fin 3 → Vertex3, ∃ k : Fin 6, ∀ c : Fin 3, couplingTable u k c = moveVal (s c) := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ u : Fin 3 → Vertex3,
        (∏ c : Fin 3, vertexWeight (metroA ρ v (x c)) (metroB ρ v (x c)) (u c)) *
        ((1 / 6 : ℝ) * ∑ k : Fin 6, if (∀ c : Fin 3, couplingTable u k c = moveVal (s c)) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hk0 : ∑ k : Fin 6, (if (∀ c : Fin 3, couplingTable u k c = moveVal (s c)) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (fun h => by obtain ⟨c, hc⟩ := hnone u k; exact hc (h c))
      rw [hk0, mul_zero, mul_zero]
    linarith
  obtain ⟨u, k, huk⟩ := hex
  rw [← huk 0, ← huk 1, ← huk 2]
  exact couplingTable_sum_sign u k

/-- Detailed balance for a single-copy Metropolis step on `Fin m → ℝ` (Lebesgue measure):
for any positive integrable density `ρ`, step `v`, and bounded measurable `φ : (Fin m → ℝ) → ℝ`,
`∑ δ, ∫ y, ρ y * metroProb ρ v y δ * φ (y + (moveVal δ : ℝ) • v) = ∫ y, ρ y * φ y`. -/
lemma metropolis_step_stationary {m : ℕ} {ρ : (Fin m → ℝ) → ℝ}
    (hρ_pos : ∀ y, 0 < ρ y) (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ)
    (v : Fin m → ℝ) {φ : (Fin m → ℝ) → ℝ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : ∃ M : ℝ, ∀ y, |φ y| ≤ M) :
    ∑ δ : Fin 3, ∫ y : Fin m → ℝ, ρ y * metroProb ρ v y δ * φ (y + (moveVal δ : ℝ) • v) =
      ∫ y : Fin m → ℝ, ρ y * φ y := by
  obtain ⟨M, hM⟩ := hφ_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0)
  have hρ_ae : AEStronglyMeasurable ρ volume := hρ_int.aestronglyMeasurable
  have hmeas_A : AEStronglyMeasurable (metroA ρ v) volume :=
    (measurable_const.mul (measurable_const.min
      ((hρ_meas.comp (measurable_id.add measurable_const)).div hρ_meas))).aestronglyMeasurable
  have hmeas_B : AEStronglyMeasurable (metroB ρ v) volume :=
    (measurable_const.mul (measurable_const.min
      ((hρ_meas.comp (measurable_id.sub measurable_const)).div hρ_meas))).aestronglyMeasurable
  have hint_prod : ∀ {f g : (Fin m → ℝ) → ℝ},
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      (∀ y, |f y| ≤ 1) → (∀ y, |g y| ≤ M) → Integrable (fun y => ρ y * f y * g y) := by
    intro f g hf hg hf1 hgM
    refine Integrable.mono' (hρ_int.const_mul M) ((hρ_ae.mul hf).mul hg) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hρ_pos y)]
    have hρy : 0 ≤ ρ y := (hρ_pos y).le
    calc ρ y * |f y| * |g y| ≤ ρ y * 1 * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf1 y) hρy) (hgM y) (abs_nonneg _) (mul_nonneg hρy zero_le_one)
      _ = M * ρ y := by ring
  have hflow_pos : ∀ y, ρ y * metroA ρ v y = (1 / 3 : ℝ) * min (ρ y) (ρ (y + v)) := fun y => by
    unfold metroA
    have h1 : ρ y * min 1 (ρ (y + v) / ρ y) = min (ρ y) (ρ (y + v)) := by
      rw [mul_min_of_nonneg _ _ (hρ_pos y).le, mul_one, mul_div_cancel₀ _ (hρ_pos y).ne']
    linarith
  have hflow_neg : ∀ y, ρ y * metroB ρ v y = (1 / 3 : ℝ) * min (ρ y) (ρ (y - v)) := fun y => by
    unfold metroB
    have h1 : ρ y * min 1 (ρ (y - v) / ρ y) = min (ρ y) (ρ (y - v)) := by
      rw [mul_min_of_nonneg _ _ (hρ_pos y).le, mul_one, mul_div_cancel₀ _ (hρ_pos y).ne']
    linarith
  -- Change of variables `y ↦ y + v` equates the `+v` influx with the `-v` outflux!
  have hplus : ∫ y : Fin m → ℝ, ρ y * metroA ρ v y * φ (y + v) =
      ∫ y : Fin m → ℝ, ρ y * metroB ρ v y * φ y := by
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun z : Fin m → ℝ => ρ (z - v) * metroA ρ v (z - v) * φ z) v
    have hL : (fun z : Fin m → ℝ => ρ (z + v - v) * metroA ρ v (z + v - v) * φ (z + v)) =
        fun y : Fin m → ℝ => ρ y * metroA ρ v y * φ (y + v) := by
      funext y; simp
    rw [hL] at hshift
    rw [hshift]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hflow_pos (z - v), hflow_neg z, sub_add_cancel, min_comm]
  -- Change of variables `y ↦ y - v` equates the `-v` influx with the `+v` outflux!
  have hminus : ∫ y : Fin m → ℝ, ρ y * metroB ρ v y * φ (y - v) =
      ∫ y : Fin m → ℝ, ρ y * metroA ρ v y * φ y := by
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun z : Fin m → ℝ => ρ (z + v) * metroB ρ v (z + v) * φ z) v
    have hL : (fun z : Fin m → ℝ => ρ (z - v + v) * metroB ρ v (z - v + v) * φ (z - v)) =
        fun y : Fin m → ℝ => ρ y * metroB ρ v y * φ (y - v) := by
      funext y; simp
    rw [hL] at hshift
    rw [hshift]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hflow_neg (z + v), hflow_pos z, add_sub_cancel_right, min_comm]
  rw [Fin.sum_univ_three]
  simp only [metroProb, moveVal, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_smul, one_smul,
    zero_smul, add_zero, ← sub_eq_add_neg]
  rw [hminus, hplus]
  have hintA : Integrable (fun y => ρ y * metroA ρ v y * φ y) :=
    hint_prod hmeas_A hφ_meas
      (fun y => by rw [abs_of_nonneg (metroA_bounds hρ_pos v y).1]; linarith [(metroA_bounds hρ_pos v y).2]) hM
  have hintB : Integrable (fun y => ρ y * metroB ρ v y * φ y) :=
    hint_prod hmeas_B hφ_meas
      (fun y => by rw [abs_of_nonneg (metroB_bounds hρ_pos v y).1]; linarith [(metroB_bounds hρ_pos v y).2]) hM
  have hintS : Integrable (fun y => ρ y * (1 - metroA ρ v y - metroB ρ v y) * φ y) :=
    hint_prod ((aestronglyMeasurable_const.sub hmeas_A).sub hmeas_B) hφ_meas
      (fun y => by
        have ha := metroA_bounds hρ_pos v y; have hb := metroB_bounds hρ_pos v y
        rw [abs_of_nonneg (by linarith)]; linarith) hM
  have hsum1 : (∫ y, ρ y * metroA ρ v y * φ y) + (∫ y, ρ y * (1 - metroA ρ v y - metroB ρ v y) * φ y) =
      ∫ y, (ρ y * metroA ρ v y * φ y + ρ y * (1 - metroA ρ v y - metroB ρ v y) * φ y) :=
    (integral_add hintA hintS).symm
  have hsum2 : (∫ y, (ρ y * metroA ρ v y * φ y + ρ y * (1 - metroA ρ v y - metroB ρ v y) * φ y)) +
      (∫ y, ρ y * metroB ρ v y * φ y) =
      ∫ y, ((ρ y * metroA ρ v y * φ y + ρ y * (1 - metroA ρ v y - metroB ρ v y) * φ y) +
        ρ y * metroB ρ v y * φ y) :=
    (integral_add (hintA.add hintS) hintB).symm
  rw [hsum1, hsum2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

/-- Trajectory of the 3-copy walk starting at `x₀ : Fin 3 → (Fin m → ℝ)` with move sequence
`s : Fin N → Fin 3 → Fin 3` along step vectors `v : Fin N → (Fin m → ℝ)`. -/
def walk3State {m N : ℕ} (v : Fin N → (Fin m → ℝ)) (x₀ : Fin 3 → (Fin m → ℝ))
    (s : Fin N → Fin 3 → Fin 3) : Fin (N + 1) → Fin 3 → (Fin m → ℝ)
  | ⟨0, _⟩, c => x₀ c
  | ⟨t + 1, ht⟩, c =>
      walk3State v x₀ s ⟨t, Nat.lt_of_succ_lt ht⟩ c +
        (moveVal (s ⟨t, Nat.lt_of_succ_lt_succ ht⟩ c) : ℝ) • v ⟨t, Nat.lt_of_succ_lt_succ ht⟩

lemma walk3State_zero {m N : ℕ} (v : Fin N → (Fin m → ℝ)) (x₀ : Fin 3 → (Fin m → ℝ))
    (s : Fin N → Fin 3 → Fin 3) (c : Fin 3) : walk3State v x₀ s 0 c = x₀ c := by
  have h0 : (0 : Fin (N + 1)) = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext rfl
  rw [h0, walk3State]

lemma walk3State_succ {m N : ℕ} (v : Fin N → (Fin m → ℝ)) (x₀ : Fin 3 → (Fin m → ℝ))
    (s : Fin N → Fin 3 → Fin 3) (t : Fin N) (c : Fin 3) :
    walk3State v x₀ s t.succ c = walk3State v x₀ s t.castSucc c + (moveVal (s t c) : ℝ) • v t := by
  rcases t with ⟨t, ht⟩
  simp [walk3State, Fin.succ, Fin.castSucc]

lemma walk3State_eq_add_disp {m N : ℕ} (v : Fin N → (Fin m → ℝ)) (x₀ : Fin 3 → (Fin m → ℝ))
    (s : Fin N → Fin 3 → Fin 3) (k : Fin (N + 1)) (c : Fin 3) :
    walk3State v x₀ s k c =
      x₀ c + ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k.1), (moveVal (s t c) : ℝ) • v t := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    change walk3State v x₀ s 0 c = _
    rw [walk3State_zero]; simp
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_lt_succ hk
    have hstep := walk3State_succ v x₀ s ⟨k, hk'⟩ c
    have hflt : Finset.univ.filter (fun t : Fin N => t.1 < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter (fun t : Fin N => t.1 < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk'⟩ : Fin N) ∉ Finset.univ.filter (fun t : Fin N => t.1 < k) := by simp
    change walk3State v x₀ s (Fin.succ ⟨k, hk'⟩) c = _
    rw [hstep, hflt, Finset.sum_insert hnot]
    have hih := ih (Nat.lt_of_succ_lt hk)
    change walk3State v x₀ s (Fin.castSucc ⟨k, hk'⟩) c = _ at hih
    rw [hih]; abel

/-- Joint transition weight for the first `k` steps of the 3-copy walk. -/
noncomputable def walk3PrefixWeight {m N : ℕ} (ρ : (Fin m → ℝ) → ℝ) (v : Fin N → (Fin m → ℝ))
    (x₀ : Fin 3 → (Fin m → ℝ)) (s : Fin N → Fin 3 → Fin 3) (k : ℕ) : ℝ :=
  (∏ c : Fin 3, ρ (x₀ c)) *
    ∏ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k),
      stepKernel3 ρ (v t) (walk3State v x₀ s t.castSucc) (s t)

/-- Marginal stationarity of the 3-copy coupled Metropolis chain (Giry-free!):
for every time `k : Fin (N + 1)`, every copy `c : Fin 3`, and every bounded measurable
`φ : (Fin m → ℝ) → ℝ`, the weighted integral of `φ(walk3State v x₀ s k c)` equals `Z^2 * ∫ ρ * φ`! -/
theorem walk3_marginal_stationary {m N : ℕ} {ρ : (Fin m → ℝ) → ℝ}
    (hρ_pos : ∀ y, 0 < ρ y) (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ)
    (v : Fin N → (Fin m → ℝ)) :
    let Z : ℝ := ∫ y : Fin m → ℝ, ρ y
    ∀ (k : Fin (N + 1)) (c : Fin 3) (φ : (Fin m → ℝ) → ℝ),
      Measurable φ → (∃ M : ℝ, ∀ y, |φ y| ≤ M) →
      ∑ s : Fin N → Fin 3 → Fin 3,
        ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N * φ (walk3State v x₀ s k c) =
      Z ^ 2 * ∫ y : Fin m → ℝ, ρ y * φ y := by
  intro Z
  -- Measurability helpers for `metroA`, `metroB`, `metroProb`, `stepKernel3`, and `walk3PrefixWeight`!
  have hmeas_A : ∀ w : Fin m → ℝ, Measurable (metroA ρ w) := fun w => by
    unfold metroA
    exact measurable_const.mul (measurable_const.min ((hρ_meas.comp (measurable_id.add measurable_const)).div hρ_meas))
  have hmeas_B : ∀ w : Fin m → ℝ, Measurable (metroB ρ w) := fun w => by
    unfold metroB
    exact measurable_const.mul (measurable_const.min ((hρ_meas.comp (measurable_id.sub measurable_const)).div hρ_meas))
  have hmeas_mp : ∀ (w : Fin m → ℝ) (δ : Fin 3), Measurable (fun y => metroProb ρ w y δ) := fun w δ => by
    fin_cases δ
    · exact hmeas_B w
    · exact (measurable_const.sub (hmeas_A w)).sub (hmeas_B w)
    · exact hmeas_A w
  have hmeas_sk : ∀ (w : Fin m → ℝ) (s : Fin 3 → Fin 3), Measurable (fun x : Fin 3 → Fin m → ℝ => stepKernel3 ρ w x s) := by
    intro w s
    classical
    unfold stepKernel3 GoodStep3
    have hset : MeasurableSet {x : Fin 3 → Fin m → ℝ | ∀ c : Fin 3, (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} := by
      have : {x : Fin 3 → Fin m → ℝ | ∀ c : Fin 3, (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} =
          ⋂ c : Fin 3, {x | (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} := by ext x; simp
      rw [this]
      refine MeasurableSet.iInter fun c => measurableSet_le measurable_const ?_
      exact ((hmeas_A w).comp (measurable_pi_apply c)).add ((hmeas_B w).comp (measurable_pi_apply c))
    refine Measurable.ite hset ?_ ?_
    · refine Finset.measurable_sum _ fun u _ => Measurable.mul ?_ measurable_const
      refine Finset.measurable_prod _ fun c _ => ?_
      have hAc : Measurable (fun x : Fin 3 → Fin m → ℝ => metroA ρ w (x c)) := (hmeas_A w).comp (measurable_pi_apply c)
      have hBc : Measurable (fun x : Fin 3 → Fin m → ℝ => metroB ρ w (x c)) := (hmeas_B w).comp (measurable_pi_apply c)
      cases u c <;> simp only [vertexWeight]
      · exact measurable_const.sub (measurable_const.mul hBc)
      · exact measurable_const.sub (measurable_const.mul hAc)
      · exact (measurable_const.mul (hAc.add hBc)).sub measurable_const
    · exact Finset.measurable_prod _ fun c _ => (hmeas_mp w (s c)).comp (measurable_pi_apply c)
  have hmeas_state : ∀ {n : ℕ} (vn : Fin n → Fin m → ℝ) (sn : Fin n → Fin 3 → Fin 3) (j : Fin (n + 1)),
      Measurable (fun x₀ : Fin 3 → Fin m → ℝ => walk3State vn x₀ sn j) := by
    intro n vn sn j
    rw [measurable_pi_iff]
    intro c
    have heq : (fun x₀ : Fin 3 → Fin m → ℝ => walk3State vn x₀ sn j c) =
        fun x₀ => x₀ c + ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < j.1), (moveVal (sn t c) : ℝ) • vn t :=
      funext fun x₀ => walk3State_eq_add_disp vn x₀ sn j c
    rw [heq]
    exact (measurable_pi_apply c).add measurable_const
  have hmeas_w : ∀ {n : ℕ} (vn : Fin n → Fin m → ℝ) (sn : Fin n → Fin 3 → Fin 3),
      Measurable (fun x₀ : Fin 3 → Fin m → ℝ => walk3PrefixWeight ρ vn x₀ sn n) := by
    intro n vn sn
    unfold walk3PrefixWeight
    refine (Finset.measurable_prod _ fun c _ => hρ_meas.comp (measurable_pi_apply c)).mul ?_
    exact Finset.measurable_prod _ fun t _ => (hmeas_sk (vn t) (sn t)).comp (hmeas_state vn sn t.castSucc)
  have hw_le_prod : ∀ {n : ℕ} (vn : Fin n → Fin m → ℝ) (x₀ : Fin 3 → Fin m → ℝ)
      (sn : Fin n → Fin 3 → Fin 3),
      0 ≤ walk3PrefixWeight ρ vn x₀ sn n ∧ walk3PrefixWeight ρ vn x₀ sn n ≤ ∏ c : Fin 3, ρ (x₀ c) := by
    intro n vn x₀ sn
    unfold walk3PrefixWeight
    have hprod_nn : 0 ≤ ∏ c : Fin 3, ρ (x₀ c) := Finset.prod_nonneg fun c _ => (hρ_pos _).le
    have hk_le1 : ∀ t : Fin n, stepKernel3 ρ (vn t) (walk3State vn x₀ sn t.castSucc) (sn t) ≤ 1 := fun t => by
      have hsum := stepKernel3_sum_one ρ (vn t) (walk3State vn x₀ sn t.castSucc)
      have hle := Finset.single_le_sum
        (f := fun s' => stepKernel3 ρ (vn t) (walk3State vn x₀ sn t.castSucc) s')
        (fun s' _ => stepKernel3_nonneg hρ_pos (vn t) _ s') (Finset.mem_univ (sn t))
      linarith
    have hsk_nn : 0 ≤ ∏ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < n),
        stepKernel3 ρ (vn t) (walk3State vn x₀ sn t.castSucc) (sn t) :=
      Finset.prod_nonneg fun t _ => stepKernel3_nonneg hρ_pos (vn t) _ _
    have hsk_le1 : ∏ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < n),
        stepKernel3 ρ (vn t) (walk3State vn x₀ sn t.castSucc) (sn t) ≤ 1 :=
      finset_prod_le_one
        (fun t _ => stepKernel3_nonneg hρ_pos (vn t) (walk3State vn x₀ sn t.castSucc) (sn t))
        (fun t _ => hk_le1 t)
    exact ⟨mul_nonneg hprod_nn hsk_nn, (mul_le_mul_of_nonneg_left hsk_le1 hprod_nn).trans_eq (mul_one _)⟩
  have hprod_int : Integrable (fun x₀ : Fin 3 → (Fin m → ℝ) => ∏ i : Fin 3, ρ (x₀ i)) :=
    integrable_fin_prod (f := fun _ => ρ) fun _ => hρ_int
  -- Induction on `N`!
  induction N with
  | zero =>
    intro k c φ hφ_meas _
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    have huniq : ∀ s : Fin 0 → Fin 3 → Fin 3, s = Fin.elim0 := fun s => funext fun t => t.elim0
    rw [Finset.sum_eq_single Fin.elim0 (fun s _ hne => (hne (huniq s)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hweight : ∀ x₀ : Fin 3 → (Fin m → ℝ),
        walk3PrefixWeight ρ v x₀ Fin.elim0 0 * φ (walk3State v x₀ Fin.elim0 0 c) =
        ∏ i : Fin 3, (if i = c then ρ (x₀ i) * φ (x₀ i) else ρ (x₀ i)) := by
      intro x₀
      unfold walk3PrefixWeight
      have hflt0 : Finset.univ.filter (fun t : Fin 0 => t.1 < 0) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun t _ => t.elim0
      rw [hflt0, Finset.prod_empty, mul_one, walk3State_zero]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ρ (x₀ i)) (Finset.mem_univ c),
          ← Finset.mul_prod_erase Finset.univ (fun i => if i = c then ρ (x₀ i) * φ (x₀ i) else ρ (x₀ i)) (Finset.mem_univ c)]
      have hrest : ∏ i ∈ Finset.univ.erase c, (if i = c then ρ (x₀ i) * φ (x₀ i) else ρ (x₀ i)) =
          ∏ i ∈ Finset.univ.erase c, ρ (x₀ i) :=
        Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      rw [hrest, ite_eq_left rfl]; ring
    simp_rw [hweight]
    rw [integral_fin_prod (f := fun i y => if i = c then ρ y * φ y else ρ y)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have hrest : ∏ i ∈ Finset.univ.erase c, ∫ x : Fin m → ℝ, (if i = c then ρ x * φ x else ρ x) = Z ^ 2 := by
      have h1 : ∏ i ∈ Finset.univ.erase c, ∫ x : Fin m → ℝ, (if i = c then ρ x * φ x else ρ x) =
          ∏ _i ∈ Finset.univ.erase c, Z :=
        Finset.prod_congr rfl fun i hi => by simp [ite_eq_right (Finset.mem_erase.mp hi).1, Z]
      rw [h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    rw [hrest]; simp only [↓reduceIte, mul_comm]
  | succ N ih =>
    intro k c φ hφ_meas hφ_bdd
    obtain ⟨M, hM⟩ := hφ_bdd
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    let vInit : Fin N → (Fin m → ℝ) := fun t => v t.castSucc
    let vLast : Fin m → ℝ := v (Fin.last N)
    let eS : (Fin (N + 1) → Fin 3 → Fin 3) ≃ (Fin N → Fin 3 → Fin 3) × (Fin 3 → Fin 3) :=
      { toFun := fun s => (fun t => s t.castSucc, s (Fin.last N))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun s => by ext t c; refine Fin.lastCases ?_ (fun i => ?_) t <;> simp
        right_inv := fun ⟨a, b⟩ => by ext <;> simp }
    have hstate_init : ∀ (sInit : Fin N → Fin 3 → Fin 3) (sLast : Fin 3 → Fin 3) (x₀ : Fin 3 → (Fin m → ℝ))
        (j : Fin (N + 1)) (i : Fin 3),
        walk3State v x₀ (Fin.snoc sInit sLast) j.castSucc i = walk3State vInit x₀ sInit j i := by
      intro sInit sLast x₀ j i
      rcases j with ⟨j, hj⟩
      induction j with
      | zero =>
        change walk3State v x₀ (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast) 0 i =
          walk3State vInit x₀ sInit 0 i
        rw [walk3State_zero, walk3State_zero]
      | succ j ihj =>
        have hj' : j < N := Nat.lt_of_succ_lt_succ hj
        change walk3State v x₀ (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast) (Fin.succ ⟨j, by omega⟩) i =
          walk3State vInit x₀ sInit (Fin.succ ⟨j, hj'⟩) i
        rw [walk3State_succ, walk3State_succ]
        have hsnoc : Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast (Fin.castSucc ⟨j, hj'⟩) = sInit ⟨j, hj'⟩ :=
          Fin.snoc_castSucc (α := fun _ => Fin 3 → Fin 3) sLast sInit ⟨j, hj'⟩
        have hprev := ihj (Nat.lt_of_succ_lt hj)
        have hcast : (⟨j, by omega⟩ : Fin (N + 1)) = (⟨j, hj'⟩ : Fin N).castSucc := rfl
        have hstep_eq : (moveVal (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast ⟨j, by omega⟩ i) : ℝ) • v ⟨j, by omega⟩ =
            (moveVal (sInit ⟨j, hj'⟩ i) : ℝ) • vInit ⟨j, hj'⟩ := by
          rw [hcast, hsnoc]
        exact congrArg₂ (· + ·) hprev hstep_eq
    have hweight_split : ∀ (sInit : Fin N → Fin 3 → Fin 3) (sLast : Fin 3 → Fin 3) (x₀ : Fin 3 → (Fin m → ℝ)),
        walk3PrefixWeight ρ v x₀ (Fin.snoc sInit sLast) (N + 1) =
          walk3PrefixWeight ρ vInit x₀ sInit N *
            stepKernel3 ρ vLast (walk3State vInit x₀ sInit (Fin.last N)) sLast := by
      intro sInit sLast x₀
      unfold walk3PrefixWeight
      have hflt1 : Finset.univ.filter (fun t : Fin (N + 1) => t.1 < N + 1) = Finset.univ :=
        Finset.filter_true_of_mem fun t _ => t.2
      have hflt2 : Finset.univ.filter (fun t : Fin N => t.1 < N) = Finset.univ :=
        Finset.filter_true_of_mem fun t _ => t.2
      rw [hflt1, hflt2]
      let Fstep : Fin (N + 1) → ℝ := fun t =>
        stepKernel3 ρ (v t) (walk3State v x₀ (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast) t.castSucc)
          (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast t)
      have hprod_split : ∏ t : Fin (N + 1), Fstep t = (∏ t : Fin N, Fstep t.castSucc) * Fstep (Fin.last N) :=
        Fin.prod_univ_castSucc Fstep
      change (∏ c : Fin 3, ρ (x₀ c)) * (∏ t : Fin (N + 1), Fstep t) = _
      rw [hprod_split, ← mul_assoc]
      have hprod_eq : ∏ t : Fin N, Fstep t.castSucc =
          ∏ t : Fin N, stepKernel3 ρ (vInit t) (walk3State vInit x₀ sInit t.castSucc) (sInit t) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        dsimp only [Fstep]
        have hst : walk3State v x₀ (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast) t.castSucc.castSucc =
            walk3State vInit x₀ sInit t.castSucc :=
          funext fun i => hstate_init sInit sLast x₀ t.castSucc i
        rw [hst, Fin.snoc_castSucc]
      have hlast_eq : Fstep (Fin.last N) =
          stepKernel3 ρ vLast (walk3State vInit x₀ sInit (Fin.last N)) sLast := by
        dsimp only [Fstep]
        have hlast_st : walk3State v x₀ (Fin.snoc (α := fun _ => Fin 3 → Fin 3) sInit sLast) (Fin.last N).castSucc =
            walk3State vInit x₀ sInit (Fin.last N) :=
          funext fun i => hstate_init sInit sLast x₀ (Fin.last N) i
        rw [hlast_st, Fin.snoc_last]
      rw [hprod_eq, hlast_eq]
    have hint_full : ∀ (k' : Fin (N + 2)) (s : Fin (N + 1) → Fin 3 → Fin 3),
        Integrable (fun x₀ : Fin 3 → (Fin m → ℝ) =>
          walk3PrefixWeight ρ v x₀ s (N + 1) * φ (walk3State v x₀ s k' c)) := by
      intro k' s
      refine Integrable.mono' (hprod_int.const_mul M) ?_ ?_
      · exact ((hmeas_w v s).mul (hφ_meas.comp ((measurable_pi_apply c).comp (hmeas_state v s k')))).aestronglyMeasurable
      · filter_upwards with x₀
        have hw := hw_le_prod v x₀ s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
        calc walk3PrefixWeight ρ v x₀ s (N + 1) * |φ (walk3State v x₀ s k' c)|
            ≤ (∏ i : Fin 3, ρ (x₀ i)) * M :=
              mul_le_mul hw.2 (hM _) (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hρ_pos _).le)
          _ = M * ∏ i : Fin 3, ρ (x₀ i) := mul_comm _ _
    -- Reindex the sum over `s` via `eS.symm` into `∑ sInit, ∑ sLast`!
    let Gterm : (Fin (N + 1) → Fin 3 → Fin 3) → ℝ := fun s =>
      ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s (N + 1) * φ (walk3State v x₀ s k c)
    have hsum_split : ∑ s : Fin (N + 1) → Fin 3 → Fin 3, Gterm s =
        ∑ sInit : Fin N → Fin 3 → Fin 3, ∑ sLast : Fin 3 → Fin 3, Gterm (Fin.snoc sInit sLast) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eS.symm (fun p => Gterm (eS.symm p)) Gterm fun _ => rfl).symm
    change ∑ s : Fin (N + 1) → Fin 3 → Fin 3, Gterm s = _
    rw [hsum_split]
    dsimp only [Gterm]
    -- Split `k : Fin (N + 2)` into `k = Fin.last (N + 1)` vs `k = j.castSucc`!
    refine Fin.lastCases ?_ (fun j => ?_) k
    · -- Case `k = Fin.last (N + 1)`: marginalize `sLast` by `δ = sLast c`, use `ih`, then detailed balance!
      have hstep_inner : ∀ sInit : Fin N → Fin 3 → Fin 3,
          ∑ sLast : Fin 3 → Fin 3,
            ∫ x₀ : Fin 3 → (Fin m → ℝ),
              walk3PrefixWeight ρ v x₀ (Fin.snoc sInit sLast) (N + 1) *
                φ (walk3State v x₀ (Fin.snoc sInit sLast) (Fin.last (N + 1)) c) =
          ∑ δ : Fin 3, ∫ x₀ : Fin 3 → (Fin m → ℝ),
            walk3PrefixWeight ρ vInit x₀ sInit N *
              (metroProb ρ vLast (walk3State vInit x₀ sInit (Fin.last N) c) δ *
                φ (walk3State vInit x₀ sInit (Fin.last N) c + (moveVal δ : ℝ) • vLast)) := by
        intro sInit
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun sLast : Fin 3 → Fin 3 => sLast c)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [← integral_finsetSum _ fun sLast _ => hint_full (Fin.last (N + 1)) (Fin.snoc sInit sLast)]
        refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
        have hterm : ∀ sLast ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 => s c = δ),
            walk3PrefixWeight ρ v x₀ (Fin.snoc sInit sLast) (N + 1) *
              φ (walk3State v x₀ (Fin.snoc sInit sLast) (Fin.last (N + 1)) c) =
            stepKernel3 ρ vLast (walk3State vInit x₀ sInit (Fin.last N)) sLast *
              (walk3PrefixWeight ρ vInit x₀ sInit N *
                φ (walk3State vInit x₀ sInit (Fin.last N) c + (moveVal δ : ℝ) • vLast)) := by
          intro sLast hsLast
          have hsc : sLast c = δ := (Finset.mem_filter.mp hsLast).2
          rw [hweight_split sInit sLast x₀]
          have hst_last : walk3State v x₀ (Fin.snoc sInit sLast) (Fin.last (N + 1)) c =
              walk3State vInit x₀ sInit (Fin.last N) c + (moveVal δ : ℝ) • vLast := by
            change walk3State v x₀ (Fin.snoc sInit sLast) (Fin.last N).succ c = _
            rw [walk3State_succ, hstate_init sInit sLast x₀ (Fin.last N) c, Fin.snoc_last, hsc]
          rw [hst_last]; ring
        dsimp only
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, stepKernel3_marginal]; ring
      simp_rw [hstep_inner]
      rw [Finset.sum_comm]
      have hih_δ : ∀ δ : Fin 3,
          ∑ sInit : Fin N → Fin 3 → Fin 3,
            ∫ x₀ : Fin 3 → (Fin m → ℝ),
              walk3PrefixWeight ρ vInit x₀ sInit N *
                (metroProb ρ vLast (walk3State vInit x₀ sInit (Fin.last N) c) δ *
                  φ (walk3State vInit x₀ sInit (Fin.last N) c + (moveVal δ : ℝ) • vLast)) =
          Z ^ 2 * ∫ y : Fin m → ℝ, ρ y * (metroProb ρ vLast y δ * φ (y + (moveVal δ : ℝ) • vLast)) := by
        intro δ
        let ψ : (Fin m → ℝ) → ℝ := fun y => metroProb ρ vLast y δ * φ (y + (moveVal δ : ℝ) • vLast)
        have hψ_meas : Measurable ψ :=
          (hmeas_mp vLast δ).mul (hφ_meas.comp (measurable_id.add measurable_const))
        have hψ_bdd : ∃ M' : ℝ, ∀ y, |ψ y| ≤ M' := ⟨M, fun y => by
          dsimp only [ψ]; rw [abs_mul, abs_of_nonneg (metroProb_nonneg hρ_pos vLast y δ)]
          have hle1 : metroProb ρ vLast y δ ≤ 1 := by
            have := metroProb_sum_one ρ vLast y
            have hle := Finset.single_le_sum (fun d _ => metroProb_nonneg hρ_pos vLast y d) (Finset.mem_univ δ)
            linarith
          calc metroProb ρ vLast y δ * |φ (y + (moveVal δ : ℝ) • vLast)|
              ≤ 1 * M := mul_le_mul hle1 (hM _) (abs_nonneg _) zero_le_one
            _ = M := one_mul _⟩
        exact ih vInit (Fin.last N) c ψ hψ_meas hψ_bdd
      simp_rw [hih_δ, ← Finset.mul_sum]
      congr 1
      have hrew : ∀ δ : Fin 3,
          ∫ y : Fin m → ℝ, ρ y * (metroProb ρ vLast y δ * φ (y + (moveVal δ : ℝ) • vLast)) =
          ∫ y : Fin m → ℝ, ρ y * metroProb ρ vLast y δ * φ (y + (moveVal δ : ℝ) • vLast) :=
        fun δ => integral_congr_ae (Eventually.of_forall fun y => by ring)
      simp_rw [hrew]
      exact metropolis_step_stationary hρ_pos hρ_meas hρ_int vLast hφ_meas.aestronglyMeasurable ⟨M, hM⟩
    · -- Case `k = j.castSucc`: `sLast` sums directly to `1`!
      have hstep_inner : ∀ sInit : Fin N → Fin 3 → Fin 3,
          ∑ sLast : Fin 3 → Fin 3,
            ∫ x₀ : Fin 3 → (Fin m → ℝ),
              walk3PrefixWeight ρ v x₀ (Fin.snoc sInit sLast) (N + 1) *
                φ (walk3State v x₀ (Fin.snoc sInit sLast) j.castSucc c) =
          ∫ x₀ : Fin 3 → (Fin m → ℝ),
            walk3PrefixWeight ρ vInit x₀ sInit N * φ (walk3State vInit x₀ sInit j c) := by
        intro sInit
        rw [← integral_finsetSum _ fun sLast _ => hint_full j.castSucc (Fin.snoc sInit sLast)]
        refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
        have hterm : ∀ sLast : Fin 3 → Fin 3,
            walk3PrefixWeight ρ v x₀ (Fin.snoc sInit sLast) (N + 1) *
              φ (walk3State v x₀ (Fin.snoc sInit sLast) j.castSucc c) =
            stepKernel3 ρ vLast (walk3State vInit x₀ sInit (Fin.last N)) sLast *
              (walk3PrefixWeight ρ vInit x₀ sInit N * φ (walk3State vInit x₀ sInit j c)) := fun sLast => by
          rw [hweight_split sInit sLast x₀, hstate_init sInit sLast x₀ j c]; ring
        simp_rw [hterm, ← Finset.sum_mul, stepKernel3_sum_one, one_mul]
      simp_rw [hstep_inner]
      exact ih vInit j c φ hφ_meas ⟨M, hM⟩

/-- **Section 4.1 Main Theorem (`stationary_three_copy_walk`)**:
Given a positive measurable integrable density `ρ : (Fin m → ℝ) → ℝ` (`Z = ∫ ρ > 0`),
`N` step vectors `v : Fin N → (Fin m → ℝ)`, measurable bad-state sets `Bad : Fin (N + 1) → Set (Fin m → ℝ)`,
and measurable failure sets `FailStep : Fin N → Set (Fin m → ℝ)` outside which `metroA + metroB ≥ 1/3`,
if the stationary union bound holds (`3 * ∑_k ∫_{Bad k} ρ + 3 * ∑_t ∫_{FailStep t} ρ < Z`), then
there exist deterministic trajectories `x : Fin (N + 1) → Fin 3 → (Fin m → ℝ)` and signs
`σ : Fin N → ℝ` (`σ t = ± 1`) such that:
1. `∀ k c, x k c ∉ Bad k` (all 3 copies avoid every bad event at every time `k = 0, ..., N`),
2. `∀ t, ∑ c : Fin 3, (x t.succ c - x t.castSucc c) = σ t • v t`, so every signed prefix
   `∑_{t < k} σ t • v t` equals `∑ c : Fin 3, (x k c - x 0 c)`! -/
theorem stationary_three_copy_walk {m N : ℕ} {ρ : (Fin m → ℝ) → ℝ}
    (hρ_pos : ∀ y, 0 < ρ y) (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ)
    (v : Fin N → (Fin m → ℝ))
    (Bad : Fin (N + 1) → Set (Fin m → ℝ)) (hBad_meas : ∀ k, MeasurableSet (Bad k))
    (FailStep : Fin N → Set (Fin m → ℝ)) (hFail_meas : ∀ t, MeasurableSet (FailStep t))
    (hGood_of_not_fail : ∀ (t : Fin N) (y : Fin m → ℝ), y ∉ FailStep t →
      (1 / 3 : ℝ) ≤ metroA ρ (v t) y + metroB ρ (v t) y)
    (hunion : 3 * (∑ k : Fin (N + 1), ∫ y in Bad k, ρ y) +
              3 * (∑ t : Fin N, ∫ y in FailStep t, ρ y) < ∫ y : Fin m → ℝ, ρ y) :
    ∃ (x : Fin (N + 1) → Fin 3 → (Fin m → ℝ)) (σ : Fin N → ℝ),
      (∀ t : Fin N, σ t = 1 ∨ σ t = -1) ∧
      (∀ (k : Fin (N + 1)) (c : Fin 3), x k c ∉ Bad k) ∧
      (∀ k : Fin (N + 1),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k.1), σ t • v t =
          ∑ c : Fin 3, (x k c - x 0 c)) := by
  classical
  let Z : ℝ := ∫ y : Fin m → ℝ, ρ y
  have hZ_pos : 0 < Z := by
    have hnn : ∀ k : Fin (N + 1), 0 ≤ ∫ y in Bad k, ρ y := fun k => setIntegral_nonneg (hBad_meas k) fun y _ => (hρ_pos y).le
    have hnn' : ∀ t : Fin N, 0 ≤ ∫ y in FailStep t, ρ y := fun t => setIntegral_nonneg (hFail_meas t) fun y _ => (hρ_pos y).le
    have h1 : 0 ≤ ∑ k : Fin (N + 1), ∫ y in Bad k, ρ y := Finset.sum_nonneg fun k _ => hnn k
    have h2 : 0 ≤ ∑ t : Fin N, ∫ y in FailStep t, ρ y := Finset.sum_nonneg fun t _ => hnn' t
    dsimp only [Z]; linarith
  -- Evaluate total weight `∑ s, ∫ x₀, walk3PrefixWeight = Z^3`!
  have htot : ∑ s : Fin N → Fin 3 → Fin 3,
      ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N = Z ^ 3 := by
    have h := walk3_marginal_stationary hρ_pos hρ_meas hρ_int v 0 0 (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    simpa [Z, pow_succ, mul_comm] using h
  -- Evaluate the union-bound sum of marginal failure weights!
  let indBad : Fin (N + 1) → (Fin m → ℝ) → ℝ := fun k y => if y ∈ Bad k then 1 else 0
  let indFail : Fin N → (Fin m → ℝ) → ℝ := fun t y => if y ∈ FailStep t then 1 else 0
  have hbad_int : ∀ (k : Fin (N + 1)) (c : Fin 3),
      ∑ s : Fin N → Fin 3 → Fin 3,
        ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c) =
      Z ^ 2 * ∫ y in Bad k, ρ y := by
    intro k c
    have h := walk3_marginal_stationary hρ_pos hρ_meas hρ_int v k c (indBad k)
      (measurable_const.ite (hBad_meas k) measurable_const)
      ⟨1, fun y => by dsimp only [indBad]; split_ifs <;> norm_num⟩
    rw [h]; congr 1
    have hrew : (fun y : Fin m → ℝ => ρ y * indBad k y) = (Bad k).indicator ρ := by
      funext y; dsimp only [indBad, Set.indicator]; split_ifs <;> ring
    rw [hrew, integral_indicator (hBad_meas k)]
  have hfail_int : ∀ (t : Fin N) (c : Fin 3),
      ∑ s : Fin N → Fin 3 → Fin 3,
        ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c) =
      Z ^ 2 * ∫ y in FailStep t, ρ y := by
    intro t c
    have h := walk3_marginal_stationary hρ_pos hρ_meas hρ_int v t.castSucc c (indFail t)
      (measurable_const.ite (hFail_meas t) measurable_const)
      ⟨1, fun y => by dsimp only [indFail]; split_ifs <;> norm_num⟩
    rw [h]; congr 1
    have hrew : (fun y : Fin m → ℝ => ρ y * indFail t y) = (FailStep t).indicator ρ := by
      funext y; dsimp only [indFail, Set.indicator]; split_ifs <;> ring
    rw [hrew, integral_indicator (hFail_meas t)]
  -- Sum the failure counter `F(x₀, s) = ∑ k c, indBad + ∑ t c, indFail`: its weighted integral is `< Z^3`!
  let failCnt (x₀ : Fin 3 → (Fin m → ℝ)) (s : Fin N → Fin 3 → Fin 3) : ℝ :=
    (∑ k : Fin (N + 1), ∑ c : Fin 3, indBad k (walk3State v x₀ s k c)) +
    (∑ t : Fin N, ∑ c : Fin 3, indFail t (walk3State v x₀ s t.castSucc c))
  -- If NO `(x₀, s)` with positive weight had `failCnt x₀ s = 0`, then `1 ≤ failCnt x₀ s` whenever weight `> 0`,
  -- contradicting `Z^3 ≤ ∑ s, ∫ walk3PrefixWeight * failCnt < Z^3`!
  have hex : ∃ (s : Fin N → Fin 3 → Fin 3) (x₀ : Fin 3 → (Fin m → ℝ)),
      0 < walk3PrefixWeight ρ v x₀ s N ∧ failCnt x₀ s < 1 := by
    by_contra hall
    push Not at hall
    -- Prove `Z^3 ≤ ∑ s, ∫ x₀, walk3PrefixWeight * failCnt`!
    have hprod_int : Integrable (fun x₀ : Fin 3 → (Fin m → ℝ) => ∏ i : Fin 3, ρ (x₀ i)) :=
      integrable_fin_prod (f := fun _ => ρ) fun _ => hρ_int
    have hw_nn : ∀ s x₀, 0 ≤ walk3PrefixWeight ρ v x₀ s N := fun s x₀ => by
      unfold walk3PrefixWeight
      exact mul_nonneg (Finset.prod_nonneg fun c _ => (hρ_pos _).le)
        (Finset.prod_nonneg fun t _ => stepKernel3_nonneg hρ_pos _ _ _)
    have hw_le : ∀ s x₀, walk3PrefixWeight ρ v x₀ s N ≤ ∏ i : Fin 3, ρ (x₀ i) := fun s x₀ => by
      unfold walk3PrefixWeight
      have hle1 : ∏ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < N),
          stepKernel3 ρ (v t) (walk3State v x₀ s t.castSucc) (s t) ≤ 1 :=
        finset_prod_le_one
          (fun t _ => stepKernel3_nonneg hρ_pos (v t) (walk3State v x₀ s t.castSucc) (s t))
          fun t _ => by
            have := stepKernel3_sum_one ρ (v t) (walk3State v x₀ s t.castSucc)
            have h1 := Finset.single_le_sum
              (f := fun s' => stepKernel3 ρ (v t) (walk3State v x₀ s t.castSucc) s')
              (fun s' _ => stepKernel3_nonneg hρ_pos (v t) _ s') (Finset.mem_univ (s t))
            linarith
      exact (mul_le_mul_of_nonneg_left hle1 (Finset.prod_nonneg fun c _ => (hρ_pos _).le)).trans_eq (mul_one _)
    have hpt : ∀ s x₀, walk3PrefixWeight ρ v x₀ s N ≤ walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s := by
      intro s x₀
      rcases eq_or_lt_of_le (hw_nn s x₀) with h0 | hpos
      · rw [← h0, zero_mul]
      · calc walk3PrefixWeight ρ v x₀ s N = walk3PrefixWeight ρ v x₀ s N * 1 := (mul_one _).symm
          _ ≤ walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s :=
              mul_le_mul_of_nonneg_left (hall s x₀ hpos) hpos.le
    -- Integrability of each term so we can sum integrals cleanly!
    have hmeas_w : ∀ s, Measurable (fun x₀ : Fin 3 → Fin m → ℝ => walk3PrefixWeight ρ v x₀ s N) := by
      intro s
      have hmeas_A : ∀ w : Fin m → ℝ, Measurable (metroA ρ w) := fun w => by
        unfold metroA
        exact measurable_const.mul (measurable_const.min ((hρ_meas.comp (measurable_id.add measurable_const)).div hρ_meas))
      have hmeas_B : ∀ w : Fin m → ℝ, Measurable (metroB ρ w) := fun w => by
        unfold metroB
        exact measurable_const.mul (measurable_const.min ((hρ_meas.comp (measurable_id.sub measurable_const)).div hρ_meas))
      have hmeas_mp : ∀ (w : Fin m → ℝ) (δ : Fin 3), Measurable (fun y => metroProb ρ w y δ) := fun w δ => by
        fin_cases δ
        · exact hmeas_B w
        · exact (measurable_const.sub (hmeas_A w)).sub (hmeas_B w)
        · exact hmeas_A w
      have hmeas_sk : ∀ (w : Fin m → ℝ) (s' : Fin 3 → Fin 3), Measurable (fun x : Fin 3 → Fin m → ℝ => stepKernel3 ρ w x s') := by
        intro w s'
        unfold stepKernel3 GoodStep3
        have hset : MeasurableSet {x : Fin 3 → Fin m → ℝ | ∀ c : Fin 3, (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} := by
          have : {x : Fin 3 → Fin m → ℝ | ∀ c : Fin 3, (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} =
              ⋂ c : Fin 3, {x | (1 / 3 : ℝ) ≤ metroA ρ w (x c) + metroB ρ w (x c)} := by ext x; simp
          rw [this]
          refine MeasurableSet.iInter fun c => measurableSet_le measurable_const ?_
          exact ((hmeas_A w).comp (measurable_pi_apply c)).add ((hmeas_B w).comp (measurable_pi_apply c))
        refine Measurable.ite hset ?_ ?_
        · refine Finset.measurable_sum _ fun u _ => Measurable.mul ?_ measurable_const
          refine Finset.measurable_prod _ fun c _ => ?_
          have hAc : Measurable (fun x : Fin 3 → Fin m → ℝ => metroA ρ w (x c)) := (hmeas_A w).comp (measurable_pi_apply c)
          have hBc : Measurable (fun x : Fin 3 → Fin m → ℝ => metroB ρ w (x c)) := (hmeas_B w).comp (measurable_pi_apply c)
          cases u c <;> simp only [vertexWeight]
          · exact measurable_const.sub (measurable_const.mul hBc)
          · exact measurable_const.sub (measurable_const.mul hAc)
          · exact (measurable_const.mul (hAc.add hBc)).sub measurable_const
        · exact Finset.measurable_prod _ fun c _ => (hmeas_mp w (s' c)).comp (measurable_pi_apply c)
      have hmeas_st : ∀ j : Fin (N + 1), Measurable (fun x₀ : Fin 3 → Fin m → ℝ => walk3State v x₀ s j) := fun j => by
        rw [measurable_pi_iff]; intro c
        have heq : (fun x₀ : Fin 3 → Fin m → ℝ => walk3State v x₀ s j c) =
            fun x₀ => x₀ c + ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < j.1), (moveVal (s t c) : ℝ) • v t :=
          funext fun x₀ => walk3State_eq_add_disp v x₀ s j c
        rw [heq]; exact (measurable_pi_apply c).add measurable_const
      unfold walk3PrefixWeight
      exact (Finset.measurable_prod _ fun c _ => hρ_meas.comp (measurable_pi_apply c)).mul
        (Finset.measurable_prod _ fun t _ => (hmeas_sk (v t) (s t)).comp (hmeas_st t.castSucc))
    have hint_w : ∀ s, Integrable (fun x₀ => walk3PrefixWeight ρ v x₀ s N) := fun s =>
      Integrable.mono' hprod_int (hmeas_w s).aestronglyMeasurable (Eventually.of_forall fun x₀ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn s x₀)]; exact hw_le s x₀)
    have hmeas_st_c : ∀ s (j : Fin (N + 1)) (c : Fin 3),
        Measurable (fun x₀ : Fin 3 → Fin m → ℝ => walk3State v x₀ s j c) := fun s j c => by
      have heq : (fun x₀ : Fin 3 → Fin m → ℝ => walk3State v x₀ s j c) =
          fun x₀ => x₀ c + ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < j.1), (moveVal (s t c) : ℝ) • v t :=
        funext fun x₀ => walk3State_eq_add_disp v x₀ s j c
      rw [heq]; exact (measurable_pi_apply c).add measurable_const
    have hint_b : ∀ s k c, Integrable (fun x₀ => walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c)) :=
      fun s k c => by
        have hind_m : Measurable (indBad k) := measurable_const.ite (hBad_meas k) measurable_const
        exact Integrable.mono' hprod_int
          ((hmeas_w s).mul (hind_m.comp (hmeas_st_c s k c))).aestronglyMeasurable
          (Eventually.of_forall fun x₀ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s x₀)]
            have h1 : |indBad k (walk3State v x₀ s k c)| ≤ 1 := by dsimp only [indBad]; split_ifs <;> norm_num
            exact (mul_le_mul (hw_le s x₀) h1 (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hρ_pos _).le)).trans_eq (mul_one _))
    have hint_f : ∀ s t c, Integrable (fun x₀ => walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c)) :=
      fun s t c => by
        have hind_m : Measurable (indFail t) := measurable_const.ite (hFail_meas t) measurable_const
        exact Integrable.mono' hprod_int
          ((hmeas_w s).mul (hind_m.comp (hmeas_st_c s t.castSucc c))).aestronglyMeasurable
          (Eventually.of_forall fun x₀ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s x₀)]
            have h1 : |indFail t (walk3State v x₀ s t.castSucc c)| ≤ 1 := by dsimp only [indFail]; split_ifs <;> norm_num
            exact (mul_le_mul (hw_le s x₀) h1 (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hρ_pos _).le)).trans_eq (mul_one _))
    have hfail_tot : ∑ s : Fin N → Fin 3 → Fin 3,
        ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s =
        Z ^ 2 * (3 * (∑ k : Fin (N + 1), ∫ y in Bad k, ρ y) +
                 3 * (∑ t : Fin N, ∫ y in FailStep t, ρ y)) := by
      have hterm : ∀ s, ∫ x₀ : Fin 3 → (Fin m → ℝ), walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s =
          (∑ k : Fin (N + 1), ∑ c : Fin 3,
            ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c)) +
          (∑ t : Fin N, ∑ c : Fin 3,
            ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c)) := by
        intro s
        have hrew : (fun x₀ => walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s) = fun x₀ =>
            (∑ k : Fin (N + 1), ∑ c : Fin 3, walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c)) +
            (∑ t : Fin N, ∑ c : Fin 3, walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c)) := by
          funext x₀; dsimp only [failCnt]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        rw [hrew, integral_add
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => hint_b s k c)
          (integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun c _ => hint_f s t c),
          integral_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => hint_b s k c,
          integral_finsetSum _ fun t _ => integrable_finsetSum _ fun c _ => hint_f s t c]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun c _ => hint_b s k c
        · exact Finset.sum_congr rfl fun t _ => integral_finsetSum _ fun c _ => hint_f s t c
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      have hA : ∑ k : Fin (N + 1), ∑ s : Fin N → Fin 3 → Fin 3, ∑ c : Fin 3,
            ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c) =
          Z ^ 2 * (3 * ∑ k : Fin (N + 1), ∫ y in Bad k, ρ y) := by
        have hinner : ∀ k : Fin (N + 1),
            ∑ s : Fin N → Fin 3 → Fin 3, ∑ c : Fin 3,
              ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c) =
            3 * (Z ^ 2 * ∫ y in Bad k, ρ y) := fun k => by
          rw [Finset.sum_comm]; simp_rw [hbad_int k]; simp
        simp_rw [hinner]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [hA, Finset.sum_comm]
      have hB : ∑ t : Fin N, ∑ s : Fin N → Fin 3 → Fin 3, ∑ c : Fin 3,
            ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c) =
          Z ^ 2 * (3 * ∑ t : Fin N, ∫ y in FailStep t, ρ y) := by
        have hinner : ∀ t : Fin N,
            ∑ s : Fin N → Fin 3 → Fin 3, ∑ c : Fin 3,
              ∫ x₀, walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c) =
            3 * (Z ^ 2 * ∫ y in FailStep t, ρ y) := fun t => by
          rw [Finset.sum_comm]; simp_rw [hfail_int t]; simp
        simp_rw [hinner]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [hB]; ring
    have hint_fc : ∀ s, Integrable (fun x₀ => walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s) := fun s => by
      have hrew : (fun x₀ => walk3PrefixWeight ρ v x₀ s N * failCnt x₀ s) = fun x₀ =>
          (∑ k : Fin (N + 1), ∑ c : Fin 3, walk3PrefixWeight ρ v x₀ s N * indBad k (walk3State v x₀ s k c)) +
          (∑ t : Fin N, ∑ c : Fin 3, walk3PrefixWeight ρ v x₀ s N * indFail t (walk3State v x₀ s t.castSucc c)) := by
        funext x₀; dsimp only [failCnt]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      rw [hrew]
      exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun c _ => hint_b s k c).add
        (integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun c _ => hint_f s t c)
    have hle : Z ^ 3 ≤ Z ^ 2 * (3 * (∑ k : Fin (N + 1), ∫ y in Bad k, ρ y) +
        3 * (∑ t : Fin N, ∫ y in FailStep t, ρ y)) := by
      rw [← htot, ← hfail_tot]
      exact Finset.sum_le_sum fun s _ => integral_mono (hint_w s) (hint_fc s) (hpt s)
    have hlt : Z ^ 2 * (3 * (∑ k : Fin (N + 1), ∫ y in Bad k, ρ y) +
        3 * (∑ t : Fin N, ∫ y in FailStep t, ρ y)) < Z ^ 3 := by
      have : Z ^ 3 = Z ^ 2 * Z := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hunion (pow_pos hZ_pos 2)
    linarith
  obtain ⟨s, x₀, hw_pos, hfail_lt1⟩ := hex
  have hno_bad : ∀ (k : Fin (N + 1)) (c : Fin 3), walk3State v x₀ s k c ∉ Bad k := by
    intro k c hmem
    have hge1 : 1 ≤ failCnt x₀ s := by
      dsimp only [failCnt]
      have h1 : indBad k (walk3State v x₀ s k c) ≤
          ∑ k' : Fin (N + 1), ∑ c' : Fin 3, indBad k' (walk3State v x₀ s k' c') :=
        (Finset.single_le_sum (f := fun c' => indBad k (walk3State v x₀ s k c'))
          (fun c' _ => by dsimp only [indBad]; split_ifs <;> norm_num) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun k' => ∑ c' : Fin 3, indBad k' (walk3State v x₀ s k' c'))
            (fun k' _ => Finset.sum_nonneg fun c' _ => by dsimp only [indBad]; split_ifs <;> norm_num)
            (Finset.mem_univ k))
      have h2 : 0 ≤ ∑ t : Fin N, ∑ c' : Fin 3, indFail t (walk3State v x₀ s t.castSucc c') :=
        Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun c' _ => by dsimp only [indFail]; split_ifs <;> norm_num
      have hval : indBad k (walk3State v x₀ s k c) = 1 := ite_eq_left hmem
      linarith
    linarith
  have hno_fail : ∀ (t : Fin N) (c : Fin 3), walk3State v x₀ s t.castSucc c ∉ FailStep t := by
    intro t c hmem
    have hge1 : 1 ≤ failCnt x₀ s := by
      dsimp only [failCnt]
      have h1 : 0 ≤ ∑ k' : Fin (N + 1), ∑ c' : Fin 3, indBad k' (walk3State v x₀ s k' c') :=
        Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun c' _ => by dsimp only [indBad]; split_ifs <;> norm_num
      have h2 : indFail t (walk3State v x₀ s t.castSucc c) ≤
          ∑ t' : Fin N, ∑ c' : Fin 3, indFail t' (walk3State v x₀ s t'.castSucc c') :=
        (Finset.single_le_sum (f := fun c' => indFail t (walk3State v x₀ s t.castSucc c'))
          (fun c' _ => by dsimp only [indFail]; split_ifs <;> norm_num) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun t' => ∑ c' : Fin 3, indFail t' (walk3State v x₀ s t'.castSucc c'))
            (fun t' _ => Finset.sum_nonneg fun c' _ => by dsimp only [indFail]; split_ifs <;> norm_num)
            (Finset.mem_univ t))
      have hval : indFail t (walk3State v x₀ s t.castSucc c) = 1 := ite_eq_left hmem
      linarith
    linarith
  have hsk_pos : ∀ t : Fin N, 0 < stepKernel3 ρ (v t) (walk3State v x₀ s t.castSucc) (s t) := by
    intro t
    by_contra hle
    have h0 : stepKernel3 ρ (v t) (walk3State v x₀ s t.castSucc) (s t) = 0 :=
      le_antisymm (le_of_not_gt hle) (stepKernel3_nonneg hρ_pos _ _ _)
    have hprod0 : walk3PrefixWeight ρ v x₀ s N = 0 := by
      unfold walk3PrefixWeight
      rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t, t.2⟩) h0, mul_zero]
    linarith
  let σ : Fin N → ℝ := fun t => ((moveVal (s t 0) + moveVal (s t 1) + moveVal (s t 2) : ℤ) : ℝ)
  refine ⟨walk3State v x₀ s, σ, ?_, hno_bad, ?_⟩
  · intro t
    have hgood : GoodStep3 ρ (v t) (walk3State v x₀ s t.castSucc) := fun c =>
      hGood_of_not_fail t _ (hno_fail t c)
    rcases stepKernel3_sign_sum hρ_pos hgood (hsk_pos t) with h1 | hm1
    · left; dsimp only [σ]; rw [h1]; norm_num
    · right; dsimp only [σ]; rw [hm1]; norm_num
  · intro k
    have hsum_c : ∑ c : Fin 3, (walk3State v x₀ s k c - walk3State v x₀ s 0 c) =
        ∑ c : Fin 3, ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.1 < k.1), (moveVal (s t c) : ℝ) • v t :=
      Finset.sum_congr rfl fun c _ => by rw [walk3State_zero, walk3State_eq_add_disp, add_sub_cancel_left]
    rw [hsum_c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_three, ← add_smul, ← add_smul]
    congr 1; dsimp only [σ]; push_cast; ring

/-! ### Part 2: 1D & `n`-Dimensional Prékopa–Leindler Inequality (Section 4.2) -/

/-- Strictly positive continuous function on `Fin n → ℝ` with separable Gaussian decay envelope.
Closed under partial integration along any coordinate, enabling a clean `n`-dimensional Fubini
induction for Prékopa–Leindler (`prekopa_leindler_nd`). -/
def HasGaussianDecay {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 < f x) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : Fin n → ℝ, f x ≤ C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)

lemma hasGaussianDecay_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : HasGaussianDecay f) :
    Integrable f := by
  obtain ⟨hcont, hpos, C, c, hC, hc, hbound⟩ := hf
  have hprod_int : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (-c * (x i) ^ 2)) :=
    integrable_fin_prod (f := fun _ t => Real.exp (-c * t ^ 2)) fun _ => integrable_exp_neg_mul_sq hc
  have hexp_eq : ∀ x : Fin n → ℝ,
      C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2) = C * ∏ i : Fin n, Real.exp (-c * (x i) ^ 2) := fun x => by
    rw [Finset.mul_sum, Real.exp_sum]
  refine Integrable.mono' (hprod_int.const_mul C) hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (hpos x), ← hexp_eq x]
  exact hbound x

lemma hasGaussianDecay_integral_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : HasGaussianDecay f) :
    0 < ∫ x : Fin n → ℝ, f x := by
  have hint := hasGaussianDecay_integrable hf
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hf.1 hint (fun x => (hf.2.1 x).le)
    (x := 0) (hf.2.1 0).ne'

/-- Helper: 1D CDF `Φ_f(x) = ∫_{-∞}^x f(t) dt` for a continuous strictly positive integrable
probability density `f : ℝ → ℝ` (`∫ f = 1`), with exact derivative `f x` and `C¹` inverse `s`. -/
private lemma cdf_transport_1d {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f) (hf_one : ∫ x : ℝ, f x = 1) :
    ∃ s : ℝ → ℝ,
      StrictMonoOn s (Set.Ioo (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (f (s u))⁻¹ u) := by
  let Φ : ℝ → ℝ := fun x => ∫ t in Set.Iic x, f t
  -- Express `Φ x = Φ 0 + ∫ t in 0..x, f t` so `HasDerivAt Φ (f x) x` is immediate!
  have hΦ_eq : ∀ x : ℝ, Φ x = Φ 0 + ∫ t in (0 : ℝ)..x, f t := fun x => by
    by_cases hx : 0 ≤ x
    · have hunion : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x := by
        ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h; by_cases h0 : t ≤ 0
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h) <;> linarith [h]
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
      dsimp only [Φ]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
        intervalIntegral.integral_of_le hx]
    · push Not at hx
      have hunion : Set.Iic (0 : ℝ) = Set.Iic x ∪ Set.Ioc x 0 := by
        ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h; by_cases h0 : t ≤ x
          · exact Or.inl h0
          · exact Or.inr ⟨lt_of_not_ge h0, h⟩
        · rintro (h | h) <;> linarith [h]
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
      have h0 : Φ 0 = Φ x + ∫ t in Set.Ioc x 0, f t := by
        dsimp only [Φ]
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn]
      rw [intervalIntegral.integral_of_ge hx.le]; linarith
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (f x) x := fun x => by
    have hd : HasDerivAt (fun y => Φ 0 + ∫ t in (0 : ℝ)..y, f t) (f x) x :=
      ((hasDerivAt_const x (Φ 0)).fun_add
        (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
          hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt)).congr_deriv
        (by ring)
    have hfun : Φ = fun y => Φ 0 + ∫ t in (0 : ℝ)..y, f t := funext hΦ_eq
    rw [hfun]; exact hd
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hΦ_deriv x).continuousAt
  have hΦ_mono : StrictMono Φ := by
    intro a b hab
    have hdiff : Φ b - Φ a = ∫ t in a..b, f t := by
      rw [hΦ_eq b, hΦ_eq a]
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 a) (hf_cont.intervalIntegrable (μ := volume) a b)
      linarith
    have hpos : 0 < ∫ t in a..b, f t :=
      intervalIntegral.integral_pos hab hf_cont.continuousOn (fun x _ => (hf_pos x).le) ⟨a, Set.left_mem_Icc.mpr hab.le, hf_pos a⟩
    linarith
  -- Limits `Φ x → 0` as `x → -∞` and `Φ x → 1` as `x → +∞` via DCT!
  have hΦ_top : Tendsto Φ atTop (𝓝 1) := by
    rw [← hf_one]
    have heq : Φ = fun x => ∫ t : ℝ, (Set.Iic x).indicator f t :=
      funext fun x => (integral_indicator measurableSet_Iic).symm
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => f t)
      (Eventually.of_forall fun x => (hf_cont.aestronglyMeasurable.indicator measurableSet_Iic))
      (Eventually.of_forall fun x => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; unfold Set.indicator; split_ifs
        · exact (abs_of_pos (hf_pos t)).le
        · rw [abs_zero]; exact (hf_pos t).le)
      hf_int (Eventually.of_forall fun t => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with x hx
    exact (Set.indicator_of_mem (show t ∈ Set.Iic x from hx) f).symm
  have hΦ_bot : Tendsto Φ atBot (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
    have heq : Φ = fun x => ∫ t : ℝ, (Set.Iic x).indicator f t :=
      funext fun x => (integral_indicator measurableSet_Iic).symm
    rw [heq, h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => f t)
      (Eventually.of_forall fun x => (hf_cont.aestronglyMeasurable.indicator measurableSet_Iic))
      (Eventually.of_forall fun x => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; unfold Set.indicator; split_ifs
        · exact (abs_of_pos (hf_pos t)).le
        · rw [abs_zero]; exact (hf_pos t).le)
      hf_int (Eventually.of_forall fun t => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot t] with x hx
    exact (Set.indicator_of_notMem (show t ∉ Set.Iic x from not_le_of_gt hx) f).symm
  -- Surjectivity of `Φ` onto `(0, 1)` by IVT!
  have hsurj : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, Φ x = u := by
    intro u hu
    obtain ⟨a, ha⟩ := ((tendsto_order.mp hΦ_bot).2 u hu.1).exists
    obtain ⟨b, hb⟩ := ((tendsto_order.mp hΦ_top).1 u hu.2).exists
    have hab : a ≤ b := by
      by_contra hba; push Not at hba
      have := hΦ_mono hba; linarith
    rcases intermediate_value_Icc hab hΦ_cont.continuousOn ⟨ha.le, hb.le⟩ with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  classical
  let s : ℝ → ℝ := fun u => if hu : u ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose (hsurj u hu) else 0
  have hs_spec : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Φ (s u) = u := fun u hu => by
    dsimp only [s]; rw [dite_eq_left hu]; exact Classical.choose_spec (hsurj u hu)
  have hs_mono : StrictMonoOn s (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge; push Not at hge
    have hΦle : Φ (s u₂) ≤ Φ (s u₁) := hΦ_mono.monotone hge
    rw [hs_spec u₁ hu₁, hs_spec u₂ hu₂] at hΦle; linarith
  have hs_contAt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt s u := by
    intro u hu
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x := s u
    have hlt_l : Φ (x - ε / 2) < u := by rw [← hs_spec u hu]; exact hΦ_mono (by linarith)
    have hlt_r : u < Φ (x + ε / 2) := by rw [← hs_spec u hu]; exact hΦ_mono (by linarith)
    let δ : ℝ := min (min (u - Φ (x - ε / 2)) (Φ (x + ε / 2) - u)) (min u (1 - u))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hu.1 (by linarith [hu.2]))
    refine ⟨δ, hδ_pos, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : δ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ 1 - u := (min_le_right _ _).trans (min_le_right _ _)
      have habs := abs_lt.mp hv
      exact ⟨by linarith, by linarith⟩
    have hv_lo : Φ (x - ε / 2) < Φ (s v) := by
      rw [hs_spec v hv_oo]
      have h1 : δ ≤ u - Φ (x - ε / 2) := (min_le_left _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hv).1]
    have hv_hi : Φ (s v) < Φ (x + ε / 2) := by
      rw [hs_spec v hv_oo]
      have h2 : δ ≤ Φ (x + ε / 2) - u := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hv).2]
    have hlo : x - ε / 2 < s v := hΦ_mono.lt_iff_lt.mp hv_lo
    have hhi : s v < x + ε / 2 := hΦ_mono.lt_iff_lt.mp hv_hi
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨s, hs_mono, fun u hu => ?_⟩
  have hev : ∀ᶠ v in 𝓝 u, Φ (s v) = v :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv => hs_spec v hv
  exact (hΦ_deriv (s u)).of_local_left_inverse (hs_contAt u hu) (hf_pos (s u)).ne' hev

/-- **1D Prékopa–Leindler inequality** for strictly positive continuous integrable functions
`f, g, h : ℝ → ℝ` (Section 4.2, lines 734–748):
if `θ ∈ (0, 1)` and `h ((1 - θ) x + θ y) ≥ f(x)^(1 - θ) g(y)^θ` for all `x, y ∈ ℝ`, then
`∫ h ≥ (∫ f)^(1 - θ) * (∫ g)^θ`. -/
theorem prekopa_leindler_1d {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f)
    (hg_cont : Continuous g) (hg_pos : ∀ y, 0 < g y) (hg_int : Integrable g)
    (hh_pos : ∀ z, 0 < h z) (hh_int : Integrable h)
    (hineq : ∀ x y : ℝ, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫ x : ℝ, f x) ^ (1 - θ) * (∫ y : ℝ, g y) ^ θ ≤ ∫ z : ℝ, h z := by
  have hIf_pos : 0 < ∫ x : ℝ, f x :=
    integral_pos_of_integrable_nonneg_nonzero hf_cont hf_int (fun x => (hf_pos x).le)
      (x := 0) (hf_pos 0).ne'
  have hIg_pos : 0 < ∫ y : ℝ, g y :=
    integral_pos_of_integrable_nonneg_nonzero hg_cont hg_int (fun y => (hg_pos y).le)
      (x := 0) (hg_pos 0).ne'
  let If := ∫ x : ℝ, f x
  let Ig := ∫ y : ℝ, g y
  let f₁ : ℝ → ℝ := fun x => f x / If
  let g₁ : ℝ → ℝ := fun y => g y / Ig
  let h₁ : ℝ → ℝ := fun z => h z / (If ^ (1 - θ) * Ig ^ θ)
  have hf₁_one : ∫ x : ℝ, f₁ x = 1 := by
    dsimp only [f₁]; rw [integral_div]; exact div_self hIf_pos.ne'
  have hg₁_one : ∫ y : ℝ, g₁ y = 1 := by
    dsimp only [g₁]; rw [integral_div]; exact div_self hIg_pos.ne'
  obtain ⟨s, hs_mono, hs_deriv⟩ := cdf_transport_1d (hf_cont.div_const If)
    (fun x => div_pos (hf_pos x) hIf_pos) (hf_int.div_const If) hf₁_one
  obtain ⟨t, ht_mono, ht_deriv⟩ := cdf_transport_1d (hg_cont.div_const Ig)
    (fun y => div_pos (hg_pos y) hIg_pos) (hg_int.div_const Ig) hg₁_one
  let z : ℝ → ℝ := fun u => (1 - θ) * s u + θ * t u
  let z' : ℝ → ℝ := fun u => (1 - θ) * (f₁ (s u))⁻¹ + θ * (g₁ (t u))⁻¹
  have hz_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt z (z' u) u := fun u hu =>
    ((hs_deriv u hu).const_mul (1 - θ)).fun_add ((ht_deriv u hu).const_mul θ)
  have hz_mono : StrictMonoOn z (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have h1 := hs_mono hu₁ hu₂ hlt
    have h2 := ht_mono hu₁ hu₂ hlt
    dsimp only [z]; nlinarith
  have hz_inj : Set.InjOn z (Set.Ioo (0 : ℝ) 1) := hz_mono.injOn
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hz_deriv u hu).hasDerivWithinAt) hz_inj h₁
  have h1_le_int : (1 : ℝ) ≤ ∫ x in z '' Set.Ioo (0 : ℝ) 1, h₁ x := by
    rw [hchange]
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (1 : ℝ) ≤ |z' u| • h₁ (z u) := by
      intro u hu
      have hf1p : 0 < f₁ (s u) := div_pos (hf_pos _) hIf_pos
      have hg1p : 0 < g₁ (t u) := div_pos (hg_pos _) hIg_pos
      have hz'p : 0 < z' u := by
        dsimp only [z']; exact add_pos (mul_pos (by linarith) (inv_pos.mpr hf1p)) (mul_pos hθ0 (inv_pos.mpr hg1p))
      rw [smul_eq_mul, abs_of_pos hz'p]
      have hgeom : (f₁ (s u))⁻¹ ^ (1 - θ) * (g₁ (t u))⁻¹ ^ θ ≤ z' u := by
        simpa [z'] using Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) hθ0.le
          (inv_pos.mpr hf1p).le (inv_pos.mpr hg1p).le (by ring)
      have hh1_ge : f₁ (s u) ^ (1 - θ) * g₁ (t u) ^ θ ≤ h₁ (z u) := by
        dsimp only [f₁, g₁, h₁, z]
        rw [Real.div_rpow (hf_pos _).le hIf_pos.le, Real.div_rpow (hg_pos _).le hIg_pos.le, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (hineq (s u) (t u)) (by positivity)
      have hprod1 : ((f₁ (s u))⁻¹ ^ (1 - θ) * (g₁ (t u))⁻¹ ^ θ) * (f₁ (s u) ^ (1 - θ) * g₁ (t u) ^ θ) = 1 := by
        rw [Real.inv_rpow hf1p.le, Real.inv_rpow hg1p.le]
        have ha : f₁ (s u) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hf1p _).ne'
        have hb : g₁ (t u) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hg1p _).ne'
        field_simp
      calc (1 : ℝ) = ((f₁ (s u))⁻¹ ^ (1 - θ) * (g₁ (t u))⁻¹ ^ θ) * (f₁ (s u) ^ (1 - θ) * g₁ (t u) ^ θ) := hprod1.symm
        _ ≤ z' u * h₁ (z u) := mul_le_mul hgeom hh1_ge (by positivity) hz'p.le
    have hint_rhs : IntegrableOn (fun u => |z' u| • h₁ (z u)) (Set.Ioo (0 : ℝ) 1) volume := by
      have hint_img : IntegrableOn h₁ (z '' Set.Ioo (0 : ℝ) 1) volume :=
        (hh_int.div_const _).integrableOn
      exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun u hu => (hz_deriv u hu).hasDerivWithinAt) hz_inj h₁).mp hint_img
    have h1_eq : (1 : ℝ) = ∫ _u in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by simp
    conv_lhs => rw [h1_eq]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint_rhs measurableSet_Ioo hpt
  have himg_le : ∫ x in z '' Set.Ioo (0 : ℝ) 1, h₁ x ≤ ∫ x : ℝ, h₁ x := by
    have hmeas_img : MeasurableSet (z '' Set.Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.image_of_continuousOn_injOn
        (fun u hu => (hz_deriv u hu).continuousAt.continuousWithinAt) hz_inj
    exact setIntegral_le_integral (hh_int.div_const _) (Eventually.of_forall fun x =>
      div_nonneg (hh_pos x).le (by positivity))
  have h1_le_tot : (1 : ℝ) ≤ (∫ x : ℝ, h x) / (If ^ (1 - θ) * Ig ^ θ) := by
    have : ∫ x : ℝ, h₁ x = (∫ x : ℝ, h x) / (If ^ (1 - θ) * Ig ^ θ) := integral_div _ _
    linarith
  have hden_pos : 0 < If ^ (1 - θ) * Ig ^ θ := by positivity
  exact (one_le_div hden_pos).mp h1_le_tot

/-- **n-Dimensional Prékopa–Leindler inequality** (`prekopa_leindler_nd`, Section 4.2)
for strictly positive continuous functions with Gaussian decay on `Fin n → ℝ`! -/
theorem prekopa_leindler_nd {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g h : (Fin n → ℝ) → ℝ}
    (hf : HasGaussianDecay f) (hg : HasGaussianDecay g) (hh : HasGaussianDecay h)
    (hineq : ∀ x y : Fin n → ℝ, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) • x + θ • y)) :
    (∫ x : Fin n → ℝ, f x) ^ (1 - θ) * (∫ y : Fin n → ℝ, g y) ^ θ ≤ ∫ z : Fin n → ℝ, h z := by
  induction n with
  | zero =>
    have h0 : ∀ φ : (Fin 0 → ℝ) → ℝ, ∫ x : Fin 0 → ℝ, φ x = φ 0 := fun φ => by
      have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => funext fun i => i.elim0
      have : (fun x : Fin 0 → ℝ => φ x) = fun _ => φ 0 := funext fun x => by rw [huniq x]
      have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 := by
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
        rw [Measure.pi_univ]; simp
      rw [this, integral_const, Measure.real_def, hvol, one_smul]
    rw [h0 f, h0 g, h0 h]
    simpa using hineq 0 0
  | succ n ih =>
    -- Decompose `Fin (n + 1) → ℝ` into `ℝ × (Fin n → ℝ)` via `MeasurableEquiv.piFinSuccAbove`!
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    -- Partial integral `slice φ a = ∫ x' : Fin n → ℝ, φ (Fin.cons a x')`.
    have hslice_decay : ∀ {φ : (Fin (n + 1) → ℝ) → ℝ} (hφ : HasGaussianDecay φ),
        (∀ a : ℝ, HasGaussianDecay (fun x' : Fin n → ℝ => φ (Fin.cons a x'))) ∧
        Continuous (fun a : ℝ => ∫ x' : Fin n → ℝ, φ (Fin.cons a x')) ∧
        (∀ a : ℝ, 0 < ∫ x' : Fin n → ℝ, φ (Fin.cons a x')) ∧
        Integrable (fun a : ℝ => ∫ x' : Fin n → ℝ, φ (Fin.cons a x')) ∧
        ∫ x : Fin (n + 1) → ℝ, φ x = ∫ a : ℝ, ∫ x' : Fin n → ℝ, φ (Fin.cons a x') := by
      intro φ hφ
      obtain ⟨hcont, hpos, C, c, hC, hc, hbound⟩ := hφ
      have hcons_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) p.1 p.2) := by
        rw [continuous_pi_iff]
        intro i; refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hslice_gd : ∀ a : ℝ, HasGaussianDecay (fun x' : Fin n → ℝ => φ (Fin.cons a x')) := fun a => by
        refine ⟨hcont.comp (hcons_cont.comp (continuous_const.prodMk continuous_id)),
          fun x' => hpos _, C, c, hC, hc, fun x' => ?_⟩
        refine (hbound (Fin.cons a x')).trans ?_
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        nlinarith [sq_nonneg a]
      have hdom_int : Integrable (fun x' : Fin n → ℝ => C * Real.exp (-c * ∑ i : Fin n, (x' i) ^ 2)) := by
        have h1 : Integrable (fun x' : Fin n → ℝ => ∏ i : Fin n, Real.exp (-c * (x' i) ^ 2)) :=
          integrable_fin_prod (f := fun _ t => Real.exp (-c * t ^ 2)) fun _ => integrable_exp_neg_mul_sq hc
        refine (h1.const_mul C).congr (Eventually.of_forall fun x' => ?_)
        dsimp only; rw [Finset.mul_sum, Real.exp_sum]
      have hslice_cont : Continuous (fun a : ℝ => ∫ x' : Fin n → ℝ, φ (Fin.cons a x')) := by
        refine continuous_of_dominated
          (fun a => (hcont.comp (hcons_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          (fun a => Eventually.of_forall fun x' => by
            rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
            refine (hbound (Fin.cons a x')).trans ?_
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
            nlinarith [sq_nonneg a])
          hdom_int
          (Eventually.of_forall fun x' => hcont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const)))
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) := by
        have heq : (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) = fun p => φ (e.symm p) := by
          funext ⟨a, x'⟩; congr 1; ext i; refine Fin.cases rfl (fun j => rfl) i
        rw [heq]
        exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hasGaussianDecay_integrable ⟨hcont, hpos, C, c, hC, hc, hbound⟩)
      have hfub : ∫ x : Fin (n + 1) → ℝ, φ x = ∫ a : ℝ, ∫ x' : Fin n → ℝ, φ (Fin.cons a x') := by
        have h1 : ∫ x : Fin (n + 1) → ℝ, φ x = ∫ p : ℝ × (Fin n → ℝ), φ (e.symm p) :=
          (hmp.symm.integral_comp' (g := φ)).symm
        have h2 : ∫ p : ℝ × (Fin n → ℝ), φ (e.symm p) = ∫ p : ℝ × (Fin n → ℝ), φ (Fin.cons p.1 p.2) :=
          integral_congr_ae (Eventually.of_forall fun p => congrArg φ (by
            ext i; refine Fin.cases rfl (fun j => rfl) i))
        rw [h1, h2]
        change ∫ p : ℝ × (Fin n → ℝ), φ (Fin.cons p.1 p.2) ∂(volume.prod volume) = _
        exact MeasureTheory.integral_prod (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) hprod_int
      exact ⟨hslice_gd, hslice_cont, fun a => hasGaussianDecay_integral_pos (hslice_gd a),
        hprod_int.integral_prod_left, hfub⟩
    obtain ⟨hf_sl, hf_c, hf_p, hf_i, hf_fub⟩ := hslice_decay hf
    obtain ⟨hg_sl, hg_c, hg_p, hg_i, hg_fub⟩ := hslice_decay hg
    obtain ⟨hh_sl, _, hh_p, hh_i, hh_fub⟩ := hslice_decay hh
    rw [hf_fub, hg_fub, hh_fub]
    refine prekopa_leindler_1d hθ0 hθ1 hf_c hf_p hf_i hg_c hg_p hg_i hh_p hh_i fun a b => ?_
    refine ih (hf_sl a) (hg_sl b) (hh_sl ((1 - θ) * a + θ * b)) fun x' y' => ?_
    have hcons_lin : Fin.cons ((1 - θ) * a + θ * b) ((1 - θ) • x' + θ • y') =
        (1 - θ) • Fin.cons a x' + θ • Fin.cons b y' := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hcons_lin]
    exact hineq (Fin.cons a x') (Fin.cons b y')

/-- Corollary (Section 4.2, line 750 & Section 4.5, line 969):
if `G : (Fin s → ℝ) → ℝ → ℝ` is jointly convex, even (`G (-y) (-a) = G y a`), continuous, and
`y ↦ exp(-G y a)` has Gaussian decay for every `a`, then `a ↦ ∫ y, exp(-G y a)` is maximized at `a = 0`! -/
lemma even_logconcave_max_at_zero {s : ℕ} {G : (Fin s → ℝ) → ℝ → ℝ}
    (hG_even : ∀ y a, G (-y) (-a) = G y a)
    (hG_mid : ∀ y₁ y₂ a₁ a₂, G ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) ((a₁ + a₂) / 2) ≤
      (G y₁ a₁ + G y₂ a₂) / 2)
    (hG_decay : ∀ a, HasGaussianDecay (fun y : Fin s → ℝ => Real.exp (-G y a))) (a : ℝ) :
    ∫ y : Fin s → ℝ, Real.exp (-G y a) ≤ ∫ y : Fin s → ℝ, Real.exp (-G y 0) := by
  have heven_int : ∫ y : Fin s → ℝ, Real.exp (-G y (-a)) = ∫ y : Fin s → ℝ, Real.exp (-G y a) := by
    have hneg := MeasureTheory.integral_neg_eq_self (fun y : Fin s → ℝ => Real.exp (-G y (-a))) volume
    rw [← hneg]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hG_even y a])
  have hpl := prekopa_leindler_nd (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (hG_decay a) (hG_decay (-a)) (hG_decay 0) fun y₁ y₂ => by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h0 : (a + -a) / 2 = 0 := by ring
      have hm := hG_mid y₁ y₂ a (-a)
      rw [h0] at hm
      have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h1]
      linarith
  rw [heven_int] at hpl
  have hpos := hasGaussianDecay_integral_pos (hG_decay a)
  have hself : (∫ y : Fin s → ℝ, Real.exp (-G y a)) ^ (1 - (1 / 2 : ℝ)) *
      (∫ y : Fin s → ℝ, Real.exp (-G y a)) ^ (1 / 2 : ℝ) = ∫ y : Fin s → ℝ, Real.exp (-G y a) := by
    rw [← Real.rpow_add hpos]; norm_num
  linarith

/-! ### Part 3: Fiber Minimization `e(y), F(y)` and Equation `(eq:derivative)` (Section 4.2) -/

/-- Continuous linear map `v ↦ dotProduct g v` on `Fin n → ℝ`. -/
noncomputable def dotCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => dotProduct g v
      map_add' := fun u v => dotProduct_add g u v
      map_smul' := fun r v => by simp [dotProduct_smul] }

@[simp] lemma dotCLM_apply {n : ℕ} (g v : Fin n → ℝ) : dotCLM g v = dotProduct g v := rfl

/-- Continuous linear map `v ↦ A *ᵥ v` on `Fin k → ℝ → Fin m → ℝ`. -/
noncomputable def mulVecCLM {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

@[simp] lemma mulVecCLM_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    mulVecCLM A v = A.mulVec v := rfl

/-- Fundamental theorem of calculus for `f : (Fin m → ℝ) → ℝ` with continuous gradient `gradF`:
`f (x + v) - f x = ∫ t in 0..1, dotProduct (gradF (x + t • v)) v`. -/
lemma fun_sub_eq_integral_dot_grad {m : ℕ} {f : (Fin m → ℝ) → ℝ} {gradF : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∀ x, HasFDerivAt f (dotCLM (gradF x)) x) (hgrad_cont : Continuous gradF)
    (x v : Fin m → ℝ) :
    f (x + v) - f x = ∫ t in (0 : ℝ)..1, dotProduct (gradF (x + t • v)) v := by
  let g : ℝ → ℝ := fun t => f (x + t • v)
  let g' : ℝ → ℝ := fun t => dotProduct (gradF (x + t • v)) v
  have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    have h1 := ((hasDerivAt_id' t).smul_const v)
    simpa using (hasDerivAt_const t x).fun_add h1
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ => by
    have hc := (hf (x + t • v)).comp_hasDerivAt t (hseg t)
    exact hc
  have hg'_cont : Continuous g' := by
    have h1 : Continuous (fun t : ℝ => gradF (x + t • v)) :=
      hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    unfold g' dotProduct
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hgd t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hg'_cont.intervalIntegrable 0 1)
  simpa [g] using hint.symm

/-- Fundamental theorem of calculus for `gradF : (Fin m → ℝ) → (Fin m → ℝ)` with continuous Hessian:
`dotProduct w (gradF (x + v) - gradF x) = ∫ t in 0..1, dotProduct w ((hessF (x + t • v)).mulVec v)`. -/
lemma dot_grad_sub_eq_integral_hess {m : ℕ}
    {gradF : (Fin m → ℝ) → (Fin m → ℝ)} {hessF : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hgrad : ∀ x, HasFDerivAt gradF (mulVecCLM (hessF x)) x) (hhess_cont : Continuous hessF)
    (x v w : Fin m → ℝ) :
    dotProduct w (gradF (x + v) - gradF x) =
      ∫ t in (0 : ℝ)..1, dotProduct w ((hessF (x + t • v)).mulVec v) := by
  let g : ℝ → ℝ := fun t => dotProduct w (gradF (x + t • v))
  let g' : ℝ → ℝ := fun t => dotProduct w ((hessF (x + t • v)).mulVec v)
  have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const v)
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ => by
    have h1 := (hgrad (x + t • v)).comp_hasDerivAt t (hseg t)
    have h2 := (dotCLM w).hasFDerivAt.comp_hasDerivAt t h1
    exact h2
  have hg'_cont : Continuous g' := by
    have h1 : Continuous (fun t : ℝ => hessF (x + t • v)) :=
      hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    unfold g' dotProduct Matrix.mulVec
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hgd t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hg'_cont.intervalIntegrable 0 1)
  have hsub : g 1 - g 0 = dotProduct w (gradF (x + v) - gradF x) := by
    simp only [g, one_smul, zero_smul, add_zero, dotProduct_sub]
  linarith

/-- Second-order Taylor bounds on `f` from uniform Hessian bounds `m₀ I ⪯ hessF ⪯ M₀ I` on `H`! -/
lemma strong_convex_taylor_bounds {m : ℕ} {H : Submodule ℝ (Fin m → ℝ)}
    {f : (Fin m → ℝ) → ℝ} {gradF : (Fin m → ℝ) → (Fin m → ℝ)}
    {hessF : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {m₀ M₀ : ℝ}
    (hf : ∀ x, HasFDerivAt f (dotCLM (gradF x)) x)
    (hgrad : ∀ x, HasFDerivAt gradF (mulVecCLM (hessF x)) x)
    (hhess_cont : Continuous hessF)
    (hbounds : ∀ x ∈ H, ∀ v ∈ H,
      m₀ * dotProduct v v ≤ dotProduct v ((hessF x).mulVec v) ∧
      dotProduct v ((hessF x).mulVec v) ≤ M₀ * dotProduct v v)
    {x v : Fin m → ℝ} (hx : x ∈ H) (hv : v ∈ H) :
    (m₀ / 2) * dotProduct v v ≤ f (x + v) - f x - dotProduct (gradF x) v ∧
    f (x + v) - f x - dotProduct (gradF x) v ≤ (M₀ / 2) * dotProduct v v := by
  have hgrad_cont : Continuous gradF := continuous_iff_continuousAt.mpr fun z => (hgrad z).continuousAt
  have hftc := fun_sub_eq_integral_dot_grad hf hgrad_cont x v
  have hsub : f (x + v) - f x - dotProduct (gradF x) v =
      ∫ t in (0 : ℝ)..1, dotProduct v (gradF (x + t • v) - gradF x) := by
    rw [hftc]
    have hconst : dotProduct (gradF x) v = ∫ _t in (0 : ℝ)..1, dotProduct (gradF x) v := by simp
    rw [hconst, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [dotProduct_sub, dotProduct_comm v, dotProduct_comm v]
    · have h1 : Continuous (fun t : ℝ => gradF (x + t • v)) :=
        hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h2 : Continuous (fun t : ℝ => dotProduct (gradF (x + t • v)) v) := by
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1).mul continuous_const
      exact h2.intervalIntegrable 0 1
    · exact intervalIntegrable_const
  have hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      m₀ * t * dotProduct v v ≤ dotProduct v (gradF (x + t • v) - gradF x) ∧
      dotProduct v (gradF (x + t • v) - gradF x) ≤ M₀ * t * dotProduct v v := by
    intro t ht
    rw [dot_grad_sub_eq_integral_hess hgrad hhess_cont x (t • v) v]
    have hint_g : IntervalIntegrable (fun s : ℝ => dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v)))
        volume 0 1 := by
      have h1 : Continuous (fun s : ℝ => hessF (x + s • (t • v))) :=
        hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h2 : Continuous (fun s : ℝ => dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v))) := by
        unfold dotProduct Matrix.mulVec
        exact continuous_finsetSum _ fun i _ => continuous_const.mul
          (continuous_finsetSum _ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const))
      exact h2.intervalIntegrable 0 1
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        m₀ * t * dotProduct v v ≤ dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v)) ∧
        dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v)) ≤ M₀ * t * dotProduct v v := by
      intro s _
      have hmem : x + s • (t • v) ∈ H := H.add_mem hx (H.smul_mem s (H.smul_mem t hv))
      have hb := hbounds _ hmem v hv
      have hrew : dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v)) =
          t * dotProduct v ((hessF (x + s • (t • v))).mulVec v) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hrew]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
    constructor
    · calc m₀ * t * dotProduct v v = ∫ _s in (0 : ℝ)..1, (m₀ * t * dotProduct v v) := by simp
        _ ≤ ∫ s in (0 : ℝ)..1, dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v)) :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_g fun s hs => (hpt s hs).1
    · calc ∫ s in (0 : ℝ)..1, dotProduct v ((hessF (x + s • (t • v))).mulVec (t • v))
          ≤ ∫ _s in (0 : ℝ)..1, (M₀ * t * dotProduct v v) :=
            intervalIntegral.integral_mono_on zero_le_one hint_g intervalIntegrable_const fun s hs => (hpt s hs).2
        _ = M₀ * t * dotProduct v v := by simp
  have hint_t : IntervalIntegrable (fun t : ℝ => dotProduct v (gradF (x + t • v) - gradF x)) volume 0 1 := by
    have h1 : Continuous (fun t : ℝ => gradF (x + t • v) - gradF x) :=
      (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
    have h2 : Continuous (fun t : ℝ => dotProduct v (gradF (x + t • v) - gradF x)) := by
      unfold dotProduct; exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp h1)
    exact h2.intervalIntegrable 0 1
  have hint_lin : ∀ c : ℝ, ∫ t in (0 : ℝ)..1, c * t * dotProduct v v = (c / 2) * dotProduct v v := fun c => by
    have hrew : (fun t : ℝ => c * t * dotProduct v v) = fun t => (c * dotProduct v v) * t :=
      funext fun t => by ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have ht : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      rw [integral_id]; norm_num
    rw [ht]; ring
  rw [hsub]
  constructor
  · rw [← hint_lin m₀]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul continuous_id |>.mul continuous_const).intervalIntegrable 0 1) hint_t
      fun t ht => (hstep t ht).1
  · rw [← hint_lin M₀]
    exact intervalIntegral.integral_mono_on zero_le_one hint_t
      ((continuous_const.mul continuous_id |>.mul continuous_const).intervalIntegrable 0 1)
      fun t ht => (hstep t ht).2

/-- Euclidean orthogonal complement of `H'` inside `H` in `Fin m → ℝ`. -/
def euclidOrthComp {m : ℕ} (H' : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {v : Fin m → ℝ | ∀ h' ∈ H', dotProduct h' v = 0}
  add_mem' := fun ha hb h' hh' => by rw [dotProduct_add, ha h' hh', hb h' hh', add_zero]
  zero_mem' := fun h' _ => by simp
  smul_mem' := fun r _ ha h' hh' => by rw [dotProduct_smul, ha h' hh', smul_zero]

/-- Orthogonal splitting `H = H' ⊕ (H ⊓ H'ᗮ)` with orthonormal basis matrices `W` (`H'`) and
`U` (`H ⊓ H'ᗮ`), so `Uᵀ U = 1`, `Wᵀ W = 1`, `Wᵀ U = 0`, and every `h ∈ H` is uniquely `U y + W w`. -/
lemma subspace_orth_split {m : ℕ} {H' H : Submodule ℝ (Fin m → ℝ)} (hH'H : H' ≤ H) :
    let Horth := H ⊓ euclidOrthComp H'
    let U := subspaceBasisMat Horth
    let W := subspaceBasisMat H'
    Uᵀ * U = 1 ∧ Wᵀ * W = 1 ∧ Wᵀ * U = 0 ∧
    (∀ y, U.mulVec y ∈ H) ∧ (∀ w, W.mulVec w ∈ H') ∧
    (∀ h ∈ H, ∃ y w, U.mulVec y + W.mulVec w = h) ∧
    Module.finrank ℝ Horth + Module.finrank ℝ H' = Module.finrank ℝ H := by
  intro Horth U W
  obtain ⟨hUU, hU_mem, hU_surj⟩ := subspaceBasisMat_orthonormal Horth
  obtain ⟨hWW, hW_mem, hW_surj⟩ := subspaceBasisMat_orthonormal H'
  have hWU : Wᵀ * U = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    have hWi : (fun r => W r i) ∈ H' := by
      have hcol : W.mulVec (Pi.single i 1) = fun r => W r i := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol]; exact hW_mem (Pi.single i 1)
    have hUj : (fun r => U r j) ∈ Horth := by
      have hcol : U.mulVec (Pi.single j 1) = fun r => U r j := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol]; exact hU_mem (Pi.single j 1)
    exact hUj.2 (fun r => W r i) hWi
  -- Orthogonal projection onto `H'` via `EuclideanSpace` gives `H = Horth ⊔ H'`!
  have hdecomp : ∀ h ∈ H, ∃ u ∈ Horth, ∃ v ∈ H', u + v = h := by
    intro h hhH
    let eE := EuclideanSpace.equiv (Fin m) ℝ
    let H'E : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.map eE.symm.toLinearMap H'
    have : CompleteSpace H'E := FiniteDimensional.complete ℝ H'E
    let vE : EuclideanSpace ℝ (Fin m) := H'E.starProjection (eE.symm h)
    let uE : EuclideanSpace ℝ (Fin m) := eE.symm h - vE
    let v : Fin m → ℝ := eE vE
    let u : Fin m → ℝ := eE uE
    have hvH' : v ∈ H' := by
      have hv_mem : vE ∈ H'E := Submodule.starProjection_apply_mem H'E (eE.symm h)
      rcases Submodule.mem_map.mp hv_mem with ⟨v₀, hv₀, hEq⟩
      have : v = v₀ := by dsimp only [v]; rw [← hEq]; exact eE.apply_symm_apply v₀
      rwa [this]
    have huv : u + v = h := by
      ext i; simp only [u, v, uE, Pi.add_apply, map_sub]
      have hadd : (eE (eE.symm h) - eE vE) i + eE vE i = eE (eE.symm h) i := by simp
      rw [hadd]; exact congrFun (eE.apply_symm_apply h) i
    have huH : u ∈ H := by
      have : u = h - v := by ext i; have := congrFun huv i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
      rw [this]; exact H.sub_mem hhH (hH'H hvH')
    have huOrth : u ∈ euclidOrthComp H' := by
      intro h' hh'
      have horth : uE ∈ H'Eᗮ := Submodule.sub_starProjection_mem_orthogonal (eE.symm h)
      have h0 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (eE.symm h') uE = 0 :=
        (Submodule.mem_orthogonal H'E uE).mp horth (eE.symm h') (Submodule.mem_map.mpr ⟨h', hh', rfl⟩)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct, u, eE, mul_comm] using h0
    exact ⟨u, ⟨huH, huOrth⟩, v, hvH', huv⟩
  have hsup : Horth ⊔ H' = H := by
    refine le_antisymm (sup_le inf_le_left hH'H) fun h hh => ?_
    obtain ⟨u, hu, v, hv, huv⟩ := hdecomp h hh
    rw [← huv]; exact Submodule.add_mem_sup hu hv
  have hinf : Horth ⊓ H' = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨⟨_, hvOrth⟩, hvH'⟩
    rw [Submodule.mem_bot]
    have h0 : dotProduct v v = 0 := hvOrth v hvH'
    ext i
    have hsq : ∑ j : Fin m, (v j) ^ 2 = 0 := by
      simpa [dotProduct, sq] using h0
    have hle : (v i) ^ 2 ≤ 0 := by
      rw [← hsq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    change v i = 0
    nlinarith [sq_nonneg (v i)]
  have hfr : Module.finrank ℝ Horth + Module.finrank ℝ H' = Module.finrank ℝ H := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Horth H'
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h.symm
  refine ⟨hUU, hWW, hWU, fun y => (hU_mem y).1, hW_mem, fun h hh => ?_, hfr⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hdecomp h hh
  obtain ⟨y, hy⟩ := hU_surj u hu
  obtain ⟨w, hw⟩ := hW_surj v hv
  exact ⟨y, w, by rw [hy, hw, huv]⟩

/-- **Section 4.2 Fiber Minimization & Equation `(eq:derivative)` (`fiberMin_derivative`)**:
Given `H' ≤ H ≤ ℝ^m` (`U` orthonormal basis for `H ⊓ H'ᗮ`, `W` for `H'`), and an even `C²` cost `f`
with uniform Hessian bounds `0 < m₀ I ⪯ f''(e) ⪯ M₀ I` on `H`, there exist fiber minimizers
`e(y) = U y + W w*(y) ∈ H` and reduced potential `F(y) = f(e(y))` (`y : Fin s → ℝ`) such that:
1. `e` is odd (`e(-y) = -e(y)`), `F` is even (`F(-y) = F(y)`), and `F(y) = min_{w} f(U y + W w)`;
2. `e` is `C¹` with Jacobian `J(y) = (1 - P(H', B) B) U` (`B = hessF (e y)`),
   `F` is `C²` with gradient `∇F(y) = Uᵀ ∇f(e(y))` and symmetric Hessian `F''(y) = J(y)ᵀ B J(y)`;
3. `m₀ I ⪯ F''(y) ⪯ M₀ I` for every `y`;
4. **Equation `(eq:derivative)`**: `J(y) (F''(y))⁻¹ J(y)ᵀ = P(H, B) - P(H', B)`! -/
theorem fiberMin_derivative {m : ℕ} {H' H : Submodule ℝ (Fin m → ℝ)} (hH'H : H' ≤ H)
    {f : (Fin m → ℝ) → ℝ} {gradF : (Fin m → ℝ) → (Fin m → ℝ)}
    {hessF : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : m₀ ≤ M₀)
    (hf_even : ∀ x, f (-x) = f x)
    (hf_deriv : ∀ x, HasFDerivAt f (dotCLM (gradF x)) x)
    (hgrad_deriv : ∀ x, HasFDerivAt gradF (mulVecCLM (hessF x)) x)
    (hhess_cont : Continuous hessF)
    (hhess_herm : ∀ x, (hessF x).IsHermitian)
    (hhess_bounds : ∀ x ∈ H, ∀ v ∈ H,
      m₀ * dotProduct v v ≤ dotProduct v ((hessF x).mulVec v) ∧
      dotProduct v ((hessF x).mulVec v) ≤ M₀ * dotProduct v v) :
    let Horth := H ⊓ euclidOrthComp H'
    let U := subspaceBasisMat Horth
    let W := subspaceBasisMat H'
    let s := Module.finrank ℝ Horth
    ∃ (e : (Fin s → ℝ) → (Fin m → ℝ)) (F : (Fin s → ℝ) → ℝ)
      (gradRed : (Fin s → ℝ) → (Fin s → ℝ))
      (J : (Fin s → ℝ) → Matrix (Fin m) (Fin s) ℝ)
      (hessRed : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ),
      (∀ y, e y ∈ H ∧ Uᵀ.mulVec (e y) = y ∧ F y = f (e y)) ∧
      (∀ y w, F y ≤ f (U.mulVec y + W.mulVec w)) ∧
      (∀ y, e (-y) = -e y ∧ F (-y) = F y) ∧
      (∀ y, Wᵀ.mulVec (gradF (e y)) = 0) ∧
      (∀ y, HasFDerivAt e (mulVecCLM (J y)) y) ∧
      (∀ y, HasFDerivAt F (dotCLM (gradRed y)) y) ∧
      (∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y) ∧
      Continuous hessRed ∧
      (∀ y, (hessRed y).IsHermitian) ∧
      (∀ y, gradRed y = Uᵀ.mulVec (gradF (e y))) ∧
      (∀ y, J y = (1 - restrictedInv H' (hessF (e y)) * hessF (e y)) * U) ∧
      (∀ y, hessRed y = (J y)ᵀ * hessF (e y) * J y) ∧
      (∀ y a, m₀ * dotProduct a a ≤ dotProduct a ((hessRed y).mulVec a) ∧
              dotProduct a ((hessRed y).mulVec a) ≤ M₀ * dotProduct a a) ∧
      (∀ y, J y * (hessRed y)⁻¹ * (J y)ᵀ =
        restrictedInv H (hessF (e y)) - restrictedInv H' (hessF (e y))) := by
  intro Horth U W s
  let k := Module.finrank ℝ H'
  obtain ⟨hUU, hWW, hWU, hU_mem, hW_mem, hHW_surj, _⟩ := subspace_orth_split hH'H
  have hUW : Uᵀ * W = 0 := by
    have h := congrArg Matrix.transpose hWU
    simpa [Matrix.transpose_mul] using h
  have hgrad_cont : Continuous gradF := continuous_iff_continuousAt.mpr fun z => (hgrad_deriv z).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf_deriv z).continuousAt
  -- Evenness of `f` implies oddness of `gradF`: `gradF (-x) = -gradF x`!
  have hgrad_odd : ∀ x, gradF (-x) = -gradF x := fun x => by
    have h1 : HasFDerivAt (fun z => f (-z))
        ((dotCLM (gradF (-x))).comp (-ContinuousLinearMap.id ℝ (Fin m → ℝ))) x :=
      (hf_deriv (-x)).comp x (hasFDerivAt_id x).neg
    have h2 : (fun z => f (-z)) = f := funext hf_even
    rw [h2] at h1
    have hEq := (hf_deriv x).unique h1
    ext i
    have hi := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hEq
    simp only [dotCLM_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, dotProduct, Pi.single_apply, mul_neg, mul_ite, mul_one,
      mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.neg_apply] at hi
    rw [Pi.neg_apply]; linarith
  have hdot_W : ∀ w : Fin k → ℝ, dotProduct (W.mulVec w) (W.mulVec w) = dotProduct w w := fun w => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
  have hdot_U : ∀ y : Fin s → ℝ, dotProduct (U.mulVec y) (U.mulVec y) = dotProduct y y := fun y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hex_min : ∀ y : Fin s → ℝ, ∃ w : Fin k → ℝ,
      (∀ w' : Fin k → ℝ, f (U.mulVec y + W.mulVec w) ≤ f (U.mulVec y + W.mulVec w')) ∧
      Wᵀ.mulVec (gradF (U.mulVec y + W.mulVec w)) = 0 := by
    intro y
    let φ : (Fin k → ℝ) → ℝ := fun w => f (U.mulVec y + W.mulVec w)
    have hφ_cont : Continuous φ := hf_cont.comp (continuous_const.add (mulVecCLM W).continuous)
    let g0 : Fin k → ℝ := Wᵀ.mulVec (gradF (U.mulVec y))
    have hcoerc : ∀ w : Fin k → ℝ,
        φ 0 + dotProduct g0 w + (m₀ / 2) * dotProduct w w ≤ φ w := fun w => by
      have htb := (strong_convex_taylor_bounds hf_deriv hgrad_deriv hhess_cont hhess_bounds
        (hU_mem y) (hH'H (hW_mem w))).1
      have hdot : dotProduct (gradF (U.mulVec y)) (W.mulVec w) = dotProduct g0 w := by
        dsimp only [g0]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hdot_W w, hdot] at htb
      dsimp only [φ]; simp only [Matrix.mulVec_zero, add_zero]; linarith
    -- Take closed ball `‖w‖ ≤ R` (in sup-norm `Pi.norm_def`, `‖w‖_∞^2 ≤ dotProduct w w ≤ k ‖w‖_∞^2`)!
    let R : ℝ := max 1 (2 * (∑ i : Fin k, |g0 i|) / m₀ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨w, hwB, hw_min⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hφ_cont.continuousOn
    have hglob : ∀ w' : Fin k → ℝ, φ w ≤ φ w' := by
      intro w'
      by_cases hmem : w' ∈ Metric.closedBall (0 : Fin k → ℝ) R
      · exact hw_min hmem
      · have hgt : R < ‖w'‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        have hdot_ge : ‖w'‖ ^ 2 ≤ dotProduct w' w' := by
          by_cases hk0 : k = 0
          · have hw0 : w' = 0 := funext fun i => (hk0 ▸ i).elim0
            subst hw0; simp
          · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin k => |w' i|)
            have hnorm_le : ‖w'‖ ≤ |w' i₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by
              rw [Real.norm_eq_abs, ← hi₀]; exact Finset.le_sup' (fun j : Fin k => |w' j|) (Finset.mem_univ i)
            have hsq : ‖w'‖ ^ 2 ≤ (w' i₀) ^ 2 := by
              rw [← sq_abs (w' i₀)]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            have hle : (w' i₀) ^ 2 ≤ dotProduct w' w' := by
              unfold dotProduct
              have : (w' i₀) ^ 2 = w' i₀ * w' i₀ := sq _
              rw [this]
              exact Finset.single_le_sum (fun j _ => mul_self_nonneg (w' j)) (Finset.mem_univ i₀)
            exact hsq.trans hle
        have hdot_g0 : |dotProduct g0 w'| ≤ (∑ i : Fin k, |g0 i|) * ‖w'‖ := by
          unfold dotProduct
          calc |∑ i : Fin k, g0 i * w' i| ≤ ∑ i : Fin k, |g0 i * w' i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin k, |g0 i| * ‖w'‖ := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w' i) (abs_nonneg _)
            _ = (∑ i : Fin k, |g0 i|) * ‖w'‖ := (Finset.sum_mul ..).symm
        have hR_ge : 2 * (∑ i : Fin k, |g0 i|) / m₀ + 1 ≤ R := le_max_right _ _
        have hquad : (∑ i : Fin k, |g0 i|) * ‖w'‖ ≤ (m₀ / 2) * ‖w'‖ ^ 2 := by
          have h1 : 2 * (∑ i : Fin k, |g0 i|) ≤ m₀ * ‖w'‖ := by
            have : 2 * (∑ i : Fin k, |g0 i|) / m₀ ≤ ‖w'‖ := by linarith
            linarith [(div_le_iff₀ hm₀).mp this]
          nlinarith [norm_nonneg w']
        have h0_le : φ 0 ≤ φ w' := by
          have hlo := (abs_le.mp hdot_g0).1
          nlinarith [hcoerc w']
        exact (hw_min (Metric.mem_closedBall_self hR_pos.le)).trans h0_le
    have hstat : Wᵀ.mulVec (gradF (U.mulVec y + W.mulVec w)) = 0 := by
      ext i
      let ei : Fin k → ℝ := Pi.single i (1 : ℝ)
      let ψ : ℝ → ℝ := fun t => φ (w + t • ei)
      have hmin0 : IsLocalMin ψ 0 := Filter.eventually_of_mem Filter.univ_mem fun t _ => by
        simpa [ψ] using hglob (w + t • ei)
      have hψ_deriv : HasDerivAt ψ (dotProduct (gradF (U.mulVec y + W.mulVec w)) (W.mulVec ei)) 0 := by
        have hseg : HasDerivAt (fun t : ℝ => (U.mulVec y + W.mulVec w) + t • W.mulVec ei) (W.mulVec ei) (0 : ℝ) :=
          ((hasDerivAt_const (0 : ℝ) (U.mulVec y + W.mulVec w)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).smul_const (W.mulVec ei))).congr_deriv (by simp)
        have hψ_eq : ψ = fun t : ℝ => f ((U.mulVec y + W.mulVec w) + t • W.mulVec ei) :=
          funext fun t => by dsimp only [ψ, φ]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
        rw [hψ_eq]
        have hc := (hf_deriv ((U.mulVec y + W.mulVec w) + (0 : ℝ) • W.mulVec ei)).comp_hasDerivAt (0 : ℝ) hseg
        rw [zero_smul, add_zero, dotCLM_apply] at hc
        exact hc
      have h0 := hmin0.hasDerivAt_eq_zero hψ_deriv
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
      simpa [ei, dotProduct, Pi.single_apply] using h0
    exact ⟨w, hglob, hstat⟩
  choose wStar hwStar_min hwStar_stat using hex_min
  -- Uniqueness of stationary point (strong convexity) ⇒ oddness `wStar (-y) = -wStar y`!
  have hwStar_uniq : ∀ (y : Fin s → ℝ) (w : Fin k → ℝ),
      Wᵀ.mulVec (gradF (U.mulVec y + W.mulVec w)) = 0 → w = wStar y := by
    intro y w hw
    let d : Fin k → ℝ := w - wStar y
    have hdiff0 : dotProduct (W.mulVec d) (gradF (U.mulVec y + W.mulVec w) - gradF (U.mulVec y + W.mulVec (wStar y))) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
        hw, hwStar_stat y, sub_self, zero_dotProduct]
    have hadd : U.mulVec y + W.mulVec w = (U.mulVec y + W.mulVec (wStar y)) + W.mulVec d := by
      dsimp only [d]; rw [Matrix.mulVec_sub]; abel
    rw [hadd, dot_grad_sub_eq_integral_hess hgrad_deriv hhess_cont _ (W.mulVec d) (W.mulVec d)] at hdiff0
    have hint_g : IntervalIntegrable (fun t : ℝ => dotProduct (W.mulVec d)
        ((hessF ((U.mulVec y + W.mulVec (wStar y)) + t • W.mulVec d)).mulVec (W.mulVec d))) volume 0 1 := by
      have h1 : Continuous (fun t : ℝ => hessF ((U.mulVec y + W.mulVec (wStar y)) + t • W.mulVec d)) :=
        hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h2 : Continuous (fun t : ℝ => dotProduct (W.mulVec d)
          ((hessF ((U.mulVec y + W.mulVec (wStar y)) + t • W.mulVec d)).mulVec (W.mulVec d))) := by
        unfold dotProduct Matrix.mulVec
        exact continuous_finsetSum _ fun i _ => continuous_const.mul
          (continuous_finsetSum _ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const))
      exact h2.intervalIntegrable 0 1
    have hge : m₀ * dotProduct d d ≤ 0 := by
      rw [← hdiff0]
      calc m₀ * dotProduct d d = ∫ _t in (0 : ℝ)..1, m₀ * dotProduct d d := by simp
        _ ≤ ∫ t in (0 : ℝ)..1, dotProduct (W.mulVec d)
              ((hessF ((U.mulVec y + W.mulVec (wStar y)) + t • W.mulVec d)).mulVec (W.mulVec d)) :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_g fun t _ => by
              have hmem : (U.mulVec y + W.mulVec (wStar y)) + t • W.mulVec d ∈ H :=
                H.add_mem (H.add_mem (hU_mem y) (hH'H (hW_mem _))) (H.smul_mem t (hH'H (hW_mem d)))
              simpa [hdot_W d] using (hhess_bounds _ hmem (W.mulVec d) (hH'H (hW_mem d))).1
    have hd0 : dotProduct d d ≤ 0 := by nlinarith
    ext i
    have hle : (d i) ^ 2 ≤ 0 := by
      have : (d i) ^ 2 ≤ dotProduct d d := by
        unfold dotProduct; rw [sq]
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
      linarith
    have hdi : d i = 0 := by nlinarith [sq_nonneg (d i)]
    dsimp only [d] at hdi; simp only [Pi.sub_apply] at hdi; linarith
  let e : (Fin s → ℝ) → (Fin m → ℝ) := fun y => U.mulVec y + W.mulVec (wStar y)
  let F : (Fin s → ℝ) → ℝ := fun y => f (e y)
  have he_odd : ∀ y, e (-y) = -e y := fun y => by
    have hstat_neg : Wᵀ.mulVec (gradF (U.mulVec (-y) + W.mulVec (-wStar y))) = 0 := by
      have harg : U.mulVec (-y) + W.mulVec (-wStar y) = -e y := by
        dsimp only [e]; rw [Matrix.mulVec_neg, Matrix.mulVec_neg]; abel
      rw [harg, hgrad_odd, Matrix.mulVec_neg, hwStar_stat y, neg_zero]
    have hw_neg : wStar (-y) = -wStar y := (hwStar_uniq (-y) (-wStar y) hstat_neg).symm
    dsimp only [e]; rw [hw_neg, Matrix.mulVec_neg, Matrix.mulVec_neg]; abel
  -- Step 2: Global Lipschitz bound on `wStar` (and hence `e`)!
  have hwStar_lip : ∀ y₁ y₂ : Fin s → ℝ,
      dotProduct (wStar y₂ - wStar y₁) (wStar y₂ - wStar y₁) ≤
        (M₀ / m₀) ^ 2 * dotProduct (y₂ - y₁) (y₂ - y₁) := by
    intro y₁ y₂
    let Δy := y₂ - y₁
    let Δw := wStar y₂ - wStar y₁
    let Δe := U.mulVec Δy + W.mulVec Δw
    have he2 : e y₂ = e y₁ + Δe := by
      dsimp only [e, Δe, Δy, Δw]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
    have h0 : dotProduct (W.mulVec Δw) (gradF (e y₂) - gradF (e y₁)) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
        hwStar_stat y₂, hwStar_stat y₁, sub_self, zero_dotProduct]
    rw [he2, dot_grad_sub_eq_integral_hess hgrad_deriv hhess_cont (e y₁) Δe (W.mulVec Δw)] at h0
    -- Split `Δe = U Δy + W Δw` inside the integral and apply Cauchy–Schwarz to each `t ∈ [0, 1]`!
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∫ t in (0 : ℝ)..1, hessF (e y₁ + t • Δe) i j
    have hint_ij : ∀ i j : Fin m, IntervalIntegrable (fun t : ℝ => hessF (e y₁ + t • Δe) i j) volume 0 1 := fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp
        (hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))).intervalIntegrable 0 1)
    have hA_quad : ∀ u v : Fin m → ℝ,
        dotProduct u (A.mulVec v) = ∫ t in (0 : ℝ)..1, dotProduct u ((hessF (e y₁ + t • Δe)).mulVec v) := by
      intro u v
      have hcont_i : ∀ i : Fin m, Continuous (fun t : ℝ => u i * ∑ j : Fin m, hessF (e y₁ + t • Δe) i j * v j) := fun i =>
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          (((continuous_apply j).comp ((continuous_apply i).comp
            (hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))).mul continuous_const))
      have h1 : ∀ i : Fin m, u i * ∑ j : Fin m, (∫ t in (0 : ℝ)..1, hessF (e y₁ + t • Δe) i j) * v j =
          ∫ t in (0 : ℝ)..1, u i * ∑ j : Fin m, hessF (e y₁ + t • Δe) i j * v j := fun i => by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_finsetSum fun j _ => (hint_ij i j).mul_const (v j)]
        exact Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const (v j) _).symm
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      rw [← intervalIntegral.integral_finsetSum fun i _ => (hcont_i i).intervalIntegrable 0 1]
    have hA_herm : A.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have := congrFun (congrFun (hhess_herm (e y₁ + t • Δe)).eq i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using this
    have hA_bounds : ∀ v ∈ H, m₀ * dotProduct v v ≤ dotProduct v (A.mulVec v) ∧
        dotProduct v (A.mulVec v) ≤ M₀ * dotProduct v v := fun v hv => by
      rw [hA_quad v v]
      have hint_v : IntervalIntegrable (fun t : ℝ => dotProduct v ((hessF (e y₁ + t • Δe)).mulVec v)) volume 0 1 := by
        have hcont_v : Continuous (fun t : ℝ => dotProduct v ((hessF (e y₁ + t • Δe)).mulVec v)) := by
          have h1 : Continuous (fun t : ℝ => hessF (e y₁ + t • Δe)) :=
            hhess_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const))
        exact hcont_v.intervalIntegrable 0 1
      have hmem : ∀ t : ℝ, e y₁ + t • Δe ∈ H := fun t =>
        H.add_mem (H.add_mem (hU_mem y₁) (hH'H (hW_mem _)))
          (H.smul_mem t (H.add_mem (hU_mem Δy) (hH'H (hW_mem Δw))))
      constructor
      · calc m₀ * dotProduct v v = ∫ _t in (0 : ℝ)..1, m₀ * dotProduct v v := by simp
          _ ≤ ∫ t in (0 : ℝ)..1, dotProduct v ((hessF (e y₁ + t • Δe)).mulVec v) :=
              intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_v fun t _ =>
                (hhess_bounds _ (hmem t) v hv).1
      · calc ∫ t in (0 : ℝ)..1, dotProduct v ((hessF (e y₁ + t • Δe)).mulVec v)
            ≤ ∫ _t in (0 : ℝ)..1, M₀ * dotProduct v v :=
              intervalIntegral.integral_mono_on zero_le_one hint_v intervalIntegrable_const fun t _ =>
                (hhess_bounds _ (hmem t) v hv).2
          _ = M₀ * dotProduct v v := by simp
    have hA0 : dotProduct (W.mulVec Δw) (A.mulVec (U.mulVec Δy)) +
        dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) = 0 := by
      rw [← dotProduct_add, ← Matrix.mulVec_add, hA_quad, h0]
    -- Cauchy–Schwarz for symmetric PSD bilinear form `A` on `H`: `(uᵀ A v)^2 ≤ (uᵀ A u)(vᵀ A v)`!
    have hcs : (dotProduct (W.mulVec Δw) (A.mulVec (U.mulVec Δy))) ^ 2 ≤
        dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) *
          dotProduct (U.mulVec Δy) (A.mulVec (U.mulVec Δy)) := by
      let u := W.mulVec Δw; let v := U.mulVec Δy
      have huH : u ∈ H := hH'H (hW_mem Δw)
      have hvH : v ∈ H := hU_mem Δy
      have hsym : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
          hA_herm.eq, dotProduct_comm]
      have hnn : ∀ r : ℝ, 0 ≤ dotProduct (u + r • v) (A.mulVec (u + r • v)) := fun r => by
        have h1 := (hA_bounds (u + r • v) (H.add_mem huH (H.smul_mem r hvH))).1
        have hdot_nn : 0 ≤ dotProduct (u + r • v) (u + r • v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        nlinarith
      have hquad : ∀ r : ℝ, 0 ≤ dotProduct u (A.mulVec u) + 2 * r * dotProduct u (A.mulVec v) +
          r ^ 2 * dotProduct v (A.mulVec v) := fun r => by
        have h1 := hnn r
        have hexp : dotProduct (u + r • v) (A.mulVec (u + r • v)) =
            dotProduct u (A.mulVec u) + 2 * r * dotProduct u (A.mulVec v) + r ^ 2 * dotProduct v (A.mulVec v) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsym]
          simp only [smul_eq_mul]; ring
        linarith
      let a := dotProduct v (A.mulVec v)
      let b := dotProduct u (A.mulVec v)
      let c := dotProduct u (A.mulVec u)
      by_cases ha0 : a = 0
      · have hq := fun r => hquad r
        have hb0 : b = 0 := by
          by_contra hne
          have h := hq (-c / (2 * b) - 1 / (2 * b))
          have h1 : 2 * (-c / (2 * b) - 1 / (2 * b)) * b = -(c + 1) := by field_simp; ring
          have : a = 0 := ha0
          nlinarith
        dsimp only [a, b] at ha0 hb0
        rw [hb0, ha0]; norm_num
      · have ha_pos : 0 < a := lt_of_le_of_ne (by
          have h1 := (hA_bounds v hvH).1
          have hdot_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
          nlinarith) (Ne.symm ha0)
        have h := hquad (-b / a)
        have hmul := mul_nonneg h ha_pos.le
        have hrew : (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) * a = c * a - b ^ 2 := by field_simp; ring
        rw [hrew] at hmul; linarith
    have hAw : m₀ * dotProduct Δw Δw ≤ dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) := by
      simpa [hdot_W Δw] using (hA_bounds (W.mulVec Δw) (hH'H (hW_mem Δw))).1
    have hAu : dotProduct (U.mulVec Δy) (A.mulVec (U.mulVec Δy)) ≤ M₀ * dotProduct Δy Δy := by
      simpa [hdot_U Δy] using (hA_bounds (U.mulVec Δy) (hU_mem Δy)).2
    have hsq_eq : (dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw))) ^ 2 ≤
        dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) * (M₀ * dotProduct Δy Δy) := by
      have heq : dotProduct (W.mulVec Δw) (A.mulVec (U.mulVec Δy)) =
          -dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) := by linarith
      rw [heq, neg_sq] at hcs
      have hnn : 0 ≤ dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) := by
        have hdot_nn : 0 ≤ dotProduct Δw Δw := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        nlinarith
      exact hcs.trans (mul_le_mul_of_nonneg_left hAu hnn)
    have hAw_le : dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) ≤ M₀ * dotProduct Δy Δy := by
      by_cases h0' : dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) = 0
      · rw [h0']; have : 0 ≤ dotProduct Δy Δy := Finset.sum_nonneg fun i _ => mul_self_nonneg _; nlinarith
      · have hpos : 0 < dotProduct (W.mulVec Δw) (A.mulVec (W.mulVec Δw)) := by
          have : 0 ≤ dotProduct Δw Δw := Finset.sum_nonneg fun i _ => mul_self_nonneg _
          exact lt_of_le_of_ne (by nlinarith) (Ne.symm h0')
        nlinarith
    have h1 : m₀ * dotProduct Δw Δw ≤ M₀ * dotProduct Δy Δy := hAw.trans hAw_le
    have hM_ge : m₀ ^ 2 ≤ M₀ ^ 2 := by nlinarith
    have hdot_nn : 0 ≤ dotProduct Δy Δy := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hdiv : dotProduct Δw Δw ≤ (M₀ / m₀) * dotProduct Δy Δy := by
      have := (le_div_iff₀ hm₀).mpr (show dotProduct Δw Δw * m₀ ≤ M₀ * dotProduct Δy Δy by linarith)
      linarith [show (M₀ * dotProduct Δy Δy) / m₀ = (M₀ / m₀) * dotProduct Δy Δy by ring]
    have hge1 : 1 ≤ M₀ / m₀ := (one_le_div hm₀).mpr hM₀
    have hsq : M₀ / m₀ ≤ (M₀ / m₀) ^ 2 := by nlinarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hsq hdot_nn)
  -- Step 3: Exact Jacobian `J(y)` and Hessian `hessRed(y)` formulas!
  let BOf : (Fin s → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun y => hessF (e y)
  have hB_pdH : ∀ y, PosDefOn H (BOf y) := fun y =>
    ⟨hhess_herm (e y), fun h hhH hh0 => by
      have hpos : 0 < dotProduct h h := by
        by_contra hle; push Not at hle
        apply hh0; ext i
        have hi : (h i) ^ 2 ≤ 0 := (by unfold dotProduct; rw [sq]; exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i) : (h i) ^ 2 ≤ dotProduct h h).trans hle
        change h i = 0
        nlinarith [sq_nonneg (h i)]
      have hb := (hhess_bounds (e y) (H.add_mem (hU_mem y) (hH'H (hW_mem _))) h hhH).1
      nlinarith⟩
  have hB_pdH' : ∀ y, PosDefOn H' (BOf y) := fun y => ⟨(hB_pdH y).1, fun h hh => (hB_pdH y).2 h (hH'H hh)⟩
  let L : (Fin s → ℝ) → Matrix (Fin k) (Fin s) ℝ := fun y =>
    -((Wᵀ * BOf y * W)⁻¹ * (Wᵀ * BOf y * U))
  let J : (Fin s → ℝ) → Matrix (Fin m) (Fin s) ℝ := fun y =>
    (1 - restrictedInv H' (BOf y) * BOf y) * U
  have hJ_eq_UW : ∀ y, J y = U + W * L y := fun y => by
    dsimp only [J, L, restrictedInv]
    change (1 - W * (Wᵀ * BOf y * W)⁻¹ * Wᵀ * BOf y) * U = U + W * (-((Wᵀ * BOf y * W)⁻¹ * (Wᵀ * BOf y * U)))
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_neg]
    simp only [Matrix.mul_assoc, sub_eq_add_neg]
  -- Direct `HasFDerivAt wStar (mulVecCLM (L y)) y` (15 lines, NO IFT boilerplate!)
  have hwStar_deriv : ∀ y, HasFDerivAt wStar (mulVecCLM (L y)) y := by
    intro y
    let B := BOf y
    let Mw : Matrix (Fin k) (Fin k) ℝ := Wᵀ * B * W
    have hMw_pd : Mw.PosDef := restrictedInv_inner_posDef (hB_pdH' y)
    have hMw_unit : IsUnit Mw.det := isUnit_iff_ne_zero.mpr hMw_pd.det_pos.ne'
    have hMw_inv : Mw⁻¹ * Mw = 1 := Matrix.nonsing_inv_mul Mw hMw_unit
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    -- Show `‖wStar (y + h) - wStar y - L y *ᵥ h‖ = o(‖h‖)` via `HasFDerivAt gradF (mulVecCLM B) (e y)`!
    have hgrad_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hgrad_deriv (e y))
    have hlin_Lip : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ h : Fin s → ℝ, ‖e (y + h) - e y‖ ≤ C₁ * ‖h‖ := by
      -- Bound `‖U h + W (wStar (y + h) - wStar y)‖` in sup norm via `hwStar_lip`!
      let Cw : ℝ := (M₀ / m₀) * Real.sqrt (s : ℝ)
      have hCw_nn : 0 ≤ Cw := mul_nonneg (div_nonneg (hm₀.le.trans hM₀) hm₀.le) (Real.sqrt_nonneg _)
      have hw_sup : ∀ h : Fin s → ℝ, ‖wStar (y + h) - wStar y‖ ≤ Cw * ‖h‖ := fun h => by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCw_nn (norm_nonneg h))).mpr fun i => ?_
        have hsq_i : (wStar (y + h) i - wStar y i) ^ 2 ≤ dotProduct (wStar (y + h) - wStar y) (wStar (y + h) - wStar y) := by
          unfold dotProduct
          have hterm : (wStar (y + h) i - wStar y i) ^ 2 = (wStar (y + h) - wStar y) i * (wStar (y + h) - wStar y) i := by
            simp only [Pi.sub_apply, sq]
          rw [hterm]
          exact Finset.single_le_sum (f := fun j => (wStar (y + h) - wStar y) j * (wStar (y + h) - wStar y) j)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have hdot_h : dotProduct h h ≤ (s : ℝ) * ‖h‖ ^ 2 := by
          unfold dotProduct
          calc ∑ j : Fin s, h j * h j ≤ ∑ _j : Fin s, ‖h‖ ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h j) 2
            _ = (s : ℝ) * ‖h‖ ^ 2 := by simp [s]
        have h1 := (hsq_i.trans (by simpa [add_sub_cancel_left] using hwStar_lip y (y + h))).trans
          (mul_le_mul_of_nonneg_left hdot_h (sq_nonneg _))
        have h2 : (wStar (y + h) i - wStar y i) ^ 2 ≤ (Cw * ‖h‖) ^ 2 := by
          dsimp only [Cw]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have habs : |wStar (y + h) i - wStar y i| ^ 2 ≤ (Cw * ‖h‖) ^ 2 := by simpa [sq_abs] using h2
        nlinarith [abs_nonneg (wStar (y + h) i - wStar y i), mul_nonneg hCw_nn (norm_nonneg h)]
      refine ⟨‖mulVecCLM U‖ + ‖mulVecCLM W‖ * Cw + 1,
        add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCw_nn)) zero_lt_one,
        fun h => ?_⟩
      have hdiff : e (y + h) - e y = (mulVecCLM U) h + (mulVecCLM W) (wStar (y + h) - wStar y) := by
        dsimp only [e]; simp only [mulVecCLM_apply, Matrix.mulVec_add, Matrix.mulVec_sub]; abel
      rw [hdiff]
      calc ‖(mulVecCLM U) h + (mulVecCLM W) (wStar (y + h) - wStar y)‖
          ≤ ‖(mulVecCLM U) h‖ + ‖(mulVecCLM W) (wStar (y + h) - wStar y)‖ := norm_add_le _ _
        _ ≤ ‖mulVecCLM U‖ * ‖h‖ + ‖mulVecCLM W‖ * (Cw * ‖h‖) :=
            add_le_add ((mulVecCLM U).le_opNorm h)
              (((mulVecCLM W).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw_sup h) (norm_nonneg _)))
        _ ≤ (‖mulVecCLM U‖ + ‖mulVecCLM W‖ * Cw + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hlin_Lip
    rw [Asymptotics.isLittleO_iff] at hgrad_o ⊢
    intro c hc
    let Mlin : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) := mulVecCLM (Mw⁻¹ * Wᵀ)
    let c' : ℝ := c / (C₁ * (‖Mlin‖ + 1))
    have hc'_pos : 0 < c' := div_pos hc (mul_pos hC₁_pos (by positivity))
    have hev := Metric.eventually_nhds_iff.mp (hgrad_o hc'_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / C₁, div_pos hδ_pos hC₁_pos, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    let Δe := e (y + h) - e y
    have hΔe_lt : dist Δe 0 < δ := by
      rw [dist_zero_right]
      calc ‖Δe‖ ≤ C₁ * ‖h‖ := hC₁ h
        _ < C₁ * (δ / C₁) := mul_lt_mul_of_pos_left hh hC₁_pos
        _ = δ := mul_div_cancel₀ δ hC₁_pos.ne'
    have hrem := hδ hΔe_lt
    -- Algebraic identity: `wStar (y + h) - wStar y - L y *ᵥ h = -Mlin (gradF (e y + Δe) - gradF (e y) - B *ᵥ Δe)`!
    have hident : wStar (y + h) - wStar y - (mulVecCLM (L y)) h =
        -(Mlin (gradF (e y + Δe) - gradF (e y) - (mulVecCLM B) Δe)) := by
      have he_add : e y + Δe = e (y + h) := by dsimp only [Δe]; abel
      rw [he_add]
      dsimp only [Mlin, L, mulVecCLM_apply]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hwStar_stat (y + h), hwStar_stat y, Matrix.mulVec_zero, sub_self, zero_sub, neg_neg]
      have hΔe_eq : Δe = U.mulVec h + W.mulVec (wStar (y + h) - wStar y) := by
        dsimp only [Δe, e]; rw [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
      rw [hΔe_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 : Mw⁻¹ * Wᵀ * B * W = 1 := by
        calc Mw⁻¹ * Wᵀ * B * W = Mw⁻¹ * (Wᵀ * B * W) := by simp only [Matrix.mul_assoc]
          _ = Mw⁻¹ * Mw := rfl
          _ = 1 := hMw_inv
      have h2 : Mw⁻¹ * Wᵀ * B * U = Mw⁻¹ * (Wᵀ * B * U) := by simp only [Matrix.mul_assoc]
      rw [h1, h2, Matrix.one_mulVec, Matrix.neg_mulVec]; abel
    rw [hident, norm_neg]
    calc ‖Mlin (gradF (e y + Δe) - gradF (e y) - (mulVecCLM B) Δe)‖
        ≤ ‖Mlin‖ * ‖gradF (e y + Δe) - gradF (e y) - (mulVecCLM B) Δe‖ := Mlin.le_opNorm _
      _ ≤ ‖Mlin‖ * (c' * ‖Δe‖) := mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
      _ ≤ ‖Mlin‖ * (c' * (C₁ * ‖h‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC₁ h) hc'_pos.le) (norm_nonneg _)
      _ = (‖Mlin‖ / (‖Mlin‖ + 1)) * (c * ‖h‖) := by
          dsimp only [c']; have hne1 : C₁ ≠ 0 := hC₁_pos.ne'; have hne2 : ‖Mlin‖ + 1 ≠ 0 := by positivity
          field_simp
      _ ≤ 1 * (c * ‖h‖) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = c * ‖h‖ := one_mul _
  have he_deriv : ∀ y, HasFDerivAt e (mulVecCLM (J y)) y := fun y => by
    have h1 := ((mulVecCLM U).hasFDerivAt (x := y)).add ((mulVecCLM W).hasFDerivAt.comp y (hwStar_deriv y))
    have hEq : (mulVecCLM U) + (mulVecCLM W).comp (mulVecCLM (L y)) = mulVecCLM (J y) := by
      ext v i
      simp only [add_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply,
        hJ_eq_UW y, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [hEq] at h1; exact h1
  let gradRed : (Fin s → ℝ) → (Fin s → ℝ) := fun y => Uᵀ.mulVec (gradF (e y))
  let hessRed : (Fin s → ℝ) → Matrix (Fin s) (Fin s) ℝ := fun y => (J y)ᵀ * BOf y * J y
  have hWT_B_J : ∀ y, Wᵀ * BOf y * J y = 0 := fun y => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    obtain ⟨_, _, _, hP_eq, _, _⟩ := restrictedInv_props (hB_pdH' y)
    have hWi : (fun r => W r i) ∈ H' := by
      have hcol : W.mulVec (Pi.single i 1) = fun r => W r i := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol]; exact hW_mem (Pi.single i 1)
    let uj : Fin m → ℝ := fun r => U r j
    have hcol : (fun r => J y r j) = uj - (restrictedInv H' (BOf y)).mulVec ((BOf y).mulVec uj) := by
      ext r; dsimp only [J, uj]
      rw [Matrix.sub_mul, Matrix.one_mul]
      simp only [Matrix.sub_apply, Pi.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      congr 1
      calc ∑ x, (∑ x_1, restrictedInv H' (BOf y) r x_1 * BOf y x_1 x) * U x j
          = ∑ x, ∑ x_1, restrictedInv H' (BOf y) r x_1 * (BOf y x_1 x * U x j) := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x_1 _ => by ring
        _ = ∑ x_1, restrictedInv H' (BOf y) r x_1 * ∑ x, BOf y x_1 x * U x j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x_1 _ => (Finset.mul_sum ..).symm
    have hdot : dotProduct (fun r => W r i) ((BOf y).mulVec (fun r => J y r j)) = 0 := by
      rw [hcol, Matrix.mulVec_sub, dotProduct_sub, hP_eq _ hWi ((BOf y).mulVec uj), sub_self]
    rw [← hdot]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  have hhessRed_eq : ∀ y, hessRed y = Uᵀ * BOf y * J y := fun y => by
    dsimp only [hessRed]
    rw [hJ_eq_UW y, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_assoc (L y)ᵀ Wᵀ, Matrix.mul_assoc (L y)ᵀ (Wᵀ * BOf y), ← hJ_eq_UW y, hWT_B_J y,
      Matrix.mul_zero, add_zero]
  have hF_deriv : ∀ y, HasFDerivAt F (dotCLM (gradRed y)) y := fun y => by
    have hc := (hf_deriv (e y)).comp y (he_deriv y)
    have hEq : (dotCLM (gradF (e y))).comp (mulVecCLM (J y)) = dotCLM (gradRed y) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, mulVecCLM_apply, gradRed,
        hJ_eq_UW y, Matrix.add_mulVec, dotProduct_add]
      have h1 : dotProduct (gradF (e y)) ((W * L y).mulVec v) = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hwStar_stat y, zero_dotProduct]
      rw [h1, add_zero, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hEq] at hc; exact hc
  have hgradRed_deriv : ∀ y, HasFDerivAt gradRed (mulVecCLM (hessRed y)) y := fun y => by
    have hc := ((mulVecCLM Uᵀ).hasFDerivAt.comp (e y) (hgrad_deriv (e y))).comp y (he_deriv y)
    have hEq : ((mulVecCLM Uᵀ).comp (mulVecCLM (BOf y))).comp (mulVecCLM (J y)) = mulVecCLM (hessRed y) := by
      ext v i
      simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, hhessRed_eq y,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hEq] at hc; exact hc
  -- Continuity of `hessRed` (`e` is continuous, `hessF` is continuous, `(Wᵀ B W)⁻¹` is continuous!)
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun y => (he_deriv y).continuousAt
  have hB_cont : Continuous BOf := hhess_cont.comp he_cont
  have hJ_cont : Continuous J := by
    have hL_cont : Continuous L := by
      have hMw_cont : Continuous (fun y => Wᵀ * BOf y * W) :=
        (continuous_const.matrix_mul hB_cont).matrix_mul continuous_const
      have hinv_cont : Continuous (fun y => (Wᵀ * BOf y * W)⁻¹) :=
        continuous_iff_continuousAt.mpr fun y =>
          (continuousAt_matrix_inv_tr (restrictedInv_inner_posDef (hB_pdH' y)).det_pos.ne').comp
            (f := fun z => Wᵀ * BOf z * W) hMw_cont.continuousAt
      exact (hinv_cont.matrix_mul ((continuous_const.matrix_mul hB_cont).matrix_mul continuous_const)).neg
    have heq : J = fun y => U + W * L y := funext hJ_eq_UW
    rw [heq]; exact continuous_const.add (continuous_const.matrix_mul hL_cont)
  have hhessRed_cont : Continuous hessRed := by
    have heq : hessRed = fun y => Uᵀ * BOf y * J y := funext hhessRed_eq
    rw [heq]; exact (continuous_const.matrix_mul hB_cont).matrix_mul hJ_cont
  have hhessRed_herm : ∀ y, (hessRed y).IsHermitian := fun y => by
    dsimp only [hessRed]
    generalize J y = A
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← real_conjTranspose_eq_transpose (BOf y), (hB_pdH y).1.eq, ← Matrix.mul_assoc]
  have hhessRed_bounds : ∀ y a,
      m₀ * dotProduct a a ≤ dotProduct a ((hessRed y).mulVec a) ∧
      dotProduct a ((hessRed y).mulVec a) ≤ M₀ * dotProduct a a := by
    intro y a
    have hquad : dotProduct a ((hessRed y).mulVec a) = dotProduct ((J y).mulVec a) ((BOf y).mulVec ((J y).mulVec a)) := by
      dsimp only [hessRed]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hJa_H : (J y).mulVec a ∈ H := by
      rw [hJ_eq_UW y, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      exact H.add_mem (hU_mem a) (hH'H (hW_mem _))
    rw [hquad]
    constructor
    · have hnorm_ge : dotProduct a a ≤ dotProduct ((J y).mulVec a) ((J y).mulVec a) := by
        rw [hJ_eq_UW y, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, add_dotProduct, add_dotProduct,
          hdot_U a, hdot_W _]
        have hcross : dotProduct (U.mulVec a) (W.mulVec ((L y).mulVec a)) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hWU, Matrix.zero_mulVec, zero_dotProduct]
        have hcross2 : dotProduct (W.mulVec ((L y).mulVec a)) (U.mulVec a) = 0 := by
          rw [dotProduct_comm, hcross]
        rw [hcross, hcross2, add_zero, zero_add]
        have hnn : 0 ≤ dotProduct ((L y).mulVec a) ((L y).mulVec a) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        linarith
      exact (mul_le_mul_of_nonneg_left hnorm_ge hm₀.le).trans
        (hhess_bounds (e y) (H.add_mem (hU_mem y) (hH'H (hW_mem _))) _ hJa_H).1
    · -- `J a` minimizes `w ↦ (U a + W w)ᵀ B (U a + W w)`, so `(J a)ᵀ B (J a) ≤ (U a)ᵀ B (U a) ≤ M₀ aᵀ a`!
      have horth : dotProduct (W.mulVec ((L y).mulVec a)) ((BOf y).mulVec ((J y).mulVec a)) = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hWT_B_J y, Matrix.zero_mulVec, zero_dotProduct]
      have hUa_eq : U.mulVec a = (J y).mulVec a - W.mulVec ((L y).mulVec a) := by
        rw [hJ_eq_UW y, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]; abel
      have hsym : dotProduct ((J y).mulVec a) ((BOf y).mulVec (W.mulVec ((L y).mulVec a))) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
          (hB_pdH y).1.eq, dotProduct_comm, horth]
      have hle_U : dotProduct ((J y).mulVec a) ((BOf y).mulVec ((J y).mulVec a)) ≤
          dotProduct (U.mulVec a) ((BOf y).mulVec (U.mulVec a)) := by
        rw [hUa_eq, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, horth, hsym]
        have hnn : 0 ≤ dotProduct (W.mulVec ((L y).mulVec a)) ((BOf y).mulVec (W.mulVec ((L y).mulVec a))) := by
          have h1 := (hhess_bounds (e y) (H.add_mem (hU_mem y) (hH'H (hW_mem (wStar y))))
            (W.mulVec ((L y).mulVec a)) (hH'H (hW_mem ((L y).mulVec a)))).1
          have h2 : 0 ≤ dotProduct (W.mulVec ((L y).mulVec a)) (W.mulVec ((L y).mulVec a)) :=
            Finset.sum_nonneg fun i _ => mul_self_nonneg _
          nlinarith
        linarith
      exact hle_U.trans (by simpa [hdot_U a] using (hhess_bounds (e y) (H.add_mem (hU_mem y) (hH'H (hW_mem _))) (U.mulVec a) (hU_mem a)).2)
  -- Step 4: Equation `(eq:derivative)`: `J (hessRed)⁻¹ Jᵀ = P(H, B) - P(H', B)`!
  have heq_deriv : ∀ y, J y * (hessRed y)⁻¹ * (J y)ᵀ =
      restrictedInv H (BOf y) - restrictedInv H' (BOf y) := by
    intro y
    let B := BOf y
    let P_H := restrictedInv H B
    let P_H' := restrictedInv H' B
    let Q : Matrix (Fin m) (Fin m) ℝ := J y * (hessRed y)⁻¹ * (J y)ᵀ + P_H'
    obtain ⟨_, _, hPH_mem, hPH_eq, _, _⟩ := restrictedInv_props (hB_pdH y)
    obtain ⟨_, _, hPH'_mem, hPH'_eq, _, _⟩ := restrictedInv_props (hB_pdH' y)
    have hHR_pd : (hessRed y).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hhessRed_herm y, fun a ha => ?_⟩
      simp only [star_trivial]
      have hpos : 0 < dotProduct a a := by
        by_contra hle; push Not at hle; apply ha; ext i
        have hi : (a i) ^ 2 ≤ 0 := (by unfold dotProduct; rw [sq]; exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i) : (a i) ^ 2 ≤ dotProduct a a).trans hle
        change a i = 0
        nlinarith [sq_nonneg (a i)]
      nlinarith [(hhessRed_bounds y a).1]
    have hHR_mul : hessRed y * (hessRed y)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHR_pd.det_pos.ne')
    have hQ_mem : ∀ x, Q.mulVec x ∈ H := fun x => by
      dsimp only [Q]; rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have hJ_H : ∀ a, (J y).mulVec a ∈ H := fun a => by
        rw [hJ_eq_UW y, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        exact H.add_mem (hU_mem a) (hH'H (hW_mem _))
      exact H.add_mem (hJ_H _) (hH'H (hPH'_mem x))
    -- Show `hᵀ B (Q x) = hᵀ x` for EVERY `h ∈ H`!
    have hQ_eq : ∀ h ∈ H, ∀ x, dotProduct h (B.mulVec (Q.mulVec x)) = dotProduct h x := by
      intro h hhH x
      obtain ⟨a, c, rfl⟩ := hHW_surj h hhH
      -- Rewrite `U a + W c = J a + W (c - L a)`!
      have hsplit : U.mulVec a + W.mulVec c = (J y).mulVec a + W.mulVec (c - (L y).mulVec a) := by
        rw [hJ_eq_UW y, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
      rw [hsplit, add_dotProduct, add_dotProduct]
      have hpart1 : dotProduct ((J y).mulVec a) (B.mulVec (Q.mulVec x)) = dotProduct ((J y).mulVec a) x := by
        dsimp only [Q]
        rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
        -- Second term `(J a)ᵀ B (P_H' x) = 0` since `P_H' x ∈ H'` and `Wᵀ B J = 0`!
        have hterm2 : dotProduct ((J y).mulVec a) (B.mulVec (P_H'.mulVec x)) = 0 := by
          obtain ⟨d, hd⟩ := (subspaceBasisMat_orthonormal H').2.2 (P_H'.mulVec x) (hPH'_mem x)
          rw [← hd, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← real_conjTranspose_eq_transpose,
            (hB_pdH y).1.eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          change dotProduct ((Wᵀ * BOf y * J y).mulVec a) d = 0
          rw [hWT_B_J y, Matrix.zero_mulVec, zero_dotProduct]
        have hterm1 : dotProduct ((J y).mulVec a) (B.mulVec ((J y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec x)) =
            dotProduct ((J y).mulVec a) x := by
          calc dotProduct ((J y).mulVec a) (B.mulVec ((J y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec x))
              = dotProduct a (((J y)ᵀ * B * J y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec x) := by
                  rw [Matrix.mulVec_mulVec, dotProduct_comm ((J y).mulVec a), Matrix.dotProduct_mulVec,
                    ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec]
                  simp only [Matrix.mul_assoc]
            _ = dotProduct a ((hessRed y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec x) := rfl
            _ = dotProduct a ((J y)ᵀ.mulVec x) := by rw [hHR_mul, Matrix.one_mul]
            _ = dotProduct ((J y).mulVec a) x := by
                  rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
        linarith
      have hpart2 : dotProduct (W.mulVec (c - (L y).mulVec a)) (B.mulVec (Q.mulVec x)) =
          dotProduct (W.mulVec (c - (L y).mulVec a)) x := by
        dsimp only [Q]
        rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
        have hterm1 : dotProduct (W.mulVec (c - (L y).mulVec a))
            (B.mulVec ((J y * (hessRed y)⁻¹ * (J y)ᵀ).mulVec x)) = 0 := by
          rw [Matrix.mul_assoc (J y), ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            hWT_B_J y, Matrix.zero_mulVec, zero_dotProduct]
        have hterm2 := hPH'_eq (W.mulVec (c - (L y).mulVec a)) (hW_mem _) x
        linarith
      linarith
    -- Uniqueness of `P_H` forces `Q = P_H`, i.e., `J (hessRed)⁻¹ Jᵀ = P_H - P_H'`!
    have hQ_eq_PH : Q = P_H := by
      ext i j
      let x : Fin m → ℝ := Pi.single j (1 : ℝ)
      let δ := Q.mulVec x - P_H.mulVec x
      have hδH : δ ∈ H := H.sub_mem (hQ_mem x) (hPH_mem x)
      have hδ_zero : dotProduct δ (B.mulVec δ) = 0 := by
        dsimp only [δ]
        rw [Matrix.mulVec_sub, dotProduct_sub, hQ_eq δ hδH x, hPH_eq δ hδH x, sub_self]
      have hδ0 : δ = 0 := by
        by_contra hne; exact (hB_pdH y).2 δ hδH hne |>.ne' hδ_zero
      have hi := congrFun hδ0 i
      dsimp only [δ, x] at hi
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      linarith
    have : J y * (hessRed y)⁻¹ * (J y)ᵀ = Q - P_H' := by dsimp only [Q]; abel
    rw [this, hQ_eq_PH]
  refine ⟨e, F, gradRed, J, hessRed,
    fun y => ⟨H.add_mem (hU_mem y) (hH'H (hW_mem _)), ?_, rfl⟩,
    fun y w => hwStar_min y w,
    fun y => ⟨he_odd y, by dsimp only [F]; rw [he_odd y, hf_even]⟩,
    hwStar_stat, he_deriv, hF_deriv, hgradRed_deriv, hhessRed_cont, hhessRed_herm,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, hhessRed_bounds, heq_deriv⟩
  dsimp only [e]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU, hUW,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-! ### Part 4: Brascamp–Lieb Variance Inequality & `L^q` Hypercontractivity (Section 4.2) -/

/-- Elementary cubic upper bound `e^w ≤ 1 + w + w^2 / 2 + w^3` on `[0, 1]`. -/
lemma exp_le_cubic_unit {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp w ≤ 1 + w + w ^ 2 / 2 + w ^ 3 := by
  have hexp_le3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x ≤ 3 := fun x hx =>
    (Real.exp_le_exp.mpr hx.2).trans exp_one_lt_three.le
  -- `φ₂(x) = 1 + 6 x - e^x` is nondecreasing on `[0, 1]` with `φ₂(0) = 0`.
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + 6 * x - Real.exp x := by
    have hm : MonotoneOn (fun x : ℝ => 1 + 6 * x - Real.exp x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun x hx => ?_
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun t : ℝ => 1 + 6 * t - Real.exp t) (6 - Real.exp x) x :=
        (((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul 6)).fun_sub
          (Real.hasDerivAt_exp x)).congr_deriv (by ring)
      rw [hd.deriv]; linarith [hexp_le3 x ⟨hx.1.le, hx.2.le⟩]
    intro x hx
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hx hx.1
    simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at h0
    exact h0
  -- `φ₁(x) = 1 + x + 3 x^2 - e^x` is nondecreasing on `[0, 1]` with `φ₁(0) = 0`.
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + x + 3 * x ^ 2 - Real.exp x := by
    have hm : MonotoneOn (fun x : ℝ => 1 + x + 3 * x ^ 2 - Real.exp x) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun x hx => ?_
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun t : ℝ => 1 + t + 3 * t ^ 2 - Real.exp t) (1 + 6 * x - Real.exp x) x :=
        ((((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add
          (((hasDerivAt_id' x).pow 2).const_mul 3)).fun_sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
      rw [hd.deriv]; exact h2 x ⟨hx.1.le, hx.2.le⟩
    intro x hx
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hx hx.1
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, sub_self] at h0
    exact h0
  -- `φ₀(x) = 1 + x + x^2 / 2 + x^3 - e^x` is nondecreasing on `[0, 1]` with `φ₀(0) = 0`.
  have h0 : MonotoneOn (fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 - Real.exp x) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 - Real.exp t)
        (1 + x + 3 * x ^ 2 - Real.exp x) x :=
      (((((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add
        (((hasDerivAt_id' x).pow 2).div_const 2)).fun_add ((hasDerivAt_id' x).pow 3)).fun_sub
        (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    rw [hd.deriv]; exact h1 x ⟨hx.1.le, hx.2.le⟩
  have hle := h0 ⟨le_rfl, zero_le_one⟩ ⟨hw0, hw1⟩ hw0
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, sub_self] at hle
  linarith

/-- Elementary quadratic upper bound `e^w ≤ 1 + w + 2 w^2` on `[0, 1]`. -/
lemma exp_taylor_upper_unit {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp w ≤ 1 + w + 2 * w ^ 2 := by
  have hc := exp_le_cubic_unit hw0 hw1
  have h3 : w ^ 3 ≤ w ^ 2 := by nlinarith
  have hsq : 0 ≤ w ^ 2 := sq_nonneg w
  linarith

/-- Elementary cubic lower bound `1 + u + u^2 / 2 - |u|^3 ≤ e^u` on `|u| ≤ 1`. -/
lemma exp_taylor_lower_unit {u : ℝ} (hu : |u| ≤ 1) :
    1 + u + u ^ 2 / 2 - |u| ^ 3 ≤ Real.exp u := by
  by_cases hu0 : 0 ≤ u
  · have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_mul] at h
      linarith
    have hnn : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
    linarith
  · push Not at hu0
    let v : ℝ := -u
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : v ≤ 1 := by dsimp only [v]; linarith [(abs_le.mp hu).1]
    have hrew : 1 + u + u ^ 2 / 2 - |u| ^ 3 = 1 - v + v ^ 2 / 2 - v ^ 3 := by
      rw [abs_of_neg hu0]; dsimp only [v]; ring
    rw [hrew]
    have hprod : (1 - v + v ^ 2 / 2 - v ^ 3) * Real.exp v ≤ 1 := by
      by_cases hpos : 0 ≤ 1 - v + v ^ 2 / 2 - v ^ 3
      · have h1 := mul_le_mul_of_nonneg_left (exp_le_cubic_unit hv0 hv1) hpos
        have h2 : (1 - v + v ^ 2 / 2 - v ^ 3) * (1 + v + v ^ 2 / 2 + v ^ 3) =
            1 - (7 / 4 : ℝ) * v ^ 4 - v ^ 6 := by ring
        have hv4 : 0 ≤ v ^ 4 := by positivity
        have hv6 : 0 ≤ v ^ 6 := by positivity
        linarith
      · push Not at hpos
        have := mul_nonpos_of_nonpos_of_nonneg hpos.le (Real.exp_pos v).le
        linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-v)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    simpa [v] using hmul

/-- Polynomial vs Gaussian absorption: for any `c > 0` and `k : ℕ`,
`(1 + r) ^ k ≤ C * exp ((c / 2) * r ^ 2)` for all `r ≥ 0`! -/
lemma poly_le_const_exp_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k ≤ C * Real.exp ((c / 2) * r ^ 2) := by
  let α : ℝ := c / (2 * ((k : ℝ) + 1))
  have hα : 0 < α := div_pos hc (by positivity)
  let M : ℝ := max 2 (2 * α⁻¹)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  refine ⟨M ^ k, pow_pos hM_pos k, fun r hr => ?_⟩
  have h1r : 1 + r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have h2r : 2 * (1 + r ^ 2) ≤ M * (1 + α * r ^ 2) := by
    have hM2 : 2 ≤ M := le_max_left _ _
    have hMα : 2 * α⁻¹ ≤ M := le_max_right _ _
    have hMα_mul : 2 ≤ M * α := by
      have := mul_le_mul_of_nonneg_right hMα hα.le
      rwa [mul_assoc, inv_mul_cancel₀ hα.ne', mul_one] at this
    nlinarith [sq_nonneg r]
  have hexp1 : 1 + α * r ^ 2 ≤ Real.exp (α * r ^ 2) := by
    linarith [Real.add_one_le_exp (α * r ^ 2)]
  have hstep : 1 + r ≤ M * Real.exp (α * r ^ 2) :=
    h1r.trans (h2r.trans (mul_le_mul_of_nonneg_left hexp1 hM_pos.le))
  calc (1 + r) ^ k
      ≤ (M * Real.exp (α * r ^ 2)) ^ k := pow_le_pow_left₀ (by linarith) hstep k
    _ = M ^ k * Real.exp ((k : ℝ) * (α * r ^ 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ M ^ k * Real.exp ((c / 2) * r ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hM_pos.le k)
        have hk_le : (k : ℝ) * α ≤ c / 2 := by
          dsimp only [α]
          have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
          nlinarith
        exact (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg r))

/-- Strongly convex `C²` potential `F` on `Fin n → ℝ` (`m₀ I ⪯ HF ⪯ M₀ I`) induces
`HasGaussianDecay (fun x => Real.exp (-F x))` and integrability of polynomial-growth observables! -/
lemma strong_convex_gaussian_decay {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v) :
    HasGaussianDecay (fun x : Fin n → ℝ => Real.exp (-F x)) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  refine ⟨Real.continuous_exp.comp hF_cont.neg, fun x => Real.exp_pos _, ?_⟩
  let g0_sq : ℝ := dotProduct (gF 0) (gF 0)
  refine ⟨Real.exp (-F 0 + g0_sq / m₀), m₀ / 4, Real.exp_pos _, by linarith, fun x => ?_⟩
  have htay := (strong_convex_taylor_bounds (H := ⊤) hF hgF hHF_cont
    (fun y _ v _ => hHF_bounds y v) (x := 0) (v := x) trivial trivial).1
  simp only [zero_add] at htay
  -- `-F x ≤ -F 0 - ⟨gF 0, x⟩ - (m₀/2) ‖x‖² ≤ -F 0 + ‖gF 0‖² / m₀ - (m₀/4) ‖x‖²`!
  have hcs : -dotProduct (gF 0) x ≤ g0_sq / m₀ + (m₀ / 4) * dotProduct x x := by
    have hsq : 0 ≤ ∑ i : Fin n, (gF 0 i / Real.sqrt m₀ + (Real.sqrt m₀ / 2) * x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin n, (gF 0 i / Real.sqrt m₀ + (Real.sqrt m₀ / 2) * x i) ^ 2 =
        g0_sq / m₀ + dotProduct (gF 0) x + (m₀ / 4) * dotProduct x x := by
      unfold g0_sq dotProduct
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq_m : Real.sqrt m₀ ^ 2 = m₀ := Real.sq_sqrt hm₀.le
      have hne : Real.sqrt m₀ ≠ 0 := (Real.sqrt_pos.mpr hm₀).ne'
      field_simp; rw [hsq_m]; ring
    linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum_sq : dotProduct x x = ∑ i : Fin n, (x i) ^ 2 := by
    unfold dotProduct; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [← hsum_sq]; linarith

/-- Any continuous function `g` with polynomial growth `|g x| ≤ C_g (1 + ‖x‖)^k` is integrable
against any `HasGaussianDecay` density `ρ`! -/
lemma integrable_poly_mul_gaussian {n : ℕ} {ρ g : (Fin n → ℝ) → ℝ}
    (hρ : HasGaussianDecay ρ) (hg_meas : AEStronglyMeasurable g volume)
    {C_g : ℝ} {k : ℕ} (hCg : 0 ≤ C_g)
    (hg_bound : ∀ x : Fin n → ℝ, |g x| ≤ C_g * (1 + ‖x‖) ^ k) :
    Integrable (fun x : Fin n → ℝ => g x * ρ x) := by
  obtain ⟨hρ_cont, hρ_pos, C, c, hC, hc, hρ_le⟩ := hρ
  obtain ⟨Cp, hCp, hpoly⟩ := poly_le_const_exp_sq hc k
  have hdom : HasGaussianDecay (fun x : Fin n → ℝ =>
      (C_g + 1) * Cp * C * Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2)) := by
    refine ⟨by fun_prop, fun x => mul_pos (by positivity) (Real.exp_pos _),
      (C_g + 1) * Cp * C, c / 2, by positivity, by linarith, fun x => le_rfl⟩
  refine Integrable.mono' (hasGaussianDecay_integrable hdom)
    (hg_meas.mul hρ_cont.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos x)]
  have hnorm_sq : ‖x‖ ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; have hx0 : x = 0 := funext fun i => i.elim0; subst hx0; simp
    · rw [Pi.norm_def]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖x i‖₊)
      have heq : ((Finset.univ.sup fun i : Fin n => ‖x i‖₊ : NNReal) : ℝ) = |x i₀| := by
        rw [hi₀]; simp [Real.norm_eq_abs]
      rw [heq, sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i₀)
  have h1 : (1 + ‖x‖) ^ k ≤ Cp * Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2) :=
    (hpoly ‖x‖ (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_sq (by linarith))) hCp.le)
  have h2 : |g x| * ρ x ≤ (C_g * (Cp * Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2))) *
      (C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)) :=
    mul_le_mul ((hg_bound x).trans (mul_le_mul_of_nonneg_left h1 hCg)) (hρ_le x) (hρ_pos x).le (by positivity)
  have h3 : (C_g * (Cp * Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2))) *
      (C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)) =
      C_g * Cp * C * Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2) := by
    have he : Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2) * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2) =
        Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (C_g * (Cp * Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2))) *
          (C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2))
        = C_g * Cp * C * (Real.exp ((c / 2) * ∑ i : Fin n, (x i) ^ 2) *
          Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)) := by ring
      _ = C_g * Cp * C * Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2) := by rw [he]
  have h4 : C_g * Cp * C * Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2) ≤
      (C_g + 1) * Cp * C * Real.exp (-(c / 2) * ∑ i : Fin n, (x i) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hCp, hC]) (Real.exp_pos _).le
  exact h2.trans (h3.trans_le h4)

/-- Completing the square for any symmetric positive definite matrix `A`:
`t * ⟨v, u⟩ - ((1 - 2 ε) / 2) * uᵀ A u ≤ (t^2 / (2 (1 - 2 ε))) * vᵀ A⁻¹ v`. -/
lemma quad_complete_square_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {c t : ℝ} (hc : 0 < c) (v u : Fin n → ℝ) :
    t * dotProduct v u - (c / 2) * dotProduct u (A.mulVec u) ≤
      (t ^ 2 / (2 * c)) * dotProduct v (A⁻¹.mulVec v) := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hA_tr : Aᵀ = A := by rw [← real_conjTranspose_eq_transpose, hA.isHermitian.eq]
  let w : Fin n → ℝ := u - (t / c) • (A⁻¹.mulVec v)
  have hw_nn : 0 ≤ dotProduct w (A.mulVec w) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
  have hAw : A.mulVec w = A.mulVec u - (t / c) • v := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have hsym : dotProduct (A⁻¹.mulVec v) (A.mulVec u) = dotProduct v u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_tr, Matrix.mulVec_mulVec,
      hA_mul, Matrix.one_mulVec]
  have hsym2 : dotProduct u v = dotProduct v u := dotProduct_comm u v
  have hquad : dotProduct w (A.mulVec w) =
      dotProduct u (A.mulVec u) - 2 * (t / c) * dotProduct v u + (t / c) ^ 2 * dotProduct v (A⁻¹.mulVec v) := by
    rw [hAw]; dsimp only [w]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hsym, hsym2, dotProduct_comm (A⁻¹.mulVec v) v]
    ring
  have hmul := mul_nonneg (by linarith : 0 ≤ c / 2) (hquad ▸ hw_nn)
  have hne : c ≠ 0 := hc.ne'
  have hid : (c / 2) * (dotProduct u (A.mulVec u) - 2 * (t / c) * dotProduct v u +
      (t / c) ^ 2 * dotProduct v (A⁻¹.mulVec v)) =
      (c / 2) * dotProduct u (A.mulVec u) - t * dotProduct v u +
      (t ^ 2 / (2 * c)) * dotProduct v (A⁻¹.mulVec v) := by field_simp
  linarith

/-- Pointwise Prékopa–Leindler hypothesis for `brascamp_lieb_compact`, factored out to keep
heartbeats low. -/
private lemma brascamp_lieb_compact_pl_hyp {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_pd : ∀ x, (HF x).PosDef)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h : (Fin n → ℝ) → ℝ} {gh : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ∀ x, HasFDerivAt h (dotCLM (gh x)) x)
    (hgh_cont : Continuous gh)
    {R μh ε ρ Mh t : ℝ} (hsupp : ∀ x : Fin n → ℝ, R ≤ ‖x‖ → h x = 0)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hρ_pos : 0 < ρ) (hρ_le_half : ρ ≤ 1 / 2)
    (ht_pos : 0 < t)
    (hMh : ∀ x : Fin n → ℝ, |h x - μh| ≤ Mh)
    (htMh_le_rho : t * Mh ≤ (m₀ / 2) * (ρ / 2) ^ 2)
    (hρHF : ∀ i j : Fin n, ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
      ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
        dist w z < ρ → |HF w i j - HF z i j| < ε * m₀ / ((n : ℝ) + 1))
    (hρgh : ∀ i : Fin n, ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
      ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
        dist w z < ρ → |gh w i - gh z i| < ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1)))
    (x y : Fin n → ℝ) :
    let htilde : (Fin n → ℝ) → ℝ := fun w => h w - μh
    let Qε : (Fin n → ℝ) → ℝ := fun z =>
      dotProduct (gh z) ((HF z)⁻¹.mulVec (gh z)) / (2 * (1 - 2 * ε)) + ε / (2 * m₀)
    Real.exp (-F x + t * htilde x) ^ (1 - (1 / 2 : ℝ)) *
        Real.exp (-F y - t * htilde y) ^ (1 / 2 : ℝ) ≤
      Real.exp (-F ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) +
        t ^ 2 * Qε ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) := by
  intro htilde Qε
  have hQ0_nn : ∀ z, 0 ≤ dotProduct (gh z) ((HF z)⁻¹.mulVec (gh z)) := fun z => by
    simpa only [star_trivial] using (hHF_pd z).inv.posSemidef.dotProduct_mulVec_nonneg (gh z)
  have hQε_nn : ∀ z, 0 ≤ Qε z := fun z =>
    add_nonneg (div_nonneg (hQ0_nn z) (by linarith)) (by positivity)
  let z : Fin n → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  let u : Fin n → ℝ := (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y
  have hxz : x = z + u := by ext i; simp [z, u]; ring
  have hyz : y = z - u := by ext i; simp [z, u]; ring
  have hmid_eq : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = z := by
    ext i; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmid_eq]
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1m : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1m]
  have hrew : (-F x + t * htilde x) * (1 / 2) + (-F y - t * htilde y) * (1 / 2) =
      -(F (z + u) + F (z - u)) / 2 + (t / 2) * (htilde (z + u) - htilde (z - u)) := by
    rw [← hxz, ← hyz]; ring
  rw [hrew]
  by_cases hu_big : ρ / 2 ≤ ‖u‖
  · have ht1 := (strong_convex_taylor_bounds (H := ⊤) hF hgF hHF_cont
      (fun w _ v _ => hHF_bounds w v) (x := z) (v := u) trivial trivial).1
    have ht2 := (strong_convex_taylor_bounds (H := ⊤) hF hgF hHF_cont
      (fun w _ v _ => hHF_bounds w v) (x := z) (v := -u) trivial trivial).1
    have hneg_u : z + -u = z - u := (sub_eq_add_neg z u).symm
    rw [hneg_u, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg] at ht2
    have hnorm_u : ‖u‖ ^ 2 ≤ dotProduct u u := by
      by_cases hn0 : n = 0
      · subst hn0; have hu0 : u = 0 := funext fun i => i.elim0
        rw [hu0, norm_zero, dotProduct_zero]; norm_num
      · rw [Pi.norm_def]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
          ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖u i‖₊)
        have heq : ((Finset.univ.sup fun i : Fin n => ‖u i‖₊ : NNReal) : ℝ) = |u i₀| := by
          rw [hi₀]; simp [Real.norm_eq_abs]
        rw [heq, sq_abs, sq]; unfold dotProduct
        exact Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i₀)
    have hF_mid : (m₀ / 2) * (ρ / 2) ^ 2 ≤ (F (z + u) + F (z - u)) / 2 - F z := by
      have h1 : (ρ / 2) ^ 2 ≤ dotProduct u u :=
        (pow_le_pow_left₀ (by positivity) hu_big 2).trans hnorm_u
      have h2 : (m₀ / 2) * (ρ / 2) ^ 2 ≤ (m₀ / 2) * dotProduct u u :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hh_diff : (t / 2) * (htilde (z + u) - htilde (z - u)) ≤ t * Mh := by
      have h1 : htilde (z + u) - htilde (z - u) ≤ 2 * Mh := by
        linarith [(abs_le.mp (hMh (z + u))).2, (abs_le.mp (hMh (z - u))).1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ t / 2)
      linarith
    have hQnn : 0 ≤ t ^ 2 * Qε z := mul_nonneg (sq_nonneg t) (hQε_nn z)
    linarith
  · push Not at hu_big
    by_cases hz_big : R + 1 ≤ ‖z‖
    · have hzu1 : R ≤ ‖z + u‖ := by
        have htri := norm_sub_le (z + u) u
        rw [add_sub_cancel_right] at htri; linarith
      have hzu2 : R ≤ ‖z - u‖ := by
        have htri := norm_add_le (z - u) u
        rw [sub_add_cancel] at htri; linarith
      have hh0 : htilde (z + u) - htilde (z - u) = 0 := by
        dsimp only [htilde]; rw [hsupp (z + u) hzu1, hsupp (z - u) hzu2]; ring
      have ht1 := (strong_convex_taylor_bounds (H := ⊤) hF hgF hHF_cont
        (fun w _ v _ => hHF_bounds w v) (x := z) (v := u) trivial trivial).1
      have ht2 := (strong_convex_taylor_bounds (H := ⊤) hF hgF hHF_cont
        (fun w _ v _ => hHF_bounds w v) (x := z) (v := -u) trivial trivial).1
      have hneg_u : z + -u = z - u := (sub_eq_add_neg z u).symm
      rw [hneg_u, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg] at ht2
      have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hQnn : 0 ≤ t ^ 2 * Qε z := mul_nonneg (sq_nonneg t) (hQε_nn z)
      rw [hh0, mul_zero, add_zero]
      have hmu_nn : 0 ≤ (m₀ / 2) * dotProduct u u := mul_nonneg (by positivity) hu_nn
      linarith
    · push Not at hz_big
      have hz_ball : z ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hball_seg : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          z + s • u ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2) ∧ dist (z + s • u) z < ρ := by
        intro s hs
        have hsu : ‖s • u‖ < ρ / 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          have hs1 : |s| ≤ 1 := abs_le.mpr hs
          calc |s| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg u)
            _ = ‖u‖ := one_mul _
            _ < ρ / 2 := hu_big
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_add_le z (s • u)).trans (by linarith)
        · rw [dist_eq_norm, add_sub_cancel_left]; linarith
      have hF_local : ((1 - ε) / 2) * dotProduct u ((HF z).mulVec u) ≤
          (F (z + u) + F (z - u)) / 2 - F z := by
        have hquad_near : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
            (1 - ε) * dotProduct u ((HF z).mulVec u) ≤ dotProduct u ((HF (z + s • u)).mulVec u) := by
          intro s hs
          have hdiff : |dotProduct u ((HF (z + s • u)).mulVec u) - dotProduct u ((HF z).mulVec u)| ≤
              ε * m₀ * dotProduct u u := by
            have hrew' : dotProduct u ((HF (z + s • u)).mulVec u) - dotProduct u ((HF z).mulVec u) =
                ∑ i : Fin n, ∑ j : Fin n, u i * (HF (z + s • u) i j - HF z i j) * u j := by
              simp only [Matrix.mulVec, dotProduct]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrew']
            calc |∑ i : Fin n, ∑ j : Fin n, u i * (HF (z + s • u) i j - HF z i j) * u j|
                ≤ ∑ i : Fin n, ∑ j : Fin n, |u i * (HF (z + s • u) i j - HF z i j) * u j| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ i : Fin n, ∑ j : Fin n, |u i| * (ε * m₀ / ((n : ℝ) + 1)) * |u j| := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul, abs_mul]
                  have hlt := hρHF i j z hz_ball (z + s • u) (hball_seg s hs).1 (hball_seg s hs).2
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)) (abs_nonneg _)
              _ = (ε * m₀ / ((n : ℝ) + 1)) * (∑ i : Fin n, |u i|) ^ 2 := by
                  rw [sq, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by ring
              _ ≤ (ε * m₀ / ((n : ℝ) + 1)) * ((n : ℝ) * dotProduct u u) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                    (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => |u i|)
                  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_one, sq_abs] at hcs
                  have heq_u : ∑ i : Fin n, (u i) ^ 2 = dotProduct u u := by
                    unfold dotProduct; exact Finset.sum_congr rfl fun i _ => sq _
                  rw [heq_u] at hcs; exact hcs
              _ ≤ ε * m₀ * dotProduct u u := by
                  have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
                  have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by linarith)
                  have hrew2 : ε * m₀ / ((n : ℝ) + 1) * ((n : ℝ) * dotProduct u u) =
                      ((n : ℝ) / ((n : ℝ) + 1)) * (ε * m₀ * dotProduct u u) := by ring
                  rw [hrew2]
                  exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (one_mul _)
          have hm_u := (hHF_bounds z u).1
          have hεm : ε * m₀ * dotProduct u u ≤ ε * dotProduct u ((HF z).mulVec u) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_u hε_pos.le
          linarith [(abs_le.mp hdiff).1]
        have hcont_g : Continuous gF := continuous_iff_continuousAt.mpr fun x => (hgF x).continuousAt
        have h1 := fun_sub_eq_integral_dot_grad hF hcont_g z u
        have h2 := fun_sub_eq_integral_dot_grad hF hcont_g z (-u)
        have hneg_u : z + -u = z - u := (sub_eq_add_neg z u).symm
        rw [hneg_u] at h2
        have hint1 : IntervalIntegrable (fun s : ℝ => dotProduct (gF (z + s • u)) u) volume 0 1 := by
          have hc : Continuous (fun s : ℝ => dotProduct (gF (z + s • u)) u) := by
            unfold dotProduct
            exact continuous_finsetSum _ fun i _ =>
              ((continuous_apply i).comp (hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)))).mul
                continuous_const
          exact hc.intervalIntegrable 0 1
        have hint2 : IntervalIntegrable (fun s : ℝ => dotProduct (gF (z + s • (-u))) (-u)) volume 0 1 := by
          have hc : Continuous (fun s : ℝ => dotProduct (gF (z + s • (-u))) (-u)) := by
            unfold dotProduct
            exact continuous_finsetSum _ fun i _ =>
              ((continuous_apply i).comp (hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)))).mul
                continuous_const
          exact hc.intervalIntegrable 0 1
        have hsum_int : F (z + u) + F (z - u) - 2 * F z =
            ∫ s in (0 : ℝ)..1, (dotProduct (gF (z + s • u)) u + dotProduct (gF (z + s • (-u))) (-u)) := by
          rw [intervalIntegral.integral_add hint1 hint2]; linarith
        have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u)) ≤
              dotProduct (gF (z + s • u)) u + dotProduct (gF (z + s • (-u))) (-u) := by
          intro s hs
          have hrew_g : dotProduct (gF (z + s • u)) u + dotProduct (gF (z + s • (-u))) (-u) =
              dotProduct u (gF ((z - s • u) + (2 * s) • u) - gF (z - s • u)) := by
            have hpt1 : z - s • u + (2 * s) • u = z + s • u := by ext i; simp; ring
            have hpt2 : z + s • (-u) = z - s • u := by ext i; simp; ring
            rw [hpt1, hpt2, dotProduct_sub u, dotProduct_comm u, dotProduct_comm u, dotProduct_neg]; ring
          rw [hrew_g, dot_grad_sub_eq_integral_hess hgF hHF_cont (z - s • u) ((2 * s) • u) u]
          have hint_r : IntervalIntegrable
              (fun r : ℝ => dotProduct u ((HF (z - s • u + r • ((2 * s) • u))).mulVec ((2 * s) • u)))
              volume 0 1 := by
            have hc : Continuous
                (fun r : ℝ => dotProduct u ((HF (z - s • u + r • ((2 * s) • u))).mulVec ((2 * s) • u))) := by
              have h1' : Continuous (fun r : ℝ => HF (z - s • u + r • ((2 * s) • u))) :=
                hHF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum _ fun i _ => continuous_const.mul
                (continuous_finsetSum _ fun j _ =>
                  (((continuous_apply j).comp ((continuous_apply i).comp h1')).mul continuous_const))
            exact hc.intervalIntegrable 0 1
          have hconst_r : ∫ _r in (0 : ℝ)..1, (2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u))) =
              2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u)) := by simp
          rw [← hconst_r]
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_r fun r hr => ?_
          have hpt_r : z - s • u + r • ((2 * s) • u) = z + ((2 * r - 1) * s) • u := by
            ext i; simp; ring
          have hcoef_I : (2 * r - 1) * s ∈ Set.Icc (-1 : ℝ) 1 := by
            have habs : |(2 * r - 1) * s| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hs.1]
              have h1 : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
              exact (mul_le_mul h1 hs.2 hs.1 zero_le_one).trans_eq (mul_one 1)
            exact abs_le.mp habs
          rw [hpt_r, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hquad_near _ hcoef_I) (by linarith [hs.1])
        have hconst_s : ∫ s in (0 : ℝ)..1, (2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u))) =
            (1 - ε) * dotProduct u ((HF z).mulVec u) := by
          have hlin : ∫ s in (0 : ℝ)..1, (2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u))) =
              (2 * ((1 - ε) * dotProduct u ((HF z).mulVec u))) * ∫ s in (0 : ℝ)..1, s := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun s _ => by ring
          rw [hlin, integral_id]; norm_num; ring
        have hint_lin : IntervalIntegrable
            (fun s : ℝ => 2 * s * ((1 - ε) * dotProduct u ((HF z).mulVec u))) volume 0 1 :=
          ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
        have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lin (hint1.add hint2) hpt_s
        rw [hconst_s, ← hsum_int] at hmono
        linarith
      have hh_local : (t / 2) * (htilde (z + u) - htilde (z - u)) ≤
          t * dotProduct (gh z) u + t * ε * Real.sqrt (dotProduct u u) := by
        have h1 := fun_sub_eq_integral_dot_grad hh hgh_cont z u
        have h2 := fun_sub_eq_integral_dot_grad hh hgh_cont z (-u)
        have hneg_u : z + -u = z - u := (sub_eq_add_neg z u).symm
        rw [hneg_u] at h2
        have hdiff_eq : htilde (z + u) - htilde (z - u) = (h (z + u) - h z) - (h (z - u) - h z) := by
          dsimp only [htilde]; ring
        rw [hdiff_eq, h1, h2]
        have hint1 : IntervalIntegrable (fun s : ℝ => dotProduct (gh (z + s • u)) u) volume 0 1 := by
          have hc : Continuous (fun s : ℝ => dotProduct (gh (z + s • u)) u) := by
            unfold dotProduct
            exact continuous_finsetSum _ fun i _ =>
              ((continuous_apply i).comp (hgh_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).mul
                continuous_const
          exact hc.intervalIntegrable 0 1
        have hint2 : IntervalIntegrable (fun s : ℝ => dotProduct (gh (z + s • (-u))) (-u)) volume 0 1 := by
          have hc : Continuous (fun s : ℝ => dotProduct (gh (z + s • (-u))) (-u)) := by
            unfold dotProduct
            exact continuous_finsetSum _ fun i _ =>
              ((continuous_apply i).comp (hgh_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).mul
                continuous_const
          exact hc.intervalIntegrable 0 1
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hbound_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            dotProduct (gh (z + s • u)) u - dotProduct (gh (z + s • (-u))) (-u) ≤
              2 * dotProduct (gh z) u + 2 * ε * Real.sqrt (dotProduct u u) := by
          intro s hs
          have hpt_near : ∀ s' ∈ Set.Icc (-1 : ℝ) 1,
              dotProduct (gh (z + s' • u)) u - dotProduct (gh z) u ≤ ε * Real.sqrt (dotProduct u u) := by
            intro s' hs'
            have hrew' : dotProduct (gh (z + s' • u)) u - dotProduct (gh z) u =
                ∑ i : Fin n, (gh (z + s' • u) i - gh z i) * u i := by
              unfold dotProduct; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hrew']
            calc ∑ i : Fin n, (gh (z + s' • u) i - gh z i) * u i
                ≤ ∑ i : Fin n, |gh (z + s' • u) i - gh z i| * |u i| :=
                  Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
              _ ≤ ∑ i : Fin n, (ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1))) * |u i| :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                    (hρgh i z hz_ball (z + s' • u) (hball_seg s' hs').1 (hball_seg s' hs').2).le (abs_nonneg _)
              _ = (ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1))) * ∑ i : Fin n, |u i| :=
                  (Finset.mul_sum ..).symm
              _ ≤ ε * Real.sqrt (dotProduct u u) := by
                  have hsum_le : ∑ i : Fin n, |u i| ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt (dotProduct u u) := by
                    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => |u i|)
                    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul, mul_one, sq_abs] at hcs
                    have heq_u : ∑ i : Fin n, (u i) ^ 2 = dotProduct u u := by
                      unfold dotProduct; exact Finset.sum_congr rfl fun i _ => sq _
                    have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
                    rw [heq_u] at hcs
                    have hle : (∑ i : Fin n, |u i|) ^ 2 ≤ ((n : ℝ) + 1) * dotProduct u u := by
                      linarith
                    have hsq_rhs : (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (dotProduct u u)) ^ 2 =
                        ((n : ℝ) + 1) * dotProduct u u := by
                      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu_nn]
                    have hsum_nn : 0 ≤ ∑ i : Fin n, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
                    have hrhs_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt (dotProduct u u) := by positivity
                    exact (sq_le_sq₀ hsum_nn hrhs_nn).mp (hle.trans_eq hsq_rhs.symm)
                  have hmul := mul_le_mul_of_nonneg_left hsum_le
                    (by positivity : 0 ≤ ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1)))
                  have hsimp : ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1)) *
                      (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (dotProduct u u)) =
                      (ε / ((n : ℝ) + 1)) * Real.sqrt (dotProduct u u) := by
                    have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                    field_simp
                  have hle1 : ε / ((n : ℝ) + 1) ≤ ε :=
                    div_le_self hε_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                  calc ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1)) * ∑ i : Fin n, |u i|
                      ≤ (ε / ((n : ℝ) + 1)) * Real.sqrt (dotProduct u u) := hmul.trans_eq hsimp
                    _ ≤ ε * Real.sqrt (dotProduct u u) :=
                        mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
          have hpos_s := hpt_near s ⟨by linarith [hs.1], hs.2⟩
          have hneg_s := hpt_near (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have hrew_neg : z + s • (-u) = z + (-s) • u := by ext i; simp
          rw [hrew_neg, dotProduct_neg, sub_neg_eq_add]
          linarith
        have hmono := intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2)
          intervalIntegrable_const hbound_s
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
        have hmul_t := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ t / 2)
        linarith
      have hyoung : t * ε * Real.sqrt (dotProduct u u) ≤
          (ε / 2) * dotProduct u ((HF z).mulVec u) + t ^ 2 * (ε / (2 * m₀)) := by
        have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have h1 : t * ε * Real.sqrt (dotProduct u u) ≤
            (ε / 2) * (m₀ * dotProduct u u) + t ^ 2 * (ε / (2 * m₀)) := by
          have hsq : 0 ≤ (Real.sqrt m₀ * Real.sqrt (dotProduct u u) - t / Real.sqrt m₀) ^ 2 := sq_nonneg _
          have hexp : (Real.sqrt m₀ * Real.sqrt (dotProduct u u) - t / Real.sqrt m₀) ^ 2 =
              m₀ * dotProduct u u - 2 * t * Real.sqrt (dotProduct u u) + t ^ 2 / m₀ := by
            have hne : Real.sqrt m₀ ≠ 0 := (Real.sqrt_pos.mpr hm₀).ne'
            rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hm₀.le, Real.sq_sqrt hu_nn]
            have hcan : 2 * (Real.sqrt m₀ * Real.sqrt (dotProduct u u)) * (t / Real.sqrt m₀) =
                2 * t * Real.sqrt (dotProduct u u) := by field_simp [hne]
            linarith
          have hmul := mul_nonneg (by linarith : 0 ≤ ε / 2) (hexp ▸ hsq)
          have hrew' : (ε / 2) * (m₀ * dotProduct u u - 2 * t * Real.sqrt (dotProduct u u) + t ^ 2 / m₀) =
              (ε / 2) * (m₀ * dotProduct u u) - t * ε * Real.sqrt (dotProduct u u) + t ^ 2 * (ε / (2 * m₀)) := by ring
          linarith
        have hm_u := (hHF_bounds z u).1
        have hε2 := mul_le_mul_of_nonneg_left hm_u (by positivity : (0 : ℝ) ≤ ε / 2)
        linarith
      have hcomp := quad_complete_square_inv (hHF_pd z) (c := 1 - 2 * ε) (t := t) (by linarith) (gh z) u
      have hQε_def : t ^ 2 * Qε z =
          (t ^ 2 / (2 * (1 - 2 * ε))) * dotProduct (gh z) ((HF z)⁻¹.mulVec (gh z)) + t ^ 2 * (ε / (2 * m₀)) := by
        dsimp only [Qε]; ring
      rw [hQε_def]
      linarith

/-- **Smooth Compact-Support Brascamp–Lieb Inequality (via `prekopa_leindler_nd`)**:
For any `C²` strongly convex potential `F` (`m₀ I ⪯ HF ⪯ M₀ I`) and any compactly supported `C¹`
function `h : (Fin n → ℝ) → ℝ` with continuous gradient `gh`,
`∫ (h - E_μ h)^2 e^{-F} ≤ ∫ ⟨gh, HF⁻¹ gh⟩ e^{-F}`! -/
theorem brascamp_lieb_compact {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h : (Fin n → ℝ) → ℝ} {gh : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ∀ x, HasFDerivAt h (dotCLM (gh x)) x)
    (hgh_cont : Continuous gh)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ x : Fin n → ℝ, R ≤ ‖x‖ → h x = 0) :
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-F x)
    let μh : ℝ := (∫ x : Fin n → ℝ, h x * Real.exp (-F x)) / Z
    ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
      ∫ x : Fin n → ℝ, dotProduct (gh x) ((HF x)⁻¹.mulVec (gh x)) * Real.exp (-F x) := by
  intro Z μh
  have hdecay : HasGaussianDecay (fun x => Real.exp (-F x)) :=
    strong_convex_gaussian_decay hm₀ hF hgF hHF_cont hHF_bounds
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun x : Fin n → ℝ => Real.exp (-F x)) := hasGaussianDecay_integrable hdecay
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  -- `HF x` is PosDef everywhere, with `0 ≤ vᵀ (HF x)⁻¹ v ≤ m₀⁻¹ * (v ⬝ᵥ v)`!
  have hHF_pd : ∀ x, (HF x).PosDef := fun x => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHF_herm x, fun v hv => ?_⟩
    simp only [star_trivial]
    have hpos : 0 < dotProduct v v := by
      by_contra hle; push Not at hle; apply hv; ext i
      have hi : (v i) ^ 2 ≤ dotProduct v v := by
        unfold dotProduct; rw [sq]
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change v i = 0
      nlinarith [sq_nonneg (v i)]
    nlinarith [(hHF_bounds x v).1]
  -- Continuity of `x ↦ (HF x)⁻¹`!
  have hHFinv_cont : Continuous (fun x : Fin n → ℝ => (HF x)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_matrix_inv_tr (hHF_pd x).det_pos.ne').comp hHF_cont.continuousAt
  -- Compactness gives global bounds `Mh` on `|h x - μh|` and `Mgrad` on `dotProduct (gh x) ((HF x)⁻¹ *ᵥ gh x)`.
  have hgh_zero : ∀ x : Fin n → ℝ, R < ‖x‖ → gh x = 0 := fun x hx => by
    have hev : h =ᶠ[nhds x] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
        fun y hy => hsupp y (le_of_lt hy)
    have hd0 : HasFDerivAt h (0 : (Fin n → ℝ) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    have hclm : dotCLM (gh x) = 0 := (hh x).unique hd0
    ext i
    have := congrFun (congrArg DFunLike.coe hclm) (Pi.single i 1)
    simpa [dotCLM, dotProduct, Pi.single_apply] using this
  let htilde : (Fin n → ℝ) → ℝ := fun x => h x - μh
  have hhtilde_mean : ∫ x : Fin n → ℝ, htilde x * Real.exp (-F x) = 0 := by
    have hrew : (fun x : Fin n → ℝ => htilde x * Real.exp (-F x)) =
        fun x => h x * Real.exp (-F x) - μh * Real.exp (-F x) := funext fun x => by dsimp only [htilde]; ring
    have hbh : ∃ B : ℝ, ∀ x, |h x| ≤ B := by
      obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self hR.le⟩ (hh_cont.abs.continuousOn)
      refine ⟨max 0 |h x₀|, fun x => ?_⟩
      by_cases hx : ‖x‖ ≤ R
      · exact (hx₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans (le_max_right _ _)
      · push Not at hx; rw [hsupp x hx.le, abs_zero]; exact le_max_left _ _
    obtain ⟨B, hB⟩ := hbh
    have hint_h : Integrable (fun x : Fin n → ℝ => h x * Real.exp (-F x)) :=
      integrable_poly_mul_gaussian hdecay hh_cont.aestronglyMeasurable
        (C_g := max 0 B) (k := 0) (le_max_left _ _) fun x => by simp [(hB x).trans (le_max_right _ _)]
    rw [hrew, integral_sub hint_h (hZ_int.const_mul μh), integral_const_mul]
    dsimp only [μh]; rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]
  obtain ⟨Mh, hMh_pos, hMh⟩ : ∃ Mh : ℝ, 0 < Mh ∧ ∀ x : Fin n → ℝ, |htilde x| ≤ Mh := by
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR.le⟩ (hh_cont.abs.continuousOn)
    refine ⟨|h x₀| + |μh| + 1, by positivity, fun x => ?_⟩
    have h1 : |h x| ≤ |h x₀| := by
      by_cases hx : ‖x‖ ≤ R
      · exact hx₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      · push Not at hx; rw [hsupp x hx.le, abs_zero]; exact abs_nonneg _
    dsimp only [htilde]
    exact (abs_sub _ _).trans (by linarith)
  let Q0 : (Fin n → ℝ) → ℝ := fun x => dotProduct (gh x) ((HF x)⁻¹.mulVec (gh x))
  have hQ0_cont : Continuous Q0 := by
    unfold Q0 dotProduct Matrix.mulVec
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hgh_cont).mul
      (continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp hHFinv_cont)).mul
          ((continuous_apply j).comp hgh_cont)))
  have hQ0_nn : ∀ x, 0 ≤ Q0 x := fun x => by
    dsimp only [Q0]
    have hinv_pd : (HF x)⁻¹.PosDef := (hHF_pd x).inv
    simpa only [star_trivial] using hinv_pd.posSemidef.dotProduct_mulVec_nonneg (gh x)
  obtain ⟨MQ, hMQ_pos, hMQ⟩ : ∃ MQ : ℝ, 0 < MQ ∧ ∀ x : Fin n → ℝ, Q0 x ≤ MQ := by
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (R + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hQ0_cont.continuousOn
    refine ⟨Q0 x₀ + 1, by linarith [hQ0_nn x₀], fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R + 1
    · linarith [show Q0 x ≤ Q0 x₀ from hx₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)]
    · push Not at hx
      have h0 : Q0 x = 0 := by dsimp only [Q0]; rw [hgh_zero x (by linarith), Matrix.mulVec_zero, dotProduct_zero]
      rw [h0]; linarith [hQ0_nn x₀]
  have hint_Q0 : Integrable (fun x : Fin n → ℝ => Q0 x * Real.exp (-F x)) :=
    integrable_poly_mul_gaussian hdecay hQ0_cont.aestronglyMeasurable (C_g := MQ) (k := 0) hMQ_pos.le
      fun x => by rw [abs_of_nonneg (hQ0_nn x)]; simpa using hMQ x
  have hint_h2 : Integrable (fun x : Fin n → ℝ => (htilde x) ^ 2 * Real.exp (-F x)) :=
    integrable_poly_mul_gaussian hdecay ((hh_cont.sub continuous_const).pow 2).aestronglyMeasurable
      (C_g := Mh ^ 2) (k := 0) (sq_nonneg Mh) fun x => by
        rw [abs_of_nonneg (sq_nonneg _), pow_zero, mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMh x) 2
  have hint_h3 : Integrable (fun x : Fin n → ℝ => |htilde x| ^ 3 * Real.exp (-F x)) :=
    integrable_poly_mul_gaussian hdecay ((hh_cont.sub continuous_const).abs.pow 3).aestronglyMeasurable
      (C_g := Mh ^ 3) (k := 0) (by positivity) fun x => by
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3), pow_zero, mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMh x) 3
  -- Main `ε`-approximation step: for EVERY `ε ∈ (0, 1/4)`,
  -- `(1/2) ∫ htilde² e^{-F} ≤ (1 / (2 (1 - 2 ε))) ∫ Q0 e^{-F} + (ε / (2 m₀)) * Z`!
  have heps_step : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) ≤
        (1 / (2 * (1 - 2 * ε))) * (∫ x : Fin n → ℝ, Q0 x * Real.exp (-F x)) +
        (ε / (2 * m₀)) * Z := by
    intro ε hε_pos hε_lt
    -- Pick `ρ ∈ (0, 1)` by uniform continuity of `HF` and `gh` on `closedBall 0 (R + 2)`!
    have hcomp2 : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (R + 2)) := isCompact_closedBall 0 (R + 2)
    have huc_HF : ∀ i j : Fin n, ∃ ρ > 0, ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
        ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
          dist w z < ρ → |HF w i j - HF z i j| < ε * m₀ / ((n : ℝ) + 1) := fun i j => by
      have huc := hcomp2.uniformContinuousOn_of_continuous
        (((continuous_apply j).comp ((continuous_apply i).comp hHF_cont)).continuousOn)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨ρ, hρ, hρ_u⟩ := huc (ε * m₀ / ((n : ℝ) + 1)) (by positivity)
      exact ⟨ρ, hρ, fun z hz w hw hdist => by
        have h' := hρ_u w hw z hz hdist
        rw [Real.dist_eq] at h'
        exact h'⟩
    have huc_gh : ∀ i : Fin n, ∃ ρ > 0, ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
        ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 2),
          dist w z < ρ → |gh w i - gh z i| < ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1)) := fun i => by
      have huc := hcomp2.uniformContinuousOn_of_continuous
        (((continuous_apply i).comp hgh_cont).continuousOn)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨ρ, hρ, hρ_u⟩ := huc (ε / (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1))) (by positivity)
      exact ⟨ρ, hρ, fun z hz w hw hdist => by
        have h' := hρ_u w hw z hz hdist
        rw [Real.dist_eq] at h'
        exact h'⟩
    choose ρHF hρHF_pos hρHF using huc_HF
    choose ρgh hρgh_pos hρgh using huc_gh
    let Sρ : Finset ℝ := ({(1 / 2 : ℝ)} : Finset ℝ) ∪
      (Finset.univ.biUnion fun i : Fin n => Finset.univ.image fun j : Fin n => ρHF i j) ∪
      (Finset.univ.image fun i : Fin n => ρgh i)
    have hSρ_ne : Sρ.Nonempty := ⟨1 / 2, by simp [Sρ]⟩
    let ρ : ℝ := Sρ.inf' hSρ_ne id
    have hρ_pos : 0 < ρ := by
      rw [Finset.lt_inf'_iff]; intro r hr
      dsimp only [id]
      simp only [Sρ, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, true_and] at hr
      rcases hr with (rfl | ⟨i, j, rfl⟩) | ⟨i, rfl⟩
      · norm_num
      · exact hρHF_pos i j
      · exact hρgh_pos i
    have hρ_le_half : ρ ≤ 1 / 2 := Finset.inf'_le (f := id) (b := 1 / 2) (by simp [Sρ])
    have hρ_le_HF : ∀ i j, ρ ≤ ρHF i j := fun i j =>
      Finset.inf'_le (f := id) (b := ρHF i j) (by
        simp only [Sρ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
        exact Or.inl (Or.inr ⟨i, j, rfl⟩))
    have hρ_le_gh : ∀ i, ρ ≤ ρgh i := fun i =>
      Finset.inf'_le (f := id) (b := ρgh i) (by
        simp only [Sρ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, rfl⟩)
    -- Define `Qε z := Q0 z / (2 (1 - 2 ε)) + ε / (2 m₀)` (continuous and globally bounded!).
    let Qε : (Fin n → ℝ) → ℝ := fun z => Q0 z / (2 * (1 - 2 * ε)) + ε / (2 * m₀)
    have hQε_cont : Continuous Qε := (hQ0_cont.div_const _).add continuous_const
    have hQε_nn : ∀ z, 0 ≤ Qε z := fun z =>
      add_nonneg (div_nonneg (hQ0_nn z) (by linarith)) (by positivity)
    let MQε : ℝ := MQ / (2 * (1 - 2 * ε)) + ε / (2 * m₀)
    have hMQε_pos : 0 < MQε := add_pos (div_pos hMQ_pos (by linarith)) (by positivity)
    have hQε_le : ∀ z, Qε z ≤ MQε := fun z => by
      dsimp only [Qε, MQε]
      exact add_le_add (div_le_div_of_nonneg_right (hMQ z) (by linarith)) le_rfl
    have hint_Qε : Integrable (fun z : Fin n → ℝ => Qε z * Real.exp (-F z)) :=
      integrable_poly_mul_gaussian hdecay hQε_cont.aestronglyMeasurable (C_g := MQε) (k := 0) hMQε_pos.le
        fun z => by rw [abs_of_nonneg (hQε_nn z)]; simpa using hQε_le z
    have hint_Qε2 : Integrable (fun z : Fin n → ℝ => (Qε z) ^ 2 * Real.exp (-F z)) :=
      integrable_poly_mul_gaussian hdecay (hQε_cont.pow 2).aestronglyMeasurable (C_g := MQε ^ 2) (k := 0)
        (sq_nonneg MQε) fun z => by
          rw [abs_of_nonneg (sq_nonneg _), pow_zero, mul_one]
          exact pow_le_pow_left₀ (hQε_nn z) (hQε_le z) 2
    -- Threshold `t₀ > 0` so `t ≤ t₀` ensures `t * Mh ≤ min 1 ((m₀ / 2) * (ρ / 2)^2)` and `t^2 * MQε ≤ 1`!
    let t₀ : ℝ := min (min (1 / Mh) ((m₀ * (ρ / 2) ^ 2) / (2 * Mh))) (1 / (Real.sqrt MQε + 1))
    have ht₀_pos : 0 < t₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    -- Pointwise Prékopa–Leindler inequality for ANY `t ∈ (0, t₀]`!
    have hpl_step : ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
          t * (∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x)) ≤
        (∫ x : Fin n → ℝ, Qε x * Real.exp (-F x)) +
          2 * t ^ 2 * (∫ x : Fin n → ℝ, (Qε x) ^ 2 * Real.exp (-F x)) := by
      intro t ht_pos ht_le
      have htMh_le1 : t * Mh ≤ 1 := by
        have h1 : t ≤ 1 / Mh := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
        exact (le_div_iff₀ hMh_pos).mp h1
      have htMh_le_rho : t * Mh ≤ (m₀ / 2) * (ρ / 2) ^ 2 := by
        have h1 : t ≤ (m₀ * (ρ / 2) ^ 2) / (2 * Mh) := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Mh)).mp h1
        linarith
      have ht2Q_le1 : t ^ 2 * MQε ≤ 1 := by
        have h1 : t ≤ 1 / (Real.sqrt MQε + 1) := ht_le.trans (min_le_right _ _)
        have h2 : t * (Real.sqrt MQε + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
        have h3 : t * Real.sqrt MQε ≤ 1 := by nlinarith [ht_pos]
        have h4 : (t * Real.sqrt MQε) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow, Real.sq_sqrt hMQε_pos.le] at h4; linarith
      let f_t : (Fin n → ℝ) → ℝ := fun x => Real.exp (-F x + t * htilde x)
      let g_t : (Fin n → ℝ) → ℝ := fun x => Real.exp (-F x - t * htilde x)
      let m_t : (Fin n → ℝ) → ℝ := fun z => Real.exp (-F z + t ^ 2 * Qε z)
      have hdec_f : HasGaussianDecay f_t := by
        obtain ⟨_, _, C, c, hC, hc, hb⟩ := hdecay
        refine ⟨Real.continuous_exp.comp (hF_cont.neg.add (continuous_const.mul (hh_cont.sub continuous_const))),
          fun _ => Real.exp_pos _, C * Real.exp 1, c, by positivity, hc, fun x => ?_⟩
        dsimp only [f_t]; rw [Real.exp_add]
        have h1 : Real.exp (t * htilde x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          calc t * htilde x ≤ t * |htilde x| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
            _ ≤ t * Mh := mul_le_mul_of_nonneg_left (hMh x) ht_pos.le
            _ ≤ 1 := htMh_le1)
        calc Real.exp (-F x) * Real.exp (t * htilde x)
            ≤ (C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)) * Real.exp 1 :=
              mul_le_mul (hb x) h1 (Real.exp_pos _).le (by positivity)
          _ = C * Real.exp 1 * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2) := by ring
      have hdec_g : HasGaussianDecay g_t := by
        obtain ⟨_, _, C, c, hC, hc, hb⟩ := hdecay
        refine ⟨Real.continuous_exp.comp (hF_cont.neg.sub (continuous_const.mul (hh_cont.sub continuous_const))),
          fun _ => Real.exp_pos _, C * Real.exp 1, c, by positivity, hc, fun x => ?_⟩
        dsimp only [g_t]; rw [sub_eq_add_neg, Real.exp_add]
        have h1 : Real.exp (-(t * htilde x)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          calc -(t * htilde x) ≤ t * |htilde x| := by
                have := neg_abs_le (htilde x); nlinarith
            _ ≤ t * Mh := mul_le_mul_of_nonneg_left (hMh x) ht_pos.le
            _ ≤ 1 := htMh_le1)
        calc Real.exp (-F x) * Real.exp (-(t * htilde x))
            ≤ (C * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2)) * Real.exp 1 :=
              mul_le_mul (hb x) h1 (Real.exp_pos _).le (by positivity)
          _ = C * Real.exp 1 * Real.exp (-c * ∑ i : Fin n, (x i) ^ 2) := by ring
      have hdec_m : HasGaussianDecay m_t := by
        obtain ⟨_, _, C, c, hC, hc, hb⟩ := hdecay
        refine ⟨Real.continuous_exp.comp (hF_cont.neg.add (continuous_const.mul hQε_cont)),
          fun _ => Real.exp_pos _, C * Real.exp 1, c, by positivity, hc, fun z => ?_⟩
        dsimp only [m_t]; rw [Real.exp_add]
        have h1 : Real.exp (t ^ 2 * Qε z) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          calc t ^ 2 * Qε z ≤ t ^ 2 * MQε := mul_le_mul_of_nonneg_left (hQε_le z) (sq_nonneg t)
            _ ≤ 1 := ht2Q_le1)
        calc Real.exp (-F z) * Real.exp (t ^ 2 * Qε z)
            ≤ (C * Real.exp (-c * ∑ i : Fin n, (z i) ^ 2)) * Real.exp 1 :=
              mul_le_mul (hb z) h1 (Real.exp_pos _).le (by positivity)
          _ = C * Real.exp 1 * Real.exp (-c * ∑ i : Fin n, (z i) ^ 2) := by ring
      -- Verify Prékopa–Leindler pointwise hypothesis: `f_t(x)^{1/2} * g_t(y)^{1/2} ≤ m_t((x + y)/2)`!
      have hpl_hyp : ∀ x y : Fin n → ℝ,
          f_t x ^ (1 - (1 / 2 : ℝ)) * g_t y ^ (1 / 2 : ℝ) ≤ m_t ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) :=
        fun x y => brascamp_lieb_compact_pl_hyp hm₀ hF hgF hHF_cont hHF_pd hHF_bounds hh hgh_cont
          hsupp hε_pos hε_lt hρ_pos hρ_le_half ht_pos hMh htMh_le_rho
          (fun i j z hz w hw hd => hρHF i j z hz w hw (hd.trans_le (hρ_le_HF i j)))
          (fun i z hz w hw hd => hρgh i z hz w hw (hd.trans_le (hρ_le_gh i))) x y
      -- Apply `prekopa_leindler_nd` with `θ = 1/2`!
      have hpl := prekopa_leindler_nd (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        hdec_f hdec_g hdec_m hpl_hyp
      -- Lower-bound BOTH `∫ f_t` and `∫ g_t` using `exp_taylor_lower_unit`!
      have hf_low : Z + (t ^ 2 / 2) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
          t ^ 3 * (∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x)) ≤ ∫ x : Fin n → ℝ, f_t x := by
        have hpt : ∀ x : Fin n → ℝ,
            Real.exp (-F x) + t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x)) -
              t ^ 3 * (|htilde x| ^ 3 * Real.exp (-F x)) ≤ f_t x := fun x => by
          dsimp only [f_t]; rw [Real.exp_add]
          have htu : |t * htilde x| ≤ 1 := by
            rw [abs_mul, abs_of_pos ht_pos]
            exact (mul_le_mul_of_nonneg_left (hMh x) ht_pos.le).trans htMh_le1
          have h1 := mul_le_mul_of_nonneg_left (exp_taylor_lower_unit htu) (Real.exp_pos (-F x)).le
          rw [abs_mul, abs_of_pos ht_pos, mul_pow] at h1
          linarith
        have hint_h1 : Integrable (fun x : Fin n → ℝ => htilde x * Real.exp (-F x)) :=
          integrable_poly_mul_gaussian hdecay (hh_cont.sub continuous_const).aestronglyMeasurable
            (C_g := Mh) (k := 0) hMh_pos.le fun x => by simpa using hMh x
        have hint12 : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) + t * (htilde x * Real.exp (-F x))) :=
          hZ_int.add (hint_h1.const_mul t)
        have hint123 : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) + t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x))) :=
          hint12.add (hint_h2.const_mul (t ^ 2 / 2))
        have hint_lhs : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) + t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x)) -
              t ^ 3 * (|htilde x| ^ 3 * Real.exp (-F x))) :=
          hint123.sub (hint_h3.const_mul (t ^ 3))
        have hmono := integral_mono hint_lhs (hasGaussianDecay_integrable hdec_f) hpt
        rw [integral_sub hint123 (hint_h3.const_mul (t ^ 3)),
            integral_add hint12 (hint_h2.const_mul (t ^ 2 / 2)),
            integral_add hZ_int (hint_h1.const_mul t),
            integral_const_mul, integral_const_mul, integral_const_mul, hhtilde_mean, mul_zero, add_zero] at hmono
        exact hmono
      have hg_low : Z + (t ^ 2 / 2) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
          t ^ 3 * (∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x)) ≤ ∫ x : Fin n → ℝ, g_t x := by
        have hpt : ∀ x : Fin n → ℝ,
            Real.exp (-F x) - t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x)) -
              t ^ 3 * (|htilde x| ^ 3 * Real.exp (-F x)) ≤ g_t x := fun x => by
          dsimp only [g_t]; rw [sub_eq_add_neg (-F x), Real.exp_add]
          have htu : |-(t * htilde x)| ≤ 1 := by
            rw [abs_neg, abs_mul, abs_of_pos ht_pos]
            exact (mul_le_mul_of_nonneg_left (hMh x) ht_pos.le).trans htMh_le1
          have h1 := mul_le_mul_of_nonneg_left (exp_taylor_lower_unit htu) (Real.exp_pos (-F x)).le
          rw [abs_neg, abs_mul, abs_of_pos ht_pos, mul_pow] at h1
          linarith
        have hint_h1 : Integrable (fun x : Fin n → ℝ => htilde x * Real.exp (-F x)) :=
          integrable_poly_mul_gaussian hdecay (hh_cont.sub continuous_const).aestronglyMeasurable
            (C_g := Mh) (k := 0) hMh_pos.le fun x => by simpa using hMh x
        have hint12 : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) - t * (htilde x * Real.exp (-F x))) :=
          hZ_int.sub (hint_h1.const_mul t)
        have hint123 : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) - t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x))) :=
          hint12.add (hint_h2.const_mul (t ^ 2 / 2))
        have hint_lhs : Integrable (fun x : Fin n → ℝ =>
            Real.exp (-F x) - t * (htilde x * Real.exp (-F x)) +
              (t ^ 2 / 2) * ((htilde x) ^ 2 * Real.exp (-F x)) -
              t ^ 3 * (|htilde x| ^ 3 * Real.exp (-F x))) :=
          hint123.sub (hint_h3.const_mul (t ^ 3))
        have hmono := integral_mono hint_lhs (hasGaussianDecay_integrable hdec_g) hpt
        rw [integral_sub hint123 (hint_h3.const_mul (t ^ 3)),
            integral_add hint12 (hint_h2.const_mul (t ^ 2 / 2)),
            integral_sub hZ_int (hint_h1.const_mul t),
            integral_const_mul, integral_const_mul, integral_const_mul, hhtilde_mean, mul_zero, sub_zero] at hmono
        exact hmono
      -- Upper-bound `∫ m_t` using `exp_taylor_upper_unit`!
      have hm_hi : ∫ z : Fin n → ℝ, m_t z ≤
          Z + t ^ 2 * (∫ z : Fin n → ℝ, Qε z * Real.exp (-F z)) +
          2 * t ^ 4 * (∫ z : Fin n → ℝ, (Qε z) ^ 2 * Real.exp (-F z)) := by
        have hpt : ∀ z : Fin n → ℝ,
            m_t z ≤ Real.exp (-F z) + t ^ 2 * (Qε z * Real.exp (-F z)) +
              2 * t ^ 4 * ((Qε z) ^ 2 * Real.exp (-F z)) := fun z => by
          dsimp only [m_t]; rw [Real.exp_add]
          have hw0 : 0 ≤ t ^ 2 * Qε z := mul_nonneg (sq_nonneg t) (hQε_nn z)
          have hw1 : t ^ 2 * Qε z ≤ 1 := (mul_le_mul_of_nonneg_left (hQε_le z) (sq_nonneg t)).trans ht2Q_le1
          have h1 := mul_le_mul_of_nonneg_left (exp_taylor_upper_unit hw0 hw1) (Real.exp_pos (-F z)).le
          linarith
        have hint12 : Integrable (fun z : Fin n → ℝ =>
            Real.exp (-F z) + t ^ 2 * (Qε z * Real.exp (-F z))) :=
          hZ_int.add (hint_Qε.const_mul (t ^ 2))
        have hint_rhs : Integrable (fun z : Fin n → ℝ =>
            Real.exp (-F z) + t ^ 2 * (Qε z * Real.exp (-F z)) +
              2 * t ^ 4 * ((Qε z) ^ 2 * Real.exp (-F z))) :=
          hint12.add (hint_Qε2.const_mul (2 * t ^ 4))
        have hmono := integral_mono (hasGaussianDecay_integrable hdec_m) hint_rhs hpt
        rw [integral_add hint12 (hint_Qε2.const_mul (2 * t ^ 4)),
            integral_add hZ_int (hint_Qε.const_mul (t ^ 2)),
            integral_const_mul, integral_const_mul] at hmono
        exact hmono
      -- Combine `L ≤ (∫ f_t)^{1/2} (∫ g_t)^{1/2} ≤ ∫ m_t ≤ R`, subtract `Z`, divide by `t^2 > 0`!
      let L : ℝ := Z + (t ^ 2 / 2) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
        t ^ 3 * (∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x))
      have hL_le_m : L ≤ ∫ z : Fin n → ℝ, m_t z := by
        by_cases hL0 : 0 ≤ L
        · have h1m : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
          rw [h1m] at hpl
          have h1 : L ^ (1 / 2 : ℝ) ≤ (∫ x : Fin n → ℝ, f_t x) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hL0 hf_low (by norm_num)
          have h2 : L ^ (1 / 2 : ℝ) ≤ (∫ x : Fin n → ℝ, g_t x) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hL0 hg_low (by norm_num)
          have hprod : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
            rcases eq_or_lt_of_le hL0 with hL_eq | hLp
            · rw [← hL_eq]; simp
            · rw [← Real.rpow_add hLp]; norm_num
          calc L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := hprod
            _ ≤ (∫ x : Fin n → ℝ, f_t x) ^ (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, g_t x) ^ (1 / 2 : ℝ) :=
                mul_le_mul h1 h2 (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg (hasGaussianDecay_integral_pos hdec_f).le _)
            _ ≤ ∫ z : Fin n → ℝ, m_t z := hpl
        · linarith [hasGaussianDecay_integral_pos hdec_m]
      have hcomb : t ^ 2 * ((1 / 2 : ℝ) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
          t * (∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x))) ≤
          t ^ 2 * ((∫ z : Fin n → ℝ, Qε z * Real.exp (-F z)) +
          2 * t ^ 2 * (∫ z : Fin n → ℝ, (Qε z) ^ 2 * Real.exp (-F z))) := by
        dsimp only [L] at hL_le_m; linarith
      exact le_of_mul_le_mul_left hcomb (pow_pos ht_pos 2)
    -- Eliminate `t → 0+` without filters!
    have hQε_int_eq : ∫ z : Fin n → ℝ, Qε z * Real.exp (-F z) =
        (1 / (2 * (1 - 2 * ε))) * (∫ x : Fin n → ℝ, Q0 x * Real.exp (-F x)) + (ε / (2 * m₀)) * Z := by
      have hrew : (fun z : Fin n → ℝ => Qε z * Real.exp (-F z)) =
          fun z => (1 / (2 * (1 - 2 * ε))) * (Q0 z * Real.exp (-F z)) + (ε / (2 * m₀)) * Real.exp (-F z) :=
        funext fun z => by dsimp only [Qε]; ring
      rw [hrew, integral_add (hint_Q0.const_mul _) (hZ_int.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← hQε_int_eq]
    by_contra hgt; push Not at hgt
    let gap : ℝ := (1 / 2 : ℝ) * (∫ x : Fin n → ℝ, (htilde x) ^ 2 * Real.exp (-F x)) -
      ∫ z : Fin n → ℝ, Qε z * Real.exp (-F z)
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    let A3 : ℝ := ∫ x : Fin n → ℝ, |htilde x| ^ 3 * Real.exp (-F x)
    let A4 : ℝ := ∫ z : Fin n → ℝ, (Qε z) ^ 2 * Real.exp (-F z)
    have hA3_nn : 0 ≤ A3 := integral_nonneg fun x => mul_nonneg (pow_nonneg (abs_nonneg _) 3) (Real.exp_pos _).le
    have hA4_nn : 0 ≤ A4 := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    let t : ℝ := min (min t₀ 1) (gap / (2 * (A3 + 2 * A4 + 1)))
    have ht_pos : 0 < t := lt_min (lt_min ht₀_pos zero_lt_one) (by positivity)
    have ht_le_t₀ : t ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have ht_small : t * (A3 + 2 * A4 + 1) ≤ gap / 2 := by
      have h1 : t ≤ gap / (2 * (A3 + 2 * A4 + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (A3 + 2 * A4 + 1))).mp h1
      linarith
    have hstep := hpl_step t ht_pos ht_le_t₀
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    have hrem_le : t * A3 + 2 * t ^ 2 * A4 ≤ t * (A3 + 2 * A4 + 1) := by nlinarith
    dsimp only [gap, A3, A4] at hstep ht_small hrem_le
    linarith
  -- Eliminate `ε → 0+` without filters!
  by_contra hgt; push Not at hgt
  let LHS : ℝ := ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x)
  let RHS : ℝ := ∫ x : Fin n → ℝ, Q0 x * Real.exp (-F x)
  have hRHS_nn : 0 ≤ RHS := integral_nonneg fun x => mul_nonneg (hQ0_nn x) (Real.exp_pos _).le
  let gap : ℝ := LHS - RHS
  have hgap_pos : 0 < gap := by dsimp only [gap, LHS, RHS]; linarith
  let ε : ℝ := min (1 / 8 : ℝ) (gap / (4 * (4 * RHS + Z / m₀ + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le_eighth : ε ≤ 1 / 8 := min_le_left _ _
  have h1m : 1 / (1 - 2 * ε) ≤ 1 + 4 * ε := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * ε)]
    nlinarith
  have hstep := heps_step ε hε_pos hε_lt
  have hmul2 : LHS ≤ (1 / (1 - 2 * ε)) * RHS + (ε / m₀) * Z := by
    have hne1 : 1 - 2 * ε ≠ 0 := by linarith
    have heq1 : 2 * ((1 / (2 * (1 - 2 * ε))) * RHS) = (1 / (1 - 2 * ε)) * RHS := by field_simp
    have heq2 : 2 * ((ε / (2 * m₀)) * Z) = (ε / m₀) * Z := by field_simp
    dsimp only [LHS, RHS, htilde] at hstep ⊢; linarith
  have hbound : LHS ≤ RHS + ε * (4 * RHS + Z / m₀) := by
    have h1 : (1 / (1 - 2 * ε)) * RHS ≤ (1 + 4 * ε) * RHS := mul_le_mul_of_nonneg_right h1m hRHS_nn
    have h2 : (ε / m₀) * Z = ε * (Z / m₀) := by ring
    linarith
  have hε_small : ε * (4 * RHS + Z / m₀ + 1) ≤ gap / 4 := by
    have h1 : ε ≤ gap / (4 * (4 * RHS + Z / m₀ + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (4 * RHS + Z / m₀ + 1))).mp h1
    linarith
  dsimp only [gap] at hε_small
  linarith

/-- Local metric gradient upper bound with respect to the Riemannian metric `HF(y)` (Section 4.2):
at every `y`, for every `ε > 0`, there is `δ > 0` such that `‖z - y‖ < δ` implies
`|h z - h y| ≤ (G y + ε) * √((z - y)ᵀ HF(y) (z - y))`. -/
def HasLocalMetricGrad {n : ℕ} (HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h G : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ z : Fin n → ℝ, ‖z - y‖ < δ →
    |h z - h y| ≤ (G y + ε) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))

/-- `HasLocalMetricGrad` immediately implies continuity of `h`. -/
lemma continuous_of_hasLocalMetricGrad {n : ℕ}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hHF_upper : ∀ x v : Fin n → ℝ, dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h G : (Fin n → ℝ) → ℝ} (hloc : HasLocalMetricGrad HF h G) :
    Continuous h := by
  rw [Metric.continuous_iff]
  intro y ε hε
  obtain ⟨δ₀, hδ₀, hbound⟩ := hloc y 1 zero_lt_one
  let C : ℝ := (|G y| + 1) * Real.sqrt (M₀ * (n : ℝ)) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC_pos), fun z hz => ?_⟩
  rw [dist_eq_norm] at hz
  have hz1 : ‖z - y‖ < δ₀ := hz.trans_le (min_le_left _ _)
  have hz2 : ‖z - y‖ < ε / C := hz.trans_le (min_le_right _ _)
  have hdot : dotProduct (z - y) (z - y) ≤ (n : ℝ) * ‖z - y‖ ^ 2 := by
    unfold dotProduct
    calc ∑ i : Fin n, (z - y) i * (z - y) i
        ≤ ∑ _i : Fin n, ‖z - y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi : |(z - y) i| ≤ ‖z - y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z - y) i
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (n : ℝ) * ‖z - y‖ ^ 2 := by simp
  have hsqrt : Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) ≤
      Real.sqrt (M₀ * (n : ℝ)) * ‖z - y‖ := by
    calc Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))
        ≤ Real.sqrt (M₀ * ((n : ℝ) * ‖z - y‖ ^ 2)) :=
          Real.sqrt_le_sqrt ((hHF_upper y (z - y)).trans (mul_le_mul_of_nonneg_left hdot hM₀))
      _ = Real.sqrt (M₀ * (n : ℝ)) * Real.sqrt (‖z - y‖ ^ 2) := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (M₀ * (n : ℝ)) * ‖z - y‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  rw [Real.dist_eq]
  have hb := hbound z hz1
  have hG_le : G y + 1 ≤ |G y| + 1 := by linarith [le_abs_self (G y)]
  calc |h z - h y|
      ≤ (G y + 1) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := hb
    _ ≤ (|G y| + 1) * (Real.sqrt (M₀ * (n : ℝ)) * ‖z - y‖) :=
        mul_le_mul hG_le hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ < C * (ε / C) := by
        have h1 : (|G y| + 1) * Real.sqrt (M₀ * (n : ℝ)) < C := by dsimp only [C]; linarith
        have h2 : (|G y| + 1) * (Real.sqrt (M₀ * (n : ℝ)) * ‖z - y‖) ≤ C * ‖z - y‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
        exact h2.trans_lt (mul_lt_mul_of_pos_left hz2 hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Connectedness / supremum segment bound from `HasLocalMetricGrad`:
if `G(x + t • v) * √(vᵀ HF(x + t • v) v) ≤ B` for all `t ∈ [0, 1]`, then `|h (x + v) - h x| ≤ B`! -/
lemma segment_bound_of_local_metric_grad {n : ℕ}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hHF_upper : ∀ x v : Fin n → ℝ, dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h G : (Fin n → ℝ) → ℝ} (hloc : HasLocalMetricGrad HF h G)
    (x v : Fin n → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G (x + t • v) * Real.sqrt (dotProduct v ((HF (x + t • v)).mulVec v)) ≤ B) :
    |h (x + v) - h x| ≤ B := by
  by_cases hv0 : v = 0
  · subst hv0; simp [hB_nn]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hh_cont : Continuous h := continuous_of_hasLocalMetricGrad hM₀ hHF_upper hloc
  have hseg_cont : Continuous (fun t : ℝ => h (x + t • v)) :=
    hh_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  -- Prove `|h (x + v) - h x| ≤ B + ε` for every `ε > 0`!
  suffices hall : ∀ ε > 0, |h (x + v) - h x| ≤ B + ε by
    by_contra hgt; push Not at hgt
    have := hall ((|h (x + v) - h x| - B) / 2) (by linarith)
    linarith
  intro ε hε
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∀ s ∈ Set.Icc (0 : ℝ) t, |h (x + s • v) - h x| ≤ (B + ε) * s}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1
    subst this; simp⟩
  have hSbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_ge0 : 0 ≤ tStar := le_csSup hSbdd h0S
  have htStar_le1 : tStar ≤ 1 := csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2
  -- Show `tStar ∈ S` by continuity!
  have htStar_S : tStar ∈ S := by
    refine ⟨⟨htStar_ge0, htStar_le1⟩, fun s hs => ?_⟩
    by_cases hslt : s < tStar
    · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hslt
      exact htS.2 s ⟨hs.1, hst.le⟩
    · have hseq : s = tStar := le_antisymm hs.2 (le_of_not_gt hslt)
      rw [hseq]
      by_contra hgt; push Not at hgt
      let gap : ℝ := |h (x + tStar • v) - h x| - (B + ε) * tStar
      have hgap : 0 < gap := by dsimp only [gap]; linarith
      have hmem : {r : ℝ | gap / 2 < |h (x + r • v) - h x| - (B + ε) * r} ∈ nhds tStar :=
        (isOpen_lt continuous_const ((hseg_cont.sub continuous_const).abs.sub (continuous_const.mul continuous_id))).mem_nhds
          (by change gap / 2 < |h (x + tStar • v) - h x| - (B + ε) * tStar; dsimp only [gap]; linarith)
      rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨δ, hδ, hδ_sub⟩ := hmem
      by_cases hs0 : tStar = 0
      · rw [hs0, zero_smul, add_zero, sub_self, abs_zero, mul_zero] at hgt; linarith
      · have hs_pos : 0 < tStar := lt_of_le_of_ne htStar_ge0 (Ne.symm hs0)
        obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show max 0 (tStar - δ / 2) < tStar from
          max_lt hs_pos (by linarith))
        have ht_le : t ≤ tStar := le_csSup hSbdd htS
        have ht_dist : dist t tStar < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          have : tStar - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) hst
          linarith
        have hpos_t : gap / 2 < |h (x + t • v) - h x| - (B + ε) * t := hδ_sub ht_dist
        have hle_t := htS.2 t ⟨htS.1.1, le_rfl⟩
        linarith
  -- Show `tStar = 1` (otherwise extend strictly past `tStar` using `hloc` at `x + tStar • v`)!
  have htStar_eq1 : tStar = 1 := by
    by_contra hne
    have hlt1 : tStar < 1 := lt_of_le_of_ne htStar_le1 hne
    let yStar : Fin n → ℝ := x + tStar • v
    let q : ℝ := Real.sqrt (dotProduct v ((HF yStar).mulVec v))
    let ε' : ℝ := ε / (2 * (q + 1))
    have hε'_pos : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ_b⟩ := hloc yStar ε' hε'_pos
    let dt : ℝ := min ((1 - tStar) / 2) (δ / (2 * ‖v‖))
    have hdt_pos : 0 < dt := lt_min (by linarith) (by positivity)
    have ht_ext : tStar + dt ∈ S := by
      refine ⟨⟨by linarith, by have := min_le_left ((1 - tStar) / 2) (δ / (2 * ‖v‖)); linarith⟩,
        fun s hs => ?_⟩
      by_cases hst : s ≤ tStar
      · exact htStar_S.2 s ⟨hs.1, hst⟩
      · push Not at hst
        have hs_sub : ‖(x + s • v) - yStar‖ < δ := by
          have hrew : (x + s • v) - yStar = (s - tStar) • v := by
            dsimp only [yStar]; ext i; simp; ring
          rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have h1 : s - tStar ≤ δ / (2 * ‖v‖) := by
            have hle := min_le_right ((1 - tStar) / 2) (δ / (2 * ‖v‖))
            dsimp only [dt] at hs
            linarith [hs.2]
          calc (s - tStar) * ‖v‖ ≤ (δ / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 hv_pos.le
            _ = δ / 2 := by field_simp
            _ < δ := by linarith
        have hstep := hδ_b (x + s • v) hs_sub
        have hrew : (x + s • v) - yStar = (s - tStar) • v := by
          dsimp only [yStar]; ext i; simp; ring
        rw [hrew, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hstep
        have hsqrt_eq : Real.sqrt ((s - tStar) * ((s - tStar) * dotProduct v ((HF yStar).mulVec v))) =
            (s - tStar) * q := by
          have h1 : (s - tStar) * ((s - tStar) * dotProduct v ((HF yStar).mulVec v)) =
              (s - tStar) ^ 2 * dotProduct v ((HF yStar).mulVec v) := by ring
          rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rw [hsqrt_eq] at hstep
        have hBy : G yStar * q ≤ B := hB tStar ⟨htStar_ge0, htStar_le1⟩
        have hεq : ε' * q ≤ ε / 2 := by
          dsimp only [ε']
          have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
          have h1 : q / (q + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hrew2 : ε / (2 * (q + 1)) * q = (ε / 2) * (q / (q + 1)) := by field_simp
          rw [hrew2]; nlinarith
        have hinc : |h (x + s • v) - h yStar| ≤ (B + ε) * (s - tStar) := by
          have h1 : (G yStar + ε') * ((s - tStar) * q) = (G yStar * q + ε' * q) * (s - tStar) := by ring
          rw [h1] at hstep
          exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        have hprev := htStar_S.2 tStar ⟨htStar_ge0, le_rfl⟩
        have htri : |h (x + s • v) - h x| ≤ |h (x + s • v) - h yStar| + |h yStar - h x| := by
          have := abs_add_le (h (x + s • v) - h yStar) (h yStar - h x)
          simpa only [sub_add_sub_cancel] using this
        dsimp only [yStar] at htri hinc
        linarith
    have := le_csSup hSbdd ht_ext
    linarith
  have h1 := htStar_S.2 1 ⟨zero_le_one, htStar_eq1.ge⟩
  simpa [one_smul] using h1

/-- Canonical smooth 1D cutoff bump (`1` on `[-1, 1]`, `0` outside `(-2, 2)`). -/
noncomputable def bumpCutoff1D : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Canonical smooth 1D mollifier bump (`1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`). -/
noncomputable def bumpMol1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Normalization constant `∫ bumpMol1D ≥ 1 > 0`. -/
noncomputable def molNorm1D : ℝ := ∫ t : ℝ, bumpMol1D t

lemma molNorm1D_ge_one : 1 ≤ molNorm1D := by
  unfold molNorm1D
  have hint : Integrable (fun t : ℝ => bumpMol1D t) :=
    bumpMol1D.continuous.integrable_of_hasCompactSupport bumpMol1D.hasCompactSupport
  have hsub : ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), bumpMol1D t ≤ ∫ t : ℝ, bumpMol1D t :=
    setIntegral_le_integral hint (Eventually.of_forall fun t => bumpMol1D.nonneg)
  have heq : ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), bumpMol1D t = 1 := by
    have h1 : Set.EqOn (fun t : ℝ => bumpMol1D t) (fun _ => (1 : ℝ)) (Set.Icc (-1 / 2) (1 / 2)) :=
      fun t ht => bumpMol1D.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        change -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

/-- Smooth `n`-D radial-box cutoff `χ_R(y) = ∏_i bumpCutoff1D (y_i / R)` (`R > 0`). -/
noncomputable def smoothCutoffND (n : ℕ) (R : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, bumpCutoff1D (y i / R)

/-- Exact partial derivative `i` of `smoothCutoffND n R`. -/
noncomputable def gradCutoffND (n : ℕ) (R : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (deriv bumpCutoff1D (y i / R) / R) * ∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / R)

lemma smoothCutoffND_props (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (∀ y, 0 ≤ smoothCutoffND n R y ∧ smoothCutoffND n R y ≤ 1) ∧
    (∀ y, ‖y‖ ≤ R → smoothCutoffND n R y = 1) ∧
    (∀ y, 2 * R ≤ ‖y‖ → smoothCutoffND n R y = 0) ∧
    (∀ y, HasFDerivAt (smoothCutoffND n R) (dotCLM (gradCutoffND n R y)) y) ∧
    Continuous (gradCutoffND n R) ∧
    (∀ y, ‖y‖ < R → gradCutoffND n R y = 0) ∧
    (∃ Cβ : ℝ, 0 < Cβ ∧ ∀ y i, |gradCutoffND n R y i| ≤ Cβ / R) := by
  have hb_diff : Differentiable ℝ (fun t : ℝ => bumpCutoff1D t) :=
    (bumpCutoff1D.contDiff (n := 1)).differentiable (by decide)
  have hdb_cont : Continuous (deriv bumpCutoff1D) :=
    (bumpCutoff1D.contDiff (n := 2)).continuous_deriv (by decide)
  have h1 : ∀ y, 0 ≤ smoothCutoffND n R y ∧ smoothCutoffND n R y ≤ 1 := fun y =>
    ⟨Finset.prod_nonneg fun _ _ => bumpCutoff1D.nonneg,
     finset_prod_le_one (fun _ _ => bumpCutoff1D.nonneg) (fun _ _ => bumpCutoff1D.le_one)⟩
  have h2 : ∀ y, ‖y‖ ≤ R → smoothCutoffND n R y = 1 := fun y hy => by
    unfold smoothCutoffND
    refine Finset.prod_eq_one fun i _ => bumpCutoff1D.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR]
    change |y i| / R ≤ 1
    rw [div_le_one hR]
    exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans hy
  have h3 : ∀ y, 2 * R ≤ ‖y‖ → smoothCutoffND n R y = 0 := fun y hy => by
    by_cases hn0 : n = 0
    · subst hn0; have hy0 : y = 0 := funext fun i => i.elim0; rw [hy0, norm_zero] at hy; linarith
    · rw [Pi.norm_def] at hy
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖y i‖₊)
      have heq : ((Finset.univ.sup fun i : Fin n => ‖y i‖₊ : NNReal) : ℝ) = |y i₀| := by
        rw [hi₀]; simp [Real.norm_eq_abs]
      rw [heq] at hy
      unfold smoothCutoffND
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) (bumpCutoff1D.zero_of_le_dist ?_)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, bumpCutoff1D]
      exact (le_div_iff₀ hR).mpr hy
  have h4 : ∀ y, HasFDerivAt (smoothCutoffND n R) (dotCLM (gradCutoffND n R y)) y := fun y => by
    have hfac : ∀ i : Fin n, HasFDerivAt (fun w : Fin n → ℝ => bumpCutoff1D (w i / R))
        ((deriv bumpCutoff1D (y i / R) / R) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) y := by
      intro i
      have hcoord : HasFDerivAt (fun w : Fin n → ℝ => w i / R)
          ((R⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) y := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := y)).const_smul R⁻¹
        have hfun : (R⁻¹ • ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) =
            (fun w : Fin n → ℝ => w i / R) := by
          funext w; simp [div_eq_inv_mul]
        rwa [hfun] at h1
      have hd := (hb_diff (y i / R)).hasDerivAt.comp_hasFDerivAt y hcoord
      have hd_eq : deriv (fun t : ℝ => bumpCutoff1D t) (y i / R) •
          ((R⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) =
          (deriv bumpCutoff1D (y i / R) / R) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
        ext v; simp [smul_eq_mul, div_eq_mul_inv]; ring
      simpa only [Function.comp_def, hd_eq] using hd
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => hfac i
    have heq_fderiv : (∑ i ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / R)) •
          ((deriv bumpCutoff1D (y i / R) / R) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))) =
        dotCLM (gradCutoffND n R y) := by
      ext v
      simp only [dotCLM_apply, dotProduct, gradCutoffND, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← heq_fderiv]
    exact hprod
  have h5 : Continuous (gradCutoffND n R) := by
    refine continuous_pi fun i => Continuous.mul ?_ ?_
    · exact (hdb_cont.comp ((continuous_apply i : Continuous fun y : Fin n → ℝ => y i).div_const R)).div_const R
    · exact continuous_finsetProd _ fun j _ =>
        bumpCutoff1D.continuous.comp ((continuous_apply j : Continuous fun y : Fin n → ℝ => y j).div_const R)
  have h6 : ∀ y, ‖y‖ < R → gradCutoffND n R y = 0 := fun y hy => by
    ext i
    have h1i : |y i / R| < 1 := by
      rw [abs_div, abs_of_pos hR, div_lt_one hR]
      exact (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans_lt hy
    have hev : (fun t : ℝ => bumpCutoff1D t) =ᶠ[nhds (y i / R)] fun _ => 1 :=
      bumpCutoff1D.eventuallyEq_one_of_mem_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact h1i)
    have hd0 : deriv bumpCutoff1D (y i / R) = 0 := by
      have := (hasDerivAt_const (y i / R) (1 : ℝ)).congr_of_eventuallyEq hev
      exact this.deriv
    simp [gradCutoffND, hd0]
  have h7 : ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ y i, |gradCutoffND n R y i| ≤ Cβ / R := by
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩ hdb_cont.abs.continuousOn
    refine ⟨|deriv bumpCutoff1D t₀| + 1, by positivity, fun y i => ?_⟩
    have hdb_le : |deriv bumpCutoff1D (y i / R)| ≤ |deriv bumpCutoff1D t₀| + 1 := by
      by_cases ht : |y i / R| ≤ 2
      · have hmem : y i / R ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp ht
        linarith [show |deriv bumpCutoff1D (y i / R)| ≤ |deriv bumpCutoff1D t₀| from ht₀ hmem]
      · push Not at ht
        have hev : (fun t : ℝ => bumpCutoff1D t) =ᶠ[nhds (y i / R)] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds ht) fun t ht' =>
            bumpCutoff1D.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt ht')
        have hd0 : deriv bumpCutoff1D (y i / R) = 0 :=
          ((hasDerivAt_const (y i / R) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        rw [hd0, abs_zero]; positivity
    dsimp only [gradCutoffND]
    rw [abs_mul, abs_div, abs_of_pos hR]
    have hprod_le : |∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / R)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => bumpCutoff1D.nonneg)]
      exact finset_prod_le_one (fun _ _ => bumpCutoff1D.nonneg) (fun _ _ => bumpCutoff1D.le_one)
    calc |deriv bumpCutoff1D (y i / R)| / R * |∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / R)|
        ≤ (|deriv bumpCutoff1D t₀| + 1) / R * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hdb_le hR.le) hprod_le (abs_nonneg _) (by positivity)
      _ = (|deriv bumpCutoff1D t₀| + 1) / R := mul_one _
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Product smooth mollifier kernel `K_r(u) = ∏_i (molNorm1D * r)⁻¹ * bumpMol1D (u_i / r)` (`r > 0`). -/
noncomputable def mollifierND (n : ℕ) (r : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (molNorm1D * r)⁻¹ * bumpMol1D (u i / r)

/-- Exact partial derivative `i` of `mollifierND n r`. -/
noncomputable def gradMolND (n : ℕ) (r : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((molNorm1D * r)⁻¹ * (deriv bumpMol1D (u i / r) / r)) *
    ∏ j ∈ Finset.univ.erase i, (molNorm1D * r)⁻¹ * bumpMol1D (u j / r)

lemma mollifierND_props (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ u, 0 ≤ mollifierND n r u) ∧
    (∀ u, r ≤ ‖u‖ → mollifierND n r u = 0) ∧
    (∫ u : Fin n → ℝ, mollifierND n r u = 1) ∧
    (∀ u, HasFDerivAt (mollifierND n r) (dotCLM (gradMolND n r u)) u) ∧
    Continuous (gradMolND n r) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ u i, |gradMolND n r u i| ≤ M) := by
  have hm_pos : 0 < molNorm1D := lt_of_lt_of_le zero_lt_one molNorm1D_ge_one
  have hb_diff : Differentiable ℝ (fun t : ℝ => bumpMol1D t) :=
    (bumpMol1D.contDiff (n := 1)).differentiable (by decide)
  have hdb_cont : Continuous (deriv bumpMol1D) :=
    (bumpMol1D.contDiff (n := 2)).continuous_deriv (by decide)
  have h1 : ∀ u, 0 ≤ mollifierND n r u := fun u =>
    Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity) bumpMol1D.nonneg
  have h2 : ∀ u, r ≤ ‖u‖ → mollifierND n r u = 0 := fun u hu => by
    by_cases hn0 : n = 0
    · subst hn0; have hu0 : u = 0 := funext fun i => i.elim0; rw [hu0, norm_zero] at hu; linarith
    · rw [Pi.norm_def] at hu
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
        ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖u i‖₊)
      have heq : ((Finset.univ.sup fun i : Fin n => ‖u i‖₊ : NNReal) : ℝ) = |u i₀| := by
        rw [hi₀]; simp [Real.norm_eq_abs]
      rw [heq] at hu
      unfold mollifierND
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have h0 : bumpMol1D (u i₀ / r) = 0 := bumpMol1D.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr]; exact (one_le_div hr).mpr hu)
      rw [h0, mul_zero]
  have h3 : ∫ u : Fin n → ℝ, mollifierND n r u = 1 := by
    unfold mollifierND
    rw [integral_fin_prod (f := fun _ t => (molNorm1D * r)⁻¹ * bumpMol1D (t / r))]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [integral_const_mul, MeasureTheory.Measure.integral_comp_div (fun t : ℝ => bumpMol1D t) r,
      abs_of_pos hr, smul_eq_mul]
    change (molNorm1D * r)⁻¹ * (r * molNorm1D) = 1
    have hne1 : molNorm1D ≠ 0 := hm_pos.ne'
    have hne2 : r ≠ 0 := hr.ne'
    field_simp
  have h4 : ∀ u, HasFDerivAt (mollifierND n r) (dotCLM (gradMolND n r u)) u := fun u => by
    have hfac : ∀ i : Fin n, HasFDerivAt (fun w : Fin n → ℝ => (molNorm1D * r)⁻¹ * bumpMol1D (w i / r))
        (((molNorm1D * r)⁻¹ * (deriv bumpMol1D (u i / r) / r)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) u := by
      intro i
      have hcoord : HasFDerivAt (fun w : Fin n → ℝ => w i / r)
          ((r⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) u := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := u)).const_smul r⁻¹
        have hfun : (r⁻¹ • ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) =
            (fun w : Fin n → ℝ => w i / r) := by
          funext w; simp [div_eq_inv_mul]
        rwa [hfun] at h1
      have hd := ((hb_diff (u i / r)).hasDerivAt.comp_hasFDerivAt u hcoord).const_mul (molNorm1D * r)⁻¹
      have hd_eq : (molNorm1D * r)⁻¹ • (deriv (fun t : ℝ => bumpMol1D t) (u i / r) •
          ((r⁻¹ : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))) =
          ((molNorm1D * r)⁻¹ * (deriv bumpMol1D (u i / r) / r)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
        ext v; simp [smul_eq_mul, div_eq_mul_inv]; ring
      simpa only [Function.comp_def, hd_eq] using hd
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => hfac i
    have heq_fderiv : (∑ i ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase i, (molNorm1D * r)⁻¹ * bumpMol1D (u j / r)) •
          (((molNorm1D * r)⁻¹ * (deriv bumpMol1D (u i / r) / r)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))) =
        dotCLM (gradMolND n r u) := by
      ext v
      simp only [dotCLM_apply, dotProduct, gradMolND, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← heq_fderiv]
    exact hprod
  have h5 : Continuous (gradMolND n r) := by
    refine continuous_pi fun i => Continuous.mul ?_ ?_
    · exact continuous_const.mul ((hdb_cont.comp ((continuous_apply i : Continuous fun u : Fin n → ℝ => u i).div_const r)).div_const r)
    · exact continuous_finsetProd _ fun j _ =>
        continuous_const.mul (bumpMol1D.continuous.comp ((continuous_apply j : Continuous fun u : Fin n → ℝ => u j).div_const r))
  have h6 : ∃ M : ℝ, 0 < M ∧ ∀ u i, |gradMolND n r u i| ≤ M := by
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ hdb_cont.abs.continuousOn
    let D : ℝ := |deriv bumpMol1D t₀| + 1
    let c : ℝ := (molNorm1D * r)⁻¹
    have hc_pos : 0 < c := by positivity
    refine ⟨(c * (D / r)) * (max 1 c) ^ n + 1, by positivity, fun u i => ?_⟩
    have hdb_le : |deriv bumpMol1D (u i / r)| ≤ D := by
      by_cases ht : |u i / r| ≤ 1
      · linarith [show |deriv bumpMol1D (u i / r)| ≤ |deriv bumpMol1D t₀| from ht₀ (abs_le.mp ht)]
      · push Not at ht
        have hev : (fun t : ℝ => bumpMol1D t) =ᶠ[nhds (u i / r)] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds ht) fun t ht' =>
            bumpMol1D.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt ht')
        have hd0 : deriv bumpMol1D (u i / r) = 0 :=
          ((hasDerivAt_const (u i / r) (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        rw [hd0, abs_zero]; positivity
    have hprod_le : |∏ j ∈ Finset.univ.erase i, c * bumpMol1D (u j / r)| ≤ (max 1 c) ^ n := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hc_pos.le bumpMol1D.nonneg)]
      have hprod_le_M : ∀ (s : Finset (Fin n)), ∏ j ∈ s, c * bumpMol1D (u j / r) ≤ (max 1 c) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul ((mul_le_of_le_one_right hc_pos.le bumpMol1D.le_one).trans (le_max_right 1 c))
            ih (Finset.prod_nonneg fun _ _ => mul_nonneg hc_pos.le bumpMol1D.nonneg) (by positivity)
      calc ∏ j ∈ Finset.univ.erase i, c * bumpMol1D (u j / r)
          ≤ (max 1 c) ^ (Finset.univ.erase i).card := hprod_le_M _
        _ ≤ (max 1 c) ^ n := pow_le_pow_right₀ (le_max_left 1 c)
            ((Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans (by simp))
    dsimp only [gradMolND]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hc_pos, abs_of_pos hr]
    have := mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdb_le hr.le) hc_pos.le)
      hprod_le (abs_nonneg _) (by positivity)
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Compact-support Brascamp–Lieb for ANY function `h` with `HasLocalMetricGrad HF h G`
(via smooth product mollification `h_r = h * K_r` + `brascamp_lieb_compact`)! -/
lemma brascamp_lieb_compact_local {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h G : (Fin n → ℝ) → ℝ}
    (hloc : HasLocalMetricGrad HF h G)
    (hG_cont : Continuous G) (hG_nn : ∀ y, 0 ≤ G y)
    (hG_int : Integrable (fun x : Fin n → ℝ => (G x) ^ 2 * Real.exp (-F x)))
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ y : Fin n → ℝ, R ≤ ‖y‖ → h y = 0) :
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-F x)
    let μh : ℝ := (∫ x : Fin n → ℝ, h x * Real.exp (-F x)) / Z
    ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
      ∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x) := by
  intro Z μh
  have hdecay : HasGaussianDecay (fun x => Real.exp (-F x)) :=
    strong_convex_gaussian_decay hm₀ hF hgF hHF_cont hHF_bounds
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun x : Fin n → ℝ => Real.exp (-F x)) := hasGaussianDecay_integrable hdecay
  have hh_cont : Continuous h := continuous_of_hasLocalMetricGrad hM₀ (fun x v => (hHF_bounds x v).2) hloc
  have hHF_pd : ∀ x, (HF x).PosDef := fun x => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHF_herm x, fun v hv => ?_⟩
    simp only [star_trivial]
    have hpos : 0 < dotProduct v v := by
      by_contra hle; push Not at hle; apply hv; ext i
      have hi : (v i) ^ 2 ≤ dotProduct v v := by
        unfold dotProduct; rw [sq]
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change v i = 0
      nlinarith [sq_nonneg (v i)]
    nlinarith [(hHF_bounds x v).1]
  obtain ⟨Mh, hMh_pos, hMh⟩ : ∃ Mh : ℝ, 0 < Mh ∧ ∀ x : Fin n → ℝ, |h x| ≤ Mh := by
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR.le⟩ hh_cont.abs.continuousOn
    refine ⟨|h x₀| + 1, by positivity, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · linarith [show |h x| ≤ |h x₀| from hx₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)]
    · push Not at hx; rw [hsupp x hx.le, abs_zero]; positivity
  have hint_h : Integrable (fun x : Fin n → ℝ => h x * Real.exp (-F x)) :=
    integrable_poly_mul_gaussian hdecay hh_cont.aestronglyMeasurable (C_g := Mh) (k := 0) hMh_pos.le
      fun x => by simpa using hMh x
  have hint_h2 : Integrable (fun x : Fin n → ℝ => (h x - μh) ^ 2 * Real.exp (-F x)) :=
    integrable_poly_mul_gaussian hdecay ((hh_cont.sub continuous_const).pow 2).aestronglyMeasurable
      (C_g := (Mh + |μh|) ^ 2) (k := 0) (sq_nonneg _) fun x => by
        rw [abs_of_nonneg (sq_nonneg _), pow_zero, mul_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hMh x])) 2
  have hcomp3 : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (R + 3)) := isCompact_closedBall 0 (R + 3)
  obtain ⟨xG, _, hxG⟩ := hcomp3.exists_isMaxOn ⟨0, Metric.mem_closedBall_self (by linarith)⟩ hG_cont.continuousOn
  let MG : ℝ := G xG + 1
  have hMG_pos : 0 < MG := by linarith [hG_nn xG]
  have hG_bdd3 : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3), G x ≤ MG := fun x hx => by
    dsimp only [MG]; linarith [show G x ≤ G xG from hxG hx]
  -- Prove `∫ (h - μh)^2 e^{-F} ≤ ∫ G^2 e^{-F} + η` for EVERY `η > 0` by picking small `ε > 0` and `r ∈ (0, 1/2)`!
  suffices hall : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
        (1 + ε) * (∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x)) +
        ε * (2 * (2 * MG + 1) * Z + 4 * (Mh + |μh| + 1) * Z) by
    by_contra hgt; push Not at hgt
    let LHS := ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x)
    let RHS := ∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x)
    have hRHS_nn : 0 ≤ RHS := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    let C0 : ℝ := RHS + 2 * (2 * MG + 1) * Z + 4 * (Mh + |μh| + 1) * Z + 1
    have hC0_pos : 0 < C0 := by positivity
    let ε : ℝ := min (1 / 4 : ℝ) ((LHS - RHS) / (2 * C0))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by dsimp only [LHS, RHS]; linarith) (by positivity))
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hstep := hall ε hε_pos hε_lt
    have hε_small : ε * C0 ≤ (LHS - RHS) / 2 := by
      have h1 : ε ≤ (LHS - RHS) / (2 * C0) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C0)).mp h1
      linarith
    dsimp only [LHS, RHS, C0] at hstep hε_small
    nlinarith
  intro ε hε_pos hε_lt
  -- Choose `r ∈ (0, 1/2)` by uniform continuity of `h`, `G`, and `HF` on `closedBall 0 (R + 3)`!
  have huc_h : ∃ r₁ > 0, ∀ x y : Fin n → ℝ, dist x y < r₁ → |h x - h y| < ε := by
    have huc := hcomp3.uniformContinuousOn_of_continuous hh_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨r₁, hr₁, hr₁_u⟩ := huc ε hε_pos
    refine ⟨min r₁ 1, lt_min hr₁ zero_lt_one, fun x y hxy => ?_⟩
    by_cases hx : ‖x‖ ≤ R + 2
    · have hx3 : x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hy3 : y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hd : ‖y - x‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hxy.trans_le (min_le_right _ _)
        have htri := norm_add_le x (y - x)
        rw [add_sub_cancel] at htri; linarith
      simpa [Real.dist_eq] using hr₁_u x hx3 y hy3 (hxy.trans_le (min_le_left _ _))
    · push Not at hx
      have hy : R ≤ ‖y‖ := by
        have hd : ‖x - y‖ < 1 := by rw [← dist_eq_norm]; exact hxy.trans_le (min_le_right _ _)
        have htri := norm_add_le y (x - y)
        rw [add_sub_cancel] at htri; linarith
      rw [hsupp x (by linarith), hsupp y hy, sub_self, abs_zero]; exact hε_pos
  have huc_G : ∃ r₂ > 0, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3),
      ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3), dist x y < r₂ → |G x - G y| < ε := by
    have huc := hcomp3.uniformContinuousOn_of_continuous hG_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨r₂, hr₂, hr₂_u⟩ := huc ε hε_pos
    exact ⟨r₂, hr₂, fun x hx y hy hxy => by simpa [Real.dist_eq] using hr₂_u x hx y hy hxy⟩
  have huc_HF : ∀ i j : Fin n, ∃ r₃ > 0, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3),
      ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3),
        dist x y < r₃ → |HF x i j - HF y i j| < ε * m₀ / ((n : ℝ) + 1) := fun i j => by
    have huc := hcomp3.uniformContinuousOn_of_continuous
      (((continuous_apply j).comp ((continuous_apply i).comp hHF_cont)).continuousOn)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨r₃, hr₃, hr₃_u⟩ := huc (ε * m₀ / ((n : ℝ) + 1)) (by positivity)
    exact ⟨r₃, hr₃, fun x hx y hy hxy => by
      have h' := hr₃_u x hx y hy hxy
      rw [Real.dist_eq] at h'
      exact h'⟩
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := huc_h
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := huc_G
  choose rHF hrHF_pos hrHF using huc_HF
  let Sr : Finset ℝ := ({(1 / 2 : ℝ), r₁ / 2, r₂ / 2} : Finset ℝ) ∪
    (Finset.univ.biUnion fun i : Fin n => Finset.univ.image fun j : Fin n => rHF i j / 2)
  have hSr_ne : Sr.Nonempty := ⟨1 / 2, by simp [Sr]⟩
  let r : ℝ := Sr.inf' hSr_ne id
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]; intro x hx
    dsimp only [id]
    simp only [Sr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, Finset.mem_image, true_and] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨i, j, rfl⟩
    · norm_num
    · linarith
    · linarith
    · linarith [hrHF_pos i j]
  have hr_half : r ≤ 1 / 2 := Finset.inf'_le (f := id) (b := 1 / 2) (by simp [Sr])
  have hr_lt_r1 : r < r₁ := by
    have hle : r ≤ r₁ / 2 := Finset.inf'_le (f := id) (b := r₁ / 2) (by simp [Sr])
    linarith
  have hr_lt_r2 : r < r₂ := by
    have hle : r ≤ r₂ / 2 := Finset.inf'_le (f := id) (b := r₂ / 2) (by simp [Sr])
    linarith
  have hr_lt_HF : ∀ i j, r < rHF i j := fun i j => by
    have hle : r ≤ rHF i j / 2 := Finset.inf'_le (f := id) (b := rHF i j / 2) (by
      simp only [Sr, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      exact Or.inr ⟨i, j, rfl⟩)
    linarith [hrHF_pos i j]
  -- Define mollified function `hr_fn y = ∫ w, h w * mollifierND n r (y - w)` and gradient `gr_fn`!
  obtain ⟨hK_nn, hK_supp, hK_int1, hK_deriv, hK_gcont, MK, hMK_pos, hMK⟩ := mollifierND_props n hr_pos
  have hK_cont : Continuous (mollifierND n r) :=
    continuous_iff_continuousAt.mpr fun u => (hK_deriv u).continuousAt
  let hr_fn : (Fin n → ℝ) → ℝ := fun y => ∫ w : Fin n → ℝ, h w * mollifierND n r (y - w)
  let gr_fn : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => ∫ w : Fin n → ℝ, h w * gradMolND n r (y - w) i
  -- Change of variables: `hr_fn y = ∫ u, h (y - u) * mollifierND n r u`!
  have hhr_cov : ∀ y, hr_fn y = ∫ u : Fin n → ℝ, h (y - u) * mollifierND n r u := fun y => by
    dsimp only [hr_fn]
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun u : Fin n → ℝ => h (y - u) * mollifierND n r u) volume y
    simpa [sub_sub_cancel] using h1
  -- Compact support of `hr_fn` on `closedBall 0 (R + 1)`!
  have hhr_supp : ∀ y : Fin n → ℝ, R + 1 ≤ ‖y‖ → hr_fn y = 0 := fun y hy => by
    rw [hhr_cov y]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hu : r ≤ ‖u‖
    · rw [hK_supp u hu, mul_zero]
    · push Not at hu
      have hyu : R ≤ ‖y - u‖ := by
        have htri := norm_add_le (y - u) u
        rw [sub_add_cancel] at htri; linarith
      rw [hsupp (y - u) hyu, zero_mul]
  -- Uniform approximation `|hr_fn y - h y| ≤ ε` for EVERY `y`!
  have hhr_approx : ∀ y : Fin n → ℝ, |hr_fn y - h y| ≤ ε := fun y => by
    have hK_int : Integrable (mollifierND n r) := by
      refine hK_cont.integrable_of_hasCompactSupport ?_
      rw [HasCompactSupport]
      exact (isCompact_closedBall (0 : Fin n → ℝ) r).of_isClosed_subset isClosed_closure
        (closure_minimal (fun u hu => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt; push Not at hlt; exact hu (hK_supp u hlt.le)) Metric.isClosed_closedBall)
    have hhy_int : Integrable (fun u : Fin n → ℝ => h (y - u) * mollifierND n r u) :=
      Integrable.mono' (hK_int.const_mul Mh)
        ((hh_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn u)]
          exact mul_le_mul_of_nonneg_right (hMh _) (hK_nn u))
    have hdiff_eq : hr_fn y - h y = ∫ u : Fin n → ℝ, (h (y - u) - h y) * mollifierND n r u := by
      rw [hhr_cov y]
      have hc : h y = ∫ u : Fin n → ℝ, h y * mollifierND n r u := by
        rw [integral_const_mul, hK_int1, mul_one]
      conv_lhs => rw [hc]
      rw [← integral_sub hhy_int (hK_int.const_mul (h y))]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [hdiff_eq]
    calc |∫ u : Fin n → ℝ, (h (y - u) - h y) * mollifierND n r u|
        ≤ ∫ u : Fin n → ℝ, |(h (y - u) - h y) * mollifierND n r u| := abs_integral_le_integral_abs
      _ ≤ ∫ u : Fin n → ℝ, ε * mollifierND n r u := by
          refine integral_mono (hhy_int.sub (hK_int.const_mul (h y)) |>.congr (Eventually.of_forall fun u => by dsimp only [Pi.sub_apply]; ring) |>.abs)
            (hK_int.const_mul ε) fun u => ?_
          rw [abs_mul, abs_of_nonneg (hK_nn u)]
          by_cases hu : r ≤ ‖u‖
          · rw [hK_supp u hu, mul_zero, mul_zero]
          · push Not at hu
            have hd : dist (y - u) y < r₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hu.trans hr_lt_r1
            exact mul_le_mul_of_nonneg_right (hr₁ (y - u) y hd).le (hK_nn u)
      _ = ε := by rw [integral_const_mul, hK_int1, mul_one]
  -- `HasFDerivAt hr_fn (dotCLM (gr_fn y)) y` and `Continuous gr_fn` via `hasFDerivAt_integral_of_dominated_of_fderiv_le`!
  have hind_int : Integrable (Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => (1 : ℝ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hhr_deriv : ∀ y : Fin n → ℝ, HasFDerivAt hr_fn (dotCLM (gr_fn y)) y := fun y => by
    let F_int : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x w => h w * mollifierND n r (x - w)
    let F'_int : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ :=
      fun x w => h w • dotCLM (gradMolND n r (x - w))
    let bound : (Fin n → ℝ) → ℝ :=
      Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => Mh * ((n : ℝ) * MK + 1))
    have hbound_int : Integrable bound := by
      have : bound = fun w => (Mh * ((n : ℝ) * MK + 1)) *
          Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => (1 : ℝ)) w := by
        ext w; simp [bound, Set.indicator]
      rw [this]; exact hind_int.const_mul _
    have hF_meas : ∀ x, AEStronglyMeasurable (F_int x) volume := fun x =>
      (hh_cont.mul (hK_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (F_int y) := by
      have hK_sup : ∃ BK : ℝ, 0 < BK ∧ ∀ u, mollifierND n r u ≤ BK := by
        obtain ⟨u₀, _, hu₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).exists_isMaxOn
          ⟨0, Metric.mem_closedBall_self hr_pos.le⟩ hK_cont.continuousOn
        refine ⟨mollifierND n r u₀ + 1, by linarith [hK_nn u₀], fun u => ?_⟩
        by_cases hu : ‖u‖ ≤ r
        · linarith [show mollifierND n r u ≤ mollifierND n r u₀ from
            hu₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)]
        · push Not at hu; rw [hK_supp u hu.le]; linarith [hK_nn u₀]
      obtain ⟨BK, hBK_pos, hBK⟩ := hK_sup
      refine Integrable.mono' (hind_int.const_mul (Mh * BK)) (hF_meas y) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]; dsimp only [F_int]; rw [abs_mul, abs_of_nonneg (hK_nn _)]
      by_cases hw : w ∈ Metric.closedBall (0 : Fin n → ℝ) R
      · rw [Set.indicator_of_mem hw, mul_one]
        exact mul_le_mul (hMh w) (hBK _) (hK_nn _) hMh_pos.le
      · rw [Set.indicator_of_notMem hw, mul_zero]
        have hgt : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        rw [hsupp w hgt.le, abs_zero, zero_mul]
    have hF'_meas : AEStronglyMeasurable (F'_int y) volume := by
      have hcont_F' : Continuous (F'_int y) := by
        have hrew : F'_int y = fun w =>
            ∑ i : Fin n, (h w * gradMolND n r (y - w) i) •
              (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ) := by
          ext w v; simp [F'_int, dotProduct]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        exact continuous_finsetSum _ fun i _ =>
          (hh_cont.mul ((continuous_apply i).comp (hK_gcont.comp (continuous_const.sub continuous_id)))).smul
            continuous_const
      exact hcont_F'.aestronglyMeasurable
    have h_bound : ∀ᵐ w ∂volume, ∀ x ∈ Set.univ, ‖F'_int x w‖ ≤ bound w :=
      Eventually.of_forall fun w x _ => by
        dsimp only [bound]
        by_cases hw : w ∈ Metric.closedBall (0 : Fin n → ℝ) R
        · rw [Set.indicator_of_mem hw]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          dsimp only [F'_int]
          rw [smul_apply, smul_eq_mul, dotCLM_apply, Real.norm_eq_abs, abs_mul]
          have hdot : |dotProduct (gradMolND n r (x - w)) v| ≤ (n : ℝ) * MK * ‖v‖ := by
            unfold dotProduct
            calc |∑ i : Fin n, gradMolND n r (x - w) i * v i|
                ≤ ∑ i : Fin n, |gradMolND n r (x - w) i * v i| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin n, MK * ‖v‖ := Finset.sum_le_sum fun i _ => by
                  rw [abs_mul]
                  exact mul_le_mul (hMK (x - w) i) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
                    (abs_nonneg _) hMK_pos.le
              _ = (n : ℝ) * MK * ‖v‖ := by simp; ring
          calc |h w| * |dotProduct (gradMolND n r (x - w)) v|
              ≤ Mh * ((n : ℝ) * MK * ‖v‖) := mul_le_mul (hMh w) hdot (abs_nonneg _) hMh_pos.le
            _ ≤ Mh * ((n : ℝ) * MK + 1) * ‖v‖ := by
                have : Mh * ((n : ℝ) * MK * ‖v‖) = Mh * ((n : ℝ) * MK) * ‖v‖ := by ring
                rw [this]; exact mul_le_mul_of_nonneg_right (by nlinarith [hMh_pos]) (norm_nonneg v)
        · rw [Set.indicator_of_notMem hw]
          have hgt : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          have h0 : F'_int x w = 0 := by ext v; simp [F'_int, hsupp w hgt.le]
          rw [h0, norm_zero]
    have h_diff : ∀ᵐ w ∂volume, ∀ x ∈ Set.univ, HasFDerivAt (F_int · w) (F'_int x w) x :=
      Eventually.of_forall fun w x _ => by
        have hsub : HasFDerivAt (fun z : Fin n → ℝ => z - w) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
          (hasFDerivAt_id x).sub_const w
        have hc := (hK_deriv (x - w)).comp x hsub
        simpa [F_int, F'_int] using hc.const_mul (h w)
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff
    -- Identify `(∫ w, F'_int y w) = dotCLM (gr_fn y)`!
    have hF'_int : Integrable (F'_int y) :=
      Integrable.mono' hbound_int hF'_meas (h_bound.mono fun w hw => hw y trivial)
    have heq_clm : ∫ w : Fin n → ℝ, F'_int y w = dotCLM (gr_fn y) := by
      ext v
      have heval := ContinuousLinearMap.integral_apply hF'_int v
      rw [heval, dotCLM_apply]
      have hterm : ∀ w, (F'_int y w) v = ∑ i : Fin n, (h w * gradMolND n r (y - w) i) * v i := fun w => by
        simp only [F'_int, smul_apply, smul_eq_mul, dotCLM_apply, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm]
      have hint_i : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ => (h w * gradMolND n r (y - w) i) * v i) := fun i => by
        refine Integrable.mono' (hind_int.const_mul (Mh * MK * |v i|))
          ((hh_cont.mul ((continuous_apply i).comp (hK_gcont.comp (continuous_const.sub continuous_id)))).mul
            continuous_const).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        by_cases hw : w ∈ Metric.closedBall (0 : Fin n → ℝ) R
        · rw [Set.indicator_of_mem hw, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hMh w) (hMK _ i) (abs_nonneg _) hMh_pos.le) (abs_nonneg _)
        · rw [Set.indicator_of_notMem hw, mul_zero]
          have hgt : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          rw [hsupp w hgt.le, abs_zero, zero_mul, zero_mul]
      rw [integral_finsetSum _ fun i _ => hint_i i]
      unfold dotProduct gr_fn
      refine Finset.sum_congr rfl fun i _ => by rw [integral_mul_const]
    rw [heq_clm] at hfd; exact hfd
  have hgr_cont : Continuous gr_fn := by
    refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun y => ?_
    refine continuousAt_of_dominated (bound := fun w =>
        Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => Mh * MK) w) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        (hh_cont.mul ((continuous_apply i).comp (hK_gcont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · exact Eventually.of_forall fun x => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hw : w ∈ Metric.closedBall (0 : Fin n → ℝ) R
        · rw [Set.indicator_of_mem hw]; exact mul_le_mul (hMh w) (hMK _ i) (abs_nonneg _) hMh_pos.le
        · rw [Set.indicator_of_notMem hw]
          have hgt : R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          rw [hsupp w hgt.le, abs_zero, zero_mul]
    · have : (fun w => Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => Mh * MK) w) =
          fun w => (Mh * MK) * Set.indicator (Metric.closedBall (0 : Fin n → ℝ) R) (fun _ => (1 : ℝ)) w := by
        ext w; simp [Set.indicator]
      rw [this]; exact hind_int.const_mul _
    · exact Eventually.of_forall fun w =>
        (continuous_const.mul ((continuous_apply i).comp (hK_gcont.comp (continuous_id.sub continuous_const)))).continuousAt
  -- Pointwise bound on `gr_fn y ⬝ᵥ (HF y)⁻¹ *ᵥ gr_fn y` via `segment_bound_of_local_metric_grad`!
  have hgr_bound : ∀ y : Fin n → ℝ,
      dotProduct (gr_fn y) ((HF y)⁻¹.mulVec (gr_fn y)) ≤
        (1 + ε) * (G y) ^ 2 + ε * (2 * (2 * MG + 1)) := by
    intro y
    by_cases hy_out : R + 1 < ‖y‖
    · have hev : hr_fn =ᶠ[nhds y] fun _ => 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy_out)
          fun z hz => hhr_supp z (le_of_lt hz)
      have hclm : dotCLM (gr_fn y) = 0 := (hhr_deriv y).unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev)
      have hg0 : gr_fn y = 0 := by
        ext i; have := congrFun (congrArg DFunLike.coe hclm) (Pi.single i 1)
        simpa [dotCLM, dotProduct, Pi.single_apply] using this
      rw [hg0, Matrix.mulVec_zero, dotProduct_zero]
      exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    · push Not at hy_out
      let v : Fin n → ℝ := (HF y)⁻¹.mulVec (gr_fn y)
      let Q : ℝ := dotProduct (gr_fn y) v
      have hQ_nn : 0 ≤ Q := by
        simpa only [star_trivial] using (hHF_pd y).inv.posSemidef.dotProduct_mulVec_nonneg (gr_fn y)
      have hQ_eq_vHv : dotProduct v ((HF y).mulVec v) = Q := by
        have hmul : HF y * (HF y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hHF_pd y).det_pos.ne')
        dsimp only [v, Q]
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, dotProduct_comm]
      -- Bound `Q = dotProduct (gr_fn y) v` using the directional derivative of `hr_fn` along `v`!
      have hQ_le : Q ≤ (G y + ε) * Real.sqrt ((1 + ε) * Q) := by
        by_cases hv0 : v = 0
        · have : Q = 0 := by dsimp only [Q]; rw [hv0, dotProduct_zero]
          rw [this]; exact mul_nonneg (by linarith [hG_nn y]) (Real.sqrt_nonneg _)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        -- For every small `s₀ > 0` with `r + s₀ * ‖v‖ < min r₂ (min_{ij} rHF i j)` and `R + 1 + r + s₀ * ‖v‖ ≤ R + 3`,
        -- bound `s⁻¹ * |hr_fn (y + s • v) - hr_fn y|` for all `s ∈ (0, s₀]`!
        have hgap_r : ∃ s₀ > 0, r + s₀ * ‖v‖ < r₂ ∧ (∀ i j, r + s₀ * ‖v‖ < rHF i j) ∧ r + s₀ * ‖v‖ ≤ 1 := by
          let Sm : Finset ℝ := ({(1 - r) / (2 * ‖v‖), (r₂ - r) / (2 * ‖v‖)} : Finset ℝ) ∪
            (Finset.univ.biUnion fun i : Fin n => Finset.univ.image fun j : Fin n => (rHF i j - r) / (2 * ‖v‖))
          have hSm_ne : Sm.Nonempty := ⟨(1 - r) / (2 * ‖v‖), by simp [Sm]⟩
          let s₀ := Sm.inf' hSm_ne id
          have hs₀_pos : 0 < s₀ := by
            rw [Finset.lt_inf'_iff]; intro x hx
            dsimp only [id]
            simp only [Sm, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
              Finset.mem_univ, Finset.mem_image, true_and] at hx
            rcases hx with (rfl | rfl) | ⟨i, j, rfl⟩
            · exact div_pos (by linarith) (by positivity)
            · exact div_pos (by linarith) (by positivity)
            · exact div_pos (by linarith [hr_lt_HF i j]) (by positivity)
          refine ⟨s₀, hs₀_pos, ?_, fun i j => ?_, ?_⟩
          · have hle : s₀ ≤ (r₂ - r) / (2 * ‖v‖) := Finset.inf'_le (f := id) (b := (r₂ - r) / (2 * ‖v‖)) (by simp [Sm])
            have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
            have hsimp : (r₂ - r) / (2 * ‖v‖) * ‖v‖ = (r₂ - r) / 2 := by field_simp
            linarith
          · have hle : s₀ ≤ (rHF i j - r) / (2 * ‖v‖) := Finset.inf'_le (f := id) (b := (rHF i j - r) / (2 * ‖v‖)) (by
              simp only [Sm, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
              right; exact ⟨i, j, rfl⟩)
            have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
            have hsimp : (rHF i j - r) / (2 * ‖v‖) * ‖v‖ = (rHF i j - r) / 2 := by field_simp
            linarith [hr_lt_HF i j]
          · have hle : s₀ ≤ (1 - r) / (2 * ‖v‖) := Finset.inf'_le (f := id) (b := (1 - r) / (2 * ‖v‖)) (by simp [Sm])
            have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
            have hsimp : (1 - r) / (2 * ‖v‖) * ‖v‖ = (1 - r) / 2 := by field_simp
            linarith
        obtain ⟨s₀, hs₀_pos, hs₀_r2, hs₀_HF, hs₀_1⟩ := hgap_r
        have hderiv_dir : HasDerivAt (fun s : ℝ => hr_fn (y + s • v)) Q 0 := by
          have hseg : HasDerivAt (fun s : ℝ => y + s • v) v (0 : ℝ) :=
            ((hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)).congr_deriv (by simp)
          have hc := (hhr_deriv (y + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hseg
          rw [zero_smul, add_zero, dotCLM_apply] at hc
          exact hc
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_dir).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ h => ne_of_gt h)
        have hK_int : Integrable (mollifierND n r) := by
          refine hK_cont.integrable_of_hasCompactSupport ?_
          rw [HasCompactSupport]
          exact (isCompact_closedBall (0 : Fin n → ℝ) r).of_isClosed_subset isClosed_closure
            (closure_minimal (fun u hu => by
              rw [Metric.mem_closedBall, dist_zero_right]
              by_contra hlt; push Not at hlt; exact hu (hK_supp u hlt.le)) Metric.isClosed_closedBall)
        refine le_of_tendsto hslope ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs₀_pos), self_mem_nhdsWithin] with s hs_lt hs_pos
        have hs_p : 0 < s := hs_pos
        rw [smul_eq_mul, zero_smul, add_zero]
        have hdiff_cov : hr_fn (y + s • v) - hr_fn y =
            ∫ u : Fin n → ℝ, (h (y - u + s • v) - h (y - u)) * mollifierND n r u := by
          rw [hhr_cov (y + s • v), hhr_cov y]
          have h1 : Integrable (fun u : Fin n → ℝ => h (y + s • v - u) * mollifierND n r u) :=
            Integrable.mono' (hK_int.const_mul Mh)
              ((hh_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).aestronglyMeasurable
              (Eventually.of_forall fun u => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn u)]
                exact mul_le_mul_of_nonneg_right (hMh _) (hK_nn u))
          have h2 : Integrable (fun u : Fin n → ℝ => h (y - u) * mollifierND n r u) :=
            Integrable.mono' (hK_int.const_mul Mh)
              ((hh_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).aestronglyMeasurable
              (Eventually.of_forall fun u => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn u)]
                exact mul_le_mul_of_nonneg_right (hMh _) (hK_nn u))
          rw [← integral_sub h1 h2]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          have hpt : y + s • v - u = y - u + s • v := by abel
          rw [hpt]; ring
        -- Uniform bound on `|h (y - u + s • v) - h (y - u)| ≤ s * (G y + ε) * √((1 + ε) * Q)` for all `‖u‖ ≤ r`!
        have hseg_u : ∀ u : Fin n → ℝ, ‖u‖ ≤ r →
            |h (y - u + s • v) - h (y - u)| ≤ s * ((G y + ε) * Real.sqrt ((1 + ε) * Q)) := by
          intro u hu
          refine segment_bound_of_local_metric_grad hM₀ (fun x w => (hHF_bounds x w).2) hloc
            (y - u) (s • v)
            (mul_nonneg hs_p.le (mul_nonneg (by linarith [hG_nn y]) (Real.sqrt_nonneg _))) fun t ht => ?_
          let w : Fin n → ℝ := y - u + t • (s • v)
          have hwy_dist : dist w y < r + s₀ * ‖v‖ := by
            rw [dist_eq_norm]
            have hrew : w - y = -u + (t * s) • v := by dsimp only [w]; ext i; simp; ring
            rw [hrew]
            calc ‖-u + (t * s) • v‖ ≤ ‖-u‖ + ‖(t * s) • v‖ := norm_add_le _ _
              _ = ‖u‖ + |t * s| * ‖v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
              _ = ‖u‖ + (t * s) * ‖v‖ := by rw [abs_of_nonneg (mul_nonneg ht.1 hs_p.le)]
              _ ≤ r + s * ‖v‖ := by
                  have hts : t * s ≤ s := mul_le_of_le_one_left hs_p.le ht.2
                  linarith [mul_le_mul_of_nonneg_right hts hv_pos.le]
              _ < r + s₀ * ‖v‖ := by
                  have hs_lt' : s < s₀ := hs_lt
                  linarith [mul_lt_mul_of_pos_right hs_lt' hv_pos]
          have hy3 : y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3) := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          have hw3 : w ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have htri := norm_add_le y (w - y)
            rw [add_sub_cancel] at htri
            have : ‖w - y‖ < r + s₀ * ‖v‖ := by rwa [← dist_eq_norm]
            linarith
          have hGw : G w ≤ G y + ε := by
            have := hr₂ w hw3 y hy3 (hwy_dist.trans hs₀_r2)
            linarith [(abs_lt.mp this).2]
          have hHw : dotProduct v ((HF w).mulVec v) ≤ (1 + ε) * Q := by
            have hdiff : |dotProduct v ((HF w).mulVec v) - dotProduct v ((HF y).mulVec v)| ≤
                ε * m₀ * dotProduct v v := by
              have hrew' : dotProduct v ((HF w).mulVec v) - dotProduct v ((HF y).mulVec v) =
                  ∑ i : Fin n, ∑ j : Fin n, v i * (HF w i j - HF y i j) * v j := by
                simp only [Matrix.mulVec, dotProduct]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [hrew']
              calc |∑ i : Fin n, ∑ j : Fin n, v i * (HF w i j - HF y i j) * v j|
                  ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (HF w i j - HF y i j) * v j| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
                _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i| * (ε * m₀ / ((n : ℝ) + 1)) * |v j| := by
                    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, abs_mul]
                    have hlt := hrHF i j w hw3 y hy3 (hwy_dist.trans (hs₀_HF i j))
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)) (abs_nonneg _)
                _ = (ε * m₀ / ((n : ℝ) + 1)) * (∑ i : Fin n, |v i|) ^ 2 := by
                    rw [sq, Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by ring
                _ ≤ (ε * m₀ / ((n : ℝ) + 1)) * ((n : ℝ) * dotProduct v v) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => |v i|)
                    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul, mul_one, sq_abs] at hcs
                    have heq_v : ∑ i : Fin n, (v i) ^ 2 = dotProduct v v := by
                      unfold dotProduct; exact Finset.sum_congr rfl fun i _ => sq _
                    rw [heq_v] at hcs; exact hcs
                _ ≤ ε * m₀ * dotProduct v v := by
                    have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
                    have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
                      (div_le_one (by positivity)).mpr (by linarith)
                    have hrew2 : ε * m₀ / ((n : ℝ) + 1) * ((n : ℝ) * dotProduct v v) =
                        ((n : ℝ) / ((n : ℝ) + 1)) * (ε * m₀ * dotProduct v v) := by ring
                    rw [hrew2]
                    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (one_mul _)
            have hm_v := (hHF_bounds y v).1
            rw [hQ_eq_vHv] at hm_v hdiff
            have hεm : ε * m₀ * dotProduct v v ≤ ε * Q := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_v hε_pos.le
            linarith [(abs_le.mp hdiff).2]
          have hsqrt_sv : Real.sqrt (dotProduct (s • v) ((HF w).mulVec (s • v))) =
              s * Real.sqrt (dotProduct v ((HF w).mulVec v)) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            have : s * (s * dotProduct v ((HF w).mulVec v)) = s ^ 2 * dotProduct v ((HF w).mulVec v) := by ring
            rw [this, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_p.le]
          rw [hsqrt_sv]
          calc G w * (s * Real.sqrt (dotProduct v ((HF w).mulVec v)))
              = s * (G w * Real.sqrt (dotProduct v ((HF w).mulVec v))) := by ring
            _ ≤ s * ((G y + ε) * Real.sqrt ((1 + ε) * Q)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hGw (Real.sqrt_le_sqrt hHw) (Real.sqrt_nonneg _) (by linarith [hG_nn y])) hs_p.le
        have hint_diff : Integrable (fun u : Fin n → ℝ => (h (y - u + s • v) - h (y - u)) * mollifierND n r u) :=
          Integrable.mono' (hK_int.const_mul (2 * Mh))
            (((hh_cont.comp ((continuous_const.sub continuous_id).add continuous_const)).sub
              (hh_cont.comp (continuous_const.sub continuous_id))).mul hK_cont).aestronglyMeasurable
            (Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn u)]
              exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hMh (y - u + s • v), hMh (y - u)])) (hK_nn u))
        have hle_int : hr_fn (y + s • v) - hr_fn y ≤ s * ((G y + ε) * Real.sqrt ((1 + ε) * Q)) := by
          rw [hdiff_cov]
          calc ∫ u : Fin n → ℝ, (h (y - u + s • v) - h (y - u)) * mollifierND n r u
              ≤ ∫ u : Fin n → ℝ, (s * ((G y + ε) * Real.sqrt ((1 + ε) * Q))) * mollifierND n r u := by
                refine integral_mono hint_diff (hK_int.const_mul _) fun u => ?_
                by_cases hu : r ≤ ‖u‖
                · rw [hK_supp u hu, mul_zero, mul_zero]
                · push Not at hu
                  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hseg_u u hu.le)) (hK_nn u)
            _ = s * ((G y + ε) * Real.sqrt ((1 + ε) * Q)) := by rw [integral_const_mul, hK_int1, mul_one]
        rw [zero_add, inv_mul_le_iff₀ hs_p]; exact hle_int
      -- Square `Q ≤ (G y + ε) * √((1 + ε) Q)` to get `Q ≤ (1 + ε) (G y + ε)^2`!
      have hQ_sq : Q ≤ (1 + ε) * (G y + ε) ^ 2 := by
        rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
        · rw [← hQ0]; exact mul_nonneg (by linarith) (sq_nonneg _)
        · have hsq := pow_le_pow_left₀ hQ_nn hQ_le 2
          rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (1 + ε) * Q)] at hsq
          have hdiv : Q ^ 2 ≤ ((1 + ε) * (G y + ε) ^ 2) * Q := by linarith
          rw [sq] at hdiv
          exact le_of_mul_le_mul_right hdiv hQ_pos
      have hy3 : y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hGy_le : G y ≤ MG := hG_bdd3 y hy3
      have hGy_nn : 0 ≤ G y := hG_nn y
      calc Q ≤ (1 + ε) * (G y + ε) ^ 2 := hQ_sq
        _ = (1 + ε) * (G y) ^ 2 + ε * ((1 + ε) * (2 * G y + ε)) := by ring
        _ ≤ (1 + ε) * (G y) ^ 2 + ε * (2 * (2 * MG + 1)) := by
            have h1 : (1 + ε) * (2 * G y + ε) ≤ 2 * (2 * MG + 1) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
            linarith [mul_le_mul_of_nonneg_left h1 hε_pos.le]
  -- Apply `brascamp_lieb_compact` to `hr_fn` and compare with `h` using `|hr_fn - h| ≤ ε`!
  have hbl := brascamp_lieb_compact hm₀ hF hgF hHF_cont hHF_herm hHF_bounds hhr_deriv hgr_cont
    (R := R + 1) (by linarith) hhr_supp
  let μr : ℝ := (∫ x : Fin n → ℝ, hr_fn x * Real.exp (-F x)) / Z
  have hμ_diff : |μr - μh| ≤ ε := by
    have hhr_int : Integrable (fun x : Fin n → ℝ => hr_fn x * Real.exp (-F x)) :=
      integrable_poly_mul_gaussian hdecay
        (continuous_iff_continuousAt.mpr fun x => (hhr_deriv x).continuousAt).aestronglyMeasurable
        (C_g := Mh + ε) (k := 0) (by positivity) fun x => by
          have : |hr_fn x| ≤ Mh + ε := by
            have := abs_sub_abs_le_abs_sub (hr_fn x) (h x); linarith [hhr_approx x, hMh x]
          simpa using this
    dsimp only [μr, μh]
    rw [← sub_div, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos, ← integral_sub hhr_int hint_h]
    calc |∫ x : Fin n → ℝ, (hr_fn x * Real.exp (-F x) - h x * Real.exp (-F x))|
        ≤ ∫ x : Fin n → ℝ, |hr_fn x * Real.exp (-F x) - h x * Real.exp (-F x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin n → ℝ, ε * Real.exp (-F x) := by
          refine integral_mono (hhr_int.sub hint_h).abs (hZ_int.const_mul ε) fun x => ?_
          rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hhr_approx x) (Real.exp_pos _).le
      _ = ε * Z := integral_const_mul ε _
  -- Compare `∫ (h - μh)^2 e^{-F}` with `∫ (hr_fn - μr)^2 e^{-F}`:
  -- since `|(h - μh) - (hr_fn - μr)| ≤ 2 ε` and `|(h - μh) + (hr_fn - μr)| ≤ 2 (Mh + |μh| + 1)`,
  -- `(h - μh)^2 - (hr_fn - μr)^2 ≤ 4 ε (Mh + |μh| + 1)`!
  have hvar_cmp : ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
      (∫ x : Fin n → ℝ, (hr_fn x - μr) ^ 2 * Real.exp (-F x)) + 4 * ε * (Mh + |μh| + 1) * Z := by
    have hhr_cont : Continuous hr_fn := continuous_iff_continuousAt.mpr fun x => (hhr_deriv x).continuousAt
    have hint_hr2 : Integrable (fun x : Fin n → ℝ => (hr_fn x - μr) ^ 2 * Real.exp (-F x)) :=
      integrable_poly_mul_gaussian hdecay ((hhr_cont.sub continuous_const).pow 2).aestronglyMeasurable
        (C_g := (Mh + ε + |μr|) ^ 2) (k := 0) (sq_nonneg _) fun x => by
          have hx1 : |hr_fn x| ≤ Mh + ε := by
            have := abs_sub_abs_le_abs_sub (hr_fn x) (h x); linarith [hhr_approx x, hMh x]
          rw [abs_of_nonneg (sq_nonneg _), pow_zero, mul_one, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    have hpt : ∀ x : Fin n → ℝ,
        (h x - μh) ^ 2 * Real.exp (-F x) ≤
          (hr_fn x - μr) ^ 2 * Real.exp (-F x) + (4 * ε * (Mh + |μh| + 1)) * Real.exp (-F x) := fun x => by
      have hdiff1 : |(h x - μh) - (hr_fn x - μr)| ≤ 2 * ε := by
        have hrew : (h x - μh) - (hr_fn x - μr) = -(hr_fn x - h x) + (μr - μh) := by ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hhr_approx x, hμ_diff])
      have hsum1 : |(h x - μh) + (hr_fn x - μr)| ≤ 2 * (Mh + |μh| + 1) := by
        have h1 : |h x - μh| ≤ Mh + |μh| := (abs_sub _ _).trans (by linarith [hMh x])
        have h2 : |hr_fn x - μr| ≤ Mh + |μh| + 2 * ε := by
          have hrew : hr_fn x - μr = (h x - μh) + ((hr_fn x - h x) - (μr - μh)) := by ring
          rw [hrew]
          exact (abs_add_le _ _).trans (add_le_add h1 ((abs_sub _ _).trans (by linarith [hhr_approx x, hμ_diff])))
        exact (abs_add_le _ _).trans (by linarith)
      have hsq_diff : (h x - μh) ^ 2 - (hr_fn x - μr) ^ 2 ≤ 4 * ε * (Mh + |μh| + 1) := by
        have hfac : (h x - μh) ^ 2 - (hr_fn x - μr) ^ 2 =
            ((h x - μh) - (hr_fn x - μr)) * ((h x - μh) + (hr_fn x - μr)) := by ring
        rw [hfac]
        calc ((h x - μh) - (hr_fn x - μr)) * ((h x - μh) + (hr_fn x - μr))
            ≤ |((h x - μh) - (hr_fn x - μr)) * ((h x - μh) + (hr_fn x - μr))| := le_abs_self _
          _ = |(h x - μh) - (hr_fn x - μr)| * |(h x - μh) + (hr_fn x - μr)| := abs_mul _ _
          _ ≤ (2 * ε) * (2 * (Mh + |μh| + 1)) := mul_le_mul hdiff1 hsum1 (abs_nonneg _) (by positivity)
          _ = 4 * ε * (Mh + |μh| + 1) := by ring
      have hmul := mul_le_mul_of_nonneg_right hsq_diff (Real.exp_pos (-F x)).le
      linarith
    have hmono := integral_mono hint_h2 (hint_hr2.add (hZ_int.const_mul _)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_hr2 (hZ_int.const_mul _), integral_const_mul] at hmono
    exact hmono
  -- Bound the Brascamp–Lieb RHS of `hr_fn` by `(1 + ε) ∫ G^2 e^{-F} + ε * 2 (2 MG + 1) Z`!
  have hrhs_cmp : ∫ x : Fin n → ℝ, dotProduct (gr_fn x) ((HF x)⁻¹.mulVec (gr_fn x)) * Real.exp (-F x) ≤
      (1 + ε) * (∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x)) + ε * (2 * (2 * MG + 1)) * Z := by
    have hQ_int : Integrable (fun x : Fin n → ℝ => dotProduct (gr_fn x) ((HF x)⁻¹.mulVec (gr_fn x)) * Real.exp (-F x)) := by
      have hcont_Q : Continuous (fun x : Fin n → ℝ => dotProduct (gr_fn x) ((HF x)⁻¹.mulVec (gr_fn x))) := by
        have hHFinv_cont : Continuous (fun x : Fin n → ℝ => (HF x)⁻¹) :=
          continuous_iff_continuousAt.mpr fun x =>
            (continuousAt_matrix_inv_tr (hHF_pd x).det_pos.ne').comp hHF_cont.continuousAt
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hgr_cont).mul
          (continuous_finsetSum _ fun j _ =>
            (((continuous_apply j).comp ((continuous_apply i).comp hHFinv_cont)).mul
              ((continuous_apply j).comp hgr_cont)))
      refine Integrable.mono' ((hG_int.const_mul (1 + ε)).add (hZ_int.const_mul (ε * (2 * (2 * MG + 1)))))
        (hcont_Q.mul (Real.continuous_exp.comp
          (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt).neg)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ dotProduct (gr_fn x) ((HF x)⁻¹.mulVec (gr_fn x)) := by
        simpa only [star_trivial] using (hHF_pd x).inv.posSemidef.dotProduct_mulVec_nonneg (gr_fn x)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
      have := mul_le_mul_of_nonneg_right (hgr_bound x) (Real.exp_pos (-F x)).le
      dsimp only [Pi.add_apply]; linarith
    have hmono := integral_mono hQ_int ((hG_int.const_mul (1 + ε)).add (hZ_int.const_mul (ε * (2 * (2 * MG + 1)))))
      fun x => by
        have := mul_le_mul_of_nonneg_right (hgr_bound x) (Real.exp_pos (-F x)).le
        dsimp only [Pi.add_apply]; linarith
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hG_int.const_mul (1 + ε)) (hZ_int.const_mul (ε * (2 * (2 * MG + 1)))),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  dsimp only [μr] at hvar_cmp
  linarith

/-- **Full Brascamp–Lieb Variance Inequality for Locally Lipschitz Functions with Polynomial Growth
(Section 4.2, Equation `(eq:variance)`)**:
For any `C²` strongly convex potential `F` (`m₀ I ⪯ HF ⪯ M₀ I`) and ANY `h, G : (Fin n → ℝ) → ℝ`
with `HasLocalMetricGrad HF h G`, continuous `G ≥ 0`, and polynomial growth on `|h|` and `G`:
`∫ (h - E_μ h)^2 e^{-F} ≤ ∫ G^2 e^{-F}`! -/
theorem brascamp_lieb_local {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h G : (Fin n → ℝ) → ℝ}
    (hloc : HasLocalMetricGrad HF h G)
    (hG_cont : Continuous G) (hG_nn : ∀ y, 0 ≤ G y)
    {C_p : ℝ} {k : ℕ} (hCp : 0 ≤ C_p)
    (hpoly : ∀ y : Fin n → ℝ, |h y| ≤ C_p * (1 + ‖y‖) ^ k ∧ G y ≤ C_p * (1 + ‖y‖) ^ k) :
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-F x)
    let μh : ℝ := (∫ x : Fin n → ℝ, h x * Real.exp (-F x)) / Z
    ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
      ∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x) := by
  intro Z μh
  have hdecay : HasGaussianDecay (fun x => Real.exp (-F x)) :=
    strong_convex_gaussian_decay hm₀ hF hgF hHF_cont hHF_bounds
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hh_cont : Continuous h := continuous_of_hasLocalMetricGrad hM₀ (fun x v => (hHF_bounds x v).2) hloc
  -- Cutoff radius sequence `R_N = N + 1` (`N : ℕ`), `h_N = χ_{R_N} * h`, `G_N = χ_{R_N} * G + |h| * √(m₀⁻¹ ‖∇χ_{R_N}‖₂²)`!
  let Rseq : ℕ → ℝ := fun N => (N : ℝ) + 1
  have hR_pos : ∀ N : ℕ, 0 < Rseq N := fun N => by dsimp only [Rseq]; positivity
  -- Global derivative constant `Cβ` for `bumpCutoff1D` (independent of `R`)!
  obtain ⟨_, _, _, _, _, _, Cβ, hCβ_pos, hCβ_1⟩ := smoothCutoffND_props n zero_lt_one
  have hgrad_bound : ∀ (N : ℕ) (y : Fin n → ℝ) (i : Fin n),
      |gradCutoffND n (Rseq N) y i| ≤ Cβ / Rseq N := fun N y i => by
    have h1 := hCβ_1 ((Rseq N)⁻¹ • y) i
    dsimp only [gradCutoffND] at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, div_one] at h1
    have heq : (Rseq N)⁻¹ * y i = y i / Rseq N := by ring
    have heq_p : ∀ j, (Rseq N)⁻¹ * y j = y j / Rseq N := fun j => by ring
    simp_rw [heq, heq_p] at h1
    rw [abs_mul, abs_div, abs_of_pos (hR_pos N)]
    rw [abs_mul] at h1
    have hrew : |deriv bumpCutoff1D (y i / Rseq N)| / Rseq N *
        |∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / Rseq N)| =
        (|deriv bumpCutoff1D (y i / Rseq N)| *
        |∏ j ∈ Finset.univ.erase i, bumpCutoff1D (y j / Rseq N)|) / Rseq N := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right h1 (hR_pos N).le
  let hN : ℕ → (Fin n → ℝ) → ℝ := fun N y => smoothCutoffND n (Rseq N) y * h y
  let GN : ℕ → (Fin n → ℝ) → ℝ := fun N y =>
    smoothCutoffND n (Rseq N) y * G y +
    |h y| * Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y))
  -- Verify `HasLocalMetricGrad HF (hN N) (GN N)` for every `N : ℕ`!
  have hloc_N : ∀ N : ℕ, HasLocalMetricGrad HF (hN N) (GN N) := by
    intro N y ε hε
    obtain ⟨hχ_01, _, _, hχ_deriv, hχ_gcont, _, _⟩ := smoothCutoffND_props n (hR_pos N)
    have hχ_cont : Continuous (smoothCutoffND n (Rseq N)) :=
      continuous_iff_continuousAt.mpr fun x => (hχ_deriv x).continuousAt
    -- Local metric gradient of `h` at `y` with `ε / 3`:
    obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := hloc y (ε / 3) (by linarith)
    -- `HasFDerivAt` of `χ` at `y` gives `|χ z - χ y - ⟨∇χ y, z - y⟩| ≤ ε' ‖z - y‖`!
    let c_grad : ℝ := ε / (3 * (|h y| + 1) * Real.sqrt (m₀⁻¹) + 1)
    have hc_grad_pos : 0 < c_grad := by positivity
    have hχ_lo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hχ_deriv y)) hc_grad_pos
    rw [Metric.eventually_nhds_iff] at hχ_lo
    obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := hχ_lo
    -- Continuity of `χ` at `y` gives `|χ z - χ y| * (G y + ε / 3) ≤ ε / 3`!
    have hχ_c := Metric.continuousAt_iff.mp (hχ_cont.continuousAt (x := y))
      (ε / (3 * (G y + ε / 3 + 1))) (div_pos hε (by linarith [hG_nn y]))
    obtain ⟨δ₃, hδ₃, hδ₃_b⟩ := hχ_c
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun z hz => ?_⟩
    have hz1 : ‖z - y‖ < δ₁ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz2 : dist z y < δ₂ := by rw [dist_eq_norm]; exact hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hz3 : dist z y < δ₃ := by rw [dist_eq_norm]; exact hz.trans_le (min_le_right _ _)
    let q : ℝ := Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hnorm_le_q : ‖z - y‖ ≤ Real.sqrt (m₀⁻¹) * q := by
      have hdot_ge : ‖z - y‖ ^ 2 ≤ dotProduct (z - y) (z - y) := by
        by_cases hn0 : n = 0
        · subst hn0; have h0 : z - y = 0 := funext fun i => i.elim0; rw [h0]; simp
        · rw [Pi.norm_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
            ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖(z - y) i‖₊)
          have heq : ((Finset.univ.sup fun i : Fin n => ‖(z - y) i‖₊ : NNReal) : ℝ) = |(z - y) i₀| := by
            rw [hi₀]; simp [Real.norm_eq_abs]
          rw [heq, sq_abs, sq]; unfold dotProduct
          exact Finset.single_le_sum (f := fun j => (z - y) j * (z - y) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i₀)
      have hm_le := (hHF_bounds y (z - y)).1
      have h1 : ‖z - y‖ ^ 2 ≤ m₀⁻¹ * dotProduct (z - y) ((HF y).mulVec (z - y)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm₀]; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hm₀.le)] at h2
      exact h2
    have hdot_le_q : Real.sqrt (dotProduct (z - y) (z - y)) ≤ Real.sqrt (m₀⁻¹) * q := by
      have hm_le := (hHF_bounds y (z - y)).1
      have h1 : dotProduct (z - y) (z - y) ≤ m₀⁻¹ * dotProduct (z - y) ((HF y).mulVec (z - y)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm₀]; nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (inv_nonneg.mpr hm₀.le)] at h2
      exact h2
    -- Split `χ z * h z - χ y * h y = χ y * (h z - h y) + (χ z - χ y) * h y + (χ z - χ y) * (h z - h y)`!
    have hsplit : hN N z - hN N y =
        smoothCutoffND n (Rseq N) y * (h z - h y) +
        (smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * h y +
        (smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * (h z - h y) := by
      dsimp only [hN]; ring
    have ht1 : |smoothCutoffND n (Rseq N) y * (h z - h y)| ≤
        (smoothCutoffND n (Rseq N) y * G y + ε / 3) * q := by
      rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
      have h1 := mul_le_mul_of_nonneg_left (hδ₁_b z hz1) (hχ_01 y).1
      have h2 : smoothCutoffND n (Rseq N) y * (ε / 3) ≤ ε / 3 := by nlinarith [(hχ_01 y).2]
      nlinarith
    have ht2 : |(smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * h y| ≤
        (|h y| * Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) + ε / 3) * q := by
      rw [abs_mul]
      have hχ_est := hδ₂_b hz2
      rw [Real.norm_eq_abs, dotCLM_apply] at hχ_est
      have hχ_sub : |smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y| ≤
          |dotProduct (gradCutoffND n (Rseq N) y) (z - y)| + c_grad * ‖z - y‖ := by
        have htri := abs_add_le (smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y -
          dotProduct (gradCutoffND n (Rseq N) y) (z - y)) (dotProduct (gradCutoffND n (Rseq N) y) (z - y))
        rw [sub_add_cancel] at htri; linarith
      have hcs_dot : |dotProduct (gradCutoffND n (Rseq N) y) (z - y)| ≤
          Real.sqrt (dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) *
          Real.sqrt (dotProduct (z - y) (z - y)) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gradCutoffND n (Rseq N) y) (z - y)
        have h1 : (dotProduct (gradCutoffND n (Rseq N) y) (z - y)) ^ 2 ≤
            dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y) * dotProduct (z - y) (z - y) := by
          unfold dotProduct
          simpa only [sq] using hcs
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (show 0 ≤ dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y) from Finset.sum_nonneg fun i _ => mul_self_nonneg _)] at h2
        exact h2
      have hterm_a : |dotProduct (gradCutoffND n (Rseq N) y) (z - y)| ≤
          Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) * q := by
        calc |dotProduct (gradCutoffND n (Rseq N) y) (z - y)|
            ≤ Real.sqrt (dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) *
              (Real.sqrt (m₀⁻¹) * q) :=
              hcs_dot.trans (mul_le_mul_of_nonneg_left hdot_le_q (Real.sqrt_nonneg _))
          _ = Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) * q := by
              rw [Real.sqrt_mul (inv_nonneg.mpr hm₀.le)]; ring
      have hterm_b : |h y| * (c_grad * ‖z - y‖) ≤ (ε / 3) * q := by
        have h1 : |h y| * (c_grad * Real.sqrt (m₀⁻¹)) ≤ ε / 3 := by
          dsimp only [c_grad]
          have hden : 0 < 3 * (|h y| + 1) * Real.sqrt (m₀⁻¹) + 1 := by positivity
          have hrew : |h y| * (ε / (3 * (|h y| + 1) * Real.sqrt (m₀⁻¹) + 1) * Real.sqrt (m₀⁻¹)) =
              ε * ((|h y| * Real.sqrt (m₀⁻¹)) / (3 * (|h y| + 1) * Real.sqrt (m₀⁻¹) + 1)) := by ring
          rw [hrew]
          have hfrac : (|h y| * Real.sqrt (m₀⁻¹)) / (3 * (|h y| + 1) * Real.sqrt (m₀⁻¹) + 1) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ hden (by norm_num)]
            nlinarith [abs_nonneg (h y), Real.sqrt_nonneg (m₀⁻¹)]
          nlinarith
        calc |h y| * (c_grad * ‖z - y‖)
            ≤ |h y| * (c_grad * (Real.sqrt (m₀⁻¹) * q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le_q hc_grad_pos.le) (abs_nonneg _)
          _ = (|h y| * (c_grad * Real.sqrt (m₀⁻¹))) * q := by ring
          _ ≤ (ε / 3) * q := mul_le_mul_of_nonneg_right h1 hq_nn
      calc |smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y| * |h y|
          ≤ (Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) * q +
              c_grad * ‖z - y‖) * |h y| :=
            mul_le_mul_of_nonneg_right (hχ_sub.trans (add_le_add hterm_a le_rfl)) (abs_nonneg _)
        _ = |h y| * Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) * q +
              |h y| * (c_grad * ‖z - y‖) := by ring
        _ ≤ (|h y| * Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) + ε / 3) * q := by
              linarith
    have ht3 : |(smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * (h z - h y)| ≤ (ε / 3) * q := by
      rw [abs_mul]
      have h1 : |smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y| < ε / (3 * (G y + ε / 3 + 1)) := by
        simpa [Real.dist_eq] using hδ₃_b hz3
      have h2 := hδ₁_b z hz1
      have h3 : (ε / (3 * (G y + ε / 3 + 1))) * (G y + ε / 3) ≤ ε / 3 := by
        have hden : 0 < 3 * (G y + ε / 3 + 1) := by linarith [hG_nn y]
        have hden1 : G y + ε / 3 + 1 ≠ 0 := by linarith [hG_nn y]
        have hrew : ε / (3 * (G y + ε / 3 + 1)) * (G y + ε / 3) =
            (ε / 3) * ((G y + ε / 3) / (G y + ε / 3 + 1)) := by field_simp
        rw [hrew]
        have hfrac : (G y + ε / 3) / (G y + ε / 3 + 1) ≤ 1 :=
          (div_le_one (by linarith [hG_nn y])).mpr (by linarith)
        nlinarith
      calc |smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y| * |h z - h y|
          ≤ (ε / (3 * (G y + ε / 3 + 1))) * ((G y + ε / 3) * q) :=
            mul_le_mul h1.le h2 (abs_nonneg _) (div_nonneg hε.le (by linarith [hG_nn y]))
        _ = ((ε / (3 * (G y + ε / 3 + 1))) * (G y + ε / 3)) * q := by ring
        _ ≤ (ε / 3) * q := mul_le_mul_of_nonneg_right h3 hq_nn
    rw [hsplit]
    have htri : |smoothCutoffND n (Rseq N) y * (h z - h y) +
        (smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * h y +
        (smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * (h z - h y)| ≤
        |smoothCutoffND n (Rseq N) y * (h z - h y)| +
        |(smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * h y| +
        |(smoothCutoffND n (Rseq N) z - smoothCutoffND n (Rseq N) y) * (h z - h y)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [GN]
    linarith
  -- Uniform polynomial envelope on `GN N y` and `hN N y`!
  let CG : ℝ := C_p * (1 + Real.sqrt (m₀⁻¹ * (n : ℝ)) * Cβ)
  have hCG_nn : 0 ≤ CG := by positivity
  have hGN_le : ∀ N y, GN N y ≤ CG * (1 + ‖y‖) ^ k := fun N y => by
    obtain ⟨hχ_01, _, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
    have hdot_le : dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y) ≤
        (n : ℝ) * (Cβ / Rseq N) ^ 2 := by
      unfold dotProduct
      calc ∑ i : Fin n, gradCutoffND n (Rseq N) y i * gradCutoffND n (Rseq N) y i
          ≤ ∑ _i : Fin n, (Cβ / Rseq N) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgrad_bound N y i) 2
        _ = (n : ℝ) * (Cβ / Rseq N) ^ 2 := by simp
    have hR1 : 1 ≤ Rseq N := by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsqrt_le : Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) ≤
        Real.sqrt (m₀⁻¹ * (n : ℝ)) * Cβ := by
      have h1 : m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y) ≤
          (m₀⁻¹ * (n : ℝ)) * Cβ ^ 2 := by
        have h2 : (Cβ / Rseq N) ^ 2 ≤ Cβ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (div_le_self hCβ_pos.le hR1) 2
        have h3 := mul_le_mul_of_nonneg_left hdot_le (inv_nonneg.mpr hm₀.le)
        nlinarith [mul_nonneg (inv_nonneg.mpr hm₀.le) (Nat.cast_nonneg (α := ℝ) n)]
      calc Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y))
          ≤ Real.sqrt ((m₀⁻¹ * (n : ℝ)) * Cβ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (m₀⁻¹ * (n : ℝ)) * Cβ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCβ_pos.le]
    dsimp only [GN, CG]
    have h1 : smoothCutoffND n (Rseq N) y * G y ≤ C_p * (1 + ‖y‖) ^ k :=
      (mul_le_of_le_one_left (hG_nn y) (hχ_01 y).2).trans (hpoly y).2
    have h2 : |h y| * Real.sqrt (m₀⁻¹ * dotProduct (gradCutoffND n (Rseq N) y) (gradCutoffND n (Rseq N) y)) ≤
        C_p * (1 + ‖y‖) ^ k * (Real.sqrt (m₀⁻¹ * (n : ℝ)) * Cβ) :=
      mul_le_mul (hpoly y).1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    linarith
  -- Apply `brascamp_lieb_compact_local` to each `(hN N, GN N)`!
  have hbl_N : ∀ N : ℕ,
      let μN : ℝ := (∫ x : Fin n → ℝ, hN N x * Real.exp (-F x)) / Z
      ∫ x : Fin n → ℝ, (hN N x - μN) ^ 2 * Real.exp (-F x) ≤
        ∫ x : Fin n → ℝ, (GN N x) ^ 2 * Real.exp (-F x) := fun N => by
    obtain ⟨hχ_01, _, hχ_0, hχ_deriv, hχ_gcont, _, _⟩ := smoothCutoffND_props n (hR_pos N)
    have hχ_cont : Continuous (smoothCutoffND n (Rseq N)) :=
      continuous_iff_continuousAt.mpr fun x => (hχ_deriv x).continuousAt
    have hGN_cont : Continuous (GN N) := by
      refine (hχ_cont.mul hG_cont).add (hh_cont.abs.mul (Real.continuous_sqrt.comp (continuous_const.mul ?_)))
      unfold dotProduct
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hχ_gcont).mul ((continuous_apply i).comp hχ_gcont)
    have hGN_nn : ∀ y, 0 ≤ GN N y := fun y =>
      add_nonneg (mul_nonneg (hχ_01 y).1 (hG_nn y)) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    have hGN_int : Integrable (fun x : Fin n → ℝ => (GN N x) ^ 2 * Real.exp (-F x)) :=
      integrable_poly_mul_gaussian hdecay (hGN_cont.pow 2).aestronglyMeasurable
        (C_g := CG ^ 2) (k := 2 * k) (sq_nonneg CG) fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          calc (GN N y) ^ 2 ≤ (CG * (1 + ‖y‖) ^ k) ^ 2 := pow_le_pow_left₀ (hGN_nn y) (hGN_le N y) 2
            _ = CG ^ 2 * (1 + ‖y‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
    exact brascamp_lieb_compact_local hm₀ hM₀ hF hgF hHF_cont hHF_herm hHF_bounds (hloc_N N)
      hGN_cont hGN_nn hGN_int (R := 2 * Rseq N) (by linarith [hR_pos N])
      (fun y hy => by dsimp only [hN]; rw [hχ_0 y hy, zero_mul])
  -- Pass `N → ∞` by dominated convergence (`tendsto_integral_of_dominated_convergence`)!
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hdom1 : Integrable (fun y : Fin n → ℝ => (C_p * (1 + ‖y‖) ^ k) * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay (continuous_const.mul ((continuous_const.add continuous_norm).pow k)).aestronglyMeasurable
      (C_g := C_p) (k := k) hCp fun y => by rw [abs_of_nonneg (by positivity)]
  have hdom2 : Integrable (fun y : Fin n → ℝ => (CG ^ 2 * (1 + ‖y‖) ^ (2 * k)) * Real.exp (-F y)) :=
    integrable_poly_mul_gaussian hdecay (continuous_const.mul ((continuous_const.add continuous_norm).pow (2 * k))).aestronglyMeasurable
      (C_g := CG ^ 2) (k := 2 * k) (sq_nonneg CG) fun y => by rw [abs_of_nonneg (by positivity)]
  have hμ_lim : Tendsto (fun N : ℕ => (∫ x : Fin n → ℝ, hN N x * Real.exp (-F x)) / Z) atTop (nhds μh) := by
    refine Tendsto.div_const ?_ Z
    refine tendsto_integral_of_dominated_convergence (fun y => (C_p * (1 + ‖y‖) ^ k) * Real.exp (-F y))
      (fun N => ?_) hdom1 (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · obtain ⟨_, _, _, hχ_d, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      exact (((continuous_iff_continuousAt.mpr fun x => (hχ_d x).continuousAt).mul hh_cont).mul
        (Real.continuous_exp.comp hF_cont.neg)).aestronglyMeasurable
    · obtain ⟨hχ_01, _, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp only [hN]; rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2).trans (hpoly y).1) (Real.exp_pos _).le
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN_ge
      obtain ⟨_, hχ_1, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      have hy_le : ‖y‖ ≤ Rseq N := by
        dsimp only [Rseq]
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith
      dsimp only [hN]; rw [hχ_1 y hy_le, one_mul]
  -- Bound `|μN| ≤ Bμ` uniformly for all `N` (since `μN → μh`)!
  obtain ⟨Bμ, hBμ_pos, hBμ⟩ : ∃ Bμ : ℝ, 0 < Bμ ∧ ∀ N : ℕ,
      |(∫ x : Fin n → ℝ, hN N x * Real.exp (-F x)) / Z| ≤ Bμ := by
    refine ⟨(∫ y : Fin n → ℝ, (C_p * (1 + ‖y‖) ^ k) * Real.exp (-F y)) / Z + 1,
      add_pos_of_nonneg_of_pos (div_nonneg (integral_nonneg fun y => by positivity) hZ_pos.le) zero_lt_one,
      fun N => ?_⟩
    rw [abs_div, abs_of_pos hZ_pos]
    have h1 : |∫ x : Fin n → ℝ, hN N x * Real.exp (-F x)| ≤
        ∫ y : Fin n → ℝ, (C_p * (1 + ‖y‖) ^ k) * Real.exp (-F y) := by
      have hint_N : Integrable (fun x : Fin n → ℝ => hN N x * Real.exp (-F x)) := by
        obtain ⟨hχ_01, _, _, hχ_d, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
        exact Integrable.mono' hdom1
          ((((continuous_iff_continuousAt.mpr fun x => (hχ_d x).continuousAt).mul hh_cont).mul
            (Real.continuous_exp.comp hF_cont.neg)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            dsimp only [hN]; rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2).trans (hpoly y).1) (Real.exp_pos _).le)
      exact abs_integral_le_integral_abs.trans (integral_mono hint_N.abs hdom1 fun y => by
        obtain ⟨hχ_01, _, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; dsimp only [hN]; rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2).trans (hpoly y).1) (Real.exp_pos _).le)
    linarith [div_le_div_of_nonneg_right h1 hZ_pos.le]
  have hLHS_lim : Tendsto (fun N : ℕ =>
      ∫ x : Fin n → ℝ, (hN N x - (∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z) ^ 2 * Real.exp (-F x))
      atTop (nhds (∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x))) := by
    let domL : (Fin n → ℝ) → ℝ := fun y => ((C_p + Bμ) ^ 2 * (1 + ‖y‖) ^ (2 * k)) * Real.exp (-F y)
    have hdomL : Integrable domL :=
      integrable_poly_mul_gaussian hdecay
        (continuous_const.mul ((continuous_const.add continuous_norm).pow (2 * k))).aestronglyMeasurable
        (C_g := (C_p + Bμ) ^ 2) (k := 2 * k) (sq_nonneg _) fun y => by rw [abs_of_nonneg (by positivity)]
    refine tendsto_integral_of_dominated_convergence domL (fun N => ?_) hdomL
      (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · obtain ⟨_, _, _, hχ_d, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      exact (((((continuous_iff_continuousAt.mpr fun x => (hχ_d x).continuousAt).mul hh_cont).sub
        continuous_const).pow 2).mul (Real.continuous_exp.comp hF_cont.neg)).aestronglyMeasurable
    · obtain ⟨hχ_01, _, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have h1 : |hN N y| ≤ C_p * (1 + ‖y‖) ^ k := by
        dsimp only [hN]; rw [abs_mul, abs_of_nonneg (hχ_01 y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2).trans (hpoly y).1
      have h1k : (1 : ℝ) ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
      have hsub : |hN N y - (∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z| ≤ (C_p + Bμ) * (1 + ‖y‖) ^ k := by
        calc |hN N y - (∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z|
            ≤ |hN N y| + |(∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z| := abs_sub _ _
          _ ≤ C_p * (1 + ‖y‖) ^ k + Bμ := add_le_add h1 (hBμ N)
          _ ≤ C_p * (1 + ‖y‖) ^ k + Bμ * (1 + ‖y‖) ^ k := by nlinarith
          _ = (C_p + Bμ) * (1 + ‖y‖) ^ k := by ring
      have hsq : (hN N y - (∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z) ^ 2 ≤
          (C_p + Bμ) ^ 2 * (1 + ‖y‖) ^ (2 * k) := by
        rw [← sq_abs]
        calc |hN N y - (∫ w : Fin n → ℝ, hN N w * Real.exp (-F w)) / Z| ^ 2
            ≤ ((C_p + Bμ) * (1 + ‖y‖) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2
          _ = (C_p + Bμ) ^ 2 * (1 + ‖y‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    · have hhN_y : Tendsto (fun N : ℕ => hN N y) atTop (nhds (h y)) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN_ge
        obtain ⟨_, hχ_1, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
        have hy_le : ‖y‖ ≤ Rseq N := by
          dsimp only [Rseq]
          have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
          linarith
        dsimp only [hN]; rw [hχ_1 y hy_le, one_mul]
      exact ((hhN_y.sub hμ_lim).pow 2).mul tendsto_const_nhds
  have hRHS_lim : Tendsto (fun N : ℕ => ∫ x : Fin n → ℝ, (GN N x) ^ 2 * Real.exp (-F x))
      atTop (nhds (∫ x : Fin n → ℝ, (G x) ^ 2 * Real.exp (-F x))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (CG ^ 2 * (1 + ‖y‖) ^ (2 * k)) * Real.exp (-F y))
      (fun N => ?_) hdom2 (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · obtain ⟨_, _, _, hχ_d, hχ_gc, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      have hGN_cont : Continuous (GN N) := by
        refine ((continuous_iff_continuousAt.mpr fun x => (hχ_d x).continuousAt).mul hG_cont).add
          (hh_cont.abs.mul (Real.continuous_sqrt.comp (continuous_const.mul ?_)))
        unfold dotProduct
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hχ_gc).mul ((continuous_apply i).comp hχ_gc)
      exact ((hGN_cont.pow 2).mul (Real.continuous_exp.comp hF_cont.neg)).aestronglyMeasurable
    · obtain ⟨hχ_01, _, _, _, _, _, _⟩ := smoothCutoffND_props n (hR_pos N)
      have hGN_nn : 0 ≤ GN N y :=
        add_nonneg (mul_nonneg (hχ_01 y).1 (hG_nn y)) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hsq : (GN N y) ^ 2 ≤ CG ^ 2 * (1 + ‖y‖) ^ (2 * k) := by
        calc (GN N y) ^ 2 ≤ (CG * (1 + ‖y‖) ^ k) ^ 2 := pow_le_pow_left₀ hGN_nn (hGN_le N y) 2
          _ = CG ^ 2 * (1 + ‖y‖) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN_ge
      obtain ⟨_, hχ_1, _, _, _, hχ_g0, _⟩ := smoothCutoffND_props n (hR_pos N)
      have hy_lt : ‖y‖ < Rseq N := by
        dsimp only [Rseq]
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith
      dsimp only [GN]; rw [hχ_1 y hy_lt.le, hχ_g0 y hy_lt, dotProduct_zero, mul_zero,
        Real.sqrt_zero, mul_zero, add_zero, one_mul]
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hbl_N)

/-- Corollary: `brascamp_lieb_smooth_poly` for ANY `C¹` function `h` with polynomial growth on `|h|`
and `‖gh‖` (e.g., linear coordinates `h(y) = ⟨w, e(y)⟩`!). -/
theorem brascamp_lieb_smooth_poly {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h : (Fin n → ℝ) → ℝ} {gh : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh : ∀ x, HasFDerivAt h (dotCLM (gh x)) x)
    (hgh_cont : Continuous gh)
    {C_p : ℝ} {k : ℕ} (hCp : 0 ≤ C_p)
    (hpoly : ∀ y : Fin n → ℝ, |h y| ≤ C_p * (1 + ‖y‖) ^ k ∧ ∀ i, |gh y i| ≤ C_p * (1 + ‖y‖) ^ k) :
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-F x)
    let μh : ℝ := (∫ x : Fin n → ℝ, h x * Real.exp (-F x)) / Z
    ∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x) ≤
      ∫ x : Fin n → ℝ, dotProduct (gh x) ((HF x)⁻¹.mulVec (gh x)) * Real.exp (-F x) := by
  intro Z μh
  have hHF_pd : ∀ x, (HF x).PosDef := fun x => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHF_herm x, fun v hv => ?_⟩
    simp only [star_trivial]
    have hpos : 0 < dotProduct v v := by
      by_contra hle; push Not at hle; apply hv; ext i
      have hi : (v i) ^ 2 ≤ dotProduct v v := by
        unfold dotProduct; rw [sq]
        exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change v i = 0
      nlinarith [sq_nonneg (v i)]
    nlinarith [(hHF_bounds x v).1]
  have hHFinv_cont : Continuous (fun x : Fin n → ℝ => (HF x)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_matrix_inv_tr (hHF_pd x).det_pos.ne').comp hHF_cont.continuousAt
  let G : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y)))
  have hQ_nn : ∀ y, 0 ≤ dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y)) := fun y => by
    simpa only [star_trivial] using (hHF_pd y).inv.posSemidef.dotProduct_mulVec_nonneg (gh y)
  have hG_sq : ∀ y, (G y) ^ 2 = dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y)) := fun y =>
    Real.sq_sqrt (hQ_nn y)
  have hG_cont : Continuous G := by
    refine Real.continuous_sqrt.comp ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hgh_cont).mul
      (continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp hHFinv_cont)).mul
          ((continuous_apply j).comp hgh_cont)))
  -- Verify `HasLocalMetricGrad HF h G` via Cauchy–Schwarz in `HF y`!
  have hloc : HasLocalMetricGrad HF h G := by
    intro y ε hε
    have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hh y))
      (div_pos hε (Real.sqrt_pos.mpr (inv_pos.mpr hm₀)))
    rw [Metric.eventually_nhds_iff] at hlo
    obtain ⟨δ, hδ, hδ_b⟩ := hlo
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h1 := hδ_b (by rwa [dist_eq_norm])
    rw [Real.norm_eq_abs, dotCLM_apply] at h1
    have hsub : |h z - h y| ≤ |dotProduct (gh y) (z - y)| + (ε / Real.sqrt (m₀⁻¹)) * ‖z - y‖ := by
      have htri := abs_add_le (h z - h y - dotProduct (gh y) (z - y)) (dotProduct (gh y) (z - y))
      rw [sub_add_cancel] at htri; linarith
    -- Cauchy–Schwarz in `HF y`: `|⟨gh y, u⟩| ≤ G y * √(uᵀ HF(y) u)`!
    have hcs_HF : |dotProduct (gh y) (z - y)| ≤ G y * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
      let u := z - y
      let a := Real.sqrt (dotProduct u ((HF y).mulVec u))
      let b := G y
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hb : 0 ≤ b := Real.sqrt_nonneg _
      have hcs_pos : ∀ s : ℝ, s = 1 ∨ s = -1 → s * dotProduct (gh y) u ≤ b * a := fun s hs => by
        by_cases ha0 : a = 0
        · have hu0 : u = 0 := by
            by_contra hne
            have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hHF_pd y)).2 hne
            simp only [star_trivial] at hpos
            have : 0 < a := Real.sqrt_pos.mpr hpos
            linarith
          rw [hu0, dotProduct_zero, mul_zero]; exact mul_nonneg hb ha
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          -- Directly use `quad_complete_square_inv` with `c = b / a` and `t = 1`:
          by_cases hb0 : b = 0
          · have hq0 : dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y)) = 0 := by
              have := hG_sq y; change b ^ 2 = _ at this; rw [hb0, zero_pow (by norm_num)] at this; exact this.symm
            have hgh0 : gh y = 0 := by
              by_contra hne
              have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hHF_pd y).inv).2 hne
              simp only [star_trivial] at hpos; linarith
            rw [hgh0, zero_dotProduct, mul_zero]; exact mul_nonneg hb ha
          · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have hcomp' := quad_complete_square_inv (hHF_pd y) (c := b / a) (div_pos hb_pos ha_pos)
              (s • gh y) u (t := 1)
            rw [one_mul, smul_dotProduct, smul_eq_mul, one_pow, Matrix.mulVec_smul, smul_dotProduct,
              dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcomp'
            have hs2 : s * (s * dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y))) = b ^ 2 := by
              dsimp only [b]; rcases hs with rfl | rfl <;> simp [← hG_sq y]
            have ha2 : dotProduct u ((HF y).mulVec u) = a ^ 2 := by
              dsimp only [a]; rw [Real.sq_sqrt (by simpa only [star_trivial] using (hHF_pd y).posSemidef.dotProduct_mulVec_nonneg u)]
            rw [hs2, ha2] at hcomp'
            have h1' : b / a / 2 * a ^ 2 = b * a / 2 := by field_simp
            have h2' : 1 / (2 * (b / a)) * b ^ 2 = b * a / 2 := by field_simp
            linarith
      rw [abs_le]
      exact ⟨by linarith [hcs_pos (-1) (Or.inr rfl)], by linarith [hcs_pos 1 (Or.inl rfl)]⟩
    have hnorm_le_q : ‖z - y‖ ≤ Real.sqrt (m₀⁻¹) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
      have hdot_ge : ‖z - y‖ ^ 2 ≤ dotProduct (z - y) (z - y) := by
        by_cases hn0 : n = 0
        · subst hn0; have h0 : z - y = 0 := funext fun i => i.elim0; rw [h0]; simp
        · rw [Pi.norm_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ
            ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖(z - y) i‖₊)
          have heq : ((Finset.univ.sup fun i : Fin n => ‖(z - y) i‖₊ : NNReal) : ℝ) = |(z - y) i₀| := by
            rw [hi₀]; simp [Real.norm_eq_abs]
          rw [heq, sq_abs, sq]; unfold dotProduct
          exact Finset.single_le_sum (f := fun j => (z - y) j * (z - y) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i₀)
      have h1 : ‖z - y‖ ^ 2 ≤ m₀⁻¹ * dotProduct (z - y) ((HF y).mulVec (z - y)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm₀]; nlinarith [(hHF_bounds y (z - y)).1]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hm₀.le)] at h2
    have hrem : (ε / Real.sqrt (m₀⁻¹)) * ‖z - y‖ ≤ ε * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
      calc (ε / Real.sqrt (m₀⁻¹)) * ‖z - y‖
          ≤ (ε / Real.sqrt (m₀⁻¹)) * (Real.sqrt (m₀⁻¹) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))) :=
            mul_le_mul_of_nonneg_left hnorm_le_q (by positivity)
        _ = ε * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by
            have hne : Real.sqrt (m₀⁻¹) ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hm₀)).ne'
            field_simp
    linarith
  -- Polynomial bound on `G y`: `G y ≤ √(m₀⁻¹ * n) * C_p * (1 + ‖y‖)^k`!
  have hG_poly : ∀ y, G y ≤ (Real.sqrt (m₀⁻¹ * (n : ℝ)) * C_p + C_p) * (1 + ‖y‖) ^ k := fun y => by
    have hQ_le : dotProduct (gh y) ((HF y)⁻¹.mulVec (gh y)) ≤ m₀⁻¹ * dotProduct (gh y) (gh y) := by
      let u := (HF y)⁻¹.mulVec (gh y)
      have h1 := (hHF_bounds y u).1
      have hmul : HF y * (HF y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hHF_pd y).det_pos.ne')
      have hHu : (HF y).mulVec u = gh y := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [hHu, dotProduct_comm u (gh y)] at h1
      -- `m₀ * (u ⬝ᵥ u) ≤ ⟨gh y, u⟩ ≤ √(gh ⬝ᵥ gh) * √(u ⬝ᵥ u)`!
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gh y) u
      have hsq : (dotProduct (gh y) u) ^ 2 ≤ dotProduct (gh y) (gh y) * dotProduct u u := by
        unfold dotProduct; simpa only [sq] using hcs
      have hq_nn := hQ_nn y
      have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hmul_m : m₀ * (dotProduct (gh y) u) ^ 2 ≤ dotProduct (gh y) (gh y) * (m₀ * dotProduct u u) := by
        nlinarith
      have h2 : m₀ * (dotProduct (gh y) u) ^ 2 ≤ dotProduct (gh y) (gh y) * dotProduct (gh y) u :=
        hmul_m.trans (mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
      rcases eq_or_lt_of_le hq_nn with h0 | hpos
      · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hm₀.le) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      · have h3 : m₀ * dotProduct (gh y) u ≤ dotProduct (gh y) (gh y) := by
          have : (m₀ * dotProduct (gh y) u) * dotProduct (gh y) u ≤
              dotProduct (gh y) (gh y) * dotProduct (gh y) u := by linarith
          exact le_of_mul_le_mul_right this hpos
        rw [inv_mul_eq_div, le_div_iff₀ hm₀]; linarith
    have hdot_le : dotProduct (gh y) (gh y) ≤ (n : ℝ) * (C_p * (1 + ‖y‖) ^ k) ^ 2 := by
      unfold dotProduct
      calc ∑ i : Fin n, gh y i * gh y i
          ≤ ∑ _i : Fin n, (C_p * (1 + ‖y‖) ^ k) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hpoly y).2 i) 2
        _ = (n : ℝ) * (C_p * (1 + ‖y‖) ^ k) ^ 2 := by simp
    have h1 : G y ≤ Real.sqrt (m₀⁻¹ * (n : ℝ)) * (C_p * (1 + ‖y‖) ^ k) := by
      calc G y ≤ Real.sqrt ((m₀⁻¹ * (n : ℝ)) * (C_p * (1 + ‖y‖) ^ k) ^ 2) :=
            Real.sqrt_le_sqrt (hQ_le.trans (by
              have := mul_le_mul_of_nonneg_left hdot_le (inv_nonneg.mpr hm₀.le); linarith))
        _ = Real.sqrt (m₀⁻¹ * (n : ℝ)) * (C_p * (1 + ‖y‖) ^ k) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hnn_p : 0 ≤ C_p * (1 + ‖y‖) ^ k := by positivity
    linarith
  have hbl := brascamp_lieb_local hm₀ hM₀ hF hgF hHF_cont hHF_herm hHF_bounds hloc hG_cont
    (fun _ => Real.sqrt_nonneg _) (C_p := Real.sqrt (m₀⁻¹ * (n : ℝ)) * C_p + C_p) (k := k)
    (by positivity) (fun y => ⟨(hpoly y).1.trans (by
      have hnn : 0 ≤ Real.sqrt (m₀⁻¹ * (n : ℝ)) * C_p * (1 + ‖y‖) ^ k := by positivity
      linarith), hG_poly y⟩)
  simpa only [hG_sq] using hbl

/-- **`L^q` Hypercontractivity & Exponential Tail Bound (Section 4.2)**:
If `h` has constant local metric gradient bound `HasLocalMetricGrad HF h (fun _ => b)` (`b > 0`)
under the log-concave density `ρ(x) = exp(-F x) / Z`:
1. Dyadic `L^q` bootstrap: for every `k : ℕ`, setting `q = 2 ^ (k + 1)`,
   `(∫ |h - μh|^q e^{-F}) / Z ≤ (q * b)^q`.
2. General `L^q` bound: for every real `q ≥ 2`,
   `(∫ |h - μh|^q e^{-F}) / Z ≤ (2 * q * b)^q`.
3. Exponential tail bound: for every real `p ≥ 1`,
   `∫_{y : 6 p b ≤ |h y - μh|} e^{-F y} ≤ exp(-p) * Z`! -/
theorem lq_hypercontractivity_tail {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → (Fin n → ℝ)}
    {HF : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 ≤ M₀)
    (hF : ∀ x, HasFDerivAt F (dotCLM (gF x)) x)
    (hgF : ∀ x, HasFDerivAt gF (mulVecCLM (HF x)) x)
    (hHF_cont : Continuous HF)
    (hHF_herm : ∀ x, (HF x).IsHermitian)
    (hHF_bounds : ∀ x v : Fin n → ℝ,
      m₀ * dotProduct v v ≤ dotProduct v ((HF x).mulVec v) ∧
      dotProduct v ((HF x).mulVec v) ≤ M₀ * dotProduct v v)
    {h : (Fin n → ℝ) → ℝ} {b : ℝ} (hb : 0 < b)
    (hloc : HasLocalMetricGrad HF h (fun _ => b)) :
    let Z : ℝ := ∫ x : Fin n → ℝ, Real.exp (-F x)
    let μh : ℝ := (∫ x : Fin n → ℝ, h x * Real.exp (-F x)) / Z
    (∀ k : ℕ,
      (∫ x : Fin n → ℝ, |h x - μh| ^ (2 ^ (k + 1)) * Real.exp (-F x)) / Z ≤
        ((2 ^ (k + 1) : ℝ) * b) ^ (2 ^ (k + 1))) ∧
    (∀ q : ℝ, 2 ≤ q →
      (∫ x : Fin n → ℝ, |h x - μh| ^ q * Real.exp (-F x)) / Z ≤ (2 * q * b) ^ q) ∧
    (∀ p : ℝ, 1 ≤ p →
      ∫ x in {x : Fin n → ℝ | 6 * p * b ≤ |h x - μh|}, Real.exp (-F x) ≤ Real.exp (-p) * Z) := by
  intro Z μh
  have hdecay : HasGaussianDecay (fun x => Real.exp (-F x)) :=
    strong_convex_gaussian_decay hm₀ hF hgF hHF_cont hHF_bounds
  have hZ_pos : 0 < Z := hasGaussianDecay_integral_pos hdecay
  have hZ_int : Integrable (fun x : Fin n → ℝ => Real.exp (-F x)) := hasGaussianDecay_integrable hdecay
  have hh_cont : Continuous h := continuous_of_hasLocalMetricGrad hM₀ (fun x v => (hHF_bounds x v).2) hloc
  -- Global linear growth of `|h y|`: `|h y - h 0| ≤ b * √(M₀ * n) * ‖y‖` via `segment_bound_of_local_metric_grad`!
  let Lh : ℝ := b * Real.sqrt (M₀ * (n : ℝ))
  have hLh_nn : 0 ≤ Lh := by positivity
  have hh_lip : ∀ y : Fin n → ℝ, |h y - h 0| ≤ Lh * ‖y‖ := fun y => by
    have hseg := segment_bound_of_local_metric_grad hM₀ (fun x v => (hHF_bounds x v).2) hloc 0 y
      (mul_nonneg hLh_nn (norm_nonneg y)) fun t _ => by
        have hdot : dotProduct y y ≤ (n : ℝ) * ‖y‖ ^ 2 := by
          unfold dotProduct
          calc ∑ i : Fin n, y i * y i
              ≤ ∑ _i : Fin n, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
                rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
            _ = (n : ℝ) * ‖y‖ ^ 2 := by simp
        have hsqrt : Real.sqrt (dotProduct y ((HF (0 + t • y)).mulVec y)) ≤
            Real.sqrt (M₀ * (n : ℝ)) * ‖y‖ := by
          calc Real.sqrt (dotProduct y ((HF (0 + t • y)).mulVec y))
              ≤ Real.sqrt (M₀ * ((n : ℝ) * ‖y‖ ^ 2)) :=
                Real.sqrt_le_sqrt ((hHF_bounds _ y).2.trans (mul_le_mul_of_nonneg_left hdot hM₀))
            _ = Real.sqrt (M₀ * (n : ℝ)) * ‖y‖ := by
                rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg y)]
        dsimp only [Lh]
        have := mul_le_mul_of_nonneg_left hsqrt hb.le; linarith
    simpa only [zero_add] using hseg
  let X : (Fin n → ℝ) → ℝ := fun x => h x - μh
  let CX : ℝ := |h 0| + |μh| + Lh + 1
  have hCX_pos : 0 < CX := by positivity
  have hX_poly : ∀ y : Fin n → ℝ, |X y| ≤ CX * (1 + ‖y‖) ^ 1 := fun y => by
    dsimp only [X, CX]; rw [pow_one]
    have h1 : |h y| ≤ |h 0| + Lh * ‖y‖ := by
      have := abs_sub_abs_le_abs_sub (h y) (h 0); linarith [hh_lip y]
    have h2 : |h y - μh| ≤ |h y| + |μh| := abs_sub _ _
    nlinarith [norm_nonneg y, abs_nonneg (h 0), abs_nonneg μh]
  have hX_cont : Continuous X := hh_cont.sub continuous_const
  have hX_loc : HasLocalMetricGrad HF X (fun _ => b) := fun y ε hε => by
    obtain ⟨δ, hδ, hb_δ⟩ := hloc y ε hε
    exact ⟨δ, hδ, fun z hz => by simpa [X] using hb_δ z hz⟩
  -- Helper: integrability of `|X|^p * exp (-F)` for any `p ≥ 0`!
  have hint_Xp : ∀ p : ℝ, 0 ≤ p → Integrable (fun x : Fin n → ℝ => |X x| ^ p * Real.exp (-F x)) := fun p hp => by
    let kp : ℕ := Nat.ceil p
    have hp_le : p ≤ (kp : ℝ) := Nat.le_ceil p
    refine integrable_poly_mul_gaussian hdecay ((hX_cont.abs.rpow_const fun x => Or.inr hp)).aestronglyMeasurable
      (C_g := (max 1 CX) ^ kp) (k := kp) (by positivity) fun y => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hbase : 1 ≤ max 1 CX * (1 + ‖y‖) := by
      have h1 : (1 : ℝ) ≤ max 1 CX := le_max_left 1 CX
      have h2 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      nlinarith
    calc |X y| ^ p
        ≤ (max 1 CX * (1 + ‖y‖)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((hX_poly y).trans (by
            rw [pow_one]; exact mul_le_mul_of_nonneg_right (le_max_right 1 CX) (by linarith [norm_nonneg y]))) hp
      _ ≤ (max 1 CX * (1 + ‖y‖)) ^ (kp : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hp_le
      _ = (max 1 CX) ^ kp * (1 + ‖y‖) ^ kp := by rw [Real.rpow_natCast, mul_pow]
  -- Helper: Hölder monotonicity `(∫ |X|^r e^{-F} / Z)^{1/r} ≤ (∫ |X|^s e^{-F} / Z)^{1/s}` for `0 < r ≤ s`
  -- (proved in 5 lines from Young's inequality `u^{r/s} * 1^{1 - r/s} ≤ (r/s) u + (1 - r/s)`!!)!
  have hLp_mono : ∀ {r s : ℝ}, 0 < r → r ≤ s →
      ((∫ x : Fin n → ℝ, |X x| ^ r * Real.exp (-F x)) / Z) ^ (s / r) ≤
        (∫ x : Fin n → ℝ, |X x| ^ s * Real.exp (-F x)) / Z := by
    intro r s hr hrs
    have hs : 0 < s := hr.trans_le hrs
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · rw [div_self hr.ne', Real.rpow_one]
    let Mr : ℝ := (∫ x : Fin n → ℝ, |X x| ^ r * Real.exp (-F x)) / Z
    let Ms : ℝ := (∫ x : Fin n → ℝ, |X x| ^ s * Real.exp (-F x)) / Z
    have hMr_nn : 0 ≤ Mr := div_nonneg (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le
    have hMs_nn : 0 ≤ Ms := div_nonneg (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le
    rcases eq_or_lt_of_le hMs_nn with hMs0 | hMs_pos
    · -- If `Ms = 0`, then `|X|^s * e^{-F} = 0` everywhere (continuous & nonneg!), so `Mr = 0`!
      have hX0 : ∀ x, X x = 0 := fun x => by
        by_contra hne
        have hcont_s : Continuous (fun y : Fin n → ℝ => |X y| ^ s * Real.exp (-F y)) :=
          (hX_cont.abs.rpow_const fun _ => Or.inr hs.le).mul
            (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt).neg)
        have hpos_x : 0 < |X x| ^ s * Real.exp (-F x) :=
          mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hne) s) (Real.exp_pos _)
        have hopen : IsOpen {y : Fin n → ℝ | (|X x| ^ s * Real.exp (-F x)) / 2 < |X y| ^ s * Real.exp (-F y)} :=
          isOpen_lt continuous_const hcont_s
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x (by change _ < _; linarith)
        have hball_pos : 0 < (volume (Metric.ball x δ)).toReal :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ).ne' (measure_ball_lt_top.ne)
        have hset_le : ∫ y in Metric.ball x δ, |X y| ^ s * Real.exp (-F y) ≤
            ∫ y : Fin n → ℝ, |X y| ^ s * Real.exp (-F y) :=
          setIntegral_le_integral (hint_Xp s hs.le)
            (Eventually.of_forall fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
        have hlow : ((|X x| ^ s * Real.exp (-F x)) / 2) * (volume (Metric.ball x δ)).toReal ≤
            ∫ y in Metric.ball x δ, |X y| ^ s * Real.exp (-F y) := by
          have hc : ∫ _y in Metric.ball x δ, ((|X x| ^ s * Real.exp (-F x)) / 2) =
              ((|X x| ^ s * Real.exp (-F x)) / 2) * (volume (Metric.ball x δ)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          rw [← hc]
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            (hint_Xp s hs.le).integrableOn measurableSet_ball fun y hy => (hδ_sub hy).le
        have hMs_eq0 : ∫ y : Fin n → ℝ, |X y| ^ s * Real.exp (-F y) = 0 := by
          dsimp only [Ms] at hMs0; exact (div_eq_zero_iff.mp hMs0.symm).resolve_right hZ_pos.ne'
        have hpos_low : 0 < ((|X x| ^ s * Real.exp (-F x)) / 2) * (volume (Metric.ball x δ)).toReal := by positivity
        linarith
      have hMr0 : Mr = 0 := by
        dsimp only [Mr]
        have : (fun x : Fin n → ℝ => |X x| ^ r * Real.exp (-F x)) = fun _ => 0 := by
          ext x; rw [hX0 x, abs_zero, Real.zero_rpow hr.ne', zero_mul]
        rw [this, integral_zero, zero_div]
      change Mr ^ (s / r) ≤ Ms
      rw [hMr0, Real.zero_rpow (div_pos hs hr).ne', ← hMs0]
    · -- Use Young's inequality `a^{r/s} * 1^{1 - r/s} ≤ (r/s) a + (1 - r/s)` with `a = |X|^s / Ms`!
      have hpt : ∀ x : Fin n → ℝ,
          (|X x| ^ r / Ms ^ (r / s)) * Real.exp (-F x) ≤
            ((r / s) * (|X x| ^ s / Ms) + (1 - r / s)) * Real.exp (-F x) := fun x => by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hyoung := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hr.le hs.le)
          (show 0 ≤ 1 - r / s from sub_nonneg.mpr ((div_le_one hs).mpr hrs))
          (div_nonneg (Real.rpow_nonneg (abs_nonneg (X x)) s) hMs_pos.le) zero_le_one (by ring)
        rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) s) hMs_pos.le,
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ r hs.ne'] at hyoung
        exact hyoung
      have hint_L : Integrable (fun x : Fin n → ℝ => (|X x| ^ r / Ms ^ (r / s)) * Real.exp (-F x)) := by
        have hrew : (fun x : Fin n → ℝ => (|X x| ^ r / Ms ^ (r / s)) * Real.exp (-F x)) =
            fun x => (Ms ^ (r / s))⁻¹ * (|X x| ^ r * Real.exp (-F x)) := funext fun x => by ring
        rw [hrew]; exact (hint_Xp r hr.le).const_mul _
      have hint_R : Integrable (fun x : Fin n → ℝ => ((r / s) * (|X x| ^ s / Ms) + (1 - r / s)) * Real.exp (-F x)) := by
        have hrew : (fun x : Fin n → ℝ => ((r / s) * (|X x| ^ s / Ms) + (1 - r / s)) * Real.exp (-F x)) =
            fun x => ((r / s) / Ms) * (|X x| ^ s * Real.exp (-F x)) + (1 - r / s) * Real.exp (-F x) :=
          funext fun x => by ring
        rw [hrew]; exact ((hint_Xp s hs.le).const_mul _).add (hZ_int.const_mul _)
      have hmono := integral_mono hint_L hint_R hpt
      have hL_val : ∫ x : Fin n → ℝ, (|X x| ^ r / Ms ^ (r / s)) * Real.exp (-F x) =
          (Mr / Ms ^ (r / s)) * Z := by
        have hrew : (fun x : Fin n → ℝ => (|X x| ^ r / Ms ^ (r / s)) * Real.exp (-F x)) =
            fun x => (Ms ^ (r / s))⁻¹ * (|X x| ^ r * Real.exp (-F x)) := funext fun x => by ring
        rw [hrew, integral_const_mul]; dsimp only [Mr]; field_simp [hZ_pos.ne']
      have hR_val : ∫ x : Fin n → ℝ, ((r / s) * (|X x| ^ s / Ms) + (1 - r / s)) * Real.exp (-F x) = Z := by
        have hrew : (fun x : Fin n → ℝ => ((r / s) * (|X x| ^ s / Ms) + (1 - r / s)) * Real.exp (-F x)) =
            fun x => ((r / s) / Ms) * (|X x| ^ s * Real.exp (-F x)) + (1 - r / s) * Real.exp (-F x) :=
          funext fun x => by ring
        rw [hrew, integral_add ((hint_Xp s hs.le).const_mul _) (hZ_int.const_mul _),
          integral_const_mul, integral_const_mul]
        have hMs_def : ∫ x : Fin n → ℝ, |X x| ^ s * Real.exp (-F x) = Ms * Z := by
          dsimp only [Ms]; rw [div_mul_cancel₀ _ hZ_pos.ne']
        rw [hMs_def]
        have hne : Ms ≠ 0 := hMs_pos.ne'
        field_simp; ring
      rw [hL_val, hR_val] at hmono
      have hdiv_le : Mr / Ms ^ (r / s) ≤ 1 := by
        have := le_of_mul_le_mul_right (hmono.trans_eq (one_mul Z).symm) hZ_pos; exact this
      have hMr_le : Mr ≤ Ms ^ (r / s) := (div_le_one (Real.rpow_pos_of_pos hMs_pos _)).mp hdiv_le
      have hpow := Real.rpow_le_rpow hMr_nn hMr_le (div_nonneg hs.le hr.le)
      rw [← Real.rpow_mul hMs_pos.le, div_mul_div_cancel₀ hs.ne', div_self hr.ne', Real.rpow_one] at hpow
      exact hpow
  -- Step 1: Dyadic induction `k : ℕ` for `q = 2 ^ (k + 1)`!
  have hdyadic : ∀ k : ℕ,
      (∫ x : Fin n → ℝ, |X x| ^ (2 ^ (k + 1)) * Real.exp (-F x)) / Z ≤
        ((2 ^ (k + 1) : ℝ) * b) ^ (2 ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      -- Base case `q = 2`: direct `brascamp_lieb_local` on `h`!
      have hbl := brascamp_lieb_local hm₀ hM₀ hF hgF hHF_cont hHF_herm hHF_bounds hloc continuous_const
        (fun _ => hb.le) (C_p := |h 0| + Lh + b + 1) (k := 1) (by positivity) fun y => by
          refine ⟨?_, ?_⟩
          · rw [pow_one]
            have h1 : |h y| ≤ |h 0| + Lh * ‖y‖ := by
              have := abs_sub_abs_le_abs_sub (h y) (h 0); linarith [hh_lip y]
            nlinarith [norm_nonneg y, abs_nonneg (h 0), hb]
          · rw [pow_one]; nlinarith [norm_nonneg y, abs_nonneg (h 0), hLh_nn, hb]
      simp only [Nat.zero_add, pow_one, sq_abs]
      have hrhs : ∫ x : Fin n → ℝ, b ^ 2 * Real.exp (-F x) = b ^ 2 * Z := integral_const_mul _ _
      rw [hrhs] at hbl
      have hdiv : (∫ x : Fin n → ℝ, (h x - μh) ^ 2 * Real.exp (-F x)) / Z ≤ b ^ 2 :=
        (div_le_iff₀ hZ_pos).mpr hbl
      have h2b : b ^ 2 ≤ ((2 : ℝ) * b) ^ 2 := by nlinarith
      simpa only [X, sq_abs] using hdiv.trans h2b
    | succ k ih =>
      -- Step `q = 2 ^ (k + 2) = 2 * m` where `m = 2 ^ (k + 1) ≥ 2`!
      let m : ℕ := 2 ^ (k + 1)
      have hm_ge2 : 2 ≤ m := by
        dsimp only [m]
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      have hq_eq : 2 ^ (k + 1 + 1) = 2 * m := by dsimp only [m]; ring
      -- Apply `brascamp_lieb_local` to `ψ(x) = |X x|^m` with `G_ψ(x) = m * b * |X x|^{m - 1}`!
      let ψ : (Fin n → ℝ) → ℝ := fun x => |X x| ^ m
      let Gψ : (Fin n → ℝ) → ℝ := fun x => (m : ℝ) * b * |X x| ^ (m - 1)
      have hloc_ψ : HasLocalMetricGrad HF ψ Gψ := by
        intro y ε hε
        -- Since `t ↦ |t|^m` (`m ≥ 2`) is `C¹` with derivative `|d/dt |t|^m| = m |t|^{m-1}`!
        have hm1 : 1 ≤ m - 1 := by omega
        have hderiv_pow : HasDerivAt (fun t : ℝ => |t| ^ m)
            ((m : ℝ) * (if 0 ≤ X y then 1 else -1) * |X y| ^ (m - 1)) (X y) := by
          by_cases hXy : X y = 0
          · rw [hXy, ite_eq_left le_rfl, mul_one, abs_zero, zero_pow (by omega : m - 1 ≠ 0), mul_zero]
            rw [hasDerivAt_iff_isLittleO_nhds_zero]
            rw [Asymptotics.isLittleO_iff]
            intro c hc
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with t ht
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
            rw [zero_add, abs_zero, zero_pow (by omega : m ≠ 0), sub_zero, smul_zero,
              sub_zero, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) m), Real.norm_eq_abs]
            have hm_split : |t| ^ m = |t| ^ (m - 1) * |t| := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
            rw [hm_split]
            have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
            have htc : |t| < c := ht.trans_le (min_le_right _ _)
            have hpow_le : |t| ^ (m - 1) ≤ |t| := by
              have h1 : |t| ^ (m - 1) ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t) ht1.le hm1
              simpa using h1
            exact mul_le_mul_of_nonneg_right (hpow_le.trans htc.le) (abs_nonneg t)
          · rcases lt_or_gt_of_ne hXy with hneg | hpos
            · rw [ite_eq_right (not_le_of_gt hneg)]
              have hev : (fun t : ℝ => |t| ^ m) =ᶠ[nhds (X y)] fun t => (-t) ^ m :=
                Filter.eventually_of_mem (Iio_mem_nhds hneg) fun t ht => by dsimp only; rw [abs_of_neg ht]
              have hd : HasDerivAt (fun t : ℝ => (-t) ^ m) ((m : ℝ) * (-X y) ^ (m - 1) * (-1)) (X y) :=
                ((hasDerivAt_id' (X y)).neg.fun_pow m).congr_deriv (by simp only [Pi.neg_apply])
              rw [abs_of_neg hneg]
              exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
            · rw [ite_eq_left hpos.le]
              have hev : (fun t : ℝ => |t| ^ m) =ᶠ[nhds (X y)] fun t => t ^ m :=
                Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht => by dsimp only; rw [abs_of_pos ht]
              have hd : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * (X y) ^ (m - 1)) (X y) :=
                ((hasDerivAt_id' (X y)).fun_pow m).congr_deriv (by ring)
              rw [abs_of_pos hpos]
              exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
        -- Use `hderiv_pow` + `hX_loc`!
        let ε₁ : ℝ := ε / (2 * (b + 1))
        have hε₁_pos : 0 < ε₁ := by positivity
        have hlo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv_pow) hε₁_pos
        rw [Metric.eventually_nhds_iff] at hlo
        obtain ⟨r₁, hr₁, hr₁_b⟩ := hlo
        obtain ⟨δ₁, hδ₁, hδ₁_c⟩ := Metric.continuousAt_iff.mp (hX_cont.continuousAt (x := y)) r₁ hr₁
        let ε₂ : ℝ := ε / (2 * ((m : ℝ) * |X y| ^ (m - 1) + ε₁ + 1))
        have hε₂_pos : 0 < ε₂ := by positivity
        obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := hX_loc y ε₂ hε₂_pos
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
        have hz1 : dist (X z) (X y) < r₁ := hδ₁_c (by rw [dist_eq_norm]; exact hz.trans_le (min_le_left _ _))
        have hpow_est := hr₁_b hz1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hpow_est
        have habs_d : |(m : ℝ) * (if 0 ≤ X y then 1 else -1) * |X y| ^ (m - 1)| = (m : ℝ) * |X y| ^ (m - 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
            abs_of_nonneg (pow_nonneg (abs_nonneg (X y)) (m - 1))]
          split_ifs <;> norm_num
        have hψ_sub : |ψ z - ψ y| ≤ ((m : ℝ) * |X y| ^ (m - 1) + ε₁) * |X z - X y| := by
          have htri := abs_add_le (|X z| ^ m - |X y| ^ m -
            (X z - X y) * ((m : ℝ) * (if 0 ≤ X y then 1 else -1) * |X y| ^ (m - 1)))
            ((X z - X y) * ((m : ℝ) * (if 0 ≤ X y then 1 else -1) * |X y| ^ (m - 1)))
          rw [sub_add_cancel, abs_mul, habs_d] at htri
          dsimp only [ψ]; linarith
        have hXz := hδ₂_b z (hz.trans_le (min_le_right _ _))
        have hprod_le : ((m : ℝ) * |X y| ^ (m - 1) + ε₁) * (b + ε₂) ≤ Gψ y + ε := by
          dsimp only [Gψ]
          have h1 : ε₁ * b ≤ ε / 2 := by
            dsimp only [ε₁]
            have : ε / (2 * (b + 1)) * b = (ε / 2) * (b / (b + 1)) := by field_simp
            rw [this]
            have : b / (b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            nlinarith
          have h2 : ((m : ℝ) * |X y| ^ (m - 1) + ε₁) * ε₂ ≤ ε / 2 := by
            dsimp only [ε₂]
            have hA_nn : 0 ≤ (m : ℝ) * |X y| ^ (m - 1) + ε₁ := by positivity
            have : ((m : ℝ) * |X y| ^ (m - 1) + ε₁) * (ε / (2 * ((m : ℝ) * |X y| ^ (m - 1) + ε₁ + 1))) =
                (ε / 2) * (((m : ℝ) * |X y| ^ (m - 1) + ε₁) / ((m : ℝ) * |X y| ^ (m - 1) + ε₁ + 1)) := by field_simp
            rw [this]
            have : ((m : ℝ) * |X y| ^ (m - 1) + ε₁) / ((m : ℝ) * |X y| ^ (m - 1) + ε₁ + 1) ≤ 1 :=
              (div_le_one (by linarith)).mpr (by linarith)
            nlinarith
          linarith
        calc |ψ z - ψ y|
            ≤ ((m : ℝ) * |X y| ^ (m - 1) + ε₁) * ((b + ε₂) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y)))) :=
              hψ_sub.trans (mul_le_mul_of_nonneg_left hXz (by positivity))
          _ = (((m : ℝ) * |X y| ^ (m - 1) + ε₁) * (b + ε₂)) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) := by ring
          _ ≤ (Gψ y + ε) * Real.sqrt (dotProduct (z - y) ((HF y).mulVec (z - y))) :=
              mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)
      have hbl := brascamp_lieb_local hm₀ hM₀ hF hgF hHF_cont hHF_herm hHF_bounds hloc_ψ
        (continuous_const.mul (hX_cont.abs.pow (m - 1))) (fun _ => by dsimp only [Gψ]; positivity)
        (C_p := max ((max 1 CX) ^ m) ((m : ℝ) * b * (max 1 CX) ^ (m - 1))) (k := m)
        (by positivity) fun y => by
          have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
          refine ⟨?_, ?_⟩
          · dsimp only [ψ]
            rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
            calc |X y| ^ m ≤ (max 1 CX * (1 + ‖y‖)) ^ m :=
                  pow_le_pow_left₀ (abs_nonneg _) ((hX_poly y).trans (by
                    rw [pow_one]; exact mul_le_mul_of_nonneg_right (le_max_right 1 CX) (by linarith))) m
              _ = (max 1 CX) ^ m * (1 + ‖y‖) ^ m := mul_pow _ _ _
              _ ≤ max ((max 1 CX) ^ m) ((m : ℝ) * b * (max 1 CX) ^ (m - 1)) * (1 + ‖y‖) ^ m :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · dsimp only [Gψ]
            have hpow_le : (1 + ‖y‖) ^ (m - 1) ≤ (1 + ‖y‖) ^ m := pow_le_pow_right₀ h1y (Nat.sub_le m 1)
            calc (m : ℝ) * b * |X y| ^ (m - 1)
                ≤ (m : ℝ) * b * (max 1 CX * (1 + ‖y‖)) ^ (m - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((hX_poly y).trans (by
                    rw [pow_one]; exact mul_le_mul_of_nonneg_right (le_max_right 1 CX) (by linarith))) _) (by positivity)
              _ = (m : ℝ) * b * (max 1 CX) ^ (m - 1) * (1 + ‖y‖) ^ (m - 1) := by rw [mul_pow]; ring
              _ ≤ max ((max 1 CX) ^ m) ((m : ℝ) * b * (max 1 CX) ^ (m - 1)) * (1 + ‖y‖) ^ m :=
                  mul_le_mul (le_max_right _ _) hpow_le (by positivity) (by positivity)
      -- Rewrite `∫ (ψ - μψ)^2 e^{-F} = ∫ |X|^{2m} e^{-F} - μψ^2 * Z` and divide by `Z`!
      let M2m : ℝ := (∫ x : Fin n → ℝ, |X x| ^ (2 * m) * Real.exp (-F x)) / Z
      let Mm : ℝ := (∫ x : Fin n → ℝ, |X x| ^ m * Real.exp (-F x)) / Z
      let M2m2 : ℝ := (∫ x : Fin n → ℝ, |X x| ^ (2 * m - 2) * Real.exp (-F x)) / Z
      have hvar_id : (∫ x : Fin n → ℝ, (ψ x - Mm) ^ 2 * Real.exp (-F x)) / Z = M2m - Mm ^ 2 := by
        have hψ_sq : ∀ x, (ψ x) ^ 2 = |X x| ^ (2 * m) := fun x => by
          dsimp only [ψ]; rw [← pow_mul, mul_comm m 2]
        have hrew : (fun x : Fin n → ℝ => (ψ x - Mm) ^ 2 * Real.exp (-F x)) =
            fun x => |X x| ^ (2 * m) * Real.exp (-F x) - 2 * Mm * (|X x| ^ m * Real.exp (-F x)) +
              Mm ^ 2 * Real.exp (-F x) := funext fun x => by rw [sub_sq, hψ_sq x]; dsimp only [ψ]; ring
        have hint2m : Integrable (fun x : Fin n → ℝ => |X x| ^ (2 * m) * Real.exp (-F x)) := by
          simpa only [Real.rpow_natCast] using hint_Xp (2 * m : ℕ) (Nat.cast_nonneg _)
        have hintm : Integrable (fun x : Fin n → ℝ => |X x| ^ m * Real.exp (-F x)) := by
          simpa only [Real.rpow_natCast] using hint_Xp (m : ℕ) (Nat.cast_nonneg _)
        have hint_sub : Integrable (fun x : Fin n → ℝ =>
            |X x| ^ (2 * m) * Real.exp (-F x) - 2 * Mm * (|X x| ^ m * Real.exp (-F x))) :=
          hint2m.sub (hintm.const_mul (2 * Mm))
        rw [hrew, integral_add hint_sub (hZ_int.const_mul (Mm ^ 2)),
          integral_sub hint2m (hintm.const_mul (2 * Mm)), integral_const_mul, integral_const_mul]
        have hMm_eq : ∫ x : Fin n → ℝ, |X x| ^ m * Real.exp (-F x) = Mm * Z := by
          dsimp only [Mm]; rw [div_mul_cancel₀ _ hZ_pos.ne']
        rw [hMm_eq]; dsimp only [M2m]
        have hne : Z ≠ 0 := hZ_pos.ne'
        field_simp; ring
      have hrhs_id : (∫ x : Fin n → ℝ, (Gψ x) ^ 2 * Real.exp (-F x)) / Z = (m : ℝ) ^ 2 * b ^ 2 * M2m2 := by
        have hrew : (fun x : Fin n → ℝ => (Gψ x) ^ 2 * Real.exp (-F x)) =
            fun x => ((m : ℝ) ^ 2 * b ^ 2) * (|X x| ^ (2 * m - 2) * Real.exp (-F x)) := funext fun x => by
          dsimp only [Gψ]
          have hpow : (|X x| ^ (m - 1)) ^ 2 = |X x| ^ (2 * m - 2) := by
            rw [← pow_mul]; congr 1; omega
          rw [mul_pow, mul_pow, hpow]; ring
        rw [hrew, integral_const_mul]; dsimp only [M2m2]; ring
      have hbl_div : M2m - Mm ^ 2 ≤ (m : ℝ) ^ 2 * b ^ 2 * M2m2 := by
        rw [← hvar_id, ← hrhs_id]
        exact div_le_div_of_nonneg_right hbl hZ_pos.le
      -- Apply Hölder (`hLp_mono` with `r = 2m - 2`, `s = 2m`): `M2m2 ≤ M2m^{(2m-2)/(2m)}`!
      have hM2m_nn : 0 ≤ M2m := div_nonneg (integral_nonneg fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le
      have hM2m2_nn : 0 ≤ M2m2 := div_nonneg (integral_nonneg fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le
      have hM2m2_le : M2m2 ≤ M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) := by
        have hr_pos : (0 : ℝ) < ((2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - 2)
        have hrs : ((2 * m - 2 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * m - 2 ≤ 2 * m)
        have hmon := hLp_mono hr_pos hrs
        simp only [Real.rpow_natCast] at hmon
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM2m2_nn _) hmon
          (div_nonneg hr_pos.le (hr_pos.trans_le hrs).le)
        have hmul1 : (((2 * m : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)) * (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) = 1 := by
          have h1 : (((2 * m : ℕ) : ℝ)) ≠ 0 := (hr_pos.trans_le hrs).ne'
          have h2 : (((2 * m - 2 : ℕ) : ℝ)) ≠ 0 := hr_pos.ne'
          field_simp
        rw [← Real.rpow_mul hM2m2_nn, hmul1, Real.rpow_one] at hpow
        exact hpow
      -- Case split: either `M2m ≤ 2 * Mm^2` or `M2m ≤ 2 * m^2 * b^2 * M2m^{(2m-2)/(2m)}`!
      rw [hq_eq]
      have hgoal_eq : ((2 ^ (k + 1 + 1) : ℝ) * b) ^ (2 * m) = ((2 * (m : ℝ)) * b) ^ (2 * m) := by
        congr 2; dsimp only [m]; push_cast; ring
      rw [hgoal_eq]
      by_cases hcase : M2m ≤ 2 * Mm ^ 2
      · have hMm_nn : 0 ≤ Mm := div_nonneg (integral_nonneg fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le
        have hih' : Mm ≤ ((m : ℝ) * b) ^ m := by
          dsimp only [Mm, m]; simpa [Nat.cast_pow, Nat.cast_ofNat] using ih
        have hMm2 : Mm ^ 2 ≤ ((m : ℝ) * b) ^ (2 * m) := by
          calc Mm ^ 2 ≤ (((m : ℝ) * b) ^ m) ^ 2 := pow_le_pow_left₀ hMm_nn hih' 2
            _ = ((m : ℝ) * b) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc M2m ≤ 2 * ((m : ℝ) * b) ^ (2 * m) := hcase.trans (mul_le_mul_of_nonneg_left hMm2 (by norm_num))
          _ ≤ (2 : ℝ) ^ (2 * m) * ((m : ℝ) * b) ^ (2 * m) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = ((2 * (m : ℝ)) * b) ^ (2 * m) := by rw [← mul_pow]; congr 1; ring
      · push Not at hcase
        have hhalf : M2m / 2 ≤ (m : ℝ) ^ 2 * b ^ 2 * M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) := by
          have h1 : (m : ℝ) ^ 2 * b ^ 2 * M2m2 ≤
              (m : ℝ) ^ 2 * b ^ 2 * M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hM2m2_le (by positivity)
          linarith
        have hM2m_pos : 0 < M2m := lt_of_le_of_lt (mul_nonneg (by norm_num) (sq_nonneg Mm)) hcase
        -- Divide by `M2m^{(2m-2)/(2m)} > 0` to get `M2m^{1/m} ≤ 2 m^2 b^2`, then raise to power `m`!
        have hexp_sub : (1 : ℝ) - ((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (1 : ℝ) / (m : ℝ) := by
          have hsub : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          rw [hsub]; push_cast; field_simp; ring
        have hdiv : M2m ^ ((1 : ℝ) / (m : ℝ)) ≤ 2 * (m : ℝ) ^ 2 * b ^ 2 := by
          have h1 : M2m ^ ((1 : ℝ) / (m : ℝ)) * M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) = M2m := by
            rw [← Real.rpow_add hM2m_pos, ← hexp_sub, sub_add_cancel, Real.rpow_one]
          have h2 : M2m ^ ((1 : ℝ) / (m : ℝ)) * M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ≤
              (2 * (m : ℝ) ^ 2 * b ^ 2) * M2m ^ (((2 * m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) := by linarith
          exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hM2m_pos _)
        have hpow_m := pow_le_pow_left₀ (Real.rpow_nonneg hM2m_nn _) hdiv m
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM2m_nn,
          one_div_mul_cancel (by exact_mod_cast (by omega : m ≠ 0)), Real.rpow_one] at hpow_m
        have hcmp : (2 * (m : ℝ) ^ 2 * b ^ 2) ^ m ≤ ((2 * (m : ℝ)) * b) ^ (2 * m) := by
          have hr : ((2 * (m : ℝ)) * b) ^ (2 * m) = (4 * (m : ℝ) ^ 2 * b ^ 2) ^ m := by
            rw [pow_mul]; congr 1; ring
          rw [hr]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg ((m : ℝ) * b)]) m
        exact hpow_m.trans hcmp
  -- Step 2: General real `q ≥ 2` by picking `k` with `2^k < q ≤ 2^{k+1}` and `hLp_mono`!
  have hgen_q : ∀ q : ℝ, 2 ≤ q →
      (∫ x : Fin n → ℝ, |X x| ^ q * Real.exp (-F x)) / Z ≤ (2 * q * b) ^ q := by
    intro q hq
    -- Pick `k : ℕ` with `q ≤ 2^(k + 1) < 2 * q` (namely `k = Nat.clog 2 (Nat.ceil q) - 1`)!
    let N : ℕ := Nat.ceil q
    have hN_ge2 : 2 ≤ N := by exact_mod_cast hq.trans (Nat.le_ceil q)
    let D : ℕ := Nat.clog 2 N
    have hD_ge1 : 1 ≤ D := by
      by_contra h0; push Not at h0
      have hD0 : D = 0 := by omega
      have hle : N ≤ 2 ^ 0 := hD0 ▸ Nat.le_pow_clog (by norm_num : 1 < 2) N
      omega
    let k : ℕ := D - 1
    have hk1 : k + 1 = D := Nat.sub_add_cancel hD_ge1
    have hq_le_2D : q ≤ (2 ^ (k + 1) : ℝ) := by
      rw [hk1]
      exact (Nat.le_ceil q).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N)
    have h2D_le_2q : (2 ^ (k + 1) : ℝ) ≤ 2 * q := by
      have hlt : 2 ^ k < N := by
        have hlt_D : k < D := by omega
        by_contra hge; push Not at hge
        have : D ≤ k := Nat.clog_le_iff_le_pow (by norm_num) |>.mpr hge
        omega
      have h2k_lt_q : (2 ^ k : ℝ) < q := by
        by_contra hge; push Not at hge
        have hN_le : N ≤ 2 ^ k := Nat.ceil_le.mpr (by simpa [Nat.cast_pow, Nat.cast_ofNat] using hge)
        omega
      have : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ]; ring
      linarith
    have hmon := hLp_mono (r := q) (s := (2 ^ (k + 1) : ℝ)) (by linarith) hq_le_2D
    have hdy := hdyadic k
    have hdy_rpow : (∫ x : Fin n → ℝ, |X x| ^ (2 ^ (k + 1) : ℝ) * Real.exp (-F x)) / Z ≤
        ((2 ^ (k + 1) : ℝ) * b) ^ (2 ^ (k + 1) : ℝ) := by
      have hrew : (2 ^ (k + 1) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; rfl
      have hint_eq : (∫ x : Fin n → ℝ, |X x| ^ (2 ^ (k + 1) : ℝ) * Real.exp (-F x)) =
          ∫ x : Fin n → ℝ, |X x| ^ (2 ^ (k + 1) : ℕ) * Real.exp (-F x) :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hrew, Real.rpow_natCast])
      rw [hint_eq, hrew, Real.rpow_natCast]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdy
    have hcomb := hmon.trans hdy_rpow
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg
      (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le) _)
      hcomb (div_nonneg (by linarith : 0 ≤ q) (by positivity : 0 ≤ (2 ^ (k + 1) : ℝ)))
    have hmul1 : ((2 ^ (k + 1) : ℝ) / q) * (q / (2 ^ (k + 1) : ℝ)) = 1 := by
      have h1 : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
      have h2 : q ≠ 0 := by linarith
      field_simp
    rw [← Real.rpow_mul (div_nonneg (integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) hZ_pos.le),
      hmul1, Real.rpow_one, ← Real.rpow_mul (by positivity), mul_div_cancel₀ q (by positivity)] at hpow
    exact hpow.trans (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right h2D_le_2q hb.le) (by linarith))
  -- Step 3: Exponential tail `∫_{6 p b ≤ |X|} e^{-F} ≤ exp(-p) * Z` for ALL `p ≥ 1`!
  refine ⟨hdyadic, hgen_q, fun p hp => ?_⟩
  have he_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  let S : Set (Fin n → ℝ) := {x | 6 * p * b ≤ |X x|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hX_cont.abs.measurable
  by_cases hp2 : 2 ≤ p
  · -- Markov at exponent `p ≥ 2` using `hgen_q p hp2`: `(2 p b / (6 p b))^p = (1/3)^p ≤ e^{-p}`!
    have hmarkov : (6 * p * b) ^ p * (∫ x in S, Real.exp (-F x)) ≤
        ∫ x : Fin n → ℝ, |X x| ^ p * Real.exp (-F x) := by
      calc (6 * p * b) ^ p * (∫ x in S, Real.exp (-F x))
          = ∫ x in S, (6 * p * b) ^ p * Real.exp (-F x) := (integral_const_mul _ _).symm
        _ ≤ ∫ x in S, |X x| ^ p * Real.exp (-F x) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn (hint_Xp p (by linarith)).integrableOn hS_meas
              fun x hx => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hx (by linarith)) (Real.exp_pos _).le
        _ ≤ ∫ x : Fin n → ℝ, |X x| ^ p * Real.exp (-F x) :=
            setIntegral_le_integral (hint_Xp p (by linarith))
              (Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)
    have hqp := (div_le_iff₀ hZ_pos).mp (hgen_q p hp2)
    have hle1 : (6 * p * b) ^ p * (∫ x in S, Real.exp (-F x)) ≤ (2 * p * b) ^ p * Z := hmarkov.trans hqp
    have hdiv : ∫ x in S, Real.exp (-F x) ≤ ((2 * p * b) / (6 * p * b)) ^ p * Z := by
      rw [Real.div_rpow (by positivity) (by positivity), div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) p), mul_comm]
      exact hle1
    have hthird : (2 * p * b) / (6 * p * b) = 1 / 3 := by
      have hpne : p ≠ 0 := by linarith
      have hbne : b ≠ 0 := hb.ne'
      field_simp; ring
    rw [hthird] at hdiv
    have h13_le : (1 / 3 : ℝ) ^ p ≤ Real.exp (-p) := by
      rw [Real.exp_neg, ← Real.exp_one_rpow p, ← Real.inv_rpow (Real.exp_pos 1).le]
      refine Real.rpow_le_rpow (by norm_num) ?_ (by linarith)
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he_lt3.le
    exact hdiv.trans (mul_le_mul_of_nonneg_right h13_le hZ_pos.le)
  · -- Markov at exponent `2` for `1 ≤ p < 2` using `hdyadic 0`: `(2 b / (6 p b))^2 ≤ 1/9 ≤ e^{-2} ≤ e^{-p}`!
    push Not at hp2
    have hint2 : Integrable (fun x : Fin n → ℝ => |X x| ^ 2 * Real.exp (-F x)) := by
      simpa only [Real.rpow_two] using hint_Xp 2 (by norm_num)
    have hmarkov : (6 * p * b) ^ 2 * (∫ x in S, Real.exp (-F x)) ≤
        ∫ x : Fin n → ℝ, |X x| ^ 2 * Real.exp (-F x) := by
      calc (6 * p * b) ^ 2 * (∫ x in S, Real.exp (-F x))
          = ∫ x in S, (6 * p * b) ^ 2 * Real.exp (-F x) := (integral_const_mul _ _).symm
        _ ≤ ∫ x in S, |X x| ^ 2 * Real.exp (-F x) :=
            setIntegral_mono_on (hZ_int.const_mul _).integrableOn hint2.integrableOn hS_meas
              fun x hx => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2) (Real.exp_pos _).le
        _ ≤ ∫ x : Fin n → ℝ, |X x| ^ 2 * Real.exp (-F x) :=
            setIntegral_le_integral hint2
              (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have hq2 := (div_le_iff₀ hZ_pos).mp (hdyadic 0)
    simp only [Nat.zero_add, pow_one] at hq2
    have hle1 : (6 * p * b) ^ 2 * (∫ x in S, Real.exp (-F x)) ≤ ((2 : ℝ) * b) ^ 2 * Z := hmarkov.trans hq2
    have hdiv : ∫ x in S, Real.exp (-F x) ≤ (1 / 9 : ℝ) * Z := by
      have hpos6 : 0 < (6 * p * b) ^ 2 := by positivity
      have h1 : (2 * b) ^ 2 / (6 * p * b) ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ hpos6 (by norm_num)]
        have hp2' : 1 ≤ p ^ 2 := by nlinarith
        nlinarith [sq_nonneg b]
      have h2 : ∫ x in S, Real.exp (-F x) ≤ ((2 * b) ^ 2 / (6 * p * b) ^ 2) * Z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos6, mul_comm]; exact hle1
      exact h2.trans (mul_le_mul_of_nonneg_right h1 hZ_pos.le)
    have h9_le : (1 / 9 : ℝ) ≤ Real.exp (-p) := by
      have h1 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (Real.exp_pos 2) ?_
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    exact hdiv.trans (mul_le_mul_of_nonneg_right h9_le hZ_pos.le)

end SharpSteinitz
