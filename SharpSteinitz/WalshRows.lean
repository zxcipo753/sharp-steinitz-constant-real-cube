module

public import SharpSteinitz.SpecDefs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Triangular sign rows

We double a basis of sign rows by taking sums and differences. An equation for
a difference coordinate can use a row on just one half and the preceding
basis row on the other. The two choices of half give the doubling estimate
below. The coordinates need not be presented in any particular numerical order.
-/

namespace SharpSteinitz.Walsh
open Sum
variable {X : Type} [Fintype X]
abbrev Vec (X : Type) := X → ℚ
def Sign (r : Vec X) := ∀ i, |r i| = 1
def dot (r z : Vec X) := ∑ i, r i * z i

lemma dot_neg (r z : Vec X) : dot (-r) z = -dot r z := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_add (r z y : Vec X) : dot r (z+y) = dot r z + dot r y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub (r z y : Vec X) : dot r (z-y) = dot r z - dot r y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_scale (r z : Vec X) (a : ℚ) : dot r (a • z) = a * dot r z := by
  simp [dot, Finset.mul_sum, mul_left_comm]

def pair (r s : Vec X) : Vec (X ⊕ X) := Sum.elim r s
def fst (z : Vec (X ⊕ X)) : Vec X := fun i => z (inl i)
def snd (z : Vec (X ⊕ X)) : Vec X := fun i => z (inr i)
def lo (z : Vec (X ⊕ X)) := fst z + snd z
def hi (z : Vec (X ⊕ X)) := fst z - snd z

lemma dot_pair (r s : Vec X) (z : Vec (X ⊕ X)) :
    dot (pair r s) z = dot r (fst z) + dot s (snd z) := by
  simp [dot, pair, fst, snd, Fintype.sum_sum_type]

omit [Fintype X] in
lemma Sign.neg {r : Vec X} (h : Sign r) : Sign (-r) := by
  intro i; simpa using h i

omit [Fintype X] in
lemma Sign.pairing {r s : Vec X} (hr : Sign r) (hs : Sign s) : Sign (pair r s) := by
  rintro (i|i)
  · exact hr i
  · exact hs i

structure Frame (X : Type) [Fintype X] where
  w : X → Vec X
  sign : ∀ i, Sign (w i)
  onto : ∀ y : Vec X, ∃ z, ∀ i, dot (w i) z = y i
  sep : ∀ z y, (∀ i, dot (w i) z = dot (w i) y) → z = y

variable (U V : Frame X)

def rows : (X ⊕ X) → Vec (X ⊕ X)
  | inl i => pair (U.w i) (U.w i)
  | inr i => pair (V.w i) (-V.w i)

lemma rows_lo (i : X) (z : Vec (X ⊕ X)) :
    dot (rows U V (inl i)) z = dot (U.w i) (lo z) := by
  rw [rows, dot_pair, lo, dot_add]

lemma rows_hi (i : X) (z : Vec (X ⊕ X)) :
    dot (rows U V (inr i)) z = dot (V.w i) (hi z) := by
  rw [rows, dot_pair, hi, dot_sub, dot_neg, sub_eq_add_neg]

def dbl : Frame (X ⊕ X) where
  w := rows U V
  sign := by
    rintro (i|i)
    · exact (U.sign i).pairing (U.sign i)
    · exact (V.sign i).pairing (V.sign i).neg
  onto := by
    intro y
    obtain ⟨a,ha⟩ := U.onto (fst y)
    obtain ⟨b,hb⟩ := V.onto (snd y)
    let z := pair (fun i => (a i + b i)/2) (fun i => (a i - b i)/2)
    have h₁ : lo z = a := by ext i; simp [lo, fst, snd, z, pair]; ring
    have h₂ : hi z = b := by ext i; simp [hi, fst, snd, z, pair]; ring
    refine ⟨z, ?_⟩
    rintro (i|i)
    · rw [rows_lo, h₁]; exact ha i
    · rw [rows_hi, h₂]; exact hb i
  sep := by
    intro z y h
    have a := U.sep (lo z) (lo y) fun i => by rw [← rows_lo U V, ← rows_lo U V, h]
    have b := V.sep (hi z) (hi y) fun i => by rw [← rows_hi U V, ← rows_hi U V, h]
    funext i
    rcases i with i|i <;> have c := congrFun a i <;> have d := congrFun b i <;>
      simp only [lo, hi, fst, snd, Pi.add_apply, Pi.sub_apply] at c d <;> linarith

@[simp] lemma dbl_lo (i : X) (z : Vec (X ⊕ X)) :
    dot ((dbl U V).w (inl i)) z = dot (U.w i) (lo z) := rows_lo U V i z
@[simp] lemma dbl_hi (i : X) (z : Vec (X ⊕ X)) :
    dot ((dbl U V).w (inr i)) z = dot (V.w i) (hi z) := rows_hi U V i z

def Agree (S : Set X) (z y : Vec X) := ∀ i ∈ S, dot (U.w i) z = dot (U.w i) y

/-- Once the coordinates in S are fixed, this row has slope ±1/g in coordinate j. -/
def Pivot (S : Set X) (j : X) (g : ℚ) (r : Vec X) :=
  Sign r ∧ ∃ a : ℚ, |a| = 1 ∧ ∀ z y, Agree U S z y →
    g * (dot r z - dot r y) = a * (dot (U.w j) z - dot (U.w j) y)

variable {U V} {S T : Set X} {p j : X} {g : ℚ} {r : Vec X}

lemma Pivot.neg (h : Pivot U S j g r) : Pivot U S j g (-r) := by
  obtain ⟨hs,a,ha,he⟩ := h
  refine ⟨hs.neg,-a, by simpa, fun z y hzy => ?_⟩
  rw [dot_neg, dot_neg]; linarith [he z y hzy]

lemma Pivot.orient (h : Pivot U S j g r) (z : Vec X) (b : ℚ) :
    ∃ s, Pivot U S j g s ∧ |dot s z + b| = |dot r z| + |b| := by
  rcases le_total 0 (dot r z) with e|e <;> rcases le_total 0 b with f|f
  · exact ⟨r,h, by rw [abs_of_nonneg (add_nonneg e f),abs_of_nonneg e,abs_of_nonneg f]⟩
  · refine ⟨-r,h.neg,?_⟩
    rw [dot_neg, abs_of_nonpos (by linarith : -dot r z + b ≤ 0), abs_of_nonneg e, abs_of_nonpos f]
    ring
  · refine ⟨-r,h.neg,?_⟩
    rw [dot_neg, abs_of_nonneg (by linarith : 0 ≤ -dot r z + b), abs_of_nonpos e, abs_of_nonneg f]
  · refine ⟨r,h,?_⟩
    rw [abs_of_nonpos (add_nonpos e f), abs_of_nonpos e, abs_of_nonpos f]; ring

def Step (U : Frame X) (S : Set X) (p j : X) (g : ℚ) :=
  p ∈ S ∧ j ∉ S ∧ 1 ≤ g ∧ ∀ z, ∃ r, Pivot U S j g r ∧
    (g-1) * |dot (U.w p) z| ≤ g * |dot r z|

lemma trivialStep (U : Frame X) (hp : p ∈ S) (hj : j ∉ S) : Step U S p j 1 :=
  ⟨hp,hj,le_rfl,fun z => ⟨U.w j, ⟨U.sign j, 1, abs_one, fun _ _ _ => rfl⟩, by simp⟩⟩

def low (S : Set X) : Set (X ⊕ X) := inl '' S
def high (S : Set X) : Set (X ⊕ X) := Set.range inl ∪ (inr '' S)

omit [Fintype X] in
@[simp] lemma low_i (S : Set X) (i : X) : inl i ∈ low S ↔ i ∈ S := by simp [low]
omit [Fintype X] in
@[simp] lemma high_i (S : Set X) (i : X) : inr i ∈ high S ↔ i ∈ S := by simp [high]
omit [Fintype X] in
@[simp] lemma high_l (S : Set X) (i : X) : inl i ∈ high S := Or.inl ⟨i,rfl⟩

lemma Step.lowLift (V : Frame X) (h : Step U S p j g) :
    Step (dbl U V) (low S) (inl p) (inl j) g := by
  obtain ⟨hp,hj,hg,H⟩ := h
  refine ⟨by simpa,by simpa,hg,fun z => ?_⟩
  obtain ⟨s,⟨hs,a,ha,e⟩,b⟩ := H (lo z)
  refine ⟨pair s s,⟨hs.pairing hs,a,ha,fun x y hxy => ?_⟩,?_⟩
  · have eq : Agree U S (lo x) (lo y) := fun i hi => by
      simpa using hxy (inl i) (by simpa)
    simpa only [dbl_lo, lo, dot_add, dot_pair] using e _ _ eq
  · simpa only [dbl_lo, lo, dot_add, dot_pair] using b

lemma high_agree {x y : Vec (X ⊕ X)} (e : Agree (dbl U V) (high S) x y) :
    lo x = lo y ∧ Agree V S (hi x) (hi y) := by
  refine ⟨U.sep _ _ (fun i => ?_), fun i hi' => ?_⟩
  · simpa using e (inl i) (high_l S i)
  · simpa using e (inr i) (by simpa)

lemma high_halves {x y : Vec (X ⊕ X)} (e : Agree (dbl U V) (high S) x y) :
    Agree V S (fst x) (fst y) ∧ Agree V S (snd x) (snd y) := by
  obtain ⟨e₁,e₂⟩ := high_agree e
  constructor <;> intro i hi' <;>
    have a := congrArg (dot (V.w i)) e₁ <;> have b := e₂ i hi' <;>
    simp only [lo,hi,dot_add,dot_sub] at a b <;> linarith

lemma Pivot.left (U : Frame X) (hp : p ∈ S) (h : Pivot V S j g r) :
    Pivot (dbl U V) (high S) (inr j) (2*g) (pair r (V.w p)) := by
  obtain ⟨hs,a,ha,H⟩ := h
  refine ⟨hs.pairing (V.sign p),a,ha,fun z y e => ?_⟩
  obtain ⟨e₁,e₂⟩ := high_halves e
  have h₁ := H _ _ e₁
  have h₂ := congrArg (dot (V.w j)) (high_agree e).1
  simp only [lo,dot_add] at h₂
  rw [dot_pair, dot_pair, e₂ p hp, dbl_hi, dbl_hi, hi, hi, dot_sub, dot_sub]
  linear_combination 2 * h₁ + a * h₂

lemma Pivot.right (U : Frame X) (hp : p ∈ S) (h : Pivot V S j g r) :
    Pivot (dbl U V) (high S) (inr j) (2*g) (pair (V.w p) r) := by
  obtain ⟨hs,a,ha,H⟩ := h
  refine ⟨(V.sign p).pairing hs,-a,by simpa,fun z y e => ?_⟩
  obtain ⟨e₁,e₂⟩ := high_halves e
  have h₁ := H _ _ e₂
  have h₂ := congrArg (dot (V.w j)) (high_agree e).1
  simp only [lo,dot_add] at h₂
  rw [dot_pair, dot_pair, e₁ p hp, dbl_hi, dbl_hi, hi, hi, dot_sub, dot_sub]
  linear_combination 2 * h₁ + a * h₂

/-- Either half can carry the smaller triangular row. Taking the better half controls
both the sum and the difference of the two old coordinates. -/
lemma Step.halves (U : Frame X) (h : Step V S p j g) (z : Vec (X ⊕ X)) :
    ∃ s, Pivot (dbl U V) (high S) (inr j) (2*g) s ∧
      (2*g-1) * (|dot (V.w p) (fst z)| + |dot (V.w p) (snd z)|) ≤ 2*g * |dot s z| := by
  obtain ⟨hp,_,hg,H⟩ := h
  rcases le_total |dot (V.w p) (fst z)| |dot (V.w p) (snd z)| with e|e
  · obtain ⟨r,hr,b⟩ := H (fst z)
    obtain ⟨s,hs,eq⟩ := hr.orient (fst z) (dot (V.w p) (snd z))
    refine ⟨_,hs.left U hp,?_⟩
    rw [dot_pair, eq]; linarith
  · obtain ⟨r,hr,b⟩ := H (snd z)
    obtain ⟨s,hs,eq⟩ := hr.orient (snd z) (dot (V.w p) (fst z))
    refine ⟨_,hs.right U hp,?_⟩
    rw [dot_pair, add_comm (dot (V.w p) (fst z)), eq]; linarith

lemma Step.highLift (U : Frame X) (h : Step V S p j g) :
    Step (dbl U V) (high S) (inr p) (inr j) (2*g) := by
  have hg := h.2.2.1
  refine ⟨(high_i _ _).mpr h.1,by simpa using h.2.1,by linarith,fun z => ?_⟩
  obtain ⟨s,hs,b⟩ := h.halves U z
  refine ⟨s,hs,?_⟩
  rw [dbl_hi, hi, dot_sub]
  exact le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by linarith : 0 ≤ 2*g-1)) b

/-- A path records both the number of new coordinates and the product of the gains. -/
inductive Chain (U : Frame X) : Set X → X → Set X → X → ℕ → ℚ → Prop where
  | nil {S : Set X} {p : X} : Chain U S p S p 0 1
  | one {S : Set X} {p j : X} {g : ℚ} : Step U S p j g → Chain U S p (insert j S) j 1 g
  | join {S T R : Set X} {p j q : X} {m n : ℕ} {g b : ℚ} : Chain U S p T j m g → Chain U T j R q n b →
      Chain U S p R q (m+n) (g*b)

variable {n : ℕ}

lemma Chain.lowLift (V : Frame X) (h : Chain U S p T j n g) :
    Chain (dbl U V) (low S) (inl p) (low T) (inl j) n g := by
  induction h with
  | nil => exact .nil
  | one h => simpa only [low,Set.image_insert_eq] using Chain.one (h.lowLift V)
  | join _ _ a b => exact a.join b

lemma Chain.highLift (U : Frame X) (h : Chain V S p T j n g) :
    Chain (dbl U V) (high S) (inr p) (high T) (inr j) n (2^n*g) := by
  induction h with
  | nil => rw [pow_zero, one_mul]; exact .nil
  | @one S p j g h =>
    have eq : high (insert j S) = insert (inr j) (high S) := by ext (i|i) <;> simp
    rw [eq,pow_one]
    exact .one (h.highLift U)
  | join _ _ a b =>
    rw [pow_add, mul_mul_mul_comm]
    exact a.join b

end SharpSteinitz.Walsh
