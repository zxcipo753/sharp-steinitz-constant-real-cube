module
public import SharpSteinitz.WalshDyadic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Concatenating blocks

Use differences with a reference equation to obtain a binary system with
a single unit input. Two systems can be joined by feeding the output of the
first into the input of the second. This multiplies their coordinate gains.
-/
namespace SharpSteinitz.Walsh
open Sum
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Block (X : Type) [Fintype X] where
  A : X → Vec X
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  e : Vec X
  bit : ∀ i, e i = 0 ∨ e i = 1
  z : Vec X
  out : X
  eqn : ∀ i, dot (A i) z = e i
  ker : ∀ y, (∀ i, dot (A i) y = 0) → y = 0

lemma Block.solve (B : Block X) (y : Vec X) (t : ℚ) (h : ∀ i, dot (B.A i) y = t * B.e i) :
    y = t • B.z := by
  apply sub_eq_zero.mp
  apply B.ker
  intro i
  rw [dot_sub, dot_scale, h, B.eqn, sub_self]

def HasBlock (n : ℕ) (a : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧
    ∃ B : Block X, a ≤ (B.z B.out : ℝ)^2

lemma HasBlock.weaken {n : ℕ} {a b : ℝ} (h : HasBlock n a) (e : b ≤ a) : HasBlock n b := by
  obtain ⟨X,inst,c,B,H⟩ := h
  exact ⟨X,inst,c,B,e.trans H⟩

lemma oneBlock : HasBlock 1 1 := by
  refine ⟨Unit,inferInstance,by simp,⟨fun _ _ => 1,fun _ _ => Or.inr rfl,
    fun _ => 1,fun _ => Or.inr rfl,fun _ => 1,(),by simp [dot],?_⟩,by norm_num⟩
  intro y h
  funext i
  simpa [dot] using h i

lemma dot_zero (r : Vec X) : dot r 0 = 0 := by simp [dot]

lemma from_sign {n : ℕ} {a : ℝ} (hn : Fintype.card X = n)
    (A : X → Vec X) (z : Vec X) (p q : X)
    (hs : ∀ i, Sign (A i)) (he : ∀ i, dot (A i) z = 1)
    (hk : ∀ y, (∀ i, dot (A i) y = 1) → y = z)
    (hz : a ≤ (z q : ℝ)^2) : HasBlock n a := by
  classical
  let D : X → Vec X := fun i j => if i = p then 1 else (1 - A i j * A p j)/2
  let f : Vec X := fun i => if i = p then 1 else 0
  have hd : ∀ i j, D i j = 0 ∨ D i j = 1 := by
    intro i j
    have e := (hs i).mul (hs p) j
    rw [Pi.mul_apply, abs_eq (by norm_num : (0:ℚ) ≤ 1)] at e
    dsimp [D]
    split
    · exact Or.inr rfl
    · rcases e with e|e <;> rw [e] <;> norm_num
  have dp : ∀ y, dot (D p) y = dot (A p) (A p*y) := by
    intro y
    rw [← dot_flip]
    have E : A p * A p = D p := by
      ext i
      simp only [Pi.mul_apply,D,ite_true]
      rw [← sq,← sq_abs,hs p,one_pow]
    rw [E]
  have di : ∀ i, i ≠ p → ∀ y, 2 * dot (D i) y =
      dot (D p) y - dot (A i) (A p*y) := by
    intro i hi y
    unfold dot
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [D,hi]; ring
  refine ⟨X,inferInstance,hn,⟨D,hd,f,fun i => by by_cases h : i = p <;> simp [f,h],A p * z,q,?_,?_⟩,?_⟩
  · intro i
    have em : dot (D p) (A p * z) = 1 := by rw [dp, (hs p).cancel, he]
    by_cases e : i = p
    · simpa [e,f] using em
    · have b := di i e (A p*z)
      rw [em,(hs p).cancel,he] at b
      simp only [f,ite_eq_right e]; linarith
  · intro y hy
    have k : A p*y + z = z := by
      apply hk
      intro i
      rw [dot_add,he]
      by_cases e : i = p
      · rw [e,← dp,hy,zero_add]
      · have h := di i e y
        rw [hy,hy] at h
        linarith
    have m : A p*y = 0 := add_right_cancel (k.trans (zero_add z).symm)
    rw [← (hs p).cancel y,m,mul_zero]
  · change a ≤ (((A p * z) q : ℚ) : ℝ)^2
    have h : A p q ^ 2 = 1 := by rw [← sq_abs,hs p q,one_pow]
    rw [Pi.mul_apply, ← Rat.cast_pow, mul_pow, h, one_mul, Rat.cast_pow]
    exact hz

lemma dyadicBlock (k : ℕ) : let n := 2^(k+1)
    HasBlock n (((n:ℝ)/64)^n) := by
  let n := 2^(k+1)
  obtain ⟨g,b,⟨X,inst,c,U,p,j,q,_,_,z,⟨A,hA,e⟩,hb⟩,_,bp,_,h⟩ := dyadic_bounds k
  change Fintype.card X = n at c
  change ((n:ℚ)/16)^n ≤ b^2 at h
  have : Nonempty X := ⟨p⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|) Finset.univ_nonempty
  refine from_sign c A z p m (fun i => hA i (Set.mem_univ _)) ?_ ?_ ?_
  · exact (fun i => (e z).mpr (fun _ _ => rfl) i (Set.mem_univ _))
  · intro y hy
    exact U.sep _ _ fun i => (e y).mp (fun a _ => hy a) i (Set.mem_univ _)
  · have bnd : |dot (U.w q) z| ≤ (n:ℚ) * |z m| := by
      calc
        _ ≤ ∑ i, |U.w q i * z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : X, |z m| := Finset.sum_le_sum fun i hi => by
          rw [abs_mul,U.sign,one_mul]; exact hm i hi
        _ = _ := by simp [c]
    have ht : (n:ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h' : ((n:ℚ)/64)^n ≤ (z m)^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (2^n)^2)
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow,
        show (2:ℚ)^2 * (n/64) = n/16 by ring]
      refine h.trans ?_
      rw [← pow_mul, mul_comm 2 n,pow_mul,← sq_abs (z m), ← mul_pow]
      exact pow_le_pow_left₀ (by linarith)
        ((hb.trans bnd).trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _))) _
    have hr := (Rat.cast_le (K := ℝ)).mpr h'
    push_cast at hr
    exact hr

def cat (x : Vec X) (y : Vec Y) : Vec (X ⊕ Y) := Sum.elim x y

lemma dot_cat (x u : Vec X) (y v : Vec Y) :
    dot (cat x y) (cat u v) = dot x u + dot y v := by
  simp [dot,cat,Fintype.sum_sum_type]

open Classical in
noncomputable def link (B : Block X) (C : Block Y) : Block (X ⊕ Y) where
  A := Sum.elim (fun i => cat (B.A i) 0)
    (fun i => cat (fun j => if j = B.out then C.e i else 0) (C.A i))
  binary := by
    rintro (i|i) (j|j)
    · exact B.binary i j
    · exact Or.inl rfl
    · by_cases h : j = B.out
      · simpa [cat,h] using C.bit i
      · simp [cat,h]
    · exact C.binary i j
  e := cat B.e 0
  bit := by rintro (i|i); exact B.bit i; exact Or.inl rfl
  z := cat B.z ((-B.z B.out) • C.z)
  out := inr C.out
  eqn := by
    rintro (i|i)
    · simp only [Sum.elim_inl,dot_cat,B.eqn]
      simp [dot,cat]
    · simp only [Sum.elim_inr,dot_cat,dot_scale,C.eqn]
      simp [dot,cat,ite_mul]; ring
  ker := by
    intro y h
    let u : Vec X := fun i => y (inl i)
    let v : Vec Y := fun i => y (inr i)
    have hy : y = cat u v := by ext (i|i) <;> rfl
    rw [hy] at h ⊢
    have hu : u = 0 := by
      apply B.ker
      intro i
      have a := h (inl i)
      rw [Sum.elim_inl,dot_cat] at a
      simpa [dot] using a
    have hv : v = 0 := by
      apply C.ker
      intro i
      have a := h (inr i)
      rw [Sum.elim_inr,dot_cat,hu,dot_zero,zero_add] at a
      exact a
    rw [hu,hv]; ext (i|i) <;> rfl

lemma HasBlock.join {n m : ℕ} {a b : ℝ} (h : HasBlock n a) (k : HasBlock m b)
    (hb : 0 ≤ b) : HasBlock (n+m) (a*b) := by
  obtain ⟨X,inst,c,B,H⟩ := h
  obtain ⟨Y,inst',d,C,K⟩ := k
  refine ⟨X ⊕ Y,inferInstance, by simp [c,d],link B C,?_⟩
  change a*b ≤ (((-B.z B.out * C.z C.out : ℚ) : ℝ))^2
  rw [Rat.cast_mul, Rat.cast_neg, mul_pow, neg_sq]
  exact mul_le_mul H K hb (sq_nonneg _)

end SharpSteinitz.Walsh
