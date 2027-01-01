module
public import SharpSteinitz.WalshSolve

@[expose] public section

/-! # Dyadic dimensions

The first difference row is chosen to be the last sum row, by flipping
columns in the smaller frame. The estimate for the two halves then passes
the full gain from the first system into the second.
-/
namespace SharpSteinitz.Walsh
open Sum
variable {X : Type} [Fintype X] {U : Frame X} {t : Vec X}

omit [Fintype X] in
lemma Sign.mul {s : Vec X} (h : Sign t) (k : Sign s) : Sign (t*s) := by
  intro i; rw [Pi.mul_apply, abs_mul, h i,k i,one_mul]

omit [Fintype X] in
lemma Sign.cancel (h : Sign t) (z : Vec X) : t * (t * z) = z := by
  ext i
  simp only [Pi.mul_apply, ← mul_assoc]
  have e : t i * t i = 1 := by rw [← sq, ← sq_abs, h i, one_pow]
  rw [e,one_mul]

lemma dot_flip (r z t : Vec X) : dot (t*r) z = dot r (t*z) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

def twist (U : Frame X) (h : Sign t) : Frame X where
  w i := t * U.w i
  sign i := h.mul (U.sign i)
  onto y := by
    obtain ⟨z,e⟩ := U.onto y
    exact ⟨t*z, fun i => by rw [dot_flip,h.cancel,e]⟩
  sep x y e := by
    have h' := U.sep (t*x) (t*y) (fun i => by rw [← dot_flip, ← dot_flip]; exact e i)
    rw [← h.cancel x,h',h.cancel]

@[simp] lemma twist_dot (h : Sign t) (i : X) (z : Vec X) :
    dot ((twist U h).w i) z = dot (U.w i) (t*z) := dot_flip _ _ _

variable {S T : Set X} {p j q : X} {g b : ℚ} {n : ℕ}

lemma Step.twisted (h : Sign t) (s : Step U S p j g) :
    Step (twist U h) S p j g := by
  obtain ⟨hp,hj,hg,H⟩ := s
  refine ⟨hp,hj,hg,fun z => ?_⟩
  obtain ⟨r,⟨hr,a,ha,e⟩,l⟩ := H (t*z)
  refine ⟨t*r,⟨h.mul hr,a,ha,fun x y he => ?_⟩,?_⟩
  · rw [dot_flip,dot_flip,twist_dot,twist_dot]
    exact e _ _ (fun i hi => by simpa using he i hi)
  · rw [dot_flip,twist_dot]; exact l

lemma Chain.twisted (h : Sign t) (c : Chain U S p T j n g) :
    Chain (twist U h) S p T j n g := by
  induction c with
  | nil => exact .nil
  | one s => exact .one (s.twisted h)
  | join _ _ a b => exact a.join b

omit [Fintype X] in
lemma high_univ : high (Set.univ : Set X) = Set.univ := by
  ext (i|i) <;> simp

def Dyadic (n : ℕ) (g b : ℚ) : Prop :=
  ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧
  ∃ (U : Frame X) (p j q : X), p ≠ j ∧
    Chain U {j,p} j Set.univ q (n-2) g ∧ Reached U Set.univ q b

def unitFrame : Frame Unit where
  w := fun _ _ => 1
  sign := fun _ _ => abs_one
  onto := fun y => ⟨y,fun i => by simp [dot]⟩
  sep := by
    intro x y h
    ext i
    simpa [dot] using h i

lemma base : Dyadic 2 1 1 := by
  let U := dbl unitFrame unitFrame
  refine ⟨Unit ⊕ Unit,inferInstance,by simp,U,inl (),inr (),inr (),by simp,?_,?_⟩
  · have e : ({inr (),inl ()} : Set (Unit ⊕ Unit)) = Set.univ := by ext (i|i) <;> simp
    rw [e]; exact .nil
  · obtain ⟨z,hz⟩ := U.onto (fun _ => 1)
    refine ⟨z,⟨U.w,fun i _ => U.sign i,fun y => ?_⟩,by rw [hz,abs_one]⟩
    simp only [Agree,hz]

lemma doubling (hn : 2 ≤ n) (H : Dyadic n g b) :
    Dyadic (n+n) (g * (2^(n-1)*g)) (b*g) := by
  obtain ⟨X,inst,hcard,U,p,j,q,hpj,c,r⟩ := H
  let t := U.w q * U.w p
  have ht : Sign t := (U.sign q).mul (U.sign p)
  let V := twist U ht
  have hp : V.w p = U.w q := by
    change (U.w q * U.w p) * U.w p = U.w q
    rw [mul_comm (U.w q),mul_comm _ (U.w p), (U.sign p).cancel]
  have hc : Chain V {j,p} j Set.univ q (n-2) g := c.twisted ht
  have st : Step V {p} p j 1 := trivialStep _ (by simp) (by simp [Ne.symm hpj])
  refine ⟨X ⊕ X,inferInstance, by simp [hcard],dbl U V,inl p,inl j,inr q,by simpa,?_,?_⟩
  · have a := c.lowLift V
    have e : low ({j,p} : Set X) = {inl j,inl p} := by simp [low]
    rw [e] at a
    have bridge : Step (dbl U V) (low Set.univ) (inl q) (inr p) 1 :=
      trivialStep _ (by simp) (by simp [low])
    have mid := (a.join (.one bridge))
    have em : insert (inr p) (low (Set.univ : Set X)) = high {p} := by
      ext (i|i) <;> simp [low,high]
    rw [em, mul_one] at mid
    have f := ((Chain.one st).join hc).highLift U
    rw [high_univ,one_mul,show 1+(n-2) = n-1 by omega] at f
    rw [show n+n-2 = (n-2+1)+(n-1) by omega]
    exact mid.join f
  · have start := st.advance U (r.startHigh hp)
    rw [mul_one] at start
    have finish := hc.advance start
    rw [high_univ] at finish
    exact finish

/-- Squared estimates avoid rounding odd exponents. -/
lemma dyadic_bounds (k : ℕ) : let m := 2^(k+1)
    ∃ g b : ℚ, Dyadic m g b ∧ 1 ≤ g ∧ 1 ≤ b ∧
      4 * ((m:ℚ)/4)^m ≤ g^2 ∧ ((m:ℚ)/16)^m ≤ b^2 := by
  induction k with
  | zero => exact ⟨1,1,base,by norm_num,by norm_num,by norm_num,by norm_num⟩
  | succ k ih =>
    let n := 2^(k+1)
    have hn : 2 ≤ n := by
      dsimp [n]; rw [pow_succ]; have : 0 < 2^k := by positivity
      omega
    obtain ⟨g,b,d,hg,hb,x,y⟩ := ih
    change 4 * ((n:ℚ)/4)^n ≤ g^2 at x
    change ((n:ℚ)/16)^n ≤ b^2 at y
    have e : 2^(k+1+1) = n+n := by rw [pow_succ]; exact Nat.mul_two n
    dsimp only
    rw [e]
    refine ⟨_,_,doubling hn d,one_le_mul_of_one_le_of_one_le hg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hg),
      one_le_mul_of_one_le_of_one_le hb hg,?_,?_⟩
    · have c : (2:ℚ)^(n-1)*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have z : 2 * ((n:ℚ)/2)^n ≤ g * (2^(n-1)*g) := by
        calc
          _ = 2^(n-1) * (4 * ((n:ℚ)/4)^n) := by
            rw [show (n:ℚ)/2 = 2*(n/4) by ring, mul_pow, ← c]; ring
          _ ≤ 2^(n-1) * g^2 := mul_le_mul_of_nonneg_left x (by positivity)
          _ = _ := by ring
      push_cast
      rw [show ((n:ℚ)+n)/4 = n/2 by ring, pow_add]
      convert pow_le_pow_left₀ (by positivity) z 2 using 1
      ring
    · push_cast
      rw [show ((n:ℚ)+n)/16 = n/8 by ring, pow_add, ← mul_pow,
        show (n:ℚ)/8*(n/8) = n/16*(n/4) by ring, mul_pow, mul_pow]
      exact mul_le_mul y (by linarith [show 0 ≤ ((n:ℚ)/4)^n by positivity]) (by positivity)
        (by positivity)

end SharpSteinitz.Walsh
