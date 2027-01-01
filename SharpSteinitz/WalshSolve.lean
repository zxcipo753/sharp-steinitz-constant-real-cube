module

public import SharpSteinitz.WalshRows

@[expose] public section

/-! # Solving the sign equations one coordinate at a time

A partial solution fixes the Walsh coordinates in a set S and no others.
The row orientations let all equations have right hand side one.
-/
namespace SharpSteinitz.Walsh
open Sum
variable {X : Type} [Fintype X] {U V : Frame X} {S T : Set X} {p j : X} {b g : ℚ}

def Fixed (U : Frame X) (S : Set X) (z : Vec X) :=
  ∃ A : X → Vec X, (∀ i ∈ S, Sign (A i)) ∧
    ∀ y, (∀ i ∈ S, dot (A i) y = 1) ↔ Agree U S y z

lemma reset (U : Frame X) (hj : j ∉ S) (z : Vec X) (t : ℚ) :
    ∃ y, Agree U S y z ∧ dot (U.w j) y = t := by
  classical
  obtain ⟨y,hy⟩ := U.onto (fun i => if i = j then t else dot (U.w i) z)
  exact ⟨y,fun i hi => by rw [hy, ite_eq_right (show i ≠ j by rintro rfl; contradiction)],
    by simpa using hy j⟩

lemma Fixed.replace {z y : Vec X} (h : Fixed U S z) (he : Agree U S y z) : Fixed U S y := by
  obtain ⟨A,hA,e⟩ := h
  refine ⟨A,hA,fun x => ?_⟩
  rw [e]
  exact ⟨fun h' i hi => (h' i hi).trans (he i hi).symm,fun h' i hi => (h' i hi).trans (he i hi)⟩

lemma Fixed.extend {z : Vec X} (h : Fixed U S z) (hj : j ∉ S) (hg : 0 < g)
    {r : Vec X} (hr : Pivot U S j g r) (hz : dot (U.w j) z = 0) :
    ∃ y, Fixed U (insert j S) y ∧ g * |dot r z| ≤ |dot (U.w j) y| := by
  classical
  obtain ⟨A,hA,e⟩ := h
  obtain ⟨s,⟨hs,a,ha,H⟩,eq⟩ := hr.orient z (-1)
  have ha' : a ≠ 0 := by intro he; simp [he] at ha
  obtain ⟨y,hy,hv⟩ := reset U hj z (g * (1 - dot s z) / a)
  have hsy : dot s y = 1 := by
    have he := H _ _ hy
    rw [hv, hz, sub_zero, mul_div_cancel₀ _ ha'] at he
    apply mul_left_cancel₀ hg.ne'
    linarith
  refine ⟨y,⟨Function.update A j s,?_,?_⟩,?_⟩
  · intro i hi
    by_cases hi' : i = j
    · simpa [hi']
    · rw [Function.update_of_ne hi']
      exact hA i ((Set.mem_insert_iff.mp hi).resolve_left hi')
  · intro x
    have ht : ∀ i ∈ S, Function.update A j s i = A i := by
      intro i hi
      exact Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) _ _
    constructor
    · intro hx
      have hx' := (e x).mp (fun i hi => by rw [← ht i hi]; exact hx i (Set.mem_insert_of_mem _ hi))
      have exy : Agree U S x y := fun i hi => (hx' i hi).trans (hy i hi).symm
      intro i hi
      rcases Set.mem_insert_iff.mp hi with rfl|hi
      · have f := hx i (Set.mem_insert _ _)
        rw [Function.update_self] at f
        have u := H _ _ exy
        rw [f,hsy,sub_self,mul_zero] at u
        exact sub_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_left ha')
      · exact exy i hi
    · intro hx
      have exy : Agree U S x y := fun i hi => hx i (Set.mem_insert_of_mem _ hi)
      intro i hi
      rcases Set.mem_insert_iff.mp hi with rfl|hi
      · rw [Function.update_self]
        have u := H _ _ exy
        rw [hx i (Set.mem_insert _ _),sub_self,mul_zero] at u
        exact (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left hg.ne')).trans hsy
      · rw [ht i hi]
        exact (e x).mpr (fun k hk => (exy k hk).trans (hy k hk)) i hi
  · rw [hv, abs_div,ha,div_one,abs_mul,abs_of_pos hg,abs_sub_comm, sub_eq_add_neg, eq]
    gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

def Reached (U : Frame X) (S : Set X) (p : X) (b : ℚ) :=
  ∃ z, Fixed U S z ∧ b ≤ |dot (U.w p) z|

lemma Step.advance (U : Frame X) (h : Step V S p j g) (hstart :
    ∃ z, Fixed (dbl U V) (high S) z ∧
      b ≤ |dot (V.w p) (fst z)| + |dot (V.w p) (snd z)|) :
    Reached (dbl U V) (high (insert j S)) (inr j) (b*g) := by
  obtain ⟨z,hz,hb⟩ := hstart
  have hj : inr j ∉ high S := by simpa using h.2.1
  obtain ⟨x,hx,he⟩ := reset (dbl U V) hj z 0
  obtain ⟨s,hs,hl⟩ := h.halves U x
  have hg := h.2.2.1
  obtain ⟨y,hy,hv⟩ := (hz.replace hx).extend hj (by linarith : 0 < 2*g) hs he
  have eq : high (insert j S) = insert (inr j) (high S) := by ext (i|i) <;> simp
  rw [eq]
  refine ⟨y,hy,le_trans ?_ (hl.trans hv)⟩
  obtain ⟨e₁,e₂⟩ := high_halves hx
  rw [e₁ p h.1, e₂ p h.1, mul_comm b]
  exact (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ g)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma Chain.advance {n : ℕ} (h : Chain V S p T j n g)
    (hr : Reached (dbl U V) (high S) (inr p) b) :
    Reached (dbl U V) (high T) (inr j) (b*g) := by
  induction h generalizing b with
  | nil => simpa
  | one h =>
    obtain ⟨z,hz,hb⟩ := hr
    rw [dbl_hi, hi, dot_sub] at hb
    exact h.advance U ⟨z,hz,hb.trans (abs_sub _ _)⟩
  | join _ _ a c => rw [← mul_assoc]; exact c (a hr)

lemma Reached.startHigh {q : X} (hr : Reached U Set.univ p b) (hq : V.w q = U.w p) :
    ∃ z, Fixed (dbl U V) (high {q}) z ∧
      b ≤ |dot (V.w q) (fst z)| + |dot (V.w q) (snd z)| := by
  obtain ⟨x,⟨A,hA,e⟩,hb⟩ := hr
  obtain ⟨z,hz⟩ := (dbl U V).onto (Sum.elim (fun i => dot (U.w i) x) (fun _ => 1))
  have ez : lo z = x := U.sep _ _ (fun i => by rw [← dbl_lo U V, hz]; rfl)
  have eq : dot (V.w q) (hi z) = 1 := by rw [← dbl_hi U V, hz]; rfl
  refine ⟨z,⟨Sum.elim (fun i => pair (A i) (A i)) (fun i => pair (V.w i) (-V.w i)),?_,?_⟩,?_⟩
  · rintro (i|i) _
    · exact (hA i (Set.mem_univ _)).pairing (hA i (Set.mem_univ _))
    · exact (V.sign i).pairing (V.sign i).neg
  · intro y
    constructor
    · intro h
      have el : Agree U Set.univ (lo y) x := (e _).mp fun i _ => by
        simpa only [Sum.elim_inl, dot_pair, lo, dot_add] using h (inl i) (high_l _ _)
      rintro (i|i) hi'
      · rw [dbl_lo,dbl_lo,ez]; exact el i (Set.mem_univ _)
      · have ei : i = q := by simpa using hi'
        subst i
        rw [dbl_hi,dbl_hi,eq]
        exact (dbl_hi U V q y).symm.trans (h (inr q) (by simp))
    · intro h
      obtain ⟨elo,ehi⟩ := high_agree h
      rintro (i|i) hi'
      · have e' := (e (lo y)).mpr (fun k _ => by rw [elo,ez]) i (Set.mem_univ _)
        simpa only [Sum.elim_inl, dot_pair, lo, dot_add] using e'
      · have ei : i = q := by simpa using hi'
        subst i
        exact (dbl_hi U V q y).trans ((ehi q (by simp)).trans eq)
  · rw [hq]
    rw [← ez,lo,dot_add] at hb
    exact hb.trans (abs_add_le _ _)

end SharpSteinitz.Walsh
