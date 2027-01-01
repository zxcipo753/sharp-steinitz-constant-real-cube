module
public import SharpSteinitz.WalshScale
public import SharpSteinitz.Spec

@[expose] public section

/-! # A sign matrix with a large kernel ratio

Append a source coordinate and a slack coordinate to the binary system.
Subtracting twice each binary equation from the all-ones equation gives
sign rows. The input fixes every other coordinate, proving uniqueness
of the rational kernel line.
-/
namespace SharpSteinitz.Walsh
open Sum
variable {X : Type} [Fintype X]

def addTwo (s u : ℚ) (x : Vec X) : Vec (Unit ⊕ (Unit ⊕ X)) :=
  cat (fun _ : Unit => s) (cat (fun _ : Unit => u) x)

def signRow (B : Block X) : Unit ⊕ X → Vec (Unit ⊕ (Unit ⊕ X))
  | inl _ => addTwo 1 1 (fun _ => 1)
  | inr i => addTwo 1 (1-2*B.e i) (fun j => 1-2*B.A i j)

lemma signed (B : Block X) (i : Unit ⊕ X) : Sign (signRow B i) := by
  intro j
  rcases i with i|i <;> rcases j with j|j|j <;>
    simp only [signRow,addTwo,cat,Sum.elim_inl,Sum.elim_inr,abs_one]
  · rcases B.bit i with h|h <;> rw [h] <;> norm_num
  · rcases B.binary i j with h|h <;> rw [h] <;> norm_num

lemma top_eq (B : Block X) (s u : ℚ) (x : Vec X) :
    dot (signRow B (inl ())) (addTwo s u x) = s + (u + ∑ j, x j) := by
  rw [signRow,addTwo,addTwo,dot_cat,dot_cat]; simp [dot]

lemma bottom_eq (B : Block X) (s u : ℚ) (x : Vec X) (i : X) :
    dot (signRow B (inr i)) (addTwo s u x) =
      s + (u + ∑ j, x j) - 2 * (u * B.e i + dot (B.A i) x) := by
  rw [signRow,addTwo,addTwo,dot_cat,dot_cat]
  simp [dot,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  ring

def solution (B : Block X) := addTwo (1-∑ j, B.z j) (-1) B.z

lemma kernel (B : Block X) (i : Unit ⊕ X) : dot (signRow B i) (solution B) = 0 := by
  unfold solution
  rcases i with ⟨⟩|i
  · rw [top_eq]; ring
  · rw [bottom_eq,B.eqn]; ring

lemma unique_line (B : Block X) (z : Vec (Unit ⊕ (Unit ⊕ X)))
    (h : ∀ i, dot (signRow B i) z = 0) : ∃ t : ℚ, ∀ j, z j = t * solution B j := by
  let s := z (inl ())
  let u := z (inr (inl ()))
  let x : Vec X := fun i => z (inr (inr i))
  have hz : z = addTwo s u x := by
    funext j
    rcases j with ⟨⟩|⟨⟩|j <;> rfl
  rw [hz] at h ⊢
  have e := h (inl ())
  rw [top_eq] at e
  have ex : x = (-u) • B.z := by
    apply B.solve
    intro i
    have g := h (inr i)
    rw [bottom_eq] at g
    linarith
  rw [ex] at e ⊢
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at e
  refine ⟨-u,?_⟩
  rintro (i|i|i) <;> simp only [solution, addTwo, cat, Sum.elim_inl,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul] <;> linarith

def integralSign (x : ℚ) : ℤ := if x = 1 then 1 else -1

lemma integralSign_cast {x : ℚ} (hx : |x| = 1) : (integralSign x : ℚ) = x := by
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hx with h|h <;> norm_num [integralSign,h]

end SharpSteinitz.Walsh

namespace SharpSteinitz
open Walsh Sum

/-- The sign-kernel estimate used from Alon and Vũ, Proposition 3.4.3.
Here the constant can be taken to be 1/64 in all dimensions at least two. -/
theorem sign_kernel_ratio_explicit : ∀ d : ℕ, 2 ≤ d →
    ∃ (A : Fin d → Fin (d + 1) → ℤ) (u : Fin (d + 1) → ℚ),
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * u j = 0) ∧
      (∀ z : Fin (d + 1) → ℚ, (∀ i, ∑ j : Fin (d + 1), (A i j : ℚ) * z j = 0) →
        ∃ q : ℚ, ∀ j, z j = q * u j) ∧
      ∃ j₁ j₂ : Fin (d + 1), u j₂ ≠ 0 ∧
        (1/64 * Real.sqrt (d : ℝ)) ^ d * |(u j₂ : ℝ)| ≤ |(u j₁ : ℝ)| := by
  rintro (_|n) hd
  · omega
  have hn : 1 ≤ n := by omega
  obtain ⟨X,inst,c,B,H⟩ := all_blocks n hn
  let f : Unit ⊕ X ≃ Fin (n+1) :=
    (Fintype.equivFin _).trans (finCongr (by simp [c, Nat.add_comm]))
  let g : Unit ⊕ (Unit ⊕ X) ≃ Fin (n+1+1) :=
    (Fintype.equivFin _).trans (finCongr (by simp [c, Nat.add_comm]))
  let A : Fin (n+1) → Fin (n+1+1) → ℤ :=
    fun i j => integralSign (signRow B (f.symm i) (g.symm j))
  let u : Fin (n+1+1) → ℚ := fun j => solution B (g.symm j)
  have eq (i : Fin (n+1)) (z : Fin (n+1+1) → ℚ) :
      (∑ j, (A i j : ℚ) * z j) = dot (signRow B (f.symm i)) (z ∘ g) := by
    rw [← Equiv.sum_comp g]
    unfold dot
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A,g.symm_apply_apply,integralSign_cast (signed B _ _), Function.comp_apply]
  refine ⟨A,u,?_,?_,?_,g (inr (inr B.out)),g (inr (inl ())),?_,?_⟩
  · intro i j
    unfold A integralSign
    split <;> simp
  · intro i
    rw [eq,show u ∘ g = solution B by ext j; simp [u],kernel]
  · intro z hz
    obtain ⟨t,ht⟩ := unique_line B (z ∘ g) fun i => by
      have h := hz (f i)
      rw [eq,f.symm_apply_apply] at h
      exact h
    exact ⟨t,fun j => by simpa [u] using ht (g.symm j)⟩
  · simp [u,solution,addTwo,cat]
  · simp only [u, g.symm_apply_apply,solution,addTwo,cat,Sum.elim_inl,Sum.elim_inr,
      Rat.cast_neg,Rat.cast_one,abs_neg,abs_one,mul_one]
    have b := (padded_bound hn).trans H
    exact le_of_sq_le_sq (by rw [sq_abs]; exact b) (abs_nonneg _)

/-- Discharge the common input of the two numerical lower bounds. -/
theorem sign_kernel_ratio : SpecDefs.AlonVuProp343 :=
  ⟨1/64,2,by norm_num,by norm_num,sign_kernel_ratio_explicit⟩

end SharpSteinitz
