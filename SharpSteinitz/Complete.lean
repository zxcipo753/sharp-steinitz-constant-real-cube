module

public import SharpSteinitz.Consequences
public import SharpSteinitz.LawComparison
public import SharpSteinitz.CyclicIntervalsLower
public import SharpSteinitz.SignKernel

@[expose] public section

/-! # The interval, box and arity theorems -/

namespace SharpSteinitz
open SpecDefs

/-- Theorem 10. An order for all cyclic intervals, simultaneous obstructions for
prescribed subset sizes, and the restriction on the length of a universal example. -/
theorem thm_intervals :
    ∃ c C γ : ℝ, 0 < c ∧ 0 < C ∧ 0 < γ ∧
    (∀ d n : ℕ, 1 ≤ d → (hn : 1 ≤ n) → ∀ v : Fin n → Fin d → ℝ,
      (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) →
      ∃ π : Equiv.Perm (Fin n), ∀ start k : ℕ, k ≤ n →
        ‖∑ j : Fin k, (v (π ⟨(start + j.val) % n, Nat.mod_lt _ hn⟩) -
          ((1 : ℝ) / n) • (∑ i, v i))‖ ≤ C * intervalProfile d (min k (min (n-k) d))) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ L : Finset ℕ, (∀ k ∈ L, 1 ≤ k ∧ k < n) →
      (L.card : ℝ) ≤ Real.exp (γ * d) →
      ∃ v : Fin n → Fin d → ℝ, (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
        ∀ k ∈ L, ∀ S : Finset (Fin n), S.card = k →
          c * intervalProfile d (min k (min (n-k) d)) ≤ ‖∑ j ∈ S, v j‖) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → (n : ℝ) ≤ Real.exp (γ * d) →
      ∃ v : Fin n → Fin d → ℝ, (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ j, v j = 0) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ∀ S : Finset (Fin n), S.card = k →
          c * intervalProfile d (min k (min (n-k) d)) ≤ ‖∑ j ∈ S, v j‖) ∧
    (∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
      ∀ v : Fin n → Fin d → ℝ, (∀ j i, v j i ∈ Set.Icc (-1 : ℝ) 1) → (∑ j, v j = 0) →
        (∀ k : ℕ, 1 ≤ k → k < n → ∀ S : Finset (Fin n), S.card = k →
          η * intervalProfile d (min k (min (n-k) d)) ≤ ‖∑ j ∈ S, v j‖) →
        (n : ℝ) ≤ Real.exp (K * d)) := by
  obtain ⟨C,hC,upper⟩ := thm_cyclicIntervalsUpper
  obtain ⟨c,γ,hc,hγ,lower,simultaneous⟩ := thm_cyclicIntervalsLower
  exact ⟨c,C,γ,hc,hC,hγ,upper,lower,simultaneous,thm_cyclicIntervalsExpLimit⟩

/-- Theorem 11, including the attainment of both integer extrema. -/
theorem thm_box :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      IsLeast {l : ℕ | boxSubsetProp d l} (boxTau d) ∧
      IsGreatest {t : ℕ | IsMinimalZeroSumSignLen d t} (signDavenport d) ∧
      (c * Real.sqrt d)^d ≤ (boxTau d : ℝ) ∧
      (boxTau d : ℝ) ≤ (C * Real.sqrt d)^d ∧
      signDavenport d - 1 ≤ boxTau d := by
  obtain ⟨c,hc,lower⟩ := thm_boxLowerFromAlonVu sign_kernel_ratio
  obtain ⟨⟨C,hC,upper⟩,D⟩ := thm_boxUpperAndDavenport
  refine ⟨c,C,hc,hC,fun d hd => ?_⟩
  obtain ⟨ht,hu⟩ := upper d hd
  obtain ⟨hm,hmax,hcomp⟩ := D d hd
  exact ⟨⟨ht,fun _ hl => Nat.sInf_le hl⟩,⟨hm,fun t h => hmax t h⟩,lower d hd,hu,hcomp⟩

/-- Corollary 12. The real-valued function is evaluated only in the integer box.
All lists, including the short tests, can repeat entries. -/
theorem cor_arity :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧ 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (N : ℕ) (r : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ),
        1 ≤ N ∧ r ∈ IntBox d N ∧ r ≠ 0 ∧ f r = 1 ∧
        (∀ j : Fin d, f (Pi.single j (-(N : ℤ))) = 0) ∧
        (∀ x : Fin d → ℤ, x ∈ IntBox d N → r - x ∈ IntBox d N → f x + f (r-x) = 1) ∧
        PassesSubaddTests d N (Nat.floor ((c * Real.sqrt d)^d)) f ∧
        ∃ (L : ℕ) (x : Fin L → Fin d → ℤ),
          Nat.floor ((c * Real.sqrt d)^d) < L ∧
          (∀ i, x i ∈ IntBox d N) ∧ (∑ i, x i = r) ∧ (∑ i, f (x i)) < 1 :=
  thm_corollaryArityFromAlonVu sign_kernel_ratio

end SharpSteinitz
