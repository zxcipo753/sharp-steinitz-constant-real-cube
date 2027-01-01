module
public import SharpSteinitz.WalshBlocks

@[expose] public section
namespace SharpSteinitz.Walsh

/-- The entropy cost of separating off the largest dyadic block is exponential
in the size of that block. -/
lemma split_cost {k r : ℕ} (hr : 0 < r) (h : r ≤ k) :
    ((k:ℝ)+r)^(k+r) ≤ (6*(k:ℝ))^k * (r:ℝ)^r := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have le : (r:ℝ) ≤ k := by exact_mod_cast h
  have exp_bound : ((k:ℝ)+r)^r ≤ (3:ℝ)^k * (r:ℝ)^r := by
    calc
      _ ≤ (Real.exp ((k:ℝ)/r)*r)^r := by
        apply pow_le_pow_left₀ (by positivity)
        have v := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((k:ℝ)/r)) rp.le
        rwa [add_mul,div_mul_cancel₀ _ rp.ne',one_mul] at v
      _ = (Real.exp 1)^k * (r:ℝ)^r := by
        rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,mul_div_cancel₀ _ rp.ne',mul_one]
      _ ≤ _ := by
        gcongr
        linarith [Real.exp_one_lt_d9]
  rw [pow_add]
  calc
    _ ≤ (2*(k:ℝ))^k * (3^k * (r:ℝ)^r) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) exp_bound
        (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow,show 2*(k:ℝ)*3 = 6*k by ring]

lemma all_blocks (n : ℕ) (hn : 1 ≤ n) : HasBlock n (((n:ℝ)/512)^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; exact oneBlock.weaken (by norm_num)
    let k := 2^(Nat.log 2 n)
    have hk : k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hkn : n < k*2 := by
      simpa only [k,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hlog : 1 ≤ Nat.log 2 n := by
      by_contra! h
      have e : Nat.log 2 n = 0 := by omega
      simp only [k,e,pow_zero] at hkn
      omega
    have bk : HasBlock k (((k:ℝ)/64)^k) := by
      dsimp [k]
      rw [← Nat.sub_add_cancel hlog]
      exact dyadicBlock _
    by_cases e : n = k
    · rw [e]
      exact bk.weaken (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) _)
    let r := n-k
    have hr : 0 < r := by omega
    have hrk : r ≤ k := by omega
    have br := ih r (by omega) hr
    rw [show n = k+r by omega]
    refine (bk.join br (by positivity)).weaken ?_
    push_cast
    rw [div_pow, pow_add (512:ℝ)]
    apply (div_le_iff₀ (by positivity : 0 < (512:ℝ)^k * 512^r)).mpr
    refine (split_cost hr hrk).trans ?_
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (512:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) _) (by positivity)

lemma padded_bound {n : ℕ} (hn : 1 ≤ n) :
    (((1/64:ℝ) * Real.sqrt ((n+1:ℕ):ℝ))^(n+1))^2 ≤
      ((n:ℝ)/512)^n := by
  rw [← pow_mul,mul_comm (n+1) 2,
    pow_mul,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rw [show (1/64:ℝ)^2*((n:ℝ)+1) = (n+1)/4096 by ring, div_pow]
  have h := split_cost (by decide : 0 < 1) hn
  rw [Nat.cast_one,one_pow,mul_one] at h
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4096^(n+1))).mpr
  refine h.trans ?_
  rw [pow_succ (4096:ℝ), ← mul_assoc, ← mul_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) (show 6*(n:ℝ) ≤ n/512*4096 by
    linarith [Nat.cast_nonneg (α := ℝ) n]) _) ?_
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

end SharpSteinitz.Walsh
