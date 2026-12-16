import Paper4Ramanujan

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Divisors
noncomputable section
open Finset Real

theorem local_power (e : ℕ) : (e+1)^8 ≤ 17^8*2^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    by_cases h : e < 16
    · exact (Nat.pow_le_pow_left (show e.succ+1 ≤ 17 by omega) 8).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have h1 : 16*(e.succ+1) ≤ 17*(e+1) := by omega
    have h2 := Nat.pow_le_pow_left h1 8
    rw [mul_pow,mul_pow] at h2
    apply le_of_mul_le_mul_left _ (by decide : 0 < 16^8)
    refine h2.trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    rw [pow_succ]
    calc
      _ = 17^8*(17^8*2^e) := rfl
      _ ≤ (16^8*2)*(17^8*2^e) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

theorem factor {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^8 ≤ (if p < 2^8 then 17^8 else 1)*p^e := by
  split
  · exact (local_power e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
  · next h =>
    have he : e+1 ≤ 2^e := by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ]; omega
    rw [one_mul]
    refine (Nat.pow_le_pow_left he 8).trans ?_
    rw [← pow_mul,mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) e

theorem divisor_power {X : ℕ} (hx : 0 < X) :
    X.divisors.card^8 ≤ (17^8)^(2^8)*X := by
  have he : (∏ p ∈ X.primeFactors, p^X.factorization p) = X :=
    Nat.factorization_prod_pow_eq_self hx.ne'
  have hc : (X.primeFactors.filter (fun p => p < 2^8)).card ≤ 2^8 := by
    refine le_trans (card_le_card ?_) (card_range (2^8)).le
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hx.ne',← prod_pow]
  refine (prod_le_prod' (s:=X.primeFactors) (fun p h =>
    factor (Nat.prime_of_mem_primeFactors h).two_le (X.factorization p))).trans ?_
  rw [prod_mul_distrib,he,← prod_filter,prod_const]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)

theorem divisor_growth : ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 0 < X →
    (X.divisors.card:ℝ) ≤ D*(X:ℝ)^(1/8:ℝ) := by
  let T := (17^8:ℕ)^(2^8)
  have ht : 0 < (T:ℝ) := by unfold T; positivity
  refine ⟨(T:ℝ)^(1/8:ℝ),by positivity,?_⟩
  intro X hx
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  have he : (X.divisors.card:ℝ)^8 ≤ (T:ℝ)*X := by exact_mod_cast divisor_power hx
  rw [← Real.mul_rpow ht.le hp.le]
  have hh := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by positivity),show ((8:ℕ):ℝ)*(1/8:ℝ)=1 by norm_num,
    Real.rpow_one] at hh
  exact hh

end

#print axioms local_power
#print axioms factor
#print axioms divisor_power
#print axioms divisor_growth
end GoldbachZfcReduction.Paper4Divisors
