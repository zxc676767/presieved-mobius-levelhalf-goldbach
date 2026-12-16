import GcdKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdMass
noncomputable section
open Finset Real Filter GcdKernel CoprimeKernel KernelSupport DivisorTail
open ArithmeticFunction (prodPrimeFactors_apply)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {a n X : ℕ}

theorem zeroOff (X a : ℕ) (hn : 0 < n) (h : ¬ n.primeFactors ⊆ a.primeFactors)
    (ha : 0 < a) : G X a n = 0 := by
  obtain ⟨p,hp,hb⟩ := not_subset.mp h
  have hh : ¬ p ∣ a := fun hv =>
    hb (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hv,ha.ne'⟩)
  rw [GcdKernel.G,prodPrimeFactors_apply hn.ne']
  exact prod_eq_zero hp (by rw [loc,if_neg hh])

theorem major (X : ℕ) (ha : 0 < a) (hn : 0 < n) :
    |G X a n| ≤ (n.gcd a:ℝ) ∧ |G X a n| ≤ a*|H a n| := by
  by_cases hs : n.primeFactors ⊆ a.primeFactors
  · have hh : H a n = 1 := by
      rw [H,prodPrimeFactors_apply hn.ne']
      exact prod_eq_one fun p hp => if_pos (Nat.mem_primeFactors.mp (hs hp)).2.1
    have ht : (∏ p ∈ n.primeFactors, p) ∣ n.gcd a :=
      Nat.dvd_gcd (Nat.prod_primeFactors_dvd n)
        (dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd a))
    have hb : |G X a n| ≤ (n.gcd a:ℝ) := by
      rw [GcdKernel.G,prodPrimeFactors_apply hn.ne',abs_prod]
      apply le_trans _ (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left a hn) ht))
      rw [Nat.cast_prod]
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [loc,if_pos (Nat.mem_primeFactors.mp (hs hp)).2.1,abs_le]
      split <;> constructor <;> linarith
    rw [hh,abs_one,mul_one]
    exact ⟨hb,hb.trans (Nat.cast_le.mpr (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)))⟩
  rw [zeroOff X a hn hs ha,abs_zero]
  exact ⟨by positivity,by positivity⟩

theorem column {r : ℕ} (hr : 0 < r) (u : ℕ) :
    ∑ n ∈ Icc 1 u, (if r ∣ n then (r:ℝ)/(n:ℝ) else 0) ≤ 1 + log u := by
  rw [← sum_filter,DivisorTail.multiples 0 u hr (fun n => (r:ℝ)/(n:ℝ)),Nat.zero_div,
    zero_add,Nat.Ico_succ_right]
  apply le_trans _ (KernelMass.harmonic_le (Nat.div_le_self u r))
  refine sum_le_sum fun k hk => le_of_eq ?_
  rw [Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

theorem finite (X u : ℕ) (ha : 0 < a) :
    ∑ n ∈ Icc 1 u, |GcdKernel.val X a n| ≤ tau a * (1 + log u) := by
  apply le_trans (b:=∑ n ∈ Icc 1 u, ∑ r ∈ a.divisors, if r ∣ n then (r:ℝ)/(n:ℝ) else 0)
  · refine sum_le_sum fun n hn => ?_
    have hm : n.gcd a ∈ a.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ha.ne'⟩
    apply le_trans _ (single_le_sum (f:=fun r => if r ∣ n then (r:ℝ)/(n:ℝ) else 0)
      (fun r _ => by dsimp only;split <;> positivity) hm)
    dsimp only
    rw [if_pos (Nat.gcd_dvd_left n a),GcdKernel.val,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact div_le_div_of_nonneg_right (major X ha (mem_Icc.mp hn).1).1 (Nat.cast_nonneg _)
  rw [sum_comm]
  apply (sum_le_sum fun r hr => column (Nat.pos_of_mem_divisors hr) u).trans
  rw [sum_const,nsmul_eq_mul,tau]

theorem tailPoint (X : ℕ) (ha : 0 < a) (hn : 0 < n) :
    |GcdKernel.val X a n| ≤ a * |H a n/(n:ℝ)| := by
  rw [GcdKernel.val,abs_div,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (major X ha hn).2 (abs_nonneg _)

end

#print axioms zeroOff
#print axioms major
#print axioms column
#print axioms finite
#print axioms tailPoint
end GoldbachZfcReduction.GcdMass
