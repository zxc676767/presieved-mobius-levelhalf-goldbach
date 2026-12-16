import KernelSeries

/- Normalize p = 2 explicitly. For p > 2 only prime divisors of X
   require a correction to the common product. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.EulerLocal
noncomputable section
open Finset CoprimeKernel KernelSeries
open ArithmeticFunction (prodPrimeFactors_apply)

def twin (p : ℕ) := 1 - 1 / ((p:ℝ)-1)^2
def correction (p : ℕ) := ((p:ℝ)-1)/((p:ℝ)-2)
def localSum (m p : ℕ) := ∑' e : ℕ, value m (p^e)
def oddSet (N : ℕ) := (Nat.primesBelow N).filter (fun p => 2 < p)
def twinProd (N : ℕ) := ∏ p ∈ oddSet N, twin p
def adjust (m : ℕ) := ∏ p ∈ m.primeFactors with 2 < p, correction p

theorem geometric (m : ℕ) {p : ℕ} (hp : p.Prime) :
    localSum m p = 1 + factor m p/((p:ℝ)-1) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr h0.le)
    (inv_lt_one_of_one_lt₀ h1)).mul_left (factor m p/(p:ℝ))
  have hv : ∀ i : ℕ, value m (p^(i+1)) = factor m p/(p:ℝ) * (p:ℝ)⁻¹^i := by
    intro i
    have hn := pow_ne_zero (i+1) hp.ne_zero
    rw [value,H,prodPrimeFactors_apply hn,Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp,
      prod_singleton,Nat.cast_pow,pow_succ',div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_pow]
    ring
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  have hh : value m (p^0) = 1 := by simp [value,H]
  simp only [sum_range_one,hh,add_sub_cancel_left,hv]
  convert hg using 1
  have ht : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp

theorem odd (m : ℕ) {p : ℕ} (hp : p.Prime) (ht : 2 < p) :
    localSum m p = twin p * (if p ∣ m then correction p else 1) := by
  have h : (2:ℝ) < p := by exact_mod_cast ht
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)-2 ≠ 0 := by linarith
  rw [geometric m hp,twin,correction,factor]
  split <;> field_simp <;> ring

theorem two {m : ℕ} (he : Even m) : localSum m 2 = 2 := by
  rw [geometric m Nat.prime_two,factor,if_pos (even_iff_two_dvd.mp he)]
  norm_num

theorem split_product {m N : ℕ} (hm : 0 < m) (he : Even m) (ht : 2 < N) (hn : m < N) :
    (∏ p ∈ Nat.primesBelow N, localSum m p) = 2*twinProd N*adjust m := by
  have h2 := Nat.mem_primesBelow.mpr ⟨ht,Nat.prime_two⟩
  have hs : (Nat.primesBelow N).erase 2 = oddSet N := by
    ext p
    rw [mem_erase,oddSet,mem_filter,Nat.mem_primesBelow]
    by_cases h : p.Prime
    · have := h.two_le
      simp only [h,and_true]
      omega
    · simp [h]
  have ha : (oddSet N).filter (fun p => p ∣ m) = m.primeFactors.filter (fun p => 2 < p) := by
    ext p
    rw [mem_filter,oddSet,mem_filter,Nat.mem_primesBelow,mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨h.1.1.2,h.2,hm.ne'⟩,h.1.2⟩,
      fun h => ⟨⟨⟨lt_of_le_of_lt (Nat.le_of_dvd hm h.1.2.1) hn,h.1.1⟩,h.2⟩,h.1.2.1⟩⟩
  rw [← mul_prod_erase _ _ h2,hs,two he,mul_assoc]
  congr 1
  unfold twinProd adjust
  rw [← ha,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  exact odd m (Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1) (mem_filter.mp hp).2

end

#print axioms geometric
#print axioms odd
#print axioms two
#print axioms split_product
end GoldbachZfcReduction.EulerLocal
