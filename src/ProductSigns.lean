import ProductPoint

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductSigns
noncomputable section
open Finset Real Paper7Cut RoughTail
open ArithmeticFunction (moebius cardFactors cardFactors_apply_prime cardFactors_mul
  moebius_apply_of_squarefree moebius_eq_zero_of_not_squarefree)
open scoped Classical

/-- Liouville with a zero value at zero. -/
def signAt (n : ℕ) : ℝ := if n = 0 then 0 else (-1:ℝ)^cardFactors n

theorem times (m n : ℕ) : signAt (m*n) = signAt m * signAt n := by
  by_cases hm : m=0
  · simp [hm,signAt]
  by_cases hn : n=0
  · simp [hn,signAt]
  simp only [signAt,if_neg hm,if_neg hn,if_neg (mul_ne_zero hm hn),cardFactors_mul hm hn,pow_add]

theorem square {n : ℕ} (hn : 0 < n) : signAt n * signAt n = 1 := by
  rw [signAt,if_neg hn.ne',← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem primes {p m : ℕ} (hp : p.Prime) (hm : m.Prime) : signAt (p*m) = 1 := by
  rw [times,signAt,signAt,if_neg hp.ne_zero,if_neg hm.ne_zero,
    cardFactors_apply_prime hp,cardFactors_apply_prime hm]
  norm_num

theorem complement {n d : ℕ} (hd : d ∈ n.divisors) (hs : Squarefree d) :
    (moebius d:ℝ) = signAt n * signAt (n/d) := by
  have hp := Nat.pos_of_mem_divisors hd
  have he : d*(n/d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hn : 0 < n/d := by
    have hh := (Nat.mem_divisors.mp hd).2
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
    exact hh he.symm
  have hu := times d (n/d)
  rw [he] at hu
  rw [hu,mul_assoc,square hn,mul_one,signAt,if_neg hp.ne',moebius_apply_of_squarefree hs]
  norm_cast

def kernel (n D : ℕ) :=
  ∑ d ∈ n.divisors.filter (fun d => D < d ∧ Squarefree d), -(signAt (n/d)*log d)

theorem factor (n D : ℕ) : highPart n D = signAt n * kernel n D := by
  rw [highPart,kernel,mul_sum,sum_filter,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases ht : D < d
  · by_cases hs : Squarefree d
    · rw [if_pos ht,if_pos ⟨ht,hs⟩,weight,complement hd hs]; ring
    simp [ht,hs,weight,moebius_eq_zero_of_not_squarefree hs]
  simp [ht]

end

#print axioms times
#print axioms square
#print axioms primes
#print axioms complement
#print axioms factor
end GoldbachZfcReduction.ProductSigns
