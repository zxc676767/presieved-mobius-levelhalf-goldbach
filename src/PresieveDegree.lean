import DivisorDifference
import Mathlib.Algebra.Polynomial.Eval.Degree

/- Each prime lowers the binomial degree by one. This proves the vanishing
   for any real polynomial of smaller degree, including the constant term. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PresieveDegree
noncomputable section
open Finset ArithmeticFunction DivisorDifference

theorem binomial (z h : ℝ) (d : ℕ) :
    z^d-(z+h)^d = ∑ i ∈ range d, (-(h^(d-i)*(d.choose i:ℝ)))*z^i := by
  rw [add_pow,sum_range_succ,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one,mul_one]
  rw [show ∀ r : ℝ, z^d-(r+z^d) = -r by intro r; ring,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem linear {L : ℝ} {m d : ℕ} (c : ℕ → ℝ)
    (h : ∀ i < d, amp L m (fun z => z^i) = 0) :
    amp L m (fun z => ∑ i ∈ range d, c i * z^i) = 0 := by
  unfold amp
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hv := h i (mem_range.mp hi)
  calc
    _ = c i * amp L m (fun z => z^i) := by
      rw [amp,mul_sum]
      exact sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [hv,mul_zero]

theorem monomial (L : ℝ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (d : ℕ) (hd : d < s.card) :
    amp L (∏ q ∈ s, q) (fun z => z^d) = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty => simp at hd
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    rw [card_insert_of_not_mem hn] at hd
    rw [insert_prime hp ht hn]
    simp_rw [binomial]
    apply linear
    exact fun i hi => ih ht i (by omega)

theorem polynomial {m : ℕ} (L : ℝ) (P : Polynomial ℝ) (hm : Squarefree m)
    (h : P.natDegree < m.primeFactors.card) :
    amp L m (fun z => P.eval z) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply linear
  intro i hi
  have hv := monomial L m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) i
    (by omega)
  rwa [Nat.prod_primeFactors_of_squarefree hm] at hv

theorem one_minus {m d : ℕ} (L : ℝ) (hm : Squarefree m) (hd : d < m.primeFactors.card) :
    amp L m (fun z => 1-z^d) = 0 := by
  have hv := monomial L m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) d hd
  have h0 := monomial L m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) 0
    (by omega)
  rw [Nat.prod_primeFactors_of_squarefree hm] at hv h0
  unfold amp at *
  simp only [pow_zero] at h0
  simp only [mul_sub,sum_sub_distrib,hv,h0,sub_self]

end

#print axioms binomial
#print axioms linear
#print axioms monomial
#print axioms polynomial
#print axioms one_minus
end GoldbachZfcReduction.PresieveDegree
