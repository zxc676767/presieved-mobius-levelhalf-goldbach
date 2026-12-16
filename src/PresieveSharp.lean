import PresieveDegree

/- Equality at the degree threshold leaves a factorial term. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PresieveSharp
noncomputable section
open Finset ArithmeticFunction DivisorDifference PresieveDegree

theorem leading (L : ℝ) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    amp L (∏ p ∈ s, p) (fun z => z^s.card) =
      (-1:ℝ)^s.card * (s.card.factorial:ℝ) * ∏ p ∈ s, x L p := by
  induction s using Finset.induction_on with
  | empty => simp [amp]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    let m := ∏ q ∈ s, q
    let c : ℕ → ℝ := fun i => -(x L p^(s.card+1-i)*((s.card+1).choose i:ℝ))
    have h0 : amp L m (fun z => ∑ i ∈ range s.card, c i*z^i) = 0 :=
      linear c (fun i hi => monomial L s ht i hi)
    have he : amp L m (fun z => z^(s.card+1)-(z+x L p)^(s.card+1)) =
        c s.card * amp L m (fun z => z^s.card) := by
      simp_rw [binomial]
      change amp L m (fun z => ∑ i ∈ range (s.card+1), c i*z^i) = _
      simp_rw [sum_range_succ]
      unfold amp at h0 ⊢
      simp only [mul_add,sum_add_distrib,h0,zero_add]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have hc : c s.card = -(x L p*((s.card:ℝ)+1)) := by
      simp [c,Nat.choose_succ_self_right]
    rw [card_insert_of_not_mem hn,insert_prime hp ht hn,he,hc,prod_insert hn]
    unfold m
    rw [ih ht,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

theorem threshold {m : ℕ} (hm : Squarefree m) (L : ℝ) :
    amp L m (fun z => z^m.primeFactors.card) =
      (-1:ℝ)^m.primeFactors.card * (m.primeFactors.card.factorial:ℝ) *
      ∏ p ∈ m.primeFactors, x L p := by
  have h := leading L m.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rwa [Nat.prod_primeFactors_of_squarefree hm] at h

theorem nonzero {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m) {L : ℝ} (hl : L ≠ 0) :
    amp L m (fun z => 1-z^m.primeFactors.card) ≠ 0 := by
  have hv := threshold hm L
  have hn := Nat.nonempty_primeFactors.mpr hm1
  have h0 := monomial L m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) 0
    (card_pos.mpr hn)
  rw [Nat.prod_primeFactors_of_squarefree hm] at h0
  have hp : (∏ p ∈ m.primeFactors, x L p) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p h
    have h1 := (Nat.prime_of_mem_primeFactors h).one_lt
    exact div_ne_zero (Real.log_pos (by exact_mod_cast h1 : (1:ℝ) < p)).ne' hl
  have hf : (m.primeFactors.card.factorial:ℝ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero _
  unfold amp at *
  simp only [pow_zero] at h0
  simp only [mul_sub,sum_sub_distrib,hv,h0,zero_sub,neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hf) hp

end

#print axioms leading
#print axioms threshold
#print axioms nonzero
end GoldbachZfcReduction.PresieveSharp
