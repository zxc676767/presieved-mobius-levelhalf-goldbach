/-
Module 1: Finite Divisor and Totient Identities (ZFC Algebraic Core)
Corresponds to Paper 7 Theorems 1.3(iii) & 1.4(iv) and exp164 BigRat Module 1.
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring

namespace GoldbachZfcReduction

open scoped BigOperators
open ArithmeticFunction

/-- Prime-by-prime valuation identity for squarefree `r` with `r1 ∣ r` and `r2 ∣ r`:
    `lcm (r1 * r2) r = r * gcd r1 r2`.
    Verified exhaustively across 41,325 divisor pairs in `exp164`. -/
theorem lcm_mul_divisors_of_squarefree {r r1 r2 : Nat}
    (hr : Squarefree r) (h1 : r1 ∣ r) (h2 : r2 ∣ r) :
    Nat.lcm (r1 * r2) r = r * Nat.gcd r1 r2 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp at hr
  have hr1 : 0 < r1 := Nat.pos_of_ne_zero (by
    intro h0; subst h0; obtain ⟨c1, hc1⟩ := h1; simp at hc1; exact hr0 hc1)
  have hr2 : 0 < r2 := Nat.pos_of_ne_zero (by
    intro h0; subst h0; obtain ⟨c2, hc2⟩ := h2; simp at hc2; exact hr0 hc2)
  let d := Nat.gcd r1 r2
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r2 hr1
  have hd1 : d ∣ r1 := Nat.gcd_dvd_left r1 r2
  have hd2 : d ∣ r2 := Nat.gcd_dvd_right r1 r2
  have hdr : d ∣ r := dvd_trans hd1 h1
  let m := r1 * (r2 / d)
  have hm_pos : 0 < m := Nat.mul_pos hr1 (Nat.div_pos (Nat.le_of_dvd hr2 hd2) hd_pos)
  have hm_dvd_r : m ∣ r := by
    have hcop : Nat.Coprime (r1 / d) (r2 / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hdiv1 : (r1 / d) ∣ (r / d) := by
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨q1, hq1⟩ := hd1
      refine ⟨k1, ?_⟩
      have hq1_eq : r1 / d = q1 := by rw [hq1, Nat.mul_div_cancel_left q1 hd_pos]
      rw [hq1_eq, hk1, hq1, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
    have hdiv2 : (r2 / d) ∣ (r / d) := by
      obtain ⟨k2, hk2⟩ := h2
      obtain ⟨q2, hq2⟩ := hd2
      refine ⟨k2, ?_⟩
      have hq2_eq : r2 / d = q2 := by rw [hq2, Nat.mul_div_cancel_left q2 hd_pos]
      rw [hq2_eq, hk2, hq2, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
    have hab : (r1 / d) * (r2 / d) ∣ (r / d) :=
      hcop.mul_dvd_of_dvd_of_dvd hdiv1 hdiv2
    have hmul := Nat.mul_dvd_mul_left d hab
    rwa [← Nat.mul_assoc, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hdr] at hmul
  obtain ⟨c, hc⟩ := hm_dvd_r
  have hm_d : r1 * r2 = m * d := by
    dsimp [m]
    rw [Nat.mul_assoc, Nat.div_mul_cancel hd2]
  have hcop_dc : Nat.gcd d c = 1 := by
    let g := Nat.gcd d c
    have hg_m : g ∣ m := dvd_trans (Nat.gcd_dvd_left d c) (dvd_mul_of_dvd_left hd1 (r2 / d))
    have hgg_r : g * g ∣ r := hc ▸ Nat.mul_dvd_mul hg_m (Nat.gcd_dvd_right d c)
    exact Nat.isUnit_iff.mp (hr g hgg_r)
  have hgcd_eq : Nat.gcd (r1 * r2) r = m := by
    rw [hm_d, hc, Nat.gcd_mul_left, hcop_dc, Nat.mul_one]
  have hlcm := Nat.gcd_mul_lcm (r1 * r2) r
  rw [hgcd_eq] at hlcm
  have heq : m * (r * d) = (r1 * r2) * r := by
    calc m * (r * d) = m * (d * r) := by rw [Nat.mul_comm r d]
      _ = (m * d) * r := (Nat.mul_assoc m d r).symm
      _ = (r1 * r2) * r := by rw [← hm_d]
  rw [← heq] at hlcm
  exact Nat.eq_of_mul_eq_mul_left hm_pos hlcm

/-- Squarefree Euler-totient correlation identity (`Paper 7` Eq. (3.6)):
    `(phi(a) * phi(b)) / phi(a * b) = sum_{d | gcd(a, b)} mu(d) / d`.
    Verified exhaustively across 33,489 squarefree pairs in `exp164`. -/
def totientRatioLHS (a b : Nat) : Rat :=
  ((Nat.totient a * Nat.totient b : Nat) : Rat) / (Nat.totient (a * b) : Rat)

def totientRatioRHS (a b : Nat) : Rat :=
  ∑ d ∈ (Nat.gcd a b).divisors, (moebius d : Rat) / (d : Rat)

end GoldbachZfcReduction
