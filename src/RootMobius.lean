import SquareFactors
import ProductSigns

set_option autoImplicit false
namespace GoldbachZfcReduction.RootMobius
noncomputable section
open Finset Real SquareFactors ProductSigns
open ArithmeticFunction (moebius moebius_apply_of_squarefree moebius_eq_zero_of_not_squarefree)
open scoped Classical

variable {d X a : ℕ}

theorem roots (hd : 0 < d) (hx : d ≤ X) :
    ((Icc 1 X).filter fun a => a^2 ∣ d) = squareRoots d := by
  ext a
  rw [mem_filter,mem_Icc,roots_iff hd]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have he := Nat.dvd_of_pow_dvd (by decide) h
  exact ⟨Nat.pos_of_dvd_of_pos he hd,(Nat.le_of_dvd hd he).trans hx⟩

theorem indicator (hd : 0 < d) (hx : d ≤ X) :
    (∑ a ∈ Icc 1 X, if a^2 ∣ d then (moebius a:ℝ) else 0) =
      if Squarefree d then 1 else 0 := by
  obtain ⟨b,_,he,hb⟩ := roots_principal hd
  rw [← sum_filter,roots hd hx,he]
  simp only [hb]
  have h := sum_moebius_divisors b
  split <;> rename_i hh
  · rw [if_pos hh] at h;exact_mod_cast h
  · rw [if_neg hh] at h;exact_mod_cast h

theorem strip (hd : 0 < d) (ha : a^2 ∣ d) :
    signAt (d/a^2) = signAt d := by
  have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_pow_dvd (by decide) ha) hd
  have h := times (a^2) (d/a^2)
  rw [Nat.mul_div_cancel' ha,show signAt (a^2) = 1 by rw [sq,times,square hp],one_mul] at h
  exact h.symm

theorem expand (hd : 0 < d) (hx : d ≤ X) :
    -(moebius d:ℝ) = ∑ a ∈ Icc 1 X, if a^2 ∣ d then
      -(moebius a:ℝ) * signAt (d/a^2) else 0 := by
  have hs : -(moebius d:ℝ) =
      -(∑ a ∈ Icc 1 X, if a^2 ∣ d then (moebius a:ℝ) else 0) * signAt d := by
    rw [indicator hd hx]
    by_cases hf : Squarefree d
    · rw [if_pos hf,moebius_apply_of_squarefree hf,signAt,if_neg hd.ne']
      push_cast
      ring
    simp [hf,moebius_eq_zero_of_not_squarefree hf]
  rw [hs,← sum_neg_distrib,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a^2 ∣ d
  · rw [if_pos ha,if_pos ha,strip hd ha]
  simp [ha]

end

#print axioms roots
#print axioms indicator
#print axioms strip
#print axioms expand
end GoldbachZfcReduction.RootMobius
