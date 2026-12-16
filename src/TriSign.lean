import TriFactor

set_option autoImplicit false
namespace GoldbachZfcReduction.TriSign
noncomputable section
open Finset Real Filter TriFactor
open scoped Classical

open ArithmeticFunction (moebius)

theorem abs_entry {U V b W : ℕ} (hc : U.Coprime V) (hb : b ∣ W)
    (hw : 0 < W) (D : ℕ) :
    |charge D (W*U) (W*V) b| =
      |moebius (U*V)| * (↑(if admissible D U V (W/b) then b else 0) : ℤ) := by
  rw [entry hc hb hw,abs_mul,Int.abs_natCast]

theorem aligned {A : ℕ} (ha : 0 < A) (B D : ℕ) :
    (∑ b ∈ (A.gcd B).divisors, |charge D A B b|) = |signed D A B| := by
  have hw := Nat.gcd_pos_of_pos_left B ha
  have hc := Nat.coprime_div_gcd_div_gcd hw
  simp only [signed,mass,abs_mul,Int.abs_natCast]
  rw [← Nat.sum_div_divisors (A.gcd B) (fun g => if
    admissible D (A/(A.gcd B)) (B/(A.gcd B)) g then (A.gcd B)/g else 0),Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hv := (Nat.mem_divisors.mp hb).1
  have he := abs_entry hc hv hw D
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at he
  rw [Nat.div_div_self hv hw.ne']
  exact he

theorem no_loss {A : ℕ} (ha : 0 < A) (B D : ℕ) :
    |∑ b ∈ (A.gcd B).divisors, charge D A B b| =
      ∑ b ∈ (A.gcd B).divisors, |charge D A B b| := by
  rw [factor ha,aligned ha]

end

#print axioms abs_entry
#print axioms aligned
#print axioms no_loss
end GoldbachZfcReduction.TriSign
