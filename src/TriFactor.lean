import LineKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.TriFactor
noncomputable section
open Finset Real Filter LineKernel
open scoped Classical

open ArithmeticFunction (moebius)

def admissible (D U V g : ℕ) := D < g*U ∧ Squarefree g ∧ g.Coprime (U*V)

def mass (D W U V : ℕ) : ℕ :=
  ∑ g ∈ W.divisors, if admissible D U V g then W/g else 0

def signed (D A B : ℕ) : ℤ :=
  let W := A.gcd B
  moebius (A/W*(B/W)) * (mass D W (A/W) (B/W) : ℤ)

def charge (D A B b : ℕ) : ℤ :=
  if D < A/b then (b:ℤ) * (moebius (A/b) * moebius (B/b)) else 0

variable {A B W U V b : ℕ}

theorem scale (hb : b ∣ W) (hw : 0 < W) (U : ℕ) :
    (W*U)/b = (W/b)*U := by
  have hp := Nat.pos_of_dvd_of_pos hb hw
  exact (congrArg (fun n => n/b)
    (show W*U = b*((W/b)*U) by rw [← mul_assoc,Nat.mul_div_cancel' hb])).trans
      (Nat.mul_div_cancel_left _ hp)

theorem entry (hc : U.Coprime V) (hb : b ∣ W) (hw : 0 < W) (D : ℕ) :
    charge D (W*U) (W*V) b =
      moebius (U*V) * (↑(if admissible D U V (W/b) then b else 0) : ℤ) := by
  rw [charge,scale hb hw,scale hb hw,LineKernel.cancel hc]
  unfold admissible
  split_ifs <;> first | (exfalso;tauto) | (push_cast;ring)

theorem factor (ha : 0 < A) (B D : ℕ) :
    (∑ b ∈ (A.gcd B).divisors, charge D A B b) = signed D A B := by
  have hw := Nat.gcd_pos_of_pos_left B ha
  have hc := Nat.coprime_div_gcd_div_gcd hw
  simp only [signed,mass]
  rw [← Nat.sum_div_divisors (A.gcd B) (fun g => if
    admissible D (A/(A.gcd B)) (B/(A.gcd B)) g then (A.gcd B)/g else 0),Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hv := (Nat.mem_divisors.mp hb).1
  have he := entry hc hv hw D
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at he
  rw [Nat.div_div_self hv hw.ne']
  exact he

end

#print axioms scale
#print axioms entry
#print axioms factor
end GoldbachZfcReduction.TriFactor
