import TriSign

set_option autoImplicit false
namespace GoldbachZfcReduction.TriParity
noncomputable section
open Finset Real Filter TriFactor
open scoped Classical

open ArithmeticFunction (cardFactors cardFactors_mul moebius moebius_apply_of_squarefree
  moebius_eq_zero_of_not_squarefree)

def liou (n : ℕ) : ℤ := (-1)^cardFactors n

def amplitude (D A B : ℕ) : ℕ :=
  let W := A.gcd B
  let U := A/W
  let V := B/W
  if Squarefree (U*V) then mass D W U V else 0

theorem unit (n : ℕ) : |liou n| = 1 := by
  simp [liou,abs_pow]

theorem mult {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    liou (a*b) = liou a * liou b := by
  rw [liou,liou,liou,cardFactors_mul ha.ne' hb.ne',pow_add]

theorem remove {W U V : ℕ} (ha : 0 < W) (hu : 0 < U) (hv : 0 < V) :
    liou (W*U) * liou (W*V) = liou (U*V) := by
  have hs : liou W * liou W = 1 := by
    rw [← sq,← sq_abs,unit,one_pow]
  rw [mult ha hu,mult ha hv,mul_mul_mul_comm,hs,one_mul,← mult hu hv]

theorem endpoint {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (D : ℕ) :
    signed D A B = liou A * liou B * (amplitude D A B:ℤ) := by
  have hw := Nat.gcd_pos_of_pos_left B ha
  have hu := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A B)) ha
  have hv := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A B)) hb
  have he := remove hw hu hv
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at he
  simp only [signed,amplitude,he]
  split
  · rename_i hs
    rw [moebius_apply_of_squarefree hs]
    rfl
  · rename_i hn
    simp [moebius_eq_zero_of_not_squarefree hn]

theorem absolute {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (D : ℕ) :
    |signed D A B| = (amplitude D A B:ℤ) := by
  rw [endpoint ha hb,abs_mul,abs_mul,unit,unit,Int.abs_natCast,one_mul,one_mul]

end

#print axioms unit
#print axioms mult
#print axioms remove
#print axioms endpoint
#print axioms absolute
end GoldbachZfcReduction.TriParity
