import ConductorTail

set_option autoImplicit false
namespace GoldbachZfcReduction.BiasKernel
noncomputable section
open Finset SquareMain LogMoment LevelHalf ConductorBias
open ArithmeticFunction (moebius isMultiplicative_moebius moebius_eq_zero_of_not_squarefree)

def extra (a r : ℕ) := r / Nat.gcd r (a^2)
def rowCoeff (X t R a b : ℕ) :=
  coeff X a b * ∑ r ∈ Icc 1 R, if r ∣ a^2*b then bias X t r else 0

theorem extra_limits (a : ℕ) {r : ℕ} (hr : 0 < r) : 1 ≤ extra a r ∧ extra a r ≤ r := by
  have hp := Nat.gcd_pos_of_pos_left (a^2) hr
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ hr) hp,Nat.div_le_self _ _⟩

theorem divides (a b : ℕ) {r : ℕ} (hr : 0 < r) : r ∣ a^2*b ↔ extra a r ∣ b := by
  have hp := Nat.gcd_pos_of_pos_left (a^2) hr
  have he : r ∣ a^2*b ↔ extra a r ∣ (a^2/Nat.gcd r (a^2))*b := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hp,extra,← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact he.trans ⟨(Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

theorem product (X a j k : ℕ) :
    coeff X a (j*k) = coeff X a k * coeff X (k*a) j := by
  by_cases h : j.Coprime k
  · rw [coeff,coeff,coeff,isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]
    unfold localFactor
    simp only [Nat.coprime_mul_iff_left,mul_assoc k a X,Nat.coprime_mul_iff_right (k:=j) (m:=k),
      Nat.totient_mul h,Nat.cast_mul,mul_inv]
    split_ifs <;> first | ring1 | tauto
  · have hz := moebius_eq_zero_of_not_squarefree (n:=j*k)
      (fun h' => h (Nat.coprime_of_squarefree_mul h'))
    have he : ¬ j.Coprime (k*a*X) := by
      rw [mul_assoc,Nat.coprime_mul_iff_right]
      exact fun h' => h h'.1
    simp [coeff,localFactor,hz,he]

theorem bound (X a : ℕ) {k : ℕ} (hk : 0 < k) : |coeff X a k| ≤ 1 := by
  have h : |(moebius k:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [coeff,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans ?_
  unfold localFactor
  split
  · rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hk)
  · simp

theorem slice (X a u : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ b ∈ Icc 1 u, if r ∣ a^2*b then coeff X a b else 0) =
      coeff X a (extra a r) * Paper7Square.plain (extra a r*a*X) (u/extra a r) := by
  simp only [divides a _ hr]
  rw [← sum_filter,DivisorTail.multiples 0 u (extra_limits a hr).1,
    Nat.zero_div,zero_add,Nat.Ico_succ_right,← Paper7Square.plain_eq,partialSum,mul_sum]
  exact sum_congr rfl fun j _ => product X a j _

/-- One real bias for each conductor is retained across all moduli it divides. -/
theorem identity (X t R a u : ℕ) :
    partialSum (rowCoeff X t R a) u =
      ∑ r ∈ Icc 1 R, bias X t r * (coeff X a (extra a r) *
        Paper7Square.plain (extra a r*a*X) (u/extra a r)) := by
  simp only [partialSum,rowCoeff,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [← slice X a u (mem_Icc.mp hr).1,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split <;> ring

end

#print axioms extra_limits
#print axioms divides
#print axioms product
#print axioms bound
#print axioms slice
#print axioms identity
end GoldbachZfcReduction.BiasKernel
