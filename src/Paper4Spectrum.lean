import CollarArithmetic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Spectrum
noncomputable section
open Finset DirichletCharacter
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/- Positive-character convention. The coefficient multiplier uses χ(m)
   for the shift a₂ = m₁*m₂⁻¹*a₁, also with complex Mellin weights. -/
def hat (F : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∑ a, F a * χ a

omit [NeZero q] in
theorem inverse (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    conj (χ a) = χ ((a:ZMod q)⁻¹) := by
  have he : χ a * conj (χ a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm_eq_one]
    simp
  have hp : χ a ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact zero_ne_one he
  apply mul_left_cancel₀ hp
  rw [he,← map_mul,ZMod.inv_coe_unit,← Units.val_mul,mul_inv_cancel]
  simp

theorem orthogonal (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b)) =
      if a = b then (q.totient:ℂ) else 0 := by
  simp_rw [inverse]
  conv_lhs => arg 2; ext χ; rw [mul_comm]
  rw [sum_char_inv_mul_char_eq ℂ b.isUnit]
  simp only [← Units.ext_iff,eq_comm (a:=b)]

theorem synthesis (G : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ a * conj (hat G χ)) =
      (q.totient:ℂ) * conj (G a) := by
  simp only [hat,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b : (ZMod q)ˣ, (∑ χ : DirichletCharacter ℂ q, χ a * conj (χ b)) * conj (G b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by simp [orthogonal,ite_mul]

theorem parseval (F G : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, hat F χ * conj (hat G χ)) =
      (q.totient:ℂ) * ∑ a, F a * conj (G a) := by
  change (∑ χ : DirichletCharacter ℂ q, (∑ a, F a * χ a) * conj (hat G χ)) = _
  simp only [sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,synthesis]
  ring

theorem energy (F : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖hat F χ‖^2) = (q.totient:ℝ) * ∑ a, ‖F a‖^2 := by
  have e := parseval F F
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast] using e

theorem principal (F : (ZMod q)ˣ → ℂ) : hat F 1 = ∑ a, F a := by
  exact sum_congr rfl fun a _ => by rw [MulChar.one_apply a.isUnit,mul_one]

end

#print axioms inverse
#print axioms orthogonal
#print axioms synthesis
#print axioms parseval
#print axioms energy
#print axioms principal
end GoldbachZfcReduction.Paper4Spectrum
