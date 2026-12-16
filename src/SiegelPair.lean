import Paper7Siegel
import Mathlib.NumberTheory.LSeries.Positivity

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelPair
noncomputable section
open DirichletCharacter ArithmeticFunction TwistCoeffs Finset
open scoped ComplexOrder LSeries.notation

variable {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

def twistZ := (toArithmeticFunction (bare ψ)).pmul χ.zetaMul
def pair := χ.zetaMul * twistZ χ ψ

theorem mult : (pair χ ψ).IsMultiplicative :=
  χ.isMultiplicative_zetaMul.mul
    ((isMultiplicative_toArithmeticFunction ψ).pmul χ.isMultiplicative_zetaMul)

theorem zconv : (1 : ℕ → ℂ) ⍟ bare χ = ⇑χ.zetaMul := by
  rw [LSeries.one_convolution_eq_zeta_convolution,LSeries.convolution]
  have h : toArithmeticFunction (fun n => (ArithmeticFunction.zeta n : ℂ)) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext n
    cases n <;> simp [toArithmeticFunction,ArithmeticFunction.natCoe_apply]
  rw [h]
  rfl

theorem twist_eq :
    twistZ χ ψ = toArithmeticFunction (bare ψ) * toArithmeticFunction (bare ψ * bare χ) := by
  have he : bare ψ ⍟ (bare ψ * bare χ) = bare ψ * ⇑χ.zetaMul := by
    rw [← zconv]
    exact (show bare ψ ⍟ (bare ψ * bare χ) = (bare ψ * 1) ⍟ (bare ψ * bare χ)
      by rw [mul_one]).trans (ψ.mul_convolution_distrib _ _)
  ext n
  change twistZ χ ψ n = (bare ψ ⍟ (bare ψ * bare χ)) n
  rw [he,Pi.mul_apply,twistZ,pmul_apply]
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  simp [toArithmeticFunction,hn]

theorem symmetry : pair χ ψ = pair ψ χ := by
  rw [pair,pair,twist_eq,twist_eq,mul_comm (bare χ) (bare ψ)]
  unfold zetaMul bare
  ring

theorem local_sign {p : ℕ} (hp : p.Prime) (hc : χ^2 = 1)
    (he : 0 ≤ ψ p ∨ (ψ p = -1 ∧ χ p = -1)) (i : ℕ) :
    0 ≤ twistZ χ ψ (p^i) := by
  have hn := (pow_ne_zero i hp.ne_zero)
  rw [twistZ,pmul_apply]
  change 0 ≤ (toArithmeticFunction (fun n : ℕ => ψ n) (p^i)) * _
  rw [← ψ.apply_eq_toArithmeticFunction_apply hn,Nat.cast_pow,map_pow]
  rcases he with h|⟨h,h'⟩
  · exact mul_nonneg (pow_nonneg h _) (zetaMul_nonneg hc _)
  by_cases hi : Even i
  · rw [h,hi.neg_one_pow,one_mul]
    exact zetaMul_nonneg hc _
  simp only [zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and, ↓reduceIte,
    Nat.cast_pow,map_pow,h',neg_one_geom_sum,Nat.even_add_one,hi,not_false_eq_true,
    if_true,mul_zero,le_refl]

theorem local_pair {p : ℕ} (hp : p.Prime) (hc : χ^2 = 1)
    (he : 0 ≤ ψ p ∨ (ψ p = -1 ∧ χ p = -1)) (k : ℕ) :
    0 ≤ pair χ ψ (p^k) := by
  rw [pair,ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun d hd => mul_nonneg (zetaMul_nonneg hc _) ?_
  have hd' : d.2 ∣ p^k := ⟨d.1,by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hd'
  rw [hi]
  exact local_sign χ ψ hp hc he i

theorem nonneg (hc : χ^2 = 1) (hv : ψ^2 = 1) (n : ℕ) : 0 ≤ pair χ ψ n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [(mult χ ψ).multiplicative_factorization _ hn,Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_nonneg fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hv p with h|h|h
  · exact local_pair χ ψ hp' hc (.inl h.ge) _
  · exact local_pair χ ψ hp' hc (.inl (by rw [h]; exact zero_le_one)) _
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hc p with h'|h'|h'
  · rw [symmetry]
    exact local_pair ψ χ hp' hv (.inl h'.ge) _
  · rw [symmetry]
    exact local_pair ψ χ hp' hv (.inl (by rw [h']; exact zero_le_one)) _
  exact local_pair χ ψ hp' hc (.inr ⟨h,h'⟩) _

theorem sum_twist {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twistZ χ ψ) s := by
  rw [twist_eq,← LSeries.convolution]
  exact (bare_sum ψ hs).convolution (DirichletCharacter.LSeriesSummable_mul ψ (bare_sum χ hs))

theorem summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (pair χ ψ) s :=
  ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs) (sum_twist χ ψ hs)

theorem product {s : ℂ} (hs : 1 < s.re) :
    LSeries (pair χ ψ) s = riemannZeta s * LSeries (bare χ) s *
      (LSeries (bare ψ) s * LSeries (bare ψ * bare χ) s) := by
  rw [pair,LSeries_mul' (χ.LSeriesSummable_zetaMul hs) (sum_twist χ ψ hs),← zconv,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (bare_sum χ hs),
    LSeries_one_eq_riemannZeta hs,twist_eq,← LSeries.convolution]
  exact congrArg (_ * ·) (LSeries_convolution' (bare_sum ψ hs)
    (DirichletCharacter.LSeriesSummable_mul ψ (bare_sum χ hs)))

end

#print axioms mult
#print axioms zconv
#print axioms twist_eq
#print axioms symmetry
#print axioms local_sign
#print axioms local_pair
#print axioms nonneg
#print axioms sum_twist
#print axioms summable
#print axioms product
end GoldbachZfcReduction.SiegelPair
