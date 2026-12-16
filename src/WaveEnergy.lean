import FrequencyGrid
import Mathlib.Analysis.SpecialFunctions.Integrals

/- A full-circle identity for the same frequencies used by the deletion law. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.WaveEnergy
noncomputable section
open Finset Real PairDeletion ReflectionWave
open scoped ComplexConjugate
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem char_integral (n m : ℕ) :
    (∫ t in (0:ℝ)..1, phase (n*t)*conj (phase (m*t))) = if n=m then 1 else 0 := by
  by_cases h : n=m
  · subst n
    simp_rw [Complex.mul_conj',modulus]
    simp
  rw [if_neg h]
  let c : ℂ := ((n:ℂ)-m)*(2*π*Complex.I)
  have hc : c ≠ 0 := by
    have h1 : (n:ℂ) ≠ m := by exact_mod_cast h
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
  have he : Complex.exp c = 1 := by
    simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
  have hv : ∀ t : ℝ, phase (n*t)*conj (phase (m*t)) = Complex.exp (c*t) := by
    intro t
    rw [ReflectionWave.neg,ReflectionWave.add,phase]
    unfold c
    push_cast
    ring_nf
  simp_rw [hv]
  rw [integral_exp_mul_complex hc]
  simp [he]

theorem continuous_phase (n : ℕ) : Continuous (fun t : ℝ => phase (n*t)) := by
  unfold phase
  fun_prop

theorem continuous_wave (X : ℕ) (b : ℕ → ℝ) : Continuous (wave X b) := by
  exact continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_phase n)

theorem term (n m : ℕ) (a b : ℝ) :
    (∫ t in (0:ℝ)..1, ((a:ℂ)*phase (n*t))*conj ((b:ℂ)*phase (m*t))) =
      if n=m then (a:ℂ)*b else 0 := by
  have he : ∀ t : ℝ, ((a:ℂ)*phase (n*t))*conj ((b:ℂ)*phase (m*t)) =
      ((a:ℂ)*b)*(phase (n*t)*conj (phase (m*t))) := by
    intro t
    rw [map_mul,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, char_integral]
  split <;> simp

theorem energy (X : ℕ) (b : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖wave X b t‖^2) = ∑ n ∈ domain X, (b n)^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',wave,map_sum,sum_mul]
  simp only [mul_sum]
  let F := fun (n m : ℕ) (t : ℝ) => ((b n:ℂ)*phase (n*t))*conj ((b m:ℂ)*phase (m*t))
  have ht : ∀ n m, Continuous (F n m) := by
    intro n m
    unfold F
    exact (continuous_const.mul (continuous_phase n)).mul
      ((continuous_const.mul (continuous_phase m)).star)
  rw [intervalIntegral.integral_finset_sum (f:=fun n t => ∑ m ∈ domain X, F n m t)
    (fun n _ => (continuous_finset_sum _ (fun m _ => ht n m)).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finset_sum (f:=F n) (fun m _ => (ht n m).intervalIntegrable _ _)]
  simp only [F,term,sum_ite_eq,if_pos hn,Complex.ofReal_pow,Complex.ofReal_mul,sq]

def original (X : ℕ) (w : ℕ → ℝ) := wave X (fun n => vonMangoldt n*w n)

theorem original_energy {X : ℕ} (hx : 2 ≤ X) (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    (∫ t in (0:ℝ)..1, ‖original X w t‖^2) ≤ 4*log 2*X*log X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1≤X))
  unfold original
  rw [energy]
  apply le_trans (b := ∑ n ∈ domain X, vonMangoldt n * log X)
  · refine sum_le_sum fun n hn => ?_
    have hb := ProperMass.log_bound (inside.mp hn).1 (inside.mp hn).2.le
    have he := mul_le_of_le_one_right (vonMangoldt_nonneg (n:=n)) (hw n)
    rw [← sq_abs,abs_mul,abs_of_nonneg vonMangoldt_nonneg,sq]
    exact mul_le_mul he (he.trans hb) (mul_nonneg vonMangoldt_nonneg (abs_nonneg _)) vonMangoldt_nonneg
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  apply le_trans _ (ChebyshevBudget.chebyshev X)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  exact fun _ h => mem_Icc.mpr ⟨(inside.mp h).1,(inside.mp h).2.le⟩

end

#print axioms char_integral
#print axioms continuous_phase
#print axioms continuous_wave
#print axioms term
#print axioms energy
#print axioms original_energy
end GoldbachZfcReduction.WaveEnergy
