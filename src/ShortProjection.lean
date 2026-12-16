import SievePolynomial

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortProjection
noncomputable section
open Finset WaveEnergy ReflectionWave SievePolynomial
open scoped ComplexConjugate

def F (s : Finset ℕ) (a : ℕ → ℝ) := poly s (fun i => (a i:ℂ))

def row (s t : Finset ℕ) (b c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ s, b m * (if n+m ∈ t then c (n+m) else 0)

theorem continuousF (s : Finset ℕ) (a : ℕ → ℝ) : Continuous (F s a) := cont _ _

theorem energy (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ α in (0:ℝ)..1, ‖F s a α‖^2) = ∑ i ∈ s, (a i)^2 := by
  simp only [F,parseval,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem pick (t : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∫ α in (0:ℝ)..1, phase (k*α) * conj (F t c α)) =
    ((if k ∈ t then c k else 0 : ℝ):ℂ) := by
  simp only [F,poly,map_sum,mul_sum]
  rw [intervalIntegral.integral_finset_sum (f:=fun j α =>
    phase (k*α)*conj ((c j:ℂ)*phase (j*α))) (fun j _ =>
    ((continuous_phase k).mul ((continuous_const.mul (continuous_phase j)).star)).intervalIntegrable _ _)]
  have h := fun j => SievePolynomial.term k j 1 (c j)
  simp only [one_mul,Complex.conj_ofReal] at h
  simp only [h,sum_ite_eq,apply_ite Complex.ofReal,Complex.ofReal_zero]

theorem inner (s t : Finset ℕ) (b c : ℕ → ℝ) (n : ℕ) :
    (∫ α in (0:ℝ)..1, phase (n*α) * F s b α * conj (F t c α)) = (row s t b c n : ℂ) := by
  have he : ∀ α, phase (n*α) * F s b α * conj (F t c α) =
      ∑ m ∈ s, (b m:ℂ) * (phase ((↑(n+m:ℕ):ℝ)*α)*conj (F t c α)) := by
    intro α
    rw [F,poly,mul_sum,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.cast_add,add_mul,← ReflectionWave.add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f:=fun m α =>
    (b m:ℂ) * (phase ((↑(n+m:ℕ):ℝ)*α)*conj (F t c α))) (fun m _ =>
    (continuous_const.mul ((continuous_phase (n+m)).mul (continuousF t c).star)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,pick]
  simp only [row,Complex.ofReal_sum,Complex.ofReal_mul]

theorem pairing (u s t : Finset ℕ) (a b c : ℕ → ℝ) :
    (∫ α in (0:ℝ)..1, F u a α * F s b α * conj (F t c α)) =
    ((∑ n ∈ u, a n * row s t b c n : ℝ):ℂ) := by
  have he : ∀ α, F u a α * F s b α * conj (F t c α) =
      ∑ n ∈ u, (a n:ℂ) * (phase (n*α) * F s b α * conj (F t c α)) := by
    intro α
    rw [F,poly,sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f:=fun n α =>
    (a n:ℂ) * (phase (n*α) * F s b α * conj (F t c α))) (fun n _ =>
    (continuous_const.mul (((continuous_phase n).mul (continuousF s b)).mul
      (continuousF t c).star)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,inner]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

theorem bessel (u s t : Finset ℕ) (b c : ℕ → ℝ) :
    (∑ n ∈ u, (row s t b c n)^2) ≤
      ∫ α in (0:ℝ)..1, ‖F s b α‖^2 * ‖F t c α‖^2 := by
  let a := row s t b c
  let G := fun α => F u a α * F s b α * conj (F t c α)
  have hg : Continuous G := ((continuousF _ _).mul (continuousF _ _)).mul (continuousF _ _).star
  have hx := ((continuousF u a).norm.pow 2).intervalIntegrable (0:ℝ) 1
    (μ:=MeasureTheory.volume)
  have hy := (((continuousF s b).norm.pow 2).mul ((continuousF t c).norm.pow 2)).intervalIntegrable
    (0:ℝ) 1 (μ:=MeasureTheory.volume)
  have he := pairing u s t a b c
  change (∫ α in (0:ℝ)..1, G α) = ((∑ n ∈ u, a n*a n : ℝ):ℂ) at he
  simp only [← sq] at he
  have hu : 2 * ‖∫ α in (0:ℝ)..1, G α‖ ≤
      ∫ α in (0:ℝ)..1, ‖F u a α‖^2 + ‖F s b α‖^2 * ‖F t c α‖^2 := by
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
      (f:=G) zero_le_one) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hg.norm).intervalIntegrable _ _) (hx.add hy) ?_
    intro α _
    simp only [G,norm_mul,RCLike.norm_conj]
    nlinarith [sq_nonneg (‖F u a α‖ - ‖F s b α‖*‖F t c α‖)]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun i _ => sq_nonneg (a i)),
    intervalIntegral.integral_add hx hy,energy] at hu
  change (∑ n ∈ u, (a n)^2) ≤ _
  linarith

end

#print axioms continuousF
#print axioms energy
#print axioms pick
#print axioms inner
#print axioms pairing
#print axioms bessel
end GoldbachZfcReduction.ShortProjection
