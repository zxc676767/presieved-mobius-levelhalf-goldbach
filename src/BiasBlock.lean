import BiasKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.BiasBlock
noncomputable section
open Finset Paper7Cut WeightedPan LevelHalf SquareCoordinates LogMoment BiasKernel ConductorBias
open ArithmeticFunction (moebius isMultiplicative_moebius)

def base (X a : ℕ) := -(moebius a:ℝ)*localFactor X (a^2)
def value (X t R Y a r : ℕ) := moment (rowCoeff X t R a) (Y/r) +
  partialSum (rowCoeff X t R a) (Y/r)*Real.log r
def offset (X t R Y a r : ℕ) := value X t R Y a r - moment (rowCoeff X t R a) Y

theorem atom {a b r : ℕ} (hr : r ∈ a.divisors) (hb : b.Coprime a) (hp : 1 ≤ b) (X t R : ℕ) :
    (moebius a:ℝ)*weight (b*r)*low X t R (a^2*b) =
    base X a * ((moebius r:ℝ)*(rowCoeff X t R a b*Real.log b+rowCoeff X t R a b*Real.log r)) := by
  have hc := hb.of_dvd_right (Nat.mem_divisors.mp hr).1
  rw [weight,isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (show 0 < b from hp).ne')
      (by exact_mod_cast (Nat.pos_of_mem_divisors hr).ne'),ConductorBias.low,SquareMain.factor hb]
  unfold base rowCoeff SquareMain.coeff
  ring

theorem row {a r : ℕ} (hr : r ∈ a.divisors) (X t R Y : ℕ) :
    (∑ b ∈ (Icc 1 (Y/r)).filter (fun b => b.Coprime a),
      (moebius a:ℝ)*weight (b*r)*low X t R (a^2*b)) =
      base X a * ((moebius r:ℝ)*value X t R Y a r) := by
  rw [sum_filter,value,moment,partialSum,sum_mul,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun b h => ?_
  by_cases hb : b.Coprime a
  · rw [if_pos hb]
    exact atom hr hb (mem_Icc.mp h).1 X t R
  · have hs : ¬ Nat.Coprime b (a*X) := fun he => hb (Nat.coprime_mul_iff_right.mp he).1
    simp [hb,rowCoeff,SquareMain.coeff,localFactor,hs]

theorem cancel {a : ℕ} (ha : 2 ≤ a) (X t R Y : ℕ) :
    block Y a (low X t R) =
      base X a * ∑ r ∈ a.divisors, (moebius r:ℝ)*offset X t R Y a r := by
  have hmu : (∑ r ∈ a.divisors, (moebius r:ℝ)) = 0 := by
    have h := sum_moebius_divisors a
    rw [if_neg (show a ≠ 1 by omega)] at h
    exact_mod_cast h
  rw [block_eq (show 0 < a by omega),sum_rows a Y
    (fun r b => (moebius a:ℝ)*weight (b*r)*low X t R (a^2*b))]
  simp only [offset,mul_sub,sum_sub_distrib,← sum_mul,hmu,zero_mul,sub_zero]
  rw [mul_sum]
  exact sum_congr rfl fun _ hr => row hr X t R Y

theorem base_bound {a : ℕ} (ha : 0 < a) (X : ℕ) : |base X a| ≤ (a:ℝ)⁻¹ := by
  have hm : |(moebius a:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=a))
  have hv : |localFactor X (a^2)| ≤ (a:ℝ)⁻¹ := by
    unfold localFactor
    split
    · rw [abs_of_nonneg (by positivity)]
      have ht : a ≤ Nat.totient (a^2) := by
        rw [SquareMain.totient_sq ha]
        exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr ha)
      simpa only [one_div] using one_div_le_one_div_of_le (by exact_mod_cast ha : (0:ℝ)<a)
        (by exact_mod_cast ht : (a:ℝ) ≤ Nat.totient (a^2))
    · simp
  rw [base,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hv

end

#print axioms atom
#print axioms row
#print axioms cancel
#print axioms base_bound
end GoldbachZfcReduction.BiasBlock
