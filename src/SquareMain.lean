import LogMoment

/- Cancel a common finite reference value. This avoids differentiating a
   Dirichlet series at the boundary and works for even and odd X alike. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareMain
noncomputable section
open Finset Paper7Cut WeightedPan LevelHalf SquareCoordinates SquareProgressions LogMoment
open ArithmeticFunction (moebius isMultiplicative_moebius)

def coeff (X a b : ℕ) := (moebius b:ℝ)*localFactor (a*X) b
def pref (X a : ℕ) := -(moebius a:ℝ)*((X-2:ℕ):ℝ)*localFactor X (a^2)
def raw (X Y a r : ℕ) := moment (coeff X a) (Y/r) + partialSum (coeff X a) (Y/r)*Real.log r
def shift (X Y a r : ℕ) := raw X Y a r - moment (coeff X a) Y

theorem factor {a b : ℕ} (hb : b.Coprime a) (X : ℕ) :
    localFactor X (a^2*b) = localFactor X (a^2)*localFactor (a*X) b := by
  have he := hb.symm.pow_left 2
  unfold localFactor
  by_cases hc : Nat.Coprime (a^2*b) X
  · obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [if_pos hc,if_pos h1,if_pos (Nat.coprime_mul_iff_right.mpr ⟨hb,h2⟩),
      Nat.totient_mul he,Nat.cast_mul,mul_inv]
  · rw [if_neg hc]
    by_cases h1 : Nat.Coprime (a^2) X
    · have hn : ¬ Nat.Coprime b (a*X) := fun h =>
        hc (Nat.coprime_mul_iff_left.mpr ⟨h1,(Nat.coprime_mul_iff_right.mp h).2⟩)
      rw [if_neg hn,mul_zero]
    · rw [if_neg h1,zero_mul]

theorem atom {a b r : ℕ} (hr : r ∈ a.divisors) (hb : b.Coprime a) (hp : 1 ≤ b) (X : ℕ) :
    (moebius a:ℝ)*weight (b*r)*model X (a^2*b) =
    pref X a * ((moebius r:ℝ)*(coeff X a b*Real.log b+coeff X a b*Real.log r)) := by
  have hc := hb.of_dvd_right (Nat.mem_divisors.mp hr).1
  rw [weight,isMultiplicative_moebius.map_mul_of_coprime hc,Int.cast_mul,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (show 0 < b from hp).ne')
      (by exact_mod_cast (Nat.pos_of_mem_divisors hr).ne'),model,factor hb]
  unfold pref coeff
  ring

theorem row {a r : ℕ} (hr : r ∈ a.divisors) (X Y : ℕ) :
    (∑ b ∈ (Icc 1 (Y/r)).filter (fun b => b.Coprime a),
      (moebius a:ℝ)*weight (b*r)*model X (a^2*b)) =
      pref X a * ((moebius r:ℝ)*raw X Y a r) := by
  rw [sum_filter,raw,moment,partialSum,sum_mul,← sum_add_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun b h => ?_
  by_cases hb : b.Coprime a
  · rw [if_pos hb]
    exact atom hr hb (mem_Icc.mp h).1 X
  · have hs : ¬ Nat.Coprime b (a*X) := fun he => hb (Nat.coprime_mul_iff_right.mp he).1
    simp [hb,coeff,localFactor,hs]

theorem cancel {a : ℕ} (ha : 2 ≤ a) (X Y : ℕ) :
    block Y a (model X) =
      pref X a * ∑ r ∈ a.divisors, (moebius r:ℝ)*shift X Y a r := by
  have hmu : (∑ r ∈ a.divisors, (moebius r:ℝ)) = 0 := by
    have h := sum_moebius_divisors a
    rw [if_neg (show a ≠ 1 by omega)] at h
    exact_mod_cast h
  rw [block_eq (show 0 < a by omega),sum_rows a Y
    (fun r b => (moebius a:ℝ)*weight (b*r)*model X (a^2*b))]
  simp only [shift,mul_sub,sum_sub_distrib,← sum_mul,hmu,zero_mul,sub_zero]
  rw [mul_sum]
  exact sum_congr rfl fun _ hr => row hr X Y

theorem totient_sq {a : ℕ} (ha : 0 < a) :
    Nat.totient (a^2) = a*Nat.totient a := by
  have he := Nat.totient_gcd_mul_totient_mul a a
  rw [Nat.gcd_self] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ha)
  rw [sq,he]
  ring

theorem pref_bound {a : ℕ} (ha : 0 < a) (X : ℕ) : |pref X a| ≤ (X:ℝ)*(a:ℝ)⁻¹ := by
  have hm : |(moebius a:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=a))
  have hu : ((X-2:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.sub_le X 2
  have hv : |localFactor X (a^2)| ≤ (a:ℝ)⁻¹ := by
    unfold localFactor
    split
    · rw [abs_of_nonneg (by positivity)]
      have ht : a ≤ Nat.totient (a^2) := by
        rw [totient_sq ha]
        exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr ha)
      simpa only [one_div] using one_div_le_one_div_of_le (by exact_mod_cast ha : (0:ℝ)<a)
        (by exact_mod_cast ht : (a:ℝ) ≤ Nat.totient (a^2))
    · simp
  rw [pref,abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (X-2))]
  exact mul_le_mul ((mul_le_of_le_one_left (Nat.cast_nonneg _) hm).trans hu)
    hv (abs_nonneg _) (Nat.cast_nonneg _)

end

#print axioms factor
#print axioms atom
#print axioms row
#print axioms cancel
#print axioms totient_sq
#print axioms pref_bound
end GoldbachZfcReduction.SquareMain
