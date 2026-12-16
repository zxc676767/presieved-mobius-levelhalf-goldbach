import Paper7Criterion

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Conductors
noncomputable section
open Finset Filter UniformTransfer Paper7Cut WeightedPan DeletedPowers DeletedEndpoints CompositeExcess SquareScales Paper7Series

open ArithmeticFunction (moebius moebius_eq_zero_of_not_squarefree)
open scoped Classical

def active (X D : ℕ) := (Icc 2 D).filter (fun r => Squarefree r ∧ Nat.Coprime r X)
def multiplier (r : ℕ) : ℝ := (moebius r:ℝ) * ∏ p ∈ r.primeFactors, ((p:ℝ)-2)⁻¹
def remainder (X : ℕ) (A : ℝ) := singular X *
  ∑ r ∈ active X (MovingScale.level X A), multiplier r * ConductorBias.bias X (X-2) r

theorem odd {X D r : ℕ} (he : Even X) (hr : r ∈ active X D) : Odd r := by
  have hc := (mem_filter.mp hr).2.2
  by_contra ho
  have hv := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
    (even_iff_two_dvd.mp he)
  rw [hc.gcd_eq_one] at hv
  norm_num at hv

theorem totient {r : ℕ} (hr : Squarefree r) :
    (r.totient:ℝ) = ∏ p ∈ r.primeFactors, ((p:ℝ)-1) := by
  have hv := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr,mul_comm r] at hv
  have hh := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) hv
  rw [hh,Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_lt.le,Nat.cast_one]

theorem factor {X r : ℕ} (hx : 0 < X) (hc : Nat.Coprime r X) (hr : Squarefree r)
    (ho : Odd r) :
    (r.totient:ℝ)⁻¹ * singular (r*X) =
      singular X * ∏ p ∈ r.primeFactors, ((p:ℝ)-2)⁻¹ := by
  have ht : ∀ p ∈ r.primeFactors, 2 < p := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    have := h1.two_le
    by_contra! hh
    rw [show p = 2 by omega] at h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
  have he : EulerLocal.adjust (r*X) = EulerLocal.adjust r * EulerLocal.adjust X := by
    unfold EulerLocal.adjust
    rw [Nat.primeFactors_mul hr.ne_zero hx.ne',filter_union,prod_union]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hc.disjoint_primeFactors
  have ha : (r.totient:ℝ)⁻¹ * EulerLocal.adjust r = ∏ p ∈ r.primeFactors, ((p:ℝ)-2)⁻¹ := by
    rw [totient hr,EulerLocal.adjust,filter_true_of_mem ht,← prod_inv_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h1 : (2:ℝ) < p := by exact_mod_cast ht p hp
    have h2 : (p:ℝ)-1 ≠ 0 := by linarith
    rw [EulerLocal.correction,← mul_div_assoc,inv_mul_cancel₀ h2,one_div]
  rw [singular,singular,he,← ha]
  ring

theorem identify {X : ℕ} (A : ℝ) (hx : 0 < X) (he : Even X) :
    Paper7Secondary.correction X A = remainder X A := by
  let D := MovingScale.level X A
  have hs : active X D ⊆ Icc 2 D := filter_subset _ _
  unfold Paper7Secondary.correction ConductorMain.secondary remainder
  rw [mul_sum,← sum_subset hs]
  · refine sum_congr rfl fun r hr => ?_
    obtain ⟨hf,hc⟩ := (mem_filter.mp hr).2
    have ht := factor hx hc hf (odd he hr)
    rw [ConductorMain.part,SquareMain.coeff,one_mul,LevelHalf.localFactor,if_pos hc,multiplier]
    linear_combination (ConductorBias.bias X (X-2) r * (moebius r:ℝ)) * ht
  · intro r hr hn
    unfold ConductorMain.part SquareMain.coeff LevelHalf.localFactor
    rw [one_mul]
    by_cases hc : Nat.Coprime r X
    · have hf : ¬ Squarefree r := fun h => hn (mem_filter.mpr ⟨hr,h,hc⟩)
      simp [moebius_eq_zero_of_not_squarefree hf]
    simp [hc]

theorem exact_criterion {A : ℝ} (ha : 0 < A) :
    Paper7Criterion.Saving A (fun X => R X - (X*singular X + signedSum X ⌊cap X A⌋₊)) ↔
      Paper7Criterion.Saving A (fun X => remainder X A) := by
  rw [Paper7Criterion.endpoint ha]
  constructor
  · rintro ⟨K,hk,h⟩
    refine ⟨K,hk,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with X ht hx
    intro he
    rw [← identify A hx he]
    exact ht he
  · rintro ⟨K,hk,h⟩
    refine ⟨K,hk,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with X ht hx
    intro he
    rw [identify A hx he]
    exact ht he

end

#print axioms odd
#print axioms totient
#print axioms factor
#print axioms identify
#print axioms exact_criterion
end GoldbachZfcReduction.Paper7Conductors
