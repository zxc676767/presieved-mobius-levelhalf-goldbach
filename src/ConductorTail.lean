import ConductorBias

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorTail
noncomputable section
open Finset Filter BVConductor ConductorBias UniformTransfer SquareScales BVMean

def tailWeight (X R r : ℕ) := high X R r / r.totient
def cutoff (X : ℕ) (b : ℝ) := ⌊(Real.log X)^(b+8)⌋₊

theorem interchange (X Q R : ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ r ∈ q.divisors, high X R r) / q.totient) =
      ∑ r ∈ Icc 1 Q, high X R r *
        ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient:ℝ)⁻¹ := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Icc 1 Q) (t:=Icc 1 Q)]
  refine sum_congr rfl fun q hq => ?_
  rw [BVWeights.incidence hq,sum_filter,sum_div]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp [div_eq_mul_inv]

theorem all_moduli {X Q R : ℕ} (hl : 1 ≤ Real.log X) (hu : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, excess X R q) ≤
      6*(Real.log X)^2 * (∑ r ∈ Icc 1 Q, tailWeight X R r) + Q*(3*(Real.log X)^2) := by
  unfold excess
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,interchange]
  refine add_le_add ?_ le_rfl
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  apply (mul_le_mul_of_nonneg_left
    (multiples hl hu (show 0 < r from (mem_Icc.mp hr).1)) (high_pos X R r)).trans
  rw [tailWeight,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem total {X Q R : ℕ} {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hl : 1 ≤ Real.log X) (hx : minorCost X ≤ scale X b)
    (hq : (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8))
    (hm : ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+3+5) →
      BVAbel.moment (tailWeight X R) N ≤ K*scale X (b+3)*N) :
    (∑ q ∈ Icc 1 Q, excess X R q) ≤ (18*K+1)*scale X b := by
  have hp : 0 < Real.log X := by linarith
  have hu : Q ≤ Nat.sqrt X := by
    have he := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    rw [Nat.le_sqrt]
    have h := mul_le_mul he he (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  have hqX := hu.trans (Nat.sqrt_le_self _)
  have hM := BVAbel.partial_sum
    (show 0 ≤ K*scale X (b+3) by unfold scale; positivity) hqX hl (f:=tailWeight X R)
    (fun j hj => hm j (mem_Icc.mp hj).1 (by
      rw [show b+3+5=b+8 by ring]
      exact (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hq))
  have hc : (Q:ℝ)*(3*(Real.log X)^2) ≤ scale X b := by
    apply le_trans _ hx
    unfold minorCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show (Q:ℝ) ≤ Nat.sqrt X by exact_mod_cast hu])
      (by positivity)
  have hr := scale_add hp b 3
  rw [show (Real.log X)^(3:ℝ) = (Real.log X)^3 by norm_cast] at hr
  apply (all_moduli hl hqX).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) hc).trans
  rw [show 6*(Real.log X)^2 * (3*(K*scale X (b+3))*Real.log X) =
    18*K*((Real.log X)^3*scale X (b+3)) by ring,hr]
  exact le_of_eq (by ring)

theorem moment {X N : ℕ} {b : ℝ} (hb : 0 < b) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hm : (Real.log X)^(b+3+5+(b+3+5)) ≤ root X (1/8)/2)
    (hn : 1 ≤ N) (hu : (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+3+5)) :
    BVAbel.moment (tailWeight X (cutoff X b)) N ≤ VaughanMoment.C * scale X (b+3)*N := by
  have hp : 0 < Real.log X := by linarith
  have hk := VaughanMoment.positive
  by_cases h : N ≤ cutoff X b
  · have he : BVAbel.moment (tailWeight X (cutoff X b)) N = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' := (mem_Icc.mp hj).2.trans h
      simp [tailWeight,high,not_lt_of_ge hj']
    rw [he]; unfold scale; positivity
  have hd : (Real.log X)^(b+3+5) ≤ (N:ℝ) := by
    rw [show b+3+5=b+8 by ring]
    exact le_of_not_ge fun h' => h (Nat.le_floor h')
  refine le_trans ?_ (VaughanMoment.large (by linarith : 0 < b+3) hx hl hn hd hu
    (VaughanMoment.margin_cut hx hl hm))
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold tailWeight weight
  exact div_le_div_of_nonneg_right (by unfold high; split; exact le_rfl; exact positive _ _)
    (Nat.cast_nonneg _)

theorem uniform {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8) →
    (∑ q ∈ Icc 1 Q, excess X (cutoff X b) q) ≤ (18*VaughanMoment.C+1)*scale X b := by
  filter_upwards [absorb b,margin (b+3+5+(b+3+5)) (1/8) (by norm_num)] with X hx hm
  intro Q hq
  exact total hb VaughanMoment.positive hx.2.1 hx.2.2 hq
    (fun _ => moment hb (by have := hx.1; omega) hx.2.1 hm)

end

#print axioms interchange
#print axioms all_moduli
#print axioms total
#print axioms moment
#print axioms uniform
end GoldbachZfcReduction.ConductorTail
