import RoughMoment

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughModuli
noncomputable section
open Filter Finset BVCharacter BVConductor UniformTransfer RoughPrimitive RoughMoment
open BVMean (scale_add)
open scoped Classical

theorem inherited {r q : ℕ} (h : Squarefree q ∧ _root_.Odd q) (hd : r ∣ q) :
    Squarefree r ∧ _root_.Odd r := by
  refine ⟨fun x hx => h.1 x (dvd_trans hx hd),?_⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at h
  exact (Nat.odd_mul.mp h.2).1

theorem restricted {X q : ℕ} (hl : 1 ≤ Real.log X) (hp : 0 < q) (hu : q ≤ X) :
    select (family X) q ≤
      (∑ r ∈ q.divisors, select (mass X) r) / q.totient + 3*(Real.log X)^2 := by
  rw [select]
  split
  · rename_i h
    apply (conductor_bound hl hp hu).trans
    exact le_of_eq (congrArg (fun v : ℝ => v / q.totient + 3*(Real.log X)^2)
      (sum_congr rfl fun r hr => (if_pos (inherited h (Nat.mem_divisors.mp hr).1)).symm))
  · exact add_nonneg (div_nonneg (sum_nonneg fun r _ => nonnegative (BVConductor.positive X r))
      (Nat.cast_nonneg _)) (by positivity)

theorem interchange (f : ℕ → ℝ) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ r ∈ q.divisors, f r) / q.totient) =
      ∑ r ∈ Icc 1 Q, f r *
        ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient:ℝ)⁻¹ := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Icc 1 Q) (t:=Icc 1 Q)]
  refine sum_congr rfl fun q hq => ?_
  rw [BVWeights.incidence hq,sum_filter,sum_div]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp [div_eq_mul_inv]

theorem all_moduli {X Q : ℕ} (hl : 1 ≤ Real.log X) (hu : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, select (family X) q) ≤
      6*(Real.log X)^2 * (∑ r ∈ Icc 1 Q, select (weight X) r) + Q*(3*(Real.log X)^2) := by
  have he := sum_le_sum (s:=Icc 1 Q) (fun q hq =>
    restricted hl (show 0 < q from (mem_Icc.mp hq).1) ((mem_Icc.mp hq).2.trans hu))
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,interchange] at he
  refine he.trans (add_le_add ?_ le_rfl)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  apply (mul_le_mul_of_nonneg_left
    (multiples hl hu (show 0 < r from (mem_Icc.mp hr).1)) (nonnegative (BVConductor.positive X r))).trans
  simp only [select,weight,div_eq_mul_inv]
  split <;> exact le_of_eq (by ring)

theorem total {X Q : ℕ} {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hl : 1 ≤ Real.log X) (hx : minorCost X ≤ scale X b)
    (hq : (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8))
    (hm : ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+3+5) →
      BVAbel.moment (select (weight X)) N ≤ K*scale X (b+3)*N) :
    (∑ q ∈ Icc 1 Q, select (family X) q) ≤ (18*K+1)*scale X b := by
  have hp : 0 < Real.log X := by linarith
  have hu : Q ≤ Nat.sqrt X := by
    have he := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    rw [Nat.le_sqrt]
    have h := mul_le_mul he he (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  have hqX := hu.trans (Nat.sqrt_le_self _)
  have hM := BVAbel.partial_sum
    (show 0 ≤ K*scale X (b+3) by unfold scale; positivity) hqX hl (f:=select (weight X))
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

theorem uniform {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8) →
      (∑ q ∈ Icc 1 Q, select (family X) q) ≤ B*scale X b := by
  obtain ⟨K,hk,h⟩ := RoughMoment.uniform (s:=b+3) (by linarith)
  refine ⟨18*K+1,by positivity,?_⟩
  filter_upwards [h,absorb b] with X hm hx
  exact fun _ hq => total hb hk hx.2.1 hx.2.2 hq hm

end

#print axioms inherited
#print axioms restricted
#print axioms interchange
#print axioms all_moduli
#print axioms total
#print axioms uniform
end GoldbachZfcReduction.RoughModuli
