import BVConductor

set_option autoImplicit false
namespace GoldbachZfcReduction.BVWeights
noncomputable section
open Finset BVCharacter BVConductor

theorem incidence {Q q : ℕ} (hq : q ∈ Icc 1 Q) :
    q.divisors = (Icc 1 Q).filter (fun r => r ∣ q) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  ext r
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  have hp : q ≠ 0 := by omega
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩,
    fun h => ⟨h.2,hp⟩⟩

theorem interchange (X Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ r ∈ q.divisors, mass X r) / q.totient) =
      ∑ r ∈ Icc 1 Q, mass X r *
        ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient:ℝ)⁻¹ := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=Icc 1 Q) (t:=Icc 1 Q)]
  refine sum_congr rfl fun q hq => ?_
  rw [incidence hq,sum_filter,sum_div]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp [div_eq_mul_inv]

theorem all_moduli {X Q : ℕ} (hl : 1 ≤ Real.log X) (hu : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, family X q) ≤
      6*(Real.log X)^2 * (∑ r ∈ Icc 1 Q, weight X r) + Q*(3*(Real.log X)^2) := by
  have he := sum_le_sum (s:=Icc 1 Q) (fun q hq =>
    conductor_bound hl (show 0 < q from (mem_Icc.mp hq).1) ((mem_Icc.mp hq).2.trans hu))
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,interchange] at he
  refine he.trans (add_le_add ?_ le_rfl)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  apply (mul_le_mul_of_nonneg_left
    (multiples hl hu (show 0 < r from (mem_Icc.mp hr).1)) (positive X r)).trans
  rw [weight,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem all_classes {X Q : ℕ} :
    ProgressionBridge.Envelope X Q (family X) := by
  refine ⟨fun q _ => family_nonneg X q,?_⟩
  intro q hq hc t ht
  exact estimate (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hq).1) hc ht

end

#print axioms incidence
#print axioms interchange
#print axioms all_moduli
#print axioms all_classes
end GoldbachZfcReduction.BVWeights
