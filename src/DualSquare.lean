import CollarGrowth

set_option autoImplicit false
namespace GoldbachZfcReduction.DualSquare
noncomputable section
open Finset Real CollarMass EulerLocal Paper7Series

def universeSet (T : ℕ) := Ico 1 (T+1)
def weight (r : Finset ℕ) := ∏ p ∈ r, (9/(p:ℝ))

variable {X T : ℕ}

theorem single {p : ℕ} (hp : 2 < p) : correction p ^ 2 ≤ 1+9/(p:ℝ) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨h0,h1⟩ := CollarGrowth.small p hp
  apply (pow_le_pow_left₀ h0 h1 2).trans
  have hh : 0 < (p:ℝ) := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) hh]
  nlinarith [mul_le_mul_of_nonneg_left h hh.le]

theorem expand (hx : 0 < X) (ht : X ≤ T) :
    adjust X ^ 2 ≤ ∑ r ∈ (universeSet T).powerset with modulus r ∣ X, weight r := by
  let s := X.primeFactors.filter (fun p => 2 < p)
  have hs : s ⊆ X.primeFactors := filter_subset _ _
  have hsub : s.powerset ⊆ (universeSet T).powerset.filter (fun r => modulus r ∣ X) := by
    intro r hr
    have hr' := mem_powerset.mp hr
    have hu := hr'.trans hs
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,dvd_trans ?_ (Nat.prod_primeFactors_dvd X)⟩
    · intro p hp
      obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp (hu hp)
      exact mem_Ico.mpr ⟨h1.pos,Nat.lt_succ_of_le ((Nat.le_of_dvd hx h2).trans ht)⟩
    · exact Finset.prod_dvd_prod_of_subset _ _ _ hu
  have hh : adjust X ^ 2 ≤ ∏ p ∈ s, (1+9/(p:ℝ)) := by
    rw [adjust,← prod_pow]
    exact prod_le_prod (fun _ _ => sq_nonneg _) fun _ hp => single (mem_filter.mp hp).2
  rw [prod_one_add] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    prod_nonneg fun _ _ => by positivity)

theorem row {r : Finset ℕ} (hr : r ∈ (universeSet T).powerset) :
    (∑ X ∈ Icc 1 T with modulus r ∣ X, weight r) ≤ T * ∏ p ∈ r, (9/(p:ℝ)^2) := by
  have hm : 0 < modulus r :=
    prod_pos fun _ hp => (mem_Ico.mp (mem_powerset.mp hr hp)).1
  have h := DivisorTail.multiples 0 T hm (fun _ => weight r)
  simp only [Nat.zero_div,zero_add,sum_const,nsmul_eq_mul,Nat.card_Ico,
    Nat.add_sub_cancel] at h
  rw [sum_const,nsmul_eq_mul,h]
  have hw : 0 ≤ weight r := prod_nonneg fun _ _ => by positivity
  apply (mul_le_mul_of_nonneg_right (show ((T/modulus r:ℕ):ℝ) ≤ (T:ℝ)/modulus r from Nat.cast_div_le) hw).trans
  rw [div_eq_mul_inv,mul_assoc,weight,modulus,Nat.cast_prod,← prod_inv_distrib,← prod_mul_distrib]
  exact le_of_eq (congrArg (fun x : ℝ => (T:ℝ)*x) (prod_congr rfl fun p _ => by
    simp only [div_eq_mul_inv,inv_pow]; ring))

theorem product (T : ℕ) :
    ∏ p ∈ universeSet T, (1+9/(p:ℝ)^2) ≤ exp 18 := by
  have h := DivisorTail.telescoping (m:=1) (n:=T+1) (by decide) (by omega)
  simp only [Nat.cast_one,div_one] at h
  apply le_trans (b:=∏ p ∈ universeSet T, exp (9/(p:ℝ)^2))
  · exact prod_le_prod (fun _ _ => by positivity) fun p _ => by rw [add_comm]; exact add_one_le_exp _
  rw [← Real.exp_sum,exp_le_exp]
  simp only [universeSet,show ∀ p : ℕ, 9/(p:ℝ)^2 = 9 * (1/(p:ℝ)^2) from fun p => by ring,
    ← mul_sum]
  linarith

theorem average (T : ℕ) : ∑ X ∈ Icc 1 T, adjust X ^ 2 ≤ T*exp 18 := by
  apply (sum_le_sum fun X h => expand (mem_Icc.mp h).1 (mem_Icc.mp h).2).trans
  simp_rw [sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter]
  apply (sum_le_sum (fun _ hr => row hr)).trans
  rw [← mul_sum,← prod_one_add]
  exact mul_le_mul_of_nonneg_left (product T) (Nat.cast_nonneg _)

def J := (2*C2)^2 * exp 18

theorem pos : 0 < J := by
  have : 0 < C2 := by linarith [Paper7Series.lower]
  unfold J
  positivity

theorem second (T : ℕ) : ∑ X ∈ Icc 1 T, singular X ^ 2 ≤ J*T := by
  simp only [singular,mul_pow (2*C2),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (average T) (sq_nonneg (2*C2))).trans
  exact le_of_eq (by unfold J; ring)

theorem first {s : Finset ℕ} (hs : s ⊆ Icc 1 T) :
    ∑ X ∈ s, singular X ≤ J*T := by
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (second T))
  exact sum_le_sum fun X _ => by nlinarith [Paper7Series.positive X]

end

#print axioms single
#print axioms expand
#print axioms row
#print axioms product
#print axioms average
#print axioms pos
#print axioms second
#print axioms first
end GoldbachZfcReduction.DualSquare
