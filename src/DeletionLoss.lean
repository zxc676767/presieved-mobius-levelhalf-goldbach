import ReflectedLog

/- The deleted mass times log X differs from R by a reflected logarithm
   plus the sparse contribution of proper prime powers. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DeletionLoss
noncomputable section
open Finset ReflectedLog LogMoment ModThree PrimePowerBudget Paper7Cut
open DeletionObstruction DeletedPowers
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def gap (X i : ℕ) := vonMangoldt i * (Real.log X - Real.log (X-i:ℕ))
def charge (X i : ℕ) := if i ∈ candidates X then (Real.log X)^2 else 0

theorem point {X i : ℕ} (h : i ∈ Icc 1 (X-1)) :
    (vonMangoldt i - gzero X i)*Real.log X - vonMangoldt i*vonMangoldt (X-i)
      ≤ gap X i + charge X i := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  have hk : 1 ≤ X-i := by omega
  have hu : Real.log (X-i:ℕ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.sub_le X i)
  have hg : 0 ≤ gap X i := mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr hu)
  have hc : 0 ≤ charge X i := by unfold charge; split <;> positivity
  rw [gzero]
  split
  · next he => rw [he]; linarith
  · next he =>
    rw [sub_zero]
    rcases prime_or_candidate (by omega : i ≤ X) he with hp|hp
    · rw [vonMangoldt_apply_prime hp]
      unfold gap
      linarith
    · have hv := ProperMass.log_bound h1 (by omega : i ≤ X)
      have h0 := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
      rw [charge,if_pos hp]
      linarith only [hg,mul_le_mul_of_nonneg_right hv h0,
        mul_nonneg (vonMangoldt_nonneg (n:=i)) (vonMangoldt_nonneg (n:=X-i))]

theorem total_charge (X : ℕ) :
    (∑ i ∈ Icc 1 (X-1), charge X i) ≤ 2*(Nat.sqrt X:ℝ)*(Real.log X)^2 := by
  simp only [charge,← sum_filter,sum_const,nsmul_eq_mul]
  have h : (Icc 1 (X-1)).filter (fun i => i ∈ candidates X) ⊆ candidates X :=
    fun _ hi => (mem_filter.mp hi).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card h).trans (count X)) (sq_nonneg _)

theorem total_gap (X : ℕ) :
    (∑ i ∈ Icc 1 (X-1), gap X i) ≤ -drift (reflected X) X := by
  let f := fun j : ℕ => reflected X j * (Real.log X - Real.log j)
  have h0 : ∀ j ∈ Icc 1 X, 0 ≤ f j := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr (Real.log_le_log
      (by exact_mod_cast h1) (by exact_mod_cast h2)))
  have hs : (Icc 1 (X-1)).image (fun i => X-i) ⊆ Icc 1 X := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_Icc] at hi ⊢
    omega
  calc
    _ = ∑ j ∈ (Icc 1 (X-1)).image (fun i => X-i), f j := by
      rw [sum_image]
      · refine sum_congr rfl fun i hi => ?_
        rw [mem_Icc] at hi
        unfold gap f reflected
        rw [Nat.sub_sub_self (by omega : i ≤ X)]
      · intro i hi k hk h
        rw [mem_Icc] at hi hk
        omega
    _ ≤ ∑ j ∈ Icc 1 X, f j := sum_le_sum_of_subset_of_nonneg hs fun j hj _ => h0 j hj
    _ = _ := by
      simp only [f,drift,moment,partialSum,mul_sub,sum_sub_distrib,← sum_mul,neg_sub]

theorem total {X : ℕ} {E : ℝ} (hx : 1 ≤ X) (h : ∀ i ≤ X, |err i| ≤ E) :
    (psi (X-1)-kept X)*Real.log X - R X ≤
      X + 2*E*Real.log X + 2*(Nat.sqrt X:ℝ)*(Real.log X)^2 := by
  rw [psi,kept,← sum_sub_distrib,sum_mul,R,← sum_sub_distrib]
  apply (sum_le_sum (fun i hi => point hi)).trans
  rw [sum_add_distrib]
  exact add_le_add ((total_gap X).trans (bound hx h)) (total_charge X)

end

#print axioms point
#print axioms total_charge
#print axioms total_gap
#print axioms total
end GoldbachZfcReduction.DeletionLoss
