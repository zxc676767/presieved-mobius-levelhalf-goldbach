import PrimePowerBudget

/- Paper 7, thm:mirsky-gzero (i). We keep the exceptional powers explicit. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DeletedPowers
noncomputable section
open Finset ArithmeticFunction PrimePowerBudget WeightedPan Paper7Cut

def gzero (X n : ℕ) : ℝ := if vonMangoldt (X-n) = 0 then vonMangoldt n else 0

theorem basic (X n : ℕ) :
    0 ≤ gzero X n ∧ gzero X n ≤ vonMangoldt n ∧ gzero X n * vonMangoldt (X-n) = 0 := by
  unfold gzero
  split <;> simp_all [vonMangoldt_nonneg]

theorem positive_divisor {m d : ℕ} (hm : IsPrimePow m) (hd : d ∣ m) :
    0 ≤ weight d := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases hj : j = 0
  · simp [hj,weight_one]
  rw [weight,moebius_apply_prime_pow hp hj]
  split
  · rename_i h
    rw [h,pow_one]
    simpa using (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).le
  · simp

theorem positive_cell {m : ℕ} (hm : IsPrimePow m) (e Y : ℕ) :
    0 ≤ cell m e Y := by
  unfold cell
  split
  · rename_i h
    split
    · exact positive_divisor hm (Nat.div_dvd_of_dvd h)
    · exact le_rfl
  · exact le_rfl

theorem high_row {m : ℕ} (hm : IsPrimePow m) (E Y : ℕ) :
    ∑ e ∈ Icc 2 E, cell m e Y ≤ vonMangoldt m := by
  calc
    _ ≤ ∑ e ∈ Icc 1 E, cell m e Y := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        simp only [mem_Icc] at he ⊢
        omega
      · exact fun e _ _ => positive_cell hm e Y
    _ ≤ _ := by
      rw [swap _ _ _ hm.pos,row,← kernel]
      refine sum_le_sum fun d hd => ?_
      have hh := positive_divisor hm (Nat.mem_divisors.mp hd).1
      split_ifs <;> first | exact le_rfl | exact hh

theorem row_cost (X n E Y : ℕ) :
    (∑ e ∈ Icc 2 E, |(vonMangoldt n - gzero X n) * cell (X-n) e Y|) ≤
      vonMangoldt n * bad (X-n) * vonMangoldt (X-n) := by
  by_cases hz : vonMangoldt (X-n) = 0
  · simp [gzero,hz]
  have hpp := vonMangoldt_ne_zero_iff.mp hz
  by_cases hs : Squarefree (X-n)
  · have hp := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpp⟩
    rw [bad,if_pos hs,mul_zero,zero_mul]
    apply le_of_eq
    refine sum_eq_zero fun e he => ?_
    rw [higher_layers_vanish _ _ _ hp (mem_Icc.mp he).1,mul_zero,abs_zero]
  · rw [bad,if_neg hs,mul_one]
    have hb := mul_le_mul_of_nonneg_left (high_row hpp E Y) (vonMangoldt_nonneg (n:=n))
    rw [mul_sum] at hb
    refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) hb
    rw [gzero,if_neg hz,sub_zero,abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (positive_cell hpp e Y))]

/-- The double absolute sum also dominates the sum of absolute layer errors. -/
theorem deleted_high (X E Y : ℕ) :
    (∑ e ∈ Icc 2 E, |(∑ n ∈ Icc 1 (X-2), vonMangoldt n * cell (X-n) e Y) -
      ∑ n ∈ Icc 1 (X-2), gzero X n * cell (X-n) e Y|) ≤
      2*(Nat.sqrt X : ℝ) * (Real.log X)^2 := by
  calc
    _ ≤ ∑ e ∈ Icc 2 E, ∑ n ∈ Icc 1 (X-2), |(vonMangoldt n - gzero X n) * cell (X-n) e Y| := by
      refine sum_le_sum fun e _ => ?_
      simp only [← sum_sub_distrib,← sub_mul]
      exact abs_sum_le_sum_abs _ _
    _ ≤ powers X := by
      rw [sum_comm]
      exact sum_le_sum fun n _ => row_cost X n E Y
    _ ≤ _ := (le_abs_self _).trans (powers_estimate X)

end

#print axioms basic
#print axioms positive_divisor
#print axioms positive_cell
#print axioms high_row
#print axioms row_cost
#print axioms deleted_high
end GoldbachZfcReduction.DeletedPowers
