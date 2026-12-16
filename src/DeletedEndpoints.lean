import ProperMass

/- Paper 7, Theorem 1.3(i). All cutoffs here are the integer parts.
   Put the moving endpoints and the sum of absolute errors back in the statement. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DeletedEndpoints
noncomputable section
open Finset ArithmeticFunction Paper7Cut DeletedPowers WeightedPan ProperMass ChebyshevBudget

def smallSum (X Y : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X-2)).filter
    (fun n => Nat.ModEq d n X), f n

def move (X Y e : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ (Icc 1 (X-e*(Y+1))).filter (fun n => Nat.ModEq e n X),
    f n * weight ((X-n)/e)

def deltaHigh (X Y E : ℕ) :=
  ∑ e ∈ Icc 2 E, |S2 X e (X-e*(Y+1)) - move X Y e (gzero X)|

theorem move_eq (X Y e : ℕ) (hy : 1 ≤ Y) (he : 1 ≤ e) (f : ℕ → ℝ) :
    move X Y e f = ∑ n ∈ Icc 1 (X-2), f n * cell (X-n) e Y := by
  have heq : (Icc 1 (X-e*(Y+1))).filter (fun n => Nat.ModEq e n X) =
      (Icc 1 (X-2)).filter (fun n => e ∣ X-n ∧ Y < (X-n)/e) := by
    ext n
    simp only [mem_filter,mem_Icc]
    by_cases hn : 1 ≤ n
    · have hm := moving X n e Y hn he hy
      by_cases hx : n ≤ X
      · simp only [Nat.modEq_iff_dvd' hx]
        tauto
      · omega
    · simp [hn]
  rw [move,heq,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : e ∣ X-n <;> simp [cell,hd,mul_ite]

/-- Explicit constant 8 log 2, with arbitrary E and Y >= 1. -/
theorem gzero_blind_high (X Y E : ℕ) (hx : 1 ≤ X) (hy : 1 ≤ Y) :
    deltaHigh X Y E ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X := by
  apply le_trans _ (deleted_sharp X E Y hx)
  apply le_of_eq
  refine sum_congr rfl fun e he => ?_
  have he1 : 1 ≤ e := le_trans (by decide : 1 ≤ 2) (mem_Icc.mp he).1
  change |move X Y e (fun n => vonMangoldt n) - _| = _
  rw [move_eq _ _ _ hy he1, move_eq _ _ _ hy he1]

theorem small_rows (X Y : ℕ) (f : ℕ → ℝ) :
    smallSum X Y f = ∑ n ∈ Icc 1 (X-2), f n * low (X-n) Y := by
  unfold smallSum low
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  simp only [Nat.modEq_iff_dvd' (show n ≤ X by omega),mul_comm (f n)]

theorem low_prime_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (Y : ℕ) :
    low (p^k) Y = if p ≤ Y then vonMangoldt (p^k) else 0 := by
  have hv : weight p = vonMangoldt (p^k) := by
    rw [weight,moebius_apply_prime hp,vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    push_cast
    ring
  have hx : low (p^k) Y = ∑ d ∈ Icc 2 Y, if d = p then weight p else 0 := by
    refine sum_congr rfl fun d hd => ?_
    by_cases he : d = p
    · rw [he,if_pos (dvd_pow_self p hk.ne'),if_pos rfl]
    rw [if_neg he]
    by_cases h : d ∣ p^k
    · rw [if_pos h]
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
      have h0 : j ≠ 0 := by
        intro hj
        have hu := (mem_Icc.mp hd).1
        simp [hj] at hu
      have h1 : j ≠ 1 := by intro hj; simp [hj] at he
      simp [weight,moebius_apply_prime_pow hp h0,h1]
    · rw [if_neg h]
  rw [hx,sum_ite_eq',hv]
  simp only [mem_Icc,hp.two_le,true_and]

theorem lower_row (X Y n : ℕ) (hn : n ∈ Icc 1 (X-2)) :
    0 ≤ (vonMangoldt n - gzero X n)*low (X-n) Y ∧
    (vonMangoldt n - gzero X n)*low (X-n) Y ≤
      vonMangoldt n * bad (X-n) * vonMangoldt (X-n) +
      (if X-n ≤ Y then vonMangoldt (X-n) else 0) * Real.log X := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hh := log_bound (X:=X) h1 (by omega)
  have hL := vonMangoldt_nonneg.trans hh
  by_cases hz : vonMangoldt (X-n) = 0
  · simp [gzero,hz]
  rw [gzero,if_neg hz,sub_zero]
  have hpp := vonMangoldt_ne_zero_iff.mp hz
  have he : 0 ≤ low (X-n) Y ∧ low (X-n) Y ≤ vonMangoldt (X-n) := by
    obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [← hpk,low_prime_power hp hk]
    split <;> simp [vonMangoldt_nonneg]
  refine ⟨mul_nonneg vonMangoldt_nonneg he.1,?_⟩
  by_cases hs : Squarefree (X-n)
  · have hp := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpp⟩
    have hk := low_prime_power hp (by decide : 0 < 1) Y
    rw [pow_one] at hk
    rw [hk,bad,if_pos hs,mul_zero,zero_mul,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_left hh (by split <;> simp [vonMangoldt_nonneg])
  · rw [bad,if_neg hs,mul_one]
    exact (mul_le_mul_of_nonneg_left he.2 vonMangoldt_nonneg).trans
      (le_add_of_nonneg_right (mul_nonneg (by split <;> simp [vonMangoldt_nonneg]) hL))

theorem gzero_blind_low (X Y : ℕ) (hx : 1 ≤ X) :
    0 ≤ S1 X Y - smallSum X Y (gzero X) ∧
    S1 X Y - smallSum X Y (gzero X) ≤
      (8*Real.log 2*(Nat.sqrt X:ℝ)+4*Real.log 2*Y)*Real.log X := by
  change 0 ≤ smallSum X Y (fun n => vonMangoldt n) - _ ∧
    smallSum X Y (fun n => vonMangoldt n) - _ ≤ _
  simp only [small_rows,← sum_sub_distrib,← sub_mul]
  refine ⟨sum_nonneg (fun n hn => (lower_row X Y n hn).1),?_⟩
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have htr : (∑ n ∈ Icc 1 (X-2), if X-n ≤ Y then vonMangoldt (X-n) else 0) ≤ psiSum Y := by
    apply le_trans (reflect_bound X (fun m => if m ≤ Y then vonMangoldt m else 0)
      (fun _ => by dsimp only; split <;> simp [vonMangoldt_nonneg]))
    rw [← sum_filter,psiSum]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun _ hm => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩
    · exact fun _ _ _ => vonMangoldt_nonneg
  apply (sum_le_sum (fun n hn => (lower_row X Y n hn).2)).trans
  rw [sum_add_distrib,← sum_mul,add_mul]
  exact add_le_add (powers_sharp X hx)
    (mul_le_mul_of_nonneg_right (htr.trans (chebyshev Y)) hL)

end

#print axioms move_eq
#print axioms gzero_blind_high
#print axioms small_rows
#print axioms low_prime_power
#print axioms lower_row
#print axioms gzero_blind_low
end GoldbachZfcReduction.DeletedEndpoints
