import PrimePowerBudget
import GoldbachZfcReduction.PresieveRankBarrierAnd16x128Cert

/- Paper 7, thm:presieved (i). Explicit hypotheses on the coefficients replace
   any appeal to a minimisation property. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PresievedFormula
noncomputable section
open Finset ArithmeticFunction PrimePowerBudget WeightedPan Paper7Cut

/-- A squarefree-supported cutoff has only the 1 and p terms on prime powers. -/
theorem on_power {T p k : ℕ} (ht : 1 ≤ T) (hp : p.Prime) (hk : 0 < k)
    (ρ : ℕ → ℝ) (h1 : ρ 1 = 1) (hz : ∀ u, ¬ Squarefree u → ρ u = 0) :
    boundedSqPresieve T ρ (p^k) = (1 + if p ≤ T then ρ p else 0)^2 := by
  let S := (p^k).divisors.filter (fun u => u ≤ T)
  have hset : ({1,p} : Finset ℕ).filter (fun u => u ≤ T) ⊆ S := by
    intro u hu
    obtain ⟨hu,hut⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,pow_ne_zero _ hp.ne_zero⟩,hut⟩
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact one_dvd _
    · exact dvd_pow_self _ hk.ne'
  have he : ∑ u ∈ ({1,p} : Finset ℕ).filter (fun u => u ≤ T), ρ u = ∑ u ∈ S, ρ u := by
    apply sum_subset hset
    intro u hu hn
    apply hz
    intro hsq
    obtain ⟨hd,hle⟩ := mem_filter.mp hu
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
    apply hn
    refine mem_filter.mpr ⟨?_,hle⟩
    by_cases hj : j = 0
    · simp [hj]
    · have hpp : IsPrimePow (p^j) := (isPrimePow_nat_iff _).mpr ⟨p,j,hp,Nat.pos_of_ne_zero hj,rfl⟩
      have hpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq,hpp⟩
      have heq := (hpr.eq_one_or_self_of_dvd p (dvd_pow_self _ hj)).resolve_left hp.ne_one
      exact mem_insert_of_mem (mem_singleton.mpr heq.symm)
  change (∑ u ∈ S, ρ u)^2 = _
  rw [← he,sum_filter,sum_insert (by simp [Ne.symm hp.ne_one]),sum_singleton,if_pos ht,h1]

theorem bounded {T : ℕ} (ht : 1 ≤ T) (ρ : ℕ → ℝ) (h1 : ρ 1 = 1)
    (hz : ∀ u, ¬ Squarefree u → ρ u = 0) (hb : ∀ p : ℕ, p.Prime → p ≤ T → |ρ p| ≤ 1)
    (m : ℕ) (hm : IsPrimePow m) :
    0 ≤ boundedSqPresieve T ρ m ∧ boundedSqPresieve T ρ m ≤ 4 := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp hm
  rw [on_power ht hp hk ρ h1 hz]
  refine ⟨sq_nonneg _,?_⟩
  by_cases h : p ≤ T
  · rw [if_pos h]
    have hx := abs_le.mp (hb p hp h)
    nlinarith
  · rw [if_neg h]
    norm_num

/-- A uniform 9 sqrt(X) log(X)^2 error, including all small prime exceptions. -/
theorem formula (X T Y : ℕ) (ht : 1 ≤ T) (hsize : T^2 ≤ X)
    (ρ : ℕ → ℝ) (h1 : ρ 1 = 1)
    (hz : ∀ u, ¬ Squarefree u → ρ u = 0) (hb : ∀ p : ℕ, p.Prime → p ≤ T → |ρ p| ≤ 1) :
    let W := boundedSqPresieve T ρ
    |((∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X-2)).filter
       (fun n => Nat.ModEq d n X), vonMangoldt n * W (X-n)) +
       movingSum X Y (fun n => vonMangoldt n * W (X-n))) - R X| ≤
       9 * (Nat.sqrt X : ℝ) * (Real.log X)^2 := by
  dsimp only
  rw [← weighted_pan]
  have hlarge : ∀ p : ℕ, p.Prime → T < p → boundedSqPresieve T ρ p = 1 :=
    fun _ hp hh => boundedSqPresieve_prime_gt_eq_one hp ht hh h1
  refine (weighted_preservation X T _ hlarge (bounded ht ρ h1 hz hb)).trans ?_
  have hle : (T:ℝ) ≤ Nat.sqrt X := by exact_mod_cast (Nat.le_sqrt'.mpr hsize)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end

#print axioms on_power
#print axioms bounded
#print axioms formula
end GoldbachZfcReduction.PresievedFormula
