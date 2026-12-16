import BVCharacter

set_option autoImplicit false
namespace GoldbachZfcReduction.BVInduction
noncomputable section
open Finset DirichletCharacter ArithmeticFunction BVCharacter
open scoped Classical
variable {q r : ℕ}

/- Only powers of primes dividing the new level can change a twist. -/
theorem charge {p X t : ℕ} (hp : p.Prime) (hx : 1 ≤ X) (ht : t ≤ X) :
    (∑ n ∈ Icc 1 t, if p ∣ n then vonMangoldt n else 0) ≤ Real.log X := by
  let S := (Icc 1 t).filter fun n => p ∣ n
  rw [← sum_filter]
  have he : (∑ n ∈ S.filter (fun n => vonMangoldt n ≠ 0), vonMangoldt n) =
      ∑ n ∈ S, vonMangoldt n := by
    apply sum_subset (filter_subset _ _)
    exact fun n hn h => of_not_not fun he => h (mem_filter.mpr ⟨hn,he⟩)
  rw [← he]
  calc
    _ ≤ ∑ n ∈ (p^(Nat.log p X)).divisors, vonMangoldt n := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hn,hv⟩ := mem_filter.mp hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      exact BadModulus.in_prime_divisors hp ((mem_Icc.mp hn).2.trans ht) hd hv
    _ = _ := vonMangoldt_sum
    _ ≤ Real.log X := Real.log_le_log (by exact_mod_cast Nat.pow_pos hp.pos)
      (by exact_mod_cast Nat.pow_log_le_self p (show X ≠ 0 by omega))

theorem single (hq : 0 < q) (hd : r ∣ q) (χ : DirichletCharacter ℂ r) (n : ℕ) :
    ‖changeLevel hd χ n * (vonMangoldt n:ℂ) - χ n * (vonMangoldt n:ℂ)‖ ≤
      ∑ p ∈ q.primeFactors, if p ∣ n then vonMangoldt n else 0 := by
  have hn : ∀ p : ℕ, 0 ≤ (if p ∣ n then vonMangoldt n else 0) :=
    fun _ => ite_nonneg vonMangoldt_nonneg le_rfl
  by_cases h : Nat.Coprime q n
  · have hu := (ZMod.isUnit_iff_coprime n q).mpr h.symm
    have he : changeLevel hd χ (n:ZMod q) = χ (n:ZMod r) := by
      rw [← hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
    rw [he,sub_self,norm_zero]
    exact sum_nonneg fun p _ => hn p
  · obtain ⟨p,hp,h1,h2⟩ := BadModulus.common_prime h
    have hu : ¬IsUnit (n:ZMod q) :=
      fun e => h ((ZMod.isUnit_iff_coprime n q).mp e).symm
    rw [MulChar.map_nonunit _ hu,zero_mul,zero_sub,norm_neg,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    have hb := single_le_sum (f:=fun p : ℕ => if p ∣ n then vonMangoldt n else 0)
      (fun p _ => hn p) (Nat.mem_primeFactors.mpr ⟨hp,h1,hq.ne'⟩)
    simp only [if_pos h2] at hb
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans hb

theorem difference {X t : ℕ} (hx : 1 ≤ X) (ht : t ≤ X)
    (hq : 0 < q) (hd : r ∣ q) (χ : DirichletCharacter ℂ r) :
    ‖err (changeLevel hd χ) t - err χ t‖ ≤ q.primeFactors.card * Real.log X := by
  letI : NeZero q := ⟨hq.ne'⟩
  simp only [err,changeLevel_eq_one_iff,sub_sub_sub_cancel_right,twist,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun n _ => single hq hd χ n)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s:=q.primeFactors) fun p hp =>
    charge (Nat.prime_of_mem_primeFactors hp) hx ht).trans (by simp)

theorem lift_peak {X : ℕ} (hl : 1 ≤ Real.log X) (hq : 0 < q) (hu : q ≤ X)
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) :
    peak X (changeLevel hd χ) ≤ peak X χ + 3*(Real.log X)^2 := by
  apply sup'_le
  intro t ht
  have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
  have hdif := difference (Nat.le_trans hq hu) ht' hq hd χ
  have he := norm_sub_norm_le (err (changeLevel hd χ) t) (err χ t)
  have hc := BVArithmetic.count hl hq hu
  have hh := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Real.log X)
  linarith [bounded ht' χ]

end

#print axioms charge
#print axioms single
#print axioms difference
#print axioms lift_peak
end GoldbachZfcReduction.BVInduction
