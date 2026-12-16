import CompositeExcess
import Mathlib.Data.Nat.Log

/- A fixed nonunit residue can contain powers of only one prime.
   Sum over divisors of p^floor(log_p X) for a uniform log X bound. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.BadModulus
noncomputable section
open Finset ArithmeticFunction Paper7Cut LevelHalf

theorem common_prime {X d : ℕ} (hc : ¬ Nat.Coprime d X) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ p ∣ X := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd d X ≠ 1 from fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h))
  exact ⟨p,hp,dvd_trans hd (Nat.gcd_dvd_left _ _),dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

theorem in_prime_divisors {p X n : ℕ} (hp : p.Prime) (hn : n ≤ X) (hd : p ∣ n)
    (hv : vonMangoldt n ≠ 0) : n ∈ (p^(Nat.log p X)).divisors := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hv)
  have he := (hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
  subst q
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hn),
    pow_ne_zero _ hp.ne_zero⟩

theorem psi_nonunit {X d : ℕ} (hx : 1 ≤ X) (hc : ¬ Nat.Coprime d X)
    (S : Finset ℕ) (hs : ∀ n ∈ S, n ≤ X ∧ Nat.ModEq d n X) :
    (∑ n ∈ S, vonMangoldt n) ≤ Real.log X := by
  obtain ⟨p,hp,hpd,hpx⟩ := common_prime hc
  let D := S.filter (fun n => vonMangoldt n ≠ 0)
  have hsub : D ⊆ (p^(Nat.log p X)).divisors := by
    intro n hn
    obtain ⟨hn',hv⟩ := mem_filter.mp hn
    obtain ⟨hu,hmod⟩ := hs n hn'
    have he := dvd_trans hpd ((Nat.modEq_iff_dvd' hu).mp hmod)
    have hd : p ∣ n := by
      have h := Nat.dvd_sub' hpx he
      rwa [show X-(X-n) = n by omega] at h
    exact in_prime_divisors hp hu hd hv
  have hsum : (∑ n ∈ D, vonMangoldt n) = ∑ n ∈ S, vonMangoldt n := by
    apply sum_subset (filter_subset _ _)
    intro n hn h
    exact of_not_not (fun he => h (mem_filter.mpr ⟨hn,he⟩))
  rw [← hsum]
  calc
    _ ≤ ∑ n ∈ (p^(Nat.log p X)).divisors, vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ = _ := vonMangoldt_sum
    _ ≤ Real.log X := Real.log_le_log (by exact_mod_cast Nat.pow_pos hp.pos)
      (by exact_mod_cast Nat.pow_log_le_self p (show X ≠ 0 by omega))

theorem prog_nonunit {X d : ℕ} (hx : 1 ≤ X) (hc : ¬ Nat.Coprime d X) (L : ℕ) :
    |prog X d L| ≤ Real.log X := by
  have hp : 0 ≤ prog X d L := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_of_nonneg hp]
  apply psi_nonunit hx hc
  intro n hn
  obtain ⟨h,hmod⟩ := mem_filter.mp hn
  exact ⟨(mem_Icc.mp h).2.trans (Nat.sub_le _ _),hmod⟩

theorem weight_bound {m X : ℕ} (hm : 1 ≤ m) (hu : m ≤ X) :
    |weight m| ≤ Real.log X := by
  have h0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h1 : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=m))
  rw [weight,abs_neg,abs_mul,abs_of_nonneg h0]
  exact (mul_le_of_le_one_left h0 h1).trans
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hu))

/-- Stronger than the log-cubed bound in Theorem 1.3(ii), including moving U. -/
theorem nonunit_layer {X e U : ℕ} (hx : 1 ≤ X) (hu : U ≤ X) (hc : ¬ Nat.Coprime e X) :
    |S2 X e U| ≤ (Real.log X)^2 := by
  let S := (Icc 1 U).filter (fun n => Nat.ModEq e n X)
  have hs : ∀ n ∈ S, n ≤ X ∧ Nat.ModEq e n X := by
    intro n hn
    obtain ⟨h,hmod⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp h).2.trans hu,hmod⟩
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  calc
    _ ≤ ∑ n ∈ S, |vonMangoldt n * weight ((X-n)/e)| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ n ∈ S, vonMangoldt n) * Real.log X := by
      rw [sum_mul]
      refine sum_le_sum fun n _ => ?_
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      by_cases h : (X-n)/e = 0
      · simpa [h,weight] using hL
      · exact weight_bound (Nat.pos_of_ne_zero h)
          ((Nat.div_le_self (X-n) e).trans (Nat.sub_le _ _))
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (psi_nonunit hx hc S hs) hL

end

#print axioms common_prime
#print axioms in_prime_divisors
#print axioms psi_nonunit
#print axioms prog_nonunit
#print axioms weight_bound
#print axioms nonunit_layer
end GoldbachZfcReduction.BadModulus
