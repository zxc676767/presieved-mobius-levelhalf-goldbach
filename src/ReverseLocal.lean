import ReverseShort

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseLocal
noncomputable section
open Finset Real Filter ReverseCycle ReverseModel RoughThin LevelHalf Paper7Cut
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X D d p a : ℕ}

theorem size (ha : 0 < a) (hd : 0 < d) :
    0 ≤ ratio X a d ∧ ratio X a d ≤ a * (d:ℝ)⁻¹ := by
  unfold ratio
  split
  · have hg := Nat.gcd_pos_of_pos_left a hd
    have he : (↑(d/d.gcd a):ℝ)*(d.gcd a) = d := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
    have ht : 0 < d/d.gcd a := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg
    refine ⟨by positivity,?_⟩
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← he,inv_mul_cancel_left₀ (by positivity)]
    exact_mod_cast Nat.le_of_dvd ha (Nat.gcd_dvd_right d a)
  exact ⟨le_rfl,by positivity⟩

theorem ratioChange (hp : good X p) (a d : ℕ) :
    ratio X (p*a) d = if p ∣ d then 0 else ratio X a d := by
  by_cases hh : p ∣ d
  · have h : ¬ d.gcd (p*a) ∣ X := fun h =>
      hp.2 (dvd_trans (Nat.dvd_gcd hh (dvd_mul_right _ _)) h)
    rw [if_pos hh,ratio,if_neg h]
  have hc := hp.1.coprime_iff_not_dvd.mpr hh
  have hg : d.gcd (p*a) = d.gcd a := by
    apply Nat.dvd_antisymm
    · have ht := hc.of_dvd_right (Nat.gcd_dvd_left d (p*a))
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (ht.symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  simp only [if_neg hh,ratio,hg]

theorem main (hp : good X p) (ha : 0 < a) (hl : a < p) :
    |(↑(p*a:ℕ):ℝ)*localFactor X (p*a) - a*localFactor X a| ≤ 2*a/p := by
  have hc := hp.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)
  have hx := hp.1.coprime_iff_not_dvd.mpr hp.2
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  have h2 : 0 < (p:ℝ)-1 := by linarith
  have hp' : 0 < (p:ℝ) := by linarith
  have he : (↑(p*a:ℕ):ℝ)*localFactor X (p*a) - a*localFactor X a =
      (a*localFactor X a)/((p:ℝ)-1) := by
    by_cases hh : a.Coprime X
    · have htt : 0 < (a.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
      rw [localFactor,if_pos (Nat.coprime_mul_iff_left.mpr ⟨hx,hh⟩),localFactor,if_pos hh,
        Nat.totient_mul hc,Nat.totient_prime hp.1,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub hp.1.pos,Nat.cast_one]
      field_simp; ring
    have hne : ¬ (p*a).Coprime X := fun h => hh (Nat.coprime_mul_iff_left.mp h).2
    rw [localFactor,if_neg hne,localFactor,if_neg hh];ring
  have ht := ProgressionBridge.local_unit (X:=X) ha
  rw [he,abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1) h2.le),
    div_le_div_iff₀ h2 hp']
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2) hp'.le).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) a)])

theorem multiples (hp : 0 < p) (hd : D ≤ X) (hl : 1 ≤ log X) :
    (∑ d ∈ (Icc 2 D).filter (fun d => p ∣ d), (d:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * (2*log X) := by
  have hi : (Icc 2 D).filter (fun d => p ∣ d) ⊆ (Ioc 0 X).filter (fun d => p ∣ d) := by
    intro d hh
    simp only [mem_filter,mem_Icc,mem_Ioc] at hh ⊢;omega
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans
  rw [ReverseRange.reindex hp,Nat.zero_div]
  simp only [Nat.cast_mul,mul_inv,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : Ioc 0 (X/p) ⊆ Icc 1 X := fun n h => mem_Icc.mpr
    ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans (Nat.div_le_self _ _)⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((DivisorTail.harmonic X).trans (by linarith))

theorem difference (hp : good X p) (ha : 0 < a) (h : a < p) (hd : D ≤ X) (hl : 1 ≤ log X) :
    |bias X (p*a) D - bias X a D| ≤ 4*a*(log X)^2*(p:ℝ)⁻¹ := by
  have hh : avg X (p*a) D - avg X a D =
      ∑ d ∈ (Icc 2 D).filter (fun d => p ∣ d), -(weight d * ratio X a d) := by
    rw [avg,avg,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rw [ratioChange hp]
    split <;> ring
  have ht := mul_le_mul_of_nonneg_left (multiples hp.1.pos hd hl)
    (show 0 ≤ log X*a by have := log_natCast_nonneg X; positivity)
  have hv : |avg X (p*a) D - avg X a D| ≤ log X*a*((p:ℝ)⁻¹*(2*log X)) := by
    rw [hh]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ ht
    rw [mul_sum]
    refine sum_le_sum fun d hm => ?_
    obtain ⟨hl',hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have hr := size (X:=X) ha (by omega : 0 < d)
    rw [abs_neg,abs_mul,abs_of_nonneg hr.1,mul_assoc]
    exact mul_le_mul (BadModulus.weight_bound (by omega) (hu.trans hd)) hr.2 hr.1 (log_natCast_nonneg _)
  rw [bias,bias,sub_sub_sub_comm]
  apply (abs_sub _ _).trans ((add_le_add (main hp ha h) hv).trans ?_)
  rw [div_eq_mul_inv]
  have ht' := mul_le_mul_of_nonneg_right (show 1 ≤ (log X)^2 from one_le_pow₀ hl)
    (show 0 ≤ (a:ℝ)*(p:ℝ)⁻¹ by positivity)
  linarith only [ht']

end

#print axioms size
#print axioms ratioChange
#print axioms main
#print axioms multiples
#print axioms difference
end GoldbachZfcReduction.ReverseLocal
