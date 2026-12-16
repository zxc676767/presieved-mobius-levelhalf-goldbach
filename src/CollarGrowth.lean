import CollarVolume

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarGrowth
noncomputable section
open Filter Finset Real CollarMass EulerLocal Paper7Series

theorem short {s : Finset ℕ} {z : ℕ} (hz : 1 ≤ log z) (hs : s ⊆ Ioc 1 z)
    (hp : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, (1+(p:ℝ)⁻¹)) ≤ 2*(1+128*log z) := by
  let h := fun p : ℕ => (p:ℝ)⁻¹
  have hu (p : ℕ) (_ : p ∈ s) : h p ≤ 6/(p:ℝ) := by
    rw [show h p = 1/(p:ℝ) by simp [h]]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  apply (retain hz hs hp (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)) hu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨hh,hi⟩ := mapped hp (z^128)
  have he : mass s (z^128) h =
      ∑ n ∈ (parts s (z^128)).image modulus, (n:ℝ)⁻¹ := by
    rw [sum_image hi]
    simp only [mass,h,modulus,Nat.cast_prod,prod_inv_distrib]
  rw [he]
  have hv := DivisorTail.harmonic (z^128)
  rw [Nat.cast_pow,log_pow] at hv
  norm_num at hv
  exact (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)).trans hv

theorem exp_bound {X : ℕ} (hx : 0 < X) (hl : 0 < log X)
    {s : Finset ℕ} (hs : s ⊆ X.primeFactors) :
    ∏ p ∈ s, exp (3/log X * log p) ≤ exp 3 := by
  have he : ∑ p ∈ X.primeFactors, log p ≤ log X := by
    rw [← log_prod X.primeFactors (fun p : ℕ => (p:ℝ))
      (fun p hp => by change (p:ℝ) ≠ 0; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),← Nat.cast_prod]
    have hp := pos (s:=X.primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h
    exact log_le_log (by exact_mod_cast hp)
      (by exact_mod_cast Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X))
  have hh := (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => log_natCast_nonneg p)).trans he
  rw [← Real.exp_sum,← mul_sum,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3/log X)).trans
    (le_of_eq (div_mul_cancel₀ _ hl.ne'))

theorem small (p : ℕ) (hp : 2 < p) :
    0 ≤ correction p ∧ correction p ≤ 1+3/(p:ℝ) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h3 : 0 < (p:ℝ) := by linarith
  rw [correction]
  refine ⟨by positivity,?_⟩
  rw [show 1+3/(p:ℝ) = (p+3)/(p:ℝ) by field_simp,div_le_div_iff₀ h2 h3]
  nlinarith

theorem local_estimate {X p : ℕ} (hl : 0 < log X) (hh : 1 ≤ log (log X)) (hp : 2 < p) :
    correction p ≤ (if p ≤ ⌊log X⌋₊ then (1+(p:ℝ)⁻¹)^3 else 1)*exp (3/log X * log p) := by
  apply (small p hp).2.trans
  have h1 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  split
  · have he : 1 ≤ exp (3/log X * log p) :=
      one_le_exp_iff.mpr (mul_nonneg (by positivity) (log_natCast_nonneg p))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) he)
    rw [div_eq_mul_inv]
    nlinarith [sq_nonneg ((p:ℝ)⁻¹),show 0 ≤ ((p:ℝ)⁻¹)^3 by positivity]
  · rename_i hu
    have ht := (Nat.floor_lt hl.le).mp (lt_of_not_ge hu)
    have hlog := hh.trans (log_le_log hl ht.le)
    rw [one_mul,add_comm]
    exact (add_le_add_right ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hl ht.le).trans
      (le_mul_of_one_le_right (by positivity) hlog)) 1).trans (add_one_le_exp _)

theorem bound {X : ℕ} (hx : 0 < X) (hl : 0 < log X) (hh : 1 ≤ log (log X))
    (hz : 1 ≤ log ⌊log X⌋₊) :
    singular X ≤ 2*C2*((2*(1+128*log (log X)))^3 * exp 3) := by
  let s := X.primeFactors.filter fun p => 2 < p
  have hs : s ⊆ X.primeFactors := filter_subset _ _
  let u := s.filter fun p => p ≤ ⌊log X⌋₊
  have hu : u ⊆ Ioc 1 ⌊log X⌋₊ := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs (mem_filter.mp hp).1)).one_lt,(mem_filter.mp hp).2⟩
  have he := short hz hu (fun p h => Nat.prime_of_mem_primeFactors (hs (mem_filter.mp h).1))
  have h0 : 0 < (⌊log X⌋₊:ℝ) := by
    by_contra! hv
    have hq := le_antisymm hv (Nat.cast_nonneg _)
    rw [hq,log_zero] at hz
    norm_num at hz
  have ht := log_le_log h0 (Nat.floor_le hl.le)
  have h1 : 0 ≤ ∏ p ∈ u, (1+(p:ℝ)⁻¹) := prod_nonneg fun _ _ => by positivity
  have h2 := pow_le_pow_left₀ h1 (he.trans (by linarith : 2*(1+128*log ⌊log X⌋₊) ≤ 2*(1+128*log (log X)))) 3
  have hc := prod_le_prod (s:=s) (fun p h => (small p (mem_filter.mp h).2).1)
    (fun p h => local_estimate hl hh (mem_filter.mp h).2)
  rw [prod_mul_distrib,← prod_filter,prod_pow] at hc
  rw [singular]
  apply mul_le_mul_of_nonneg_left _ (by linarith [lower])
  exact hc.trans (mul_le_mul h2 (exp_bound hx hl hs)
    (prod_nonneg fun _ _ => (exp_pos _).le) (le_trans (by positivity) h2))

end

#print axioms short
#print axioms exp_bound
#print axioms small
#print axioms local_estimate
#print axioms bound
end GoldbachZfcReduction.CollarGrowth
