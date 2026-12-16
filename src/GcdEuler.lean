import GcdMass

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdEuler
noncomputable section
open Finset Real Filter GcdKernel LevelHalf
open ArithmeticFunction (prodPrimeFactors_apply)
open scoped Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def block (X a p : ℕ) := ∑' i : ℕ, GcdKernel.val X a (p^i)

variable {a p X N : ℕ}

theorem primeSum (X a : ℕ) (hp : p.Prime) :
    block X a p = 1 + loc X a p/((p:ℝ)-1) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr h0.le)
    (inv_lt_one_of_one_lt₀ h1)).mul_left (loc X a p/(p:ℝ))
  have hv : ∀ i : ℕ, GcdKernel.val X a (p^(i+1)) = loc X a p/(p:ℝ) * (p:ℝ)⁻¹^i := by
    intro i
    have hn := pow_ne_zero (i+1) hp.ne_zero
    rw [GcdKernel.val,GcdKernel.G,prodPrimeFactors_apply hn,Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp,
      prod_singleton,Nat.cast_pow,pow_succ',div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_pow]
    ring
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  have hh : GcdKernel.val X a (p^0) = 1 := by simp [GcdKernel.val,GcdKernel.G]
  simp only [sum_range_one,hh,add_sub_cancel_left,hv]
  convert hg using 1
  have ht : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp

theorem finiteProduct (X : ℕ) (ha : 0 < a) :
    ∏ p ∈ a.primeFactors, block X a p = a * localFactor X a := by
  by_cases hc : a.Coprime X
  · have he (p : ℕ) (hp : p ∈ a.primeFactors) :
        block X a p = (p:ℝ)/((↑(p-1:ℕ)):ℝ) := by
      obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
      have hx := h1.coprime_iff_not_dvd.mp (hc.of_dvd_left h2)
      have hv : (1:ℝ) < p := by exact_mod_cast h1.one_lt
      rw [primeSum X a h1,loc,if_pos h2,if_neg hx,Nat.cast_sub h1.one_le,Nat.cast_one]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    rw [prod_congr rfl he,prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,localFactor,if_pos hc,← div_eq_mul_inv]
    have ht : 0 < ∏ p ∈ a.primeFactors, (p-1) :=
      prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
    have hx := Nat.totient_pos.mpr ha
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (a.totient:ℝ)]
    exact_mod_cast Nat.totient_mul_prod_primeFactors a
  obtain ⟨p,hp,hpa,hpx⟩ := BadModulus.common_prime hc
  have hv : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [localFactor,if_neg hc,mul_zero]
  apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩)
  rw [primeSum X a hp,loc,if_pos hpa,if_pos hpx]
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith]

theorem finiteLimit (X : ℕ) (ha : 0 < a) (hn : a < N) :
    ∏ p ∈ Nat.primesBelow N, block X a p = a * localFactor X a := by
  rw [← finiteProduct X ha]
  symm
  have hs : a.primeFactors ⊆ Nat.primesBelow N := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd ha h2).trans_lt hn,h1⟩
  apply prod_subset hs
  intro p hp h
  have ht := (Nat.mem_primesBelow.mp hp).2
  have hh : ¬ p ∣ a := fun hd => h (Nat.mem_primeFactors.mpr ⟨ht,hd,ha.ne'⟩)
  rw [primeSum X a ht,loc,if_neg hh,zero_div,add_zero]

theorem bound (X : ℕ) (ha : 0 < a) (n : ℕ) :
    ‖GcdKernel.val X a n‖ ≤ a * ‖KernelSeries.value a n‖ := by
  by_cases hn : n=0
  · simp [hn,GcdKernel.val,KernelSeries.value]
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact GcdMass.tailPoint X ha (Nat.pos_of_ne_zero hn)

theorem summableNorm (X : ℕ) (ha : 0 < a) : Summable (fun n => ‖GcdKernel.val X a n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound X ha)
    ((KernelSeries.absolute ha).mul_left (a:ℝ))

theorem identify (X : ℕ) (ha : 0 < a) :
    ∑' n, GcdKernel.val X a n = a * localFactor X a := by
  have hm : (GcdKernel.G X a).IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have he : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, block X a p)
      atTop (𝓝 (∑' n, GcdKernel.val X a n)) := by
    apply EulerProduct.eulerProduct _ _ (summableNorm X ha)
    · simp [GcdKernel.val]
    · simp [GcdKernel.val,hm.map_one]
    · intro i j h
      rw [GcdKernel.val,GcdKernel.val,GcdKernel.val,hm.map_mul_of_coprime h,Nat.cast_mul,div_mul_div_comm]
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop a] with N hn
  exact (finiteLimit X ha hn).symm

end

#print axioms primeSum
#print axioms finiteProduct
#print axioms finiteLimit
#print axioms bound
#print axioms summableNorm
#print axioms identify
end GoldbachZfcReduction.GcdEuler
