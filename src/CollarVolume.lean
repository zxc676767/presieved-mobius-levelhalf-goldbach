import CollarMass
import Mathlib.NumberTheory.EulerProduct.Basic

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarVolume
noncomputable section
open Finset Real CollarMass EulerLocal Paper7Series

def gain (X p : ℕ) : ℝ := if p ∣ X then 1/((p:ℝ)-1) else 2/((p:ℝ)-2)
def factor (p : ℕ) := (1-(p:ℝ)⁻¹)⁻¹
def pool (z : ℕ) := oddSet (z+1)
def reciprocal : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

variable {z X p : ℕ}

theorem members (h : p ∈ pool z) : 2 < p ∧ p ≤ z ∧ Nat.Prime p := by
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hm
  exact ⟨ht,Nat.le_of_lt_succ hl,hp⟩

theorem euler (z : ℕ) : log z ≤ ∏ p ∈ (z+1).primesBelow, factor p := by
  have h : ∀ {p : ℕ}, p.Prime → ‖reciprocal p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h (z+1)).2
  let s := Icc 1 z
  let e : ↥s → ↥(Nat.smoothNumbers (z+1)) := fun n =>
    ⟨n.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have he : Function.Injective e := fun _ _ eq => Subtype.ext (congrArg (fun j : ↥(Nat.smoothNumbers (z+1)) => j.val) eq)
  have ht := sum_le_hasSum (s.attach.image e)
    (fun n _ => show (0:ℝ) ≤ (n.val:ℝ)⁻¹ by positivity) hh
  rw [sum_image he.injOn] at ht
  change ∑ i ∈ s.attach, reciprocal i.val ≤ _ at ht
  rw [sum_attach] at ht
  have hl := log_le_harmonic_floor z (Nat.cast_nonneg z)
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum] at hl
  simp only [Rat.cast_inv,Rat.cast_natCast] at hl
  exact hl.trans ht

theorem odd_bound (hz : 2 ≤ z) : log z ≤ 2 * ∏ p ∈ pool z, factor p := by
  have he : (z+1).primesBelow.erase 2 = pool z := by
    ext p
    rw [mem_erase,pool,oddSet,mem_filter,Nat.mem_primesBelow]
    by_cases h : p.Prime
    · have := h.two_le
      simp only [h,and_true]
      omega
    · simp [h]
  have ht := Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hz,Nat.prime_two⟩
  have hh := euler z
  rw [← mul_prod_erase _ _ ht,he,show factor 2 = 2 by norm_num [factor]] at hh
  exact hh

theorem level (X : ℕ) (hp : 2 < p) :
    0 ≤ gain X p ∧ gain X p ≤ 6/(p:ℝ) ∧ gain X p ≤ p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h3 : 0 < (p:ℝ) := by linarith
  unfold gain
  split <;> refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ h1 h3]; linarith
  · rw [div_le_iff₀ h1]; nlinarith
  · rw [div_le_div_iff₀ h2 h3]; linarith
  · rw [div_le_iff₀ h2]; nlinarith

theorem factor_le (X : ℕ) (hp : 2 < p) :
    factor p ^ 2 ≤ (1+gain X p)*(if p ∣ X then correction p else 1) := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have h3 : 0 < (p:ℝ) := by linarith
  have h4 : factor p = (p:ℝ)/(p-1) := by
    rw [factor,← one_div,div_eq_div_iff (by have := inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ) < p); linarith) h1.ne']
    field_simp
  rw [h4,show (1+gain X p)*(if p ∣ X then correction p else 1) = (p:ℝ)/(p-2) by
    unfold gain correction
    split <;> field_simp]
  rw [div_pow,div_le_div_iff₀ (by positivity) h2]
  nlinarith

theorem ge_one {s : Finset ℕ} (h : ∀ p ∈ s, 1 ≤ correction p) :
    1 ≤ ∏ p ∈ s, correction p := by
  have hh : (∏ _ ∈ s, (1:ℝ)) = 1 := prod_const_one
  exact hh.ge.trans (prod_le_prod (fun _ _ => zero_le_one) h)

theorem penalty (hx : 0 < X) (z : ℕ) :
    (∏ p ∈ pool z, if p ∣ X then correction p else 1) ≤ singular X := by
  let s := (pool z).filter fun p => p ∣ X
  let t := X.primeFactors.filter fun p => 2 < p
  have hs : s ⊆ t := by
    intro p h
    obtain ⟨hp,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(members hp).2.2,hd,hx.ne'⟩,(members hp).1⟩
  have h1 (p : ℕ) (hp : p ∈ t) : 1 ≤ correction p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [correction,le_div_iff₀ (by linarith)]
    linarith
  have h2 : 1 ≤ ∏ p ∈ s, correction p := ge_one (fun p h => h1 p (hs h))
  have h3 : 1 ≤ ∏ p ∈ t \ s, correction p := ge_one (fun p h => h1 p (mem_sdiff.mp h).1)
  rw [← prod_filter]
  change ∏ p ∈ s, correction p ≤ 2*C2*(∏ p ∈ t, correction p)
  rw [← prod_sdiff hs]
  exact (le_mul_of_one_le_left (by linarith : 0 ≤ ∏ p ∈ s, correction p) h3).trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans h3) (zero_le_one.trans h2)) (by linarith [lower]))

theorem volume (hx : 0 < X) (hz : 1 ≤ log z) (hz' : 2 ≤ z) :
    (log z)^2 ≤ 8 * mass (pool z) (z^128) (gain X) * singular X := by
  have hm := retain (h:=gain X) (s:=pool z) hz
    (fun _ h => mem_Ioc.mpr ⟨by linarith [(members h).1],(members h).2.1⟩)
    (fun _ h => (members h).2.2) (fun _ h => (level X (members h).1).1)
    (fun _ h => (level X (members h).1).2.1)
  have he := prod_le_prod (s:=pool z) (fun p _ => sq_nonneg (factor p))
    (fun p h => factor_le X (members h).1)
  rw [prod_mul_distrib,prod_pow] at he
  have h0 : 0 ≤ ∏ p ∈ pool z, (1+gain X p) :=
    prod_nonneg fun p h => add_nonneg zero_le_one (level X (members h).1).1
  have hh := he.trans ((mul_le_mul_of_nonneg_left (penalty hx z) h0).trans
    (mul_le_mul_of_nonneg_right hm (zero_le_one.trans (positive X))))
  nlinarith only [pow_le_pow_left₀ (log_natCast_nonneg z) (odd_bound hz') 2,hh]

end

#print axioms members
#print axioms euler
#print axioms odd_bound
#print axioms level
#print axioms factor_le
#print axioms ge_one
#print axioms penalty
#print axioms volume
end GoldbachZfcReduction.CollarVolume
