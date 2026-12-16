import PowerReciprocal

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerLengths
noncomputable section
open Filter Finset Real Paper7PrimeRows PowerWindow PowerReciprocal WeightedPan ChebyshevBudget
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def stop (X p : ℕ) := (X-2)/p
def mult (p : ℕ) := (p:ℝ)/((p:ℝ)-1)
def lengthSum (X Y : ℕ) := ∑ p ∈ active X Y, mult p*((stop X p:ℝ)-Y)

variable {X Y p : ℕ}

theorem bounds (hp : p ∈ active X Y) :
    Y < p ∧ Nat.Prime p ∧ Y < stop X p ∧ p*stop X p ≤ X ∧ X < p*(stop X p+1)+2 := by
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
  obtain ⟨hy,he⟩ := mem_Ioc.mp hi
  have hh := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp he
  have hl : Y+1 ≤ stop X p :=
    (Nat.le_div_iff_mul_le hpr.pos).mpr (by rw [Nat.mul_comm]; exact hh)
  have hd : p*stop X p ≤ X-2 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht : X-2 < p*(stop X p+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hpr.pos).mp (Nat.lt_succ_self _)
  exact ⟨hy,hpr,hl,by omega,by omega⟩

theorem factor_bound (hp : p.Prime) : 0 ≤ mult p ∧ mult p ≤ 2 := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : 0 < (p:ℝ)-1 := by linarith
  unfold mult
  exact ⟨by positivity,(div_le_iff₀ h2).mpr (by linarith)⟩

theorem size_sum (h : Good X Y) :
    (active X Y).card * (Y:ℝ) ≤ 16*X/log X := by
  have hs : active X Y ⊆ Icc 1 (dual X Y) := by
    intro p hp
    exact mem_Icc.mpr ⟨(bounds hp).2.1.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have hh : (∑ _p ∈ active X Y, log X / 4) ≤ psiSum (dual X Y) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f:=fun d => vonMangoldt d)
      (fun _ _ _ => vonMangoldt_nonneg))
    refine sum_le_sum fun p hp => ?_
    rw [vonMangoldt_apply_prime (bounds hp).2.1]
    exact h.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [h.low]))
      (by exact_mod_cast (bounds hp).1.le))
  rw [sum_const,nsmul_eq_mul] at hh
  have hu : (dual X Y:ℝ)*(Y:ℝ) ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_left (dual X Y) (Nat.le_succ Y)).trans (product_le X Y)
  rw [le_div_iff₀ (by linarith [h.big] : 0 < log X)]
  linarith only [mul_le_mul_of_nonneg_right (hh.trans (CollarReciprocal.crude _)) (Nat.cast_nonneg (α:=ℝ) Y),hu]

theorem one_row (h : Good X Y) (hp : p ∈ active X Y) :
    0 ≤ (X:ℝ)*((p:ℝ)-1)⁻¹ - mult p*((stop X p:ℝ)-Y) ∧
      (X:ℝ)*((p:ℝ)-1)⁻¹ - mult p*((stop X p:ℝ)-Y) ≤ 4*(Y:ℝ) := by
  obtain ⟨_,hpr,_,hh,ht⟩ := bounds hp
  have hl : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast h.low
  have hu : (p:ℝ)*stop X p ≤ X := by exact_mod_cast hh
  have hv : (X:ℝ) ≤ (p:ℝ)*(stop X p+1:ℝ)+2 := by exact_mod_cast ht.le
  have hg : 0 < (p:ℝ)-1 := by linarith
  rw [mult,← div_eq_mul_inv,div_mul_eq_mul_div,← sub_div]
  exact ⟨div_nonneg (by nlinarith) hg.le,(div_le_iff₀ hg).mpr (by nlinarith)⟩

theorem gap (h : Good X Y) :
    0 ≤ (X:ℝ)*sumInv X Y - lengthSum X Y ∧
    (X:ℝ)*sumInv X Y - lengthSum X Y ≤ 64*X/log X := by
  rw [sumInv,lengthSum,mul_sum,← sum_sub_distrib]
  refine ⟨sum_nonneg fun _ hp => (one_row h hp).1,?_⟩
  apply (sum_le_sum fun p hp => (one_row h hp).2).trans
  rw [sum_const,nsmul_eq_mul]
  have hh := size_sum h
  rw [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem scale_sum (X Y : ℕ) :
    ∑ p ∈ active X Y, mult p * (stop X p:ℝ) ≤ X*sumInv X Y := by
  rw [sumInv,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hpr,_,hh,_⟩ := bounds hp
  have hl : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  rw [mult,div_mul_eq_mul_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by linarith)

end

#print axioms bounds
#print axioms factor_bound
#print axioms size_sum
#print axioms one_row
#print axioms gap
#print axioms scale_sum
end GoldbachZfcReduction.PowerLengths
