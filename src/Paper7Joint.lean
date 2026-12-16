import Paper7Davenport
import Paper7FromOrdinary

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Joint
noncomputable section
open Finset Filter UniformTransfer Paper7Davenport MertensIdentity
open Paper7Theorem12

/-- The single-cutoff, unweighted Mobius exponential-sum input. -/
def Davenport : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop,
    ∀ α ∈ Set.Icc (0:ℝ) 1, ‖∑ j ∈ Icc 1 M, twist α j‖ ≤ C * scale M b

theorem small {M n : ℕ} (hl : 1 ≤ Real.log M) (hn : n ≤ Nat.sqrt M) (α : ℝ) :
    ‖∑ j ∈ Icc 1 n, twist α j‖ ≤ minorCost M := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
  · intro j _
    rw [twist,norm_mul,ReflectionWave.modulus,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (show |(ArithmeticFunction.moebius j : ℝ)| ≤ 1 by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=j)))
  · have he : (n:ℝ) ≤ Nat.sqrt M := by exact_mod_cast hn
    simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    apply he.trans
    rw [minorCost,mul_comm 16,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)

theorem to_maximal (hd : Davenport) : PrefixBound := by
  intro b hb
  obtain ⟨C,hC,h⟩ := hd b hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨1+C*(2:ℝ)^b,by positivity,?_⟩
  filter_upwards [absorb b,eventually_ge_atTop (N*N),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4:ℝ))] with M hx hnx hl
  change 4 ≤ Real.log M at hl
  intro α hα t hu
  rw [mul_div_assoc]
  change _ ≤ _ * scale M b
  have hp : 0 ≤ scale M b := by
    have h1 : 0 < Real.log M := by linarith
    unfold scale; positivity
  by_cases hs : t ≤ Nat.sqrt M
  · apply ((small hx.2.1 hs α).trans hx.2.2).trans
    exact le_mul_of_one_le_left hp (le_add_of_nonneg_right (by positivity))
  have htx := lt_of_not_ge hs
  have hn : N ≤ t := by
    by_contra! he
    exact not_le_of_gt (Nat.sqrt_lt.mp htx)
      ((Nat.mul_le_mul he.le he.le).trans hnx)
  have h2 := (BVSmall.late hl (by have := hx.1; omega) htx hu hb hb).2
  refine (hN t hn α hα).trans ((mul_le_mul_of_nonneg_left h2 hC).trans ?_)
  linarith

theorem at_zero (hd : Davenport) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |S n| ≤ C * scale n b := by
  obtain ⟨C,hC,h⟩ := hd b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  have he : (∑ j ∈ Icc 1 n, twist 0 j) = (S n:ℂ) := by
    simp [twist,ReflectionWave.phase,S,LogMoment.partialSum,MertensIdentity.mu]
  have hu := hn 0 ⟨le_rfl,zero_le_one⟩
  rwa [he,Complex.norm_real,Real.norm_eq_abs] at hu

theorem ordinary (hp : Davenport) : OrdinaryRange.Decay := by
  intro c hc
  obtain ⟨C,hC,h⟩ := at_zero hp (by positivity : (0:ℝ) < c+1)
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [ProgressionDecay.window (by positivity : 0 ≤ c+1) hC h,
    SquareScales.margin c 1 (by norm_num),absorb c] with u hs hm hv
  obtain ⟨h9,hl,_⟩ := hv
  have hu : 1 ≤ u := by omega
  have h0 : 0 < Real.log u := by linarith
  have h1 := Real.rpow_pos_of_pos h0 c
  rw [SquareScales.root,Real.rpow_one] at hm
  have ht := MertensFloor.bridge hu rfl
    (by positivity : 0 ≤ C/(Real.log u)^(c+1)) hs
  apply ht.trans
  rw [add_div (1:ℝ) (4*C)]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  · apply le_trans (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log u ≤ 2*Real.log u)
      (by positivity : 0 ≤ 2*(C/(Real.log u)^(c+1))))
    rw [Real.rpow_add h0,Real.rpow_one]
    exact le_of_eq (by field_simp; ring)

theorem combined (hd : Davenport) :
    (Statement ∧ Window 22) ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ k ∈ Icc 1 (2*X), |Paper7Cut.S2 k 1 (k-2)|^2) ≤ C*X^3/(Real.log X)^A) :=
  ⟨Paper7FromOrdinary.theorem12 (ordinary hd),fun _ ha => paper (to_maximal hd) ha⟩

end

#print axioms small
#print axioms to_maximal
#print axioms at_zero
#print axioms ordinary
#print axioms combined
end GoldbachZfcReduction.Paper7Joint
