import ConductorSum

set_option autoImplicit false
namespace GoldbachZfcReduction.PrincipalBias
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias SquareMain Paper7Series ConductorMain

theorem anchor_bound {X : ℕ} (hl : 1 ≤ Real.log X) :
    |EndpointMeans.anchor X| ≤ 6 * (Real.log X)^3 := by
  have hp : 0 < Real.log X := by linarith
  rw [EndpointMeans.anchor,abs_neg,moment]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 X, (d.totient:ℝ)⁻¹*Real.log X := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
      refine mul_le_mul ?_ (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
        (Real.log_natCast_nonneg _) (by positivity)
      rw [coeff,one_mul,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (MertensIdentity.unit d)).trans
      unfold localFactor
      split <;> simp [abs_of_nonneg (by positivity : 0 ≤ (d.totient:ℝ)⁻¹)]
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right (BVArithmetic.totient_sum hl le_rfl) hp.le).trans
      exact le_of_eq (by ring)

theorem growth : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop, Even X →
    |singular X| ≤ D * (Real.log X)^3 := by
  obtain ⟨J,hj,hJ⟩ := AnchorUniform.normalized PerronDecay.ordinary_decay (A:=1) (by norm_num)
  refine ⟨6+J,by positivity,?_⟩
  filter_upwards [absorb 1,hJ] with X hX h
  intro he
  have hl := hX.2.1
  have ht := h he
  rw [Real.rpow_one] at ht
  have hv := (abs_sub_abs_le_abs_sub (singular X) (EndpointMeans.anchor X))
  rw [abs_sub_comm] at hv
  have hh := (div_le_self hj hl).trans (le_mul_of_one_le_right hj (one_le_pow₀ hl (n:=3)))
  linarith only [hv,ht,hh,anchor_bound hl]

theorem trim {X : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log X) :
    |bias X (X-2) 1 - ModThree.psi X| ≤ 5 * (Real.log X)^2 := by
  have he := transfer (q:=1) (t:=X-2) hl (Nat.sub_le _ _) Nat.one_pos (by omega)
    (Nat.coprime_one_left X)
  have hh : prefixSum X 1 (X-2) = ModThree.psi (X-2) := by
    simp [prefixSum,ModThree.psi,Nat.ModEq,Nat.mod_one]
  rw [hh,Nat.totient_one,Nat.cast_one,one_mul,Nat.divisors_one,sum_singleton,
    abs_sub_comm] at he
  have hp : ModThree.psi X = ModThree.psi (X-2) + ArithmeticFunction.vonMangoldt (X-1) +
      ArithmeticFunction.vonMangoldt X := by
    unfold ModThree.psi
    nth_rw 1 [show X=X-1+1 by omega]
    rw [sum_Icc_succ_top (by omega)]
    nth_rw 1 [show X-1=X-2+1 by omega]
    rw [sum_Icc_succ_top (by omega),show X-2+1=X-1 by omega,show X-1+1=X by omega]
  have h1 : ArithmeticFunction.vonMangoldt (X-1) ≤ Real.log X :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < X-1 by omega)) (by exact_mod_cast Nat.sub_le X 1))
  have h2 := ArithmeticFunction.vonMangoldt_le_log (n:=X)
  have h3 := ArithmeticFunction.vonMangoldt_nonneg (n:=X-1)
  have h4 := ArithmeticFunction.vonMangoldt_nonneg (n:=X)
  obtain ⟨ha,hb⟩ := abs_le.mp he
  rw [hp]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem coefficient {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      |bias X (X-2) 1 - X| ≤ B * scale X A := by
  obtain ⟨C,hc,hC⟩ := PsiFromMobius.quantitative A ha
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [absorb A,hC] with X hv h
  obtain ⟨h9,hl,hu⟩ := hv
  have hs : (1:ℝ) ≤ Nat.sqrt X :=
    by exact_mod_cast (Nat.le_sqrt'.mpr (by norm_num; omega : (1:ℕ)^2 ≤ X))
  rw [add_mul,one_mul]
  apply (abs_sub_le _ (ModThree.psi X) _).trans
  apply add_le_add _ h
  apply (trim h9 hl).trans
  apply le_trans _ hu
  unfold minorCost
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem principal {A : ℝ} (ha : 0 < A) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |main X (MovingScale.level X A) - (X*singular X + secondary X (MovingScale.level X A))| ≤
          F * scale X A := by
  obtain ⟨B,hb,hB⟩ := coefficient (by linarith : 0 < A+3)
  obtain ⟨D,hd,hD⟩ := growth
  refine ⟨B*D,by positivity,?_⟩
  filter_upwards [absorb A,hB,hD] with X hX hu hv
  intro he
  have hl := hX.2.1
  have hp : 0 < Real.log X := by linarith
  rw [ConductorMain.principal (MovingScale.levels ha hl).1,add_sub_add_right_eq_sub,
    ← sub_mul,abs_mul]
  apply (mul_le_mul hu (hv he) (abs_nonneg _) (by unfold scale; positivity)).trans
  unfold scale
  rw [Real.rpow_add hp,show (Real.log X)^(3:ℝ) = (Real.log X)^3 by
    exact_mod_cast Real.rpow_natCast (Real.log X) 3]
  exact le_of_eq (by field_simp; ring)

end

#print axioms anchor_bound
#print axioms growth
#print axioms trim
#print axioms coefficient
#print axioms principal
end GoldbachZfcReduction.PrincipalBias
