import BiasMean

set_option autoImplicit false
namespace GoldbachZfcReduction.BiasError
noncomputable section
open Finset Paper7Cut WeightedPan BadModulus DivisorTail SquareCoordinates
open SquareTail LevelHalf ConductorBias SquareProgressions SquareTransfer UniformTransfer

theorem deviation {X R Q q : ℕ} (hl : 1 ≤ Real.log X) (hr : 1 ≤ R)
    (hu : Q ≤ X) (hq : q ∈ Icc 2 Q) :
    |psi X q - ConductorBias.low X (X-2) R q| ≤ excess X R q + Real.log X := by
  rw [psi_prog]
  obtain ⟨hp,hq'⟩ := mem_Icc.mp hq
  by_cases hc : Nat.Coprime q X
  · exact (ConductorBias.estimate hl (Nat.sub_le X 2) hr (by omega) (hq'.trans hu) hc).trans
      (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · rw [ConductorBias.low,localFactor,if_neg hc,mul_zero,sub_zero]
    exact le_add_of_nonneg_of_le (excess_pos ..) (prog_nonunit (by omega) hc 1)

theorem per_block {X R Y Z a : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X) (ha : a ∈ Icc 2 Z)
    (hlg : 1 ≤ Real.log X) (hr : 1 ≤ R) (hq : Z^2*Y ≤ X) :
    |block Y a (psi X) - block Y a (ConductorBias.low X (X-2) R)| ≤
      tau a*(Real.log X*((∑ q ∈ Icc 2 (Z^2*Y), excess X R q)+Y*Real.log X)) := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  have hp := (mem_Icc.mp ha).1
  rw [block_sub,block_eq (show 0 < a by omega)]
  apply le_trans (b := tau a * ∑ b ∈ Icc 1 Y, Real.log X*(excess X R (a^2*b)+Real.log X))
  · apply majorize
    · exact fun _ _ => mul_nonneg hl (add_nonneg (excess_pos ..) hl)
    intro z hz
    obtain ⟨hd,hu⟩ := mem_Icc.mp (merge hz).1
    have hb := (mem_product.mp (mem_filter.mp hz).1).2
    rw [abs_mul]
    exact mul_le_mul (coeff hd (hu.trans hy) a) (deviation hlg hr hq (mod_range ha hb))
      (abs_nonneg _) hl
  · rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (row_total ha (fun q _ => excess_pos X R q)) le_rfl) hl) (by unfold tau; positivity)

theorem small_error {X R Y Z : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X)
    (hlg : 1 ≤ Real.log X) (hr : 1 ≤ R) (hq : Z^2*Y ≤ X) :
    (∑ a ∈ Icc 2 Z, |block Y a (psi X) - block Y a (ConductorBias.low X (X-2) R)|) ≤ cost X Y Z (excess X R) := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  apply (sum_le_sum (s:=Icc 2 Z) fun a ha => per_block hx hy ha hlg hr hq).trans
  rw [← sum_mul,cost]
  have h0 := sum_nonneg (s:=Icc 2 (Z^2*Y)) fun q _ => excess_pos X R q
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_trans _ (tau_sum Z)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    (fun _ _ _ => by unfold tau; positivity)

theorem charge {X Y Z : ℕ} {A B : ℝ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log X) (hz : 1 ≤ Z) (hzu : Z ≤ X)
    (hlog : (Z:ℝ) ≤ (Real.log X)^(A+4))
    (hq : Z^2*Y ≤ Nat.sqrt X) (hc : UniformTransfer.minorCost X ≤ UniformTransfer.scale X A)
    (hf : ∀ q ∈ Icc 2 (Z^2*Y), 0 ≤ F q)
    (ht : (∑ q ∈ Icc 2 (Z^2*Y), F q) ≤ B*UniformTransfer.scale X (2*A+6)) :
    cost X Y Z F ≤ (2*B+1)*UniformTransfer.scale X A := by
  have hp : 0 < Real.log X := by linarith
  have hz' : (0:ℝ) < Z := by exact_mod_cast hz
  have h1 := Real.log_le_log hz' (by exact_mod_cast hzu : (Z:ℝ) ≤ X)
  have h2 := Real.log_le_sub_one_of_pos hz'
  have hs : 0 ≤ ∑ q ∈ Icc 2 (Z^2*Y), F q := sum_nonneg hf
  have h3 : (Z:ℝ)*(1+Real.log Z)*Y ≤ (Nat.sqrt X:ℝ) := by
    apply le_trans _ (show (Z:ℝ)^2*Y ≤ (Nat.sqrt X:ℝ) by exact_mod_cast hq)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hz'.le)
      (Nat.cast_nonneg _)
  have h4 : (Z:ℝ)*(1+Real.log Z) ≤ (Real.log X)^(A+4)*(2*Real.log X) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log Z ≤ 2*Real.log X) hz'.le).trans
      (mul_le_mul_of_nonneg_right hlog (by positivity))
  have ha := mul_le_mul h4 (mul_le_mul_of_nonneg_left ht hp.le) (mul_nonneg hp.le hs) (by positivity)
  have he : (Real.log X)^(A+4)*(2*Real.log X) *
      (Real.log X * (B*UniformTransfer.scale X (2*A+6))) = 2*B*UniformTransfer.scale X A := by
    unfold UniformTransfer.scale
    rw [show 2*A+6 = (A+4)+2+A by ring,Real.rpow_add hp (A+4+2) A,
      Real.rpow_add hp (A+4) 2,Real.rpow_two]
    have h5 := Real.rpow_pos_of_pos hp (A+4)
    have h6 := Real.rpow_pos_of_pos hp A
    field_simp
    ring
  rw [he] at ha
  unfold UniformTransfer.minorCost at hc
  unfold cost
  linarith only [ha,hc,mul_le_mul_of_nonneg_right h3 (sq_nonneg (Real.log X)),
    show 0 ≤ (Nat.sqrt X:ℝ)*(Real.log X)^2 by positivity]

theorem estimate {X R Y Z : ℕ} {A B C : ℝ} (hz : 1 ≤ Z) (hu : Z ≤ Y) (hy : Y ≤ X)
    (hl : 1 ≤ Real.log X) (hZ : Z = ⌊(Real.log X)^(A+4)⌋₊)
    (hq : Z^2*Y ≤ Nat.sqrt X) (hc : minorCost X ≤ scale X A)
    (hp : 0 ≤ C) (hm : BiasMean.Mean X (X-2) R Y Z (C/(Real.log X)^(A+3))) (hr : 1 ≤ R)
    (htotal : (∑ q ∈ Icc 2 (Z^2*Y), excess X R q) ≤ B*scale X (2*A+6)) :
    |branch X Y| ≤ (10+2*B+12*C)*scale X A := by
  have hx := hz.trans (hu.trans hy)
  have hL : 0 < Real.log X := by linarith
  have hlo : (Z:ℝ) ≤ (Real.log X)^(A+4) := by rw [hZ]; exact Nat.floor_le (by positivity)
  have hhi : (Real.log X)^(A+4) ≤ (Z:ℝ)+1 := by rw [hZ]; exact (Nat.lt_floor_add_one _).le
  have hcost := charge hl hz (hu.trans hy) hlo hq hc (fun q _ => excess_pos X R q) htotal
  have hmain := BiasMean.log_bound hu hy hl hp hm
  have htail := SquareTail.log_tail hx hl hy (hu.trans hy) A hhi
  have hpow := (small_costs hl (Nat.zero_le _)).2.1.trans hc
  simp only [Nat.cast_zero,zero_mul,add_zero] at hpow
  have hb : |branch X Y| ≤ |powers X| +
      ((∑ a ∈ Icc 2 Z, |block Y a (psi X)-block Y a (ConductorBias.low X (X-2) R)|) +
       ∑ a ∈ Icc 2 Z, |block Y a (ConductorBias.low X (X-2) R)|) +
       ∑ a ∈ Icc (Z+1) X, |block Y a (psi X)| := by
    rw [split hz (hu.trans hy)]
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_sum_le_sum_abs _ _)
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  linarith only [hb,(power_abs hx).trans hpow,(small_error hx hy hl hr (hq.trans (Nat.sqrt_le_self _))).trans hcost,hmain,htail]

end

#print axioms deviation
#print axioms per_block
#print axioms small_error
#print axioms charge
#print axioms estimate
end GoldbachZfcReduction.BiasError
