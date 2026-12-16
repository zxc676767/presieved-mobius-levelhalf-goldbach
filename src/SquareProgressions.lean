import SquareTail

/- One unweighted progression envelope at level Z²Y. No divisor-weighted
   Bombieri--Vinogradov input is built into this transfer. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareProgressions
noncomputable section
open Finset Paper7Cut WeightedPan BadModulus DivisorTail SquareCoordinates
open SquareTail LevelHalf ProgressionBridge
open ArithmeticFunction (vonMangoldt moebius)

def model (X q : ℕ) : ℝ := ((X-2:ℕ):ℝ)*localFactor X q
def cost (X Y Z : ℕ) (F : ℕ → ℝ) :=
  (Z:ℝ)*(1+Real.log Z)*(Real.log X*((∑ q ∈ Icc 2 (Z^2*Y), F q)+Y*Real.log X))

theorem psi_prog (X q : ℕ) : psi X q = prog X q 1 := by
  rw [psi,prog,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
  simp only [Nat.modEq_iff_dvd' hn']

theorem remainder {X Q q : ℕ} {F : ℕ → ℝ} (hx : 1 ≤ X)
    (hf : Envelope X Q F) (hq : q ∈ Icc 2 Q) :
    |psi X q - model X q| ≤ F q + Real.log X := by
  rw [psi_prog,model]
  by_cases hc : Nat.Coprime q X
  · apply le_add_of_le_of_nonneg _ (Real.log_nonneg (by exact_mod_cast hx))
    exact hf.coprime q hq hc (X-2) (Nat.sub_le _ _)
  · rw [localFactor,if_neg hc,mul_zero,sub_zero]
    exact le_add_of_nonneg_of_le (hf.nonneg q hq) (prog_nonunit hx hc 1)

theorem mod_range {a b Y Z : ℕ} (ha : a ∈ Icc 2 Z) (hb : b ∈ Icc 1 Y) :
    a^2*b ∈ Icc 2 (Z^2*Y) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp hb
  exact mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 2^2*1)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) h1),
    Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) h2⟩

theorem row_total {a Y Z : ℕ} {F : ℕ → ℝ} (ha : a ∈ Icc 2 Z)
    (hf : ∀ q ∈ Icc 2 (Z^2*Y), 0 ≤ F q) :
    (∑ b ∈ Icc 1 Y, F (a^2*b)) ≤ ∑ q ∈ Icc 2 (Z^2*Y), F q := by
  have hp : 0 < a^2 := pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp ha).1) _
  have hi : Function.Injective (fun b => a^2*b) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  rw [← sum_image hi.injOn]
  apply sum_le_sum_of_subset_of_nonneg _ (fun q h _ => hf q h)
  intro q hq
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  exact mod_range ha hb

theorem block_sub (a Y : ℕ) (P R : ℕ → ℝ) :
    block Y a P - block Y a R = block Y a (fun q => P q-R q) := by
  simp only [block,mul_sub,sum_sub_distrib]

theorem block_error {X Y Z a : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X) (ha : a ∈ Icc 2 Z)
    {F : ℕ → ℝ} (hf : Envelope X (Z^2*Y) F) :
    |block Y a (psi X) - block Y a (model X)| ≤
      tau a*(Real.log X*((∑ q ∈ Icc 2 (Z^2*Y), F q)+Y*Real.log X)) := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  have hp := (mem_Icc.mp ha).1
  rw [block_sub,block_eq (show 0 < a by omega)]
  apply le_trans (b := tau a * ∑ b ∈ Icc 1 Y, Real.log X*(F (a^2*b)+Real.log X))
  · apply majorize
    · exact fun _ h => mul_nonneg hl (add_nonneg (hf.nonneg _ (mod_range ha h)) hl)
    intro z hz
    obtain ⟨hd,hu⟩ := mem_Icc.mp (merge hz).1
    have hb := (mem_product.mp (mem_filter.mp hz).1).2
    rw [abs_mul]
    exact mul_le_mul (coeff hd (hu.trans hy) a) (remainder hx hf (mod_range ha hb))
      (abs_nonneg _) hl
  · rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (row_total ha hf.nonneg) le_rfl) hl) (by unfold tau; positivity)

theorem small_error {X Y Z : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X)
    {F : ℕ → ℝ} (hf : Envelope X (Z^2*Y) F) :
    (∑ a ∈ Icc 2 Z, |block Y a (psi X) - block Y a (model X)|) ≤ cost X Y Z F := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  apply (sum_le_sum (s:=Icc 2 Z) fun a ha => block_error hx hy ha hf).trans
  rw [← sum_mul,cost]
  have h0 := sum_nonneg hf.nonneg
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_trans _ (tau_sum Z)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    (fun _ _ _ => by unfold tau; positivity)

theorem cost_bound {X Y Z : ℕ} {A B : ℝ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log X) (hz : 1 ≤ Z) (hzu : Z ≤ X)
    (hlog : (Z:ℝ) ≤ (Real.log X)^(A+4))
    (hq : Z^2*Y ≤ Nat.sqrt X) (hc : UniformTransfer.minorCost X ≤ UniformTransfer.scale X A)
    (hf : Envelope X (Z^2*Y) F)
    (ht : (∑ q ∈ Icc 2 (Z^2*Y), F q) ≤ B*UniformTransfer.scale X (2*A+6)) :
    cost X Y Z F ≤ (2*B+1)*UniformTransfer.scale X A := by
  have hp : 0 < Real.log X := by linarith
  have hz' : (0:ℝ) < Z := by exact_mod_cast hz
  have h1 := Real.log_le_log hz' (by exact_mod_cast hzu : (Z:ℝ) ≤ X)
  have h2 := Real.log_le_sub_one_of_pos hz'
  have hs : 0 ≤ ∑ q ∈ Icc 2 (Z^2*Y), F q := sum_nonneg hf.nonneg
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

end

#print axioms cost_bound
#print axioms psi_prog
#print axioms remainder
#print axioms mod_range
#print axioms row_total
#print axioms block_sub
#print axioms block_error
#print axioms small_error
end GoldbachZfcReduction.SquareProgressions
