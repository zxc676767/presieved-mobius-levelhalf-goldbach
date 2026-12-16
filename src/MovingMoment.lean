import MovingBias

set_option autoImplicit false
namespace GoldbachZfcReduction.MovingMoment
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias

def threshold (X R : ℕ) := start X * R

def Plain (X : ℕ) (η : ℝ) := ∀ m u : ℕ, 0 < m → m ≤ X^2 → root X (1/12) ≤ u → u ≤ X →
  |Paper7Square.plain m u| ≤ η

theorem initial (X : ℕ) {R : ℕ} (hr : 1 ≤ R) : 1 ≤ threshold X R :=
  Nat.mul_pos (Nat.succ_pos _) hr

theorem strand_bound {X R r t : ℕ} {η : ℝ} (hx : 1 ≤ X) (hr : r ∈ Icc 1 R)
    (ht : threshold X R ≤ t) (hu : t ≤ X) (hm : Plain X η) :
    |partialSum (strand X r) t| ≤ η := by
  obtain ⟨hp,hr'⟩ := mem_Icc.mp hr
  have hh : start X ≤ t / r := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left _ hr').trans ht)
  have hl : root X (1/12) ≤ (↑(t/r:ℕ):ℝ) := by
    apply le_trans _ (show (start X:ℝ) ≤ (↑(t/r:ℕ):ℝ) by exact_mod_cast hh)
    rw [start,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hs := BiasKernel.slice X 1 t hp
  simp only [one_pow,one_mul,BiasKernel.extra,Nat.gcd_one_right,Nat.div_one,mul_one] at hs
  unfold partialSum strand
  rw [hs,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (BiasKernel.bound _ _ hp)).trans
  have hrx : r ≤ X := by
    have h1 := Nat.le_mul_of_pos_left R (show 0 < start X from Nat.succ_pos _)
    exact hr'.trans (h1.trans (ht.trans hu))
  exact hm _ _ (Nat.mul_pos hp hx) (by rw [sq]; exact Nat.mul_le_mul_right X hrx)
    hl ((Nat.div_le_self _ _).trans hu)

theorem strand_sum {X R n t : ℕ} {η : ℝ} (hn : n ∈ Icc 1 X)
    (ht : threshold X R ≤ t) (hu : t ≤ X) (hm : Plain X η) :
    |partialSum (terms X R n) t| ≤ (R:ℝ)^2 * Real.log X * η := by
  have hx := (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
  simp only [partialSum,terms]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (R*Real.log X*η) ?_).trans
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  intro r hr
  rw [← mul_sum,abs_mul]
  exact mul_le_mul (atom_bound hn hr) (strand_bound hx hr ht hu hm)
    (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

theorem cancel {X R n t u : ℕ} {η : ℝ} (hn : n ∈ Icc 1 X) (hr : 1 ≤ R)
    (ht : threshold X R ≤ t) (hu : t ≤ u) (hx : u ≤ X) (hm : Plain X η) :
    |moment (terms X R n) u - moment (terms X R n) t| ≤
      2*((R:ℝ)^2 * Real.log X * η)*Real.log X := by
  have hp := (initial X hr).trans ht
  have h0 := (abs_nonneg _).trans (strand_sum hn ht (hu.trans hx) hm)
  apply (variation hp hu (fun i hi =>
    strand_sum hn (ht.trans (mem_Icc.mp hi).1) ((mem_Icc.mp hi).2.trans hx) hm)).trans
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp.trans hu)
    (by exact_mod_cast hx)) (by positivity)

theorem rough {X R n d : ℕ} (hn : n ∈ Icc 1 X) (hd : d ∈ Icc 1 X) :
    |terms X R n d * Real.log d| ≤ (R:ℝ)^2*(Real.log X)^2 := by
  have hlog := Real.log_natCast_nonneg X
  have h1 := (mem_Icc.mp hd).1
  have h2 := Real.log_le_log (show (0:ℝ) < d by exact_mod_cast h1)
    (show (d:ℝ) ≤ X by exact_mod_cast (mem_Icc.mp hd).2)
  rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg d),sq (Real.log X),← mul_assoc]
  apply mul_le_mul _ h2 (Real.log_natCast_nonneg _) (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (R*Real.log X) ?_).trans
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  intro r hr
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (atom_bound hn hr)
  unfold strand
  split
  · exact BiasKernel.bound _ _ h1
  · simp

end

#print axioms initial
#print axioms strand_bound
#print axioms strand_sum
#print axioms cancel
#print axioms rough
end GoldbachZfcReduction.MovingMoment
