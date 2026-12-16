import Paper7Deletion
import Paper7Normalized

set_option autoImplicit false
namespace GoldbachZfcReduction.MovingBias
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment SquareMain QuarterRange
open BVConductor (primitive)

open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

def atom (X n r : ℕ) : ℝ :=
  ∑ χ ∈ primitive r, (χ (X:ZMod r)⁻¹ * (χ n * (vonMangoldt n : ℂ))).re

def strand (X r d : ℕ) := if r ∣ d then coeff X 1 d else 0

def terms (X R n d : ℕ) := ∑ r ∈ Icc 1 R, atom X n r * strand X r d

def edge (X R Y d : ℕ) :=
  ConductorBias.low X (X-2) R d - ConductorBias.low X (cut X Y d - 1) R d

def model (X R U : ℕ) :=
  ∑ d ∈ Icc 1 U, weight d * ConductorBias.low X (X-2) R d

theorem atom_sum (X t r : ℕ) : bias X t r = ∑ n ∈ Icc 1 t, atom X n r := by
  unfold bias atom BVCharacter.twist
  rw [sum_comm (s:=Icc 1 t)]
  simp only [mul_sum,Complex.re_sum]

theorem atom_bound {X R n r : ℕ} (hn : n ∈ Icc 1 X) (hr : r ∈ Icc 1 R) :
    |atom X n r| ≤ R * Real.log X := by
  obtain ⟨hn',hnx⟩ := mem_Icc.mp hn
  obtain ⟨hr',hrr⟩ := mem_Icc.mp hr
  have hl := Real.log_natCast_nonneg X
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (Real.log X) ?_).trans ?_)
  · intro χ _
    apply (Complex.abs_re_le_abs _).trans
    change ‖χ (X:ZMod r)⁻¹ * (χ n * (vonMangoldt n:ℂ))‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) vonMangoldt_nonneg) (χ.norm_le_one _)).trans
    apply (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn')
      (by exact_mod_cast hnx))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (VaughanTypeI.primitive_count hr').trans ((Nat.totient_le _).trans hrr)) hl

theorem full_cell (X R t d : ℕ) :
    weight d * ConductorBias.low X t R d =
      -∑ n ∈ Icc 1 t, terms X R n d * Real.log d := by
  unfold weight ConductorBias.low terms strand coeff
  simp only [one_mul,atom_sum,mul_sum,sum_mul,← sum_neg_distrib]
  rw [sum_comm (s:=Icc 1 t)]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : r ∣ d
  · simp only [if_pos h,mul_sum,sum_mul]
    exact sum_congr rfl fun n _ => by ring
  simp [h]

theorem full_model (X R U : ℕ) :
    model X R U = -∑ n ∈ Icc 1 (X-2), moment (terms X R n) U := by
  simp only [model,full_cell,sum_neg_distrib,moment]
  rw [sum_comm]

theorem cutoff {X Y d : ℕ} (hd : 1 ≤ d) :
    cut X Y d - 1 ≤ X-2 ∨ WeightedPan.dual X Y = 0 := by
  by_cases he : WeightedPan.dual X Y = 0
  · exact Or.inr he
  have hp : 1 ≤ d * WeightedPan.dual X Y := Nat.mul_pos hd (Nat.pos_of_ne_zero he)
  unfold cut
  exact Or.inl (by omega)

theorem edge_cell {X R Y d : ℕ} (he : 1 ≤ WeightedPan.dual X Y) (hd : d ∈ Icc 1 Y) :
    weight d * edge X R Y d =
      -∑ n ∈ Icc 1 (X-2), if X ≤ n+d*WeightedPan.dual X Y then
        terms X R n d * Real.log d else 0 := by
  have hu := (cutoff (X:=X) (Y:=Y) (mem_Icc.mp hd).1).resolve_right (by omega)
  have hf : (Icc 1 (X-2)).filter (fun n => X ≤ n+d*WeightedPan.dual X Y) =
      Icc 1 (X-2) \ Icc 1 (cut X Y d - 1) := by
    ext n
    simp only [mem_filter,mem_sdiff,mem_Icc,cut]
    omega
  rw [edge,mul_sub,full_cell,full_cell,← sum_filter,hf,
    sum_sdiff_eq_sub (Icc_subset_Icc_right hu)]
  ring

end

#print axioms atom_sum
#print axioms atom_bound
#print axioms full_cell
#print axioms full_model
#print axioms cutoff
#print axioms edge_cell
end GoldbachZfcReduction.MovingBias
