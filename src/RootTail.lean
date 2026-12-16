import RootExpand
import RootReciprocal

set_option autoImplicit false
namespace GoldbachZfcReduction.RootTail
noncomputable section
open Finset Real Filter RootExpand WeightedPan
open scoped Classical

open ArithmeticFunction (moebius abs_moebius_le_one)

def small (X Y Z R D u t H : ℕ) : ℝ :=
  ∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 (min H X), block X Y Z R D t b a

variable {H X Y Z R D u t b a : ℕ}

theorem split (X Y Z R D u t H : ℕ) (ht : t ≤ X) :
    PairPrefix.sum X Y Z R D u t - small X Y Z R D u t H =
      ∑ b ∈ Ioc u (dual X D), ∑ a ∈ Ioc H X, block X Y Z R D t b a := by
  rw [RootExpand.identity X Y Z R D u t ht,small,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hs : Icc 1 (min H X) ⊆ Icc 1 X := Icc_subset_Icc le_rfl (min_le_right _ _)
  rw [← sum_sdiff_eq_sub hs]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a
  simp only [mem_sdiff,mem_Icc,le_min_iff,mem_Ioc]
  omega

theorem absolute (ha : 0 < a) (hb : 0 < b) (X Y Z R D t : ℕ) :
    |block X Y Z R D t b a| ≤ (X:ℝ)*(b:ℝ)⁻¹*(1/(a:ℝ)^2) := by
  have hm : |(moebius a:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=a))
  rw [block,abs_mul,abs_neg]
  apply (mul_le_of_le_one_left (abs_nonneg _) hm).trans
  apply (RootCorr.bound (Nat.mul_pos hb (pow_pos ha 2)) X Y Z R _).trans
  rw [Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,mul_inv,one_div,mul_assoc]

theorem row (hh : 0 < H) (hb : 0 < b) (X Y Z R D t : ℕ) :
    (∑ a ∈ Ioc H X, |block X Y Z R D t b a|) ≤ (X:ℝ)*(b:ℝ)⁻¹*(1/H) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (RootReciprocal.tail hh X)
    (by positivity : 0 ≤ (X:ℝ)*(b:ℝ)⁻¹))
  rw [mul_sum]
  exact sum_le_sum fun _ ha => absolute (hh.trans (mem_Ioc.mp ha).1) hb X Y Z R D t

theorem mass (hh : 0 < H) (hl : 1 ≤ log X) (Y Z R D u t : ℕ) :
    (∑ b ∈ Ioc u (dual X D), ∑ a ∈ Ioc H X, |block X Y Z R D t b a|) ≤
      2*(X:ℝ)*log X/H := by
  have he : dual X D ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  apply le_trans (sum_le_sum (s:=Ioc u (dual X D)) fun b hb => row hh (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1) X Y Z R D t)
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (RootReciprocal.harmonic hl he u) (Nat.cast_nonneg X))
    (by positivity : 0 ≤ (1:ℝ)/H)).trans_eq (by ring)

theorem error (hh : 0 < H) (hl : 1 ≤ log X) (ht : t ≤ X) (Y Z R D u : ℕ) :
    |PairPrefix.sum X Y Z R D u t - small X Y Z R D u t H| ≤ 2*(X:ℝ)*log X/H := by
  rw [split X Y Z R D u t H ht]
  apply le_trans _ (mass hh hl Y Z R D u t)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => abs_sum_le_sum_abs _ _)

end

#print axioms split
#print axioms absolute
#print axioms row
#print axioms mass
#print axioms error
end GoldbachZfcReduction.RootTail
