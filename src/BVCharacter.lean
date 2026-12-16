import BVArithmetic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
namespace GoldbachZfcReduction.BVCharacter
noncomputable section
open Finset DirichletCharacter ArithmeticFunction ProgressionBridge
open scoped Classical
variable {q : ℕ}

def twist (χ : DirichletCharacter ℂ q) (t : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 t, χ n * (vonMangoldt n : ℂ)

def err (χ : DirichletCharacter ℂ q) (t : ℕ) : ℂ :=
  twist χ t - if χ = 1 then (t:ℂ) else 0

def peak (X : ℕ) (χ : DirichletCharacter ℂ q) :=
  (range (X+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun t => ‖err χ t‖)

def family (X q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, peak X χ) / q.totient

theorem size (hq : 0 < q) :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem bounded {X t : ℕ} (ht : t ≤ X) (χ : DirichletCharacter ℂ q) :
    ‖err χ t‖ ≤ peak X χ :=
  le_sup' (fun t => ‖err χ t‖) (mem_range.mpr (Nat.lt_succ_of_le ht))

theorem nonneg (X : ℕ) (χ : DirichletCharacter ℂ q) : 0 ≤ peak X χ :=
  (norm_nonneg _).trans (bounded (Nat.zero_le X) χ)

theorem family_nonneg (X q : ℕ) : 0 ≤ family X q :=
  div_nonneg (sum_nonneg (fun _ _ => nonneg _ _)) (Nat.cast_nonneg _)

theorem transform {a : ℕ} (hq : 0 < q) (ha : Nat.Coprime q a) (t : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * twist χ t) =
      (q.totient:ℂ) * prefixSum a q t := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha.symm
  simp only [twist,mul_sum,← mul_assoc]
  rw [sum_comm,prefixSum,sum_filter,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul,sum_char_inv_mul_char_eq ℂ hu]
  simp only [ZMod.natCast_eq_natCast_iff]
  by_cases h : Nat.ModEq q a n
  · simp [h,h.symm]
  · simp [h,show ¬ Nat.ModEq q n a from fun e => h e.symm]

theorem centered {a : ℕ} (hq : 0 < q) (ha : Nat.Coprime q a) (t : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ * err χ t) =
      ((q.totient:ℝ) * (prefixSum a q t - t * LevelHalf.localFactor a q) : ℝ) := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha.symm
  have hi : IsUnit (a:ZMod q)⁻¹ := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit]
    exact Units.isUnit _
  simp only [err,mul_sub,sum_sub_distrib,mul_ite,mul_zero]
  rw [transform hq ha,sum_ite_eq',if_pos (mem_univ _),MulChar.one_apply hi,one_mul]
  have hp := Nat.totient_pos.mpr hq
  simp only [LevelHalf.localFactor,if_pos ha,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_inv]
  have hn : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← mul_assoc,mul_comm (q.totient:ℂ) (t:ℂ),mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem estimate {a t X : ℕ} (hq : 0 < q) (ha : Nat.Coprime q a) (ht : t ≤ X) :
    |prefixSum a q t - t * LevelHalf.localFactor a q| ≤ family X q := by
  have hp := Nat.totient_pos.mpr hq
  rw [family,le_div_iff₀ (by positivity),mul_comm]
  have hh := congrArg norm (centered hq ha t)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  rw [← hh]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (bounded ht χ)

end

#print axioms size
#print axioms bounded
#print axioms nonneg
#print axioms family_nonneg
#print axioms transform
#print axioms centered
#print axioms estimate
end GoldbachZfcReduction.BVCharacter
