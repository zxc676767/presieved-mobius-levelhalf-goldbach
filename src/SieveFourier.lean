import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false
namespace GoldbachZfcReduction.SieveFourier
noncomputable section
open Finset Real
open scoped ComplexConjugate
variable {P : ℕ} [NeZero P]

def wave (k : ZMod P) (j : ℕ) := ZMod.stdAddChar (k*(j:ZMod P))
def coeff (k : ZMod P) (T : ℕ) := (∑ l ∈ range T, conj (wave k l)) / (P:ℂ)
def maj (k : ZMod P) : ℝ :=
  (if k = 0 then 1 else 0) + ((k.val:ℝ)⁻¹ + ((-k).val:ℝ)⁻¹)/2

theorem unit_wave (k : ZMod P) (j : ℕ) : ‖wave k j‖ = 1 :=
  AddChar.norm_apply _ _

theorem wave_add (k : ZMod P) (x y : ℕ) : wave k (x+y) = wave k x * wave k y := by
  rw [wave,Nat.cast_add,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem ortho {j l : ℕ} (hj : j < P) (hl : l < P) :
    ∑ k : ZMod P, conj (wave k l) * wave k j = if l = j then (P:ℂ) else 0 := by
  have he : ((j:ZMod P)-l = 0) ↔ l = j := by
    rw [sub_eq_zero]
    constructor
    · intro h
      simpa only [ZMod.val_natCast_of_lt hj,ZMod.val_natCast_of_lt hl] using
        congrArg ZMod.val h.symm
    · rintro rfl; rfl
  simp only [wave,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,neg_add_eq_sub,
    ← mul_sub,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),he,ZMod.card]
  split <;> simp

theorem detector {j T : ℕ} (hj : j < P) (hT : T ≤ P) :
    (∑ k : ZMod P, coeff k T * wave k j) = if j < T then 1 else 0 := by
  simp only [coeff,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  have he : (∑ l ∈ range T, ∑ k : ZMod P, conj (wave k l) * wave k j) =
      ∑ l ∈ range T, if l = j then (P:ℂ) else 0 :=
    sum_congr rfl fun l hl => ortho hj ((mem_range.mp hl).trans_le hT)
  simp only [he,sum_ite_eq',mem_range]
  split
  · exact div_self (by exact_mod_cast NeZero.ne P)
  · exact zero_div _

/-- Lower chord bound on the short arc. -/
theorem chord (k : ZMod P) (hs : 2*k.val ≤ P) :
    4*(k.val:ℝ)/P ≤ ‖ZMod.stdAddChar k - 1‖ := by
  let t : ℝ := π/2 * (2*(k.val:ℝ)/P)
  let z := Complex.exp (t*Complex.I)
  have hu : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hq : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; simp
  have hz : ZMod.stdAddChar k = z*z := by
    have h := ZMod.stdAddChar_coe (N:=P) (k.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at h
    unfold z t
    rw [h,← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hi : 2*(k.val:ℝ)/P ≤ sin t :=
    Real.le_sin_mul (by positivity) ((div_le_one (by exact_mod_cast NeZero.pos P : (0:ℝ) < P)).mpr (by exact_mod_cast hs))
  rw [hz,show z*z-1 = z*(z-conj z) by rw [mul_sub,hq],norm_mul,hu,one_mul]
  refine le_trans ?_ (Complex.im_le_abs (z-conj z))
  rw [Complex.sub_im,Complex.conj_im,show z.im = sin t from Complex.exp_ofReal_mul_I_im t]
  rw [div_eq_mul_inv] at hi ⊢
  linarith

theorem geometric (k : ZMod P) (T : ℕ) :
    ‖∑ l ∈ range T, wave k l‖ * ‖ZMod.stdAddChar k - 1‖ ≤ 2 := by
  have he : ∀ l, wave k l = ZMod.stdAddChar k ^ l := by
    intro l
    rw [wave,mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  simp_rw [he]
  rw [← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,AddChar.norm_apply,one_pow,norm_one]
  norm_num

theorem short_coeff (k : ZMod P) (hk : k ≠ 0) (hs : 2*k.val ≤ P) (T : ℕ) :
    ‖coeff k T‖ ≤ (k.val:ℝ)⁻¹/2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hx : (0:ℝ) < k.val := by exact_mod_cast ZMod.val_pos.mpr hk
  have h := (mul_le_mul_of_nonneg_left (chord k hs)
    (norm_nonneg (∑ l ∈ range T, wave k l))).trans (geometric k T)
  rw [coeff,← map_sum,norm_div,RCLike.norm_conj,Complex.norm_natCast]
  rw [← mul_div_assoc,div_le_iff₀ hp] at h
  rw [inv_eq_one_div,div_div,div_le_div_iff₀ hp (by positivity)]
  linarith

omit [NeZero P] in
theorem maj_nonneg (k : ZMod P) : 0 ≤ maj k := by
  unfold maj
  split <;> positivity

theorem coeff_nonzero (k : ZMod P) (hk : k ≠ 0) (T : ℕ) : ‖coeff k T‖ ≤ maj k := by
  rw [maj,if_neg hk,zero_add,add_div]
  by_cases hs : 2*k.val ≤ P
  · exact (short_coeff k hk hs T).trans (le_add_of_nonneg_right (by positivity))
  have hneg : 2*(-k).val ≤ P := by rw [ZMod.neg_val,if_neg hk]; omega
  have he : coeff (-k) T = conj (coeff k T) := by
    simp only [coeff,wave,neg_mul,AddChar.map_neg_eq_conj,map_div₀,map_sum,map_natCast]
  have hn := short_coeff (-k) (neg_ne_zero.mpr hk) hneg T
  rw [he,RCLike.norm_conj] at hn
  exact hn.trans (le_add_of_nonneg_left (by positivity))

theorem coeff_le (k : ZMod P) {T : ℕ} (hT : T ≤ P) : ‖coeff k T‖ ≤ maj k := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  by_cases hk : k = 0
  · subst k
    rw [coeff,norm_div,Complex.norm_natCast]
    simp only [maj,if_true,neg_zero,ZMod.val_zero,Nat.cast_zero,inv_zero,add_zero,zero_div]
    apply (div_le_one hp).mpr
    refine (norm_sum_le _ _).trans ?_
    simp only [RCLike.norm_conj,unit_wave,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast hT
  exact coeff_nonzero k hk T

theorem harmonic_bound (P : ℕ) [NeZero P] :
    (∑ k : ZMod P, (k.val:ℝ)⁻¹) ≤ 1 + log P := by
  refine le_trans ?_ (harmonic_le_one_add_log P)
  rw [harmonic_eq_sum_Icc]
  push_cast
  have hh : (∑ k : ZMod P, (k.val:ℝ)⁻¹) =
      ∑ j ∈ univ.image (ZMod.val (n:=P)), (j:ℝ)⁻¹ :=
    (sum_image (f:=fun j : ℕ => (j:ℝ)⁻¹) (ZMod.val_injective P).injOn).symm
  rw [hh]
  have he : (∑ j ∈ insert 0 (Icc 1 P), (j:ℝ)⁻¹) = ∑ j ∈ Icc 1 P, (j:ℝ)⁻¹ := by
    rw [sum_insert (by simp)]; simp
  refine le_trans ?_ he.le
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    simp only [mem_insert,mem_Icc]
    have := k.val_lt
    omega
  · intros; positivity

theorem total (P : ℕ) [NeZero P] : (∑ k : ZMod P, maj k) ≤ 2 + log P := by
  have he : (∑ k : ZMod P, ((-k).val:ℝ)⁻¹) = ∑ k : ZMod P, (k.val:ℝ)⁻¹ :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  simp only [maj,sum_add_distrib,← sum_div,he]
  have hh : (∑ k : ZMod P, if k = 0 then (1:ℝ) else 0) = 1 := by simp
  rw [hh]
  linarith [harmonic_bound P]

end

#print axioms unit_wave
#print axioms wave_add
#print axioms ortho
#print axioms detector
#print axioms chord
#print axioms geometric
#print axioms short_coeff
#print axioms maj_nonneg
#print axioms coeff_nonzero
#print axioms coeff_le
#print axioms harmonic_bound
#print axioms total
end GoldbachZfcReduction.SieveFourier
