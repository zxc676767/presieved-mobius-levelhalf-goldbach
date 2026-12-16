import VaughanSieve
import SieveFourier

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanPolya
noncomputable section
open Finset SieveFourier DirichletCharacter
open scoped ComplexConjugate
variable {q : ℕ}

def pv (q : ℕ) := (2+Real.log q)*Real.sqrt q

theorem pv_nonneg (q : ℕ) : 0 ≤ pv q := by
  by_cases h : q = 0
  · simp [pv,h]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast Nat.pos_of_ne_zero h)
  unfold pv
  positivity

theorem expand [NeZero q] {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (A T : ℕ) :
    conj (∑ j ∈ range T, χ (↑(A+j:ℕ))) * gaussSum χ ZMod.stdAddChar =
      ∑ k : ZMod q, (χ k * wave k A) * ∑ j ∈ range T, wave k j := by
  rw [map_sum,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← SieveGauss.inv_conj,← gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hp,gaussSum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc,← wave_add,AddChar.mulShift_apply,mul_comm _ k,wave]

theorem bound_term [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (A T : ℕ)
    (k : ZMod q) :
    ‖(χ k * wave k A) * ∑ j ∈ range T, wave k j‖ ≤ maj k * q := by
  have h : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  by_cases hk : k = 0
  · subst k
    haveI := ZMod.nontrivial_iff.mpr hq.ne'
    rw [MulChar.map_nonunit χ (not_isUnit_zero),zero_mul,zero_mul,norm_zero]
    exact mul_nonneg (maj_nonneg _) h.le
  rw [norm_mul,norm_mul,unit_wave,mul_one]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one k)).trans ?_
  have he := coeff_nonzero k hk T
  rw [coeff,← map_sum,norm_div,RCLike.norm_conj,Complex.norm_natCast,div_le_iff₀ h] at he
  exact he

/-- Pólya–Vinogradov for a primitive character, with arbitrary interval and no length cap. -/
theorem interval (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (A T : ℕ) :
    ‖∑ j ∈ range T, χ (↑(A+j:ℕ))‖ ≤ pv q := by
  letI : NeZero q := ⟨by omega⟩
  have hv : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← SieveGauss.magnitude hp,Real.sqrt_sq (norm_nonneg _)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hv)
  calc
    _ = ‖conj (∑ j ∈ range T, χ (↑(A+j:ℕ))) * gaussSum χ ZMod.stdAddChar‖ := by
      rw [norm_mul,RCLike.norm_conj,hg]
    _ ≤ (∑ k : ZMod q, maj k) * q := by
      rw [expand hp,sum_mul]
      exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => bound_term hq χ A T k)
    _ ≤ _ := by
      rw [pv,mul_assoc,Real.mul_self_sqrt hv.le]
      exact mul_le_mul_of_nonneg_right (total q) hv.le

theorem prefix_bound (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (T : ℕ) :
    ‖∑ j ∈ Icc 1 T, χ j‖ ≤ pv q := by
  rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  exact interval hq hp 1 T

def logSum (χ : DirichletCharacter ℂ q) (T : ℕ) :=
  ∑ j ∈ Icc 1 T, (Real.log j:ℂ) * χ j

theorem remainder (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (T : ℕ) :
    ‖(Real.log T:ℂ) * (∑ j ∈ Icc 1 T, χ j) - logSum χ T‖ ≤ Real.log T * pv q := by
  induction T with
  | zero => simp [logSum]
  | succ n ih =>
    let d := Real.log (n.succ) - Real.log n
    have hd : 0 ≤ d := by
      cases n with
      | zero => simp [d]
      | succ n =>
        exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
    let S := ∑ j ∈ Icc 1 n, χ j
    have he : (Real.log n.succ:ℂ) * (∑ j ∈ Icc 1 n.succ, χ j) - logSum χ n.succ =
        (Real.log n * S - logSum χ n) + d * S := by
      unfold logSum S d
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Complex.ofReal_sub]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ih ?_).trans
      (show Real.log n * pv q + d * pv q ≤ Real.log n.succ * pv q by unfold d; apply le_of_eq; ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (prefix_bound hq hp n) hd

theorem log_bound (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hp : IsPrimitive χ) (T : ℕ) :
    ‖logSum χ T‖ ≤ 2 * Real.log T * pv q := by
  have hl : 0 ≤ Real.log T := by
    cases T with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  let S := (Real.log T:ℂ) * (∑ j ∈ Icc 1 T, χ j)
  have hb : ‖S‖ ≤ Real.log T * pv q := by
    unfold S
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (prefix_bound hq hp T) hl
  calc
    _ = ‖S - (S - logSum χ T)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hb (remainder hq hp T)).trans
      (by apply le_of_eq; ring))

end

#print axioms pv_nonneg
#print axioms expand
#print axioms bound_term
#print axioms interval
#print axioms prefix_bound
#print axioms remainder
#print axioms log_bound
end GoldbachZfcReduction.VaughanPolya
