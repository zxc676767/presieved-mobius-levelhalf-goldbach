import OddProjection
import PerronScales
import BVCharacter

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistCoeffs
noncomputable section
open Finset Filter DirichletCharacter ArithmeticFunction
open scoped LSeries.notation

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def bare (n : ℕ) : ℂ := χ n
def logs (n : ℕ) : ℂ := χ n * Real.log n
def mang (n : ℕ) : ℂ := χ n * (vonMangoldt n : ℂ)
def pref (a : ℕ → ℂ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j

theorem bare_sum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (bare χ) s :=
  LSeriesSummable_of_one_lt_re χ hs

theorem mang_sum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (mang χ) s :=
  LSeriesSummable_twist_vonMangoldt χ hs

theorem conv : LSeries.convolution (mang χ) (bare χ) = logs χ := by
  rw [show LSeries.convolution (mang χ) (bare χ) = ↗χ * ↗Complex.log from
    convolution_twist_vonMangoldt χ]
  funext n
  simp only [logs,Pi.mul_apply,Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast]

theorem logs_sum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (logs χ) s :=
  conv χ ▸ (mang_sum χ hs).convolution (bare_sum χ hs)

theorem identity {s : ℂ} (hs : 1 < s.re) :
    LSeries (mang χ) s * LSeries (bare χ) s = LSeries (logs χ) s := by
  rw [← LSeries_convolution' (mang_sum χ hs) (bare_sum χ hs),conv]

theorem periodic [NeZero q] (hc : χ ≠ 1) (s : ℕ) :
    ∑ j ∈ range q, bare χ (s+j) = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hc]
  refine sum_bij' (fun j _ => (↑(s+j:ℕ):ZMod q))
    (fun x _ => (x-s).val) (fun _ _ => mem_univ _)
    (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    dsimp only
    rw [Nat.cast_add,add_comm (s:ZMod q),add_sub_cancel_right]
    exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  · intro x _
    dsimp only
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm (s:ZMod q),sub_add_cancel]

theorem prefix_norm [NeZero q] (hc : χ ≠ 1) (n : ℕ) : ‖pref (bare χ) n‖ ≤ q := by
  rw [pref,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  simpa only [mul_one] using OddProjection.block (NeZero.pos q) zero_le_one
    (bare χ) (fun _ => χ.norm_le_one _) (periodic χ hc) 1 n

theorem remainder [NeZero q] (hc : χ ≠ 1) (n : ℕ) :
    ‖(Real.log n:ℂ) * pref (bare χ) n - pref (logs χ) n‖ ≤ Real.log n * q := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    let d := Real.log n.succ - Real.log n
    have hd : 0 ≤ d := by
      cases n with
      | zero => simp [d]
      | succ n =>
        exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
    have he : (Real.log n.succ:ℂ) * pref (bare χ) n.succ - pref (logs χ) n.succ =
        (Real.log n * pref (bare χ) n - pref (logs χ) n) + d * pref (bare χ) n := by
      unfold pref d
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Complex.ofReal_sub]
      unfold bare logs
      ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ih ?_).trans
      (show Real.log n * q + d * q ≤ Real.log n.succ * q by unfold d; apply le_of_eq; ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (prefix_norm χ hc n) hd

def Budget (q : ℕ) (a : ℕ → ℂ) :=
  ∀ n : ℕ, ‖pref a n‖ ≤ (2*q:ℝ) * (1+Real.log n)

theorem plain [NeZero q] (hc : χ ≠ 1) : Budget q (bare χ) := by
  intro n
  exact (prefix_norm χ hc n).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) q,Real.log_natCast_nonneg n])

theorem weighted [NeZero q] (hc : χ ≠ 1) : Budget q (logs χ) := by
  intro n
  have hl := Real.log_natCast_nonneg n
  have h := norm_sub_le_norm_sub_add_norm_sub (pref (logs χ) n)
    (Real.log n * pref (bare χ) n) 0
  rw [sub_zero,sub_zero,norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl] at h
  linarith only [h,remainder χ hc n,mul_le_mul_of_nonneg_left (prefix_norm χ hc n) hl,
    Nat.cast_nonneg (α:=ℝ) q]

end

#print axioms bare_sum
#print axioms mang_sum
#print axioms conv
#print axioms logs_sum
#print axioms identity
#print axioms periodic
#print axioms prefix_norm
#print axioms remainder
#print axioms plain
#print axioms weighted
end GoldbachZfcReduction.TwistCoeffs
