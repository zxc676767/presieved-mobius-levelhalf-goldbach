import TwistCoeffs

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistTail
noncomputable section
open Finset Filter TwistCoeffs

def poly (a : ℕ → ℂ) (s : ℂ) (m : ℕ) := ∑ n ∈ Icc 1 m, a n * (n:ℂ)^(-s)
def edgeTerm (a : ℕ → ℂ) (s : ℂ) (m : ℕ) := pref a m * (m:ℂ)^(-s)
def tail (m : ℕ) := (2 + Real.log m)/(m:ℝ)

variable {a : ℕ → ℂ} {q n m : ℕ} {s : ℂ}

theorem series (ha : LSeriesSummable a s) :
    Tendsto (poly a s) atTop (nhds (LSeries a s)) := by
  refine (ha.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun k => ?_)
  change (∑ n ∈ range (k+1), LSeries.term a s n) = poly a s k
  symm
  refine Eq.trans (b:=∑ n ∈ Icc 1 k, LSeries.term a s n) (sum_congr rfl ?_)
    (sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)) ?_)
  · intro n hn
    rw [LSeries.term,if_neg (Nat.ne_of_gt (mem_Icc.mp hn).1),Complex.cpow_neg,div_eq_mul_inv]
  intro n hn hn'
  rw [mem_range] at hn
  rw [mem_Icc] at hn'
  simp [show n=0 by omega,LSeries.term]

theorem step (hn : 1 ≤ n) :
    (1+Real.log n)/(n:ℝ)^2 ≤ 2*(tail n-tail (n+1)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at hl
  have hi := (le_div_iff₀ hp).mp (show Real.log ((n:ℝ)+1) - Real.log n + 1 ≤
    ((n:ℝ)+1)/n by linarith)
  unfold tail
  rw [Nat.cast_succ]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (n:ℝ) ((n:ℝ)+1),sq,
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  nlinarith only [mul_le_mul_of_nonneg_right hi hp.le,
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+Real.log n by linarith [Real.log_natCast_nonneg n])]

theorem boundary (ha : Budget q a) (hs : 1 < s.re) (hn : 1 ≤ n) :
    ‖edgeTerm a s n‖ ≤ 2*q*tail n := by
  rw [edgeTerm,norm_mul,tail,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul ((ha n).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    (ZetaApprox.term hs.le hn) (norm_nonneg _) (by have := Real.log_natCast_nonneg n; positivity)

theorem jump (ha : Budget q a) (hs : 1 < s.re) (hn : 1 ≤ n) :
    ‖poly a s (n+1) - edgeTerm a s (n+1) - (poly a s n - edgeTerm a s n)‖ ≤
      4*q*‖s‖*(tail n-tail (n+1)) := by
  have hid : poly a s (n+1) - edgeTerm a s (n+1) - (poly a s n - edgeTerm a s n) =
      pref a n * ((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s)) := by
    unfold poly edgeTerm pref
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    ring
  have hd := ZetaCell.point hs (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (Set.left_mem_Icc.mpr (by linarith : (n:ℝ) ≤ n+1))
  rw [Complex.ofReal_natCast] at hd
  rw [hid,norm_mul,norm_sub_rev,Nat.cast_succ]
  have hl := Real.log_natCast_nonneg n
  refine (mul_le_mul (ha n) hd (norm_nonneg _) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (step hn) (by positivity : (0:ℝ) ≤ 2*q*‖s‖) using 1 <;> ring

theorem telescoping (ha : Budget q a) (hs : 1 < s.re) (hm : 1 ≤ m) (hn : m ≤ n) :
    ‖poly a s n - poly a s m‖ ≤ 4*q*(1+‖s‖)*tail m := by
  have ht : ‖poly a s n - edgeTerm a s n - (poly a s m - edgeTerm a s m)‖ ≤
      4*q*‖s‖*(tail m-tail n) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      exact (norm_sub_le_norm_sub_add_norm_sub _ (poly a s k - edgeTerm a s k) _).trans
        ((add_le_add (jump ha hs (hm.trans hk)) ih).trans_eq (by ring))
  have h0 : 0 ≤ tail n := by unfold tail; have := Real.log_natCast_nonneg n; positivity
  have h1 : tail n ≤ tail m := by
    clear ht h0
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have := Real.log_natCast_nonneg k
      linarith only [step (hm.trans hk),ih,show (0:ℝ) ≤ (1+Real.log k)/(k:ℝ)^2 by positivity]
  have he := norm_sub_le (edgeTerm a s n) (edgeTerm a s m)
  have hw := norm_sub_le_norm_sub_add_norm_sub (poly a s n-poly a s m)
    (edgeTerm a s n-edgeTerm a s m) 0
  rw [sub_zero,sub_zero,show poly a s n-poly a s m-(edgeTerm a s n-edgeTerm a s m) =
    poly a s n-edgeTerm a s n-(poly a s m-edgeTerm a s m) by ring] at hw
  linarith only [hw,he,ht,boundary ha hs hm,boundary ha hs (hm.trans hn),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) q),
    show 0 ≤ (q:ℝ)*‖s‖*tail n by positivity]

theorem truncation (ha : Budget q a) (hs : 1 < s.re) (hsum : LSeriesSummable a s) (hm : 1 ≤ m) :
    ‖LSeries a s - poly a s m‖ ≤ 4*q*(1+‖s‖)*tail m := by
  apply le_of_tendsto (((series hsum).sub_const (poly a s m)).norm)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact telescoping ha hs hm hn

end

#print axioms series
#print axioms step
#print axioms boundary
#print axioms jump
#print axioms telescoping
#print axioms truncation
end GoldbachZfcReduction.TwistTail
