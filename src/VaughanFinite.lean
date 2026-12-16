import VaughanReduction

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanFinite
noncomputable section
open Finset ArithmeticFunction VaughanIdentity VaughanTypeI VaughanSieve
open VaughanBilinear VaughanPolya VaughanReduction
open scoped ArithmeticFunction Classical

theorem point (X U V : ℕ) (i : Index) :
    BVMean.raw X i.2 ≤ V * Real.log X +
      maximal X (Icc 1 X) (Icc 1 X) (c (smallMu U)) (fun n => Real.log n) i +
      maximal X (Icc 1 X) (Icc 1 X) (c (mixed U V)) (fun _ => 1) i +
      maximal X (Icc 1 X) (Icc 1 X) (c (longMu U)) (c (longLambda V)) i := by
  apply sup'_le
  intro y hy
  have hh : y ≤ X := Nat.le_of_lt_succ (mem_range.mp hy)
  have hb : ∀ a b : ℕ → ℂ,
      ‖block (Icc 1 X) (Icc 1 X) a b i y‖ ≤ maximal X (Icc 1 X) (Icc 1 X) a b i :=
    fun a b => le_sup' (fun t => ‖block (Icc 1 X) (Icc 1 X) a b i t‖) hy
  rw [VaughanReduction.split U V i hh]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hb _ _))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hb _ _))
  exact (norm_add_le _ _).trans (add_le_add (initial V i hh) (hb _ _))

theorem proper_bound (Q X U V : ℕ) :
    (∑ i ∈ proper Q, wt i * BVMean.raw X i.2) ≤
      (Q:ℝ)^2 * (V * Real.log X) +
      average Q X (Icc 1 X) (c (smallMu U)) (fun n => Real.log n) +
      average Q X (Icc 1 X) (c (mixed U V)) (fun _ => 1) +
      tail Q X U V := by
  have he := sum_le_sum (s:=proper Q) fun i _ =>
    mul_le_mul_of_nonneg_left (point X U V i) (wt_nonneg i)
  simp only [mul_add,sum_add_distrib] at he
  refine he.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  rw [← sum_mul]
  have hw := (sum_le_sum_of_subset_of_nonneg (VaughanTypeI.subset Q)
    (fun i _ _ => wt_nonneg i)).trans (total_weight Q)
  exact mul_le_mul_of_nonneg_right hw (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))

/-- Only the long-long piece is left over. No hypotheses on X, U, V. -/
theorem reduce {Q : ℕ} (hq : 0 < Q) (X U V : ℕ) :
    BVMean.T X Q ≤ shortCost Q X U V + tail Q X U V := by
  have hs : ∀ n ∈ Icc 1 X, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have hl := Real.log_natCast_nonneg X
  have hp := pv_nonneg Q
  have hm : mass (Icc 1 X) (c (smallMu U)) ≤ (U:ℝ) := by
    rw [← mul_one (U:ℝ)]
    refine weight_bound zero_le_one ?_ (fun n _ => smallmu_le U n)
    intro n hn
    rw [smallMu,low_apply,if_neg hn.not_le]
  have hb : mass (Icc 1 X) (c (mixed U V)) ≤ (U:ℝ)*V*Real.log X := by
    rw [← Nat.cast_mul]
    exact weight_bound hl (fun _ h => mixed_support h) fun n hn =>
      (mixed_le U V n).trans (log_le hn)
  have ha := (log_weight Q X hs (c (smallMu U))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (sq_nonneg _))
  have hc := (constant_weight Q X hs (c (mixed U V))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hp) (sq_nonneg _))
  refine (separate X hq).trans ?_
  have he := (proper_bound Q X U V).trans
    (add_le_add (add_le_add (add_le_add le_rfl ha) hc) le_rfl)
  refine (add_le_add le_rfl he).trans ?_
  unfold shortCost
  apply le_of_eq
  ring

end

#print axioms point
#print axioms proper_bound
#print axioms reduce
end GoldbachZfcReduction.VaughanFinite
