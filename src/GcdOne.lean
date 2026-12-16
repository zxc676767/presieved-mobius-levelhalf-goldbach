import GcdLarge

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdOne
noncomputable section
open Finset Real Filter ReverseRange ReverseModel ReverseFlat ReverseScalar CollarPower UniformTransfer RoughLevels SplitGap SplitScale RoughTail
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def row (X Y Z R D p : ℕ) :=
  log p * ∑ m ∈ Ioc (lower Y Z R p) (upper X R p), slope p m * highPart (X-p*m) D

theorem bound {X Y Z R D p : ℕ} (he : Even X) (hx : 2 ≤ X) (hy : 1 ≤ log Y)
    (hd : D ≤ X) (hp : p ∈ outer X Y Z) :
    |row X Y Z R D p| ≤ 4*log X * cost X p D + (log p * mass X Y Z R p)*|bias X p D| := by
  obtain ⟨h1,h2,h3,h4⟩ := prime hp
  have hn : p*upper X R p < X := by
    simpa only [Nat.div_one,mul_one] using ReverseRange.small (a:=1) (R:=R) h1.pos hx
  have hj (i : ℕ) (hi : i ∈ Ioc (lower Y Z R p) (upper X R p)) : Y < i :=
    (mem_Ioc.mp ((membership h1.pos h3).mp hi).1).1
  have hw := weighted he h1.pos h1.squarefree hn hd (w:=slope p)
    (L:=lower Y Z R p) (fun i hi => bounds hy h2 (hj i hi))
    (fun i hi _ _ hij => decreasing hy (hj i hi) hij p)
  have hv := ReverseVolume.row hp R
  rw [← abs_of_nonneg hv.1,← abs_mul]
  apply sub_le_iff_le_add.mp
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [row,mass,mul_assoc (log p),← mul_sub,sum_mul,← sum_sub_distrib,abs_mul,
    abs_of_nonneg (log_natCast_nonneg _)]
  simp only [← mul_sub]
  exact (mul_le_mul (log_le_log (by exact_mod_cast h1.pos) (Nat.cast_le.mpr h4))
    hw (abs_nonneg _) (log_natCast_nonneg _)).trans (le_of_eq (by ring))

theorem absolute {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R : ℕ, ∑ p ∈ outer X (cut X ε) (pivot X), |row X (cut X ε) (pivot X) R (limit X 1) p| ≤
        M * scale X A := by
  obtain ⟨B,hb,hB⟩ := ReverseBudget.total (b:=A+1) (by linarith)
  obtain ⟨C,hc,hC⟩ := GcdLarge.uniform ha
  refine ⟨4*B+112*C,by positivity,?_⟩
  filter_upwards [hB,hC,PowerWindow.window,SplitGap.bounds,PowerReciprocal.bounded,
    ProductLevel.available (by norm_num : (0:ℝ)<1),eventually_ge_atTop 2]
    with X ht h hw hk hv hd hx
  intro he ε h0 h1 R
  have hl := (hw ε h0 h1).1
  have hp : 0 < log X := by linarith [hl.big]
  have hy : 1 ≤ log (cut X ε) := by linarith [hl.big,hl.wide]
  have hi : outer X (cut X ε) (pivot X) ⊆ Icc 1 (ReverseBudget.Q X) := by
    intro p hpm
    obtain ⟨h2,_,h3,_⟩ := prime hpm
    exact mem_Icc.mpr ⟨h2.pos,h3.trans (Nat.le_mul_of_pos_right _ hk.1)⟩
  have ho := (sum_le_sum_of_subset_of_nonneg hi
    (fun p _ _ => nonnegative X p (limit X 1))).trans ht
  apply le_trans (sum_le_sum fun p hpm => bound he hx hy hd.2.1 hpm (R:=R))
  rw [sum_add_distrib,← mul_sum,add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 4*log X)).trans
    have hs := BVMean.scale_add hp A 1
    rw [rpow_one] at hs
    have hh := congrArg (fun z : ℝ => 4*B*z) hs
    dsimp only at hh
    linarith only [hh]
  have hq := ReverseVolume.bound (hv ε h0 h1) (pivot X) R
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_right hq.2
    (show 0 ≤ C/(log X)^A by positivity)) (le_of_eq (by unfold scale;ring)))
  rw [volume,sum_mul]
  refine sum_le_sum fun p hpm => mul_le_mul_of_nonneg_left ?_ (ReverseVolume.row hpm R).1
  simpa [DivisorTail.tau] using h ε h0 h1 p hpm 1 (mem_Icc.mpr ⟨le_rfl,hk.1⟩) _ hd.1 hd.2.1

end

#print axioms bound
#print axioms absolute
end GoldbachZfcReduction.GcdOne
