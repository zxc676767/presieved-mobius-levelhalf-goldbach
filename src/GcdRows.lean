import GcdLoss
import GcdCorrection

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdRows
noncomputable section
open Finset Real Filter ReverseFlat ReverseShort ReverseRange ReverseScalar CollarPower UniformTransfer RoughLevels SplitScale SplitGap
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X Y Z R D U : ℕ}

def normSum (X Y Z R D U : ℕ) :=
  ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, |raw X Y R Z D p a|

theorem pieces (X Y Z R D U : ℕ) :
    normSum X Y Z R D U ≤
      (∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, |raw X Y R Z D p a - smooth X Y R Z D p a|) +
      GcdLoss.loss X Y Z R D U + volume X Y Z R * GcdWindow.cost X D U := by
  unfold normSum GcdLoss.loss volume GcdWindow.cost
  rw [sum_mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have ht := ReverseVolume.row hp R
  rw [← abs_of_nonneg ht.1,← abs_mul]
  change |raw X Y R Z D p a| ≤ _ + |fact X Y R Z D p a|
  have h := abs_sub_le (raw X Y R Z D p a) (smooth X Y R Z D p a) (fact X Y R Z D p a)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem absolute {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R D : ℕ, QuarterRange.start X ≤ D → D ≤ limit X 1 →
      normSum X (cut X ε) (pivot X) R D (K X) ≤ M * scale X A := by
  obtain ⟨B,hb,hB⟩ := ReverseBudget.total (b:=A+2) (by linarith)
  obtain ⟨C,hc,hC⟩ := GcdCorrection.absolute ha
  refine ⟨4*B+28+112*C,by positivity,?_⟩
  filter_upwards [hB,hC,PowerWindow.window,ReverseBudget.belowCut,GcdWindow.small,
    ProductLevel.available (by norm_num : (0:ℝ)<1),PowerReciprocal.bounded,
    GcdLoss.uniform A,eventually_ge_atTop 2] with X hB' hC' hw hu hk hd hv hg hx
  intro he ε h0 h1 R D h1D hD
  have hl := (hw ε h0 h1).1
  have hp : 0 < log X := by linarith [hl.big]
  have hy : 1 ≤ log (cut X ε) := by linarith [hl.big,hl.wide]
  have hDX := hD.trans hd.2.1
  have hm' : ∑ q ∈ Icc 1 (ReverseBudget.Q X), ReverseModel.cost X q D ≤ B*scale X (A+2) := by
    apply le_trans _ hB'
    exact sum_le_sum fun _ _ => add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hD) hp.le)
  have hm := (totalError he hx hy hDX (hu ε h0 h1) (pivot X) R).trans
    (mul_le_mul_of_nonneg_left hm' (by positivity))
  have hq := ReverseVolume.bound (hv ε h0 h1) (pivot X) R
  have ht := mul_le_mul hq.2 (hC' _ _ h1D hDX hk)
    (show 0 ≤ GcdWindow.cost X D (K X) from sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity)
  apply (pieces ..).trans
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add (hm.trans ?_) (hg ε h0 h1 R D hDX)) (ht.trans (le_of_eq ?_))
  · have hs := BVMean.scale_add hp A 2
    rw [rpow_two] at hs
    have hh := congrArg (fun z : ℝ => 4*B*z) hs
    dsimp only at hh
    linarith only [hh]
  · unfold scale
    ring

end

#print axioms pieces
#print axioms absolute
end GoldbachZfcReduction.GcdRows
