import ReverseVolume

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdLoss
noncomputable section
open Finset Real Filter ReverseFlat ReverseShort ReverseRange CollarPower UniformTransfer RoughLevels SplitScale SplitGap
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def loss (X Y Z R D U : ℕ) :=
  ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, |smooth X Y R Z D p a - fact X Y R Z D p a|

variable {X Y Z R D U : ℕ}

theorem finiteBound (hl : 1 ≤ log X) (hy : 1 ≤ log Y) (hyx : Y ≤ X) (hu : U ≤ Y)
    (hd : D ≤ X) (Z R : ℕ) :
    loss X Y Z R D U ≤
      (log X)^4 * (16*X*(U:ℝ)/((Y:ℝ)+1) + 12*Z*(U:ℝ)^2) := by
  have h1 : (↑(Icc 2 U).card:ℝ) ≤ U := by
    exact_mod_cast (show (Icc 2 U).card ≤ U by rw [Nat.card_Icc];omega)
  have h2 : (↑(outer X Y Z).card:ℝ) ≤ Z := by
    have hs : outer X Y Z ⊆ Icc 1 Z := fun p hp =>
      mem_Icc.mpr ⟨(prime hp).1.pos,(prime hp).2.2.1⟩
    exact_mod_cast (show (outer X Y Z).card ≤ Z by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs)
  unfold loss
  apply le_trans (b:=∑ p ∈ outer X Y Z,
    U*((log X)^4 * (8*X*((p:ℝ)⁻¹)^2 + 12*U)))
  · refine sum_le_sum fun p hp => ?_
    apply (sum_le_sum (fun a ha => single hl hy hu hd hp ha R)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hv := add_le_add (mul_le_mul_of_nonneg_left (ReverseScalar.series hyx Z) (show 0 ≤ 8*(X:ℝ) by positivity))
    (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 12*(U:ℝ) by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ (log X)^4)) (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

theorem uniform (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R D : ℕ, D ≤ X → loss X (cut X ε) (pivot X) R D (K X) ≤
        28 * scale X A := by
  filter_upwards [ReverseScalar.powers,PowerWindow.window,ReverseBudget.belowCut,
    SplitGap.grows (A+4),SplitGap.bounds,SplitScale.basic,SquareScales.margin (A+4) (1/2) (by norm_num)]
    with X hs hw hu hk hK hl hm
  intro ε h0 h1 R D hd'
  have hg := (hw ε h0 h1).1
  have hh : 0 < log X := by linarith [hl.1]
  have hx : 0 < (X:ℝ) := by exact_mod_cast hg.pos
  have hq : 0 < (K X:ℝ) := by exact_mod_cast (show 0 < K X from hK.1)
  have hy : 1 ≤ log (cut X ε) := by linarith [hg.big,hg.wide]
  have hY : cut X ε ≤ X := (le_max_left (cut X ε) (WeightedPan.dual X (cut X ε))).trans hg.top
  apply (finiteBound hl.1 hy hY (hu ε h0 h1) hd' (pivot X) R).trans
  have hsmall : (K X:ℝ) * (log X)^(A+4) ≤ cut X ε + (1:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hk hq.le).trans
    rw [← sq]
    linarith only [hs.2 ε h0 h1]
  have h2 : (pivot X:ℝ)*(K X:ℝ)^2 * (log X)^(A+4) ≤ X := by
    rw [SquareScales.root,← sqrt_eq_rpow] at hm
    exact (mul_le_mul hs.1 (hm.trans (half_le_self (sqrt_nonneg _))) (by positivity)
      (sqrt_nonneg _)).trans_eq (mul_self_sqrt (Nat.cast_nonneg _))
  have h4 : 16*X*(K X:ℝ)/((cut X ε:ℝ)+1)*(log X)^(A+4) ≤ 16*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ) ≤ 16*X by positivity)]
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hp : (log X)^(A+4) = (log X)^A * (log X)^4 := by
    rw [rpow_add hh];norm_cast
  rw [hp] at h2 h4
  linarith only [h2,h4]

end

#print axioms finiteBound
#print axioms uniform
end GoldbachZfcReduction.GcdLoss
