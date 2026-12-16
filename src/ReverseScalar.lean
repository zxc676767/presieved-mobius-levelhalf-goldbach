import ReverseFlat
import ReversePoint

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseScalar
noncomputable section
open Finset Real Filter ReversePoint ReverseFlat ReverseShort ReverseRange ReverseModel Paper7Cut
open CollarPower UniformTransfer RoughLevels SplitScale SplitGap
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def factor (X D U : ℕ) := ∑ a ∈ Icc 2 U, weight a * (a:ℝ)⁻¹ * bias X a D
def volume (X Y Z R : ℕ) := ∑ p ∈ outer X Y Z, log p * mass X Y Z R p
def residue (X Y Z R D U : ℕ) := twin X Y Z R D U + volume X Y Z R * factor X D U

variable {X Y Z R D U : ℕ}

theorem series (hy : Y ≤ X) (Z : ℕ) :
    (∑ p ∈ outer X Y Z, ((p:ℝ)⁻¹)^2) ≤ 2/((Y:ℝ)+1) := by
  have hs : outer X Y Z ⊆ Ico (Y+1) (X+1) := fun p hp => by
    obtain ⟨_,hh,_,ht⟩ := prime hp
    exact mem_Ico.mpr ⟨hh,Nat.lt_succ_of_le ht⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,one_div,inv_pow] using
    DivisorTail.telescoping (Nat.succ_pos Y) (Nat.succ_le_succ hy)

theorem finiteBound (hl : 1 ≤ log X) (hy : 1 ≤ log Y) (hyx : Y ≤ X) (hu : U ≤ Y)
    (hd : D ≤ X) (Z R : ℕ) :
    |modelSum X Y Z R D U - residue X Y Z R D U| ≤
      (log X)^4 * (16*X*(U:ℝ)/((Y:ℝ)+1) + 12*Z*(U:ℝ)^2) := by
  have h1 : (↑(Icc 2 U).card:ℝ) ≤ U := by
    exact_mod_cast (show (Icc 2 U).card ≤ U by rw [Nat.card_Icc];omega)
  have h2 : (↑(outer X Y Z).card:ℝ) ≤ Z := by
    have hs : outer X Y Z ⊆ Icc 1 Z := fun p hp =>
      mem_Icc.mpr ⟨(prime hp).1.pos,(prime hp).2.2.1⟩
    exact_mod_cast (show (outer X Y Z).card ≤ Z by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs)
  have hr : volume X Y Z R * factor X D U =
      ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, fact X Y R Z D p a := by
    rw [volume,factor,sum_mul_sum]; rfl
  rw [modelSum,residue,add_sub_add_left_eq_sub,drift,hr,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ p ∈ outer X Y Z,
    U*((log X)^4 * (8*X*((p:ℝ)⁻¹)^2 + 12*U)))
  · refine sum_le_sum fun p hp => ?_
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun a ha => single hl hy hu hd hp ha R)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hv := add_le_add (mul_le_mul_of_nonneg_left (series hyx Z) (show 0 ≤ 8*(X:ℝ) by positivity))
    (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 12*(U:ℝ) by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ (log X)^4)) (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

theorem powers : ∀ᶠ X : ℕ in atTop, (pivot X:ℝ)*(K X:ℝ)^2 ≤ √X ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → (K X:ℝ)^2 ≤ cut X ε := by
  filter_upwards [SplitScale.size,PowerWindow.window,diverges.eventually (eventually_ge_atTop 4)]
    with X hs hw ht
  have hk : (K X:ℝ) ≤ gap X := Nat.floor_le (exp_pos _).le
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
  refine ⟨(mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans hs,?_⟩
  intro ε h0 h1
  have hg := (hw ε h0 h1).1
  have hl : 0 ≤ log X := by linarith [hg.big]
  have hL : t X ≤ log X / 4 := by
    nlinarith only [show 4 ≤ t X from ht,show (t X)^2=log X from sq_sqrt hl]
  apply hh.trans
  rw [gap,sq,← exp_add,add_halves,← log_le_log_iff (exp_pos _)
    (by exact_mod_cast (by linarith [hg.low] : 0 < cut X ε)),log_exp]
  exact hL.trans hg.wide

theorem uniform (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |answer X ε - residue X (cut X ε) (pivot X) (edge X) (limit X 1) (K X)| ≤
        28 * scale X A := by
  filter_upwards [powers,PowerWindow.window,ReverseBudget.cap,ReverseBudget.belowCut,
    SplitGap.grows (A+4),SplitGap.bounds,SplitScale.basic,SquareScales.margin (A+4) (1/2) (by norm_num)]
    with X hs hw hd hu hk hK hl hm
  intro ε h0 h1
  have hg := (hw ε h0 h1).1
  have hh : 0 < log X := by linarith [hl.1]
  have hx : 0 < (X:ℝ) := by exact_mod_cast hg.pos
  have hq : 0 < (K X:ℝ) := by exact_mod_cast (show 0 < K X from hK.1)
  have hy : 1 ≤ log (cut X ε) := by linarith [hg.big,hg.wide]
  have hY : cut X ε ≤ X := (le_max_left (cut X ε) (WeightedPan.dual X (cut X ε))).trans hg.top
  apply (finiteBound hl.1 hy hY (hu ε h0 h1) hd.2 (pivot X) (edge X)).trans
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

#print axioms series
#print axioms finiteBound
#print axioms powers
#print axioms uniform
end GoldbachZfcReduction.ReverseScalar
