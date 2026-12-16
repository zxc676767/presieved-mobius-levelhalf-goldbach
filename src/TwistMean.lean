import TwistBarrier

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistMean
noncomputable section
open Finset Filter DirichletCharacter TwistCoeffs TwistTail TwistModel PerronBox

variable {q m : ℕ} (χ : DirichletCharacter ℂ q) {T L t u W : ℝ}

def avg [NeZero q] := (∑ x, χ x) / (q:ℂ)
def centered [NeZero q] : ℕ → ℂ := bare χ - avg χ • (1 : ℕ → ℂ)

theorem norm_avg [NeZero q] : ‖avg χ‖ ≤ 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ hp,one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun _ _ => χ.norm_le_one _)).trans ?_)
  rw [card_univ,ZMod.card,nsmul_eq_mul,mul_one]

theorem center_budget [NeZero q] : Budget q (centered χ) := by
  have hc : ∀ j, ‖centered χ j‖ ≤ 2 := by
    intro j
    simp only [centered,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (χ.norm_le_one _) (norm_avg χ)).trans (by norm_num))
  have hz : ∀ s, ∑ j ∈ range q, centered χ (s+j) = 0 := by
    intro s
    have he : ∑ j ∈ range q, bare χ (s+j) = ∑ x, χ x := by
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
    simp only [centered,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul,avg,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0),sub_self]
  intro n
  rw [pref,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  refine (OddProjection.block (NeZero.pos q) (by norm_num) _ hc hz 1 n).trans ?_
  nlinarith [Nat.cast_nonneg (α:=ℝ) q,Real.log_natCast_nonneg n]

theorem pole [NeZero q] (h : Range m T L) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : |t| ≤ 2*T) :
    ‖LSeries (bare χ) (1+pt u t)‖ ≤ L + 1/T^6 +
      (2*‖1+pt u t‖/(m:ℝ) + 2/‖pt u t‖) := by
  let s := 1+pt u t
  have hs : 1 < s.re := by simp [s,pt,hu]
  have hm : 1 ≤ m := by exact_mod_cast
    (one_le_pow₀ (by linarith [high h] : 1 ≤ T)).trans h.length
  have hc := small h (center_budget χ) hq hu hu' ht
    ((bare_sum χ hs).sub ((LSeriesSummable_one_iff.mpr hs).smul (avg χ)))
  have he : poly (centered χ) s m = poly (bare χ) s m - avg χ * ZetaCell.part s m := by
    simp only [poly,ZetaCell.part,centered,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      mul_one,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  change ‖LSeries (centered χ) s - poly (centered χ) s m‖ ≤ _ at hc
  rw [he,centered,LSeries_sub (bare_sum χ hs) ((LSeriesSummable_one_iff.mpr hs).smul _),
    LSeries_smul,LSeries_one_eq_riemannZeta hs] at hc
  have ht' := (mul_le_of_le_one_left (norm_nonneg (riemannZeta s-ZetaCell.part s m)) (norm_avg χ)).trans
    (ZetaApprox.truncation hs hm)
  rw [← norm_mul,show s-1 = pt u t by unfold s; ring] at ht'
  let a := poly (bare χ) s m
  let b := avg χ * (riemannZeta s - ZetaCell.part s m)
  have hw : ‖LSeries (bare χ) s - a - b‖ ≤ 1/T^6 := by
    unfold a b
    convert hc using 2
    ring
  have hv := norm_sub_le_norm_sub_add_norm_sub (LSeries (bare χ) s-a) b 0
  have hh := norm_sub_le_norm_sub_add_norm_sub (LSeries (bare χ) s) a 0
  rw [sub_zero,sub_zero] at hv hh
  change ‖b‖ ≤ _ at ht'
  change ‖LSeries (bare χ) s‖ ≤ L + 1/T^6 + (2*‖s‖/(m:ℝ)+2/‖pt u t‖)
  have ha : ‖a‖ ≤ L := (head χ m hs.le).trans_eq h.width.symm
  linarith only [hv,hh,hw,ht',ha]

theorem twice [NeZero q] (h : Range m T L) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : |t| ≤ T) (hw : L ≤ W)
    (haway : 1/W ≤ |t|) :
    ‖LSeries (bare χ) (1+pt u (2*t))‖ ≤ 4*W := by
  have hp : 0 < W := by linarith [h.big]
  have hT := high h
  have ht' : |2*t| ≤ 2*T := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  refine (pole χ h hq hu hu' ht').trans ?_
  have h1 : 1/T^6 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have h2 : 2*‖1+pt u (2*t)‖/(m:ℝ) ≤ 1 := by
    have hm : T^2 ≤ (m:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 2 ≤ 10)).trans h.length
    have he := norm_add_le (1:ℂ) (pt u (2*t))
    rw [norm_one] at he
    have ht0 : 0 < T := by linarith
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hm)]
    nlinarith [PerronModel.size hu hu' (2*t)]
  have ha : 1/W ≤ ‖pt u (2*t)‖ := by
    have he : |2*t| ≤ ‖pt u (2*t)‖ := by simpa [pt] using Complex.abs_im_le_abs (pt u (2*t))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    linarith [abs_nonneg t]
  have h3 : 2/‖pt u (2*t)‖ ≤ 2*W :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) ha).trans_eq (by field_simp)
  linarith [h.big]

end

#print axioms norm_avg
#print axioms center_budget
#print axioms pole
#print axioms twice
end GoldbachZfcReduction.TwistMean
