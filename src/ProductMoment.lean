import ProductSmall
import ProductBands

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductMoment
noncomputable section
open Filter Finset Real UniformTransfer SquareScales BVConductor BVAbel RoughPrimitive
open ProductRows VaughanSieve VaughanProduct CollarPower PowerWindow
open scoped Classical

def size (X Y r : ℕ) := ∑ χ ∈ primitive r, ‖drift X Y χ‖
def mean (X Y r : ℕ) := size X Y r / r.totient

theorem pos (X Y r : ℕ) : 0 ≤ size X Y r := sum_nonneg fun _ _ => norm_nonneg _

theorem average (X Y r : ℕ) : 0 ≤ mean X Y r := div_nonneg (pos ..) (Nat.cast_nonneg _)

theorem compare {X Y : ℕ} (h : PowerReciprocal.sumInv X Y ≤ 56) (Q : ℕ) :
    moment (select (mean X Y)) Q ≤
      (∑ i ∈ family Q, wt i * ‖ProductRows.raw X Y i‖) + X*56 := by
  have hv : |RoughLength.length X Y| ≤ X*56 := by
    have hp : 0 ≤ RoughLength.length X Y :=
      sum_nonneg fun p hh => sub_nonneg.mpr (by exact_mod_cast (PowerLengths.bounds hh).2.2.1.le)
    rw [abs_of_nonneg hp]
    exact (sum_le_sum fun p _ => sub_le_self (PowerLengths.stop X p:ℝ)
      (Nat.cast_nonneg (α:=ℝ) Y)).trans (RoughLength.total h)
  have h1 (r : ℕ) (hr : r ∈ Icc 1 Q) (χ : DirichletCharacter ℂ r) (hc : χ ∈ primitive r) :
      ‖drift X Y χ‖ ≤ ‖ProductRows.raw X Y ⟨r,χ⟩‖ + (if r=1 then X*(56:ℝ) else 0) := by
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    by_cases he : χ = 1
    · have hp : χ.conductor = r := (mem_filter.mp hc).2
      have hu := (χ.eq_one_iff_conductor_eq_one (show 0 < r from (mem_Icc.mp hr).1).ne').mp he
      rwa [if_pos he,if_pos (hp.symm.trans hu),Complex.norm_real,Real.norm_eq_abs]
    rw [if_neg he,norm_zero]
    split <;> positivity
  rw [family,sum_sigma]
  have hk : ∀ r ∈ Icc 1 Q, (r:ℝ)*select (mean X Y) r ≤
      (∑ χ ∈ primitive r, wt ⟨r,χ⟩ * ‖ProductRows.raw X Y ⟨r,χ⟩‖) + if r=1 then (X:ℝ)*56 else 0 := by
    intro r hr
    apply (mul_le_mul_of_nonneg_left (RoughMoment.dominated (average X Y)) (Nat.cast_nonneg _)).trans
    have hh := sum_le_sum (h1 r hr)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    simp only [wt,← mul_sum]
    rw [mean,size,← mul_div_assoc,← div_mul_eq_mul_div]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ r/r.totient)).trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    by_cases he : r = 1
    · subst r
      have ho : (primitive 1).card ≤ 1 := by
        simpa only [card_univ,BVCharacter.size (by decide : 0 < 1),Nat.totient_one] using
          card_le_card (subset_univ (primitive 1))
      simp only [Nat.cast_one,Nat.totient_one,div_one,one_mul,if_true]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast ho)
    simp [he]
  apply (sum_le_sum hk).trans
  rw [sum_add_distrib,sum_ite_eq']
  apply add_le_add le_rfl
  split <;> first | exact le_rfl | positivity

theorem small_bound {X Y r : ℕ} (hr : 0 < r) {L : ℝ} (hl : 0 ≤ L)
    (h : Squarefree r ∧ _root_.Odd r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
       ‖drift X Y χ‖ ≤ L) : select (mean X Y) r ≤ L := by
  rw [select]
  split
  · rename_i hh
    have hp := Nat.totient_pos.mpr hr
    rw [mean,div_le_iff₀ (by positivity),mul_comm]
    have hc : (primitive r).card ≤ r.totient := by
      simpa only [card_univ,BVCharacter.size hr] using card_le_card (subset_univ (primitive r))
    apply (sum_le_card_nsmul _ _ _ fun χ hχ => h hh χ (mem_filter.mp hχ).2).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl
  exact hl

theorem uniform {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ √X/(log X)^(s+5) →
      moment (select (mean X (cut X ε))) Q ≤ B*scale X s*Q := by
  obtain ⟨H,hh,hsw⟩ := ProductSmall.uniform (b:=s+(s+5)) (c:=s+5) (by linarith) (by linarith)
  have hK := kpos
  refine ⟨H+96*K+56,by positivity,?_⟩
  filter_upwards [hsw,margin ((s+5)+(s+5)) (1/8) (by norm_num),absorb s,
    PowerReciprocal.bounded,CollarPower.geometry] with X hw hm hx hv hg
  intro ε h0 h1 Q hq hu
  have hl := hx.2.1
  have hp : 0 < log X := by linarith
  have hz : 0 ≤ scale X s := by unfold scale; positivity
  have hX : 1 ≤ X := by have := hx.1; omega
  by_cases hd : (Q:ℝ) ≤ (log X)^(s+5)
  · calc
      _ ≤ ∑ _r ∈ Icc 1 Q, H * scale X s := by
        refine sum_le_sum fun r hr => ?_
        have hr' := (Nat.cast_le.mpr (mem_Icc.mp hr).2).trans hd
        have he := small_bound (X:=X) (Y:=cut X ε) (mem_Icc.mp hr).1
          (by unfold scale; positivity : 0 ≤ H * scale X (s+(s+5))) (hw ε h0 h1 r (mem_Icc.mp hr).1 hr')
        apply (mul_le_mul hr' he (RoughMoment.nonnegative (average ..)) (by positivity)).trans
        rw [mul_left_comm,BVMean.scale_add hp]
      _ ≤ _ := by
        rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]
        gcongr
        linarith
  have hA := Real.rpow_pos_of_pos hp (s+5)
  have hb := le_of_not_ge hd
  have hcut : VaughanScale.cutoff X ≤ cut X ε :=
    (Nat.floor_mono (rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ X by exact_mod_cast hX)
      (by norm_num : (1:ℝ)/8 ≤ 1/3))).trans (hg ε h0 h1).1
  have ht := ProductBands.full hX hl hq hA hb ((le_div_iff₀ hA).mp hu)
    ((VaughanMoment.margin_cut hX hl hm).trans (Nat.cast_le.mpr hcut))
  have he : (log X)^5 * scale X (s+5) = scale X s := by
    have h := BVMean.scale_add hp s 5
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    exact h
  have h10 : (X:ℝ) ≤ scale X s * Q :=
    BVLarge.first hp ((Real.rpow_le_rpow_of_exponent_le hl (by linarith : s ≤ s+5)).trans hb)
  apply (compare (hv ε h0 h1) Q).trans ((add_le_add ht le_rfl).trans ?_)
  change 96*K*scale X (s+5)*Q*(log X)^5 + _ ≤ _
  rw [← he]
  rw [← he] at h10
  linarith only [h10, mul_nonneg hh (mul_nonneg (show 0 ≤ (log X)^5 * scale X (s+5)
    by unfold scale; positivity) (Nat.cast_nonneg (α:=ℝ) Q))]

end

#print axioms pos
#print axioms average
#print axioms compare
#print axioms small_bound
#print axioms uniform
end GoldbachZfcReduction.ProductMoment
