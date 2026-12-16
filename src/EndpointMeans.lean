import QuarterRange

/- A plain prefix estimate over [X^(1/12),X] controls both endpoint means.
   At the full end only the identification of a single finite value remains. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.EndpointMeans
noncomputable section
open Finset Filter WeightedMoment LogMoment UniformTransfer SquareScales
open SquareMain Paper7Square Paper7Cut WeightedPan QuarterRange

def anchor (X : ℕ) := -moment (coeff X 1) X

def Plain (X : ℕ) (A C : ℝ) : Prop :=
  ∀ u : ℕ, root X (1/12) ≤ u → u ≤ X → |plain X u| ≤ C/(Real.log X)^(A+1)

theorem interval {X : ℕ} {A C : ℝ} (he : Plain X A C) :
    ∀ u ∈ Icc (start X) X, |partialSum (coeff X 1) u| ≤ C/(Real.log X)^(A+1) := by
  intro u hu
  rw [plain_eq,one_mul]
  have ht : root X (1/12) < (start X:ℝ) := by
    rw [start,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  exact he u (ht.le.trans (by exact_mod_cast (mem_Icc.mp hu).1)) (mem_Icc.mp hu).2

theorem full {X Y : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X)
    (ht : start X ≤ Y) (hy : Y ≤ X) (he : Plain X A C) :
    FullMean X Y (anchor X) A (2*C) := by
  have hp : 0 < Real.log X := by linarith
  have hv := variation (f:=coeff X 1) ((show 1 ≤ start X from Nat.succ_pos _).trans ht) hy
    (fun k hk => interval he k (Icc_subset_Icc ht le_rfl hk))
  rw [FullMean,full_form,anchor,neg_sub_neg]
  apply hv.trans
  rw [Real.rpow_add hp,Real.rpow_one]
  have ha := Real.rpow_pos_of_pos hp A
  exact le_of_eq (by field_simp; ring)

theorem short_mean {X Y : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X)
    (ht : start X ≤ Y) (hy : Y ≤ X)
    (hs : (start X:ℝ)^2*(Real.log X)^(A+1) ≤ 4*(Y:ℝ)) (he : Plain X A C) :
    ShortMean X Y A (2*C+8) := by
  have hp : 0 < Real.log X := by linarith
  have ha := Real.rpow_pos_of_pos hp A
  have hv := WeightedMoment.short (f:=coeff X 1) (show 1 ≤ start X from Nat.succ_pos _) ht hy
    (fun d hd => unit_coeff X d (mem_Icc.mp hd).1)
    (fun k hk => interval he k (Icc_subset_Icc le_rfl hy hk))
  unfold ShortMean
  rw [sum_form X Y (fun d => (d:ℝ)),abs_neg]
  apply hv.trans
  rw [Real.rpow_add hp,Real.rpow_one] at hs ⊢
  have h1 : 2*(C/((Real.log X)^A*Real.log X))*Y*Real.log X =
      2*C*Y/(Real.log X)^A := by field_simp; ring
  rw [h1,← le_sub_iff_add_le',← sub_div,le_div_iff₀ ha]
  linarith only [hs]

theorem identify {X Y : ℕ} {A C σ J : ℝ} (hf : FullMean X Y (anchor X) A C)
    (hj : |anchor X - σ| ≤ J/(Real.log X)^A) : FullMean X Y σ A (C+J) := by
  unfold FullMean
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add hf hj)

/-- Both reductions use the same prefix envelope and plain mean. No separate
    estimate for the d-weighted sum, and no singular-series value for the cut. -/
theorem simultaneous {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ (B C : ℝ) (F : ℕ → ℝ),
      PrefixInput X ⌊cap X A⌋₊ A B F → 0 ≤ C → Plain X A C →
      ∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
        |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ (2*B+2*C+9)*scale X A ∧
        |R X - (X*anchor X + signedSum X ⌊y⌋₊)| ≤ (4*B+4*C+10)*scale X A := by
  filter_upwards [QuarterRange.range ha,uniform_static A] with X hx hu
  obtain ⟨h9,hl,hc,_,_,hr⟩ := hx
  intro B C F hf hp he y hlo hhi
  obtain ⟨ht,hy,hs⟩ := hr y hlo hhi
  have hy' := hy.trans (Nat.sqrt_le_self X)
  have h1 := (show 1 ≤ start X from Nat.succ_pos _).trans ht
  have hF := restrict (Nat.floor_mono hhi) hf
  have hm := full hl ht hy' he
  have hd := short_mean hl ht hy' hs he
  have hv : 0 ≤ 2*C+8 := by positivity
  constructor
  · apply (cut_term h9 hl hy h1 hc hF hv hd).trans
    exact le_of_eq (by ring)
  · apply (hu _ h1 hy _ _ _ _ F hF hm hv hd).1.trans
    exact le_of_eq (by ring)

theorem static_normalized {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ (B C J σ : ℝ) (F : ℕ → ℝ),
      PrefixInput X ⌊cap X A⌋₊ A B F → 0 ≤ C → Plain X A C →
      |anchor X - σ| ≤ J/(Real.log X)^A →
      |R X - (X*σ + signedSum X ⌊cap X A⌋₊)| ≤
        (4*B+4*C+10+J)*scale X A := by
  filter_upwards [QuarterRange.range ha,simultaneous ha] with X hx hu
  obtain ⟨_,_,_,h1,h2,_⟩ := hx
  intro B C J σ F hf hp he hn
  have hv := (hu B C F hf hp he (cap X A) (h1.trans h2) le_rfl).2
  rw [add_mul]
  apply (abs_sub_le _ (X*anchor X + signedSum X ⌊cap X A⌋₊) _).trans
  refine add_le_add hv ?_
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X)]
  apply (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) X)).trans
  unfold scale
  exact le_of_eq (by ring)

end

#print axioms static_normalized
#print axioms interval
#print axioms full
#print axioms short_mean
#print axioms identify
#print axioms simultaneous
end GoldbachZfcReduction.EndpointMeans
