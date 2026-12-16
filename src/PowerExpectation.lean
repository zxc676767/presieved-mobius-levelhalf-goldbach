import PowerLengths
import PsiFromMobius

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerExpectation
noncomputable section
open Filter Finset Real PowerLengths PowerWindow PowerReciprocal CollarPower
open Paper7PrimeRows Paper7PowerCut ModThree UniformTransfer
open ArithmeticFunction (vonMangoldt)

def segment (X Y p : ℕ) := ∑ m ∈ Ioc Y (stop X p), vonMangoldt m
def model (X Y : ℕ) := ∑ p ∈ active X Y, mult p * segment X Y p

variable {X Y p : ℕ}

theorem segment_formula (hp : p ∈ active X Y) :
    segment X Y p - ((stop X p:ℝ)-Y) = err (stop X p) - err Y := by
  have hm := (bounds hp).2.2.1
  have hu : Icc 1 (stop X p) = Icc 1 Y ∪ Ioc Y (stop X p) := by ext; simp; omega
  rw [err,err,psi,psi,hu,sum_union (by rw [disjoint_left]; simp; omega),segment]
  ring

theorem rescale {K : ℝ} (hk : 0 ≤ K) (h : Good X Y) {n m : ℕ} (hn : Y ≤ n) (hm : n ≤ m)
    (he : |err n| ≤ K * scale n 1) :
    |err n| ≤ 4*K*(m:ℝ)/log X := by
  have hl : 0 < log X := by linarith [h.big]
  have hp : log X / 4 ≤ log n := h.wide.trans
    (log_le_log (by exact_mod_cast (show 0 < Y by linarith [h.low])) (by exact_mod_cast hn))
  apply he.trans
  rw [scale,rpow_one,← mul_div_assoc,div_le_div_iff₀ (by linarith) hl]
  have ht : (n:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K*(m:ℝ)),
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ K*log X)]

theorem segment_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Good X Y → ∀ p ∈ active X Y,
      |segment X Y p - ((stop X p:ℝ)-Y)| ≤ 8*K*(stop X p:ℝ)/log X := by
  obtain ⟨K,hk,hK⟩ := PsiFromMobius.quantitative 1 (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hK
  refine ⟨K,hk,?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (N:ℝ))] with X hh
  intro Y h p hp
  have h0 : N ≤ Y := by exact_mod_cast (show (N:ℝ) ≤ log X from hh).trans h.above
  have hm := (bounds hp).2.2.1.le
  rw [segment_formula hp]
  apply (abs_sub _ _).trans
  have h1 := rescale hk h hm le_rfl (hN _ (h0.trans hm))
  have h2 := rescale hk h le_rfl hm (hN _ h0)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

theorem model_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |model X (cut X ε) - X*coeff ε| ≤ K*X/log X := by
  obtain ⟨K,hk,hK⟩ := segment_bound
  refine ⟨448*K+176,by positivity,?_⟩
  filter_upwards [hK,window,PowerReciprocal.asymptotic,PowerReciprocal.bounded] with X h hw ha hb
  intro ε h0 h1
  let Y := cut X ε
  have hg : Good X Y := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  have hf : |model X Y - lengthSum X Y| ≤ 448*K*X/log X := by
    rw [model,lengthSum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have ht : ∑ p ∈ active X Y, mult p * (stop X p:ℝ) ≤ X*56 :=
      (scale_sum X Y).trans (mul_le_mul_of_nonneg_left (hb ε h0 h1) (Nat.cast_nonneg _))
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 8*K/log X by positivity)
    apply le_trans _ (he.trans (le_of_eq (by ring)))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hn := (factor_bound (bounds hp).2.1).1
    rw [← mul_sub,abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (h Y hg p hp) hn).trans (le_of_eq (by ring))
  have ht := PowerLengths.gap hg
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp (ha ε h0 h1)).1 (Nat.cast_nonneg (α:=ℝ) X)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (ha ε h0 h1)).2 (Nat.cast_nonneg (α:=ℝ) X)
  obtain ⟨h2,h3⟩ := abs_le.mp hf
  obtain ⟨h4,h5⟩ := ht
  change |model X Y - X*coeff ε| ≤ _
  change (X:ℝ) * -(112/log X) ≤ X * (sumInv X Y - coeff ε) at hv
  change (X:ℝ) * (sumInv X Y - coeff ε) ≤ X * (112/log X) at hu
  simp only [abs_le,div_eq_mul_inv] at h2 h3 h5 hv hu ⊢
  constructor <;> linarith only [h2,h3,h4,h5,hv,hu,Nat.cast_nonneg (α:=ℝ) X,
    show 0 ≤ (X:ℝ)*(log X)⁻¹ by positivity]

end

#print axioms segment_formula
#print axioms rescale
#print axioms segment_bound
#print axioms model_bound
end GoldbachZfcReduction.PowerExpectation
