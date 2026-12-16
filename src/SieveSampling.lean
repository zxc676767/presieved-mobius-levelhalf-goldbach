import WaveEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
namespace GoldbachZfcReduction.SieveSampling
noncomputable section
open Finset MeasureTheory intervalIntegral Filter
open scoped RealInnerProductSpace

def loss (B : ℝ) (F G : ℝ → ℂ) (x : ℝ) :=
  B * ‖F x‖^2 + B⁻¹ * ‖G x‖^2

theorem young {B : ℝ} (hb : 0 < B) (z w : ℂ) :
    -(2 * (inner z w : ℝ)) ≤ B*‖z‖^2 + B⁻¹*‖w‖^2 := by
  have hh := (neg_le_abs _).trans (abs_real_inner_le_norm z w)
  rw [← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ hb]
  nlinarith only [sq_nonneg (B*‖z‖-‖w‖),mul_le_mul_of_nonneg_right hh hb.le]

theorem drop {B a b x : ℝ} {F G : ℝ → ℂ} (hb : 0 < B)
    (hf : Continuous F) (hg : Continuous G) (hd : ∀ t, HasDerivAt F (G t) t)
    (hx : x ∈ Set.Icc a b) :
    ‖F a‖^2 ≤ ‖F x‖^2 + ∫ t in a..b, loss B F G t := by
  let D := fun t => 2 * (inner (F t) (G t) : ℝ)
  have hc : Continuous D := continuous_const.mul (hf.inner hg)
  have hl : Continuous (loss B F G) := by unfold loss; fun_prop
  have h1 := integral_eq_sub_of_hasDerivAt (f:=fun t => ‖F t‖^2) (f':=D)
    (fun t _ => (hd t).norm_sq) (hc.intervalIntegrable a x)
  have h2 := integral_mono_on (μ:=volume) hx.1 (hc.neg.intervalIntegrable _ _)
    (hl.intervalIntegrable _ _) (fun t _ => young hb (F t) (G t))
  have h3 := integral_mono_interval (μ:=volume) le_rfl hx.1 hx.2
    (Eventually.of_forall (fun t => by change 0 ≤ loss B F G t; unfold loss; positivity))
    (hl.intervalIntegrable a b)
  have he := h2.trans h3
  change (∫ t in a..x, -D t) ≤ _ at he
  rw [intervalIntegral.integral_neg,h1] at he
  rw [neg_sub] at he
  exact sub_le_iff_le_add'.mp he

theorem one {B a δ : ℝ} {F G : ℝ → ℂ} (hb : 0 < B) (hp : 0 < δ)
    (hf : Continuous F) (hg : Continuous G) (hd : ∀ t, HasDerivAt F (G t) t) :
    ‖F a‖^2 ≤ δ⁻¹ * (∫ t in a..a+δ, ‖F t‖^2) + ∫ t in a..a+δ, loss B F G t := by
  let C := ∫ t in a..a+δ, loss B F G t
  have he := integral_mono_on (μ:=volume) (show a ≤ a+δ by linarith)
    (continuous_const (y:=‖F a‖^2) |>.intervalIntegrable _ _)
    (((hf.norm.pow 2).add (continuous_const (y:=C))).intervalIntegrable _ _)
    (fun t hx => drop hb hf hg hd hx)
  change (∫ _ in a..a+δ, ‖F a‖^2) ≤ ∫ t in a..a+δ, ‖F t‖^2 + C at he
  rw [integral_add ((hf.norm.pow 2).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,intervalIntegral.integral_const,add_sub_cancel_left,
    smul_eq_mul,smul_eq_mul] at he
  rw [← div_eq_inv_mul,← sub_le_iff_le_add,le_div_iff₀ hp]
  unfold C at he
  linarith only [he]

theorem pack {ι : Type*} (s : Finset ι) (x : ι → ℝ) {δ : ℝ} (hp : 0 < δ)
    (hb : ∀ i ∈ s, 0 ≤ x i ∧ x i+δ ≤ 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i+δ ≤ x j ∨ x j+δ ≤ x i)
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    (∑ i ∈ s, ∫ t in x i..x i+δ, f t) ≤ ∫ t in (0:ℝ)..1, f t := by
  let U := fun i => Set.Ioc (x i) (x i+δ)
  have hdis : (↑s : Set ι).PairwiseDisjoint U := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro t ht hu
    rcases hs i hi j hj hij with h|h
    · exact (not_lt.mpr (ht.2.trans h)) hu.1
    · exact (not_lt.mpr (hu.2.trans h)) ht.1
  have hsub : (⋃ i ∈ s, U i) ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hi,ht⟩ := Set.mem_iUnion.mp hi
    exact ⟨lt_of_le_of_lt (hb i hi).1 ht.1,ht.2.trans (hb i hi).2⟩
  have he := integral_finset_biUnion (f:=f) (μ:=volume) s (s:=U)
    (fun _ _ => measurableSet_Ioc) hdis
    (fun i _ => (hc.intervalIntegrable (x i) (x i+δ)).1)
  simp_rw [integral_of_le (le_add_of_nonneg_right hp.le),integral_of_le zero_le_one]
  rw [← he]
  exact setIntegral_mono_set (hc.intervalIntegrable 0 1).1
    (Eventually.of_forall hn) (Eventually.of_forall (fun _ => @hsub _))

end

#print axioms young
#print axioms drop
#print axioms one
#print axioms pack
end GoldbachZfcReduction.SieveSampling
