import GcdSavings
import GcdPrefix

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdUniform
noncomputable section
open Finset Real Filter DivisorTail SquareScales GcdSavings QuarterRange LogMoment
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem prefix_bound {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ root X (1/768) →
      ∀ u ∈ Icc (start X) X, |partialSum (GcdKernel.item X a) u| ≤ M*tau a/(log X)^(A+1) := by
  obtain ⟨K,hk,hK⟩ := PerronDecay.ordinary_decay (A+4) (by linarith)
  obtain ⟨C,hc,hC⟩ := GcdSavings.bound (A+6)
  refine ⟨2*K*(24:ℝ)^(A+4)+8*C,by positivity,?_⟩
  filter_upwards [OrdinaryRange.at_scale (by linarith : 0 < A+4) hk hK,hC,
    SplitScale.basic,eventually_ge_atTop 1] with X hs hb hl' hx
  have hl := hl'.1
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  have hg : 0 < log X := by linarith
  intro a hm hu u h
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  have ht : root X (1/12) ≤ u := by
    apply le_trans _ (Nat.cast_le.mpr h1)
    rw [start,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hv := GcdPrefix.finite_bound hm h2 (Real.rpow_pos_of_pos hp (1/48))
    (show 0 ≤ K*(24:ℝ)^(A+4)/(log X)^(A+4) by positivity)
    (fun d hd hd' => hs u d ht (mem_Icc.mp hd).1 hd')
  have htau := tau_one hm
  have ht0 : 0 ≤ tau a := by linarith
  apply le_trans hv
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (rpow_le_rpow_of_exponent_le hl (by linarith : A+1 ≤ A+3)))
  rw [add_mul,add_div]
  refine add_le_add ?_ ((absorb hl hc (hb a hm hu)).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) htau) (by positivity)))
  convert mul_le_mul_of_nonneg_right (OrdinaryUniform.short (A:=A) hl hk) ht0 using 1 <;> ring

end

#print axioms prefix_bound
end GoldbachZfcReduction.GcdUniform
