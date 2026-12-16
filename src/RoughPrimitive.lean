import PowerPrefix
import Paper7FromSW

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughPrimitive
noncomputable section
open Filter Finset DirichletCharacter BVCharacter BVConductor UniformTransfer BVSmall
open scoped Classical

def select (f : ℕ → ℝ) (r : ℕ) := if Squarefree r ∧ _root_.Odd r then f r else 0

theorem unit (χ : DirichletCharacter ℂ 1) (t : ℕ) : ‖err χ t‖ = |ModThree.err t| := by
  have ht (a : ZMod 1) : χ a = 1 := by rw [χ.level_one,MulChar.one_apply (isUnit_of_subsingleton _)]
  have he : twist χ t = (ModThree.psi t : ℂ) := by
    simp only [twist,ModThree.psi,ht,one_mul,Complex.ofReal_sum]
  rw [err,if_pos χ.level_one,he,ModThree.err,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem small_sw {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (Real.log t)^c →
      Squarefree r ∧ _root_.Odd r →
      ∀ χ : DirichletCharacter ℂ r, IsPrimitive χ → ‖err χ t‖ ≤ H*scale t b := by
  obtain ⟨C,hc',hC⟩ := SiegelEnd.control hb hc
  obtain ⟨D,hd,hD⟩ := PsiFromMobius.quantitative b hb
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hC,hD,absorb b] with t h h' hu
  intro r hr he hh χ hp
  have hl : 0 < Real.log t := by linarith [hu.2.1]
  have hz : 0 ≤ scale t b := by unfold scale; positivity
  by_cases h1 : r = 1
  · subst r
    exact (unit χ t).le.trans (h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc') hz))
  have hn : χ ≠ 1 := by
    intro ha
    rw [isPrimitive_def,ha,conductor_one (by omega : r ≠ 0)] at hp
    omega
  rw [err,if_neg hn,sub_zero]
  exact (h r (by omega) hh.2 hh.1 he χ hp).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) hz)

theorem maximal {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r:ℝ) ≤ (Real.log X)^c → select (weight X) r ≤ H * scale X b := by
  obtain ⟨H,hH,h⟩ := small_sw (b:=b) (c:=2*c) hb (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := 1+H*(2:ℝ)^b
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [absorb b,eventually_ge_atTop (N*N),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4:ℝ))] with X hx hnx hl
  change 4 ≤ Real.log X at hl
  intro r hr hr'
  have hp : 0 ≤ scale X b := by
    have h1 : 0 < Real.log X := by linarith
    unfold scale; positivity
  rw [select]
  split
  case isFalse => exact mul_nonneg (by unfold C; positivity) hp
  rename_i hf
  have ha : ∀ χ ∈ primitive r, peak X χ ≤ C * scale X b := by
    intro χ hχ
    apply sup'_le
    intro t ht
    have hu := Nat.le_of_lt_succ (mem_range.mp ht)
    by_cases hs : t ≤ Nat.sqrt X
    · apply ((early χ hx.2.1 hs).trans hx.2.2).trans
      exact le_mul_of_one_le_left hp (by unfold C; exact le_add_of_nonneg_right (by positivity))
    have htx := lt_of_not_ge hs
    have hn : N ≤ t := by
      by_contra! he
      exact not_le_of_gt (Nat.sqrt_lt.mp htx)
        ((Nat.mul_le_mul he.le he.le).trans hnx)
    obtain ⟨h1,h2⟩ := late hl (by have := hx.1; omega) htx hu hb hc
    apply (hN t hn r hr (hr'.trans h1) hf χ (mem_filter.mp hχ).2).trans
    refine (mul_le_mul_of_nonneg_left h2 hH).trans ?_
    unfold C
    linarith
  rw [weight,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hr)]
  apply (sum_le_card_nsmul _ _ _ ha).trans
  rw [nsmul_eq_mul,mul_comm (C*scale X b)]
  have hn : (primitive r).card ≤ r.totient := by
    rw [← size hr,← card_univ]
    exact card_le_card (subset_univ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold C; positivity)

end

#print axioms unit
#print axioms small_sw
#print axioms maximal
end GoldbachZfcReduction.RoughPrimitive
