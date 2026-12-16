import Paper7Almost

set_option autoImplicit false
namespace GoldbachZfcReduction.MobiusInputs
noncomputable section
open Finset Filter Real Paper7Davenport UniformTransfer Paper7Almost
open ArithmeticFunction (moebius)

/-- Real endpoint and arbitrary frequency, with the integer coefficient cast directly. -/
def logarithmic : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ x α : ℝ, 3 ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n : ℤ):ℂ) *
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((α * n : ℝ):ℂ))‖ ≤ C*x/(log x)^A

/-- Only the Mobius component of the stronger estimate is needed. -/
def powerBound : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ x₀ ∧ ∀ x α : ℝ, x₀ ≤ x →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n : ℝ):ℂ) *
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((n * α : ℝ):ℂ))‖ ≤
        C*x^(3/4:ℝ)*(log x)^(3/4:ℝ)

theorem identify (α : ℝ) (n : ℕ) :
    twist α n = ((moebius n : ℤ):ℂ) *
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((α * n : ℝ):ℂ)) := by
  unfold twist ReflectionWave.phase
  push_cast
  congr 2
  ring

theorem davenport (h : logarithmic) : Paper7Joint.Davenport := by
  intro A ha
  obtain ⟨C,hc,hC⟩ := h A ha
  refine ⟨C,hc.le,?_⟩
  filter_upwards [eventually_ge_atTop 3] with M hM
  intro α _
  have ht := hC M α (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at ht
  simp only [identify,scale,← mul_div_assoc]
  exact ht

theorem specializePower (h : powerBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ,
      ‖∑ j ∈ Icc 1 n, twist α j‖ ≤ C*(n:ℝ)^(3/4:ℝ)*(log n)^(3/4:ℝ) := by
  obtain ⟨C,x,hc,_,hh⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop x)]
    with n hn
  intro α
  have ht := hh n α hn
  rw [Nat.floor_natCast] at ht
  simpa only [identify,mul_comm α,Complex.ofReal_intCast] using ht

theorem almost (hd : logarithmic) {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∃ E : Finset ℕ, E ⊆ DualCounting.block T ∧
      (E.card:ℝ) ≤ C*T/(log T)^A ∧ ∀ X ∈ DualCounting.block T, X ∉ E → accurate X ∧
      |Paper7StarMean.gap X b| ≤ (234+64*(4*b+30)^2)*Paper7Series.singular X*X/log X :=
  simultaneous (davenport hd) ha hb

end

#print axioms identify
#print axioms davenport
#print axioms specializePower
#print axioms almost
end GoldbachZfcReduction.MobiusInputs
