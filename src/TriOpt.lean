import TriBest
import TriMono

set_option autoImplicit false
namespace GoldbachZfcReduction.TriOpt
noncomputable section
open Finset Real Filter TriBest TriCut TriRandom SplitScale RoughLevels
open scoped Classical

def excess (X : ℕ) (δ : ℝ) (t : ℕ) : ℕ := 2*best X δ t - W X δ t

def loss (X : ℕ) (δ : ℝ) (t : ℕ) : ℕ := best X δ t - C X δ t chosen

theorem ceiling (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, ∀ t : ℕ,
    ∀ f : Colour, proper f →
      2*(C X δ t f:ℝ) ≤ W X δ t + (X:ℝ)^2/(log X)^A := by
  filter_upwards [TriMono.lower A] with X h
  intro δ t f hf
  have ht := h (CollarPower.cut X δ) (edge X) t f hf
  change -((X:ℝ)^2/(log X)^A) ≤ ((↑(W X δ t) - 2*(C X δ t f:ℤ):ℤ):ℝ) at ht
  push_cast at ht
  linarith only [ht]

theorem near (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, ∀ t : ℕ,
    (excess X δ t:ℝ) ≤ (X:ℝ)^2/(log X)^A := by
  filter_upwards [ceiling A] with X h
  intro δ t
  obtain ⟨s,_,hs⟩ := attained X δ t
  rw [excess,Nat.cast_sub (benchmark X δ t),hs,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h δ t (paint s) (valid s)]

theorem exact_gap (X : ℕ) (δ : ℝ) (t : ℕ) :
    2*(loss X δ t:ℝ) = (TriTest.count X δ t:ℝ) + (excess X δ t:ℝ) := by
  rw [loss,Nat.cast_sub (includes X δ t),excess,Nat.cast_sub (benchmark X δ t),TriBest.identity]
  push_cast
  ring

theorem gap (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ, ∀ t : ℕ,
    |2*(loss X δ t:ℝ) - (TriTest.count X δ t:ℝ)| ≤ (X:ℝ)^2/(log X)^A := by
  filter_upwards [near A] with X h
  intro δ t
  rw [exact_gap,add_sub_cancel_left,Nat.abs_cast]
  exact h δ t

end

#print axioms ceiling
#print axioms near
#print axioms exact_gap
#print axioms gap
end GoldbachZfcReduction.TriOpt
