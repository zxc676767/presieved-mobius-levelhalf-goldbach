import LineMoment

set_option autoImplicit false
namespace GoldbachZfcReduction.LineExact
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment SplitScale SplitGap RoughLevels CollarPower Paper7Point Asymptotics
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def total (X Y Z R D U : ℕ) :=
  ∑ r ∈ rows X Y Z D, ∑ j ∈ range (size X Y Z R D r), term X Y Z R D (err U) r j

def value (X : ℕ) (ε : ℝ) :=
  total X (cut X ε) (pivot X) (edge X) (limit X 1) (K X)

theorem identity (X : ℕ) (ε : ℝ) : LineExact.value X ε = GcdApprox.error X ε :=
  (LineSequence.identity X (cut X ε) (pivot X) (edge X) (limit X 1) (err (K X))).symm

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - LineExact.value X (u X))
      =o[evens] (fun X => (X:ℝ)) := by
  simp only [LineExact.identity]
  exact GcdApprox.moving hu

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => LineExact.value X ε) =o[evens] (fun X => (X:ℝ)) := by
  simp only [LineExact.identity]
  exact GcdApprox.criterion hd

theorem determinant {X Y Z R D i h : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (hi : i ∈ range (size X Y Z R D r-h)) :
    let m := nextM X Y Z R D r
    let d := nextD X Y Z R D r
    d (i+h) = d i+r.1*h ∧ m i = m (i+h)+r.2*h ∧
      m i * d (i+h) = m (i+h) * d i + X*h := by
  rw [mem_range] at hi
  have hj : i+h < size X Y Z R D r := by omega
  have he := (spec hr (show i < size X Y Z R D r by omega)).2.2
  obtain ⟨hd,hm⟩ := LineSequence.step hr (Nat.le_add_right i h) hj
  rw [Nat.add_sub_cancel_left] at hd hm
  refine ⟨hd,hm,?_⟩
  change nextM X Y Z R D r i * nextD X Y Z R D r (i+h) = nextM X Y Z R D r (i+h) * nextD X Y Z R D r i + X*h
  calc
    _ = nextM X Y Z R D r i * nextD X Y Z R D r i +
        nextM X Y Z R D r i * (r.1*h) := by rw [hd,mul_add]
    _ = _ := by
      rw [← show (r.1*nextM X Y Z R D r i + r.2*nextD X Y Z R D r i)*h = X*h from
        congrArg (· *h) he,hm]
      ring

end

#print axioms identity
#print axioms moving
#print axioms criterion
#print axioms determinant
end GoldbachZfcReduction.LineExact
