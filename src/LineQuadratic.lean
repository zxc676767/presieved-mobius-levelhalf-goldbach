import LineTest
import LineKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.LineQuadratic
noncomputable section
open Finset Real Filter LineRemote LineKernel LineFlip LineSequence LineMoment SplitScale SplitGap RoughLevels Paper7Point
open CollarPower (cut)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def stripped (X Y Z R D U : ℕ) (r : ℕ × ℕ) (i : ℕ) :=
  let m := nextM X Y Z R D r i
  let d := nextD X Y Z R D r i
  log r.1 * (ReverseRange.slope r.1 m * log d * err U m)

def quad (X Y Z R D U : ℕ) (r : ℕ × ℕ) (h i : ℕ) :=
  (reduced (nextD X Y Z R D r i) r.1 h:ℝ) * stripped X Y Z R D U r i *
    stripped X Y Z R D U r (i+h)

theorem entry {X Y Z R D U h i : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (hi : i ∈ range (size X Y Z R D r-h)) :
    quad X Y Z R D U r h i =
      term X Y Z R D (err U) r i * term X Y Z R D (err U) r (i+h) := by
  have he := (LineKernel.pair hr hi).2
  rw [quad,← he,Int.cast_mul]
  unfold stripped term amp Paper7Cut.weight
  ring

def corr (X Y Z R D U J : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r *
    ∑ h ∈ Ioc J (size X Y Z R D r), ∑ i ∈ range (size X Y Z R D r-h), quad X Y Z R D U r h i

theorem identify (X Y Z R D U J : ℕ) :
    corr X Y Z R D U J = LineRemote.far X Y Z R D U J := by
  unfold corr LineRemote.far LineEnergy.distant LineEnergy.shift
  refine sum_congr rfl fun r hr => congrArg (wt r * ·) ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hi => entry hr hi

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens,
      log X * corr X (cut X ε) (pivot X) (edge X) (limit X 1) (K X) (cutoff X)
        ≤ c*(X:ℝ)^2) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply LineTest.sufficient hd
  simpa only [LineTest.upper,LineTest.V,identify] using h

end

#print axioms entry
#print axioms identify
#print axioms sufficient
end GoldbachZfcReduction.LineQuadratic
