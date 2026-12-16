import LagBlock
import LagOrder

set_option autoImplicit false
namespace GoldbachZfcReduction.LagReduced
noncomputable section
open Finset Real Filter LagGroup LagResidue LagOrder LagBlock LineFlip LineSequence LineMoment LagShift LagTrim SplitScale SplitGap RoughLevels Paper7Point LineRemote
open scoped Classical

open ArithmeticFunction (moebius)

def atom (X Y Z R D U G : ℕ) (r : ℕ × ℕ) (g k j : ℕ) :=
  let d := nextD X Y Z R D r 0
  let a := baseA d r.1 g
  (moebius (g*((a+r.1*j)*(a+r.1*(j+k)))):ℝ) *
    gate X Y Z R D U G r (g*k) (idx d r.1 g j)

def row (X Y Z R D U J G : ℕ) (r : ℕ × ℕ) :=
  let d := nextD X Y Z R D r 0
  let N := size X Y Z R D r
  ∑ g ∈ small G r.1, (moebius g:ℝ) * ∑ k ∈ Ioc (J/g) (N/g),
    ∑ j ∈ range (len d r.1 g (N-g*k)), atom X Y Z R D U G r g k j

def corr (X Y Z R D U J G : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r * row X Y Z R D U J G r

theorem identify {X Y Z D : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D) (R U J G : ℕ) :
    kept (size X Y Z R D r) J (term X Y Z R D (err U) r) (test X Y Z R D G r) =
      row X Y Z R D U J G r := by
  unfold kept
  simp_rw [← LagBlock.identity hr R U G]
  unfold part LagBlock.group
  rw [LagOrder.exchange]
  unfold row
  refine sum_congr rfl fun g hg => ?_
  have hp : 0 < g := (mem_Icc.mp (mem_filter.mp hg).1).1
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [atom,kernel,Int.cast_mul,Nat.mul_div_cancel_left _ hp,mul_assoc,
    Nat.mul_add r.1 j k,← Nat.add_assoc]

theorem exact_sum (X Y Z R D U J G : ℕ) :
    corr X Y Z R D U J G = trim X Y Z R D U J G := by
  unfold corr trim
  exact sum_congr rfl fun r hr => congrArg (wt r * ·) (identify hr R U J G).symm

def value (X : ℕ) (ε : ℝ) :=
  log X * corr X (CollarPower.cut X ε) (pivot X) (edge X)
    (limit X 1) (K X) (cutoff X) (LagTail.limitG X)

theorem comparison : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
    |energy X Y (pivot X) R (limit X 1) (K X) -
      2*corr X Y (pivot X) R (limit X 1) (K X) (cutoff X) (LagTail.limitG X)| ≤
        720*(X:ℝ)^2/(log X)^4 := by
  simpa only [exact_sum] using LagTail.energy_bound

theorem equivalent (u : ℕ → ℝ) :
    LineTest.upper (fun X => LineTest.Q X (u X)) ↔ LineTest.upper (fun X => value X (u X)) := by
  simpa only [value,exact_sum,LagTail.value] using LagTail.equivalent u

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens,
      value X ε ≤ c*(X:ℝ)^2) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply LagTail.sufficient hd
  simpa only [LineTest.upper,value,exact_sum,LagTail.value] using h

end

#print axioms identify
#print axioms exact_sum
#print axioms comparison
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.LagReduced
