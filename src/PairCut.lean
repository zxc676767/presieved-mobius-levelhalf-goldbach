import PairCoefficient
import PairMask

set_option autoImplicit false
namespace GoldbachZfcReduction.PairCut
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment ReverseRange PowerDensities PowerLengths SquareScales PairCoefficient LagShift SplitScale RoughLevels UniformTransfer
open scoped Classical

def restrict (X Y Z R D G : ℕ) (r : ℕ × ℕ) :=
  PairMask.keep (LagTrim.test X Y Z R D G r) (valid X Y Z R D r)

def corr (X Y Z R D J G : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r *
    kept (size X Y Z R D r) J (term X Y Z R D (err 1) r) (restrict X Y Z R D G r)

variable {X Y Z R D : ℕ} {r : ℕ × ℕ}

theorem row (hr : r ∈ rows X Y Z D) (hw : r.1*r.2 ≤ X) (R J G : ℕ) :
    let N := size X Y Z R D r
    let z := term X Y Z R D (err 1) r
    wt r * |kept N J z (LagTrim.test X Y Z R D G r) -
      kept N J z (restrict X Y Z R D G r)| ≤
        16*X*(log X)^3 * ∑ i ∈ range N, removed X (nextM X Y Z R D r i) := by
  let N := size X Y Z R D r
  let f := fun i => removed X (nextM X Y Z R D r i)
  have hl := log_natCast_nonneg X
  have hf (i : ℕ) : 0 ≤ f i := removed_pos ..
  have ht := PairMask.bound (N:=N) (LagTrim.test X Y Z R D G r)
    (valid X Y Z R D r) (term X Y Z R D (err 1) r) (fun i => 4*(log X)^3 * f i)
    (fun i _ => mul_nonneg (by positivity) (hf i))
    (fun i hi j hj hb => PairCoefficient.pair hr hi hj hb) J
  have h1 : wt r * (N:ℝ) ≤ 2*X := by
    have h0 : r.1*r.2*N ≤ X+r.1*r.2 := span hr R
    unfold wt
    exact_mod_cast (show r.1*r.2*N ≤ 2*X by omega)
  have hs : 0 ≤ ∑ i ∈ range N, f i := sum_nonneg fun i _ => hf i
  rw [← mul_sum] at ht
  apply (mul_le_mul_of_nonneg_left ht (wt_pos hr).le).trans
  change wt r * (N * (2 * (4 * (log X)^3 * ∑ i ∈ range N, f i))) ≤
    16*X*(log X)^3 * ∑ i ∈ range N, f i
  convert mul_le_mul_of_nonneg_right h1
    (show 0 ≤ 8*(log X)^3*(∑ i ∈ range N, f i) by positivity) using 1 <;> ring

theorem loss (hw : ∀ r ∈ rows X Y Z D, r.1*r.2 ≤ X) (R J G : ℕ) :
    |LagTrim.trim X Y Z R D 1 J G - corr X Y Z R D J G| ≤
      16*X*(log X)^3 * PairLift.loss X Y Z R D := by
  rw [LagTrim.trim,corr,← sum_sub_distrib,PairLift.loss,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun r hr => ?_
  rw [← mul_sub,abs_mul,abs_of_pos (wt_pos hr)]
  exact row hr (hw r hr) R J G

theorem uniform (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R J G : ℕ,
        let Y := CollarPower.cut X ε
        let Z := pivot X
        let D := limit X 1
        |LagTrim.trim X Y Z R D 1 J G - corr X Y Z R D J G| ≤
          C*(X:ℝ)*scale X A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨288*B,by positivity,?_⟩
  filter_upwards [SplitMass.budget (A+1),LineBudget.window] with X h hw
  obtain ⟨hl,hk,_,_,hs⟩ := hw
  have hp : 0 < log X := by linarith
  intro ε h0 h1 R J G Y Z D
  apply (loss (fun r hr => (Nat.le_mul_of_pos_right _ hk).trans (hs Y r hr)) R J G).trans
  apply (mul_le_mul_of_nonneg_left (PairLift.bound hb.le hB X Y Z R D) (by positivity)).trans
  have he := BVMean.scale_add hp A 1
  rw [rpow_one] at he
  rw [← he]
  change 16*X*(log X)^3 * (B * root X (1/8) * SplitMass.mass X (CollarPower.cut X ε)) ≤ _
  convert mul_le_mul_of_nonneg_left (h ε h0 h1)
    (show 0 ≤ 16*X*B*log X by positivity) using 1 <;> ring

end

#print axioms row
#print axioms loss
#print axioms uniform
end GoldbachZfcReduction.PairCut
