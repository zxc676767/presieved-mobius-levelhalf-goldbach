import TriFull

set_option autoImplicit false
namespace GoldbachZfcReduction.TriClose
noncomputable section
open Finset Real Filter TriFull PairEnergy SplitScale RoughLevels Paper7Point
open scoped Classical

def full (X Y Z R D t : ℕ) : ℝ :=
  TriFull.total X Y Z R D (PairPrefix.truncated X Y Z R D t)

def value (X : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  full X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) t

theorem error :
    ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ, ∀ z : Law, (∀ r i, |z r i| ≤ 1) →
      let Z := pivot X
      let D := limit X 1
      diagonal X Y Z R D z +
        2*|TriFull.total X Y Z R D z - cross X Y Z R D (LagTail.limitG X) z| ≤
        26*(X:ℝ)^2/(log X)^8 := by
  filter_upwards [PairScale.upper] with X h
  intro Y R z hz Z D
  apply (dominate X Y Z R D (LagTail.limitG X) z).trans
  apply h
  intro r i
  rw [abs_abs]
  exact hz r i

theorem compare : ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, ∀ t : ℕ,
    |value X ε t - (PairOne.count X ε t:ℝ)| ≤ 13*(X:ℝ)^2/(log X)^8 := by
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [error] with X h
  intro hx ε t
  let Y := CollarPower.cut X ε
  let z := PairPrefix.truncated X Y (pivot X) (edge X) (limit X 1) t
  have hh := h Y (edge X) z (fun _ _ => PairSingle.bounded ..)
  dsimp only at hh
  rw [PairOne.count,← PairOne.identity hx]
  change |TriFull.total X Y (pivot X) (edge X) (limit X 1) z -
    cross X Y (pivot X) (edge X) (limit X 1) (LagTail.limitG X) z| ≤ _
  rw [mul_div_assoc 26] at hh
  rw [mul_div_assoc 13]
  linarith only [hh,TriFull.positive X Y (pivot X) (edge X) (limit X 1) z]

theorem small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, ∀ t : ℕ,
      |(log X)^5 * value X ε t - (log X)^5 * (PairOne.count X ε t:ℝ)| ≤ c*(X:ℝ)^2 := by
  have he := compare
  rw [evens,Filter.eventually_inf_principal] at he ⊢
  filter_upwards [he,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (13/c))] with X h hl ht
  intro hx ε t
  have hp : 0 < log X := by linarith [hl.1]
  have h0 : 13/c ≤ log X := ht
  have hu : 13 ≤ c*(log X)^3 := by
    have hh : log X ≤ (log X)^3 := le_self_pow₀ hl.1 (by decide)
    linarith only [(div_le_iff₀ hc).mp h0,mul_le_mul_of_nonneg_left hh hc.le]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (log X)^5)]
  apply (mul_le_mul_of_nonneg_left (h hx ε t) (by positivity : 0 ≤ (log X)^5)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (X:ℝ)^2 * (log X)^5 by positivity)]

end

#print axioms error
#print axioms compare
#print axioms small
end GoldbachZfcReduction.TriClose
