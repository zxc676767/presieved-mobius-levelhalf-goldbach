import SplitRows
import SplitEnergy
import SplitScale

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitBoundary
noncomputable section
open Finset Filter Real DualPairs ShiftFibres ShiftWave SplitRows
open UniformTransfer CollarPower SplitScale
open scoped Classical

def inner (X Y D : ℕ) := ∑ z ∈ core X Y (edge X), atom D z X

theorem discard {X Y : ℕ} (hl : 1 ≤ log X) (hs : rows X Y ⊆ domain X) (D : ℕ) :
    |ProductFlip.flipped X Y D - inner X Y D| ≤ 8*scale X 1 := by
  let s := rows X Y \ core X Y (edge X)
  have hu : s ⊆ rows X Y := sdiff_subset
  have hd := hu.trans hs
  have hb : s.card ≤ 4 * edge X := by
    apply SplitEnergy.ends hd
    · intro z hz
      by_contra! h
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hu hz,h⟩)
    intro z hz
    have hm := ((mem_rows z).mp (hu hz)).2.2.1
    unfold index
    omega
  rw [ProductFlip.identify,pairs,inner,
    ← sum_sdiff (show core X Y (edge X) ⊆ rows X Y from filter_subset _ _),add_sub_cancel_right,
    scale,rpow_one,← mul_div_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  apply SplitEnergy.sparse hl hd
  have hp : 0 < log X := by linarith
  apply ((Nat.cast_le (α:=ℝ)).mpr hb).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/(log X)^9)) (by norm_num)

theorem uniform :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ D : ℕ,
      |ProductFlip.flipped X (cut X ε) D - inner X (cut X ε) D| ≤ 8*scale X 1 := by
  filter_upwards [PowerWindow.window,geometry,absorb 1] with X hw hg ht
  intro ε h0 h1 D
  exact discard ht.2.1 (cover (hw ε h0 h1).1 (hg ε h0 h1).1 le_rfl (by omega)) D

theorem difference :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ D : ℕ,
      |(ProductFlip.flipped X (cut X ε) D - ProductFlip.flipped X (pivot X) D) -
        (inner X (cut X ε) D - inner X (pivot X) D)| ≤ 16*scale X 1 := by
  filter_upwards [uniform,basic] with X h hx
  intro ε h0 h1 D
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add (h ε h0 h1 D) (h _ hx.2.1.le hx.2.2 D)).trans (le_of_eq (by ring))

end

#print axioms discard
#print axioms uniform
#print axioms difference
end GoldbachZfcReduction.SplitBoundary
