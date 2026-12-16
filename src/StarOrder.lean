import DualMain

set_option autoImplicit false
namespace GoldbachZfcReduction.StarOrder
noncomputable section
open Finset Real Paper7Balanced Paper7Cut WeightedPan
open CollarPower SquareScales

theorem rows_antitone {Y Z : ℕ} (hy : Y ≤ Z) (X n : ℕ) :
    rows X Z n ⊆ rows X Y n := by
  intro p hp
  obtain ⟨h,hp,hd,hq,hr⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp h
  have hu : dual X Z ≤ dual X Y := Nat.div_le_div_left (by omega) (by omega)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.trans_lt h1,h2.trans hu⟩,hp,hd,hy.trans_lt hq,hr⟩

theorem antitone (X : ℕ) : Antitone (balanced X) := by
  intro Y Z hy
  unfold balanced
  refine sum_le_sum fun n hn => ?_
  have he : ∀ p ∈ rows X Z n, term X Z n p = term X Y n p := by
    intro p hp
    obtain ⟨_,_,hd,hq,_⟩ := mem_filter.mp hp
    simp [term,cell,hd,hq,hy.trans_lt hq]
  rw [sum_congr rfl he]
  exact sum_le_sum_of_subset_of_nonneg (rows_antitone hy X n)
    fun _ hp _ => (estimate hn hp).1

theorem monotone {X : ℕ} (hx : 1 ≤ X) : Monotone (value X) := by
  intro a b hab
  apply antitone X
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
    (by linarith : (1:ℝ)/2-b ≤ 1/2-a))

end

#print axioms rows_antitone
#print axioms antitone
#print axioms monotone
end GoldbachZfcReduction.StarOrder
