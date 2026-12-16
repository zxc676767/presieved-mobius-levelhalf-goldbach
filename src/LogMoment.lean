import SquareProgressions

/- Discrete partial summation on [T,Y]. No value of an Euler product,
   no derivative, and no uniform estimate below the smallest T is required. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.LogMoment
noncomputable section
open Finset

def partialSum (f : ℕ → ℝ) (t : ℕ) := ∑ b ∈ Icc 1 t, f b
def moment (f : ℕ → ℝ) (t : ℕ) := ∑ b ∈ Icc 1 t, f b*Real.log b
def drift (f : ℕ → ℝ) (t : ℕ) := moment f t - partialSum f t * Real.log t

theorem increment (f : ℕ → ℝ) (t : ℕ) :
    drift f (t+1) - drift f t =
      -partialSum f t*(Real.log (↑(t+1:ℕ):ℝ)-Real.log t) := by
  unfold drift moment partialSum
  rw [sum_Icc_succ_top (Nat.succ_pos t),sum_Icc_succ_top (Nat.succ_pos t)]
  ring

theorem control {T Y : ℕ} {f : ℕ → ℝ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ Y)
    (he : ∀ t ∈ Icc T Y, |partialSum f t| ≤ ε) :
    |drift f Y-drift f T| ≤ ε*(Real.log Y-Real.log T) := by
  induction Y,hu using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have h1 := he y (mem_Icc.mpr ⟨hy,Nat.le_succ _⟩)
    have h2 := ih (fun t h => he t (Icc_subset_Icc le_rfl (Nat.le_succ _) h))
    have hm := Real.log_le_log (by exact_mod_cast ht.trans hy : (0:ℝ)<y)
      (by exact_mod_cast Nat.le_succ y : (y:ℝ) ≤ (↑(y+1:ℕ):ℝ))
    apply (abs_sub_le _ (drift f y) _).trans
    rw [increment,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hm)]

theorem variation {T Y : ℕ} {f : ℕ → ℝ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ Y)
    (he : ∀ t ∈ Icc T Y, |partialSum f t| ≤ ε) :
    |moment f Y - moment f T| ≤ 2*ε*Real.log Y := by
  have aux : ∀ n ∈ Icc T Y, |partialSum f n * Real.log n| ≤ ε*Real.log n := by
    intro n hn
    have hl := Real.log_nonneg (by exact_mod_cast ht.trans (mem_Icc.mp hn).1 : (1:ℝ) ≤ n)
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (he n hn) hl
  obtain ⟨h1,h2⟩ := abs_le.mp (aux Y (mem_Icc.mpr ⟨hu,le_rfl⟩))
  obtain ⟨h3,h4⟩ := abs_le.mp (aux T (mem_Icc.mpr ⟨le_rfl,hu⟩))
  obtain ⟨h5,h6⟩ := abs_le.mp (control ht hu he)
  unfold drift at h5 h6
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem shifted {T Y X r : ℕ} {f : ℕ → ℝ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ Y)
    (hx : Y ≤ X) (hr : 1 ≤ r) (hrx : r ≤ X)
    (he : ∀ t ∈ Icc T Y, |partialSum f t| ≤ ε) :
    |moment f T + partialSum f T * Real.log r - moment f Y| ≤ 3*ε*Real.log X := by
  have h0 := he T (mem_Icc.mpr ⟨le_rfl,hu⟩)
  have hp := (abs_nonneg _).trans h0
  have h1 := Real.log_le_log (by exact_mod_cast ht.trans hu : (0:ℝ)<Y) (by exact_mod_cast hx : (Y:ℝ) ≤ X)
  have h2 := Real.log_le_log (by exact_mod_cast hr : (0:ℝ)<r) (by exact_mod_cast hrx : (r:ℝ) ≤ X)
  have h3 := Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ r)
  have hv := variation ht hu he
  have hr' : |partialSum f T * Real.log r| ≤ ε*Real.log X := by
    rw [abs_mul,abs_of_nonneg h3]
    exact mul_le_mul h0 h2 h3 hp
  obtain ⟨h4,h5⟩ := abs_le.mp hv
  obtain ⟨h6,h7⟩ := abs_le.mp hr'
  apply abs_le.mpr
  constructor <;> linarith only [h4,h5,h6,h7,mul_le_mul_of_nonneg_left h1 hp]

end

#print axioms increment
#print axioms control
#print axioms variation
#print axioms shifted
end GoldbachZfcReduction.LogMoment
