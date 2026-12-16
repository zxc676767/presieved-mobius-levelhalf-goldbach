import BVMean

set_option autoImplicit false
namespace GoldbachZfcReduction.SieveCutoff
noncomputable section
open Real

def scale (U j : ℕ) : ℝ := 2*(U:ℝ)*log j
def code (U j : ℕ) := ⌊scale U j⌋₊
def period (U : ℕ) := 2*U^2+1
def len (U y : ℕ) := if y = 0 then 0 else code U y + 1

instance (U : ℕ) : NeZero (period U) := ⟨by unfold period; omega⟩

theorem nonneg (U : ℕ) {j : ℕ} (hj : 0 < j) : 0 ≤ scale U j := by
  have hl := log_nonneg (show (1:ℝ) ≤ j by exact_mod_cast hj)
  unfold scale
  positivity

theorem short {U j : ℕ} (hj : 0 < j) (hu : j ≤ U) : code U j < period U := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < j by exact_mod_cast hj)
  have h' : log j ≤ U := by linarith [show (j:ℝ) ≤ U by exact_mod_cast hu]
  apply Nat.lt_succ_of_le
  have he : (code U j:ℝ) ≤ 2*(U:ℝ)^2 := calc
    _ ≤ scale U j := Nat.floor_le (nonneg U hj)
    _ ≤ 2*(U:ℝ)*U := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring
  exact_mod_cast he

theorem fits {U y : ℕ} (hy : y ≤ U) : len U y ≤ period U := by
  unfold len
  split
  · exact Nat.zero_le _
  · exact short (by omega) hy

theorem pair_le (U : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    code U m + code U n ≤ code U (m*n) := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  refine (add_le_add (Nat.floor_le (nonneg U hm)) (Nat.floor_le (nonneg U hn))).trans ?_
  unfold scale
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add]

theorem gap {U y j : ℕ} (hy : 0 < y) (hl : y < j) (hu : j ≤ U) :
    scale U y + 2 ≤ scale U j := by
  have hp : (0:ℝ) < j := by exact_mod_cast hy.trans hl
  have hv : (0:ℝ) < y := by exact_mod_cast hy
  have h := Real.log_le_sub_one_of_pos (div_pos hv hp)
  rw [Real.log_div hv.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  have hd : 1 ≤ (log j - log y)*j := by
    have : (y:ℝ)+1 ≤ j := by exact_mod_cast hl
    linarith
  have hlog := (Real.log_le_log hv (show (y:ℝ) ≤ j by exact_mod_cast hl.le))
  have hg := hd.trans (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ U by exact_mod_cast hu)
    (sub_nonneg.mpr hlog))
  unfold scale
  linarith

/-- Exact integer hyperbolic cutoff, also at y = 0 and mn = y. -/
theorem exact_cut {U y m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hu : m*n ≤ U) :
    code U m + code U n < len U y ↔ m*n ≤ y := by
  have hp := Nat.mul_pos hm hn
  by_cases hy : y = 0
  · simp [len,hy,hp.ne']
  rw [len,if_neg hy,Nat.lt_succ_iff]
  constructor
  · intro hh
    by_contra! hg
    have hf : (code U m:ℝ) + code U n ≤ code U y := by exact_mod_cast hh
    have h := gap (Nat.pos_of_ne_zero hy) hg hu
    have he : scale U (m*n) = scale U m + scale U n := by
      unfold scale
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add]
    rw [he] at h
    have hc := hf.trans (Nat.floor_le (nonneg U (Nat.pos_of_ne_zero hy)))
    unfold code at hc
    linarith [Nat.lt_floor_add_one (scale U m),Nat.lt_floor_add_one (scale U n)]
  · intro h
    refine (pair_le U hm hn).trans (Nat.floor_mono ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast h))
      (by positivity)

end

#print axioms nonneg
#print axioms short
#print axioms fits
#print axioms pair_le
#print axioms gap
#print axioms exact_cut
end GoldbachZfcReduction.SieveCutoff
