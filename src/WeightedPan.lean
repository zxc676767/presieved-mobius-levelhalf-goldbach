import SquareFactors

/- General first factor. Includes the pre-sieved version and the exact proper-power
   correction in the squareful contribution to Paper 7. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.WeightedPan
noncomputable section
open ArithmeticFunction Finset Paper7Cut SquareFactors

def low (m Y : ℕ) : ℝ := ∑ d ∈ Icc 2 Y, if d ∣ m then weight d else 0

def dual (X Y : ℕ) := (X-2)/(Y+1)

theorem row_cut {m X : ℕ} (hm : 0 < m) (hx : m ≤ X-2) (Y : ℕ) :
    row m (dual X Y) Y = vonMangoldt m - low m Y := by
  have h0 : row m X 0 = vonMangoldt m := by
    rw [row, ← kernel m]
    refine sum_congr rfl fun d hd => ?_
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
    have ht := Nat.div_le_self m d
    rw [if_pos (by omega : m/d ≤ X), if_pos hp]
  have he : row m X Y = row m (dual X Y) Y := by
    unfold row dual
    refine sum_congr rfl fun d hd => ?_
    have ht := Nat.div_le_self m d
    by_cases hy : Y < d
    · have hu : m/d ≤ (X-2)/(Y+1) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < Y+1)]
        calc
          _ ≤ m/d*d := Nat.mul_le_mul_left _ hy
          _ = m := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
          _ ≤ _ := hx
      rw [if_pos (by omega : m/d ≤ X),if_pos hu]
    · simp [hy]
  have hf := row_diff m X Y hm
  have hs : (Icc 2 Y).filter (fun d => d ∣ m ∧ m ≤ d*X) =
      (Icc 2 Y).filter (fun d => d ∣ m) := by
    ext d
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by nlinarith [h.1.1,show m ≤ X by omega]⟩⟩
  rw [h0,he,hs,sum_filter] at hf
  unfold low
  linarith

def movingSum (X Y : ℕ) (f : ℕ → ℝ) :=
  ∑ e ∈ Icc 1 (dual X Y), ∑ n ∈ Icc 1 (X-2), f n * cell (X-n) e Y

theorem moving_rows (X Y : ℕ) (f : ℕ → ℝ) (hf : f 1 = 0) :
    movingSum X Y f =
    ∑ n ∈ Icc 1 (X-2), f n * (vonMangoldt (X-n) - low (X-n) Y) := by
  rw [movingSum,sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  by_cases h : n = 1
  · simp [h,hf]
  · rw [← mul_sum, swap _ _ _ (by omega),row_cut (X := X) (by omega) (by omega)]

theorem weighted_pan (X Y : ℕ) (W : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (X-2), (vonMangoldt n * W (X-n)) * vonMangoldt (X-n)) =
      (∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X-2)).filter
        (fun n => Nat.ModEq d n X), vonMangoldt n * W (X-n)) +
        movingSum X Y (fun n => vonMangoldt n * W (X-n)) := by
  rw [moving_rows _ _ _ (by simp)]
  simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  have h1 : (∑ d ∈ Icc 2 Y, if Nat.ModEq d n X then
      weight d * (vonMangoldt n * W (X-n)) else 0) =
      low (X-n) Y * (vonMangoldt n * W (X-n)) := by
    simp only [low,sum_mul,ite_mul,zero_mul,Nat.modEq_iff_dvd' (show n ≤ X by omega)]
  rw [h1]
  ring

def bad (m : ℕ) : ℝ := if Squarefree m then 0 else 1

def powers (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X-2), vonMangoldt n * bad (X-n) * vonMangoldt (X-n)

def psi (X q : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X-2), if q ∣ X-n then vonMangoldt n else 0

theorem power_support {m : ℕ} (h : bad m * vonMangoldt m ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = m := by
  have hm : vonMangoldt m ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hm)
  refine ⟨p,k,hp,?_,rfl⟩
  by_contra hn
  have : k = 1 := by omega
  simp [this,bad,hp.squarefree] at h

theorem expand_pair (m X Y : ℕ) (hm : 0 < m) (hx : m ≤ X) (v : ℝ) :
    -(v * bad m * low m Y) =
    ∑ a ∈ Icc 2 X, ∑ d ∈ Icc 2 Y, (moebius a : ℝ) * weight d *
      (if Nat.lcm d (a^2) ∣ m then v else 0) := by
  rw [bad,nonsquare_indicator hm hx,low,mul_neg,neg_mul,neg_neg]
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [Nat.lcm_dvd_iff]
  by_cases ha : a^2 ∣ m <;> by_cases hd : d ∣ m <;> simp [ha,hd]
  ring

/-- eq:sqful-split, exact error, retaining the sign of both Möbius factors. -/
theorem sqful_split (X Y : ℕ) :
    movingSum X Y (fun n => vonMangoldt n * bad (X-n)) =
    powers X + ∑ a ∈ Icc 2 X, ∑ d ∈ Icc 2 Y,
      (moebius a : ℝ) * weight d * psi X (Nat.lcm d (a^2)) := by
  rw [moving_rows _ _ _ (by simp)]
  have hf : (∑ a ∈ Icc 2 X, ∑ d ∈ Icc 2 Y,
      (moebius a : ℝ) * weight d * psi X (Nat.lcm d (a^2))) =
      ∑ n ∈ Icc 1 (X-2), -(vonMangoldt n * bad (X-n) * low (X-n) Y) := by
    simp_rw [psi,mul_sum]
    conv_lhs =>
      arg 2
      ext a
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    exact (expand_pair _ _ _ (by omega) (by omega) _).symm
  rw [hf,powers,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

end

#print axioms row_cut
#print axioms moving_rows
#print axioms weighted_pan
#print axioms power_support
#print axioms expand_pair
#print axioms sqful_split
end GoldbachZfcReduction.WeightedPan
