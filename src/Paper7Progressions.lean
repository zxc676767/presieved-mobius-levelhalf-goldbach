import Paper7Cut

/- Reconstruct the progression formulas with actual endpoints and congruences. -/
namespace GoldbachZfcReduction.Paper7Cut
noncomputable section
open Finset ArithmeticFunction

def R (X : ℕ) : ℝ := ∑ n ∈ Icc 1 (X-1), vonMangoldt n * vonMangoldt (X-n)

def S1 (X Y : ℕ) : ℝ :=
  ∑ d ∈ Icc 2 Y, weight d *
    ∑ n ∈ (Icc 1 (X-2)).filter (fun n => Nat.ModEq d n X), vonMangoldt n

def S2 (X e upper : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 upper).filter (fun n => Nat.ModEq e n X),
    vonMangoldt n * weight ((X-n)/e)

def discrepancy (X E Y : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 E, (S2 X e (X-2) - S2 X e (X-e*(Y+1)))

theorem remove_end (X : ℕ) :
    R X = ∑ n ∈ Icc 1 (X-2), vonMangoldt n * vonMangoldt (X-n) := by
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro i hi hn
    simp only [mem_Icc] at hi hn
    have he : X-i = 1 := by omega
    simp [he]

theorem small_progressions (X Y : ℕ) : small X Y = S1 X Y := by
  unfold small S1
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  have hx : n ≤ X := by omega
  have hset : ((X-n).divisors.filter (fun d => d ≤ Y)) =
      ((Icc 1 Y).filter fun d => Nat.ModEq d n X) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc, Nat.modEq_iff_dvd' hx]
    have hp : 0 < X-n := by omega
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hp.ne'⟩,h.1.2⟩⟩
  simp only [mul_comm (vonMangoldt n)]
  rw [← sum_filter, hset, sum_filter]
  symm
  apply sum_subset
  · intro d hd
    simp only [mem_Icc] at hd ⊢
    omega
  · intro d hd hn'
    simp only [mem_Icc] at hd hn'
    have he : d = 1 := by omega
    simp [he,weight_one]

theorem static_progressions (X E : ℕ) :
    layer X E 0 = ∑ e ∈ Icc 1 E, S2 X e (X-2) := by
  refine sum_congr rfl fun e _ => ?_
  unfold S2
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  rw [static _ _ (by omega), mul_ite, mul_zero]
  simp only [Nat.modEq_iff_dvd' (show n ≤ X by omega)]

theorem moving_progressions (X E Y : ℕ) (hY : 1 ≤ Y) :
    layer X E Y = ∑ e ∈ Icc 1 E, S2 X e (X-e*(Y+1)) := by
  refine sum_congr rfl fun e he => ?_
  have he1 := (mem_Icc.mp he).1
  have hset : (Icc 1 (X-2)).filter (fun n => e ∣ X-n ∧ Y < (X-n)/e) =
      (Icc 1 (X-e*(Y+1))).filter (fun n => Nat.ModEq e n X) := by
    ext n
    simp only [mem_filter, mem_Icc]
    by_cases h : 1 ≤ n
    · have hm := moving X n e Y h he1 hY
      constructor
      · intro H
        exact ⟨⟨h,hm.mp ⟨H.1.2,H.2.2⟩⟩,(Nat.modEq_iff_dvd' (by omega : n ≤ X)).mpr H.2.1⟩
      · intro H
        obtain ⟨ha,hb⟩ := hm.mpr H.1.2
        exact ⟨⟨h,ha⟩,(Nat.modEq_iff_dvd' (by omega : n ≤ X)).mp H.2,hb⟩
    · simp [h]
  unfold S2
  rw [← hset, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : e ∣ X-n <;> simp [cell, hd, mul_ite]

theorem pan (X Y : ℕ) (hY : 1 ≤ Y) :
    R X = S1 X Y + ∑ e ∈ Icc 1 ((X-2)/(Y+1)), S2 X e (X-e*(Y+1)) := by
  rw [remove_end, split_R X Y, small_progressions, moving_progressions X _ _ hY]

theorem delta_eq (X E Y : ℕ) (hY : 1 ≤ Y) :
    discrepancy X E Y = layer X E 0 - layer X E Y := by
  rw [discrepancy, sum_sub_distrib, static_progressions, moving_progressions X _ _ hY]

theorem fubini_flip (X E Y : ℕ) (hY : 1 ≤ Y) :
    discrepancy X E Y =
    ∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc (max 1 (X-d*E)) (X-2)).filter
      (fun n => Nat.ModEq d n X), vonMangoldt n := by
  rw [delta_eq X E Y hY, fubini]
  refine sum_congr rfl fun d _ => ?_
  have hset : (Icc 1 (X-2)).filter (fun n => d ∣ X-n ∧ X-d*E ≤ n) =
      (Icc (max 1 (X-d*E)) (X-2)).filter (fun n => Nat.ModEq d n X) := by
    ext n
    simp only [mem_filter, mem_Icc, max_le_iff]
    by_cases h : n ≤ X
    · simp only [Nat.modEq_iff_dvd' h]
      tauto
    · have ho : ¬ n ≤ X-2 := by omega
      simp [ho]
  rw [hset]

/-- Pointwise triangle inequality with both analytic errors explicitly supplied. -/
theorem static_error (X Y : ℕ) (hY : 1 ≤ Y) (main A B : ℝ)
    (hs : |S1 X Y - main| ≤ A) (hd : |discrepancy X ((X-2)/(Y+1)) Y| ≤ B) :
    |R X - (main + ∑ e ∈ Icc 1 ((X-2)/(Y+1)), S2 X e (X-2))| ≤ A+B := by
  have he : R X - (main + ∑ e ∈ Icc 1 ((X-2)/(Y+1)), S2 X e (X-2)) =
      S1 X Y - main - discrepancy X ((X-2)/(Y+1)) Y := by
    rw [pan X Y hY, discrepancy, sum_sub_distrib]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hs hd)

end

#print axioms remove_end
#print axioms small_progressions
#print axioms static_progressions
#print axioms moving_progressions
#print axioms pan
#print axioms delta_eq
#print axioms fubini_flip
#print axioms static_error
end GoldbachZfcReduction.Paper7Cut
