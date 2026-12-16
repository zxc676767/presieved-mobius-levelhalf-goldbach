import LagTail

set_option autoImplicit false
namespace GoldbachZfcReduction.LagSpacing
noncomputable section
open Finset Real Filter LineRemote LagTail LineFlip LineSequence
open scoped Classical

theorem budget {X : ℕ} (hl : 2 ≤ log X) :
    (limitG X:ℝ) ≤ (log X)^81 := by
  have hp : 0 < log X := by linarith
  have h : VaughanDivisors.H X ≤ (log X)^2 := by
    unfold VaughanDivisors.H
    nlinarith
  have h1 := pow_le_pow_left₀ (VaughanDivisors.hpos X) h 40
  rw [← pow_mul,show (2:ℕ)*40=80 by rfl] at h1
  have h2 : (1:ℝ) ≤ (log X)^80 := one_le_pow₀ (by linarith)
  have h3 := Nat.ceil_lt_add_one (pow_nonneg (VaughanDivisors.hpos X) 40)
  unfold limitG
  rw [pow_succ _ 80]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hl (show 0 ≤ (log X)^80 by positivity)]

theorem distant (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ g k : ℕ, 1 ≤ g → g ≤ limitG X →
    cutoff X / g < k → (log X)^A < (k:ℝ) := by
  filter_upwards [gap_grows (A+81),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with X h hl
  have hl' : 2 ≤ log X := hl
  have hp : 0 < log X := by linarith
  intro g k hg hG hk
  have hx : (cutoff X:ℝ) < k*(g:ℝ) := by exact_mod_cast (Nat.div_lt_iff_lt_mul hg).mp hk
  have hu := hx.trans_le (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hG).trans (budget hl')) (Nat.cast_nonneg _))
  rw [rpow_add hp,show (log X)^(81:ℝ) = (log X)^81 by norm_cast] at h
  exact lt_of_mul_lt_mul_right (h.trans_lt hu) (by positivity)

theorem common {X p b m n d h : ℕ} (he : p*m+b*d = X) (hs : m = n+b*h) :
    m.gcd n ∣ X.gcd b * m.gcd h := by
  have hu : m.gcd n ∣ b*h := by
    have hd : m.gcd n ∣ n+b*h := by rw [← hs];exact Nat.gcd_dvd_left m n
    simpa using Nat.dvd_sub (Nat.le_add_right n (b*h)) hd (Nat.gcd_dvd_right m n)
  have hx : m.gcd b ∣ X.gcd b := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left m n) hu)
    (dvd_trans (Nat.gcd_mul_dvd_mul_gcd m b h) (mul_dvd_mul_right hx _))

theorem retained {X Y Z R D G i h : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (hi : i ∈ range (size X Y Z R D r-h)) (ht : LagTrim.test X Y Z R D G r h i) :
    let d := nextD X Y Z R D r
    let m := nextM X Y Z R D r
    (d i).gcd (d (i+h)) ≤ G ∧ (m i).gcd (m (i+h)) ≤ X.gcd r.2 * G := by
  have hi' : i < size X Y Z R D r := by rw [mem_range] at hi;omega
  have hs := spec hr hi'
  have he := LineSequence.step hr (Nat.le_add_right i h)
    (show i+h < size X Y Z R D r by rw [mem_range] at hi;omega)
  rw [Nat.add_sub_cancel_left] at he
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hs.2.1).1
  have hb : 0 < r.2 := (mem_Icc.mp (data hr).2.1).1
  have hg := Nat.mul_pos (Nat.gcd_pos_of_pos_right X hb) (Nat.gcd_pos_of_pos_left h hp)
  exact ⟨(LineKernel.pair hr hi).1.trans_le ht.2.1,
    (Nat.le_of_dvd hg (common hs.2.2 he.2)).trans (Nat.mul_le_mul_left _ ht.2.2)⟩

end

#print axioms budget
#print axioms distant
#print axioms common
#print axioms retained
end GoldbachZfcReduction.LagSpacing
