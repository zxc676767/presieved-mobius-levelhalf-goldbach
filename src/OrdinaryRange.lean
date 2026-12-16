import KernelTransfer

/- One ordinary prefix estimate, with a threshold independent of the target. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.OrdinaryRange
noncomputable section
open Filter Finset CoprimeKernel SquareScales

def Decay : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n : ℕ in atTop, |ordinary n| ≤ K/(Real.log n)^c

theorem quotient {X u d : ℕ} (hx : 1 ≤ X) (hD : 2 ≤ root X (1/48))
    (hu : root X (1/12) ≤ u) (hd : 0 < d) (hd' : (d:ℝ) ≤ root X (1/48)) :
    root X (1/24) ≤ ((u/d:ℕ):ℝ) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hq : 1 ≤ root X (1/24) := Real.one_le_rpow h1 (by norm_num)
  let k := ⌊root X (1/24)⌋₊+1
  have hk : (k:ℝ) ≤ root X (1/24)*root X (1/48) := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith [Nat.floor_le (show 0 ≤ root X (1/24) by linarith)]
  have hv : (k:ℝ)*d ≤ (u:ℝ) := by
    refine (mul_le_mul hk hd' (Nat.cast_nonneg _) (by nlinarith)).trans (le_trans ?_ hu)
    unfold root
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    norm_num
  have ht := (Nat.le_div_iff_mul_le hd).mpr (show k*d ≤ u by exact_mod_cast hv)
  apply le_trans _ (show (k:ℝ) ≤ ((u/d:ℕ):ℝ) by exact_mod_cast ht)
  unfold k
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem at_scale {c K : ℝ} (hc : 0 < c) (hk : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop, |ordinary n| ≤ K/(Real.log n)^c) :
    ∀ᶠ X : ℕ in atTop, ∀ u d : ℕ, root X (1/12) ≤ u → 0 < d →
      (d:ℝ) ≤ root X (1/48) → |ordinary (u/d)| ≤ K*(24:ℝ)^c/(Real.log X)^c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hr := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (N:ℝ))
  filter_upwards [hr,margin 0 (1/48) (by norm_num),eventually_ge_atTop 2] with X hn hm hx
  rw [Real.rpow_zero] at hm
  intro u d hu hd hd'
  have hv := quotient (by omega : 1 ≤ X) (by linarith) hu hd hd'
  have ht : (N:ℝ) ≤ ((u/d:ℕ):ℝ) := le_trans hn hv
  apply (hN (u/d) (by exact_mod_cast ht)).trans
  have hp : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hl := Real.log_pos hp
  have h0 : (0:ℝ) < X := by linarith
  have hg := Real.log_le_log (Real.rpow_pos_of_pos h0 (1/24)) hv
  rw [Real.log_rpow h0] at hg
  have h1 : 0 < Real.log X/24 := by positivity
  have h2 : Real.log X/24 ≤ Real.log ((u/d:ℕ):ℝ) := by linarith
  refine le_trans (div_le_div_of_nonneg_left hk (Real.rpow_pos_of_pos h1 c)
    (Real.rpow_le_rpow h1.le h2 hc.le)) ?_
  rw [Real.div_rpow hl.le (by norm_num),div_div_eq_mul_div]

end

#print axioms quotient
#print axioms at_scale
end GoldbachZfcReduction.OrdinaryRange
