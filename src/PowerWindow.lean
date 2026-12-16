import PowerAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerWindow
noncomputable section
open Finset Filter Real SquareScales WeightedPan CollarPower Paper7PrimeRows

def edge (X Y : ℕ) := max Y (dual X Y)

structure Good (X Y : ℕ) : Prop where
  pos : 0 < X
  big : 12 ≤ log X
  low : 2 ≤ Y
  above : log X ≤ Y
  wide : log X / 4 ≤ log Y
  top : edge X Y ≤ X
  square : (edge X Y:ℝ) ≤ (2*(Y:ℝ))^2

variable {X Y n : ℕ}

theorem active_eq (X Y : ℕ) :
    active X Y = (Ioc Y (edge X Y)).filter fun p => p.Prime ∧ ¬ p ∣ X := by
  have ht : Ioc Y (dual X Y) = Ioc Y (edge X Y) := by
    ext p
    simp only [mem_Ioc,edge]
    omega
  rw [active,ht]

theorem sqrt_le (h : Good X Y) (hn : n ≤ edge X Y) : (Nat.sqrt n:ℝ) ≤ 2*Y := by
  have h1 : (Nat.sqrt n:ℝ)^2 ≤ edge X Y := by
    exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))).trans hn
  exact le_of_sq_le_sq (h1.trans h.square) (by positivity)

theorem product_le (X Y : ℕ) : dual X Y * (Y+1) ≤ X :=
  (Nat.div_mul_le_self (X-2) (Y+1)).trans (Nat.sub_le X 2)

theorem window :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      Good X (cut X ε) ∧
      (1/2-ε)*log X-1 ≤ log (cut X ε) ∧ log (cut X ε) ≤ (1/2-ε)*log X ∧
      (1/2+ε)*log X-1 ≤ log (edge X (cut X ε)) ∧ log (edge X (cut X ε)) ≤ (1/2+ε)*log X := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (12:ℝ)),
    margin 1 (1/3) (by norm_num)] with X hx hl hm
  intro ε he hu
  let y := root X (1/2-ε)
  let d := root X (1/2+ε)
  let Y := cut X ε
  let E := edge X Y
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hl' : 12 ≤ log X := hl
  rw [rpow_one] at hm
  have hy : root X (1/3) ≤ y := rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hd : y ≤ d := rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h8 : 8 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd0 : 0 < d := by linarith
  have hx' : d*y = X := by
    unfold d y root
    rw [← rpow_add hp,show 1/2+ε+(1/2-ε) = 1 by ring,rpow_one]
  have hY : (Y:ℝ) ≤ y := Nat.floor_le hy0.le
  have hY' : y ≤ 2*(Y:ℝ) := by linarith [show y < (Y:ℝ)+1 from Nat.lt_floor_add_one _]
  have hw := Paper7Dual.rounding (by linarith : 2 ≤ y) hd hx'
  have hE : (E:ℝ) ≤ d := by
    rw [show E = max Y (dual X Y) by rfl,Nat.cast_max]
    exact max_le (hY.trans hd) ((div_le_one hd0).mp hw.2)
  have hE' : d ≤ 2*(E:ℝ) := by
    have h4 : 4/y ≤ 1/2 := (div_le_iff₀ hy0).mpr (by linarith)
    have hv : 1/2 ≤ (dual X Y:ℝ)/d := (by linarith : (1:ℝ)/2 ≤ 1-4/y).trans hw.1
    have hq : (dual X Y:ℝ) ≤ E := by exact_mod_cast (le_max_right Y (dual X Y))
    linarith [(le_div_iff₀ hd0).mp hv]
  have hb (u : ℝ) (k : ℕ) (h : (k:ℝ) ≤ root X u) (ht : root X u ≤ 2*(k:ℝ)) :
      u*log X-1 ≤ log k ∧ log k ≤ u*log X := by
    unfold root at h ht
    have hv : (0:ℝ) < k := by linarith [rpow_pos_of_pos hp u]
    have h2 := log_le_log hv h
    have h3 := log_le_log (rpow_pos_of_pos hp u) ht
    rw [log_rpow hp] at h2 h3
    rw [log_mul (by norm_num) hv.ne'] at h3
    exact ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],h2⟩
  have ha := hb (1/2-ε) Y hY hY'
  have hc := hb (1/2+ε) E hE hE'
  refine ⟨⟨hx,hl',?_,?_,?_,?_,?_⟩,ha.1,ha.2,hc⟩
  · exact_mod_cast (show (2:ℝ) ≤ Y by linarith)
  · change log X ≤ (Y:ℝ)
    linarith
  · change log X/4 ≤ log Y
    nlinarith [ha.1]
  · have hv : d ≤ X := by
      apply le_trans (le_mul_of_one_le_right hd0.le (by linarith : 1 ≤ y)) hx'.le
    exact_mod_cast hE.trans hv
  · have hv : d ≤ root X (2/3) := rpow_le_rpow_of_exponent_le h1 (by linarith)
    apply (hE.trans hv).trans
    have ht : root X (2/3) = root X (1/3)^2 := by
      unfold root
      rw [← rpow_mul_natCast hp.le]
      norm_num
    rw [ht]
    exact pow_le_pow_left₀ (rpow_nonneg hp.le _) (hy.trans hY') 2

end

#print axioms active_eq
#print axioms sqrt_le
#print axioms product_le
#print axioms window
end GoldbachZfcReduction.PowerWindow
