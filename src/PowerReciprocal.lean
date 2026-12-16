import PowerDensities
import PowerWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerReciprocal
noncomputable section
open Filter Finset Real Paper7PrimeRows PowerDensities PowerWindow PowerAbel CollarPower Paper7PowerCut

def sumInv (X Y : ℕ) := ∑ p ∈ active X Y, ((p:ℝ)-1)⁻¹

variable {X Y : ℕ}

theorem convert_sum (X Y : ℕ) :
    sumInv X Y = ∑ p ∈ Ioc Y (edge X Y), factor X p * invLog p := by
  rw [sumInv,active_eq,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  unfold factor invLog
  split
  · rename_i hh
    have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hh.1.one_lt)
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hl.ne',one_mul]
  · rw [zero_mul]

theorem two_endpoints (h : Good X Y) :
    |sumInv X Y - (log (log (edge X Y))-log (log Y))| ≤ 26/log Y := by
  rw [convert_sum]
  have hh := PowerAbel.compare (E:=edge X Y) (f:=factor X) (B:=25) h.low (le_max_left Y (WeightedPan.dual X Y))
    (fun n hn hu => density h.pos h.low hn (hu.trans h.top) (PowerWindow.sqrt_le h hu) h.above)
  norm_num [invLog,div_eq_mul_inv] at hh ⊢
  exact hh

theorem adjust {k : ℕ} {u : ℝ} (hl : 12 ≤ log X) (hk : log X / 4 ≤ log k)
    (h1 : u-1 ≤ log k) (h2 : log k ≤ u) :
    |log (log k)-log u| ≤ 4/log X := by
  have hp : 0 < log k := by linarith
  have hh := log_step hp h2
  have hm : log u-log (log k) ≤ 4/log X := by
    refine hh.2.trans ?_
    apply (mul_le_of_le_one_left (inv_nonneg.mpr hp.le) (by linarith : u-log k ≤ 1)).trans
    rw [← one_div,div_le_div_iff₀ hp (by linarith)]
    linarith
  have ht := log_le_log hp h2
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem exact_ratio {ε : ℝ} (hl : 0 < log X) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    coeff ε = log ((1/2+ε)*log X) - log ((1/2-ε)*log X) := by
  have h2 : 0 < 1/2-ε := by linarith
  have h3 : 0 < 1/2+ε := by linarith
  rw [coeff,← log_div (by positivity) (by positivity)]
  congr 1
  rw [div_eq_div_iff (by linarith) (by positivity)]
  ring

theorem asymptotic :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |sumInv X (cut X ε) - coeff ε| ≤ 112/log X := by
  filter_upwards [window] with X h
  intro ε h0 h1
  obtain ⟨hg,hy,hy',he,he'⟩ := h ε h0 h1
  let Y := cut X ε
  have hl : 0 < log X := by linarith [hg.big]
  have hp : 0 < log Y := by linarith [show log X/4 ≤ log Y from hg.wide]
  have hw : log Y ≤ log (edge X Y) :=
    log_le_log (by exact_mod_cast (show 0 < Y by have : 2 ≤ Y := hg.low; omega))
      (by exact_mod_cast le_max_left Y (WeightedPan.dual X Y))
  have h2 := abs_le.mp (adjust hg.big hg.wide hy hy')
  have h3 := abs_le.mp (adjust hg.big (hg.wide.trans hw) he he')
  have h4 : 26/log Y ≤ 104/log X := by
    rw [div_le_div_iff₀ hp hl]
    linarith [show log X/4 ≤ log Y from hg.wide]
  have h5 := abs_le.mp ((two_endpoints hg).trans h4)
  rw [exact_ratio hl h0 h1,abs_le]
  simp only [div_eq_mul_inv] at h2 h3 h5 ⊢
  constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,h5.1,h5.2]

theorem bounded :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → sumInv X (cut X ε) ≤ 56 := by
  filter_upwards [geometry,window] with X hh h
  intro ε h0 h1
  apply (hh ε h0 h1).2.2.trans
  have hb := (h ε h0 h1).1.big
  have hl : 1/log X ≤ 1 := (div_le_iff₀ (by linarith : 0 < log X)).mpr (by linarith)
  linarith

end

#print axioms convert_sum
#print axioms two_endpoints
#print axioms adjust
#print axioms exact_ratio
#print axioms asymptotic
#print axioms bounded
end GoldbachZfcReduction.PowerReciprocal
