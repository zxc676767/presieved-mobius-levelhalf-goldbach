import Paper7Hyperbola

set_option autoImplicit false
namespace GoldbachZfcReduction.DualLevel
noncomputable section
open Filter Finset Real SquareScales QuarterRange UniformTransfer PowerWindow
open RoughTotal RoughLevels Paper7PrimeRows PowerLengths CollarPower

variable {X T p Y : ℕ}

theorem logs (h : Good X Y) (ht : T ≤ 2*X) (hx : X ≤ T) :
    1 ≤ log X ∧ log X ≤ log T ∧ log T ≤ log X + 1 := by
  have hp : (0:ℝ) < X := by exact_mod_cast h.pos
  have ht' := (Nat.cast_le (α:=ℝ)).mpr hx
  have hu := log_le_log (hp.trans_le ht') (show (T:ℝ) ≤ 2*X by exact_mod_cast ht)
  rw [log_mul (by norm_num) hp.ne'] at hu
  exact ⟨by linarith [h.big],log_le_log hp ht',by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem common (h : Good X Y) (ht : T ≤ 2*X) (hx : X ≤ T)
    (hm : (log X)^(0:ℝ) ≤ root X (1/120)/2) :
    start X ≤ start T ∧ (start T:ℝ) ≤ root X (1/10) := by
  have hp : (1:ℝ) ≤ X := by exact_mod_cast h.pos
  have ht' := (Nat.cast_le (α:=ℝ)).mpr hx
  have hl := (logs h ht hx).2.2
  have h1 : root T (1/12) ≤ root X (1/12)*root X (1/120) := by
    unfold root
    have hT : (1:ℝ) ≤ T := hp.trans ht'
    rw [← rpow_add (by positivity),← log_le_log_iff (by positivity) (by positivity),
      log_rpow (by positivity),log_rpow (by positivity)]
    linarith [h.big]
  have h2 : root T (1/12)+1 ≤ 2*root T (1/12) := by
    linarith [show 1 ≤ root T (1/12) from one_le_rpow (hp.trans ht') (by norm_num)]
  have hT : (1:ℝ) ≤ T := hp.trans ht'
  constructor
  · exact Nat.succ_le_succ (Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg X) ht' (by norm_num : (0:ℝ) ≤ 1/12)))
  · rw [start,Nat.cast_add,Nat.cast_one]
    have hf := Nat.floor_le (by unfold root; positivity : 0 ≤ root T (1/12))
    apply le_trans (b:=2*(root X (1/12)*root X (1/120))) (by linarith only [h1,h2,hf])
    have h3 : 2 ≤ root X (1/120) := by rw [rpow_zero] at hm; linarith
    have hh : root X (1/10) = root X (1/120)*(root X (1/12)*root X (1/120)) := by
      unfold root
      rw [← rpow_add (by positivity : (0:ℝ) < X),← rpow_add (by positivity : (0:ℝ) < X)]
      norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_right h3 (by unfold root; positivity)

theorem large (h : Good X Y) (ht : T ≤ 2*X) (hx : X ≤ T)
    (hy : ⌊root X (1/3)⌋₊ ≤ Y) (hp : Y < p) (hh : p.Prime) :
    root T (1/4) ≤ p ∧ Odd p := by
    have hv := (logs h ht hx).2.2
    have hX : (0:ℝ) < X := by exact_mod_cast h.pos
    have hT : (0:ℝ) < T := hX.trans_le (by exact_mod_cast hx)
    have hl : root T (1/4) ≤ root X (1/3) := by
      unfold root
      rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hT,log_rpow hX]
      linarith [h.big]
    exact ⟨hl.trans ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hy.trans_lt hp)),
      hh.odd_of_ne_two (by linarith [h.low])⟩

theorem range {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℕ, X ≤ T → T ≤ 2*X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      admissible X (cut X ε) A (fun _ => start T) := by
  filter_upwards [window,margin 0 (1/120) (by norm_num),margin (A+1+8) (1/40) (by norm_num)]
    with X hw hm hv
  intro T hx ht ε h0 h1 p hp
  have h := (hw ε h0 h1).1
  obtain ⟨h2,h3⟩ := common h ht hx hm
  have hu : stop X p ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  exact ⟨h2,Nat.le_floor (RoughRange.sized (b:=A+1+8) (by linarith) h hv h3 (bounds hp).2.2.1.le hu)⟩

end

#print axioms logs
#print axioms common
#print axioms large
#print axioms range
end GoldbachZfcReduction.DualLevel
