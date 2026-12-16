import MertensScale

/- Both thresholds are chosen before X. Neither estimate is averaged in X. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensWindows
noncomputable section
open Filter Finset MertensScale PrefixPNT UniformTransfer MertensBounds MertensIdentity ModThree

theorem ready (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X ∧ 2 ≤ t X ∧ 1 ≤ Z X ∧ N ≤ Z X ∧ N ≤ D X := by
  have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop (max (2:ℝ) N))
  filter_upwards [h,absorb 1] with X hv hx
  have hl := hx.2.1
  change max (2:ℝ) N ≤ t X at hv
  obtain ⟨h2,hN⟩ := max_le_iff.mp hv
  have hp : 0 < Real.log X := by linarith
  have hz := (floor_bounds X).1
  obtain ⟨hd,_,hD⟩ := gap hp h2
  have hd' : (0:ℝ) < D X := by exact_mod_cast hd
  have he := Real.log_le_sub_one_of_pos hd'
  have hh := lower hp h2
  exact ⟨hl,h2,by exact_mod_cast (by linarith : (1:ℝ) ≤ Z X),
    by exact_mod_cast hN.trans hz,by exact_mod_cast (by linarith : (N:ℝ) ≤ D X)⟩

theorem cutoff {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ X : ℕ in atTop, (D X:ℝ) ≤ scale X b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SquareScales.margin (4*b) 1 (by norm_num))
  filter_upwards [ready N] with X hv
  obtain ⟨hl,ht,_,hn,_⟩ := hv
  have hs := hN (Z X+1) (by omega)
  rw [SquareScales.root,Real.rpow_one] at hs
  have hp : 0 < Real.log X := by linarith
  have hf := Real.rpow_le_rpow (by linarith : 0 ≤ t X) (floor_bounds X).2.1
    (by positivity : 0 ≤ 4*b)
  rw [power hp] at hf
  have hq : (Real.log X)^b ≤ (↑(Z X+1:ℕ):ℝ) := by linarith [Real.rpow_pos_of_pos hp b]
  rw [scale,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (D X))).trans
  exact_mod_cast Nat.div_mul_le_self X (Z X+1)

theorem previous {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, |S n| ≤ C * scale n a) :
    ∀ᶠ X : ℕ in atTop, Window (D X) X (C*(2:ℝ)^a/(Real.log X)^a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [ready N] with X hv
  obtain ⟨hl,ht,_,_,hn⟩ := hv
  have hp : 0 < Real.log X := by linarith
  obtain ⟨hd,_,hD⟩ := gap hp ht
  intro n hmem
  have hu := (mem_Icc.mp hmem).1
  have hb := hD.trans (Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < D X)
    (by exact_mod_cast hu : (D X:ℝ) ≤ n))
  apply (hN n (hn.trans hu)).trans
  rw [scale,← mul_div_assoc]
  apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ C*n)
    (Real.rpow_pos_of_pos (by positivity : 0 < Real.log X/2) a)
    (Real.rpow_le_rpow (by positivity) hb ha)).trans
  rw [Real.div_rpow hp.le (by norm_num),div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem prime_error {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, |err n| ≤ B * scale n (4*b)) :
    ∀ᶠ X : ℕ in atTop, ∀ d ∈ Icc 1 (D X),
      |err (X/d)| ≤ B/(Real.log X)^b * (↑(X/d:ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [ready N] with X hv
  obtain ⟨hl,ht,_,hn,_⟩ := hv
  have hp : 0 < Real.log X := by linarith
  intro d hmem
  obtain ⟨hd,hu⟩ := mem_Icc.mp hmem
  have hq := (Nat.le_div_iff_mul_le (Nat.succ_pos (Z X))).mp hu
  rw [mul_comm] at hq
  have hr : Z X+1 ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr hq
  have hg := (floor_bounds X).2.1.trans (Real.log_le_log (by positivity)
    (by exact_mod_cast hr : (↑(Z X+1:ℕ):ℝ) ≤ (↑(X/d:ℕ):ℝ)))
  have hf := Real.rpow_le_rpow (by linarith : 0 ≤ t X) hg (by positivity : 0 ≤ 4*b)
  rw [power hp] at hf
  apply (hN _ (hn.trans ((Nat.le_succ _).trans hr))).trans
  rw [scale,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

end

#print axioms ready
#print axioms cutoff
#print axioms previous
#print axioms prime_error
end GoldbachZfcReduction.MertensWindows
