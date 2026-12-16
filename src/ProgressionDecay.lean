import MertensFloor

/- The ordinary Möbius decay assumption of v5 is a consequence of Progressions. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ProgressionDecay
noncomputable section
open Finset Filter MertensBounds UniformTransfer PrefixPNT MertensIdentity
open OrdinaryRange Paper7Ordinary

theorem window {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, |S n| ≤ C * scale n a) :
    ∀ᶠ u : ℕ in atTop, Window u (u*(u+1)) (C/(Real.log u)^a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N,absorb a] with u hu hv
  obtain ⟨h9,hl,_⟩ := hv
  have hp : (0:ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have h0 : 0 < Real.log u := by linarith
  intro n hn
  have hn' := (mem_Icc.mp hn).1
  have hh := Real.log_le_log hp (by exact_mod_cast hn' : (u:ℝ) ≤ n)
  apply (hN n (hu.trans hn')).trans
  rw [scale,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow h0.le hh ha)

theorem from_pnt (hp : PNT) : Decay := by
  intro c hc
  obtain ⟨C,hC,h⟩ := MertensBootstrap.all hp (c+1)
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [window (by positivity : 0 ≤ c+1) hC h,
    SquareScales.margin c 1 (by norm_num),absorb c] with u hs hm hv
  obtain ⟨h9,hl,_⟩ := hv
  have hu : 1 ≤ u := by omega
  have h0 : 0 < Real.log u := by linarith
  have h1 := Real.rpow_pos_of_pos h0 c
  rw [SquareScales.root,Real.rpow_one] at hm
  have ht := MertensFloor.bridge hu rfl
    (by positivity : 0 ≤ C/(Real.log u)^(c+1)) hs
  apply ht.trans
  rw [add_div (1:ℝ) (4*C)]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  · apply le_trans (mul_le_mul_of_nonneg_left (by linarith : 1+Real.log u ≤ 2*Real.log u)
      (by positivity : 0 ≤ 2*(C/(Real.log u)^(c+1))))
    rw [Real.rpow_add h0,Real.rpow_one]
    exact le_of_eq (by field_simp; ring)

theorem ordinary (hp : Progressions) : Decay := from_pnt (all_prefixes hp)

theorem square (hp : Progressions) : Paper7Square.PartTwo :=
  Paper7Ordinary.part_two (ordinary hp) hp

end

#print axioms window
#print axioms from_pnt
#print axioms ordinary
#print axioms square
end GoldbachZfcReduction.ProgressionDecay
