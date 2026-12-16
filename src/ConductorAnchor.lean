import ConductorMain

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorAnchor
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias SquareMain Paper7Series ConductorMain

theorem at_multiple {X r : ℕ} {A C J : ℝ} (hr : 1 ≤ r)
    (hx : 1 ≤ X) (hl : 1 ≤ Real.log (r*X:ℕ))
    (ht : start (r*X) ≤ X/r) (hp : EndpointMeans.Plain (r*X) A C)
    (hj : |EndpointMeans.anchor (r*X)-singular (r*X)| ≤ J/(Real.log (r*X:ℕ))^A) :
    |finiteValue X r - singular (r*X)| ≤ (3*C+J)/(Real.log (r*X:ℕ))^A := by
  have hu := (Nat.div_le_self X r).trans (Nat.le_mul_of_pos_left X hr)
  have hrx := Nat.le_mul_of_pos_right r hx
  have hv := shifted ((show 1 ≤ start (r*X) from Nat.succ_pos _).trans ht) hu
    le_rfl hr hrx (fun t hh => EndpointMeans.interval hp t (Icc_subset_Icc ht le_rfl hh))
  rw [add_div]
  apply (abs_sub_le _ (EndpointMeans.anchor (r*X)) _).trans
  apply add_le_add _ hj
  rw [finiteValue,EndpointMeans.anchor,neg_sub_neg,abs_sub_comm]
  have h0 : 0 < Real.log (r*X:ℕ) := by linarith
  apply hv.trans
  rw [Real.rpow_add h0,Real.rpow_one]
  rw [Nat.cast_mul] at h0 ⊢
  exact le_of_eq (by field_simp [h0.ne']; ring)

theorem enough {X r : ℕ} (hr : 1 ≤ r) (hr3 : r^3 ≤ X)
    (ht : start (r*X) ≤ Nat.sqrt (r*X)) :
    start (r*X) ≤ X/r := by
  rw [Nat.le_div_iff_mul_le hr]
  have hu := Nat.le_sqrt'.mp ht
  have hs : (start (r*X) * r)^2 ≤ X^2 := by
    rw [mul_pow]
    calc
      _ ≤ r*X*r^2 := Nat.mul_le_mul_right _ hu
      _ = r^3*X := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hr3
  by_contra! hh
  exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left hh (by decide))

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ r : ℕ, 1 ≤ r → r^3 ≤ X →
      |finiteValue X r - singular (r*X)| ≤ H/(Real.log X)^A := by
  obtain ⟨C,hc,hC⟩ := OrdinaryUniform.uniform PerronDecay.ordinary_decay ha
  obtain ⟨J,hj,hJ⟩ := AnchorUniform.normalized PerronDecay.ordinary_decay ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hC.and (hJ.and (QuarterRange.range ha)))
  refine ⟨3*C+J,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,absorb A] with X hn hv
  intro he r hr hr3
  have hx : 1 ≤ X := by linarith [hv.1]
  have hx' := Nat.le_mul_of_pos_left X hr
  have hm := hx.trans hx'
  obtain ⟨hu,hj',_,hl,_,h1,h2,hQ⟩ := hN _ (hn.trans hx')
  have hs0 := hQ _ h1 h2
  have hs := enough hr hr3 (hs0.1.trans hs0.2.1)
  have hp : EndpointMeans.Plain (r*X) A C := by
    intro u hlo hhi
    apply (hu _ _ hm (Nat.le_self_pow (by decide) _) hlo hhi).trans
    exact div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  apply (at_multiple hr hx hl hs hp (hj' (he.mul_left r))).trans
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx
  have hl0 : 0 < Real.log X := by linarith [hv.2.1]
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl0 _)
    (Real.rpow_le_rpow hl0.le (Real.log_le_log hx0 (by exact_mod_cast hx')) ha.le)

end

#print axioms at_multiple
#print axioms enough
#print axioms uniform
end GoldbachZfcReduction.ConductorAnchor
