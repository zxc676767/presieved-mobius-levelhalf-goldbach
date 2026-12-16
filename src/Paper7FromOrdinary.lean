import BiasRange

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7FromOrdinary
noncomputable section
open Filter Finset SquareScales UniformTransfer SquareWindow SquareTransfer
open Paper7Theorem12 OrdinaryRange SquareFactors

/-- The conductor biases are retained. Only the ordinary Moebius prefix is assumed. -/
theorem window (hd : Decay) : Window 22 := by
  intro A ha
  have he : 0 < BiasRange.exponent A := by unfold BiasRange.exponent; linarith
  obtain ⟨C,hc,hC⟩ := OrdinaryUniform.uniform hd he
  have hk := VaughanMoment.positive
  refine ⟨10+2*(18*VaughanMoment.C+1)+12*C,by positivity,?_⟩
  filter_upwards [hC,ranges ha,ConductorTail.uniform (by linarith : 0 < 2*A+6),
    inclusion (by linarith : 0 < 3*A+14) (by norm_num : (8:ℝ) ≤ 16),
    ranges (by linarith : 0 < 3*A+14)] with X hm hx hv hi hz'
  obtain ⟨hl,hmn,hz,_⟩ := hx
  have hL : 0 < Real.log X := by linarith
  let R := ConductorTail.cutoff X (2*A+6)
  have hR : 1 ≤ R := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hl (by linarith))
  intro y hlo hhi
  have hy : 0 ≤ y := le_trans (by unfold root; positivity) hlo
  have hq := upper_cut (u:=8) (A:=A) hl hy (by unfold top; rw [show 4*A+14+8=4*A+22 by ring]; exact hhi)
  obtain ⟨h1,h2⟩ := lower_cut hz'.2.2.1 (hi.1.trans hlo)
  have h3 := BiasRange.product (A:=A) hl
  have h4 : Z X A * R ≤ ⌊y⌋₊ := h3.trans h1
  have h5 : Z X A ≤ ⌊y⌋₊ := (Nat.le_mul_of_pos_right _ hR).trans h4
  have h6 := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h6
  have h7 : (Z X A)^2*⌊y⌋₊ ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by exact_mod_cast h6)
  have h8 := ((Nat.le_mul_of_pos_left _ (pow_pos hz 2)).trans h7).trans (Nat.sqrt_le_self X)
  have h9 : root X (1/12) ≤ ((⌊y⌋₊ / (Z X A * R):ℕ):ℝ) :=
    h2.trans (by exact_mod_cast Nat.div_le_div_left (a:=⌊y⌋₊) h3 (Nat.mul_pos hz hR))
  have hb := BiasRange.bound hl (show (R:ℝ) ≤ (Real.log X)^(2*A+6+8) from
    Nat.floor_le (by positivity)) h4 h8 hc h9 hm
  apply BiasError.estimate hz h5 h8 hl rfl h7 hmn hc hb hR
  refine le_trans ?_ (hv _ hq)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    fun q _ _ => ConductorBias.excess_pos X R q

theorem original (hw : Window 22) : Paper7Square.PartTwo := by
  intro A ha
  obtain ⟨C,hc,h⟩ := hw A ha
  refine ⟨C,hc,?_⟩
  filter_upwards [h,inclusion ha (by norm_num : (8:ℝ) ≤ 16)] with X hh hi
  intro _ y hl hu
  refine hh y (hi.2.1.trans hl) ?_
  have he := hu.trans hi.2.2.2
  unfold top at he
  rwa [show 4*A+14+8=4*A+22 by ring] at he

theorem theorem12 (hd : Decay) : Statement ∧ Window 22 := by
  have hw := window hd
  exact ⟨⟨fun _ _ => radical_formula,fun _ _ => two_prime_factors,
    fun _ _ _ => one_prime_factor,original hw⟩,hw⟩

end

#print axioms window
#print axioms original
#print axioms theorem12
end GoldbachZfcReduction.Paper7FromOrdinary
