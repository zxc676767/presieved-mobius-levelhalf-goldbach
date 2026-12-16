import BVAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.BVSmall
noncomputable section
open Filter Finset DirichletCharacter ArithmeticFunction
open BVCharacter BVConductor UniformTransfer
open scoped Classical

/-- Only a one-endpoint estimate for a single primitive character.
    This includes the principal character of conductor one. -/
def SiegelWalfisz : Prop :=
  ∀ b c : ℝ, 0 < b → 0 < c → ∃ H : ℝ, 0 ≤ H ∧
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (Real.log t)^c →
      ∀ χ : DirichletCharacter ℂ r, IsPrimitive χ → ‖err χ t‖ ≤ H*scale t b

theorem early {r X t : ℕ} (χ : DirichletCharacter ℂ r)
    (hl : 1 ≤ Real.log X) (ht : t ≤ Nat.sqrt X) : ‖err χ t‖ ≤ minorCost X := by
  have h : ‖twist χ t‖ ≤ (t:ℝ)*Real.log X := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _n ∈ Icc 1 t, Real.log X)
    · refine sum_le_sum fun n hn => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
        (ProperMass.log_bound (mem_Icc.mp hn).1
          ((mem_Icc.mp hn).2.trans (ht.trans (Nat.sqrt_le_self X))))
    · simp
  have hd : ‖(if χ = 1 then (t:ℂ) else 0)‖ ≤ (t:ℝ) := by split <;> simp
  apply (norm_sub_le _ _).trans
  apply (add_le_add h hd).trans
  rw [minorCost]
  have hc : (t:ℝ) ≤ Nat.sqrt X := by exact_mod_cast ht
  calc
    _ = (t:ℝ)*(Real.log X+1) := by ring
    _ ≤ (Nat.sqrt X:ℝ)*(16*(Real.log X)^2) :=
      mul_le_mul hc (by nlinarith) (by linarith) (by positivity)
    _ = _ := by ring

theorem late {X t : ℕ} {b c : ℝ} (hl : 4 ≤ Real.log X) (hx : 1 ≤ X)
    (ht : Nat.sqrt X < t) (hu : t ≤ X) (hb : 0 < b) (hc : 0 < c) :
    (Real.log X)^c ≤ (Real.log t)^(2*c) ∧ scale t b ≤ (2:ℝ)^b * scale X b := by
  have he := Real.log_le_log (show (0:ℝ) < X by exact_mod_cast hx)
    (show (X:ℝ) ≤ (t:ℝ)^2 by rw [sq]; exact_mod_cast (Nat.sqrt_lt.mp ht).le)
  rw [Real.log_pow,Nat.cast_ofNat] at he
  have hp : 0 < Real.log t := by linarith
  have hX : 0 < Real.log X := by linarith
  constructor
  · rw [Real.rpow_mul hp.le,Real.rpow_two]
    exact Real.rpow_le_rpow hX.le (by nlinarith) hc.le
  · have hw := Real.rpow_le_rpow hX.le he hb.le
    rw [Real.mul_rpow (by norm_num) hp.le] at hw
    rw [scale,scale,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (X:ℝ)*((2:ℝ)^b*(Real.log t)^b) :=
        mul_le_mul (by exact_mod_cast hu) hw (by positivity) (by positivity)
      _ = _ := by ring

theorem maximal (sw : SiegelWalfisz) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r:ℝ) ≤ (Real.log X)^c → weight X r ≤ H * scale X b := by
  obtain ⟨H,hH,h⟩ := sw b (2*c) hb (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := 1+H*(2:ℝ)^b
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [absorb b,eventually_ge_atTop (N*N),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4:ℝ))] with X hx hnx hl
  change 4 ≤ Real.log X at hl
  intro r hr hr'
  have hp : 0 ≤ scale X b := by
    have h1 : 0 < Real.log X := by linarith
    unfold scale; positivity
  have ha : ∀ χ ∈ primitive r, peak X χ ≤ C * scale X b := by
    intro χ hχ
    apply sup'_le
    intro t ht
    have hu := Nat.le_of_lt_succ (mem_range.mp ht)
    by_cases hs : t ≤ Nat.sqrt X
    · apply ((early χ hx.2.1 hs).trans hx.2.2).trans
      exact le_mul_of_one_le_left hp (by unfold C; exact le_add_of_nonneg_right (by positivity))
    have htx := lt_of_not_ge hs
    have hn : N ≤ t := by
      by_contra! he
      exact not_le_of_gt (Nat.sqrt_lt.mp htx)
        ((Nat.mul_le_mul he.le he.le).trans hnx)
    obtain ⟨h1,h2⟩ := late hl (by have := hx.1; omega) htx hu hb hc
    apply (hN t hn r hr (hr'.trans h1) χ (mem_filter.mp hχ).2).trans
    refine (mul_le_mul_of_nonneg_left h2 hH).trans ?_
    unfold C
    linarith
  rw [weight,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hr)]
  apply (sum_le_card_nsmul _ _ _ ha).trans
  rw [nsmul_eq_mul,mul_comm (C*scale X b)]
  have hn : (primitive r).card ≤ r.totient := by
    rw [← size hr,← card_univ]
    exact card_le_card (subset_univ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold C; positivity)

end

#print axioms early
#print axioms late
#print axioms maximal
end GoldbachZfcReduction.BVSmall
