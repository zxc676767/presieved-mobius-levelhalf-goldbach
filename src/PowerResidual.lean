import PowerExpectation
import PowerPenalty

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerResidual
noncomputable section
open Filter Finset Real Asymptotics Paper7Series Paper7PrimeRows CollarPower PowerLengths
open PowerExpectation PowerPenalty Paper7PowerCut PowerLift
open ArithmeticFunction (vonMangoldt)

def centered (X Y : ℕ) := ∑ p ∈ active X Y, ∑ m ∈ Ioc Y (stop X p),
    (vonMangoldt (X-p*m) - singular X * mult p)*vonMangoldt m

theorem exact_sum (X Y : ℕ) :
    centered X Y = pairSum X Y - singular X * model X Y := by
  rw [centered,pairSum,model,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [full,PowerExpectation.segment,← mul_assoc,mul_sum,show (X-2)/p = stop X p from rfl,← sum_sub_distrib]
  exact sum_congr rfl fun m _ => sub_mul _ _ _

def remainder (X : ℕ) (ε : ℝ) :=
    value X ε - coeff ε * singular X * X - centered X (cut X ε)

theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |remainder X ε| ≤ K * singular X * X / log X := by
  obtain ⟨K,hk,hK⟩ := model_bound
  refine ⟨448+K, by positivity,?_⟩
  filter_upwards [hK,PowerPenalty.comparison,PowerWindow.window] with X hm hp hw
  intro ε h0 h1
  have hl : 0 < log X := by linarith [(hw ε h0 h1).1.big]
  have hs := Paper7Series.positive X
  have hsn := zero_le_one.trans hs
  have ha := le_mul_of_one_le_left (show 0 ≤ 448*(X:ℝ)/log X by positivity) hs
  obtain ⟨t1,t2⟩ := abs_le.mp (hm ε h0 h1)
  have h2 := mul_le_mul_of_nonneg_left t1 hsn
  have h3 := mul_le_mul_of_nonneg_left t2 hsn
  obtain ⟨h4,h5⟩ := abs_le.mp (hp ε h0 h1)
  rw [remainder,exact_sum,abs_le]
  simp only [div_eq_mul_inv] at ha h2 h3 h4 h5 ⊢
  constructor <;> linarith only [ha,h2,h3,h4,h5]

theorem uniform_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → |remainder X ε| ≤ c * X := by
  obtain ⟨K,hk,hK⟩ := uniform
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hK,(Paper7Collar.small (A:=1) (by norm_num) hk).def hc,
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ)),
      ht.eventually (eventually_ge_atTop (1:ℝ))] with X h h1 h2 h3
  intro ε h0 he
  have hl : 1 ≤ log X := h3
  have hll : 1 ≤ log (log X) := h2
  have hs := zero_le_one.trans (Paper7Series.positive X)
  simp only [Real.norm_eq_abs,Nat.abs_cast] at h1
  apply (h ε h0 he).trans
  apply le_trans _ ((le_abs_self _).trans h1)
  have hb : 1 ≤ (4*1+30)*log (log X) := by linarith
  have hn : 0 ≤ K * singular X * X / log X := by positivity
  apply (le_mul_of_one_le_left hn hb).trans
  unfold Paper7Collar.majorant
  exact le_of_eq (by ring)

theorem negligible {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => remainder X ε) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [uniform_small hc] with X h
  simpa only [Real.norm_eq_abs,Nat.abs_cast] using h ε h0 h1

end

#print axioms exact_sum
#print axioms uniform
#print axioms uniform_small
#print axioms negligible
end GoldbachZfcReduction.PowerResidual
