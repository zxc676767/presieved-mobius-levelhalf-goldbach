import RoughShort
import RoughLevels

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughRow
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower PowerWindow
open SquareScales QuarterRange RoughRange UniformTransfer RoughLevels
open Paper7Series RoughShort

theorem transfer {X Y N : ℕ} {A : ℝ} (ha : 0 < A) (hg : Good X Y) (hn : Y ≤ N) :
    scale N A ≤ (4:ℝ)^A * (N:ℝ)/(log X)^A := by
  have hz : 0 < log X := by linarith [hg.big]
  have hv := hg.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [hg.low]))
    (by exact_mod_cast hn : (Y:ℝ) ≤ N))
  have hp : 0 < log N := by linarith
  have hh := rpow_le_rpow hz.le (show log X ≤ 4*log N by linarith) ha.le
  rw [mul_rpow (by norm_num) hp.le] at hh
  rw [scale,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)).trans (le_of_eq (by ring))

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ p ∈ active X Y, ∀ N : ℕ, Y ≤ N → N ≤ stop X p →
      ∀ D : ℕ, start X ≤ D → D ≤ limit N A →
      |partialRow X Y p N D - ((N:ℝ)-Y)*singular X| ≤ B*N/(log X)^A := by
  obtain ⟨K,hk,hK⟩ := RoughRange.effective ha
  obtain ⟨C,hc,hC⟩ := RoughRange.means ha
  obtain ⟨T,hT⟩ := eventually_atTop.mp hK
  refine ⟨K*(4:ℝ)^A+C,by positivity,?_⟩
  filter_upwards [window,available ha,hC,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (T:ℝ))] with X hw ht hc' hx
  intro he ε h0 h1 Y p hp N hn hu D hd hd'
  have hg : Good X Y := (hw ε h0 h1).1
  have htn : T ≤ N := le_trans (by exact_mod_cast (show (T:ℝ) ≤ log X from hx).trans hg.above : T ≤ Y) hn
  obtain ⟨_,h1',h2',h3'⟩ := ht ε h0 h1 p hp N hn hu
  have hN : N ≤ X := hu.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hD := hd'.trans h2'
  have hf := hT N htn D ((Nat.cast_le.mpr hd').trans h3')
  have hm := hc' he D hd (hD.trans hN)
  have hv := hg.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [hg.low]))
    (by exact_mod_cast hn : (Y:ℝ) ≤ N))
  have hl : 1 ≤ log N := by linarith [hg.big]
  have hb := bounds hp
  have hr := RoughShort.normalized he hb.2.1 hn ((Nat.mul_le_mul_left p hu).trans hb.2.2.2.1)
    (hd'.trans_lt h1') hD hl hf (show |baseline X D - singular X| ≤ C/(log X)^A from hm)
  exact hr.trans ((add_le_add (mul_le_mul_of_nonneg_left (transfer ha hg hn) hk) le_rfl).trans (le_of_eq (by ring)))

end

#print axioms transfer
#print axioms uniform
end GoldbachZfcReduction.RoughRow
