import RoughRow
import RoughTail
import RoughLength

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughTotal
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower
open QuarterRange UniformTransfer RoughLevels RoughTail
open Paper7Series RoughShort PowerPenalty
open ArithmeticFunction (vonMangoldt)

def discrepancy (X Y p N D : ℕ) :=
    partialRow X Y p N D - ((N:ℝ)-Y)*singular X

def big (X Y : ℕ) (D : ℕ → ℕ) :=
    ∑ p ∈ active X Y, region X Y p (stop X p) (D p)

def admissible (X Y : ℕ) (A : ℝ) (D : ℕ → ℕ) :=
    ∀ p ∈ active X Y, start X ≤ D p ∧ D p ≤ limit (stop X p) A

theorem sum_error {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ N D : ℕ → ℕ,
        (∀ p ∈ active X Y, Y ≤ N p ∧ N p ≤ stop X p ∧ start X ≤ D p ∧ D p ≤ limit (N p) A) →
        (∑ p ∈ active X Y, |discrepancy X Y p (N p) (D p)|) ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := RoughRow.uniform ha
  refine ⟨56*B,by positivity,?_⟩
  filter_upwards [hB,PowerReciprocal.bounded,absorb A] with X h hw hx
  intro he ε h0 h1 Y N D hd
  have hl : 0 < log X := by linarith [hx.2.1]
  have hf := mul_le_mul_of_nonneg_left (RoughLength.total (hw ε h0 h1))
    (show 0 ≤ B/(log X)^A by positivity)
  apply le_trans _ (hf.trans (le_of_eq (by unfold scale; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hy,hu,hl',hd'⟩ := hd p hp
  apply (h he ε h0 h1 p hp (N p) hy hu (D p) hl' hd').trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hb) (by positivity)

theorem identity (X Y : ℕ) (D : ℕ → ℕ) :
    pairSum X Y - RoughLength.length X Y * singular X - big X Y D =
    ∑ p ∈ active X Y, discrepancy X Y p (stop X p) (D p) := by
  rw [pairSum,RoughLength.length,big,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hh : PowerLift.full X Y p =
      partialRow X Y p (stop X p) (D p) + region X Y p (stop X p) (D p) := by
    rw [PowerLift.full,partialRow,region,← sum_add_distrib]
    exact sum_congr rfl fun m hm => RoughTail.row hp hm (D p)
  rw [hh,discrepancy]
  ring

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ D : ℕ → ℕ, admissible X Y A D →
        |pairSum X Y - RoughLength.length X Y * singular X - big X Y D| ≤ K * scale X A := by
  obtain ⟨K,hk,hK⟩ := sum_error ha
  refine ⟨K,hk,?_⟩
  filter_upwards [hK] with X h
  intro he ε h0 h1 Y D hd
  rw [identity]
  apply (abs_sum_le_sum_abs _ _).trans
  exact h he ε h0 h1 (stop X) D fun p hp => ⟨(bounds hp).2.2.1.le,le_rfl,hd p hp⟩

theorem canonical {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      admissible X (cut X ε) A (fun p => limit (stop X p) A) := by
  filter_upwards [available ha] with X h
  intro ε h0 h1 p hp
  exact ⟨(h ε h0 h1 p hp _ (bounds hp).2.2.1.le le_rfl).1,le_rfl⟩

end

#print axioms sum_error
#print axioms identity
#print axioms uniform
#print axioms canonical
end GoldbachZfcReduction.RoughTotal
