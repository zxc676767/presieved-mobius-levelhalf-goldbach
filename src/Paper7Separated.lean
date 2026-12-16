import PointSparse

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Separated
noncomputable section
open Filter Finset Real UniformTransfer DualPairs ShiftFibres PointShift PointCommon
open CollarPower (value cut)
open PointSparse QuarterRange RoughTail Paper7Point
open Paper7PowerMain (cubicLaw)
open scoped Classical

def live (T : ℕ) (ε : ℝ) (z : Pair) := cut T ε < rank z ∧ start T < T-index z
def pairs (T : ℕ) (ε : ℝ) :=
    (clean T).filter fun e => live T ε e.1 ∧ live T ε e.2

def entry (T : ℕ) (z : Pair) :=
    log z.2 * (∑ d ∈ (T-index z).divisors with start T < d, Paper7Cut.weight d)
def correlation (T : ℕ) (ε : ℝ) :=
    ∑ e ∈ pairs T ε, entry T e.1 * entry T e.2

def condition (ε : ℝ) := ∀ c : ℝ, 0 < c →
    ∀ᶠ X : ℕ in evens, correlation X ε ≤ c*(X:ℝ)^2

theorem active {T : ℕ} {ε : ℝ} {z : Pair} (h : live T ε z) :
    term T ε z = entry T z := by rw [term,if_pos h.1]; rfl

theorem inactive {T : ℕ} {ε : ℝ} {z : Pair} (h : ¬ live T ε z) :
    term T ε z = 0 := by
  unfold term
  split
  · rename_i hh
    have hu : T-index z ≤ start T := le_of_not_gt fun he => h ⟨hh,he⟩
    rw [ShiftWave.atom,RoughTail.zero hu,mul_zero]
  rfl

theorem identify (T : ℕ) (ε : ℝ) : correlation T ε = corr ε T := by
  have he : ∀ e ∈ pairs T ε, entry T e.1 * entry T e.2 = weight T ε e := by
    intro e he
    obtain ⟨_,h1,h2⟩ := mem_filter.mp he
    rw [weight,active h1,active h2]
  rw [correlation,sum_congr rfl he,corr]
  refine sum_subset (filter_subset _ _) fun e he h => ?_
  have hh : ¬ (live T ε e.1 ∧ live T ε e.2) := fun hv => h (mem_filter.mpr ⟨he,hv⟩)
  rw [weight]
  by_cases ha : live T ε e.1
  · rw [inactive (show ¬ live T ε e.2 from fun hb => hh ⟨ha,hb⟩),mul_zero]
  rw [inactive ha,zero_mul]

theorem restrictions {T : ℕ} {ε : ℝ} {e : Edge} (h : e ∈ pairs T ε) :
    let a := index e.1
    let b := index e.2
    (a + PointGraph.width T 1 < b ∨ b + PointGraph.width T 1 < a) ∧
    b.Coprime a ∧ ¬ e.1.1 ∣ T ∧ ¬ e.1.2 ∣ T ∧ ¬ e.2.1 ∣ T ∧ ¬ e.2.2 ∣ T ∧
    ∀ d ∈ Ioc (limit T) T,
      ¬ ((d ∣ a ∨ d ∣ T-a) ∧ (d ∣ b ∨ d ∣ T-b)) := by
  obtain ⟨he,ha,hb⟩ := mem_filter.mp h
  obtain ⟨he,hc⟩ := mem_sdiff.mp he
  obtain ⟨hg,hg'⟩ := mem_filter.mp he
  obtain ⟨hu,hv⟩ := mem_product.mp hg
  have hf : ¬ close (PointGraph.width T 1) e.1 e.2 :=
    fun h => hg' (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨h1,h2⟩ := not_or.mp hf
  have h3 : ¬ (e.1.1 ∣ T ∨ e.1.2 ∣ T) := fun hh =>
    hc (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
      (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hh⟩,hv⟩)))))
  have h4 : ¬ (e.2.1 ∣ T ∨ e.2.2 ∣ T) := fun hh =>
    hc (mem_union.mpr (Or.inr (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hv,hh⟩⟩)))
  dsimp only
  refine ⟨by omega,not_not.mp h2,(not_or.mp h3).1,(not_or.mp h3).2,
    (not_or.mp h4).1,(not_or.mp h4).2,?_⟩
  rintro d hd ⟨hd1,hd2⟩
  have hu' : index e.1 < T := by have := ha.2; omega
  have hv' : index e.2 < T := by have := hb.2; omega
  exact hc (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_biUnion.mpr
    ⟨d,hd,mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu'⟩,hd1⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hv'⟩,hd2⟩⟩⟩)))))

theorem approximation :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ,
      |(model ε X)^2 - correlation X ε| ≤ 384*(X:ℝ)^2/log X := by
  filter_upwards [PointGraph.small 1,PointSparse.remove] with X h h'
  intro ε
  have hv := (PointGraph.difference X (PointGraph.width X 1) ε).trans (h ε)
  rw [rpow_one] at hv
  rw [identify]
  apply (abs_sub_le _ (far ε X) _).trans
  exact (add_le_add hv (h' ε)).trans (le_of_eq (by ring))

theorem test (ε : ℝ) : Paper7Point.upper ε ↔ condition ε := by
  have h (c : ℝ) (hc : 0 < c) :
      ∀ᶠ X : ℕ in evens, |far ε X - correlation X ε| ≤ c/2*(X:ℝ)^2 := by
    apply Eventually.filter_mono (show evens ≤ (atTop : Filter ℕ) from inf_le_left)
    filter_upwards [PointSparse.remove,absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (256/c))] with X hv ht hh
    have hl : 0 < log X := by linarith [ht.2.1]
    have hu : 256/c ≤ log X := hh
    rw [identify]
    apply (hv ε).trans
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hu) (sq_nonneg (X:ℝ))]
  constructor
  · intro hf c hc
    filter_upwards [hf (c/2) (by positivity),h c hc] with X hv ht
    linarith only [hv,(abs_le.mp ht).1]
  intro hf c hc
  filter_upwards [hf (c/2) (by positivity),h c hc] with X hv ht
  linarith only [hv,(abs_le.mp ht).2]

theorem fixed {ε b : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    Paper7PowerCut.expansion value ε b ↔ b = Paper7PowerCut.coeff ε ∧ condition ε := by
  rw [Paper7Point.fixed h0 h1,test]

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ → condition ε := by
  simp only [Paper7Point.criterion hd,test]

end

#print axioms active
#print axioms inactive
#print axioms identify
#print axioms restrictions
#print axioms approximation
#print axioms test
#print axioms fixed
#print axioms criterion
end GoldbachZfcReduction.Paper7Separated
