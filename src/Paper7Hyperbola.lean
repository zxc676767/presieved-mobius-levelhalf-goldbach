import Paper7Long

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Hyperbola
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower PowerWindow
open SquareScales UniformTransfer RoughLevels RoughTotal Paper7Series PowerPenalty

theorem prime_powers {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      0 ≤ pairSum X Y - primeSum X Y ∧ pairSum X Y - primeSum X Y ≤ 448*scale X A := by
  filter_upwards [RoughThin.room ha,window,PowerReciprocal.bounded] with X h hw hb
  intro ε h0 h1 Y
  have hg := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hg.pos
  have hr : 1 ≤ root X (1/8) := one_le_rpow hx (by norm_num)
  rw [pairSum,primeSum,← sum_sub_distrib]
  refine ⟨sum_nonneg fun p hp => (PowerLift.powers hp).1,?_⟩
  have he := mul_le_mul_of_nonneg_left (RoughLength.total (hb ε h0 h1))
    (show 0 ≤ 8/(log X)^A by positivity)
  apply le_trans _ (he.trans (le_of_eq (by unfold scale; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have ht := (h ε h0 h1 p hp).1
  have hv := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl.le hr)
    (by positivity : 0 ≤ (log X)^A)).trans ht
  have hs : (Nat.sqrt (stop X p):ℝ) ≤ √(stop X p:ℝ) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (stop X p)))
  apply (PowerLift.powers hp).2.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change 8*(Nat.sqrt (stop X p):ℝ)*log X*(log X)^A ≤ _
  have hh := mul_le_mul hs hv (by positivity) (by positivity)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh
  linarith only [hh]

theorem lift {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |value X ε - pairSum X (cut X ε)| ≤ 448*scale X A := by
  filter_upwards [CollarPower.approximation A,prime_powers ha,window] with X h hp hw
  intro ε h0 h1
  have hl : 0 < log X := by linarith [(hw ε h0 h1).1.big]
  have hL : total X ε ≤ primeSum X (cut X ε) :=
    sum_le_sum (fun p _ => PowerLift.lower X (cut X ε) p)
  have hU : primeSum X (cut X ε) ≤ value X ε := PowerLift.upper X _
  obtain ⟨h2,h3⟩ := hp ε h0 h1
  rw [abs_le]
  constructor <;> linarith only [h2,h3,hU,hL,(h ε h0 h1).2,show 0 ≤ scale X A by unfold scale; positivity]

theorem expansion {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ D : ℕ → ℕ, admissible X Y A D →
        |value X ε - RoughLength.length X Y * singular X - RoughPrimeSum.pure X Y D| ≤
          K * scale X A := by
  obtain ⟨B,hb,hB⟩ := Paper7Long.uniform ha
  refine ⟨448+B,by positivity,?_⟩
  filter_upwards [hB,lift ha] with X h hr
  intro he ε h0 h1 Y D hd
  obtain ⟨h2,h3⟩ := abs_le.mp (h he ε h0 h1 D hd)
  have hh : |value X ε - pairSum X Y| ≤ 448*scale X A := hr ε h0 h1
  obtain ⟨h4,h5⟩ := abs_le.mp hh
  rw [abs_le]
  constructor <;> linarith only [h2,h3,h4,h5]

theorem stability {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ D E : ℕ → ℕ, admissible X Y A D → admissible X Y A E →
        |RoughPrimeSum.pure X Y D - RoughPrimeSum.pure X Y E| ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := expansion ha
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hB] with X h
  intro he ε h0 h1 Y D E hd he'
  obtain ⟨h2,h3⟩ := abs_le.mp (h he ε h0 h1 D hd)
  obtain ⟨h4,h5⟩ := abs_le.mp (h he ε h0 h1 E he')
  rw [abs_le]
  constructor <;> linarith only [h2,h3,h4,h5]

end

#print axioms prime_powers
#print axioms lift
#print axioms expansion
#print axioms stability
end GoldbachZfcReduction.Paper7Hyperbola
