import Paper7PartI
import BadModulus
import Paper7Collar
import Paper7Dual

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7PartICop
noncomputable section
open Filter Finset Real Paper7Cut WeightedPan Paper7Series UniformTransfer
open SquareScales LevelHalf BadModulus Paper7Dual DeletedPowers DeletedEndpoints CompositeExcess
open scoped Classical

def coprimeSignedSum (X Y : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 (dual X Y)).filter (fun e => Nat.Coprime e X), S2 X e (X - 2)

def coprimeMovingSum (X Y : ℕ) : ℝ :=
  ∑ e ∈ (Icc 1 (dual X Y)).filter (fun e => Nat.Coprime e X), S2 X e (X - e * (Y + 1))

def oneSidedCoprimeCancel (A δ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, Even X → -(1 - δ) * singular X * X ≤ coprimeSignedSum X ⌊cap X A⌋₊

def oneSidedMovingCoprimeCancel (A δ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, Even X → -(1 - δ) * singular X * X ≤ coprimeMovingSum X ⌊cap X A⌋₊

theorem noncoprime_static_bound {X : ℕ} (hx : 1 ≤ X) (Y : ℕ) :
    |signedSum X Y - coprimeSignedSum X Y| ≤ (dual X Y : ℝ) * (log X) ^ 2 := by
  have hsub : (Icc 1 (dual X Y)).filter (fun e => Nat.Coprime e X) ⊆ Icc 1 (dual X Y) :=
    filter_subset _ _
  have hdiff : signedSum X Y - coprimeSignedSum X Y =
      ∑ e ∈ (Icc 1 (dual X Y)).filter (fun e => ¬ Nat.Coprime e X), S2 X e (X - 2) := by
    unfold signedSum coprimeSignedSum
    rw [← sum_sdiff_eq_sub hsub]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [mem_sdiff, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  rw [hdiff]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => (log X) ^ 2) fun e he =>
    BadModulus.nonunit_layer hx (Nat.sub_le X 2) (mem_filter.mp he).2).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card (filter_subset _ _)).trans (by simp)) (sq_nonneg _)

theorem noncoprime_moving_bound {X : ℕ} (hx : 1 ≤ X) (Y : ℕ) :
    |(∑ e ∈ Icc 1 (dual X Y), S2 X e (X - e * (Y + 1))) - coprimeMovingSum X Y| ≤
      (dual X Y : ℝ) * (log X) ^ 2 := by
  have hsub : (Icc 1 (dual X Y)).filter (fun e => Nat.Coprime e X) ⊆ Icc 1 (dual X Y) :=
    filter_subset _ _
  have hdiff : (∑ e ∈ Icc 1 (dual X Y), S2 X e (X - e * (Y + 1))) - coprimeMovingSum X Y =
      ∑ e ∈ (Icc 1 (dual X Y)).filter (fun e => ¬ Nat.Coprime e X),
        S2 X e (X - e * (Y + 1)) := by
    unfold coprimeMovingSum
    rw [← sum_sdiff_eq_sub hsub]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [mem_sdiff, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  rw [hdiff]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => (log X) ^ 2) fun e he =>
    BadModulus.nonunit_layer hx (Nat.sub_le X _) (mem_filter.mp he).2).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card (filter_subset _ _)).trans (by simp)) (sq_nonneg _)

theorem dual_log_sq_le_scale {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, (dual X ⌊cap X A⌋₊ : ℝ) * (log X) ^ 2 ≤ scale X A := by
  filter_upwards [absorb A, Paper7Dual.order ha,
    margin (4 * A + 30 + 2 + A) (1 / 2) (by norm_num)] with X hx he hm
  have hp : 0 < log X := by linarith [hx.2.1]
  apply (mul_le_mul_of_nonneg_right he.2 (sq_nonneg (log X))).trans
  rw [scale, le_div_iff₀ (by positivity), Paper7Dual.size]
  rw [root, ← Real.sqrt_eq_rpow, Real.rpow_add hp, Real.rpow_add hp, Real.rpow_two] at hm
  nlinarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg X),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]

theorem coprime_static_deviation {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |R X - (X * singular X + coprimeSignedSum X ⌊cap X A⌋₊)| ≤ K * scale X A := by
  obtain ⟨C, hc, hC⟩ := SiegelEnd.static ha
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hC, absorb A, dual_log_sq_le_scale ha] with X hst hx hdl he
  have hx1 : 1 ≤ X := by linarith [hx.1]
  have hnc := (noncoprime_static_bound hx1 ⌊cap X A⌋₊).trans hdl
  have hid : R X - (X * singular X + coprimeSignedSum X ⌊cap X A⌋₊) =
      (R X - (X * singular X + signedSum X ⌊cap X A⌋₊)) +
        (signedSum X ⌊cap X A⌋₊ - coprimeSignedSum X ⌊cap X A⌋₊) := by ring
  rw [hid, add_mul, one_mul]
  exact (abs_add_le _ _).trans (add_le_add (hst he) hnc)

theorem coprime_moving_deviation {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |R X - (X * singular X + coprimeMovingSum X ⌊cap X A⌋₊)| ≤ K * scale X A := by
  obtain ⟨C, hc, hC⟩ := SiegelEnd.static ha
  obtain ⟨B, hb, hB⟩ := Paper7Moving.original ha
  refine ⟨C + B + 1, by positivity, ?_⟩
  filter_upwards [hC, hB, absorb A, dual_log_sq_le_scale ha,
    QuarterRange.range ha] with X hst hmov hx hdl hq he
  have hx1 : 1 ≤ X := by linarith [hx.1]
  have hcap_lo : (X : ℝ) ^ (1 / 4 : ℝ) ≤ cap X A :=
    hq.2.2.2.1.trans hq.2.2.2.2.1
  have hm := hmov he (cap X A) hcap_lo le_rfl
  change |∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊),
    (S2 X e (X - 2) - S2 X e (X - e * (⌊cap X A⌋₊ + 1)))| ≤ B * scale X A at hm
  rw [sum_sub_distrib] at hm
  have hnc := (noncoprime_moving_bound hx1 ⌊cap X A⌋₊).trans hdl
  have hid : R X - (X * singular X + coprimeMovingSum X ⌊cap X A⌋₊) =
      (R X - (X * singular X + signedSum X ⌊cap X A⌋₊)) +
      ((∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - 2)) -
        (∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1)))) +
      ((∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1))) -
        coprimeMovingSum X ⌊cap X A⌋₊) := by
    unfold signedSum
    ring
  rw [hid]
  calc |((R X - (X * singular X + signedSum X ⌊cap X A⌋₊)) +
          ((∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - 2)) -
            (∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1))))) +
          ((∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1))) -
            coprimeMovingSum X ⌊cap X A⌋₊)|
      ≤ |R X - (X * singular X + signedSum X ⌊cap X A⌋₊)| +
          |(∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - 2)) -
            (∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1)))| +
          |(∑ e ∈ Icc 1 (dual X ⌊cap X A⌋₊), S2 X e (X - e * (⌊cap X A⌋₊ + 1))) -
            coprimeMovingSum X ⌊cap X A⌋₊| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ C * scale X A + B * scale X A + scale X A :=
        add_le_add (add_le_add (hst he) hm) hnc
    _ = (C + B + 1) * scale X A := by ring

theorem endpoint_of_oneSidedCoprime {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hs : oneSidedCoprimeCancel A δ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, Even X → (δ - ε) * singular X * X ≤ R X) ∧
    (∀ᶠ X : ℕ in atTop, Even X → 0 < R X ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X) := by
  obtain ⟨K, _, hK⟩ := coprime_static_deviation ha
  have hlo : ∀ᶠ X : ℕ in atTop, Even X → δ * X * singular X - K * scale X A ≤ R X := by
    filter_upwards [hK, hs] with X he hv hx
    linarith only [(abs_le.mp (he hx)).1, hv hx]
  constructor
  · intro ε hε
    filter_upwards [hlo, Paper7Normalized.margin hε ha K] with X h h' he
    linarith only [h he, h']
  filter_upwards [hlo, Paper7Normalized.margin hd ha (K + 1), absorb A] with X h h' hX he
  have hm := hX.2.2
  unfold minorCost at hm
  have hp : 4 * (Nat.sqrt X : ℝ) * (log X) ^ 2 < R X := by
    linarith only [h he, h', hm, show 0 ≤ (Nat.sqrt X : ℝ) * (log X) ^ 2 by positivity]
  exact ⟨lt_of_le_of_lt (by positivity) hp, LevelHalf.primes_of_margin X hp⟩

theorem endpoint_of_oneSidedMovingCoprime {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hs : oneSidedMovingCoprimeCancel A δ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, Even X → (δ - ε) * singular X * X ≤ R X) ∧
    (∀ᶠ X : ℕ in atTop, Even X → 0 < R X ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X) := by
  obtain ⟨K, _, hK⟩ := coprime_moving_deviation ha
  have hlo : ∀ᶠ X : ℕ in atTop, Even X → δ * X * singular X - K * scale X A ≤ R X := by
    filter_upwards [hK, hs] with X he hv hx
    linarith only [(abs_le.mp (he hx)).1, hv hx]
  constructor
  · intro ε hε
    filter_upwards [hlo, Paper7Normalized.margin hε ha K] with X h h' he
    linarith only [h he, h']
  filter_upwards [hlo, Paper7Normalized.margin hd ha (K + 1), absorb A] with X h h' hX he
  have hm := hX.2.2
  unfold minorCost at hm
  have hp : 4 * (Nat.sqrt X : ℝ) * (log X) ^ 2 < R X := by
    linarith only [h he, h', hm, show 0 ≤ (Nat.sqrt X : ℝ) * (log X) ^ 2 by positivity]
  exact ⟨lt_of_le_of_lt (by positivity) hp, LevelHalf.primes_of_margin X hp⟩

/-- Complete unconditional assembly of Paper 7, Theorem 1.3(i) across `[X^(1/3), cap X A]`. -/
theorem theorem13i_unconditional {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ y : ℝ, root X (1 / 3) ≤ y → y ≤ cap X A →
        |smallSum X ⌊y⌋₊ (gzero X) - X * singular X| ≤ K * scale X A ∧
        deltaHigh X ⌊y⌋₊ (dual X ⌊y⌋₊) ≤ 8 * log 2 * (Nat.sqrt X : ℝ) * log X ∧
        |comp X - (X * singular X + high X ⌊y⌋₊)| ≤ K * scale X A := by
  obtain ⟨B₁, hb₁, h₁⟩ := SiegelEnd.four .deleted A ha
  obtain ⟨B₂, hb₂, h₂⟩ := SiegelEnd.four .composite A ha
  refine ⟨B₁ + B₂ + 1, by positivity, ?_⟩
  filter_upwards [h₁, h₂, Paper7Moving.contains ha, QuarterRange.range ha,
    absorb A] with X hd hc hcont hq hx he y hlo hhi
  have hx1 : 1 ≤ X := by linarith [hx.1]
  have h14 : root X (1 / 4) ≤ y := hq.2.2.2.1.trans hlo
  have hroof : y ≤ Paper7Moving.roof X A := hhi.trans hcont
  have hy1 : 1 ≤ ⌊y⌋₊ := by
    have h1 : (1 : ℝ) ≤ root X (1 / 4) :=
      Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
    exact Nat.le_floor (by simpa using h1.trans h14)
  have hs_nn : 0 ≤ scale X A := by unfold scale; have := hx.2.1; positivity
  have hd' := hd he y h14 hroof
  have hc' := hc he y h14 hroof
  change |smallSum X ⌊y⌋₊ (gzero X) - X * singular X| ≤ B₁ * scale X A at hd'
  change |(comp X - high X ⌊y⌋₊) - X * singular X| ≤ B₂ * scale X A at hc'
  rw [show (comp X - high X ⌊y⌋₊) - X * singular X =
    comp X - (X * singular X + high X ⌊y⌋₊) by ring] at hc'
  refine ⟨hd'.trans (mul_le_mul_of_nonneg_right (by linarith) hs_nn),
    gzero_blind_high X ⌊y⌋₊ (dual X ⌊y⌋₊) hx1 hy1,
    hc'.trans (mul_le_mul_of_nonneg_right (by linarith) hs_nn)⟩

end

#print axioms noncoprime_static_bound
#print axioms noncoprime_moving_bound
#print axioms dual_log_sq_le_scale
#print axioms coprime_static_deviation
#print axioms coprime_moving_deviation
#print axioms endpoint_of_oneSidedCoprime
#print axioms endpoint_of_oneSidedMovingCoprime
#print axioms theorem13i_unconditional
end GoldbachZfcReduction.Paper7PartICop
