import WeightedMoment

/- A single real window, with floor operations only at the actual sum limits. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.QuarterRange
noncomputable section
open Filter SquareScales UniformTransfer

def start (X : ℕ) := ⌊root X (1/12)⌋₊+1

theorem nonempty {A : ℝ} (X : ℕ) (hx : 1 ≤ Real.log X)
    (hm : (Real.log X)^(4*A+30) ≤ root X (1/6)/2) (hp : (0:ℝ) < X) :
    root X (1/3) ≤ cap X A := by
  have hpos : 0 < Real.log X := by linarith
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hpos _),Real.sqrt_eq_rpow]
  have hu : (Real.log X)^(4*A+30) ≤ root X (1/6) := by
    linarith [Real.rpow_pos_of_pos hp (1/6 : ℝ),show 0 ≤ root X (1/6) from Real.rpow_nonneg hp.le _]
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ root X (1/3) from Real.rpow_nonneg hp.le _)).trans
  unfold root
  rw [← Real.rpow_add hp,show (1:ℝ)/3+1/6=1/2 by norm_num]

theorem small_start {X : ℕ} {A y : ℝ} (hx : 1 ≤ X) (ha : 0 < A)
    (hl : 1 ≤ Real.log X) (h : (Real.log X)^(A+1) ≤ root X (1/12)/2)
    (hy : root X (1/4) ≤ y) :
    start X ≤ ⌊y⌋₊ ∧ (start X:ℝ)^2 * (Real.log X)^(A+1) ≤ 4*(⌊y⌋₊:ℝ) := by
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hc := Real.one_le_rpow hl (by linarith : 0 ≤ A+1)
  have h2 : 2 ≤ root X (1/12) := by linarith
  have htk : (start X:ℝ) ≤ 2*root X (1/12) := by
    rw [start,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ root X (1/12) by linarith)]
  have h3 : root X (1/12)^3 = root X (1/4) := by
    unfold root
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hst : start X ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    apply htk.trans
    apply le_trans _ hy
    rw [← h3,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ root X (1/12)^2 by nlinarith)
        (show 0 ≤ root X (1/12) by linarith)]
  have h1 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (show 1 ≤ start X from Nat.succ_pos _).trans hst
  refine ⟨hst,?_⟩
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) htk 2) h
    (by linarith) (sq_nonneg _)).trans
  linarith only [h3,hy,Nat.lt_floor_add_one y,h1]

theorem range {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, 9 ≤ X ∧ 1 ≤ Real.log X ∧ minorCost X ≤ scale X A ∧
      root X (1/4) ≤ root X (1/3) ∧ root X (1/3) ≤ cap X A ∧
      ∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
      start X ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ ≤ Nat.sqrt X ∧
      (start X:ℝ)^2*(Real.log X)^(A+1) ≤ 4*(⌊y⌋₊:ℝ) := by
  filter_upwards [absorb A,ranges ha,margin (A+1) (1/12) (by norm_num),
    margin (4*A+30) (1/6) (by norm_num)] with X hx hr h1 h2
  obtain ⟨h9,hl,hc⟩ := hx
  have hp : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have hv := nonempty X hl h2 hp
  have hu := (hr.2.2.2 (cap X A) hv le_rfl).2.2.2.2
  have hq : root X (1/4) ≤ root X (1/3) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤X)) (by norm_num)
  refine ⟨h9,hl,hc,hq,hv,?_⟩
  intro y hlo hhi
  obtain ⟨hs,ht⟩ := small_start (by omega : 1≤X) ha hl h1 hlo
  exact ⟨hs,(Nat.floor_mono hhi).trans hu,ht⟩

end

#print axioms nonempty
#print axioms small_start
#print axioms range
end GoldbachZfcReduction.QuarterRange
