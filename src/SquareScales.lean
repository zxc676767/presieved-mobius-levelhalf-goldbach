import SquareTransfer

/- Paper 7 uses a real y, whereas the actual sums use floor y. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareScales
noncomputable section
open Filter UniformTransfer

def root (X : ℕ) (u : ℝ) := (X:ℝ)^u
def Z (X : ℕ) (A : ℝ) := ⌊(Real.log X)^(A+4)⌋₊
def cap (X : ℕ) (A : ℝ) := max (2:ℝ) (Real.sqrt X/(Real.log X)^(4*A+30))
def level (X : ℕ) (A : ℝ) := ⌊Real.sqrt X/(Real.log X)^(2*A+22)⌋₊

theorem margin (c u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, (Real.log X)^c ≤ root X u/2 := by
  have he := ((isLittleO_log_rpow_rpow_atTop c hu).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [he] with X h
  change ‖(Real.log X)^c‖ ≤ 1/2 * ‖(X:ℝ)^u‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) u)] at h
  unfold root
  linarith only [h,le_abs_self ((Real.log X)^c)]

theorem lower {X : ℕ} {A y : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z X A)
    (hm : (Real.log X)^(A+4) ≤ root X (1/12)/2) (hy : root X (1/3) ≤ y) :
    Z X A ≤ ⌊y⌋₊ ∧ root X (1/4) ≤ ((⌊y⌋₊ / Z X A:ℕ):ℝ) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hl := Real.log_nonneg h1
  have hr : 1 ≤ root X (1/4) := Real.one_le_rpow h1 (by norm_num)
  have ht : (Z X A:ℝ) ≤ root X (1/12)/2 :=
    (Nat.floor_le (Real.rpow_nonneg hl _)).trans hm
  let k := ⌊root X (1/4)⌋₊+1
  have hk : (k:ℝ) ≤ 2*root X (1/4) := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ root X (1/4))]
  have hmul : (k:ℝ)*Z X A ≤ root X (1/3) := by
    apply (mul_le_mul hk ht (Nat.cast_nonneg _) (by linarith)).trans
    unfold root
    rw [show (1:ℝ)/3 = 1/4 + 1/12 by norm_num, Real.rpow_add hp]
    exact le_of_eq (by ring)
  have he : k*Z X A ≤ ⌊y⌋₊ := Nat.le_floor (by rw [Nat.cast_mul]; exact hmul.trans hy)
  have hq := (Nat.le_div_iff_mul_le hz).mpr he
  refine ⟨(Nat.le_mul_of_pos_left _ (show 0 < k from Nat.succ_pos _)).trans he,?_⟩
  apply le_trans _ (show (k:ℝ) ≤ ((⌊y⌋₊ / Z X A:ℕ):ℝ) by exact_mod_cast hq)
  unfold k
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem upper {X : ℕ} {A y : ℝ} (ha : 0 < A) (hl : 1 ≤ Real.log X)
    (hm : (Real.log X)^(4*A+30) ≤ root X (1/2)/2)
    (hy : y ≤ cap X A) :
    (Z X A)^2*⌊y⌋₊ ≤ level X A ∧ level X A ≤ Nat.sqrt X := by
  have hp : 0 < Real.log X := by linarith
  have hd := Real.rpow_pos_of_pos hp (4*A+30)
  have hx := Real.sqrt_nonneg (X:ℝ)
  have h2 : 2 ≤ Real.sqrt X/(Real.log X)^(4*A+30) := by
    rw [le_div_iff₀ hd,Real.sqrt_eq_rpow]
    unfold root at hm
    linarith
  rw [cap,max_eq_right h2] at hy
  have hy' : (⌊y⌋₊:ℝ) ≤ Real.sqrt X/(Real.log X)^(4*A+30) := by
    by_cases h : 0 ≤ y
    · exact (Nat.floor_le h).trans hy
    rw [Nat.floor_of_nonpos (le_of_not_ge h),Nat.cast_zero]
    exact div_nonneg hx hd.le
  have hz : (Z X A:ℝ) ≤ (Real.log X)^(A+4) := Nat.floor_le (by positivity)
  have hd' := Real.rpow_pos_of_pos hp (2*A+22)
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2) hy'
      (Nat.cast_nonneg _) (sq_nonneg _)).trans
    rw [show 4*A+30 = (A+4)*2+(2*A+22) by ring,Real.rpow_add hp ((A+4)*2) (2*A+22),
      Real.rpow_mul hp.le,Real.rpow_two]
    have h4 := Real.rpow_pos_of_pos hp (A+4)
    exact le_of_eq (by field_simp; ring)
  · have hb : (level X A:ℝ) ≤ Real.sqrt X :=
      (Nat.floor_le (div_nonneg hx hd'.le)).trans
        (div_le_self hx (Real.one_le_rpow hl (by linarith)))
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hb
    exact Nat.le_sqrt'.mpr (by exact_mod_cast hb)

theorem ranges {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X ∧ minorCost X ≤ scale X A ∧ 1 ≤ Z X A ∧
      ∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
      Z X A ≤ ⌊y⌋₊ ∧ root X (1/4) ≤ ((⌊y⌋₊ / Z X A:ℕ):ℝ) ∧
      (Z X A)^2*⌊y⌋₊ ≤ level X A ∧ level X A ≤ Nat.sqrt X ∧ ⌊y⌋₊ ≤ Nat.sqrt X := by
  filter_upwards [absorb A,margin (A+4) (1/12) (by norm_num),margin (4*A+30) (1/2) (by norm_num)]
    with X hx h1 h2
  obtain ⟨h9,hl,hc⟩ := hx
  have hz : 1 ≤ Z X A := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hl (by linarith))
  refine ⟨hl,hc,hz,?_⟩
  intro y hlo hhi
  obtain ⟨h3,h4⟩ := lower (by omega : 1 ≤ X) hz h1 hlo
  obtain ⟨h5,h6⟩ := upper ha hl h2 hhi
  exact ⟨h3,h4,h5,h6,(Nat.le_mul_of_pos_left _ (pow_pos hz 2)).trans (h5.trans h6)⟩

end

#print axioms margin
#print axioms lower
#print axioms upper
#print axioms ranges
end GoldbachZfcReduction.SquareScales
