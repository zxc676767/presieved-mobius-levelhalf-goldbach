import BVPublished

set_option autoImplicit false
namespace GoldbachZfcReduction.SquareWindow
noncomputable section
open Filter Finset SquareScales SquareTransfer UniformTransfer Paper7Square

def bottom (X : ℕ) (A : ℝ) := (root X (1/12)+1)*Z X A

def top (X : ℕ) (A u : ℝ) := Real.sqrt X / (Real.log X)^(4*A+14+u)

theorem bottom_le {X : ℕ} {A : ℝ} (hx : 1 ≤ X)
    (hm : (Real.log X)^(A+4) ≤ root X (1/12)/2) :
    bottom X A ≤ root X (1/6) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hl := Real.log_nonneg h1
  have hr : 1 ≤ root X (1/12) := Real.one_le_rpow h1 (by norm_num)
  have ht : (Z X A:ℝ) ≤ root X (1/12)/2 :=
    (Nat.floor_le (Real.rpow_nonneg hl _)).trans hm
  apply (mul_le_mul (by linarith : root X (1/12)+1 ≤ 2*root X (1/12)) ht
    (Nat.cast_nonneg _) (by linarith)).trans
  unfold root
  rw [show (1:ℝ)/6 = 1/12+1/12 by norm_num, Real.rpow_add hp]
  exact le_of_eq (by ring)

theorem lower_cut {X : ℕ} {A y : ℝ} (hz : 1 ≤ Z X A) (hy : bottom X A ≤ y) :
    Z X A ≤ ⌊y⌋₊ ∧ root X (1/12) ≤ ((⌊y⌋₊ / Z X A:ℕ):ℝ) := by
  let k := ⌊root X (1/12)⌋₊+1
  have hr : 0 ≤ root X (1/12) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hk : (k:ℝ) ≤ root X (1/12)+1 := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le hr) le_rfl
  have he : k*Z X A ≤ ⌊y⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans hy)
  have hq := (Nat.le_div_iff_mul_le hz).mpr he
  refine ⟨(Nat.le_mul_of_pos_left _ (show 0 < k from Nat.succ_pos _)).trans he,?_⟩
  apply le_trans _ (show (k:ℝ) ≤ ((⌊y⌋₊ / Z X A:ℕ):ℝ) by exact_mod_cast hq)
  unfold k
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem upper_cut {X : ℕ} {A y u : ℝ} (hl : 1 ≤ Real.log X) (h0 : 0 ≤ y)
    (hy : y ≤ top X A u) :
    (((Z X A)^2*⌊y⌋₊:ℕ):ℝ) ≤ Real.sqrt X / (Real.log X)^(2*A+6+u) := by
  have hp : 0 < Real.log X := by linarith
  have hz : (Z X A:ℝ) ≤ (Real.log X)^(A+4) := Nat.floor_le (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2)
    ((Nat.floor_le h0).trans hy) (Nat.cast_nonneg _) (sq_nonneg _)).trans
  rw [top,show 4*A+14+u = (A+4)*2+(2*A+6+u) by ring,
    Real.rpow_add hp ((A+4)*2) (2*A+6+u), Real.rpow_mul hp.le,Real.rpow_two]
  have h4 := Real.rpow_pos_of_pos hp (A+4)
  exact le_of_eq (by field_simp; ring)

theorem inclusion {A u : ℝ} (hA : 0 < A) (hu : u ≤ 16) :
    ∀ᶠ X : ℕ in atTop, bottom X A ≤ root X (1/6) ∧ root X (1/6) ≤ root X (1/3) ∧
      root X (1/3) ≤ cap X A ∧ cap X A ≤ top X A u := by
  filter_upwards [absorb A,margin (A+4) (1/12) (by norm_num),
    margin (4*A+30) (1/6) (by norm_num)] with X hx hl hh
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by have := hx.1; omega : 1 ≤ X)
  have hp : 0 < (X:ℝ) := by linarith
  have hL : 0 < Real.log X := by linarith [hx.2.1]
  have ha : root X (1/3) ≤ Real.sqrt X/(Real.log X)^(4*A+30) := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (hh.trans
      (by unfold root; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) X) (1/6)] :
        root X (1/6)/2 ≤ root X (1/6))) (Real.rpow_nonneg (Nat.cast_nonneg _) (1/3))).trans
    unfold root
    rw [← Real.rpow_add hp,show (1:ℝ)/3+1/6=1/2 by norm_num,Real.sqrt_eq_rpow]
  have h2 : 2 ≤ root X (1/3) := by
    have h := Real.one_le_rpow hx.2.1 (by linarith : 0 ≤ 4*A+30)
    linarith [show root X (1/6) ≤ root X (1/3) from
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)]
  rw [cap,max_eq_right (h2.trans ha)]
  unfold top
  exact ⟨bottom_le (by have := hx.1; omega) hl,
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num),ha,
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hx.2.1 (by linarith))⟩

end

#print axioms bottom_le
#print axioms lower_cut
#print axioms upper_cut
#print axioms inclusion
end GoldbachZfcReduction.SquareWindow
