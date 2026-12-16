import MertensStep

/- t = L^(1/4), Z = floor(exp t). Keep both integer cutoffs.
   The logarithmic gap is bounded before passing to asymptotics. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensScale
noncomputable section
open Filter

def t (X : ℕ) := (Real.log X)^(1/4:ℝ)
def Z (X : ℕ) := ⌊Real.exp (t X)⌋₊
def D (X : ℕ) := X/(Z X+1)

theorem power {X : ℕ} (hl : 0 < Real.log X) (a : ℝ) :
    (t X)^(4*a) = (Real.log X)^a := by
  rw [t,← Real.rpow_mul hl.le,show (1:ℝ)/4*(4*a)=a by ring]

theorem square {X : ℕ} (hl : 0 < Real.log X) :
    (t X)^2 = (Real.log X)^(1/2:ℝ) := by
  rw [← power hl,show (4:ℝ)*(1/2)=2 by norm_num,Real.rpow_two]

theorem lower {X : ℕ} (hl : 0 < Real.log X) (ht : 2 ≤ t X) :
    6*t X ≤ Real.log X := by
  have h4 : (t X)^4 = Real.log X := by
    rw [← Real.rpow_natCast (t X) 4]
    norm_num
    simpa using power hl 1
  have h2 : 4 ≤ t X ^ 2 := by nlinarith
  have h3 : 8 ≤ t X ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ t X)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ t X)]

theorem floor_bounds (X : ℕ) :
    t X ≤ (Z X:ℝ) ∧ t X ≤ Real.log (↑(Z X+1:ℕ):ℝ) ∧
    Real.log (↑(Z X+1:ℕ):ℝ) ≤ t X + 1 := by
  have ha : Real.exp (t X) < (↑(Z X+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
  have hb : (Z X:ℝ) ≤ Real.exp (t X) := Nat.floor_le (Real.exp_pos _).le
  have ht : 0 ≤ t X := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hh := Real.add_one_le_exp (t X)
  have hv := Real.log_le_log (Real.exp_pos _) ha.le
  rw [Real.log_exp] at hv
  rw [Nat.cast_succ] at ha ⊢
  refine ⟨by linarith,by simpa using hv,?_⟩
  have h1 : (Z X:ℝ)+1 ≤ Real.exp (t X) * 2 := by linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at h2
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem gap {X : ℕ} (hl : 0 < Real.log X) (ht : 2 ≤ t X) :
    1 ≤ D X ∧ Real.log X-Real.log (D X) ≤ 3*t X ∧ Real.log X/2 ≤ Real.log (D X) := by
  have hv := lower hl ht
  have hz := (floor_bounds X).2.2
  have hu : (↑(Z X+1:ℕ):ℝ) ≤ (X:ℝ) := by
    have h : Real.log (↑(Z X+1:ℕ):ℝ) ≤ Real.log X := by linarith
    have hp : 0 < X := by by_contra! hx; simp [Nat.eq_zero_of_le_zero hx] at hl
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  have hd : 1 ≤ D X := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    (by rw [one_mul]; exact_mod_cast hu)
  have h1 : (1:ℝ) ≤ D X := by exact_mod_cast hd
  have h2 : X < (D X+1)*(Z X+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  have h3 : (X:ℝ) ≤ (2*D X)*(↑(Z X+1:ℕ):ℝ) := by
    exact_mod_cast h2.le.trans (Nat.mul_le_mul_right _ (by omega : D X+1 ≤ 2*D X))
  have h0 : (0:ℝ) < X := lt_of_lt_of_le (by positivity) hu
  have h4 := Real.log_le_log h0 h3
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)] at h4
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact ⟨hd,by linarith,by linarith⟩

end

#print axioms power
#print axioms square
#print axioms lower
#print axioms floor_bounds
#print axioms gap
end GoldbachZfcReduction.MertensScale
