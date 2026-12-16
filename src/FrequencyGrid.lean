import ReflectionWave
import DeletionLaw

/- Explicit interpolation on the closed interval. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.FrequencyGrid
noncomputable section
open Finset Real PairDeletion ReflectionWave
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem phase_bound (x y : ℝ) : ‖phase x - phase y‖ ≤ 4*π*|x-y| := by
  have he : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,ReflectionWave.add,sub_add_cancel,one_mul]
  rw [he,norm_mul,modulus,mul_one]
  let z : ℂ := ((2*π*(x-y) : ℝ):ℂ)*Complex.I
  have hz : ‖z‖ = 2*π*|x-y| := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  by_cases h : ‖z‖ ≤ 1
  · have h1 : ‖phase (x-y)-1‖ ≤ 2*‖z‖ := Complex.abs_exp_sub_one_le h
    linarith
  · have h1 := norm_sub_le (phase (x-y)) (1 : ℂ)
    rw [modulus,norm_one] at h1
    linarith

theorem point {X : ℕ} {c : ℕ → ℝ} (hc : Choices X c) {n : ℕ} (hn : n ∈ domain X) :
    |witness X c n - vonMangoldt n| ≤ 3*log X := by
  have h1 := ProperMass.log_bound (inside.mp hn).1 (inside.mp hn).2.le
  have hL := vonMangoldt_nonneg.trans h1
  have he : ∀ p, |if p ∈ pairs X then c p else 0| ≤ log X := by
    intro p
    split
    · next hp =>
      obtain ⟨hi,ha,hb,_⟩ := low hp
      rcases hc p hp with h|h
      · rw [h,abs_of_nonneg vonMangoldt_nonneg]
        exact ProperMass.log_bound hb.pos (Nat.sub_le _ _)
      · rw [h,abs_neg,abs_of_nonneg vonMangoldt_nonneg]
        exact ProperMass.log_bound ha.pos (inside.mp hi).2.le
    · simpa using hL
  have hbase : |base X n - vonMangoldt n| ≤ log X := by
    unfold base
    split
    · simpa using hL
    · simpa [abs_of_nonneg vonMangoldt_nonneg] using h1
  unfold witness
  obtain ⟨hl,hu⟩ := abs_le.mp hbase
  obtain ⟨ha,hb⟩ := abs_le.mp (he n)
  obtain ⟨hd,he'⟩ := abs_le.mp (he (X-n))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def errorWave (X : ℕ) (c w : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ domain X, ((witness X c n - vonMangoldt n : ℝ):ℂ) * ((w n:ℂ)*phase (n*x))

theorem uniform_grid {X : ℕ} (hx : 2 ≤ X) {c w : ℕ → ℝ}
    (hc : Choices X c) (hw : ∀ n, |w n| ≤ 1) (x y : ℝ) (hxy : |x-y| ≤ 1/(X:ℝ)^3) :
    ‖errorWave X c w x - errorWave X c w y‖ ≤ 12*π*log X/X := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  unfold errorWave
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let K := 3*log X*(1*(4*π*((X:ℝ)*(1/(X:ℝ)^3))))
  apply le_trans (b := ∑ _n ∈ domain X, K)
  · refine sum_le_sum fun n hn => ?_
    rw [← mul_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    have hn' : (n:ℝ) ≤ X := by exact_mod_cast (inside.mp hn).2.le
    apply mul_le_mul (point hc hn) _ (by positivity) (by positivity)
    apply mul_le_mul (hw n) _ (norm_nonneg _) (by norm_num)
    apply (phase_bound _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn' hxy (abs_nonneg _) hx'.le) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((domain X).card:ℝ) ≤ X := by
    have : (domain X).card ≤ X := by rw [domain,Nat.card_Icc]; omega
    exact_mod_cast this
  apply le_trans (mul_le_mul_of_nonneg_right hcard (show 0 ≤ K by unfold K; positivity))
  unfold K
  exact le_of_eq (by field_simp; ring)

abbrev Grid (X : ℕ) := Fin (X^3+1)
def freq {X : ℕ} (k : Grid X) : ℝ := k.val/(X:ℝ)^3

theorem cover {X : ℕ} (hx : 2 ≤ X) (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1) :
    ∃ k : Grid X, |x-freq k| ≤ 1/(X:ℝ)^3 := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have hpos : 0 < (X:ℝ)^3 := by positivity
  have hlo := Nat.floor_le (show 0 ≤ x*(X:ℝ)^3 by positivity)
  have hhi := Nat.lt_floor_add_one (x*(X:ℝ)^3)
  have hh : (⌊x*(X:ℝ)^3⌋₊:ℝ) ≤ (X:ℝ)^3 := hlo.trans (mul_le_of_le_one_left hpos.le hu)
  have hk : ⌊x*(X:ℝ)^3⌋₊ ≤ X^3 := by exact_mod_cast hh
  refine ⟨⟨_,Nat.lt_succ_of_le hk⟩,?_⟩
  dsimp only [freq]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr hlo)),sub_div' _ _ _ hpos.ne',
    div_le_div_iff_of_pos_right hpos]
  linarith

variable {ι : Type} [Fintype ι]

def joint (X : ℕ) (C : ℝ) (f : ι → ℕ → ℂ) (w : ℕ → ℝ) (t : DeletionLaw.Toss X) : Prop :=
  DeletionLaw.good X (max C 4 + 1) f t ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ‖errorWave X (DeletionLaw.pick t) w x‖ ≤
        2*(max C 4 + 28)*√X*log X + 12*π*log X/X

open scoped Classical in
theorem joint_positive {X : ℕ} (hx : 2 ≤ X) {C : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ (X:ℝ)^C)
    (f : ι → ℕ → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    0 < ∑ t : DeletionLaw.Toss X, if joint X C f w t then DeletionLaw.atom t else 0 := by
  classical
  let F : ι ⊕ Grid X → ℕ → ℂ := Sum.elim f (fun k n => (w n:ℂ)*phase (n*freq k))
  have hF : ∀ j n, ‖F j n‖ ≤ 1 := by
    intro j n
    cases j with
    | inl j => exact hf j n
    | inr k =>
      change ‖(w n:ℂ)*phase (n*freq k)‖ ≤ 1
      rw [norm_mul,modulus,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hw n
  have h2 : (2:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ X := by linarith
  have h0 : (0:ℝ) < X := by linarith
  have hsize : (Fintype.card (ι ⊕ Grid X):ℝ) ≤ (X:ℝ)^(max C 4+1) := by
    have hi := hc.trans (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left C 4))
    have hk : (Fintype.card (Grid X):ℝ) ≤ (X:ℝ)^(max C 4) := by
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right C 4))
      rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      simp only [Grid,Fintype.card_fin,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
      have hs := one_le_pow₀ h1 (n:=3)
      linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (X:ℝ)^3)]
    rw [Fintype.card_sum,Nat.cast_add,Real.rpow_add h0,Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos h0 (max C 4)).le]
  have ht := DeletionLaw.positive_probability hx hsize F hF
  apply lt_of_lt_of_le ht
  refine sum_le_sum fun t _ => ?_
  by_cases hg : DeletionLaw.good X (max C 4+1) F t
  · have hj : joint X C f w t := by
      refine ⟨fun j => hg (.inl j),?_⟩
      intro x hl hu
      obtain ⟨k,hk⟩ := cover hx x hl hu
      have hb : ‖errorWave X (DeletionLaw.pick t) w (freq k)‖ ≤
          2*(max C 4 + 1 + 27)*√X*log X := hg (.inr k)
      have he := uniform_grid hx (DeletionLaw.allowed t) hw x (freq k) hk
      linarith only [hb,he,norm_sub_norm_le (errorWave X (DeletionLaw.pick t) w x)
        (errorWave X (DeletionLaw.pick t) w (freq k))]
    rw [if_pos hg,if_pos hj]
  · rw [if_neg hg]
    split
    · exact prod_nonneg fun p _ => (DeletionLaw.coin_pos p (t p)).le
    · exact le_rfl

end

#print axioms joint_positive
#print axioms phase_bound
#print axioms point
#print axioms uniform_grid
#print axioms cover
end GoldbachZfcReduction.FrequencyGrid
