import PairSelection
import PairDeletion

/- Paper 4, Theorem 1.4(1). Joint control for a finite family of complex tests. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.CommonWitness
noncomputable section
open Finset Real PairDeletion
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def fee (X p : ℕ) : ℝ := 4*(vonMangoldt p+vonMangoldt (X-p))*log X/X

theorem pos {p : ℕ} (hp : p.Prime) : 0 < vonMangoldt p := by
  rw [vonMangoldt_apply_prime hp]
  exact Real.log_pos (by exact_mod_cast hp.one_lt)

theorem one_fee {X p : ℕ} (hp : p ∈ pairs X)
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ((vonMangoldt p+vonMangoldt (X-p))*((a-b)/√X))^2/2 ≤ fee X p := by
  obtain ⟨hi,hl,hr,_⟩ := low hp
  have hx : (0:ℝ) < X := by exact_mod_cast (hl.pos.trans (inside.mp hi).2)
  have h1 := ProperMass.log_bound hl.pos (inside.mp hi).2.le
  have h2 := ProperMass.log_bound hr.pos (Nat.sub_le _ _)
  have h3 := abs_sub a b
  have h4 : (a-b)^2 ≤ 4 := by
    have h : |a-b| ≤ 2 := by linarith
    nlinarith [sq_abs (a-b),abs_nonneg (a-b)]
  have h5 : 0 ≤ vonMangoldt p+vonMangoldt (X-p) := add_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have h6 := mul_le_mul_of_nonneg_left (show vonMangoldt p+vonMangoldt (X-p) ≤ 2*log X by
    linarith) h5
  rw [← mul_div_assoc,div_pow,Real.sq_sqrt hx.le,div_right_comm,fee]
  apply div_le_div_of_nonneg_right _ hx.le
  linarith only [h6,mul_le_mul_of_nonneg_left h4 (sq_nonneg (vonMangoldt p+vonMangoldt (X-p)))]

theorem total_fee {X : ℕ} (hx : 2 ≤ X) :
    (∑ p ∈ pairs X, fee X p) ≤ 16*log X := by
  have hx' : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum : (∑ p ∈ pairs X, (vonMangoldt p+vonMangoldt (X-p))) ≤ 4*(X:ℝ) := by
    linarith [mass X,mul_le_mul_of_nonneg_right h2 hx'.le]
  unfold fee
  rw [← sum_div,← sum_mul,← mul_sum,div_le_iff₀ hx']
  linarith only [mul_le_mul_of_nonneg_right hsum hl]

variable {ι : Type} [Fintype ι]

theorem real_family {X : ℕ} (hx : 2 ≤ X) {C : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ 2*(X:ℝ)^C)
    (f : ι → ℕ → ℝ) (hf : ∀ j n, |f j n| ≤ 1) :
    ∃ c : ℕ → ℝ, Choices X c ∧ ∀ j,
      |∑ n ∈ domain X, (witness X c n - vonMangoldt n)*f j n| ≤
        (C+27)*√X*log X := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hL : (Fintype.card (ι × Bool) : ℝ) ≤ exp ((C+2)*log X) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul, mul_comm (C+2),
      ← Real.rpow_def_of_pos hx0,Real.rpow_add hx0,Real.rpow_two]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (4:ℝ) ≤ (X:ℝ)^2)
      (Real.rpow_pos_of_pos hx0 C).le]
  let g := fun (j : ι × Bool) (n : ℕ) => if j.2 then f j.1 n else -f j.1 n
  have hg : ∀ j n, |g j n| ≤ 1 := by
    intro j n
    unfold g
    split <;> simp [hf]
  let z := fun p (j : ι × Bool) => (g j p - g j (X-p))/√X
  have hp : ∀ p ∈ pairs X, 0 < vonMangoldt p ∧ 0 < vonMangoldt (X-p) :=
    fun _ h => ⟨pos (low h).2.1,pos (low h).2.2.1⟩
  obtain ⟨c,hc',ht⟩ := PairSelection.simultaneous (a:=fun n => vonMangoldt n)
    (b:=fun n => vonMangoldt (X-n)) (q:=fee X) (z:=z) hp
    (fun _ h j => one_fee h (hg j _) (hg j _)) hL
  refine ⟨c,hc',fun j => ?_⟩
  have hr : 0 < √(X:ℝ) := Real.sqrt_pos.2 hx0
  have bound : ∀ k : ι × Bool, (∑ p ∈ pairs X, c p * (g k p - g k (X-p))) ≤
      (C+18)*√X*log X := by
    intro k
    have h := ht k
    simp only [z,← mul_div_assoc,← sum_div] at h
    rw [div_le_iff₀ hr] at h
    linarith only [h,mul_le_mul_of_nonneg_right (total_fee hx) hr.le]
  have ht1 := bound (j,true)
  have ht2 := bound (j,false)
  simp only [g,if_true,Bool.false_eq_true,if_false] at ht1 ht2
  have ht3 : |∑ p ∈ pairs X, c p * (f j p - f j (X-p))| ≤ (C+18)*√X*log X := by
    apply abs_le.mpr
    refine ⟨?_,ht1⟩
    have he : (∑ p ∈ pairs X, c p * (-f j p - -f j (X-p))) =
        -(∑ p ∈ pairs X, c p * (f j p - f j (X-p))) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith
  have hs : (Nat.sqrt X:ℝ) ≤ √X := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hx0.le]
    exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt X))
  have hs1 : 1 ≤ √(X:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ X)
  have hb := bias (by omega : 1 ≤ X) (f j) (hf j)
  have hs2 := mul_le_mul (Real.log_le_log (by norm_num) hx') hs
    (Nat.cast_nonneg _) hl
  rw [decompose]
  apply (abs_add_le _ _).trans
  linarith only [hb,ht3,hs2,mul_le_mul_of_nonneg_right hs1 hl]

theorem complex_family {X : ℕ} (hx : 2 ≤ X) {C : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ (X:ℝ)^C)
    (f : ι → ℕ → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1) :
    ∃ c : ℕ → ℝ, Choices X c ∧
      (∀ n, 0 ≤ witness X c n ∧ (¬ n.Prime → witness X c n = 0) ∧
        witness X c n * witness X c (X-n) = 0) ∧
      ∀ j, ‖∑ n ∈ domain X, ((witness X c n - vonMangoldt n : ℝ):ℂ)*f j n‖ ≤
        2*(C+27)*√X*log X := by
  let g := fun (k : ι × Bool) (n : ℕ) => if k.2 then (f k.1 n).re else (f k.1 n).im
  have hg : ∀ k n, |g k n| ≤ 1 := by
    intro k n
    unfold g
    split
    · exact (Complex.abs_re_le_abs _).trans (hf _ _)
    · exact (Complex.abs_im_le_abs _).trans (hf _ _)
  have hsize : (Fintype.card (ι × Bool) : ℝ) ≤ 2*(X:ℝ)^C := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul]
    norm_num
    linarith
  obtain ⟨c,hc',ht⟩ := real_family hx hsize g hg
  refine ⟨c,hc',valid hc',fun j => ?_⟩
  apply (Complex.abs_le_abs_re_add_abs_im _).trans
  rw [Complex.re_sum,Complex.im_sum]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  have h1 := ht (j,true)
  have h2 := ht (j,false)
  simp only [g,if_true,Bool.false_eq_true,if_false] at h1 h2
  linarith only [h1,h2]

end

#print axioms pos
#print axioms one_fee
#print axioms total_fee
#print axioms real_family
#print axioms complex_family
end GoldbachZfcReduction.CommonWitness
