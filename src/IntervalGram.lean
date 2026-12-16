import GoldbachZfcReduction.CrossRatioDispersionAndShortInterval
import GoldbachZfcReduction.UniversalZeroCone
import GoldbachZfcReduction.SignedRoughSieve

/- Paper 7, thm:short-interval (iii). A version using a mean over both
   targets, rather than a maximum over rows. The target cut is retained. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.IntervalGram
noncomputable section
open Finset ArithmeticFunction

def dot (J : Finset ℕ) (f g : ℕ → ℝ) := ∑ n ∈ J, f n * g n

theorem unit_dot (J : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ n ∈ J, |f n| ≤ 1) (hg : ∀ n ∈ J, |g n| ≤ 1) :
    |dot J f g| ≤ J.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ J, (1:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul]
      exact mul_le_one₀ (hf n hn) (abs_nonneg _) (hg n hn)
    _ = _ := by simp

theorem gram_expansion (I J : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ J, (∑ i ∈ I, c i*g i n)^2) =
      ∑ i ∈ I, ∑ j ∈ I, c i*c j*dot J (g i) (g j) := by
  conv_rhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [dot,mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem mean_gram (I J : Finset ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ n ∈ J, |f n| ≤ 1) (hg : ∀ i ∈ I, ∀ n ∈ J, |g i n| ≤ 1) :
    (∑ i ∈ I, (dot J f (g i))^2)^2 ≤
      (J.card:ℝ)^3 * (∑ i ∈ I, ∑ j ∈ I, |dot J (g i) (g j)|) := by
  let c := fun i => dot J f (g i)
  let t := fun n => ∑ i ∈ I, c i*g i n
  have he : ∑ i ∈ I, (dot J f (g i))^2 = ∑ n ∈ J, f n * t n := by
    unfold t
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    change c i ^ 2 = _
    rw [sq]
    conv_lhs => rhs; unfold c dot
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  have ha : ∑ n ∈ J, f n ^ 2 ≤ (J.card:ℝ) := by
    simp_rw [sq]
    exact (le_abs_self _).trans (unit_dot J f f hf hf)
  have hb : ∑ n ∈ J, t n ^ 2 ≤
      (J.card:ℝ)^2 * (∑ i ∈ I, ∑ j ∈ I, |dot J (g i) (g j)|) := by
    rw [show (∑ n ∈ J, t n ^ 2) = _ from gram_expansion I J c g,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (unit_dot J f _ hf (hg i hi))
      (unit_dot J f _ hf (hg j hj)) (abs_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)
  rw [he,show (J.card:ℝ)^3 = J.card*(J.card:ℝ)^2 by ring, mul_assoc]
  exact (sum_mul_sq_le_sq_mul_sq J f t).trans
    (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

def reflected (X n : ℕ) : ℝ := moebius (X-n)

theorem exact_cut {X L : ℕ} (h : X ≤ L) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 (X-1), f n * (moebius (X-n) : ℝ)) =
      dot (Icc 1 L) f (reflected X) := by
  unfold dot reflected
  apply sum_subset
  · intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  · intro n hn he
    simp only [mem_Icc] at hn he
    simp [show X-n=0 by omega]

theorem short_interval (I : Finset ℕ) (L : ℕ) (hI : ∀ X ∈ I, X ≤ L)
    (f : ℕ → ℝ) (hf : ∀ n ∈ Icc 1 L, |f n| ≤ 1) :
    (∑ X ∈ I, (∑ n ∈ Icc 1 (X-1), f n * (moebius (X-n) : ℝ))^2)^2 ≤
      (L:ℝ)^3 * ∑ X ∈ I, ∑ Y ∈ I,
        |∑ n ∈ Icc 1 L, (moebius (X-n) : ℝ) * (moebius (Y-n) : ℝ)| := by
  have he : (∑ X ∈ I, (∑ n ∈ Icc 1 (X-1), f n * (moebius (X-n) : ℝ))^2) =
      ∑ X ∈ I, (dot (Icc 1 L) f (reflected X))^2 :=
    sum_congr rfl fun X hx => by rw [exact_cut (hI X hx)]
  rw [he]
  have hg : ∀ i ∈ I, ∀ n ∈ Icc 1 L, |reflected i n| ≤ 1 := by
    intro i _ n _
    unfold reflected
    exact_mod_cast (abs_moebius_le_one (n := i-n))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,dot,reflected] using
    mean_gram I (Icc 1 L) f reflected hf hg

end

#print axioms unit_dot
#print axioms gram_expansion
#print axioms mean_gram
#print axioms exact_cut
#print axioms short_interval
end GoldbachZfcReduction.IntervalGram
