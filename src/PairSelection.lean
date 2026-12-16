import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/- Select one common outcome for all tests by an exponential potential. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PairSelection
noncomputable section
open Real Finset

theorem tangent (x y : ℝ) : exp x * (y-x+1) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rwa [← exp_add,add_sub_cancel] at h

theorem centred {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    a*exp (b*z) + b*exp (-a*z) ≤ (a+b)*exp (((a+b)*z)^2/2) := by
  have h1 := mul_le_mul_of_nonneg_left (tangent (b*z) ((a+b)*z)) hb.le
  have h2 := mul_le_mul_of_nonneg_left (tangent (b*z) 0) ha.le
  have h3 := mul_le_mul_of_nonneg_left (tangent (-a*z) (-((a+b)*z))) ha.le
  have h4 := mul_le_mul_of_nonneg_left (tangent (-a*z) 0) hb.le
  rw [exp_zero] at h2 h4
  have h5 : (a+b)*exp (b*z) ≤ b*exp ((a+b)*z)+a := by linarith
  have h6 : (a+b)*exp (-a*z) ≤ a*exp (-((a+b)*z))+b := by linarith
  have h7 := cosh_le_exp_half_sq ((a+b)*z)
  rw [cosh_eq] at h7
  have h8 := add_one_le_exp (((a+b)*z)^2/2)
  have h9 : 1 ≤ exp (((a+b)*z)^2/2) := by linarith [sq_nonneg ((a+b)*z)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a+b)
  linarith only [mul_le_mul_of_nonneg_left h5 ha.le,mul_le_mul_of_nonneg_left h6 hb.le,
    mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2*a*b),
    mul_le_mul_of_nonneg_left h9 (sq_nonneg a),mul_le_mul_of_nonneg_left h9 (sq_nonneg b)]

variable {ι : Type} [Fintype ι]

def potential (u : ι → ℝ) := ∑ j, exp (u j)

theorem step {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (u z : ι → ℝ)
    (hz : ∀ j, ((a+b)*z j)^2/2 ≤ q) :
    ∃ c : ℝ, (c=b ∨ c= -a) ∧ potential (fun j => u j+c*z j) ≤ potential u * exp q := by
  have h : a * potential (fun j => u j+b*z j) + b * potential (fun j => u j+ -a*z j) ≤
      (a+b)*(potential u * exp q) := by
    unfold potential
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [exp_add,exp_add]
    have he := (centred ha hb (z j)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hz j)) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left he (exp_pos (u j)).le]
  by_cases hc : potential (fun j => u j+b*z j) ≤ potential u * exp q
  · exact ⟨b,.inl rfl,hc⟩
  refine ⟨-a,.inr rfl,?_⟩
  by_contra! hn
  linarith only [h,mul_lt_mul_of_pos_left (not_le.mp hc) ha,mul_lt_mul_of_pos_left hn hb]

theorem select (s : Finset ℕ) (a b q : ℕ → ℝ) (z : ℕ → ι → ℝ)
    (hp : ∀ i ∈ s, 0 < a i ∧ 0 < b i)
    (hz : ∀ i ∈ s, ∀ j, ((a i+b i)*z i j)^2/2 ≤ q i) (u : ι → ℝ) :
    ∃ c : ℕ → ℝ, (∀ i ∈ s, c i=b i ∨ c i= -a i) ∧
      potential (fun j => u j + ∑ i ∈ s, c i * z i j) ≤ potential u * exp (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert p s hps ih =>
    obtain ⟨ha,hb⟩ := hp p (mem_insert_self _ _)
    obtain ⟨v,hv,hs⟩ := step ha hb u (z p) (hz p (mem_insert_self _ _))
    obtain ⟨c,hc,ht⟩ := ih (fun i h => hp i (mem_insert_of_mem h))
      (fun i h => hz i (mem_insert_of_mem h)) (fun j => u j + v*z p j)
    refine ⟨fun i => if i=p then v else c i, ?_,?_⟩
    · intro i hi
      by_cases h : i = p
      · subst i
        simpa using hv
      · simpa only [if_neg h] using hc i ((mem_insert.mp hi).resolve_left h)
    · have he : ∀ j, (∑ i ∈ insert p s, (if i=p then v else c i)*z i j) =
          v*z p j + ∑ i ∈ s, c i*z i j := by
        intro j
        rw [sum_insert hps,if_pos rfl]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [if_neg (show i ≠ p by rintro rfl; contradiction)]
      simp_rw [he,← add_assoc]
      rw [sum_insert hps,exp_add,← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)

theorem simultaneous {s : Finset ℕ} {a b q : ℕ → ℝ} {z : ℕ → ι → ℝ}
    (hp : ∀ i ∈ s, 0 < a i ∧ 0 < b i)
    (hz : ∀ i ∈ s, ∀ j, ((a i+b i)*z i j)^2/2 ≤ q i)
    {L : ℝ} (hL : (Fintype.card ι : ℝ) ≤ exp L) :
    ∃ c : ℕ → ℝ, (∀ i ∈ s, c i=b i ∨ c i= -a i) ∧
      ∀ j, (∑ i ∈ s, c i*z i j) ≤ L + ∑ i ∈ s, q i := by
  obtain ⟨c,hc,ht⟩ := select s a b q z hp hz (fun _ => 0)
  simp only [zero_add] at ht
  refine ⟨c,hc,fun j => exp_le_exp.mp ?_⟩
  rw [exp_add]
  apply le_trans _ (ht.trans (mul_le_mul_of_nonneg_right _ (exp_pos _).le))
  · exact single_le_sum (f := fun k => exp (∑ i ∈ s, c i*z i k))
      (fun k _ => (exp_pos _).le) (mem_univ j)
  · simpa [potential] using hL

end

#print axioms tangent
#print axioms centred
#print axioms step
#print axioms select
#print axioms simultaneous
end GoldbachZfcReduction.PairSelection
