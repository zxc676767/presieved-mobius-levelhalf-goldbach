import PairDeletion

/- Frequencies are in turns. The real window can be included in b. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ReflectionWave
noncomputable section
open Finset PairDeletion
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x : ℝ)*Complex.I)
def anti (X : ℕ) (b : ℕ → ℝ) (n : ℕ) := (b n - b (X-n))/2
def wave (X : ℕ) (b : ℕ → ℝ) (α : ℝ) :=
  ∑ n ∈ domain X, (b n : ℂ)*phase (n*α)

theorem modulus (x : ℝ) : ‖phase x‖ = 1 := Complex.abs_exp_ofReal_mul_I _

theorem add (x y : ℝ) : phase x * phase y = phase (x+y) := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem neg (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem reflected {X n : ℕ} (hn : n ∈ domain X) (α : ℝ) :
    conj (phase (n*α)) * phase (X*α) = phase ((X-n : ℕ)*α) := by
  rw [neg,add,Nat.cast_sub (inside.mp hn).2.le]
  ring_nf

theorem reflected_sum (X : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ domain X, f (X-n)) = ∑ n ∈ domain X, f n := by
  exact sum_bij' (fun n _ => X-n) (fun n _ => X-n) (fun _ h => (flip h).1)
    (fun _ h => (flip h).1) (fun _ h => (flip h).2) (fun _ h => (flip h).2) (fun _ _ => rfl)

theorem reflection (X : ℕ) (b : ℕ → ℝ) (α : ℝ) :
    conj (wave X (anti X b) α) * phase (X*α) = -wave X (anti X b) α := by
  unfold wave
  rw [map_sum,sum_mul]
  conv_rhs => rw [← reflected_sum X (fun n => ((anti X b n:ℝ):ℂ)*phase (n*α))]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [map_mul,Complex.conj_ofReal,mul_assoc,reflected hn]
  unfold anti
  rw [(flip hn).2]
  push_cast
  ring

theorem lock (X : ℕ) (b : ℕ → ℝ) (α : ℝ) :
    (wave X (anti X b) α)^2 * phase (-(X:ℝ)*α) =
      -((‖wave X (anti X b) α‖^2:ℝ):ℂ) := by
  have h := congrArg (fun z => z * phase (-(X:ℝ)*α)) (reflection X b α)
  have he : phase (X*α)*phase (-(X:ℝ)*α) = 1 := by
    rw [add,neg_mul,add_neg_cancel]
    simp [phase]
  dsimp only at h
  rw [mul_assoc,he,mul_one] at h
  rw [Complex.ofReal_pow,← Complex.mul_conj',h]
  ring

theorem symmetric_window {X : ℕ} (b w : ℕ → ℝ)
    (hw : ∀ n ∈ domain X, w (X-n) = w n) (α : ℝ) :
    let v := fun n => anti X b n * w n
    (wave X v α)^2 * phase (-(X:ℝ)*α) = -((‖wave X v α‖^2:ℝ):ℂ) := by
  have he : wave X (fun n => anti X b n * w n) α =
      wave X (anti X (fun n => b n*w n)) α := by
    refine sum_congr rfl fun n hn => ?_
    dsimp only [anti]
    rw [hw n hn]
    push_cast
    ring
  dsimp only
  rw [he]
  exact lock X _ α

end

#print axioms modulus
#print axioms add
#print axioms neg
#print axioms reflected
#print axioms reflected_sum
#print axioms reflection
#print axioms lock
#print axioms symmetric_window
end GoldbachZfcReduction.ReflectionWave
