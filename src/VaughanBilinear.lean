import VaughanSieve
import SieveCutoff
import SieveFourier

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanBilinear
noncomputable section
open Finset SieveFourier SieveCutoff VaughanSieve
open scoped Classical

def twistCode {U : ℕ} (k : ZMod (period U)) (a : ℕ → ℂ) (m : ℕ) :=
  a m * wave k (code U m)

def block (s t : Finset ℕ) (a b : ℕ → ℂ) (i : Index) (y : ℕ) :=
  ∑ m ∈ s, ∑ n ∈ t, if m*n ≤ y then (a m * i.2 m) * (b n * i.2 n) else 0

def maximal (X : ℕ) (s t : Finset ℕ) (a b : ℕ → ℂ) (i : Index) :=
  (range (X+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun y => ‖block s t a b i y‖)

def loss (U : ℕ) : ℝ := 2 + Real.log (period U)

theorem twist_budget {U : ℕ} (k : ZMod (period U)) (Q M : ℕ)
    (s : Finset ℕ) (a : ℕ → ℂ) : budget Q M s (twistCode k a) = budget Q M s a := by
  simp only [budget,energy,twistCode,norm_mul,unit_wave,mul_one]

theorem term {U y m n : ℕ} (hy : y ≤ U) (hm : 0 < m) (hn : 0 < n)
    (hu : m*n ≤ U) (a b : ℕ → ℂ) (i : Index) :
    (∑ k : ZMod (period U), coeff k (len U y) *
      ((twistCode k a m * i.2 m) * (twistCode k b n * i.2 n))) =
    if m*n ≤ y then (a m * i.2 m) * (b n * i.2 n) else 0 := by
  have h := (pair_le U hm hn).trans_lt (short (Nat.mul_pos hm hn) hu)
  have hd := detector h (fits hy)
  simp only [wave_add,exact_cut hm hn hu] at hd
  calc
    _ = (∑ k : ZMod (period U), coeff k (len U y) *
        (wave k (code U m) * wave k (code U n))) * ((a m * i.2 m)*(b n * i.2 n)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intros
      unfold twistCode
      ring
    _ = _ := by rw [hd]; split <;> simp

theorem expand {U y : ℕ} (hy : y ≤ U) {s t : Finset ℕ}
    (hs : ∀ m ∈ s, 0 < m) (ht : ∀ n ∈ t, 0 < n)
    (hu : ∀ m ∈ s, ∀ n ∈ t, m*n ≤ U) (a b : ℕ → ℂ) (i : Index) :
    block s t a b i y = ∑ k : ZMod (period U), coeff k (len U y) *
      (line s (twistCode k a) i * line t (twistCode k b) i) := by
  unfold block line
  simp only [sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun n hn => (term hy (hs m hm) (ht n hn) (hu m hm n hn) a b i).symm

theorem envelope {U X : ℕ} (hX : X ≤ U) {s t : Finset ℕ}
    (hs : ∀ m ∈ s, 0 < m) (ht : ∀ n ∈ t, 0 < n)
    (hu : ∀ m ∈ s, ∀ n ∈ t, m*n ≤ U) (a b : ℕ → ℂ) (i : Index) :
    maximal X s t a b i ≤ ∑ k : ZMod (period U), maj k *
      (‖line s (twistCode k a) i‖ * ‖line t (twistCode k b) i‖) := by
  apply sup'_le
  intro y hy
  have h : y ≤ U := (Nat.le_of_lt_succ (mem_range.mp hy)).trans hX
  rw [expand h hs ht hu]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (coeff_le k (fits h)) (by positivity)

/-- Each character has its own sharp cutoff. No independence assumption on conductors. -/
theorem mean {Q M N X : ℕ} (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N)
    (hx : X ≤ M*N) {s t : Finset ℕ} (hs : ∀ m ∈ s, 0 < m ∧ m ≤ M)
    (ht : ∀ n ∈ t, 0 < n ∧ n ≤ N) (a b : ℕ → ℂ) :
    (∑ i ∈ family Q, wt i * maximal X s t a b i) ≤
      loss (M*N) * Real.sqrt (budget Q M s a * budget Q N t b) := by
  have hu := fun m hm' n hn' => Nat.mul_le_mul (hs m hm').2 (ht n hn').2
  have he := envelope hx (fun m h => (hs m h).1) (fun n h => (ht n h).1) hu a b
  refine (sum_le_sum (s:=family Q) fun i _ => mul_le_mul_of_nonneg_left (he i)
    (wt_nonneg i)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total (period (M*N))) (Real.sqrt_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  simp_rw [mul_left_comm (wt _) (maj k),← mul_sum]
  have hh := rectangle hq hm hn (fun m h => (hs m h).2) (fun n h => (ht n h).2)
    (twistCode k a) (twistCode k b)
  rw [twist_budget,twist_budget] at hh
  exact mul_le_mul_of_nonneg_left hh (maj_nonneg k)

theorem clip (U X : ℕ) {s t : Finset ℕ} (hu : ∀ m ∈ s, ∀ n ∈ t, m*n ≤ U)
    (a b : ℕ → ℂ) (i : Index) : maximal X s t a b i ≤ maximal (min X U) s t a b i := by
  apply sup'_le
  intro y hy
  have he : block s t a b i y = block s t a b i (min y U) := by
    unfold block
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    simp only [le_min_iff,hu m hm n hn,and_true]
  rw [he]
  apply le_sup' (fun z => ‖block s t a b i z‖)
  exact mem_range.mpr (Nat.lt_succ_of_le
    (min_le_min (Nat.le_of_lt_succ (mem_range.mp hy)) le_rfl))

theorem loss_le {U : ℕ} (hu : 0 < U) : loss U ≤ 4 + 2*Real.log U := by
  have hp : (0:ℝ) < period U := by exact_mod_cast NeZero.pos (period U)
  have he : (period U:ℝ) ≤ 3*(U:ℝ)^2 := by
    unfold period
    push_cast
    nlinarith [show (1:ℝ) ≤ U by exact_mod_cast hu]
  have hh := Real.log_le_log hp he
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  push_cast at hh
  unfold loss
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem all_cutoffs {Q M N : ℕ} (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N)
    (X : ℕ) {s t : Finset ℕ} (hs : ∀ m ∈ s, 0 < m ∧ m ≤ M)
    (ht : ∀ n ∈ t, 0 < n ∧ n ≤ N) (a b : ℕ → ℂ) :
    (∑ i ∈ family Q, wt i * maximal X s t a b i) ≤
      (4 + 2*Real.log ((M:ℝ)*N)) * Real.sqrt (budget Q M s a * budget Q N t b) := by
  have hu := fun m hm' n hn' => Nat.mul_le_mul (hs m hm').2 (ht n hn').2
  have hc := clip (M*N) X hu a b
  refine (sum_le_sum (s:=family Q) fun i _ => mul_le_mul_of_nonneg_left (hc i)
    (wt_nonneg i)).trans ((mean hq hm hn (min_le_right X (M*N)) hs ht a b).trans ?_)
  rw [← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (loss_le (Nat.mul_pos hm hn)) (Real.sqrt_nonneg _)

end

#print axioms twist_budget
#print axioms term
#print axioms expand
#print axioms envelope
#print axioms mean
#print axioms clip
#print axioms loss_le
#print axioms all_cutoffs
end GoldbachZfcReduction.VaughanBilinear
