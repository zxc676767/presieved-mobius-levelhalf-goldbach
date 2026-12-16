import AnchorFinite
import Mathlib.Analysis.PSeries

/- A uniform quarter moment on arbitrary finite sets, also above the target. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.KernelQuarter
noncomputable section
open Finset CoprimeKernel KernelSupport KernelMass SquareScales

def weight (j : ℕ) := 1 / (j:ℝ) ^ (5/4:ℝ)
def total := ∑' j : ℕ, weight j
def expense (z : ℕ × ℕ × ℕ) := weight z.2.1 * weight z.2.2
def term (m n : ℕ) := |H m n / (n:ℝ)| * root n (1/4)

theorem pos (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity
theorem free (z : ℕ × ℕ × ℕ) : 0 ≤ expense z := mul_nonneg (pos _) (pos _)

theorem rescale {n : ℕ} (hn : 0 < n) (m : ℕ) :
    term m n = mass m n / root n (1/4) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : root n (1/4)*root n (1/4) = Real.sqrt n := by
    unfold root
    rw [← Real.rpow_add hp,Real.sqrt_eq_rpow]
    norm_num
  rw [term,mass,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← h,
    eq_div_iff (by unfold root; positivity)]
  ring

theorem rate {b j : ℕ} (hb : 0 < b) (hj : 0 < j) :
    (b:ℝ)⁻¹ * (j:ℝ)⁻¹ / root (b*j) (1/4) = weight b * weight j := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  unfold root weight
  rw [Nat.cast_mul,Real.mul_rpow hb'.le hj'.le,show (5:ℝ)/4 = 1+1/4 by norm_num,
    Real.rpow_add hb',Real.rpow_add hj',Real.rpow_one,Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem majorize {m n : ℕ} {z : ℕ × ℕ × ℕ} (hn : 0 < n)
    (he : index z = n) (hc : mass m n ≤ cost z) : term m n ≤ expense z := by
  obtain ⟨k,b,j⟩ := z
  change b^2*k*j = n at he
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have hj : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have hv : b*j ≤ n := by
    apply Nat.le_of_dvd hn
    exact ⟨b*k,by rw [← he]; ring⟩
  have hu : root (b*j) (1/4) ≤ root n (1/4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv) (by norm_num)
  rw [rescale hn]
  change _ ≤ weight b*weight j
  rw [← rate hb hj]
  apply le_trans (div_le_div_of_nonneg_right hc (by unfold root; positivity : 0 ≤ root n (1/4)))
  exact div_le_div_of_nonneg_left (by unfold cost; dsimp; positivity) (by unfold root; positivity) hu

theorem price (m u : ℕ) :
    (∑ z ∈ box m u, expense z) ≤ ((exceptional m).card:ℝ)*total^2 := by
  have hs : Summable weight := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hh : (∑ j ∈ Icc 1 u, weight j) ≤ total := sum_le_tsum _ (fun j _ => pos j) hs
  calc
    _ = ((exceptional m).card:ℝ)*(∑ j ∈ Icc 1 u, weight j)^2 := by
      simp only [box,expense,sum_product,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,sq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun j _ => pos j) hh 2) (Nat.cast_nonneg _)

theorem bounded {m : ℕ} (hm : 0 < m) (s : Finset ℕ) :
    (∑ n ∈ s, term m n) ≤ ((exceptional m).card:ℝ)*total^2 := by
  let u := s.sup id
  calc
    _ ≤ ∑ n ∈ s, ∑ z ∈ box m u, if index z = n then expense z else 0 := by
      refine sum_le_sum fun n hn => ?_
      by_cases h : n = 0
      · simp only [h,term,Nat.cast_zero,div_zero,abs_zero,zero_mul]
        exact sum_nonneg fun z _ => by split; exact free z; exact le_rfl
      have hp := Nat.pos_of_ne_zero h
      have hu : n ≤ u := le_sup (f:=id) hn
      obtain ⟨z,hz,he,hc⟩ := cover hm (mem_Icc.mpr ⟨hp,hu⟩)
      have ht := single_le_sum (f:=fun y => if index y = n then expense y else 0)
        (fun y (_ : y ∈ box m u) => by dsimp; split; exact free y; exact le_rfl) hz
      exact le_trans (by simpa only [if_pos he] using majorize hp he hc :
        term m n ≤ if index z = n then expense z else 0) ht
    _ ≤ ∑ z ∈ box m u, expense z := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact free z
    _ ≤ _ := price _ _

end

#print axioms pos
#print axioms free
#print axioms rescale
#print axioms rate
#print axioms majorize
#print axioms price
#print axioms bounded
end GoldbachZfcReduction.KernelQuarter
