import PowerLogMass

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerAbel
noncomputable section
open Finset Real

def invLog (k : ℕ) := (log k)⁻¹
def error (f : ℕ → ℝ) (Y n : ℕ) := (∑ k ∈ Ioc Y n, f k) - (log n-log Y)
def rem (f : ℕ → ℝ) (Y n : ℕ) :=
  (∑ k ∈ Ioc Y n, f k*invLog k) - (log (log n)-log (log Y)) - error f Y n * invLog n

theorem log_step {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    (y-x)*y⁻¹ ≤ log y-log x ∧ log y-log x ≤ (y-x)*x⁻¹ := by
  have hy := hx.trans_le h
  have h1 := log_le_sub_one_of_pos (div_pos hx hy)
  have h2 := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne',div_sub_one hy.ne',div_eq_mul_inv] at h1
  rw [log_div hy.ne' hx.ne',div_sub_one hx.ne',div_eq_mul_inv] at h2
  exact ⟨by linarith,h2⟩

theorem step {n : ℕ} (hn : 2 ≤ n) :
    invLog (n+1) ≤ invLog n ∧
    |(log (n+1:ℕ)-log n)*invLog (n+1)-(log (log (n+1:ℕ))-log (log n))| ≤
      invLog n-invLog (n+1) := by
  have hx : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := log_pos hx
  have hh := log_le_log hp (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ))
  have hv : invLog (n+1) ≤ invLog n := by simpa [one_div,invLog] using one_div_le_one_div_of_le hl hh
  have hs := (log_step hp (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ))).2
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul] at hs
  have ht : log (n+1:ℕ) - log n ≤ 1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hs.trans (inv_le_one_of_one_le₀ hx.le)
  have h := log_step hl hh
  refine ⟨hv,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold invLog at *
    linarith only [h.2,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv)]
  · unfold invLog at *
    linarith only [h.1,hv]

theorem shift (f : ℕ → ℝ) {n Y : ℕ} (hn : Y ≤ n) :
    rem f Y (n+1) = rem f Y n + error f Y n*(invLog n-invLog (n+1)) +
      ((log (n+1:ℕ)-log n)*invLog (n+1)-(log (log (n+1:ℕ))-log (log n))) := by
  have he : Ioc Y (n+1) = insert (n+1) (Ioc Y n) := by ext; simp; omega
  simp only [rem,error,he,sum_insert (by simp : n+1 ∉ Ioc Y n)]
  ring

theorem compare {f : ℕ → ℝ} {B : ℝ} {Y E : ℕ} (hy : 2 ≤ Y) (he : Y ≤ E)
    (hf : ∀ n : ℕ, Y ≤ n → n ≤ E → |error f Y n| ≤ B) :
    |(∑ k ∈ Ioc Y E, f k*invLog k) - (log (log E)-log (log Y))| ≤ (B+1)*invLog Y := by
  have hu (n : ℕ) (h : Y ≤ n) (he' : n ≤ E) : |rem f Y n| ≤ (B+1)*(invLog Y-invLog n) := by
    induction n, h using Nat.le_induction with
    | base => simp [rem,error]
    | succ n hn ih =>
      have hl : n ≤ E := by omega
      obtain ⟨h1,h2⟩ := step (hy.trans hn)
      rw [shift f hn]
      apply (abs_add_le _ _).trans
      apply (add_le_add (abs_add_le _ _) h2).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith only [ih hl,mul_le_mul_of_nonneg_right (hf n hn hl) (sub_nonneg.mpr h1)]
  have hs := hu E he le_rfl
  have h1 : 0 ≤ invLog E := inv_nonneg.mpr (log_natCast_nonneg E)
  have h2 := mul_le_mul_of_nonneg_right (hf E he le_rfl) h1
  unfold rem at hs
  have h3 := abs_le.mp hs
  have h4 := abs_le.mp (show |error f Y E * invLog E| ≤ B * invLog E by
    rw [abs_mul,abs_of_nonneg h1]; exact h2)
  rw [abs_le]
  constructor <;> linarith

end

#print axioms log_step
#print axioms step
#print axioms shift
#print axioms compare
end GoldbachZfcReduction.PowerAbel
