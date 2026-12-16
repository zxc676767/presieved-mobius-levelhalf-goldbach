import ReversePrime

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseCycle
noncomputable section
open Finset Real Filter Paper7Cut
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X q d M : ℕ}

theorem step (h : 0 < M) (n : ℕ) :
    (if M ∣ n+1 then (1:ℝ) else 0)*M = 1 + ↑(n%M) - ↑((n+1)%M) := by
  have hh := Nat.mod_lt n h
  have he : (n+1)%M = (n%M+1)%M := by rw [Nat.mod_add_mod]
  by_cases hs : n%M+1 < M
  · rw [Nat.mod_eq_of_lt hs] at he
    have hz : ¬ M ∣ n+1 := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
    rw [if_neg hz,he,Nat.cast_add,Nat.cast_one]; ring
  have ht : n%M+1 = M := by omega
  rw [ht,Nat.mod_self] at he
  rw [if_pos (Nat.dvd_of_mod_eq_zero he),he,Nat.cast_zero]
  have hw : (↑(n%M):ℝ)+1 = M := by exact_mod_cast ht
  linarith

theorem count (h : 0 < M) (r N : ℕ) :
    |(∑ b ∈ Ioc 0 N, if Nat.ModEq M b r then (1:ℝ) else 0) - N*(M:ℝ)⁻¹| ≤ 1 := by
  let s := M-r%M
  have hs : Nat.ModEq M (s+r) 0 := by
    apply Nat.ModEq.trans ((Nat.mod_modEq r M).symm.add_left s)
    rw [show s+r%M=M by unfold s;have := Nat.mod_lt r h;omega]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hr (b : ℕ) : Nat.ModEq M b r ↔ M ∣ s+b := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ht => (ht.add_left s).trans hs,fun ht => Nat.ModEq.add_left_cancel' s (ht.trans hs.symm)⟩
  have ht (t : ℕ) :
      (∑ b ∈ Ioc 0 t, if Nat.ModEq M b r then (1:ℝ) else 0)*M =
      t + ↑(s%M) - ↑((s+t)%M) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _),add_mul,ih]
      simp only [hr,← Nat.add_assoc,step h,Nat.cast_add,Nat.cast_one]
      ring
  have hm : (0:ℝ) < M := by exact_mod_cast h
  have hu : (↑(s%M):ℝ) < M := by exact_mod_cast Nat.mod_lt s h
  have hv : (↑((s+N)%M):ℝ) < M := by exact_mod_cast Nat.mod_lt _ h
  have mulAbs (x : ℝ) : |x| * M = |x*M| := by rw [abs_mul,abs_of_pos hm]
  rw [← mul_le_mul_iff_of_pos_right hm,one_mul,mulAbs,
    sub_mul,ht,mul_assoc,inv_mul_cancel₀ hm.ne',abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (s%M),Nat.cast_nonneg (α:=ℝ) ((s+N)%M)]

def ratio (X q d : ℕ) : ℝ :=
  if d.gcd q ∣ X then (↑(d/d.gcd q):ℝ)⁻¹ else 0

theorem solve (hd : 0 < d) (hg : d.gcd q ∣ X) :
    ∃ r, ∀ b : ℕ, Nat.ModEq d (q*b) X ↔ Nat.ModEq (d/d.gcd q) b r := by
  have hh := (Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hg)).property
  obtain ⟨r,hr⟩ := Nat.modEq_zero_iff_dvd.mp hh.2
  have ht := hh.1
  rw [hr] at ht
  refine ⟨r,fun b => ⟨fun h => (h.trans ht.symm).cancel_left_div_gcd hd,fun h => ?_⟩⟩
  have hv := h.mul_left' (d.gcd q)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hv
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right d q
  apply Nat.ModEq.trans _ ht
  conv_lhs => rw [hk,mul_comm (d.gcd q),mul_assoc]
  conv_rhs => rw [hk,mul_comm (d.gcd q),mul_assoc]
  exact hv.mul_left k

theorem discrepancy (hd : 0 < d) {N : ℕ} (hn : q*N < X) :
    |(∑ b ∈ Ioc 0 N, if d ∣ X-q*b then (1:ℝ) else 0) - N*ratio X q d| ≤ 1 := by
  have he : (∑ b ∈ Ioc 0 N, if d ∣ X-q*b then (1:ℝ) else 0) =
      ∑ b ∈ Ioc 0 N, if Nat.ModEq d (q*b) X then (1:ℝ) else 0 := by
    refine sum_congr rfl fun b hb => ?_
    simp only [Nat.modEq_iff_dvd' ((Nat.mul_le_mul_left q (mem_Ioc.mp hb).2).trans hn.le)]
  rw [he,ratio]
  split
  · rename_i hg
    obtain ⟨r,hr⟩ := solve hd hg
    simp_rw [hr]
    exact count (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)) r N
  rename_i hg
  have hv (b : ℕ) : ¬ Nat.ModEq d (q*b) X := by
    intro h
    exact hg ((h.dvd_iff (Nat.gcd_dvd_left d q)).mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _))
  simp [hv]

end

#print axioms step
#print axioms count
#print axioms solve
#print axioms discrepancy
end GoldbachZfcReduction.ReverseCycle
