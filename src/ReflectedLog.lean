import DeletionObstruction

/- Uniform prefix errors control the logarithm lost by reflection near X. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ReflectedLog
noncomputable section
open Filter Finset UniformTransfer ModThree LogMoment PrefixPNT
open ArithmeticFunction (vonMangoldt)

theorem uniform (hp : PNT) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ t ≤ X, |err t| ≤ C*scale X 1 := by
  obtain ⟨B,hb,hB⟩ := hp 1 (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hB.and (absorb 1))
  let K := ∑ t ∈ Icc 0 N, |err t|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K+2*B,by positivity,?_⟩
  filter_upwards [absorb 1] with X h
  obtain ⟨h9,hl,_⟩ := h
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hx' : 0 < Real.log X := by linarith
  intro t ht
  by_cases hn : N ≤ t
  · obtain ⟨he,h1,h2,_⟩ := hN t hn
    have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have ht0 : 0 < Real.log t := by linarith
    have h3 := Real.log_le_sub_one_of_pos (div_pos hx ht')
    rw [Real.log_div hx.ne' ht'.ne',le_sub_iff_add_le,le_div_iff₀ ht'] at h3
    have h4 : (t:ℝ)*Real.log X ≤ 2*X*Real.log t := by
      have h5 : (t:ℝ) ≤ X := by exact_mod_cast ht
      nlinarith [mul_le_mul_of_nonneg_right h5 ht0.le]
    have hh : scale t 1 ≤ 2 * scale X 1 := by
      rw [scale,scale,Real.rpow_one,Real.rpow_one,← mul_div_assoc,div_le_div_iff₀ ht0 hx']
      exact h4
    apply (he.trans (mul_le_mul_of_nonneg_left hh hb)).trans
    rw [← mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) (by unfold scale; positivity)
  · have hv : |err t| ≤ K := single_le_sum (f:=fun i => |err i|) (s:=Icc 0 N) (fun _ _ => abs_nonneg _)
      (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h1 : 1 ≤ scale X 1 := by
      rw [scale,Real.rpow_one,le_div_iff₀ hx']
      linarith [Real.log_le_sub_one_of_pos hx]
    exact (hv.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*B))).trans
      (le_mul_of_one_le_right (by positivity) h1)

def reflected (X m : ℕ) := vonMangoldt (X-m)

theorem segment {X t : ℕ} (ht : t < X) :
    partialSum (reflected X) t = psi (X-1) - psi (X-1-t) := by
  rw [psi,psi,← sum_sdiff_eq_sub (Icc_subset_Icc_right (Nat.sub_le (X-1) t))]
  apply sum_bij' (fun i _ => X-i) (fun i _ => X-i)
  · intro i hi; simp only [mem_sdiff,mem_Icc] at *; omega
  · intro i hi; simp only [mem_sdiff,mem_Icc] at *; omega
  · intro i hi; simp only [mem_Icc] at *; omega
  · intro i hi; simp only [mem_sdiff,mem_Icc] at *; omega
  · intro i _; rfl

theorem bound {X : ℕ} {E : ℝ} (hx : 1 ≤ X) (h : ∀ i ≤ X, |err i| ≤ E) :
    -drift (reflected X) X ≤ X+2*E*Real.log X := by
  suffices ∀ t : ℕ, 1 ≤ t → t ≤ X → -drift (reflected X) t ≤ t+2*E*Real.log t from
    this X hx le_rfl
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => simp [drift,partialSum,moment]
  | succ t ht ih =>
    intro hg
    have hv := ih (by omega)
    have hh : partialSum (reflected X) t ≤ t+2*E := by
      rw [segment hg]
      have h1 := (abs_le.mp (h (X-1) (by omega))).2
      have h2 := (abs_le.mp (h (X-1-t) (by omega))).1
      unfold err at h1 h2
      rw [Nat.cast_sub (by omega : t ≤ X-1)] at h2
      linarith
    have hp : (0:ℝ) < t := by exact_mod_cast ht
    have dq := Real.log_le_log hp (by exact_mod_cast Nat.le_succ t :
      (t:ℝ) ≤ (↑(t+1:ℕ):ℝ))
    have he := Real.log_le_sub_one_of_pos
      (div_pos (show (0:ℝ) < (↑(t+1:ℕ):ℝ) by positivity) hp)
    rw [Real.log_div (by positivity) hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at he
    have h3 := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr dq)
    have h4 := increment (reflected X) t
    have h5 : (↑(t+1:ℕ):ℝ) = t+1 := Nat.cast_succ _
    linarith only [hv,he,h3,h4,h5]

end

#print axioms uniform
#print axioms segment
#print axioms bound
end GoldbachZfcReduction.ReflectedLog
