import ShortIntegral
import Paper7Progressions

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7ShortTransfer
noncomputable section
open Finset Real ShortBoxes ShortProjection ShortIntegral Paper7Cut
open ArithmeticFunction (moebius vonMangoldt)

def coeff (m : ℕ) : ℝ := (moebius m : ℝ) * log m

def localEnergy (X H : ℕ) (α : ℝ) : ℝ :=
  (1/(H:ℝ)) * ∫ x in (-(H:ℝ)/2)..((X:ℝ)+3*H/2),
    ‖∑ m ∈ (Icc 2 (X+H)).filter (fun m : ℕ => |(m:ℝ)-x| ≤ (H:ℝ)/2),
      ((coeff m):ℂ) * ReflectionWave.phase (m*α)‖^2

def supremum (X H : ℕ) : ℝ := sSup (localEnergy X H '' Set.Icc 0 1)

theorem energy_eq (X H : ℕ) (α : ℝ) :
    localEnergy X H α = ShortTransfer.spec (Icc 2 (X+H)) (X+H) H coeff α/H := by
  rw [localEnergy,← ShortIntegral.integral,
    show ((X+H:ℕ):ℝ)+H/2 = X+3*(H:ℝ)/2 by push_cast; ring,
    div_mul_eq_mul_div,one_mul]
  rfl

theorem static_formula {k M : ℕ} (hk : 2 ≤ k) (hu : k ≤ M) :
    output (Icc 1 M) (Icc 2 M) vonMangoldt coeff k = -S2 k 1 (k-2) := by
  have hs : (Icc 1 (k-2)).filter (fun n => Nat.ModEq 1 n k) = Icc 1 (k-2) := by
    ext n
    simp only [mem_filter,and_iff_left_iff_imp]
    exact fun _ => Nat.modEq_one
  rw [S2,hs,← sum_neg_distrib,output]
  have hi : Icc 1 (k-2) ⊆ Icc 1 M := Icc_subset_Icc le_rfl (by omega)
  rw [← sum_subset hi]
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_Icc] at hn
    rw [sum_eq_single_of_mem (k-n) (mem_Icc.mpr ⟨by omega,by omega⟩),
      if_pos (by omega : k=n+(k-n)),Nat.div_one,weight,mul_neg,neg_neg]
    · rfl
    · intro m _ hm
      rw [if_neg (by omega : k ≠ n+m)]
  · intro n hn hn'
    rw [mem_Icc] at hn hn'
    rw [sum_eq_zero,mul_zero]
    intro m hm
    rw [mem_Icc] at hm
    rw [if_neg (by omega : k ≠ n+m)]

theorem left {X : ℕ} (hx : 2 ≤ X) (H : ℕ) :
    (∑ h ∈ Icc 0 H, |S2 (X+h) 1 (X+h-2)|^2) =
    ∑ k ∈ Icc X (X+H), (output (Icc 1 (X+H)) (Icc 2 (X+H)) vonMangoldt coeff k)^2 := by
  refine sum_bij' (fun h _ => X+h) (fun k _ => k-X) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    dsimp only
    rw [mem_Icc] at hh ⊢
    omega
  · intro k hk
    dsimp only
    rw [mem_Icc] at hk ⊢
    omega
  · intro h _
    dsimp only
    omega
  · intro k hk
    dsimp only
    rw [mem_Icc] at hk
    omega
  · intro h hh
    rw [mem_Icc] at hh
    dsimp only
    rw [static_formula (by omega) (by omega),neg_sq,sq_abs]

/-- The maximum is attained, including for H = 1. -/
theorem peak {X H : ℕ} (hh : 0 < H) :
    ∃ α ∈ Set.Icc (0:ℝ) 1, supremum X H = localEnergy X H α ∧
      0 ≤ supremum X H ∧
      (∑ k ∈ Icc X (X+H), (output (Icc 1 (X+H)) (Icc 2 (X+H)) vonMangoldt coeff k)^2) ≤
      2 * (∑ n ∈ Icc 1 (X+H), (vonMangoldt n)^2) * supremum X H := by
  obtain ⟨α,hα,hmax,hb⟩ := ShortTransfer.maximum
    (s:=Icc 2 (X+H)) (M:=X+H) (fun m hm => (mem_Icc.mp hm).2)
    (Icc 1 (X+H)) X hh vonMangoldt coeff
  have he : IsGreatest (localEnergy X H '' Set.Icc 0 1) (localEnergy X H α) := by
    refine ⟨⟨α,hα,rfl⟩,?_⟩
    rintro _ ⟨β,hβ,rfl⟩
    rw [energy_eq,energy_eq]
    exact div_le_div_of_nonneg_right (hmax β hβ) (by positivity)
  have hd : supremum X H = localEnergy X H α := he.csSup_eq
  refine ⟨α,hα,hd,?_⟩
  rw [hd,energy_eq]
  exact ⟨div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity),hb⟩

theorem improved {X H : ℕ} (hx : 2 ≤ X) (hh : 0 < H) :
    (∑ h ∈ Icc 0 H, |S2 (X+h) 1 (X+h-2)|^2) ≤
      2 * (∑ n ∈ Icc 1 (X+H), (vonMangoldt n)^2) * supremum X H := by
  rw [left hx H]
  obtain ⟨_,_,_,_,hb⟩ := peak (X:=X) hh
  exact hb

theorem transfer {X H : ℕ} (hx : 2 ≤ X) (hh : 0 < H) :
    (∑ h ∈ Icc 0 H, |S2 (X+h) 1 (X+h-2)|^2) ≤
      π^4/8 * (∑ n ∈ Icc 1 (X+H), (vonMangoldt n)^2) * supremum X H := by
  obtain ⟨_,_,_,h,_⟩ := peak (X:=X) hh
  refine (improved hx hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)) h)
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.two_le_pi 4]

end

#print axioms energy_eq
#print axioms static_formula
#print axioms left
#print axioms peak
#print axioms improved
#print axioms transfer
end GoldbachZfcReduction.Paper7ShortTransfer
