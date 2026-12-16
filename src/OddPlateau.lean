import OddPackets

set_option autoImplicit false
namespace GoldbachZfcReduction.OddPlateau
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales
open scoped ComplexConjugate Classical

variable {A : ℝ} {N M : ℕ}

theorem monotone_level (ha : 0 < A) {u v : ℕ} (hu : 1 ≤ u) (h : u ≤ v) :
    MovingScale.level u A ≤ MovingScale.level v A := by
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Real.log_natCast_nonneg u)
    (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast h)) (by linarith)

theorem flat (f : ℕ → ℕ) (h1 : 1 ≤ f 0) (h2 : f M ≤ M) :
    ∃ j < M, f (j+1) ≤ f j := by
  by_contra! h
  have hi : ∀ j ≤ M, j+1 ≤ f j := by
    intro j
    induction j with
    | zero => exact fun _ => h1
    | succ k ih =>
      intro hk
      have := h k (by omega)
      have := ih (by omega)
      omega
  exact (Nat.not_succ_le_self M) ((hi M le_rfl).trans h2)

theorem small (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (MovingScale.level (2*N) A)^9 ≤ Nat.sqrt N := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (margin (MovingScale.index A*9) (1/2) (by norm_num))
  filter_upwards [eventually_ge_atTop n,absorb A] with N hN hx
  have ht := hn (2*N) (by omega)
  have hl : 1 ≤ Real.log (↑(2*N:ℕ):ℝ) := hx.2.1.trans (Real.log_le_log
    (by exact_mod_cast (show 0 < N by have := hx.1; omega)) (by exact_mod_cast (by omega : N ≤ 2*N)))
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (MovingScale.levels ha hl).2 9
  unfold root at ht
  rw [← Real.sqrt_eq_rpow,Real.rpow_mul (by linarith : 0 ≤ Real.log (↑(2*N:ℕ):ℝ)),
    show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  apply Nat.le_sqrt'.mpr
  have hh := h.trans ht
  have hh2 := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat] at hh2
  exact_mod_cast (show ((MovingScale.level (2*N) A:ℝ)^9)^2 ≤ N by
    linarith [Nat.cast_nonneg (α:=ℝ) N])

theorem locate (ha : 0 < A) (hN : 64 ≤ N) (hl : 1 ≤ Real.log N)
    (hm : MovingScale.level (2*N) A = M) (hs : M^9 ≤ Nat.sqrt N) :
    ∃ s D : ℕ, MovingScale.level N A ≤ D ∧ D ≤ M ∧
    ∀ j ∈ range (M^6), let X := 2*(s+j)
                       N+2 ≤ X ∧ X ≤ 2*N ∧ X ≤ N+4+2*M^7 ∧ MovingScale.level X A = D := by
  have he := monotone_level ha (by omega : 1 ≤ N) (by omega : N ≤ 2*N)
  rw [hm] at he
  have hM := (MovingScale.levels ha hl).1.trans he
  have h7 := (pow_le_pow_right₀ hM (by decide : 7 ≤ 9)).trans hs
  have h8 := Nat.le_sqrt'.mp h7
  have h9 : 4+2*M^7 ≤ N := by
    by_cases hh : M^7 ≤ 4
    · omega
    · nlinarith
  let a := N/2+2
  let f (j : ℕ) := MovingScale.level (2*(a+j*M^6)) A
  have ha' : N+2 ≤ 2*a := by unfold a; omega
  have hf : 1 ≤ f 0 := by
    simp only [f,zero_mul,add_zero]
    exact (MovingScale.levels ha hl).1.trans (monotone_level ha (by omega) (by omega))
  have hh : f M ≤ M := by
    unfold f
    apply le_trans _ hm.le
    apply monotone_level ha (by omega)
    rw [← pow_succ',show (6:ℕ)+1=7 by decide]
    unfold a
    omega
  obtain ⟨i,hi,hf'⟩ := flat f hf hh
  have hi' := Nat.mul_le_mul_right (M^6) (show i+1 ≤ M by omega)
  rw [Nat.add_mul,one_mul,← pow_succ',show (6:ℕ)+1=7 by decide] at hi'
  have hb : 2*(a+i*M^6) ≤ 2*N := by unfold a; omega
  have hz : f i ≤ M := by
    exact (monotone_level ha (by omega : 1 ≤ 2*(a+i*M^6)) hb).trans_eq hm
  refine ⟨a+i*M^6,f i,monotone_level ha (by omega) (by omega),hz,?_⟩
  intro j hj
  have hj' := mem_range.mp hj
  dsimp only
  have hu : 2*(a+i*M^6+j) ≤ N+4+2*M^7 := by unfold a; omega
  refine ⟨by omega,by omega,hu,le_antisymm (le_trans ?_ hf') ?_⟩
  · unfold f
    rw [Nat.add_mul,one_mul]
    exact monotone_level ha (by omega) (by omega)
  · exact monotone_level ha (by omega) (by omega)

end

#print axioms monotone_level
#print axioms flat
#print axioms small
#print axioms locate
end GoldbachZfcReduction.OddPlateau
