import RoughRange

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughLevels
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower PowerWindow
open SquareScales QuarterRange RoughRange UniformTransfer

def limit (N : ℕ) (A : ℝ) := ⌊√N/(log N)^(A+1+8)⌋₊

theorem cube {X p : ℕ} (h : ⌊root X (1/3)⌋₊ < p) : X < p^3 := by
  have ht : root X (1/3) < (p:ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)
  have he : root X (1/3)^3 = (X:ℝ) := by
    rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hv := pow_lt_pow_left₀ ht (by unfold root; positivity) (by decide : (3:ℕ) ≠ 0)
  rw [he] at hv
  exact_mod_cast hv

theorem maximum {X p N : ℕ} {A : ℝ} (ha : 0 < A)
    (h : ⌊root X (1/3)⌋₊ < p) (hn : p*N ≤ X) (hl : 1 ≤ log N) :
    limit N A < p ∧ limit N A ≤ N ∧ (limit N A:ℝ) ≤ √N/(log N)^(A+1+8) := by
  have ht : N < p^2 := by
    by_contra! hh
    have hu := (Nat.mul_le_mul_left p hh).trans hn
    have hx := cube h
    rw [show p^3 = p*p^2 by ring] at hx
    omega
  have hp : 0 < log N := by linarith
  have he : (limit N A:ℝ) ≤ √N/(log N)^(A+1+8) := Nat.floor_le (by positivity)
  have hh := he.trans (div_le_self (sqrt_nonneg _) (one_le_rpow hl (by linarith)))
  have hk : (limit N A)^2 ≤ N := by
    have hv := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hv
    exact_mod_cast hv
  refine ⟨?_,(Nat.le_sqrt'.mpr hk).trans (Nat.sqrt_le_self N),he⟩
  by_contra! hu
  exact not_le_of_gt ht ((Nat.pow_le_pow_left hu 2).trans hk)

theorem available {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ p ∈ active X (cut X ε),
      ∀ N : ℕ, cut X ε ≤ N → N ≤ stop X p →
        start X ≤ limit N A ∧ limit N A < p ∧ limit N A ≤ N ∧
        (limit N A:ℝ) ≤ √N/(log N)^(A+1+8) := by
  filter_upwards [geometry,window,exists_cut,margin (A+1+8) (1/40) (by norm_num)] with X hg hw hc hm
  intro ε h0 h1 p hp N hn hu
  have h := (hw ε h0 h1).1
  have hb := bounds hp
  have hx := (Nat.mul_le_mul_left p hu).trans hb.2.2.2.1
  have ht : N ≤ X := hu.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hv := h.wide.trans (log_le_log (by exact_mod_cast (show 0 < cut X ε by linarith [h.low]))
    (by exact_mod_cast hn : (cut X ε:ℝ) ≤ N))
  have hl : 1 ≤ log N := by linarith [h.big]
  have hd := maximum ha ((hg ε h0 h1).1.trans_lt hb.1) hx hl
  have hs : (start X:ℝ) ≤ √N/(log N)^(A+1+8) := sized (b:=A+1+8) (by linarith) h hm hc hn ht
  exact ⟨Nat.le_floor hs,hd⟩

end

#print axioms cube
#print axioms maximum
#print axioms available
end GoldbachZfcReduction.RoughLevels
