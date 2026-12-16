import PowerLift
import PowerLengths

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerPenalty
noncomputable section
open Filter Finset Real Paper7PrimeRows PowerLengths PowerLift PowerReciprocal
open PowerWindow SquareScales CollarPower UniformTransfer

def pairSum (X Y : ℕ) := ∑ p ∈ active X Y, full X Y p
def primeSum (X Y : ℕ) := ∑ p ∈ active X Y, inner X Y p

theorem large_sqrt :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ p ∈ active X (cut X ε), (log X)^2 ≤ (Nat.sqrt (stop X p):ℝ) := by
  filter_upwards [geometry,margin 4 (1/3) (by norm_num),window] with X h hm hw
  intro ε h0 h1 p hp
  have hh := (h ε h0 h1).1
  have hv := (bounds hp).2.2.1
  have hu : root X (1/3) ≤ stop X p :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (hh.trans_lt hv))
  have hl : 12 ≤ log X := (hw ε h0 h1).1.big
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast] at hm
  have hs : (log X)^4 ≤ (stop X p:ℝ)/2 := hm.trans (by linarith)
  have hs' : ((log X)^2+1)^2 ≤ (stop X p:ℝ) := by
    have ht : 4 ≤ (log X)^2 := by nlinarith
    nlinarith only [ht,hs,sq_nonneg ((log X)^2-2)]
  have hf : (stop X p:ℝ) < ((Nat.sqrt (stop X p):ℝ)+1)^2 := by
    exact_mod_cast (lt_of_not_ge (fun h => Nat.not_succ_le_self (Nat.sqrt (stop X p))
      (Nat.le_sqrt'.mpr h)) : stop X p < (Nat.sqrt (stop X p)+1)^2)
  have hn := le_of_sq_le_sq (hs'.trans hf.le) (by positivity : (0:ℝ) ≤ (Nat.sqrt (stop X p):ℝ)+1)
  linarith only [hn]

theorem powers_bound :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      0 ≤ pairSum X Y - primeSum X Y ∧ pairSum X Y - primeSum X Y ≤ 448*X/log X := by
  filter_upwards [large_sqrt,window,PowerReciprocal.bounded] with X h hw hb
  intro ε h0 h1 Y
  have hg := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  rw [pairSum,primeSum,← sum_sub_distrib]
  refine ⟨sum_nonneg fun p hp => (powers hp).1,?_⟩
  have ht : ∑ p ∈ active X Y, mult p * (stop X p:ℝ) ≤ X*56 :=
    (scale_sum X Y).trans (mul_le_mul_of_nonneg_left (hb ε h0 h1) (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 8/log X by positivity)
  apply le_trans _ (he.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hs := h ε h0 h1 p hp
  have hv : ((Nat.sqrt (stop X p):ℝ))^2 ≤ stop X p := by
    exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (stop X p)))
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (bounds hp).2.1.two_le
  have hm : 1 ≤ mult p := by rw [mult,le_div_iff₀ (by linarith)]; linarith
  apply (powers hp).2.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  change 8*(Nat.sqrt (stop X p):ℝ)*log X*log X ≤ _
  linarith only [hv,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (stop X p))),
    le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (stop X p)) hm]

theorem comparison :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |value X ε - pairSum X (cut X ε)| ≤ 448*X/log X := by
  filter_upwards [approximation 1,powers_bound,window] with X ha hp hw
  intro ε h0 h1
  have hl : 0 < log X := by linarith [(hw ε h0 h1).1.big]
  have hL : total X ε ≤ primeSum X (cut X ε) :=
    sum_le_sum (fun p _ => PowerLift.lower X (cut X ε) p)
  have hU : primeSum X (cut X ε) ≤ value X ε := PowerLift.upper X _
  obtain ⟨h2,h3⟩ := hp ε h0 h1
  have hh := (ha ε h0 h1).2
  rw [scale,rpow_one] at hh
  rw [abs_le]
  simp only [div_eq_mul_inv] at h3 hh ⊢
  constructor <;> linarith only [hh,h2,h3,hU,hL,show 0 ≤ (X:ℝ)*(log X)⁻¹ by positivity]

end

#print axioms large_sqrt
#print axioms powers_bound
#print axioms comparison
end GoldbachZfcReduction.PowerPenalty
