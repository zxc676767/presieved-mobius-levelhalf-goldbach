import VaughanBands

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanProduct
noncomputable section
open Finset Real VaughanSieve VaughanDivisors VaughanIdentity
def K : ℝ := 1+2*(4*π)
theorem kpos : 0 < K := by unfold K; positivity

theorem algebra {a q x m n k : ℝ}
    (ha : 0 < a) (hq : a ≤ q) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hh : q*a ≤ √x) (hm : m*a^2 ≤ 2*x) (hn : n*a^2 ≤ 2*x) (hp : m*n ≤ 2*x) :
    a^2 * ((q^2+k*m)*(q^2+k*n)) ≤ (1+2*k)^2*x*q^2 := by
  have h0 : (q*a)^2 ≤ x := (pow_le_pow_left₀ (by have := ha.trans_le hq; positivity)
    hh 2).trans (sq_sqrt hx).le
  have h1 := mul_le_mul_of_nonneg_right h0 (sq_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ k*q^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ k*q^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hp (show 0 ≤ k^2*a^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hq 2)
    (show 0 ≤ 2*k^2*x by positivity)
  have h6 : 0 ≤ 2*k^2*x*q^2 := by positivity
  linarith only [h1,h2,h3,h4,h5,h6]

theorem expenses {A : ℝ} {Q M N D X : ℕ}
    (ha : 0 < A) (hq : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D)
    (hm : M*D ≤ 2*X) (hn : N*D ≤ 2*X) (hp : M*N ≤ 2*X) :
    A^2*(cost Q M * cost Q N) ≤ K^2 * X * (Q:ℝ)^2 := by
  have hb : ∀ d : ℕ, d*D ≤ 2*X → (d:ℝ)*A^2 ≤ 2*X := by
    intro d h
    exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans (by exact_mod_cast h)
  exact algebra ha hq (Nat.cast_nonneg _) (by positivity) hu (hb M hm) (hb N hn)
    (by exact_mod_cast hp)

theorem energies {X M N : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 M)
    (hl : 1 ≤ log X) (hm : M ≤ X) (hn : N ≤ X) (hp : M*N ≤ 2*X) (D : ℕ) :
    energy s (c (longMu D)) * energy (Icc 1 N) (c (longLambda D)) ≤
      16 * X * (log X)^6 := by
  have h0 : 0 ≤ log X := by linarith
  have h1 : H M ≤ 2 * log X := (hmono hm).trans (by unfold H; linarith)
  have h2 : log N ≤ log X := by
    have := hmono hn
    unfold H at this
    linarith
  have h3 : (M:ℝ)*N ≤ 2*X := by exact_mod_cast hp
  have h4 := hpos M
  have h5 := log_natCast_nonneg N
  calc
    _ ≤ ((M:ℝ)*H M^3) * (N*(log N)^2) :=
      mul_le_mul (left hs D) (right N D) (by unfold energy; positivity) (by positivity)
    _ ≤ ((M:ℝ)*(2*log X)^3) * (N*(log X)^2) := by gcongr
    _ = 8*((M:ℝ)*N)*(log X)^5 := by ring
    _ ≤ 8*(2*(X:ℝ))*(log X)^6 := by gcongr <;> first | exact hl | norm_num
    _ = _ := by ring

theorem product_bound {A : ℝ} {Q M N D X : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Icc 1 M) (hl : 1 ≤ log X) (hm : M ≤ X) (hn : N ≤ X)
    (ha : 0 < A) (hq : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D)
    (hw : M*D ≤ 2*X) (hh : N*D ≤ 2*X) (hp : M*N ≤ 2*X) :
    √(budget Q M s (c (longMu D)) * budget Q N (Icc 1 N) (c (longLambda D))) ≤
      4*K*(X/A)*Q*(log X)^3 := by
  have hk := kpos
  have h0 : 0 ≤ log X := by linarith
  have h1 := expenses ha hq hu hd hw hh hp
  have h2 := energies hs hl hm hn hp D
  have h3 := mul_le_mul h1 h2 (by unfold energy; positivity) (by positivity)
  apply (sqrt_le_left (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < A^2 by positivity)
  unfold budget
  refine le_trans (b:=(A^2*(cost Q M * cost Q N)) * (energy s (c (longMu D)) *
    energy (Icc 1 N) (c (longLambda D)))) (by apply le_of_eq; ring) ?_
  refine h3.trans ?_
  apply le_of_eq
  field_simp
  ring

end

#print axioms kpos
#print axioms algebra
#print axioms expenses
#print axioms energies
#print axioms product_bound
end GoldbachZfcReduction.VaughanProduct
