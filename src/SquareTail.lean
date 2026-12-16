import DivisorTail

/- Bound the actual absolute tail before taking advantage of any sign cancellation. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareTail
noncomputable section
open Finset Paper7Cut WeightedPan BadModulus DivisorTail SquareCoordinates
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg moebius abs_moebius_le_one)

theorem psi_bound {X q : ℕ} (hx : 1 ≤ X) (hq : 0 < q) :
    |psi X q| ≤ (X:ℝ)/q * Real.log X := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  let S := (Icc 1 (X-2)).filter (fun n => q ∣ X-n)
  have hc : S.card ≤ X/q := by
    have hi : Set.InjOn (fun n => X-n) S := by
      intro n hn k hk h
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).2
      have hk' := (mem_Icc.mp (mem_filter.mp hk).1).2
      dsimp at h
      omega
    rw [← card_image_of_injOn hi,← ChebyshevBudget.multiple_count X q hq]
    apply card_le_card
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have h := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩,(mem_filter.mp hn).2⟩
  rw [psi,← sum_filter]
  have he : 0 ≤ ∑ n ∈ S, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_of_nonneg he]
  apply le_trans (b := ∑ _n ∈ S, Real.log X)
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact ProperMass.log_bound hn1 (hn2.trans (Nat.sub_le _ _))
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  rw [le_div_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)]
  exact_mod_cast (Nat.mul_le_mul_right q hc).trans (Nat.div_mul_le_self X q)

theorem coeff {X d : ℕ} (hd : 1 ≤ d) (hu : d ≤ X) (a : ℕ) :
    |(moebius a:ℝ)*weight d| ≤ Real.log X := by
  rw [abs_mul]
  have hm : |(moebius a:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=a))
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (weight_bound hd hu)

theorem majorize {a Y : ℕ} (f : ℕ × ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ b ∈ Icc 1 Y, 0 ≤ g b)
    (he : ∀ z ∈ indexes a Y, |f z| ≤ g z.2) :
    |∑ z ∈ indexes a Y, f z| ≤ tau a * ∑ b ∈ Icc 1 Y, g b := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum he).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun z : ℕ × ℕ => z.2.Coprime a ∧ z.2*z.1 ≤ Y) (a.divisors ×ˢ Icc 1 Y))
    (fun z h _ => hg z.2 (mem_product.mp h).2))
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,tau,le_refl]

theorem one_block {X Y a : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X) (ha : 0 < a) :
    |block Y a (psi X)| ≤
    (X:ℝ)*(Real.log X)^2*(1+Real.log X)*(tau a*(1/(a:ℝ)^2)) := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  let C := (X:ℝ)*(Real.log X)^2/(a:ℝ)^2
  have hp : 0 ≤ C := by unfold C; positivity
  rw [block_eq ha]
  apply le_trans (b := tau a * ∑ b ∈ Icc 1 Y, C*(b:ℝ)⁻¹)
  · apply majorize _ (fun b => C*(b:ℝ)⁻¹) (fun _ _ => by positivity)
    intro z hz
    obtain ⟨hd,hu⟩ := mem_Icc.mp (merge hz).1
    have hb : 0 < z.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).1
    rw [abs_mul]
    apply (mul_le_mul (coeff hd (hu.trans hy) a) (psi_bound hx (Nat.mul_pos (pow_pos ha 2) hb))
      (abs_nonneg _) hl).trans
    rw [Nat.cast_mul,Nat.cast_pow]
    unfold C
    exact le_of_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring)
  · have he : (∑ b ∈ Icc 1 Y, (b:ℝ)⁻¹) ≤ 1+Real.log X := by
      apply le_trans _ (DivisorTail.harmonic X)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hy) (fun _ _ _ => by positivity)
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hp)
      (show 0 ≤ tau a by unfold tau; positivity))
    unfold C
    exact le_of_eq (by ring)

theorem absolute_tail {X Y Z : ℕ} (hx : 1 ≤ X) (hy : Y ≤ X) (hz : Z ≤ X) :
    (∑ a ∈ Icc (Z+1) X, |block Y a (psi X)|) ≤
      2*X*(Real.log X)^2*(1+Real.log X)^2/((Z:ℝ)+1) := by
  have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  apply (sum_le_sum (s:=Icc (Z+1) X) (fun a ha =>
    one_block hx hy (Nat.lt_of_lt_of_le (Nat.succ_pos Z) (mem_Icc.mp ha).1))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (divisor_tail hz)
    (show 0 ≤ (X:ℝ)*(Real.log X)^2*(1+Real.log X) by positivity)).trans
  exact le_of_eq (by ring)

theorem log_tail {X Y Z : ℕ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hy : Y ≤ X) (hz : Z ≤ X) (A : ℝ) (ht : (Real.log X)^(A+4) ≤ (Z:ℝ)+1) :
    (∑ a ∈ Icc (Z+1) X, |block Y a (psi X)|) ≤ 8*UniformTransfer.scale X A := by
  have hp : 0 < Real.log X := by linarith
  apply (absolute_tail hx hy hz).trans
  have hs : (1+Real.log X)^2 ≤ 4*(Real.log X)^2 := by nlinarith
  apply le_trans (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*X*(Real.log X)^2 by positivity))
    (Real.rpow_pos_of_pos hp (A+4)) ht)
  rw [Real.rpow_add hp,show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast,UniformTransfer.scale]
  have hpow := Real.rpow_pos_of_pos hp A
  apply le_of_eq
  field_simp
  ring

end

#print axioms log_tail
#print axioms psi_bound
#print axioms coeff
#print axioms majorize
#print axioms one_block
#print axioms absolute_tail
end GoldbachZfcReduction.SquareTail
