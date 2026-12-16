import RootMaxCorr

set_option autoImplicit false
namespace GoldbachZfcReduction.RootLcmMoment
noncomputable section
open Finset Real RootMaxCorr RootMobius RootReciprocal SquareFactors
open scoped Classical

theorem gcd_lcm_factor {a c : ℕ} (ha : 0 < a) :
    let g := Nat.gcd a c
    Nat.lcm a c = g * (a / g) * (c / g) := by
  intro g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left c ha
  have hga : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hgc : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hgl : g * Nat.lcm a c = a * c := Nat.gcd_mul_lcm a c
  apply Nat.eq_of_mul_eq_mul_left hg0
  calc g * Nat.lcm a c
      = a * c := hgl
    _ = (g * (a / g)) * (g * (c / g)) := by rw [hga, hgc]
    _ = g * (g * (a / g) * (c / g)) := by ring

theorem lcm_inv_sq_sum_le (X : ℕ) :
    (∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X, 1 / ((Nat.lcm a c : ℝ) ^ 2)) ≤ 8 := by
  let S2 : Finset (ℕ × ℕ) := Icc 1 X ×ˢ Icc 1 X
  let S3 : Finset (ℕ × (ℕ × ℕ)) := Icc 1 X ×ˢ (Icc 1 X ×ˢ Icc 1 X)
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    let g := Nat.gcd p.1 p.2
    (g, (p.1 / g, p.2 / g))
  let F : ℕ × (ℕ × ℕ) → ℝ := fun t =>
    (1 / (t.1 : ℝ) ^ 2) * ((1 / (t.2.1 : ℝ) ^ 2) * (1 / (t.2.2 : ℝ) ^ 2))
  have hinj : Set.InjOn φ (S2 : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hga₁ : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
    have hgc₁ : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
    have hga₂ : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
    have hgc₂ : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
    dsimp [φ] at heq
    have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
    have hi : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
      congrArg (fun x => x.2.1) heq
    have hj : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
      congrArg (fun x => x.2.2) heq
    ext
    · rw [← hga₁, ← hga₂, hi, hg]
    · rw [← hgc₁, ← hgc₂, hj, hg]
  have hsub : S2.image φ ⊆ S3 := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨ha, hc⟩ := mem_product.mp hp
    obtain ⟨ha1, haX⟩ := mem_Icc.mp ha
    obtain ⟨hc1, hcX⟩ := mem_Icc.mp hc
    let g := Nat.gcd p.1 p.2
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left p.2 ha1
    have hga : g ≤ p.1 := Nat.le_of_dvd ha1 (Nat.gcd_dvd_left p.1 p.2)
    have hgc : g ≤ p.2 := Nat.le_of_dvd hc1 (Nat.gcd_dvd_right p.1 p.2)
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg0, hga.trans haX⟩, mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hga hg0, (Nat.div_le_self p.1 g).trans haX⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hgc hg0, (Nat.div_le_self p.2 g).trans hcX⟩
  have hval : ∀ p ∈ S2, 1 / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) = F (φ p) := by
    intro p hp
    obtain ⟨ha, _⟩ := mem_product.mp hp
    have ha0 : 0 < p.1 := (mem_Icc.mp ha).1
    dsimp [F, φ]
    rw [gcd_lcm_factor ha0]
    push_cast
    ring
  have hsum_eq : (∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X, 1 / ((Nat.lcm a c : ℝ) ^ 2)) =
      ∑ t ∈ S2.image φ, F t := by
    rw [← sum_product', sum_congr rfl hval, sum_image hinj]
  have hS3_eq : (∑ t ∈ S3, F t) =
      (∑ g ∈ Icc 1 X, 1 / (g : ℝ) ^ 2) *
        ((∑ i ∈ Icc 1 X, 1 / (i : ℝ) ^ 2) * (∑ j ∈ Icc 1 X, 1 / (j : ℝ) ^ 2)) := by
    dsimp [S3, F]
    simp only [sum_product, sum_mul, mul_sum]
    refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp
    ring
  have htot := RootReciprocal.total X
  have hnn : 0 ≤ ∑ k ∈ Icc 1 X, 1 / (k : ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
  rw [hsum_eq]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [F]; positivity)).trans
  rw [hS3_eq]
  calc (∑ g ∈ Icc 1 X, 1 / (g : ℝ) ^ 2) *
          ((∑ i ∈ Icc 1 X, 1 / (i : ℝ) ^ 2) * (∑ j ∈ Icc 1 X, 1 / (j : ℝ) ^ 2))
      ≤ 2 * (2 * 2) := mul_le_mul htot (mul_le_mul htot htot hnn (by norm_num))
          (mul_nonneg hnn hnn) (by norm_num)
    _ = 8 := by norm_num

theorem multiples_harmonic_le {X Q L : ℕ} (hl : 1 ≤ log X) (hQ : Q ≤ X) (hL : 0 < L) :
    (∑ q ∈ Icc 1 Q, if L ∣ q then (q : ℝ)⁻¹ else 0) ≤ (2 * log X) / (L : ℝ) := by
  have hset : ((Icc 1 Q).filter fun q => L ∣ q) = (Ioc 0 (Q / L)).image (fun k => L * k) := by
    ext q
    simp only [mem_filter, mem_Icc, mem_image, mem_Ioc]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, hdv⟩
      refine ⟨q / L, ⟨Nat.div_pos (Nat.le_of_dvd hq1 hdv) hL, ?_⟩, Nat.mul_div_cancel' hdv⟩
      rw [Nat.le_div_iff_mul_le hL, mul_comm, Nat.mul_div_cancel' hdv]
      exact hqQ
    · rintro ⟨k, ⟨hk0, hkQ⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hL hk0, ?_⟩, dvd_mul_right L k⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hL).mp hkQ
  have hinj : Function.Injective (fun k : ℕ => L * k) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hL h
  rw [← sum_filter, hset, sum_image (fun _ _ _ _ h => hinj h)]
  have hpull : (∑ k ∈ Ioc 0 (Q / L), ((L * k : ℕ) : ℝ)⁻¹) =
      (L : ℝ)⁻¹ * ∑ k ∈ Ioc 0 (Q / L), (k : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    rw [mul_inv]
  rw [hpull, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (RootReciprocal.harmonic hl ((Nat.div_le_self Q L).trans hQ) 0) (by positivity)

theorem rSq_second_moment {X Q : ℕ} (hl : 1 ≤ log X) (hQ : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, ((rSq q : ℝ) ^ 2) / (q : ℝ)) ≤ 16 * log X := by
  have hexp : ∀ q ∈ Icc 1 Q,
      ((rSq q : ℝ) ^ 2) / (q : ℝ) =
        ∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X,
          if (Nat.lcm a c) ^ 2 ∣ q then (q : ℝ)⁻¹ else 0 := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hcard : (rSq q : ℝ) = ∑ a ∈ Icc 1 X, if a ^ 2 ∣ q then (1 : ℝ) else 0 := by
      rw [← sum_filter, RootMobius.roots hq1 (hqQ.trans hQ)]
      simp [rSq]
    rw [hcard, sq, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun c _ => ?_
    by_cases ha : a ^ 2 ∣ q
    · by_cases hc : c ^ 2 ∣ q
      · have hlcm : (Nat.lcm a c) ^ 2 ∣ q := square_lcm hq1 ha hc
        simp [ha, hc, hlcm, div_eq_mul_inv]
      · have hnlcm : ¬ ((Nat.lcm a c) ^ 2 ∣ q) := fun h =>
          hc (dvd_trans (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0) |>.mpr (Nat.dvd_lcm_right a c)) h)
        simp [ha, hc, hnlcm]
    · have hnlcm : ¬ ((Nat.lcm a c) ^ 2 ∣ q) := fun h =>
        ha (dvd_trans (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0) |>.mpr (Nat.dvd_lcm_left a c)) h)
      simp [ha, hnlcm]
  rw [sum_congr rfl hexp, sum_comm]
  calc (∑ a ∈ Icc 1 X, ∑ q ∈ Icc 1 Q, ∑ c ∈ Icc 1 X,
          if (Nat.lcm a c) ^ 2 ∣ q then (q : ℝ)⁻¹ else 0)
      = ∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X, ∑ q ∈ Icc 1 Q,
          if (Nat.lcm a c) ^ 2 ∣ q then (q : ℝ)⁻¹ else 0 :=
        sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X, (2 * log X) / (((Nat.lcm a c) ^ 2 : ℕ) : ℝ) := by
        refine sum_le_sum fun a ha => sum_le_sum fun c hc => ?_
        have hlpos : 0 < (Nat.lcm a c) ^ 2 :=
          pow_pos (Nat.lcm_pos (mem_Icc.mp ha).1 (mem_Icc.mp hc).1) 2
        exact multiples_harmonic_le hl hQ hlpos
    _ = (2 * log X) * ∑ a ∈ Icc 1 X, ∑ c ∈ Icc 1 X, 1 / ((Nat.lcm a c : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        push_cast
        ring
    _ ≤ (2 * log X) * 8 := mul_le_mul_of_nonneg_left (lcm_inv_sq_sum_le X) (by linarith)
    _ = 16 * log X := by ring

end

#print axioms gcd_lcm_factor
#print axioms lcm_inv_sq_sum_le
#print axioms multiples_harmonic_le
#print axioms rSq_second_moment
end GoldbachZfcReduction.RootLcmMoment
