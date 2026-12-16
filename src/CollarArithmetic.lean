import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus
import GoldbachZfcReduction.SignedRoughSieve
/- Paper 4. Work with a fixed real lift of each centre. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.CollarArithmetic
noncomputable section
open Finset

theorem separated_slots {ι : Type*} (S : Finset ι) (z : ι → ℝ)
    (span : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 4)
    (separate : ∀ i ∈ S, ∀ j ∈ S, |z i - z j| < 1 → i = j) :
    S.card ≤ 5 := by
  let slot := fun i => ⌊z i⌋₊
  have hs : S.image slot ⊆ range 5 := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [mem_range]
    have h : (slot i : ℝ) < 5 := by
      exact (Nat.floor_le (span i hi).1).trans_lt ((span i hi).2.trans_lt (by norm_num))
    exact_mod_cast h
  have hinj : Set.InjOn slot S := by
    intro i hi j hj he
    apply separate i hi j hj
    have h1 : (slot i : ℝ) ≤ z i := Nat.floor_le (span i hi).1
    have h2 : (slot j : ℝ) ≤ z j := Nat.floor_le (span j hj).1
    have h3 : z i < (slot i : ℝ)+1 := Nat.lt_floor_add_one _
    have h4 : z j < (slot j : ℝ)+1 := Nat.lt_floor_add_one _
    rw [he] at h1 h3
    rw [abs_lt]
    constructor <;> linarith
  simpa only [card_image_of_injOn hinj,card_range] using card_le_card hs

/-- Theorem 1.1. H = sqrt(2N), Q need not be integral. -/
theorem dyadic_multiplicity (S : Finset (ℕ × ℕ)) (α Q H : ℝ) (hQ : 0 < Q)
    (hH : Q ≤ H)
    (shell : ∀ i ∈ S, Q < (i.2:ℝ) ∧ (i.2:ℝ) ≤ 2*Q ∧ Nat.Coprime i.1 i.2)
    (arc : ∀ i ∈ S, |(i.1:ℝ)/i.2 - α| ≤ 1/(2*i.2*H)) :
    S.card ≤ 5 := by
  let z := fun i : ℕ × ℕ => 4*Q^2*((i.1:ℝ)/i.2 - α)+2
  apply separated_slots S z
  · intro i hi
    have hq := (shell i hi).1
    have hb : 2*Q^2 ≤ 2*(i.2:ℝ)*H := by
      nlinarith [mul_le_mul hq.le hH hQ.le (hQ.trans hq).le]
    have h := (arc i hi).trans (one_div_le_one_div_of_le (by positivity) hb)
    obtain ⟨h1,h2⟩ := abs_le.mp h
    have h3 := (le_div_iff₀ (by positivity : 0 < 2*Q^2)).mp h2
    have h4 := (le_div_iff₀ (by positivity : 0 < 2*Q^2)).mp (neg_le.mp h1)
    unfold z
    constructor <;> linarith
  · rintro ⟨a,q⟩ hi ⟨b,r⟩ hj hd
    obtain ⟨h1,h2,ha⟩ := shell _ hi
    obtain ⟨h3,h4,hb⟩ := shell _ hj
    dsimp at h1 h2 h3 h4 ha hb
    have hq := hQ.trans h1
    have hr := hQ.trans h3
    have hm : (q:ℝ)*r ≤ 4*Q^2 := by
      nlinarith [mul_le_mul h2 h4 hr.le (by positivity)]
    have he : z (a,q) - z (b,r) = 4*Q^2 * ((a:ℝ)/q - (b:ℝ)/r) := by
      dsimp [z]
      ring
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 4*Q^2)] at hd
    have hp : |(a:ℝ)*r-(b:ℝ)*q| < 1 := by
      rw [show (a:ℝ)*r-(b:ℝ)*q = (q:ℝ)*r*((a:ℝ)/q-(b:ℝ)/r) by
            field_simp [hq.ne',hr.ne']
            ring,
          abs_mul,abs_of_pos (mul_pos hq hr)]
      exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans_lt hd
    have hz : |(a:ℤ)*r - (b:ℤ)*q| < 1 := by exact_mod_cast hp
    rw [abs_lt] at hz
    have hc : a*r=b*q := by
      have : (a:ℤ)*r = (b:ℤ)*q := by omega
      exact_mod_cast this
    have hqr := coprime_scaled_farey_collision_eq_den
      (m1:=1) (m2:=1) (l:=0) (by simp) ha (by simp) hb (by simp [hc])
    subst r
    have hq' : 0 < q := by exact_mod_cast hq
    rw [Nat.eq_of_mul_eq_mul_right hq' hc]

/-- The principal projection cancels identically in the centred block. -/
theorem mean_zero (A : Finset ℕ) (D : ℕ → ℂ) :
    ∑ a ∈ A, (D a - (∑ b ∈ A, D b) / A.card) = 0 := by
  by_cases h : A.Nonempty
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Theorem 1.6. Large prime factors on one side make the product diagonal rigid. -/
theorem tier_one_injective {p p' q q' : ℕ} (hp : p.Prime) (hp' : Nat.Prime p')
    (hq : 0 < q) (hq' : 0 < q') (h : q < p') (h' : q' < p)
    (he : p*q=p'*q') : p=p' ∧ q=q' := by
  have hd : p ∣ p'*q' := he ▸ dvd_mul_right p q
  have hdp := (hp.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hq' h')
  have hdp' : p' ∣ p*q := he.symm ▸ dvd_mul_right p' q'
  have heq := Nat.dvd_antisymm hdp ((hp'.dvd_mul.mp hdp').resolve_right
    (Nat.not_dvd_of_pos_of_lt hq h))
  subst p'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩

/-- Four simultaneous quadrants via a single bound for each of the four moments.
    This works for any pair of binary signs, including the Rudin-Shapiro signs. -/
theorem quadrant {ι : Type*} (S : Finset ι) (w f g : ι → ℝ)
    (hf : ∀ i ∈ S, f i = 1 ∨ f i = -1) (hg : ∀ i ∈ S, g i = 1 ∨ g i = -1)
    (M E : ℝ) (h0 : |(∑ i ∈ S, w i) - M| ≤ E)
    (h1 : |∑ i ∈ S, f i * w i| ≤ E)
    (h2 : |∑ i ∈ S, g i * w i| ≤ E)
    (h3 : |∑ i ∈ S, f i * g i * w i| ≤ E)
    (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    |(∑ i ∈ S.filter (fun i => f i = a ∧ g i = b), w i) - M/4| ≤ E := by
  have he : 4*(∑ i ∈ S.filter (fun i => f i = a ∧ g i = b), w i) =
      (∑ i ∈ S, w i) + a*(∑ i ∈ S, f i * w i) + b*(∑ i ∈ S, g i * w i) +
       (a*b)*(∑ i ∈ S, f i * g i * w i) := by
    simp only [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hf i hi with h|h <;> rcases hg i hi with k|k <;> norm_num [h,k] <;> ring
  rw [abs_le] at h0 h1 h2 h3 ⊢
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> constructor <;> linarith

end

#print axioms quadrant
#print axioms separated_slots
#print axioms dyadic_multiplicity
#print axioms mean_zero
#print axioms tier_one_injective
end GoldbachZfcReduction.CollarArithmetic
