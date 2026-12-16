import SievePolynomial
import CollarArithmetic

set_option autoImplicit false
namespace GoldbachZfcReduction.SieveFarey
noncomputable section
open Finset SievePolynomial

abbrev Point := (q : ℕ) × (ZMod q)ˣ

def units (q : ℕ) : Finset (ZMod q)ˣ :=
  if h : q = 0 then ∅ else
    letI : NeZero q := ⟨h⟩
    univ

def sites (Q : ℕ) : Finset Point := (Icc 1 Q).sigma units
def num (p : Point) := (p.2 : ZMod p.1).val
def coord (p : Point) := (num p : ℝ)/p.1

theorem full (q : ℕ) [NeZero q] : units q = univ := by
  simp [units,NeZero.ne q]

theorem data {Q : ℕ} {p : Point} (h : p ∈ sites Q) :
    0 < p.1 ∧ p.1 ≤ Q ∧ num p < p.1 ∧ (num p).Coprime p.1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sigma.mp h).1
  letI : NeZero p.1 := ⟨by omega⟩
  refine ⟨hl,hu,ZMod.val_lt _,(ZMod.isUnit_iff_coprime _ _).mp ?_⟩
  rw [num,ZMod.natCast_zmod_val]
  exact p.2.isUnit

theorem distinct {Q : ℕ} {p t : Point} (hp : p ∈ sites Q) (ht : t ∈ sites Q)
    (hne : p ≠ t) : num p * t.1 ≠ num t * p.1 := by
  obtain ⟨h1,_,_,h2⟩ := data hp
  obtain ⟨_,_,_,h4⟩ := data ht
  intro h
  have he := coprime_scaled_farey_collision_eq_den (m1:=1) (m2:=1) (l:=0)
    (Nat.coprime_one_left _) h2 (Nat.coprime_one_left _) h4 (by simp [h])
  apply hne
  rcases p with ⟨q,a⟩
  rcases t with ⟨r,b⟩
  change q=r at he
  subst r
  letI : NeZero q := ⟨h1.ne'⟩
  have hv : (a:ZMod q).val = (b:ZMod q).val := Nat.eq_of_mul_eq_mul_right h1 h
  have he' := Units.ext (ZMod.val_injective q hv)
  rw [he']

theorem gap {Q : ℕ} {p t : Point} (hp : p ∈ sites Q) (ht : t ∈ sites Q)
    (h : num p * t.1 < num t * p.1) :
    coord p + ((Q:ℝ)^2)⁻¹ ≤ coord t := by
  obtain ⟨h1,h2,_,_⟩ := data hp
  obtain ⟨h3,h4,_,_⟩ := data ht
  have he : (num p:ℝ)*t.1 + 1 ≤ (num t:ℝ)*p.1 := by exact_mod_cast h
  have hl : (p.1:ℝ)*t.1 ≤ (Q:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul h2 h4
  calc
    _ ≤ coord p + 1/((p.1:ℝ)*t.1) := by
      rw [← one_div]
      exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hl)
    _ ≤ coord t := by
      rw [coord,coord,← le_sub_iff_add_le',div_sub_div _ _ (by positivity) (by positivity),
        mul_comm (t.1:ℝ) (p.1:ℝ),div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem endpoints {Q : ℕ} {p : Point} (hp : p ∈ sites Q) :
    0 ≤ coord p ∧ coord p+((Q:ℝ)^2)⁻¹ ≤ 1 := by
  obtain ⟨h1,h2,h3,_⟩ := data hp
  have hq : (p.1:ℝ) ≤ (Q:ℝ)^2 := by
    have he : p.1 ≤ Q*Q := h2.trans (Nat.le_mul_of_pos_left _ (h1.trans_le h2))
    rw [sq]; exact_mod_cast he
  unfold coord
  refine ⟨by positivity,?_⟩
  rw [← one_div]
  apply (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hq)).trans
  rw [← add_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h3

theorem additive {Q M : ℕ} (hq : 0 < Q) (hm : 0 < M)
    {s : Finset ℕ} (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∑ p ∈ sites Q, ‖poly s a (coord p)‖^2) ≤
      ((Q:ℝ)^2 + 4*Real.pi*M) * ∑ n ∈ s, ‖a n‖^2 := by
  have he := sampling hm hs a (sites Q) coord (δ:=((Q:ℝ)^2)⁻¹)
    (by positivity) (fun _ hp => endpoints hp)
    (fun _ hp _ ht hn => (lt_or_gt_of_ne (distinct hp ht hn)).imp (gap hp ht) (gap ht hp))
  rwa [inv_inv] at he

end

#print axioms full
#print axioms data
#print axioms distinct
#print axioms gap
#print axioms endpoints
#print axioms additive
end GoldbachZfcReduction.SieveFarey
