import CommonWitness

/- The exact finite product law on orientations, including the empty set of pairs. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DeletionLaw
noncomputable section
open Finset PairDeletion CommonWitness
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime)

abbrev Toss (X : ℕ) := ↥(pairs X) → Bool
def coin {X : ℕ} (p : ↥(pairs X)) (t : Bool) : ℝ :=
  (if t then vonMangoldt p.val else vonMangoldt (X-p.val)) /
    (vonMangoldt p.val+vonMangoldt (X-p.val))

def atom {X : ℕ} (t : Toss X) : ℝ := ∏ p, coin p (t p)

def pick {X : ℕ} (t : Toss X) (p : ℕ) : ℝ :=
  if h : p ∈ pairs X then
    (if t ⟨p,h⟩ then vonMangoldt (X-p) else -vonMangoldt p) else 0

theorem coin_formula {X : ℕ} (p : ↥(pairs X)) (t : Bool) :
    coin p t = (if t then Real.log p.val else Real.log (X-p.val : ℕ)) /
      (Real.log p.val+Real.log (X-p.val : ℕ)) := by
  rw [coin,vonMangoldt_apply_prime (low p.property).2.1,
    vonMangoldt_apply_prime (low p.property).2.2.1]

theorem coin_pos {X : ℕ} (p : ↥(pairs X)) (t : Bool) : 0 < coin p t := by
  have ha := pos (low p.property).2.1
  have hb := pos (low p.property).2.2.1
  unfold coin
  apply div_pos _ (add_pos ha hb)
  split <;> assumption

theorem unit (X : ℕ) : (∑ t : Toss X, atom t) = 1 := by
  have he : ∀ p : ↥(pairs X), (∑ j : Bool, coin p j) = 1 := by
    intro p
    have hp := add_pos (pos (low p.property).2.1) (pos (low p.property).2.2.1)
    simp [Fintype.sum_bool,coin,← add_div, hp.ne']
  unfold atom
  rw [← Fintype.prod_sum (κ:=fun _ : ↥(pairs X) => Bool) coin]
  simp only [he,prod_const_one]

theorem allowed {X : ℕ} (t : Toss X) : Choices X (pick t) := by
  intro p hp
  simp only [pick,dif_pos hp]
  split <;> simp

theorem supported {X : ℕ} {c : ℕ → ℝ} (hc : Choices X c) :
    ∃ t : Toss X, witness X (pick t) = witness X c := by
  let t : Toss X := fun p => decide (c p.val = vonMangoldt (X-p.val))
  have he : ∀ n ∈ pairs X, pick t n = c n := by
    intro n hn
    simp only [pick,dif_pos hn,t,decide_eq_true_eq]
    split
    · exact Eq.symm (by assumption)
    · exact Eq.symm ((hc n hn).resolve_left (by assumption))
  refine ⟨t,?_⟩
  funext n
  unfold witness
  by_cases ha : n ∈ pairs X <;> by_cases hb : X-n ∈ pairs X <;> simp [ha,hb,he]

theorem orientation {X : ℕ} (t : Toss X) (p : ↥(pairs X)) :
    let w := Real.log p.val + Real.log (X-p.val : ℕ)
    (witness X (pick t) p.val, witness X (pick t) (X-p.val)) =
        if t p then (w,0) else (0,w) := by
  obtain ⟨hi,ha,hb,hl⟩ := low p.property
  have he := (flip hi).2
  have hn : X-p.val ∉ pairs X := fun h => by have := (low h).2.2.2; omega
  have h1 : p.val+p.val ≠ X := by omega
  have h2 : X-p.val+(X-p.val) ≠ X := by omega
  simp only [witness,base,he,if_pos p.property,if_neg hn,
    if_pos (And.intro ha h1),if_pos (And.intro hb h2),pick,dif_pos p.property,
    vonMangoldt_apply_prime ha,vonMangoldt_apply_prime hb]
  cases ht : t p <;> simp [add_comm]

variable {ι : Type} [Fintype ι]

def good (X : ℕ) (C : ℝ) (f : ι → ℕ → ℂ) (t : Toss X) : Prop :=
  ∀ j, ‖∑ n ∈ domain X, ((witness X (pick t) n - vonMangoldt n : ℝ):ℂ)*f j n‖ ≤
    2*(C+27)*Real.sqrt X*Real.log X

open scoped Classical in
theorem positive_probability {X : ℕ} (hx : 2 ≤ X) {C : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ (X:ℝ)^C)
    (f : ι → ℕ → ℂ) (hf : ∀ j n, ‖f j n‖ ≤ 1) :
    0 < ∑ t : Toss X, if good X C f t then atom t else 0 := by
  classical
  obtain ⟨c,hc',_,ht⟩ := complex_family hx hc f hf
  obtain ⟨t,he⟩ := supported hc'
  have hg : good X C f t := by unfold good; rw [he]; exact ht
  have hp : ∀ u : Toss X, 0 < atom u := fun u => prod_pos fun p _ => coin_pos p (u p)
  apply sum_pos'
  · intro u _
    split
    · exact (hp _).le
    · exact le_rfl
  · exact ⟨t,mem_univ _,by rw [if_pos hg]; exact hp t⟩

end

#print axioms orientation
#print axioms coin_formula
#print axioms coin_pos
#print axioms unit
#print axioms allowed
#print axioms supported
#print axioms positive_probability
end GoldbachZfcReduction.DeletionLaw
