import ProperMass

/- Realize the selected signed increments as a prime-supported sequence. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PairDeletion
noncomputable section
open Finset ArithmeticFunction ProperMass WeightedPan

def domain (X : ℕ) := Icc 1 (X-1)
def pairs (X : ℕ) := (domain X).filter fun p => p.Prime ∧ (X-p).Prime ∧ p < X-p
def base (X n : ℕ) : ℝ := if n.Prime ∧ n+n ≠ X then vonMangoldt n else 0
def witness (X : ℕ) (c : ℕ → ℝ) (n : ℕ) :=
  base X n + (if n ∈ pairs X then c n else 0) - (if X-n ∈ pairs X then c (X-n) else 0)

def Choices (X : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ p ∈ pairs X, c p = vonMangoldt (X-p) ∨ c p = -vonMangoldt p

theorem inside {X n : ℕ} : n ∈ domain X ↔ 1 ≤ n ∧ n < X := by
  rw [domain,mem_Icc]
  omega

theorem flip {X n : ℕ} (h : n ∈ domain X) : X-n ∈ domain X ∧ X-(X-n)=n := by
  rw [inside] at h
  rw [inside]
  omega

theorem low {X p : ℕ} (hp : p ∈ pairs X) :
    p ∈ domain X ∧ p.Prime ∧ (X-p).Prime ∧ p < X-p := mem_filter.mp hp

theorem outcomes {X p : ℕ} {c : ℕ → ℝ} (hc : Choices X c) (hp : p ∈ pairs X) :
    (witness X c p = vonMangoldt p + vonMangoldt (X-p) ∧ witness X c (X-p) = 0) ∨
    (witness X c p = 0 ∧ witness X c (X-p) = vonMangoldt p + vonMangoldt (X-p)) := by
  obtain ⟨hin,ha,hb,hl⟩ := low hp
  have he := (flip hin).2
  have hn : X-p ∉ pairs X := fun h => by have := (low h).2.2.2; omega
  have hb1 : p+p ≠ X := by omega
  have hb2 : X-p+(X-p) ≠ X := by omega
  simp only [witness,base,he,if_pos hp,if_neg hn,if_pos (And.intro ha hb1),if_pos (And.intro hb hb2)]
  rcases hc p hp with h|h
  · left
    rw [h]
    constructor <;> ring
  · right
    rw [h]
    constructor <;> ring

theorem unchanged {X n : ℕ} (c : ℕ → ℝ) (h : ¬ (n.Prime ∧ (X-n).Prime ∧ n+n ≠ X)) :
    witness X c n = base X n := by
  have h1 : n ∉ pairs X := by
    intro hh
    obtain ⟨_,ha,hb,hl⟩ := low hh
    exact h ⟨ha,hb,by omega⟩
  have h2 : X-n ∉ pairs X := by
    intro hh
    obtain ⟨hi,ha,hb,hl⟩ := low hh
    have := inside.mp hi
    rw [show X-(X-n) = n by omega] at hb hl
    exact h ⟨hb,ha,by omega⟩
  simp [witness,h1,h2]

theorem valid {X : ℕ} {c : ℕ → ℝ} (hc : Choices X c) (n : ℕ) :
    0 ≤ witness X c n ∧ (¬ n.Prime → witness X c n = 0) ∧
    witness X c n * witness X c (X-n) = 0 := by
  by_cases h : n.Prime ∧ (X-n).Prime ∧ n+n ≠ X
  · obtain ⟨ha,hb,hn⟩ := h
    have := ha.pos
    have := hb.pos
    have hi : n ∈ domain X := inside.mpr ⟨ha.pos,by omega⟩
    obtain ⟨hr,he⟩ := flip hi
    have hz := add_nonneg (vonMangoldt_nonneg (n:=n)) (vonMangoldt_nonneg (n:=X-n))
    by_cases hl : n < X-n
    · have hp : n ∈ pairs X := mem_filter.mpr ⟨hi,ha,hb,hl⟩
      rcases outcomes hc hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,ha,hz]
    · have hp : X-n ∈ pairs X := mem_filter.mpr ⟨hr,hb,by rw [he]; exact ha,by omega⟩
      have ht := outcomes hc hp
      rw [he,add_comm] at ht
      rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2,ha,hz]
  · rw [unchanged c h,base]
    split
    · next h1 =>
      have h2 : ¬(X-n).Prime := fun hr => h ⟨h1.1,hr,h1.2⟩
      rw [unchanged c (by simp [h2]),base,if_neg (by simp [h2])]
      simp [h1.1,vonMangoldt_nonneg]
    · simp

theorem bias {X : ℕ} (hx : 1 ≤ X) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |∑ n ∈ domain X, (base X n - vonMangoldt n)*f n| ≤
      8*Real.log 2*(Nat.sqrt X:ℝ) + Real.log X := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hi : domain X ⊆ Icc 1 X :=
    fun n hn => mem_Icc.mpr ⟨(inside.mp hn).1,(inside.mp hn).2.le⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ n ∈ domain X, (proper n + if X/2=n then Real.log X else 0))
  · refine sum_le_sum fun n hn => ?_
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hf n)).trans
    have hp := ProperMass.nonneg n
    have hh : 0 ≤ (if X/2=n then Real.log X else 0) := by split <;> simp [hL]
    unfold base
    split
    · simp only [sub_self,abs_zero]
      exact add_nonneg hp hh
    · next h =>
      rw [zero_sub,abs_neg,abs_of_nonneg vonMangoldt_nonneg]
      by_cases hc : n+n=X
      · rw [if_pos (show X/2=n by omega)]
        exact (log_bound (inside.mp hn).1 (inside.mp hn).2.le).trans (le_add_of_nonneg_left hp)
      apply le_add_of_le_of_nonneg _ hh
      by_cases hz : vonMangoldt n = 0
      · rw [hz]; exact hp
      have hs : ¬ Squarefree n := fun hsf => h ⟨Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsf,vonMangoldt_ne_zero_iff.mp hz⟩,hc⟩
      simp [proper,bad,hs]
  · rw [sum_add_distrib,sum_ite_eq]
    apply add_le_add _ (by split <;> simp [hL])
    exact (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => ProperMass.nonneg i)).trans (mass_bound X)

theorem decompose (X : ℕ) (c f : ℕ → ℝ) :
    (∑ n ∈ domain X, (witness X c n - vonMangoldt n)*f n) =
    (∑ n ∈ domain X, (base X n - vonMangoldt n)*f n) +
      ∑ p ∈ pairs X, c p*(f p - f (X-p)) := by
  have changeVar : (∑ n ∈ domain X, if X-n ∈ pairs X then c (X-n)*f n else 0) =
      ∑ p ∈ pairs X, c p*f (X-p) := by
    rw [← sum_filter]
    refine sum_bij' (fun n _ => X-n) (fun p _ => X-p)
      (fun n hn => (mem_filter.mp hn).2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1,h2⟩ := flip (low hp).1
      exact mem_filter.mpr ⟨h1,h2.symm ▸ hp⟩
    · exact fun n hn => (flip (mem_filter.mp hn).1).2
    · exact fun p hp => (flip (low hp).1).2
    · intro n hn
      rw [(flip (mem_filter.mp hn).1).2]
  have localSum : (∑ n ∈ domain X, if n ∈ pairs X then c n*f n else 0) =
      ∑ n ∈ pairs X, c n*f n := by
    have hs : pairs X ⊆ domain X := fun _ h => (low h).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  simp_rw [mul_sub (c _)]
  rw [sum_sub_distrib (s:=pairs X),← localSum,← changeVar,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases ha : n ∈ pairs X <;> by_cases hb : X-n ∈ pairs X <;> simp [witness,ha,hb] <;> ring

theorem mass (X : ℕ) :
    (∑ p ∈ pairs X, (vonMangoldt p + vonMangoldt (X-p))) ≤
    4*Real.log 2*(X:ℝ) := by
  have hi : Set.InjOn (fun p => X-p) (pairs X) := by
    intro p hp q hq he
    have := (inside.mp (low hp).1).2
    have := (inside.mp (low hq).1).2
    dsimp at he
    omega
  have hd : Disjoint (pairs X) ((pairs X).image (fun p => X-p)) := by
    refine disjoint_left.mpr fun p hp hh => ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    have := (low hq).2.2.2
    have := (low hp).2.2.2
    have := (flip (low hq).1).2
    omega
  rw [sum_add_distrib,← sum_image hi,← sum_union hd]
  apply le_trans _ (ChebyshevBudget.chebyshev X)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  have hn' : n ∈ domain X := by
    rcases mem_union.mp hn with h|h
    · exact (low h).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (flip (low hp).1).1
  exact mem_Icc.mpr ⟨(inside.mp hn').1,(inside.mp hn').2.le⟩

end

#print axioms mass
#print axioms inside
#print axioms flip
#print axioms low
#print axioms outcomes
#print axioms unchanged
#print axioms valid
#print axioms bias
#print axioms decompose
end GoldbachZfcReduction.PairDeletion
