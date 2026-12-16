/-
Module 13: Complete Placeholder-Free Proofs of the Exact Necessary and Sufficient (`IFF`)
Depth-2 Singly (`K = 2`) and Triply (`K = 3`) Well-Factorable Greedy-Packing Criteria on Even
Buchstab Nodes, the `[1/7, 3/7]` Sub-`1/7` Absorbent Odd-Depth Landing Theorem at Classical
Bombieri--Vinogradov Level `1/2`, and the Sparse Farey Determinant Squeeze Inequality on
Strongly Minor Short-Interval Windows.
Corresponds to Paper 4 Theorem 1.2(3)(b), Paper 7 Theorem 1.5(i), and exp174.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace GoldbachZfcReduction

/-! ### 1. Exact Depth-2 Singly (`K = 2`) and Triply (`K = 3`) Well-Factorable Packing IFF Laws -/

/-- Two prime exponents `(u1, u2)` pack into a 2-way level split `(t1, t2)` (`t1 + t2 = vt`),
    allowing the residual sieve variable `d <= X^{vt - u1 - u2}` to fill the remaining capacities. -/
def CanPack2In2 (u1 u2 t1 t2 : Real) : Prop :=
  (u1 + u2 ≤ t1) ∨ (u1 + u2 ≤ t2) ∨ (u1 ≤ t1 ∧ u2 ≤ t2) ∨ (u2 ≤ t1 ∧ u1 ≤ t2)

/-- Exact Singly Well-Factorable (`K = 2`) Depth-2 Packing IFF Theorem (`Paper 4` Theorem 1.2(3)(b),
    `exp174` Part 1A):
    For sorted positive prime exponents `0 < u2 <= u1` with `u1 + u2 <= vt`, `(u1, u2)` packs into
    every nonnegative 2-way split `t1 + t2 = vt` if and only if `2 * u1 <= vt` and `u1 + 2 * u2 <= vt`. -/
theorem depth2_singly_wf_packing_iff {u1 u2 vt : Real}
    (hu2_pos : 0 < u2) (hsort : u2 ≤ u1) (hsum_le : u1 + u2 ≤ vt) :
    (∀ t1 t2 : Real, 0 ≤ t1 → 0 ≤ t2 → t1 + t2 = vt → CanPack2In2 u1 u2 t1 t2) ↔
      (2 * u1 ≤ vt ∧ u1 + 2 * u2 ≤ vt) := by
  constructor
  · intro hpack
    have hvt_pos : 0 < vt := by linarith
    have heq := hpack (vt / 2) (vt / 2) (by linarith) (by linarith) (by ring)
    have h2u1 : 2 * u1 ≤ vt := by
      rcases heq with h | h | ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    by_cases h3 : 3 * u1 ≤ vt
    · exact ⟨h2u1, by linarith⟩
    · have hmid := hpack ((vt - u1) / 2) ((vt + u1) / 2) (by linarith) (by linarith) (by ring)
      have hu12 : u1 + 2 * u2 ≤ vt := by
        rcases hmid with h | h | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact ⟨h2u1, hu12⟩
  · rintro ⟨h2u1, hu12⟩ t1 t2 ht1 ht2 htsum
    unfold CanPack2In2
    by_cases hcmp : t2 ≤ t1
    · by_cases hu2_t2 : u2 ≤ t2
      · right; right; left
        exact ⟨by linarith, hu2_t2⟩
      · left
        linarith
    · by_cases hu2_t1 : u2 ≤ t1
      · right; right; right
        exact ⟨hu2_t1, by linarith⟩
      · right; left
        linarith

/-- Two prime exponents `(u1, u2)` pack into a 3-way level split `(t1, t2, t3)` (`t1 + t2 + t3 = vt`),
    covering all `3 * 3 = 9` bin assignments into `{1, 2, 3}`. -/
def CanPack2In3 (u1 u2 t1 t2 t3 : Real) : Prop :=
  (u1 + u2 ≤ t1) ∨ (u1 + u2 ≤ t2) ∨ (u1 + u2 ≤ t3) ∨
  (u1 ≤ t1 ∧ u2 ≤ t2) ∨ (u1 ≤ t1 ∧ u2 ≤ t3) ∨
  (u1 ≤ t2 ∧ u2 ≤ t1) ∨ (u1 ≤ t2 ∧ u2 ≤ t3) ∨
  (u1 ≤ t3 ∧ u2 ≤ t1) ∨ (u1 ≤ t3 ∧ u2 ≤ t2)

/-- Exact Triply Well-Factorable (`K = 3`, Lichtman 2023) Depth-2 Packing IFF Theorem
    (`Paper 4` Theorem 1.2(3)(b), `exp174` Part 1A):
    For sorted positive prime exponents `0 < u2 <= u1` with `u1 + u2 <= vt`, `(u1, u2)` packs into
    every nonnegative 3-way split `t1 + t2 + t3 = vt` if and only if
    `3 * u1 <= vt` and `u1 + 3 * u2 <= vt`. -/
theorem depth2_triply_wf_packing_iff {u1 u2 vt : Real}
    (hu2_pos : 0 < u2) (hsort : u2 ≤ u1) (hsum_le : u1 + u2 ≤ vt) :
    (∀ t1 t2 t3 : Real, 0 ≤ t1 → 0 ≤ t2 → 0 ≤ t3 → t1 + t2 + t3 = vt →
      CanPack2In3 u1 u2 t1 t2 t3) ↔
      (3 * u1 ≤ vt ∧ u1 + 3 * u2 ≤ vt) := by
  constructor
  · intro hpack
    have hvt_pos : 0 < vt := by linarith
    have heq := hpack (vt / 3) (vt / 3) (vt / 3) (by linarith) (by linarith) (by linarith) (by ring)
    have h3u1 : 3 * u1 ≤ vt := by
      rcases heq with h | h | h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        linarith
    by_cases h13 : u1 + 3 * u2 ≤ vt
    · exact ⟨h3u1, h13⟩
    · exfalso
      set del : Real := (u1 + 3 * u2 - vt) / 4
      have hdel_pos : 0 < del := by
        change 0 < (u1 + 3 * u2 - vt) / 4
        linarith
      have ht1_nonneg : 0 ≤ u2 - del := by
        change 0 ≤ u2 - (u1 + 3 * u2 - vt) / 4
        linarith
      have ht3_nonneg : 0 ≤ vt - 2 * u2 + 2 * del := by
        change 0 ≤ vt - 2 * u2 + 2 * ((u1 + 3 * u2 - vt) / 4)
        linarith
      have hsum3 : (u2 - del) + (u2 - del) + (vt - 2 * u2 + 2 * del) = vt := by ring
      have hadv := hpack (u2 - del) (u2 - del) (vt - 2 * u2 + 2 * del)
        ht1_nonneg ht1_nonneg ht3_nonneg hsum3
      have h_no_b3 : vt - 2 * u2 + 2 * del < u1 + u2 := by
        change vt - 2 * u2 + 2 * ((u1 + 3 * u2 - vt) / 4) < u1 + u2
        linarith
      rcases hadv with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        linarith
  · rintro ⟨h3u1, hu13⟩ t1 t2 t3 ht1 ht2 ht3 htsum
    unfold CanPack2In3
    by_cases h12 : t2 ≤ t1
    · by_cases h13 : t3 ≤ t1
      · -- `t1` is the largest bin (`t1 >= vt / 3 >= u1`), and `(t1 - u1) + t2 + t3 = vt - u1 >= 3 * u2`
        by_cases hc2 : u2 ≤ t2
        · right; right; right; left; exact ⟨by linarith, hc2⟩
        · by_cases hc3 : u2 ≤ t3
          · right; right; right; right; left; exact ⟨by linarith, hc3⟩
          · left; linarith
      · -- `t3` is the largest bin (`t3 > t1 >= t2`)
        by_cases hc1 : u2 ≤ t1
        · right; right; right; right; right; right; right; left; exact ⟨by linarith, hc1⟩
        · by_cases hc2 : u2 ≤ t2
          · right; right; right; right; right; right; right; right; exact ⟨by linarith, hc2⟩
          · right; right; left; linarith
    · by_cases h23 : t3 ≤ t2
      · -- `t2` is the largest bin (`t2 > t1` and `t2 >= t3`)
        by_cases hc1 : u2 ≤ t1
        · right; right; right; right; right; left; exact ⟨by linarith, hc1⟩
        · by_cases hc3 : u2 ≤ t3
          · right; right; right; right; right; right; left; exact ⟨by linarith, hc3⟩
          · right; left; linarith
      · -- `t3` is the largest bin (`t3 > t2 > t1`)
        by_cases hc1 : u2 ≤ t1
        · right; right; right; right; right; right; right; left; exact ⟨by linarith, hc1⟩
        · by_cases hc2 : u2 ≤ t2
          · right; right; right; right; right; right; right; right; exact ⟨by linarith, hc2⟩
          · right; right; left; linarith

/-! ### 2. The `[1/7, 3/7]` Sub-`1/7` Absorbent Window Landing Theorem (`Paper 4` Theorem 1.2(3)(b)) -/

/-- Absorbent Odd-Depth Landing Inside BFI's `(1/7, 3/7)` Window (`exp174` Part 1B):
    Whenever a decreasing sub-`1/7` prime-exponent path first crosses `1/7` at an even depth
    (`u_prev < 1/7`, `0 < u_even_last < 1/7`, `1/7 <= u_prev + u_even_last`), the even-depth sum
    `u_even = u_prev + u_even_last` lies in `[1/7, 2/7)` with Bombieri--Vinogradov level-`1/2`
    headroom `1/2 - u_even > 3/14`, and **every** odd-depth child `0 < u_next <= u_even_last`
    lands strictly inside `(1/7, 3/7)`. -/
theorem bfi_sub_seventh_absorbent_landing {u_prev u_even_last u_next : Real}
    (hprev_lt : u_prev < 1 / 7)
    (hlast_lt : u_even_last < 1 / 7)
    (hcross : 1 / 7 ≤ u_prev + u_even_last)
    (hnext_pos : 0 < u_next)
    (hnext_le : u_next ≤ u_even_last) :
    (1 / 7 ≤ u_prev + u_even_last ∧ u_prev + u_even_last < 2 / 7) ∧
    (3 / 14 < 1 / 2 - (u_prev + u_even_last)) ∧
    (1 / 7 < u_prev + u_even_last + u_next ∧ u_prev + u_even_last + u_next < 3 / 7) := by
  refine ⟨⟨hcross, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩⟩

/-! ### 3. Sparse Farey Determinant Squeeze on Minor-Arc Short-Interval Windows (`Paper 7`) -/

/-- Sparse Farey Determinant Squeeze Theorem (`Paper 7` Theorem 1.5(i), `exp174` Part 2A):
    For any distinct rational points `a1 / q1 != a2 / q2` (`a1 * q2 != a2 * q1`) with positive
    denominators `1 <= q1, q2 <= 2 * R` inside a short-interval frequency window
    `[gamma - 1 / (2 * H), gamma + 1 / (2 * H)]` (`H > 0`), the cross-determinant
    `Delta = a1 * q2 - a2 * q1` satisfies `1 <= |Delta| <= 4 * R^2 / H`. -/
theorem sparse_farey_determinant_squeeze {a1 a2 q1 q2 : Int} {R H gamma : Real}
    (hq1_pos : (0 : Real) < q1) (hq2_pos : (0 : Real) < q2)
    (hq1_hi : (q1 : Real) ≤ 2 * R) (hq2_hi : (q2 : Real) ≤ 2 * R)
    (hH_pos : 0 < H)
    (hdistinct : a1 * q2 ≠ a2 * q1)
    (hw1 : |(a1 : Real) / q1 - gamma| ≤ 1 / (2 * H))
    (hw2 : |(a2 : Real) / q2 - gamma| ≤ 1 / (2 * H)) :
    (1 : Real) ≤ |(a1 : Real) * q2 - a2 * q1| ∧
      |(a1 : Real) * q2 - a2 * q1| ≤ 4 * R ^ 2 / H := by
  have hdiff_ne : a1 * q2 - a2 * q1 ≠ 0 := sub_ne_zero.mpr hdistinct
  have hint_ge_one : (1 : Int) ≤ |a1 * q2 - a2 * q1| :=
    Int.one_le_abs hdiff_ne
  have hreal_ge_one : (1 : Real) ≤ |(a1 : Real) * q2 - a2 * q1| := by
    have hcast : ((|a1 * q2 - a2 * q1| : Int) : Real) = |(a1 : Real) * q2 - a2 * q1| := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hint_ge_one
  have htri : |(a1 : Real) / q1 - (a2 : Real) / q2| ≤ 1 / H := by
    have hsplit : (a1 : Real) / q1 - (a2 : Real) / q2 =
        ((a1 : Real) / q1 - gamma) - ((a2 : Real) / q2 - gamma) := by ring
    rw [hsplit]
    have h1 := abs_sub ((a1 : Real) / q1 - gamma) ((a2 : Real) / q2 - gamma)
    have h2 : |(a1 : Real) / q1 - gamma| + |(a2 : Real) / q2 - gamma| ≤ 1 / H := by
      have hhalf : 1 / (2 * H) + 1 / (2 * H) = 1 / H := by
        field_simp [ne_of_gt hH_pos]
        ring
      linarith
    exact le_trans h1 h2
  have hq1_ne : (q1 : Real) ≠ 0 := ne_of_gt hq1_pos
  have hq2_ne : (q2 : Real) ≠ 0 := ne_of_gt hq2_pos
  have hq12_pos : (0 : Real) < (q1 : Real) * q2 := mul_pos hq1_pos hq2_pos
  have hdet_eq : |(a1 : Real) * q2 - a2 * q1| =
      |(a1 : Real) / q1 - (a2 : Real) / q2| * ((q1 : Real) * q2) := by
    have hfrac : (a1 : Real) / q1 - (a2 : Real) / q2 =
        ((a1 : Real) * q2 - a2 * q1) / ((q1 : Real) * q2) := by
      field_simp [hq1_ne, hq2_ne]
      ring
    rw [hfrac, abs_div, abs_of_pos hq12_pos]
    field_simp [ne_of_gt hq12_pos]
  have hq12_le : (q1 : Real) * q2 ≤ 4 * R ^ 2 := by
    have hR_nonneg : 0 ≤ 2 * R := by linarith
    have hm := mul_le_mul hq1_hi hq2_hi (le_of_lt hq2_pos) hR_nonneg
    linarith [show (2 * R) * (2 * R) = 4 * R ^ 2 by ring]
  have hinvH_nonneg : 0 ≤ 1 / H := by positivity
  have hdet_le : |(a1 : Real) * q2 - a2 * q1| ≤ 4 * R ^ 2 / H := by
    rw [hdet_eq]
    have hm1 : |(a1 : Real) / q1 - (a2 : Real) / q2| * ((q1 : Real) * q2) ≤
        (1 / H) * ((q1 : Real) * q2) :=
      mul_le_mul_of_nonneg_right htri (le_of_lt hq12_pos)
    have hm2 : (1 / H) * ((q1 : Real) * q2) ≤ (1 / H) * (4 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hq12_le hinvH_nonneg
    have heqR : (1 / H) * (4 * R ^ 2) = 4 * R ^ 2 / H := by ring
    linarith
  exact ⟨hreal_ge_one, hdet_le⟩

end GoldbachZfcReduction
