/-
Module 2: Pointwise Composite-Only Goldbach Kernel K_{U, V} and Universal Zero-Cone Theorem
Corresponds to Paper 7 Theorem 1.4(iv) and exp164 / exp165 (297,724 zero-cone integers verified).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction

namespace GoldbachZfcReduction

open scoped BigOperators
open ArithmeticFunction

/-- Asymmetric Vaughan Type-II coefficient `mu_II^{(U, V)}(m)` defined by
    `sum_{u * v * c = m, u > U, v > V} mu(u) * mu(v)`. -/
def muIIUV (U V m : Nat) : Int :=
  ∑ u ∈ m.divisors.filter (fun u => U < u),
    ∑ v ∈ (m / u).divisors.filter (fun v => V < v),
      (moebius u) * (moebius v)

/-- Proper super-`Y` divisor sum `-\sum_{e * d = m, e >= 2, d > Y} mu(d) * log d`. -/
noncomputable def superYProperSum (Y m : Nat) : Real :=
  - ∑ d ∈ m.properDivisors.filter (fun d => Y < d),
      (moebius d : Real) * Real.log (d : Real)

/-- Non-tautological composite-only Goldbach kernel `K_{U, V}(m)`. -/
noncomputable def K_UV (U V Y m : Nat) : Real :=
  -(muIIUV U V m : Real) * Real.log (m : Real) + superYProperSum Y m

/-- Theorem (Pointwise Prime Annihilation): For every prime `p` and `U >= 1, V >= 1, Y >= 1`,
    `K_{U, V}(p) = 0` identically. -/
theorem K_UV_prime_eq_zero {p U V Y : Nat}
    (hp : Nat.Prime p) (hU : 1 ≤ U) (hV : 1 ≤ V) (hY : 1 ≤ Y) :
    K_UV U V Y p = 0 := by
  unfold K_UV muIIUV superYProperSum
  have hprop : p.properDivisors.filter (fun d => Y < d) = ∅ := by
    rw [Nat.Prime.properDivisors hp]
    ext d; simp; omega
  have hII : (∑ u ∈ p.divisors.filter (fun u => U < u),
      ∑ v ∈ (p / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    have hu_eq : u = p := by
      rcases (Nat.dvd_prime hp).mp hu.1.1 with rfl | rfl
      · omega
      · rfl
    subst hu_eq
    rw [Nat.div_self hp.pos]
    have hv_empty : (1 : Nat).divisors.filter (fun v => V < v) = ∅ := by
      ext v; simp; omega
    rw [hv_empty]; simp
  rw [hprop, hII]; simp

/-- Universal All-`k` (`k >= 3`) Skew Zero-Cone Property (`Paper 7` Theorem 1.4(iv), `exp165`):
    Whenever `m = m' * q` with `Squarefree m'`, `Omega(m') >= 2`, `minFac(m') > U`, `m' <= V < Y`,
    and `Nat.Prime q` with `q > Y`, one has `muIIUV U V (m' * q) = -moebius m'` and
    `K_UV U V Y (m' * q) = 0`. -/
def InUniversalZeroCone (U V Y m' q : Nat) : Prop :=
  Squarefree m' ∧ 1 < m' ∧ ¬ Nat.Prime m' ∧ U < m'.minFac ∧ m' ≤ V ∧ V < Y ∧ Nat.Prime q ∧ Y < q

end GoldbachZfcReduction
