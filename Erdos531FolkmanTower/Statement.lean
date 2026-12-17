/-
`SubsetSumsMonochromatic` and `Forces` below are copied verbatim (definition bodies) from
google-deepmind/formal-conjectures pull request #8743 by liuhua3251 (open, not merged), head
commit f87a6256f9f9506ac851503c2c37daae326514de, `FormalConjectures/ErdosProblems/531.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# A tower bound for Folkman numbers (Erdős #531): the statement

For every `k ≥ 2` and every 2-colouring of the natural numbers there is a set of `k` distinct
positive integers, with total at most `tw (2k − 2) (2k + 2)` (a tower of `2k − 2` twos topped by
`2k + 2`), all of whose nonempty subset sums have the same colour. In terms of the Folkman number
`F(k)` (the least `N` such that `Forces k N` holds), this says `F(k) ≤ tw_{2k−2}(2k+2)`.

`SubsetSumsMonochromatic` and `Forces` are the definitions of formal-conjectures PR #8743, moved
into the namespace `Erdos531FolkmanTower`. They use Mathlib only. `tw h x` is a tower of `h` twos
topped by `x`.

The statement uses `Forces`, not `F k ≤ …` with the PR's `F k = sInf {N | Forces k N}`: if no `N`
worked, `F k` would be `0`, so `F k ≤ X` alone would be weaker. `Forces k X` implies
`F k ≤ X` (see `Erdos531FolkmanTower.F_le` in `Erdos531FolkmanTower/Proof.lean`).

Edge cases: `k = 0` and `k = 1` are excluded (trivial). `2 * k - 2` is natural subtraction,
harmless for `k ≥ 2`. The colouring is of all of ℕ, but only `1, …, N` matters, since every
subset sum is positive and at most the total. For `k = 2` the bound is `2 ^ 64` (the true value is
`F(2) = 9`).
-/

@[expose] public section

namespace Erdos531FolkmanTower

/-- Verbatim from formal-conjectures PR #8743 @ f87a6256. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Verbatim from formal-conjectures PR #8743 @ f87a6256. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- `tw h x` is a tower of `h` twos topped by `x`. -/
def tw (h x : ℕ) : ℕ := (fun y => 2 ^ y)^[h] x

/-- `F(k) ≤ tw_{2k−2}(2k+2)` for every `k ≥ 2`, in the `Forces` form. -/
def statement : Prop :=
  ∀ k : ℕ, 2 ≤ k → Forces k (tw (2 * k - 2) (2 * k + 2))

/- Sanity check: `tw 2 6 = 2 ^ 64`. -/
example : tw 2 6 = 2 ^ 64 := by simp [tw]

end Erdos531FolkmanTower
