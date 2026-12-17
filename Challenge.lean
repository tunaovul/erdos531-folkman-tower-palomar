/-
`SubsetSumsMonochromatic` and `Forces` below are copied verbatim (definition bodies) from
google-deepmind/formal-conjectures pull request #8743 by liuhua3251 (open, not merged), head
commit f87a6256f9f9506ac851503c2c37daae326514de, `FormalConjectures/ErdosProblems/531.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# A tower bound for Folkman numbers (Erdős Problem #531): statement

The Folkman number `F(k)` is the least `N` such that every 2-colouring of `{1, …, N}` contains a
set of `k` distinct positive integers whose nonempty subset sums are all at most `N` and all of
one colour. Erdős Problem #531 asks to estimate `F(k)`. The known lower bounds are double
exponential; the upper bound of A. D. Taylor (1981) is a tower of height `4k − 3`, as quoted by
Balogh, Lavrov, Shakan and Wagner (2019).

* `Erdos531FolkmanTower.erdos_531_tower_bound`: for every `k ≥ 2`, `Forces k N` holds with
  `N = tw (2k − 2) (2k + 2)`, a tower of `2k − 2` twos topped by `2k + 2`. That is,
  `F(k) ≤ tw_{2k−2}(2k+2)`.

## Conventions

* `SubsetSumsMonochromatic` and `Forces` are the definitions of formal-conjectures PR #8743,
  moved into the namespace `Erdos531FolkmanTower`. `Forces k N` says: for every colouring
  `χ : ℕ → Bool` there is a finite set `A` of `k` positive integers with `∑ a ∈ A, a ≤ N` all of
  whose nonempty subset sums have the same colour. Only the colours of `1, …, N` matter.
* The theorem is stated with `Forces`, not as `F k ≤ …` with the PR's
  `F k = sInf {N | Forces k N}`: if no `N` worked, `F k` would be `0`, so `F k ≤ X` alone would
  be weaker. `Forces k X` implies `F k ≤ X`.
* `tw h x` is a tower of `h` twos topped by `x`: `tw 0 x = x`, `tw (h + 1) x = 2 ^ tw h x`. For
  `k = 2` the bound is `2 ^ 64`, while `F(2) = 9`; only the height of the tower matters.
* `2 * k - 2` is natural subtraction, harmless for `k ≥ 2`. The cases `k = 0, 1` are excluded.
* Written with `∀` in place of the named binders, the type is the body of the proposition
  `Erdos531FolkmanTower.statement` in `Erdos531FolkmanTower/Statement.lean`, which the proof
  development proves.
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

/-- **Tower bound for Folkman numbers.** For every `k ≥ 2`, `F(k) ≤ tw_{2k−2}(2k+2)`, in the
`Forces` form. -/
theorem erdos_531_tower_bound (k : ℕ) (hk : 2 ≤ k) :
    Forces k (tw (2 * k - 2) (2 * k + 2)) := by
  sorry

end Erdos531FolkmanTower
