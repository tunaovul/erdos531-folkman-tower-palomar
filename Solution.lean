module

public import Erdos531FolkmanTower

/-!
# A tower bound for Folkman numbers (Erdős #531): proof

The proof development is in `Erdos531FolkmanTower/`, and `Erdos531FolkmanTower/Proof.lean` proves
`Erdos531FolkmanTower.proof : Erdos531FolkmanTower.statement`. The type of
`Erdos531FolkmanTower.erdos_531_tower_bound` below is the body of `Erdos531FolkmanTower.statement`
(`Erdos531FolkmanTower/Statement.lean`), with named binders in place of `∀`, so the proof is that
theorem. `SubsetSumsMonochromatic`, `Forces` and `tw` are in
`Erdos531FolkmanTower/Statement.lean`.

Comparator checks that `Erdos531FolkmanTower.erdos_531_tower_bound` has the same type here as in
`Challenge.lean`, that the definitions it uses agree, and that the proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos531FolkmanTower

/-- **Tower bound for Folkman numbers.** See `Challenge.lean`. -/
theorem erdos_531_tower_bound (k : ℕ) (hk : 2 ≤ k) :
    Forces k (tw (2 * k - 2) (2 * k + 2)) :=
  proof k hk

end Erdos531FolkmanTower
