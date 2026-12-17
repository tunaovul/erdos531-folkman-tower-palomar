module

public import Erdos531FolkmanTower.Statement
public import Erdos531FolkmanTower.Proof

/-!
# A tower bound for Folkman numbers (Erdős #531)

`Erdos531FolkmanTower.statement`: for every `k ≥ 2`, every 2-colouring of ℕ has `k` distinct
positive integers with total at most `tw (2k − 2) (2k + 2)` whose nonempty subset sums all have
the same colour, that is, `F(k) ≤ tw_{2k−2}(2k+2)`. `Erdos531FolkmanTower.proof` in
`Erdos531FolkmanTower/Proof.lean` is its proof.
-/
