module

public import Erdos531FolkmanTower.Statement
public import Erdos531FolkmanTower.Tower

/-!
# A tower bound for Folkman numbers (Erdős #531): proof

`Q a b n` (`Erdos531FolkmanTower/Cfg.lean`) says that every 2-colouring of the finite subsets of
ℕ has a red configuration of `a` pairwise disjoint nonempty subsets of `{0, …, n − 1}`, all of
whose nonempty unions are red, or a blue configuration of `b` such sets. It is proved by recursion
on `a` (`Q_base`, `Q_step`: greedy dichotomy plus a density box lemma on a mixed-radix grid). The
last step is carried out directly in the integers (`top`), which avoids the exponential loss of
encoding sets as integers. `Qtower` and `proof` do the tower arithmetic.
-/

@[expose] public section

namespace Erdos531FolkmanTower

lemma tw_add_two (h x : ℕ) : tw (h + 2) x = 2 ^ (2 ^ (tw h x)) := by
  simp only [tw, Function.iterate_succ_apply']

lemma Qtower (k : ℕ) (hk : 2 ≤ k) : ∀ a : ℕ, 1 ≤ a →
    ∃ n, Q a k n ∧ n + k + 2 ≤ tw (2 * a - 2) (2 * k + 2) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base =>
    refine ⟨k, Q_base k, ?_⟩
    show k + k + 2 ≤ 2 * k + 2
    omega
  | succ a ha ih =>
    obtain ⟨n, hQ, hn⟩ := ih
    refine ⟨_, Q_step a k n hQ, ?_⟩
    rw [show 2 * (a + 1) - 2 = (2 * a - 2) + 2 by omega, tw_add_two]
    calc (k + (n + W n (k - 1) + 1) ^ 2) ^ 2 + k + 2 ≤ 2 ^ (2 ^ (n + k + 2)) := budgetQ k n hk
      _ ≤ 2 ^ (2 ^ (tw (2 * a - 2) (2 * k + 2))) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)

theorem proof : statement := by
  intro k hk χ
  obtain ⟨n, hQ, hn⟩ := Qtower k hk (k - 1) (by omega)
  obtain ⟨A, hcard, hpos, hsum, hmono⟩ := top k n hk hQ χ
  refine ⟨A, hcard, hpos, ?_, hmono⟩
  rw [show 2 * k - 2 = (2 * (k - 1) - 2) + 2 by omega, tw_add_two]
  calc ∑ a ∈ A, a ≤ (W (n + 1) (k - 1) + 1) ^ k := hsum
    _ ≤ 2 ^ (2 ^ (n + k + 2)) := budgetTop k n hk
    _ ≤ 2 ^ (2 ^ (tw (2 * (k - 1) - 2) (2 * k + 2))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ## Corollary in the `sInf` form -/

/-- The two-colour Folkman number, verbatim from formal-conjectures PR #8743 @ f87a6256. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

/-- `F(k) ≤ tw_{2k−2}(2k+2)` for `k ≥ 2`, with `F` as in formal-conjectures PR #8743. -/
theorem F_le (k : ℕ) (hk : 2 ≤ k) : F k ≤ tw (2 * k - 2) (2 * k + 2) :=
  Nat.sInf_le (proof k hk)

end Erdos531FolkmanTower
