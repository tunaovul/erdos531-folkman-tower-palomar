module

public import Erdos531FolkmanTower.QStep
public import Erdos531FolkmanTower.Top

/-! Arithmetic of the recursion. -/

@[expose] public section

open Finset

namespace Erdos531FolkmanTower

lemma sq_le_two_pow : ∀ k : ℕ, k ^ 2 ≤ 2 ^ (k + 1) ∧ 2 * k + 1 ≤ 2 ^ (k + 1)
  | 0 => by norm_num
  | k + 1 => by
      obtain ⟨h1, h2⟩ := sq_le_two_pow k
      have h3 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      have h4 : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      constructor
      · rw [h3]; nlinarith
      · rw [h3]; omega

lemma add_two_le_two_pow (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem budgetQ (k d : ℕ) (hk : 2 ≤ k) :
    (k + (d + W d (k - 1) + 1) ^ 2) ^ 2 + k + 2 ≤ 2 ^ (2 ^ (d + k + 2)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (k * 2 ^ d) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_two_pow
  have hW : W d (k - 1) ≤ X := by
    have h := W_closed d (k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    calc W d (k - 1) ≤ W d (k - 1) * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [h, hX]
  have hd : d + 1 ≤ X := by
    have h1 : d < 2 ^ d := Nat.lt_two_pow_self
    have h2 : 2 ^ d ≤ k * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : k * 2 ^ d < 2 ^ (k * 2 ^ d) := Nat.lt_two_pow_self
    omega
  have hk' : k ≤ X := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (k * 2 ^ d) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hA : (d + W d (k - 1) + 1) ^ 2 ≤ 4 * X ^ 2 := by
    calc (d + W d (k - 1) + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * X ^ 2 := by ring
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hB : (k + (d + W d (k - 1) + 1) ^ 2) ^ 2 ≤ 25 * X ^ 4 := by
    calc (k + (d + W d (k - 1) + 1) ^ 2) ^ 2 ≤ (5 * X ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ = 25 * X ^ 4 := by ring
  have hX4 : X ≤ X ^ 4 := by
    calc X ≤ X ^ 2 := hX2
      _ ≤ (X ^ 2) ^ 2 := by nlinarith
      _ = X ^ 4 := by ring
  have hC : (k + (d + W d (k - 1) + 1) ^ 2) ^ 2 + k + 2 ≤ 32 * X ^ 4 := by omega
  have hD : 32 * X ^ 4 = 2 ^ (5 + k * 2 ^ d * 4) := by
    rw [hX, ← pow_mul, pow_add]; norm_num
  have hk2 := add_two_le_two_pow k hk
  have hE : 5 + k * 2 ^ d * 4 ≤ 2 ^ (d + k + 2) := by
    have h1 : 2 ^ (d + k + 2) = 2 ^ d * 2 ^ k * 4 := by rw [pow_add, pow_add]; norm_num
    have h2 : 2 ^ d * (k + 2) ≤ 2 ^ d * 2 ^ k := Nat.mul_le_mul_left _ hk2
    have h3 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [h1]; nlinarith
  calc (k + (d + W d (k - 1) + 1) ^ 2) ^ 2 + k + 2 ≤ 32 * X ^ 4 := hC
    _ = 2 ^ (5 + k * 2 ^ d * 4) := hD
    _ ≤ 2 ^ (2 ^ (d + k + 2)) := Nat.pow_le_pow_right (by norm_num) hE

theorem budgetTop (k d : ℕ) (hk : 2 ≤ k) :
    (W (d + 1) (k - 1) + 1) ^ k ≤ 2 ^ (2 ^ (d + k + 2)) := by
  have h := W_closed (d + 1) (k - 1)
  rw [show k - 1 + 1 = k by omega] at h
  have hWpos := W_pos (d + 1) (k - 1)
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW1 : W (d + 1) (k - 1) + 1 ≤ 2 ^ (k * 2 ^ (d + 1)) := by
    rw [← h]
    have := Nat.mul_le_mul_left (W (d + 1) (k - 1)) h2k
    omega
  have hE : k * 2 ^ (d + 1) * k ≤ 2 ^ (d + k + 2) := by
    have h1 : 2 ^ (d + k + 2) = 2 ^ (d + 1) * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have h2 := (sq_le_two_pow k).1
    rw [h1]
    calc k * 2 ^ (d + 1) * k = 2 ^ (d + 1) * k ^ 2 := by ring
      _ ≤ 2 ^ (d + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ h2
  calc (W (d + 1) (k - 1) + 1) ^ k ≤ (2 ^ (k * 2 ^ (d + 1))) ^ k := Nat.pow_le_pow_left hW1 k
    _ = 2 ^ (k * 2 ^ (d + 1) * k) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (d + k + 2)) := Nat.pow_le_pow_right (by norm_num) hE

end Erdos531FolkmanTower
