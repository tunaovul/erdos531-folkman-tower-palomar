module

public import Mathlib

/-! Greedy dichotomy: either a good point, or a dense bad slice. -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos531FolkmanTower

theorem dich (b L : ℕ) (hL : 0 < L) (Bad : Finset ℕ → (ℕ → ℕ) → Prop)
    (hloc : ∀ I p q, (∀ i ∈ I, p i = q i) → (Bad I p ↔ Bad I q)) :
    (∃ p : ℕ → ℕ, (∀ i < b, p i < L) ∧ ∀ I ⊆ range b, I.Nonempty → ¬ Bad I p) ∨
    (∃ j < b, ∃ I ⊆ range j, ∃ p : ℕ → ℕ, (∀ i < j, p i < L) ∧
      L ≤ 2 ^ (b - 1) * ((range L).filter
        (fun y => Bad (insert j I) (Function.update p j y))).card) := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have key : ∀ j ≤ b, ∃ p : ℕ → ℕ, (∀ i < j, p i < L) ∧
      ∀ I ⊆ range j, I.Nonempty → ¬ Bad I p := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro I hI hne
      obtain ⟨x, hx⟩ := hne
      have := hI hx
      simp at this
    | succ j ih =>
      intro hj
      obtain ⟨p, hp, hgood⟩ := ih (by omega)
      set Bd : Finset ℕ := (powerset (range j)).biUnion (fun I => (range L).filter
        (fun y => Bad (insert j I) (Function.update p j y))) with hBd
      have hcard : Bd.card < (range L).card := by
        rw [Finset.card_range]
        have hle : Bd.card ≤ ∑ I ∈ powerset (range j), ((range L).filter
            (fun y => Bad (insert j I) (Function.update p j y))).card := Finset.card_biUnion_le
        have hlt : ∑ I ∈ powerset (range j), 2 ^ (b - 1) * ((range L).filter
            (fun y => Bad (insert j I) (Function.update p j y))).card
            < ∑ _I ∈ powerset (range j), L := by
          apply Finset.sum_lt_sum_of_nonempty ⟨∅, by simp⟩
          intro I hI
          exact h2 j (by omega) I (Finset.mem_powerset.mp hI) p hp
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_powerset, Finset.card_range,
          smul_eq_mul] at hlt
        have hpow : 2 ^ j ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (b - 1) * Bd.card < 2 ^ (b - 1) * L := by
          calc 2 ^ (b - 1) * Bd.card ≤ 2 ^ (b - 1) * _ := Nat.mul_le_mul_left _ hle
            _ < 2 ^ j * L := hlt
            _ ≤ 2 ^ (b - 1) * L := Nat.mul_le_mul_right _ hpow
        exact Nat.lt_of_mul_lt_mul_left h3
      obtain ⟨y, hyL, hyB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      rw [Finset.mem_range] at hyL
      refine ⟨Function.update p j y, ?_, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · subst hij; simpa using hyL
        · rw [Function.update_of_ne hij]; exact hp i (by omega)
      · intro I hI hIne
        by_cases hjI : j ∈ I
        · have hI0 : I.erase j ⊆ range j := by
            intro c hc
            rw [Finset.mem_erase] at hc
            have := Finset.mem_range.mp (hI hc.2)
            rw [Finset.mem_range]; omega
          intro hbad
          apply hyB
          rw [hBd, Finset.mem_biUnion]
          refine ⟨I.erase j, Finset.mem_powerset.mpr hI0, ?_⟩
          rw [Finset.mem_filter, Finset.mem_range, Finset.insert_erase hjI]
          exact ⟨hyL, hbad⟩
        · have hI0 : I ⊆ range j := by
            intro c hc
            have := Finset.mem_range.mp (hI hc)
            have : c ≠ j := fun h => hjI (h ▸ hc)
            rw [Finset.mem_range]; omega
          rw [hloc I (Function.update p j y) p (by
            intro i hi
            have : i ≠ j := fun h => hjI (h ▸ hi)
            rw [Function.update_of_ne this])]
          exact hgood I hI0 hIne
  obtain ⟨p, hp, hgood⟩ := key b le_rfl
  obtain ⟨I, hI, hIne, hbad⟩ := h1 p hp
  exact hgood I hI hIne hbad

end Erdos531FolkmanTower
