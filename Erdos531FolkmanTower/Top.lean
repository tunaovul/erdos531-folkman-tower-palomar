module

public import Erdos531FolkmanTower.Box
public import Erdos531FolkmanTower.Dich
public import Erdos531FolkmanTower.Cfg

/-! Top level: integers, no encoding loss. -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos531FolkmanTower

theorem top (k d : ℕ) (hk : 2 ≤ k) (hQ : Q (k - 1) k d) (χ : ℕ → Bool) :
    ∃ A : Finset ℕ, A.card = k ∧ (∀ x ∈ A, 0 < x) ∧
      ∑ x ∈ A, x ≤ (W (d + 1) (k - 1) + 1) ^ k ∧
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ x ∈ S, x) = χ (∑ x ∈ T, x) := by
  set L := W (d + 1) (k - 1) with hL
  have hLpos : 0 < L := W_pos _ _
  set Ω := L + 1 with hΩ
  have hΩpos : 0 < Ω := by omega
  have hpowpos : ∀ i, 0 < Ω ^ i := fun i => by positivity
  rcases dich k L hLpos (fun I p => χ (∑ i ∈ I, (p i + 1) * Ω ^ i) = true) (by
    intro I p q hpq
    have : ∑ i ∈ I, (p i + 1) * Ω ^ i = ∑ i ∈ I, (q i + 1) * Ω ^ i :=
      Finset.sum_congr rfl (fun i hi => by rw [hpq i hi])
    rw [this]) with ⟨p, hp, hgood⟩ | ⟨j, hj, I, hI, p, hp, hdense⟩
  · -- sparse: blue configuration
    have hmono : ∀ i i', i' < k → i < i' → (p i + 1) * Ω ^ i < (p i' + 1) * Ω ^ i' := by
      intro i i' hi' hii'
      calc (p i + 1) * Ω ^ i < Ω * Ω ^ i :=
            Nat.mul_lt_mul_of_pos_right (by have := hp i (by omega); omega) (hpowpos i)
        _ = Ω ^ (i + 1) := by ring
        _ ≤ Ω ^ i' := Nat.pow_le_pow_right hΩpos hii'
        _ ≤ (p i' + 1) * Ω ^ i' := Nat.le_mul_of_pos_left _ (by omega)
    refine finish χ (fun i => (p i + 1) * Ω ^ i) k _ false ?_ ?_ ?_ ?_
    · intro i _; exact Nat.mul_pos (by omega) (hpowpos i)
    · intro i hi i' hi' h
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact absurd h (hmono i i' hi' h1).ne
      · exact absurd h (hmono i' i hi h1).ne'
    · exact (radix_lt (fun i => p i + 1) Ω k (fun i hi => by have := hp i hi; omega)).le
    · intro I hI hne
      exact Bool.eq_false_iff.mpr (hgood I hI hne)
  · -- dense: red cube
    set c0 := ∑ i ∈ I, (p i + 1) * Ω ^ i with hc0
    have hjI : j ∉ I := fun h => by have := mem_range.mp (hI h); omega
    have hval : ∀ y, ∑ i ∈ insert j I, (Function.update p j y i + 1) * Ω ^ i
        = (y + 1) * Ω ^ j + c0 := by
      intro y
      rw [Finset.sum_insert hjI, Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have : i ≠ j := fun h => hjI (h ▸ hi)
      rw [Function.update_of_ne this]
    simp only [hval] at hdense
    have hc0lt : c0 < Ω ^ j := by
      calc c0 ≤ ∑ i ∈ range j, (p i + 1) * Ω ^ i :=
            Finset.sum_le_sum_of_subset hI
        _ < Ω ^ j := radix_lt (fun i => p i + 1) Ω j (fun i hi => by have := hp i hi; omega)
    obtain ⟨α, α', u, s, -, h2, h3, h4, h5⟩ := box (d + 1) (k - 1)
      (fun _ z => χ ((z + 1) * Ω ^ j + c0) = true) (by convert hdense)
    rw [Finset.sum_range_succ] at h4
    have hsd := h3 d (by omega)
    set sd := ∑ c ∈ range d, s c with hsd'
    have hΩj : Ω ^ (j + 1) ≤ Ω ^ k := Nat.pow_le_pow_right hΩpos hj
    have hΩj' : Ω ^ (j + 1) = Ω * Ω ^ j := by ring
    have hEsum : ∀ (E : ℕ → Finset ℕ) (m : ℕ), (∀ i < m, (E i).Nonempty ∧ E i ⊆ range d) →
        ∀ T ⊆ range m, ∑ c ∈ T.biUnion E, s c ≤ sd := by
      intro E m hE1 T hT
      exact Finset.sum_le_sum_of_subset (biUnion_sub E m d hE1 T hT)
    have hEpos : ∀ (E : Finset ℕ), E.Nonempty → E ⊆ range d → 0 < ∑ c ∈ E, s c := by
      intro E ⟨c, hc⟩ hE
      have h1 : 0 < s c := h2 c (by have := mem_range.mp (hE hc); omega)
      have h2' : s c ≤ ∑ c ∈ E, s c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
      omega
    have hEne : ∀ (E E' : Finset ℕ), E.Nonempty → E ⊆ range d → E'.Nonempty → E' ⊆ range d →
        Disjoint E E' → (∑ c ∈ E, s c) * Ω ^ j ≠ (∑ c ∈ E', s c) * Ω ^ j := by
      intro E E' hne hE hne' hE' hdis h
      have hsub : range d ⊆ range (d + 1) := Finset.range_subset_range.mpr (by omega)
      exact si_ne s (d + 1) h3 E E' (hE.trans hsub) (hE'.trans hsub) hne hne' hdis
        (Nat.eq_of_mul_eq_mul_right (hpowpos j) h)
    rcases hQ (fun U => χ ((∑ c ∈ U, s c) * Ω ^ j)) with ⟨E, hE1, hE2, hE3⟩ | ⟨E, hE1, hE2, hE3⟩
    · -- red (k-1)-configuration plus the base
      have hk1 : k = (k - 1) + 1 := by omega
      set base := (u + s d + 1) * Ω ^ j + c0 with hbase
      have hTsum : ∀ T ⊆ range (k - 1),
          ∑ i ∈ T, (if i < k - 1 then (∑ c ∈ E i, s c) * Ω ^ j else base)
            = (∑ c ∈ T.biUnion E, s c) * Ω ^ j := by
        intro T hT
        rw [← sum_cfg E s (k - 1) hE2 T hT, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_left (mem_range.mp (hT hi))]
      have hsmall : ∀ i < k - 1, (∑ c ∈ E i, s c) * Ω ^ j < base := by
        intro i hi
        have h1 : ∑ c ∈ E i, s c ≤ sd := Finset.sum_le_sum_of_subset (hE1 i hi).2
        have h2' : (∑ c ∈ E i, s c) * Ω ^ j < (u + s d + 1) * Ω ^ j :=
          Nat.mul_lt_mul_of_pos_right (by omega) (hpowpos j)
        omega
      rw [hk1]
      refine finish χ (fun i => if i < k - 1 then (∑ c ∈ E i, s c) * Ω ^ j else base)
        (k - 1 + 1) _ true ?_ ?_ ?_ ?_
      · intro i _
        by_cases hi : i < k - 1
        · simp only [ite_eq_left hi]
          exact Nat.mul_pos (hEpos _ (hE1 i hi).1 (hE1 i hi).2) (hpowpos j)
        · simp only [ite_eq_right hi]
          have : 0 < (u + s d + 1) * Ω ^ j := Nat.mul_pos (by omega) (hpowpos j)
          omega
      · intro i hi i' hi' h
        by_cases h1 : i < k - 1 <;> by_cases h2' : i' < k - 1
        · simp only [ite_eq_left h1, ite_eq_left h2'] at h
          by_contra hne
          exact hEne _ _ (hE1 i h1).1 (hE1 i h1).2 (hE1 i' h2').1 (hE1 i' h2').2
            (hE2 i h1 i' h2' hne) h
        · simp only [ite_eq_left h1, ite_eq_right h2'] at h
          exact absurd h (hsmall i h1).ne
        · simp only [ite_eq_right h1, ite_eq_left h2'] at h
          exact absurd h (hsmall i' h2').ne'
        · omega
      · rw [Finset.sum_range_succ, hTsum _ (Finset.Subset.refl _), ite_eq_right (lt_irrefl _)]
        have h1 := hEsum E (k - 1) hE1 (range (k - 1)) (Finset.Subset.refl _)
        have h2' : (∑ c ∈ (range (k - 1)).biUnion E, s c) * Ω ^ j + (u + s d + 1) * Ω ^ j
            ≤ L * Ω ^ j := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have h3' : L * Ω ^ j + Ω ^ j = Ω ^ (j + 1) := by rw [hΩj', hΩ]; ring
        rw [← hk1]
        omega
      · intro T hT hTne
        by_cases hkT : (k - 1) ∈ T
        · have hT0 : T.erase (k - 1) ⊆ range (k - 1) := by
            intro i hi
            rw [Finset.mem_erase] at hi
            have := mem_range.mp (hT hi.2)
            rw [mem_range]; omega
          rw [← Finset.add_sum_erase T _ hkT, hTsum _ hT0, ite_eq_right (lt_irrefl _)]
          have hsubd := biUnion_sub E (k - 1) d hE1 _ hT0
          have hdn : d ∉ (T.erase (k - 1)).biUnion E := fun h => by
            have := mem_range.mp (hsubd h); omega
          have key := h5 (insert d ((T.erase (k - 1)).biUnion E)) (by
            intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hc
            · simp
            · have := mem_range.mp (hsubd hc); rw [mem_range]; omega)
          rw [Finset.sum_insert hdn] at key
          have : base + (∑ c ∈ (T.erase (k - 1)).biUnion E, s c) * Ω ^ j
              = (u + (s d + ∑ c ∈ (T.erase (k - 1)).biUnion E, s c) + 1) * Ω ^ j + c0 := by
            rw [hbase]; ring
          rw [this]; exact key
        · have hT0 : T ⊆ range (k - 1) := by
            intro i hi
            have := mem_range.mp (hT hi)
            have : i ≠ k - 1 := fun h => hkT (h ▸ hi)
            rw [mem_range]; omega
          rw [hTsum _ hT0]
          exact hE3 T hT0 hTne
    · -- blue k-configuration among the steps
      have hTsum : ∀ T ⊆ range k, ∑ i ∈ T, (∑ c ∈ E i, s c) * Ω ^ j
            = (∑ c ∈ T.biUnion E, s c) * Ω ^ j := by
        intro T hT
        rw [← sum_cfg E s k hE2 T hT, Finset.sum_mul]
      refine finish χ (fun i => (∑ c ∈ E i, s c) * Ω ^ j) k _ false ?_ ?_ ?_ ?_
      · intro i hi
        exact Nat.mul_pos (hEpos _ (hE1 i hi).1 (hE1 i hi).2) (hpowpos j)
      · intro i hi i' hi' h
        by_contra hne
        exact hEne _ _ (hE1 i hi).1 (hE1 i hi).2 (hE1 i' hi').1 (hE1 i' hi').2
          (hE2 i hi i' hi' hne) h
      · rw [hTsum _ (Finset.Subset.refl _)]
        have h1 := hEsum E k hE1 (range k) (Finset.Subset.refl _)
        have h2' : (∑ c ∈ (range k).biUnion E, s c) * Ω ^ j ≤ L * Ω ^ j :=
          Nat.mul_le_mul_right _ (by omega)
        have h3' : L * Ω ^ j + Ω ^ j = Ω ^ (j + 1) := by rw [hΩj', hΩ]; ring
        have := hpowpos j
        omega
      · intro T hT hTne
        rw [hTsum _ hT]
        exact hE3 T hT hTne

end Erdos531FolkmanTower
