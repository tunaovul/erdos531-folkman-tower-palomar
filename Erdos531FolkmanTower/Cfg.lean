module

public import Mathlib

/-! Configurations of disjoint sets with monochromatic unions; small helper lemmas. -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos531FolkmanTower

def Cfg (χ : Finset ℕ → Bool) (col : Bool) (m n : ℕ) : Prop :=
  ∃ D : ℕ → Finset ℕ, (∀ j < m, (D j).Nonempty ∧ D j ⊆ range n) ∧
    (∀ i < m, ∀ j < m, i ≠ j → Disjoint (D i) (D j)) ∧
    ∀ T ⊆ range m, T.Nonempty → χ (T.biUnion D) = col

def Q (a b n : ℕ) : Prop := ∀ χ : Finset ℕ → Bool, Cfg χ true a n ∨ Cfg χ false b n

theorem Q_base (b : ℕ) : Q 1 b b := by
  intro χ
  by_cases h : ∃ T ⊆ range b, T.Nonempty ∧ χ (T.biUnion fun i => ({i} : Finset ℕ)) = true
  · obtain ⟨T, hT, hTne, hχ⟩ := h
    left
    have hTT : T.biUnion (fun i => ({i} : Finset ℕ)) = T := Finset.biUnion_singleton_eq_self
    rw [hTT] at hχ
    refine ⟨fun _ => T, fun j _ => ⟨hTne, hT⟩, ?_, ?_⟩
    · intro i hi j hj hij; omega
    · intro T' hT' hT'ne
      have : T'.biUnion (fun _ => T) = T := by
        ext x; simp only [mem_biUnion]; constructor
        · rintro ⟨_, _, hx⟩; exact hx
        · intro hx; obtain ⟨t, ht⟩ := hT'ne; exact ⟨t, ht, hx⟩
      rw [this]; exact hχ
  · right
    push Not at h
    refine ⟨fun i => {i}, ?_, ?_, ?_⟩
    · intro j hj; exact ⟨singleton_nonempty j, by simpa using hj⟩
    · intro i _ j _ hij; simpa using hij
    · intro T hT hTne
      exact Bool.eq_false_iff.mpr (h T hT hTne)

theorem si_sum_lt (s : ℕ → ℕ) (n : ℕ) (hsi : ∀ j < n, ∑ c ∈ range j, s c < s j)
    (E E' : Finset ℕ) (hE' : E' ⊆ range n) (m : ℕ) (hm : m ∈ E') (hE : ∀ c ∈ E, c < m) :
    ∑ c ∈ E, s c < ∑ c ∈ E', s c := by
  calc ∑ c ∈ E, s c ≤ ∑ c ∈ range m, s c :=
        Finset.sum_le_sum_of_subset (fun c hc => mem_range.mpr (hE c hc))
    _ < s m := hsi m (mem_range.mp (hE' hm))
    _ ≤ ∑ c ∈ E', s c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm

theorem si_ne (s : ℕ → ℕ) (n : ℕ) (hsi : ∀ j < n, ∑ c ∈ range j, s c < s j)
    (E E' : Finset ℕ) (hE : E ⊆ range n) (hE' : E' ⊆ range n) (hne : E.Nonempty)
    (hne' : E'.Nonempty) (hd : Disjoint E E') : ∑ c ∈ E, s c ≠ ∑ c ∈ E', s c := by
  have hmE := Finset.max'_mem E hne
  have hmE' := Finset.max'_mem E' hne'
  have hneq : E.max' hne ≠ E'.max' hne' := by
    intro h; exact Finset.disjoint_left.mp hd hmE (h ▸ hmE')
  rcases lt_or_gt_of_ne hneq with h | h
  · exact (si_sum_lt s n hsi E E' hE' _ hmE'
      (fun c hc => lt_of_le_of_lt (Finset.le_max' E c hc) h)).ne
  · exact (si_sum_lt s n hsi E' E hE _ hmE
      (fun c hc => lt_of_le_of_lt (Finset.le_max' E' c hc) h)).ne'

theorem finish (χ : ℕ → Bool) (a : ℕ → ℕ) (m N : ℕ) (col : Bool)
    (hpos : ∀ i < m, 0 < a i) (hinj : ∀ i < m, ∀ j < m, a i = a j → i = j)
    (hsum : ∑ i ∈ range m, a i ≤ N)
    (hcol : ∀ I ⊆ range m, I.Nonempty → χ (∑ i ∈ I, a i) = col) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∑ x ∈ A, x ≤ N ∧
      ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ x ∈ S, x) = χ (∑ x ∈ T, x) := by
  have hinjOn : Set.InjOn a (range m : Set ℕ) := by
    intro i hi j hj h
    exact hinj i (by simpa using hi) j (by simpa using hj) h
  refine ⟨(range m).image a, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinjOn, card_range]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hpos i (mem_range.mp hi)
  · rw [Finset.sum_image (fun i hi j hj h => hinjOn hi hj h)]; exact hsum
  · have key : ∀ S ⊆ (range m).image a, S.Nonempty → χ (∑ x ∈ S, x) = col := by
      intro S hS hSne
      obtain ⟨I, hI, rfl⟩ := Finset.subset_image_iff.mp hS
      rw [Finset.sum_image (fun i hi j hj h => hinjOn (hI hi) (hI hj) h)]
      exact hcol I hI (Finset.image_nonempty.mp hSne)
    intro S hS T hT hSne hTne
    rw [key S hS hSne, key T hT hTne]

end Erdos531FolkmanTower

namespace Erdos531FolkmanTower
open Finset
open scoped Classical

theorem sum_cfg (E : ℕ → Finset ℕ) (s : ℕ → ℕ) (m : ℕ)
    (hE2 : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (E i) (E j)) (T : Finset ℕ) (hT : T ⊆ range m) :
    ∑ i ∈ T, ∑ c ∈ E i, s c = ∑ c ∈ T.biUnion E, s c := by
  rw [Finset.sum_biUnion]
  intro i hi j hj hij
  exact hE2 i (mem_range.mp (hT hi)) j (mem_range.mp (hT hj)) hij

theorem biUnion_sub (E : ℕ → Finset ℕ) (m n : ℕ)
    (hE1 : ∀ j < m, (E j).Nonempty ∧ E j ⊆ range n) (T : Finset ℕ) (hT : T ⊆ range m) :
    T.biUnion E ⊆ range n := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
  exact (hE1 i (mem_range.mp (hT hi))).2 hx

theorem radix_lt (c : ℕ → ℕ) (Ω : ℕ) : ∀ j : ℕ, (∀ i < j, c i + 1 ≤ Ω) →
    ∑ i ∈ range j, c i * Ω ^ i < Ω ^ j
  | 0, _ => by simp
  | j + 1, h => by
      have ih := radix_lt c Ω j (fun i hi => h i (by omega))
      rw [Finset.sum_range_succ, pow_succ]
      have := Nat.mul_le_mul_right (Ω ^ j) (h j (by omega))
      nlinarith

end Erdos531FolkmanTower
