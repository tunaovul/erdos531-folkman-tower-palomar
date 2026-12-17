module

public import Erdos531FolkmanTower.Box
public import Erdos531FolkmanTower.Dich
public import Erdos531FolkmanTower.Cfg

/-! Recursion step on set systems: `Q a b d → Q (a+1) b n`. -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos531FolkmanTower

def idx (i c t : ℕ) : ℕ := Nat.pair i (Nat.pair c t)

lemma idx_inj {i c t i' c' t' : ℕ} (h : idx i c t = idx i' c' t') : i = i' ∧ c = c' ∧ t = t' := by
  unfold idx at h
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h
  exact h

lemma idx_lt (b d L i c t : ℕ) (hi : i < b) (hc : c ≤ d) (ht : t < L) :
    idx i c t < (b + (d + L + 1) ^ 2) ^ 2 := by
  unfold idx
  have h1 : Nat.pair c t < (d + L + 1) ^ 2 :=
    lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq c t)
      (Nat.pow_le_pow_left (by have := max_le (a := c) (b := t) (c := d + L) (by omega) (by omega); omega) 2)
  exact lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq i _)
    (Nat.pow_le_pow_left (by
      have := max_le (a := i) (b := Nat.pair c t) (c := b + (d + L + 1) ^ 2 - 1)
        (by omega) (by omega)
      omega) 2)

def Sg (d L i : ℕ) (v : ℕ → ℕ) : Finset ℕ :=
  insert (idx i d 0) ((range d).biUnion (fun c => (range (min (v c) L)).image (idx i c)))

lemma mem_Sg {d L i : ℕ} {v : ℕ → ℕ} {x : ℕ} :
    x ∈ Sg d L i v ↔ x = idx i d 0 ∨ ∃ c, c < d ∧ ∃ t, t < min (v c) L ∧ idx i c t = x := by
  simp only [Sg, mem_insert, mem_biUnion, mem_range, mem_image]

theorem Q_step (a b d : ℕ) (hQ : Q a b d) :
    Q (a + 1) b ((b + (d + W d (b - 1) + 1) ^ 2) ^ 2) := by
  intro χ
  set L := W d (b - 1) with hL
  have hLpos : 0 < L := W_pos _ _
  set n := (b + (d + L + 1) ^ 2) ^ 2 with hn
  have hSgsub : ∀ i < b, ∀ v, Sg d L i v ⊆ range n := by
    intro i hi v x hx
    rw [mem_range]
    rcases mem_Sg.mp hx with rfl | ⟨c, hc, t, ht, rfl⟩
    · exact idx_lt b d L i d 0 hi le_rfl hLpos
    · exact idx_lt b d L i c t hi hc.le (lt_of_lt_of_le ht (min_le_right _ _))
  have hSgdisj : ∀ i i' v v', i ≠ i' → Disjoint (Sg d L i v) (Sg d L i' v') := by
    intro i i' v v' hii
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hii
    rcases mem_Sg.mp hx with rfl | ⟨c, hc, t, ht, rfl⟩ <;>
      rcases mem_Sg.mp hx' with h | ⟨c', hc', t', ht', h⟩
    · exact (idx_inj h).1
    · exact (idx_inj h).1.symm
    · exact (idx_inj h).1
    · exact (idx_inj h).1.symm
  rcases dich b L hLpos
    (fun I p => χ (I.biUnion (fun i => Sg d L i (digits d (b - 1) (p i)))) = true) (by
    intro I p q hpq
    have : I.biUnion (fun i => Sg d L i (digits d (b - 1) (p i)))
        = I.biUnion (fun i => Sg d L i (digits d (b - 1) (q i))) := by
      apply Finset.biUnion_congr rfl
      intro i hi; rw [hpq i hi]
    rw [this]) with ⟨p, hp, hgood⟩ | ⟨j, hj, I, hI, p, hp, hdense⟩
  · right
    refine ⟨fun i => Sg d L i (digits d (b - 1) (p i)), ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨⟨idx i d 0, mem_Sg.mpr (Or.inl rfl)⟩, hSgsub i hi _⟩
    · intro i _ i' _ hii
      exact hSgdisj i i' _ _ hii
    · intro T hT hTne
      exact Bool.eq_false_iff.mpr (hgood T hT hTne)
  · set Cst := I.biUnion (fun i => Sg d L i (digits d (b - 1) (p i))) with hCst
    have hjI : j ∉ I := fun h => by have := mem_range.mp (hI h); omega
    have hval : ∀ y, (insert j I).biUnion
        (fun i => Sg d L i (digits d (b - 1) (Function.update p j y i)))
        = Sg d L j (digits d (b - 1) y) ∪ Cst := by
      intro y
      rw [Finset.biUnion_insert, Function.update_self]
      congr 1
      apply Finset.biUnion_congr rfl
      intro i hi
      have : i ≠ j := fun h => hjI (h ▸ hi)
      rw [Function.update_of_ne this]
    simp only [hval] at hdense
    obtain ⟨α, α', u, s, h1, -, -, -, h5⟩ := box d (b - 1)
      (fun v _ => χ (Sg d L j v ∪ Cst) = true) (by convert hdense)
    set B : ℕ → Finset ℕ := fun c => (Ico (α c) (α' c)).image (idx j c) with hB
    have memB : ∀ c x, x ∈ B c ↔ ∃ t, (α c ≤ t ∧ t < α' c) ∧ idx j c t = x := by
      intro c x; simp only [hB, mem_image, mem_Ico]
    set B0 := Sg d L j α ∪ Cst with hB0
    have hmix : ∀ J ⊆ range d,
        Sg d L j (fun c => if c ∈ J then α' c else α c) ∪ Cst = B0 ∪ J.biUnion B := by
      intro J hJ
      rw [hB0, Finset.union_right_comm]
      congr 1
      ext x
      rw [mem_union, mem_Sg, mem_Sg, mem_biUnion]
      constructor
      · rintro (rfl | ⟨c, hc, t, ht, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases hcJ : c ∈ J
          · rw [ite_eq_left hcJ] at ht
            by_cases hta : t < α c
            · exact Or.inl (Or.inr ⟨c, hc, t, lt_min hta (lt_of_lt_of_le ht (min_le_right _ _)), rfl⟩)
            · exact Or.inr ⟨c, hcJ, (memB c _).mpr
                ⟨t, ⟨by omega, lt_of_lt_of_le ht (min_le_left _ _)⟩, rfl⟩⟩
          · rw [ite_eq_right hcJ] at ht
            exact Or.inl (Or.inr ⟨c, hc, t, ht, rfl⟩)
      · rintro ((rfl | ⟨c, hc, t, ht, rfl⟩) | ⟨c, hcJ, hx⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨c, hc, t, ?_, rfl⟩
          have h1c := (h1 c hc).1
          have htL := lt_of_lt_of_le ht (min_le_right _ _)
          have hta := lt_of_lt_of_le ht (min_le_left _ _)
          split_ifs
          · exact lt_min (by omega) htL
          · exact lt_min hta htL
        · obtain ⟨t, ⟨_, ht2⟩, rfl⟩ := (memB c _).mp hx
          have hc := mem_range.mp (hJ hcJ)
          refine Or.inr ⟨c, hc, t, ?_, rfl⟩
          rw [ite_eq_left hcJ]
          exact lt_min ht2 (lt_trans ht2 (h1 c hc).2)
    have hBsub : ∀ E : Finset ℕ, E ⊆ range d → E.biUnion B ⊆ range n := by
      intro E hE x hx
      obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
      obtain ⟨t, ⟨_, ht2⟩, rfl⟩ := (memB c _).mp hx
      have hcd := mem_range.mp (hE hc)
      rw [mem_range]
      exact idx_lt b d L j c t hj hcd.le (lt_trans ht2 (h1 c hcd).2)
    have hBne : ∀ E : Finset ℕ, E.Nonempty → E ⊆ range d → (E.biUnion B).Nonempty := by
      intro E ⟨c, hc⟩ hE
      have hcd := mem_range.mp (hE hc)
      exact ⟨idx j c (α c), mem_biUnion.mpr ⟨c, hc, (memB c _).mpr
        ⟨α c, ⟨le_rfl, (h1 c hcd).1⟩, rfl⟩⟩⟩
    have hBdisj : ∀ E E' : Finset ℕ, Disjoint E E' → Disjoint (E.biUnion B) (E'.biUnion B) := by
      intro E E' hEE
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
      obtain ⟨c', hc', hx'⟩ := mem_biUnion.mp hx'
      obtain ⟨t, _, rfl⟩ := (memB c _).mp hx
      obtain ⟨t', _, h⟩ := (memB c' _).mp hx'
      have := (idx_inj h).2.1
      subst this
      exact Finset.disjoint_left.mp hEE hc hc'
    have hB0disj : ∀ E : Finset ℕ, E ⊆ range d → Disjoint (E.biUnion B) B0 := by
      intro E hE
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
      obtain ⟨t, ⟨ht1, _⟩, rfl⟩ := (memB c _).mp hx
      have hcd := mem_range.mp (hE hc)
      rw [hB0, mem_union] at hx'
      rcases hx' with hx' | hx'
      · rcases mem_Sg.mp hx' with h | ⟨c', hc', t', ht', h⟩
        · have := (idx_inj h).2.1; omega
        · obtain ⟨-, h2, h3⟩ := idx_inj h
          subst h2; subst h3
          have := lt_of_lt_of_le ht' (min_le_left _ _)
          omega
      · rw [hCst] at hx'
        obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp hx'
        have hij : i ≠ j := fun h => hjI (h ▸ hi)
        rcases mem_Sg.mp hx' with h | ⟨c', hc', t', ht', h⟩
        · exact hij (idx_inj h).1.symm
        · exact hij (idx_inj h).1
    have hB0sub : B0 ⊆ range n := by
      rw [hB0, hCst]
      apply Finset.union_subset (hSgsub j hj _)
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact hSgsub i (by have := mem_range.mp (hI hi); omega) _ hx
    rcases hQ (fun U => χ (U.biUnion B)) with ⟨E, hE1, hE2, hE3⟩ | ⟨E, hE1, hE2, hE3⟩
    · left
      refine ⟨fun i => if i < a then (E i).biUnion B else B0, ?_, ?_, ?_⟩
      · intro i _
        by_cases hi : i < a
        · simp only [ite_eq_left hi]
          exact ⟨hBne _ (hE1 i hi).1 (hE1 i hi).2, hBsub _ (hE1 i hi).2⟩
        · simp only [ite_eq_right hi]
          exact ⟨⟨idx j d 0, by rw [hB0, mem_union]; exact Or.inl (mem_Sg.mpr (Or.inl rfl))⟩,
            hB0sub⟩
      · intro i hi i' hi' hii
        by_cases h1' : i < a <;> by_cases h2' : i' < a
        · simp only [ite_eq_left h1', ite_eq_left h2']
          exact hBdisj _ _ (hE2 i h1' i' h2' hii)
        · simp only [ite_eq_left h1', ite_eq_right h2']
          exact hB0disj _ (hE1 i h1').2
        · simp only [ite_eq_right h1', ite_eq_left h2']
          exact (hB0disj _ (hE1 i' h2').2).symm
        · omega
      · intro T hT hTne
        have hcongr : ∀ T0 : Finset ℕ, T0 ⊆ range a →
            T0.biUnion (fun i => if i < a then (E i).biUnion B else B0)
              = (T0.biUnion E).biUnion B := by
          intro T0 hT0
          rw [Finset.biUnion_biUnion]
          apply Finset.biUnion_congr rfl
          intro i hi
          rw [ite_eq_left (mem_range.mp (hT0 hi))]
        by_cases haT : a ∈ T
        · have hT0 : T.erase a ⊆ range a := by
            intro i hi
            rw [Finset.mem_erase] at hi
            have := mem_range.mp (hT hi.2)
            rw [mem_range]; omega
          rw [← Finset.insert_erase haT, Finset.biUnion_insert, hcongr _ hT0,
            ite_eq_right (lt_irrefl _)]
          have hsub := biUnion_sub E a d hE1 _ hT0
          rw [← hmix _ hsub]
          exact h5 _ hsub
        · have hT0 : T ⊆ range a := by
            intro i hi
            have := mem_range.mp (hT hi)
            have : i ≠ a := fun h => haT (h ▸ hi)
            rw [mem_range]; omega
          rw [hcongr _ hT0]
          exact hE3 T hT0 hTne
    · right
      refine ⟨fun i => (E i).biUnion B, ?_, ?_, ?_⟩
      · intro i hi
        exact ⟨hBne _ (hE1 i hi).1 (hE1 i hi).2, hBsub _ (hE1 i hi).2⟩
      · intro i hi i' hi' hii
        exact hBdisj _ _ (hE2 i hi i' hi' hii)
      · intro T hT hTne
        rw [← Finset.biUnion_biUnion]
        exact hE3 T hT hTne

end Erdos531FolkmanTower
