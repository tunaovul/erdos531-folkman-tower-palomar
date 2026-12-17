module

public import Mathlib

/-! Density box lemma on a mixed-radix grid: if a relation holds on at least a `2^{-e}` fraction of
the grid `[0, W D e)`, it holds on a whole `D`-dimensional box `u + ∑_{c ∈ J} s c`, `J ⊆ [0, D)`,
with superincreasing steps `s`. Each dimension costs one pair-counting step (`kst`). -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos531FolkmanTower

/-- Grid size for a `D`-dimensional box at density `2^{-e}`. -/
def W : ℕ → ℕ → ℕ
  | 0, _ => 1
  | D + 1, e => W D (2 * e + 1) * 2 ^ (e + 1)

lemma W_pos : ∀ (D e : ℕ), 0 < W D e
  | 0, _ => by simp [W]
  | D + 1, e => by
      have := W_pos D (2 * e + 1)
      simp only [W]; positivity

lemma W_closed : ∀ (D e : ℕ), W D e * 2 ^ (e + 1) = 2 ^ ((e + 1) * 2 ^ D)
  | 0, e => by simp [W]
  | D + 1, e => by
      have h := W_closed D (2 * e + 1)
      simp only [W]
      calc W D (2 * e + 1) * 2 ^ (e + 1) * 2 ^ (e + 1)
          = W D (2 * e + 1) * 2 ^ (2 * e + 1 + 1) := by ring
        _ = 2 ^ ((2 * e + 1 + 1) * 2 ^ D) := h
        _ = 2 ^ ((e + 1) * 2 ^ (D + 1)) := by ring_nf

/-- Mixed radix digits. -/
def digits : ℕ → ℕ → ℕ → (ℕ → ℕ)
  | 0, _, _ => fun _ => 0
  | D + 1, e, z =>
      Function.update (digits D (2 * e + 1) (z % W D (2 * e + 1))) D (z / W D (2 * e + 1))

lemma sum_range_mul' (f : ℕ → ℕ) (L : ℕ) : ∀ m : ℕ,
    ∑ z ∈ range (L * m), f z = ∑ t ∈ range m, ∑ y ∈ range L, f (y + t * L)
  | 0 => by simp
  | m + 1 => by
      rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul' f L m, Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      congr 1; ring

/-- Kővári–Sós–Turán step. -/
theorem kst (G : ℕ → ℕ → Prop) (L m e : ℕ) (hm : 2 ^ (e + 1) ≤ m)
    (h : L * m ≤ 2 ^ e * ∑ y ∈ range L, ((range m).filter (fun t => G y t)).card) :
    ∃ a a', a < a' ∧ a' < m ∧
      L ≤ 2 ^ (2 * e + 1) * ((range L).filter (fun y => G y a ∧ G y a')).card := by
  by_contra hcon
  push Not at hcon
  set ind : ℕ → ℕ → ℕ := fun y t => if G y t then 1 else 0 with hind
  set N : ℕ → ℕ → ℕ := fun a a' => ((range L).filter (fun y => G y a ∧ G y a')).card with hNdef
  set dg : ℕ → ℕ := fun y => ((range m).filter (fun t => G y t)).card with hdg
  set S := ∑ y ∈ range L, dg y with hS
  set E := 2 ^ e with hE
  have hEpos : 0 < E := by positivity
  have hm2 : 2 * E ≤ m := by rw [hE]; rw [pow_succ] at hm; linarith
  have hK : 2 ^ (2 * e + 1) = 2 * E ^ 2 := by rw [hE]; ring
  have hN : ∀ a a', N a a' = ∑ y ∈ range L, ind y a * ind y a' := by
    intro a a'
    simp only [hNdef, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h1 : G y a <;> by_cases h2 : G y a' <;> simp [hind, h1, h2]
  have hNsymm : ∀ a a', N a a' = N a' a := by
    intro a a'; rw [hN, hN]; apply Finset.sum_congr rfl; intro y _; ring
  have hd : ∀ y, dg y = ∑ a ∈ range m, ind y a := by
    intro y
    show ((range m).filter (fun t => G y t)).card = ∑ a ∈ range m, (if G y a then 1 else 0)
    rw [Finset.card_filter]
  have hNdiag : ∑ a ∈ range m, N a a = S := by
    rw [hS]
    simp_rw [hN, hd]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro a _
    by_cases h1 : G y a <;> simp [hind, h1]
  have F1 : ∑ y ∈ range L, dg y ^ 2 = ∑ a ∈ range m, ∑ a' ∈ range m, N a a' := by
    have : ∀ y, dg y ^ 2 = ∑ a ∈ range m, ∑ a' ∈ range m, ind y a * ind y a' := by
      intro y; rw [hd, sq, Finset.sum_mul_sum]
    simp_rw [this, hN]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
  have hLpos : 0 < L := by
    have := hcon 0 1 (by norm_num) (by omega)
    omega
  have F2 : ∀ a ∈ range m, 2 ^ (2 * e + 1) * ∑ a' ∈ range m, N a a' + L
      ≤ 2 ^ (2 * e + 1) * N a a + m * L := by
    intro a ha
    rw [← Finset.add_sum_erase (range m) (fun a' => N a a') ha]
    have hle : 2 ^ (2 * e + 1) * ∑ a' ∈ (range m).erase a, N a a' ≤ (m - 1) * L := by
      rw [Finset.mul_sum]
      calc ∑ a' ∈ (range m).erase a, 2 ^ (2 * e + 1) * N a a'
          ≤ ∑ _a' ∈ (range m).erase a, L := by
            apply Finset.sum_le_sum
            intro a' ha'
            rw [Finset.mem_erase, Finset.mem_range] at ha'
            rw [Finset.mem_range] at ha
            rcases lt_or_gt_of_ne ha'.1 with hlt | hgt
            · have := hcon a' a hlt ha
              rw [hNsymm]; exact this.le
            · exact (hcon a a' hgt ha'.2).le
        _ = (m - 1) * L := by
            rw [Finset.sum_const, Finset.card_erase_of_mem ha, Finset.card_range, smul_eq_mul]
    have hm1 : (m - 1) * L + L = m * L := by
      have : m - 1 + 1 = m := by omega
      calc (m - 1) * L + L = (m - 1 + 1) * L := by ring
        _ = m * L := by rw [this]
    rw [mul_add]
    linarith
  have F4 : 2 ^ (2 * e + 1) * ∑ y ∈ range L, dg y ^ 2 + m * L
      ≤ 2 ^ (2 * e + 1) * S + m * (m * L) := by
    have := Finset.sum_le_sum F2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hNdiag, ← F1] at this
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using this
  have F5 : S ^ 2 ≤ L * ∑ y ∈ range L, dg y ^ 2 := by
    have := @sq_sum_le_card_mul_sum_sq ℕ ℤ _ _ _ _ (range L) (fun y => (dg y : ℤ))
    rw [Finset.card_range] at this
    rw [hS]
    exact_mod_cast this
  set Qs := ∑ y ∈ range L, dg y ^ 2 with hQs
  rw [hK] at F4
  have h1 : 2 * E ^ 2 * S ^ 2 + m * L ^ 2 ≤ 2 * E ^ 2 * L * S + m ^ 2 * L ^ 2 := by
    have a1 := Nat.mul_le_mul_left (2 * E ^ 2) F5
    have a2 := Nat.mul_le_mul_left L F4
    nlinarith [a1, a2]
  have h2 : 2 * L ≤ S := by
    have : E * (2 * L) ≤ E * S := by
      calc E * (2 * L) = L * (2 * E) := by ring
        _ ≤ L * m := Nat.mul_le_mul_left L hm2
        _ ≤ E * S := h
    exact Nat.le_of_mul_le_mul_left this hEpos
  have h3 : (L * m) ^ 2 ≤ (E * S) ^ 2 := Nat.pow_le_pow_left h 2
  have h4 : E ^ 2 * S * (2 * L) ≤ E ^ 2 * S * S := Nat.mul_le_mul_left _ h2
  have hmpos : 0 < m := by omega
  have hmL : 0 < m * L ^ 2 := by positivity
  nlinarith [h1, h3, h4, hmL]

/-- Density box lemma. -/
theorem box : ∀ (D e : ℕ) (R : (ℕ → ℕ) → ℕ → Prop),
    W D e ≤ 2 ^ e * ((range (W D e)).filter (fun z => R (digits D e z) z)).card →
    ∃ (α α' : ℕ → ℕ) (u : ℕ) (s : ℕ → ℕ),
      (∀ c < D, α c < α' c ∧ α' c < W D e) ∧
      (∀ c < D, 0 < s c) ∧ (∀ j < D, ∑ c ∈ range j, s c < s j) ∧
      u + ∑ c ∈ range D, s c < W D e ∧
      ∀ J ⊆ range D, R (fun c => if c ∈ J then α' c else α c) (u + ∑ c ∈ J, s c) := by
  intro D
  induction D with
  | zero =>
    intro e R h
    have hpos : 0 < ((range (W 0 e)).filter (fun z => R (digits 0 e z) z)).card := by
      by_contra h0
      have : ((range (W 0 e)).filter (fun z => R (digits 0 e z) z)).card = 0 := by omega
      rw [this] at h; simp [W] at h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_range] at hz
    have hz0 : z = 0 := by have := hz.1; simp [W] at this; exact this
    subst hz0
    refine ⟨fun _ => 0, fun _ => 0, 0, fun _ => 0, by simp, by simp, by simp, by simp [W], ?_⟩
    intro J hJ
    have : J = ∅ := by simpa using hJ
    subst this
    simpa [digits] using hz.2
  | succ D ih =>
    intro e R h
    set W' := W D (2 * e + 1) with hW'
    have hW'pos : 0 < W' := W_pos _ _
    have hWs : W (D + 1) e = W' * 2 ^ (e + 1) := rfl
    set G : ℕ → ℕ → Prop := fun y t =>
      R (Function.update (digits D (2 * e + 1) y) D t) (y + t * W') with hG
    have hcount : ((range (W (D + 1) e)).filter (fun z => R (digits (D + 1) e z) z)).card
        = ∑ y ∈ range W', ((range (2 ^ (e + 1))).filter (fun t => G y t)).card := by
      rw [hWs, Finset.card_filter, sum_range_mul', Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_range] at hy
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro t _
      have hd : digits (D + 1) e (y + t * W') = Function.update (digits D (2 * e + 1) y) D t := by
        simp only [digits]
        rw [← hW', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy,
          Nat.add_mul_div_right _ _ hW'pos, Nat.div_eq_of_lt hy, zero_add]
      rw [hd]
    rw [hcount, hWs] at h
    obtain ⟨a, a', haa, ha'm, hdense⟩ := kst G W' (2 ^ (e + 1)) e le_rfl h
    obtain ⟨α, α', u, s, h1, h2, h3, h4, h5⟩ := ih (2 * e + 1)
      (fun v y => R (Function.update v D a) (y + a * W') ∧ R (Function.update v D a') (y + a' * W'))
      (by convert hdense)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt haa
    have hsum_eq : ∀ T : Finset ℕ, T ⊆ range D →
        ∑ c ∈ T, Function.update s D ((k + 1) * W') c = ∑ c ∈ T, s c := by
      intro T hT
      apply Finset.sum_congr rfl
      intro c hc
      have : c ≠ D := by have := Finset.mem_range.mp (hT hc); omega
      rw [Function.update_of_ne this]
    have hW'le : W' ≤ W' * 2 ^ (e + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    refine ⟨Function.update α D a, Function.update α' D (a + k + 1), u + a * W',
      Function.update s D ((k + 1) * W'), ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      by_cases hcD : c = D
      · subst hcD
        simp only [Function.update_self]
        refine ⟨by omega, ?_⟩
        rw [hWs]; calc a + k + 1 < 2 ^ (e + 1) := ha'm
          _ ≤ W' * 2 ^ (e + 1) := Nat.le_mul_of_pos_left _ hW'pos
      · rw [Function.update_of_ne hcD, Function.update_of_ne hcD]
        have := h1 c (by omega)
        exact ⟨this.1, by rw [hWs]; omega⟩
    · intro c hc
      by_cases hcD : c = D
      · subst hcD; simp only [Function.update_self]; positivity
      · rw [Function.update_of_ne hcD]; exact h2 c (by omega)
    · intro j hj
      by_cases hjD : j = D
      · subst hjD
        rw [hsum_eq _ (Finset.Subset.refl _), Function.update_self]
        calc ∑ c ∈ range j, s c < W' := by omega
          _ ≤ (k + 1) * W' := Nat.le_mul_of_pos_left _ (by omega)
      · rw [Function.update_of_ne hjD, hsum_eq _ (by
          intro c hc; rw [Finset.mem_range] at hc ⊢; omega)]
        exact h3 j (by omega)
    · rw [Finset.sum_range_succ, hsum_eq _ (Finset.Subset.refl _), Function.update_self, hWs]
      have : (a + k + 1 + 1) * W' ≤ W' * 2 ^ (e + 1) := by
        rw [mul_comm W']; exact Nat.mul_le_mul_right _ ha'm
      nlinarith
    · intro J hJ
      have hJ0 : J.erase D ⊆ range D := by
        intro c hc
        rw [Finset.mem_erase] at hc
        have := Finset.mem_range.mp (hJ hc.2)
        rw [Finset.mem_range]; omega
      have key := h5 (J.erase D) hJ0
      by_cases hDJ : D ∈ J
      · have hf : (fun c => if c ∈ J then Function.update α' D (a + k + 1) c
            else Function.update α D a c)
            = Function.update (fun c => if c ∈ J.erase D then α' c else α c) D (a + k + 1) := by
          funext c
          by_cases hcD : c = D
          · subst hcD; simp [hDJ]
          · simp [Finset.mem_erase, hcD]
        have hn : u + a * W' + ∑ c ∈ J, Function.update s D ((k + 1) * W') c
            = u + ∑ c ∈ J.erase D, s c + (a + k + 1) * W' := by
          rw [← Finset.add_sum_erase J _ hDJ, hsum_eq _ hJ0, Function.update_self]; ring
        rw [hf, hn]; exact key.2
      · have hf : (fun c => if c ∈ J then Function.update α' D (a + k + 1) c
            else Function.update α D a c)
            = Function.update (fun c => if c ∈ J.erase D then α' c else α c) D a := by
          funext c
          by_cases hcD : c = D
          · subst hcD; simp [hDJ]
          · simp [Finset.mem_erase, hcD]
        have hJe : J.erase D = J := Finset.erase_eq_of_notMem hDJ
        have hn : u + a * W' + ∑ c ∈ J, Function.update s D ((k + 1) * W') c
            = u + ∑ c ∈ J.erase D, s c + a * W' := by
          rw [hJe, hsum_eq _ (hJe ▸ hJ0)]; ring
        rw [hf, hn]; exact key.1

end Erdos531FolkmanTower
