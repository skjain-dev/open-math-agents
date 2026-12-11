import Mathlib

/-!
# A261491 as stated on lefttosolve is false

The definitions below are copied verbatim from `statements/oeis-a261491.lean`.
`perimeter` counts boundary cell-edges, `4 * |S| - (ordered adjacent pairs)`. The ordered
adjacent pairs come in swapped couples, so the perimeter is always even, while the formula
`⌈2 + √(8n - 4)⌉` is `7` at `n = 3`. (The source counts empty cells next to the polyomino, the
site perimeter, for which the formula is Sieben's theorem.)
-/

namespace OMA.S_oeis_a261491

abbrev Cell := Int × Int

/-- Cells sharing one complete side. -/
def Adjacent (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) ∨
    (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1))

/-- A finite, nonempty, edge-connected set of cells. -/
def IsPolyomino (S : Finset Cell) : Prop :=
  S.Nonempty ∧
    ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adjacent a b) x y

/-- Boundary cell-edges, equivalently four edges per cell minus both sides of
each shared edge. -/
noncomputable def perimeter (S : Finset Cell) : Nat := by
  classical
  exact 4 * S.card - ((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card

/-- `p` is the minimum perimeter among all `n`-cell polyominoes. -/
def IsMinimumPerimeter (n p : Nat) : Prop :=
  ∃ S : Finset Cell,
    IsPolyomino S ∧ S.card = n ∧ perimeter S = p ∧
      ∀ T : Finset Cell, IsPolyomino T → T.card = n → p ≤ perimeter T

end OMA.S_oeis_a261491

namespace OMA.P_oeis_a261491

open OMA.S_oeis_a261491

theorem adj_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  omega

theorem adj_irrefl (x : Cell) : ¬ Adjacent x x := by
  unfold Adjacent
  omega

theorem even_sub (a b : ℕ) (hb : Even b) : Even (4 * a - b) := by
  obtain ⟨k, rfl⟩ := hb
  exact ⟨2 * a - k, by omega⟩

/-- The ordered adjacent pairs of `S` pair off under swapping. -/
theorem even_adj (S : Finset Cell)
    (inst : DecidablePred (fun e : Cell × Cell => Adjacent e.1 e.2)) :
    Even (@Finset.filter (Cell × Cell) (fun e => Adjacent e.1 e.2) inst (S.product S)).card := by
  classical
  set F := @Finset.filter (Cell × Cell) (fun e => Adjacent e.1 e.2) inst (S.product S) with hF
  have memF : ∀ e : Cell × Cell, e ∈ F ↔ (e.1 ∈ S ∧ e.2 ∈ S) ∧ Adjacent e.1 e.2 := by
    intro e
    simp only [hF, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
  have swap_mem : ∀ e ∈ F, e.swap ∈ F := by
    intro e he
    rw [memF] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, adj_symm he.2⟩
  have ne : ∀ e ∈ F, e.1 ≠ e.2 := by
    intro e he h
    rw [memF] at he
    rw [← h] at he
    exact adj_irrefl e.1 he.2
  have hbij : (F.filter (fun e : Cell × Cell => toLex e.1 < toLex e.2)).card =
      (F.filter (fun e : Cell × Cell => ¬ toLex e.1 < toLex e.2)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at he ⊢
      exact ⟨swap_mem e he.1, not_lt.mpr he.2.le⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at he ⊢
      refine ⟨swap_mem e he.1, lt_of_le_of_ne (not_lt.mp he.2) ?_⟩
      intro h
      exact ne e he.1 (toLex.injective h).symm
    · intro e _
      exact Prod.swap_swap e
    · intro e _
      exact Prod.swap_swap e
  have hsplit : (F.filter (fun e : Cell × Cell => toLex e.1 < toLex e.2)).card +
      (F.filter (fun e : Cell × Cell => ¬ toLex e.1 < toLex e.2)).card = F.card :=
    by
      first
        | exact Finset.card_filter_add_card_filter_not _
        | exact Finset.card_filter_add_card_filter_neg _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
        | simpa using Finset.sum_filter_add_sum_filter_not F
            (fun e : Cell × Cell => toLex e.1 < toLex e.2) (fun _ => (1 : ℕ))
  refine ⟨(F.filter (fun e : Cell × Cell => ¬ toLex e.1 < toLex e.2)).card, ?_⟩
  rw [← hsplit, hbij]

theorem perimeter_even (S : Finset Cell) : Even (perimeter S) := by
  unfold perimeter
  refine even_sub _ _ ?_
  exact even_adj S _

theorem ceil_three : Nat.ceil (2 + Real.sqrt (8 * ((3 : ℕ) : ℝ) - 4)) = 7 := by
  have h20 : (8 * ((3 : ℕ) : ℝ) - 4) = 20 := by norm_num
  rw [h20]
  have hs0 : 0 ≤ Real.sqrt 20 := Real.sqrt_nonneg 20
  have hs2 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  have hlo : 4 < Real.sqrt 20 := by nlinarith
  have hhi : Real.sqrt 20 ≤ 5 := by nlinarith
  have e1 : ((7 - 1 : ℕ) : ℝ) = 6 := by norm_num
  have e2 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [Nat.ceil_eq_iff (by norm_num)]
  refine ⟨?_, ?_⟩
  · first | (rw [e1]; linarith) | (norm_num; linarith) | norm_num
  · first | (rw [e2]; linarith) | (norm_num; linarith) | norm_num

end OMA.P_oeis_a261491

open OMA.S_oeis_a261491 OMA.P_oeis_a261491 in
/-- The statement's `main`, refuted at `n = 3`. -/
theorem OMA.disproof : ¬ (∀ n : Nat, 1 ≤ n →
      IsMinimumPerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : Real) - 4)))) := by
  intro h
  have h3 := h 3 (by norm_num)
  rw [ceil_three] at h3
  obtain ⟨S, -, -, hper, -⟩ := h3
  obtain ⟨k, hk⟩ := perimeter_even S
  omega

-- audit: OMA.disproof
