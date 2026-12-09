import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite-product truncation used to compare the two split valuation layers. -/

namespace A105751

theorem twice_prod_one_add_mod_cube {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (t : R) (ht : t ^ 3 = 0) :
    2 * (∏ i ∈ s, (1 + t * a i)) =
      2 + 2 * t * (∑ i ∈ s, a i) +
        t ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    calc
      _ = (1 + t * a i) * (2 * ∏ j ∈ s, (1 + t * a j)) := by ring
      _ = _ := by
        rw [ih]
        linear_combination (a i * ((∑ j ∈ s, a j) ^ 2 - ∑ j ∈ s, a j ^ 2)) * ht

end A105751
