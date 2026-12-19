import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

-- audit: A105751.Interpolation.layer_reflect A105751.Interpolation.layer_shift
-- audit: A105751.Interpolation.layer_norm A105751.Interpolation.corrected_cutoff

/-! Unit factors in the rounded product and the cutoff test for the split ratio. -/
namespace A105751.Interpolation

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable section

/-- The p-adic unit factors in a block with length divisible by p. -/
def factor (a x : ℚ_[p]) : ℚ_[p] :=
  if ‖x‖ = 1 then (x - a) / x else 1

def transfer (a x : ℚ_[p]) : ℚ_[p] :=
  if ‖x‖ = 1 then x ^ 2 / ((x - a) * (x + a)) else 1

def walk (f : ℚ_[p] → ℚ_[p]) (x : ℚ_[p]) (l : ℕ) : ℚ_[p] :=
  ∏ j ∈ range l, f (x + j)

def layer (N : ℕ) (x : ℚ_[p]) : ℚ_[p] := walk (factor (N : ℚ_[p])) x N

lemma walk_right (f : ℚ_[p] → ℚ_[p]) (x : ℚ_[p]) (l : ℕ) :
    walk f x (l + 1) = walk f x l * f (x + l) := by
  unfold walk
  rw [Finset.prod_range_succ]

lemma walk_left (f : ℚ_[p] → ℚ_[p]) (x : ℚ_[p]) (l : ℕ) :
    walk f x (l + 1) = f x * walk f (x + 1) l := by
  induction l with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk_right, ih, walk_right f (x + 1), mul_assoc]
    rw [show x + ((l + 1 : ℕ) : ℚ_[p]) = x + 1 + l by push_cast; ring]

lemma unit_add (x a : ℚ_[p]) (hx : ‖x‖ = 1) (ha : ‖a‖ < 1) : ‖x + a‖ = 1 := by
  have h : ‖a‖ < ‖x‖ := by rwa [hx]
  rw [Padic.add_eq_max_of_ne h.ne', max_eq_left h.le, hx]

lemma unit_add_iff (x a : ℚ_[p]) (ha : ‖a‖ < 1) : ‖x + a‖ = 1 ↔ ‖x‖ = 1 := by
  refine ⟨fun h => ?_, fun h => unit_add _ _ h ha⟩
  have hh := unit_add (x+a) (-a) h (by rwa [norm_neg])
  simpa using hh

lemma factor_norm (a x : ℚ_[p]) (ha : ‖a‖ < 1) : ‖factor a x‖ = 1 := by
  by_cases h : ‖x‖ = 1
  · rw [factor, if_pos h, norm_div, sub_eq_add_neg, unit_add x (-a) h (by rwa [norm_neg]),
        h, div_one]
  · rw [factor, if_neg h, norm_one]

theorem layer_norm (N : ℕ) (x : ℚ_[p]) (hN : ‖(N : ℚ_[p])‖ < 1) :
    ‖layer N x‖ = 1 := by
  unfold layer walk
  rw [norm_prod]
  exact prod_eq_one fun _ _ => factor_norm _ _ hN

lemma factor_mirror (a x : ℚ_[p]) (ha : ‖a‖ < 1) :
    factor a (a - x) = (factor a x)⁻¹ := by
  have hu : ‖a - x‖ = 1 ↔ ‖x‖ = 1 := by
    rw [sub_eq_add_neg, add_comm, unit_add_iff _ _ ha, norm_neg]
  by_cases h : ‖x‖ = 1
  · rw [factor, if_pos (hu.mpr h), factor, if_pos h, inv_div]
    rw [show a - x - a = -x by ring, show a - x = -(x - a) by ring, neg_div_neg_eq]
  · rw [factor, if_neg (mt hu.mp h), factor, if_neg h, inv_one]

lemma walk_mirror (a x : ℚ_[p]) (ha : ‖a‖ < 1) (l : ℕ) :
    walk (factor a) (a - x - l + 1) l = (walk (factor a) x l)⁻¹ := by
  induction l with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk_left, walk_right (factor a) x]
    rw [show a - x - ((l + 1 : ℕ) : ℚ_[p]) + 1 = a - (x + l) by push_cast; ring,
        show a - (x + (l : ℚ_[p])) + 1 = a - x - l + 1 by ring,
        ih, factor_mirror _ _ ha, mul_inv_rev]

theorem layer_reflect (N : ℕ) (x : ℚ_[p]) (hN : ‖(N : ℚ_[p])‖ < 1) :
    layer N (1-x) = (layer N x)⁻¹ := by
  have h := walk_mirror (N : ℚ_[p]) x hN N
  rw [show (N : ℚ_[p]) - x - N + 1 = 1-x by ring] at h
  exact h

lemma factor_shift (a x : ℚ_[p]) (ha : ‖a‖ < 1) :
    factor a (x+a) = factor a x * transfer a x := by
  have hu := unit_add_iff x a ha
  by_cases h : ‖x‖ = 1
  · have hx : x ≠ 0 := norm_pos_iff.mp (by rw [h]; norm_num)
    have hm : x-a ≠ 0 := norm_pos_iff.mp (by
      rw [sub_eq_add_neg, unit_add x (-a) h (by rwa [norm_neg])]; norm_num)
    have hp : x+a ≠ 0 := norm_pos_iff.mp (by rw [hu.mpr h]; norm_num)
    rw [factor, if_pos (hu.mpr h), factor, if_pos h, transfer, if_pos h]
    field_simp
    ring
  · rw [factor, if_neg (mt hu.mp h), factor, if_neg h, transfer, if_neg h, one_mul]

lemma layer_one (N : ℕ) (x : ℚ_[p]) (hN : ‖(N : ℚ_[p])‖ < 1) :
    layer N (x+1) = layer N x * transfer N x := by
  have h := walk_left (factor (N : ℚ_[p])) x N
  rw [walk_right, factor_shift _ _ hN] at h
  have hn : factor (N : ℚ_[p]) x ≠ 0 :=
    norm_pos_iff.mp (by rw [factor_norm _ _ hN]; norm_num)
  unfold layer
  apply mul_left_cancel₀ hn
  rw [← h]
  ac_rfl

/-- The endpoint transfer of the unit product for every nonnegative shift. -/
theorem layer_shift (N : ℕ) (x : ℚ_[p]) (hN : ‖(N : ℚ_[p])‖ < 1) (h : ℕ) :
    layer N (x+(h : ℚ_[p])) = layer N x * walk (transfer N) x h := by
  induction h with
  | zero => simp [walk]
  | succ h ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, layer_one _ _ hN, ih, walk_right, mul_assoc]

lemma ball_translate (a b : ℚ_[p]) (ε : ℝ) (h : ‖a-b‖ ≤ ε) :
    ‖a‖ ≤ ε ↔ ‖b‖ ≤ ε := by
  constructor
  · intro ha
    have hh := Padic.nonarchimedean a (-(a-b))
    rw [norm_neg, show a + -(a-b) = b by ring] at hh
    exact hh.trans (max_le ha h)
  · intro hb
    have hh := Padic.nonarchimedean (a-b) b
    rw [sub_add_cancel] at hh
    exact hh.trans (max_le h hb)

/-- If the first omitted digit is b to radius ε, subtracting b gives an
exact test at that radius. Taking b = 0 recovers the uncorrected test. -/
theorem corrected_cutoff (J R b : ℚ_[p]) (ε : ℝ)
    (htwo : ‖(2 : ℚ_[p])‖ = 1) (hj : ‖J-1‖ < 1) (hr : ‖R‖ = 1)
    (he : ‖1-J^2*R-b‖ ≤ ε) :
    ‖1-R-b‖ ≤ ε ↔ ‖J-1‖ ≤ ε := by
  have hs : ‖J+1‖ = 1 := by
    rw [show J+1 = 2+(J-1) by ring]
    exact unit_add _ _ htwo hj
  have h := ball_translate (1-R-b) ((J-1)*(J+1)*R) ε
    (by rw [show 1-R-b-(J-1)*(J+1)*R = 1-J^2*R-b by ring]; exact he)
  rwa [norm_mul, norm_mul, hs, hr, mul_one, mul_one] at h

end
end A105751.Interpolation
