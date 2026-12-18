import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

-- audit: A105751.Returns.finite_block_return_mod A105751.Returns.splitRatio_return_pair

namespace A105751.Returns

/-- The ordered product of the `k` blocks starting at index `i`. -/
def blockProduct {G : Type*} [Monoid G] (f : ℕ → G) (i : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => blockProduct f i k * f (i + k)

theorem blockProduct_append {G : Type*} [Monoid G] (f : ℕ → G) (i a b : ℕ) :
    blockProduct f i (a + b) = blockProduct f i a * blockProduct f (i + a) b := by
  induction b with
  | zero => simp [blockProduct]
  | succ b ih =>
    change blockProduct f i (a + b) * f (i + (a + b)) =
      blockProduct f i a * (blockProduct f (i + a) b * f (i + a + b))
    rw [ih, mul_assoc, Nat.add_assoc]

/-- A finite sequence of states repeats within one more observation than its state count. -/
theorem finite_state_return {S : Type*} [Fintype S] (s : ℕ → S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ s i = s j := by
  let f : Fin (Fintype.card S + 1) → S := fun x => s x.val
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact ⟨x.val, y.val, hxy, Nat.le_of_lt_succ y.isLt, heq⟩
  · exact ⟨y.val, x.val, hyx, Nat.le_of_lt_succ x.isLt, heq.symm⟩

/-- Some nonempty consecutive product equals one and its endpoints have equal
accumulated weights modulo `d`. The block lengths can vary. -/
theorem finite_block_return_mod {G : Type*} [Group G] [Fintype G] (f : ℕ → G)
    (prefixWeight : ℕ → ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card G * d ∧
      prefixWeight i % d = prefixWeight j % d ∧ blockProduct f i (j - i) = 1 := by
  let s (k : ℕ) : G × Fin d :=
    (blockProduct f 0 k, ⟨prefixWeight k % d, Nat.mod_lt _ hd⟩)
  obtain ⟨i, j, hij, hj, heq⟩ := finite_state_return s
  have hprefix : blockProduct f 0 i = blockProduct f 0 j := congrArg Prod.fst heq
  have hmod : prefixWeight i % d = prefixWeight j % d :=
    congrArg (fun v : G × Fin d => v.2.val) heq
  have hprod : blockProduct f 0 j = blockProduct f 0 i * blockProduct f i (j - i) := by
    simpa only [Nat.zero_add, Nat.add_sub_of_le hij.le] using blockProduct_append f 0 i (j - i)
  refine ⟨i, j, hij, by simpa only [Fintype.card_prod, Fintype.card_fin] using hj, hmod, ?_⟩
  exact mul_left_cancel (a := blockProduct f 0 i) (by simpa only [mul_one] using
    (hprefix.trans hprod).symm)

def shortReal {K : Type*} [Ring K] (x : K) : K := -3 * x ^ 2 - 12 * x - 10

def shortImag {K : Type*} [Ring K] (x : K) : K := -x * (x + 2) * (x + 4)

theorem short_block_expansion {K : Type*} [CommRing K] (x r : K) (hr : r ^ 2 = -1) :
    (1 + (x + 1) * r) * (1 + (x + 2) * r) * (1 + (x + 3) * r) =
      shortReal x + r * shortImag x := by
  unfold shortReal shortImag
  linear_combination ((x+1)*(x+2) + (x+1)*(x+3) + (x+2)*(x+3) +
    (x+1)*(x+2)*(x+3)*r) * hr

theorem short_block_quotient {K : Type*} [Field K] (x r : K)
    (h : shortReal x - r * shortImag x ≠ 0) :
    (shortReal x + r * shortImag x) / (shortReal x - r * shortImag x) - 1 =
      2 * r * shortImag x / (shortReal x - r * shortImag x) := by
  field_simp
  ring

/-- The ratio of the split products through the factor 1 + nr. -/
def splitRatio {K : Type*} [Field K] (r : K) (n : ℕ) : K :=
  ∏ j ∈ Finset.range n, (1 + ((j : K) + 1) * r) / (1 - ((j : K) + 1) * r)

theorem splitRatio_add_three {K : Type*} [Field K] (r : K) (hr : r ^ 2 = -1) (n : ℕ) :
    splitRatio r (n + 3) = splitRatio r n *
      ((shortReal (n : K) + r * shortImag (n : K)) /
        (shortReal (n : K) - r * shortImag (n : K))) := by
  have htwo : (((n + 1 : ℕ) : K) + 1) = (n : K) + 2 := by push_cast; ring
  have hthree : (((n + 2 : ℕ) : K) + 1) = (n : K) + 3 := by push_cast; ring
  have hneg := short_block_expansion (n : K) (-r) (by rw [neg_sq, hr])
  simp only [mul_neg, neg_mul, ← sub_eq_add_neg] at hneg
  have hproducts (z a b c d e f : K) :
      z * (a / b) * (c / d) * (e / f) = z * ((a * c * e) / (b * d * f)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  unfold splitRatio
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    htwo, hthree, hproducts, short_block_expansion _ _ hr, hneg]

/-- Exact denominator and displacement norms on the disk around a three-factor return. -/
theorem short_block_disk {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (x r : ℚ_[p])
    (hr : r ^ 2 = -1) (hx : ‖x‖ < ‖(10 : ℚ_[p])‖) :
    ‖shortReal x - r * shortImag x‖ = ‖(10 : ℚ_[p])‖ ∧
      ‖(shortReal x + r * shortImag x) / (shortReal x - r * shortImag x) - 1‖ *
        ‖(10 : ℚ_[p])‖ = ‖x‖ := by
  have hnat (a : ℕ) : ‖(a : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (a : ℤ)
  have hunit (a : ℕ) (ha : 0 < a) (ha' : a < p) : ‖(a : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2
        (Nat.not_dvd_of_pos_of_lt ha ha'))
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by simpa using hunit 2 (by decide) (by omega)
  have h4 : ‖(4 : ℚ_[p])‖ = 1 := by simpa using hunit 4 (by decide) (by omega)
  have hrnorm : ‖r‖ = 1 := by
    have h := congrArg norm hr
    rw [norm_pow, norm_neg, norm_one] at h
    nlinarith [norm_nonneg r]
  have hten : ‖(10 : ℚ_[p])‖ ≤ 1 := by simpa using hnat 10
  have hx1 := hx.trans_le hten
  have hshift (c : ℚ_[p]) (hc : ‖c‖ = 1) : ‖x + c‖ = 1 := by
    have hxc : ‖x‖ < ‖c‖ := by rwa [hc]
    rw [Padic.add_eq_max_of_ne hxc.ne, max_eq_right hxc.le, hc]
  have hB : ‖shortImag x‖ = ‖x‖ := by
    simp only [shortImag, norm_mul, norm_neg, hshift _ h2, hshift _ h4, mul_one]
  have hlinear : ‖-3 * x - 12‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx1.le).trans (by simpa using hnat 3)
    · rw [norm_neg]
      simpa using hnat 12
  have hsmall : ‖x * (-3 * x - 12)‖ < ‖(10 : ℚ_[p])‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) hlinear).trans_lt hx
  have hA : ‖shortReal x‖ = ‖(10 : ℚ_[p])‖ := by
    have hid : shortReal x = x * (-3 * x - 12) + -(10 : ℚ_[p]) := by unfold shortReal; ring
    have hs : ‖x * (-3 * x - 12)‖ < ‖-(10 : ℚ_[p])‖ := by rwa [norm_neg]
    rw [hid, Padic.add_eq_max_of_ne hs.ne, max_eq_right hs.le, norm_neg]
  have hden : ‖shortReal x - r * shortImag x‖ = ‖(10 : ℚ_[p])‖ := by
    have hl : ‖-(r * shortImag x)‖ < ‖shortReal x‖ := by
      simpa only [hA, norm_neg, norm_mul, hrnorm, one_mul, hB] using hx
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hl.ne', max_eq_left hl.le, hA]
  have hdenpos : 0 < ‖shortReal x - r * shortImag x‖ := by
    rw [hden]
    exact (norm_nonneg x).trans_lt hx
  refine ⟨hden, ?_⟩
  rw [short_block_quotient _ _ (norm_pos_iff.mp hdenpos), norm_div, norm_mul, norm_mul,
    ← hden, div_mul_cancel₀ _ hdenpos.ne', h2, hrnorm, hB, one_mul, one_mul]

/-- For every tied prefix (unit split ratio), the next three factors give the
exact separation. Consequently at least one endpoint has cancellation depth
at most v_p(n) − v_p(10). -/
theorem splitRatio_endpoint_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (n : ℕ) (r : ℚ_[p]) (hr : r ^ 2 = -1)
    (hn : ‖(n : ℚ_[p])‖ < ‖(10 : ℚ_[p])‖) (htie : ‖splitRatio r n‖ = 1) :
    ‖splitRatio r (n + 3) - splitRatio r n‖ * ‖(10 : ℚ_[p])‖ = ‖(n : ℚ_[p])‖ ∧
    ‖(n : ℚ_[p])‖ ≤
      max ‖splitRatio r n - 1‖ ‖splitRatio r (n + 3) - 1‖ * ‖(10 : ℚ_[p])‖ := by
  have hdisp : ‖splitRatio r (n + 3) - splitRatio r n‖ * ‖(10 : ℚ_[p])‖ = ‖(n : ℚ_[p])‖ := by
    have hsub (a b : ℚ_[p]) : a * b - a = a * (b - 1) := by ring
    rw [splitRatio_add_three _ hr, hsub, norm_mul, htie, one_mul]
    exact (short_block_disk hp (n : ℚ_[p]) r hr hn).2
  refine ⟨hdisp, ?_⟩
  rw [← hdisp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hsum : splitRatio r (n + 3) - splitRatio r n =
      -(splitRatio r n - 1) + (splitRatio r (n + 3) - 1) := by ring
  rw [hsum]
  exact (Padic.nonarchimedean _ _).trans (by rw [norm_neg])

/-- If a return is accurate to radius ε and n is sufficiently divisible, both
endpoints lie in that ball and one of them is at distance at least ‖n‖/‖10‖. -/
theorem splitRatio_return_pair {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (n : ℕ) (r : ℚ_[p]) (hr : r ^ 2 = -1) (ε : ℝ) (hε : ε < 1)
    (hn : ‖(n : ℚ_[p])‖ ≤ ε * ‖(10 : ℚ_[p])‖)
    (hreturn : ‖splitRatio r n - 1‖ ≤ ε) :
    ‖(n : ℚ_[p])‖ / ‖(10 : ℚ_[p])‖ ≤
      max ‖splitRatio r n - 1‖ ‖splitRatio r (n + 3) - 1‖ ∧
    max ‖splitRatio r n - 1‖ ‖splitRatio r (n + 3) - 1‖ ≤ ε := by
  have hpos : 0 < ‖(10 : ℚ_[p])‖ := norm_pos_iff.mpr (by norm_num)
  have hn' := hn.trans_lt (mul_lt_of_lt_one_left hpos hε)
  have hsmall : ‖splitRatio r n - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact hreturn.trans_lt hε
  have htie : ‖splitRatio r n‖ = 1 := by
    have h := Padic.add_eq_max_of_ne hsmall.ne
    rwa [sub_add_cancel, max_eq_right hsmall.le, norm_one] at h
  obtain ⟨hdisp, hbound⟩ := splitRatio_endpoint_bound hp n r hr hn' htie
  refine ⟨(div_le_iff₀ hpos).mpr hbound, max_le hreturn ?_⟩
  have hdiff : ‖splitRatio r (n + 3) - splitRatio r n‖ ≤ ε := by
    by_contra! h
    exact (hdisp.le.trans hn).not_gt (mul_lt_mul_of_pos_right h hpos)
  have hsum : splitRatio r (n + 3) - 1 =
      (splitRatio r (n + 3) - splitRatio r n) + (splitRatio r n - 1) := by ring
  rw [hsum]
  exact (Padic.nonarchimedean _ _).trans (max_le hdiff hreturn)

end A105751.Returns
