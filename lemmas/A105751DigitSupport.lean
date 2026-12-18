import Mathlib.Tactic

-- audit: A105751.DigitSupport.triangle_support
-- audit: A105751.DigitSupport.odd_support_bound

/-! Finite parity argument for the support of a triangular square. -/

namespace A105751.DigitSupport

open Finset

def prefixSum (y : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), y j

def triangle (C : ℤ) (y : ℕ → ℤ) (n : ℕ) : ℤ :=
  C ^ 2 + prefixSum y (n / 2) ^ 2 +
    2 * ∑ i ∈ Ioc (n / 2) n, y i * prefixSum y (n - i)

lemma even_prefix_detected (C : ℤ) (y : ℕ → ℤ) (hC : Odd C) (j : ℕ)
    (h : ¬ Odd (prefixSum y j)) : triangle C y (2 * j) ≠ 0 := by
  obtain ⟨a, ha⟩ := hC
  have he : Even (prefixSum y j) := Int.not_odd_iff_even.mp h
  obtain ⟨b, hb⟩ := he
  unfold triangle
  rw [show 2 * j / 2 = j by omega, ha, hb]
  generalize ∑ i ∈ Ioc j (2 * j), y i * prefixSum y (2 * j - i) = t
  have hid : (2*a+1)^2 + (b+b)^2 + 2*t = 2*(2*a^2+2*a+2*b^2+t)+1 := by ring
  rw [hid]
  omega

lemma odd_prefix_detected (C : ℤ) (y : ℕ → ℤ) (hC : Odd C) (n : ℕ)
    (hn : Odd (prefixSum y n)) (hu : Odd (prefixSum y (n / 2)))
    (hcross : ∀ i ∈ Ioc (n / 2) n, y i ≠ 0 → Odd (prefixSum y (n - i))) :
    triangle C y n ≠ 0 := by
  have he : (2 : ℤ) ∣ ∑ i ∈ Ioc (n / 2) n, (y i * prefixSum y (n - i) - y i) := by
    apply Finset.dvd_sum
    intro i hi
    by_cases h : y i = 0
    · simp [h]
    obtain ⟨w, hw⟩ := hcross i hi h
    exact ⟨y i * w, by rw [hw]; ring⟩
  rw [sum_sub_distrib] at he
  have hs : ∑ i ∈ Ioc (n / 2) n, y i = prefixSum y n - prefixSum y (n / 2) := by
    have hsplit : range (n + 1) = range (n / 2 + 1) ∪ Ioc (n / 2) n := by
      ext i
      simp only [mem_range, mem_union, mem_Ioc]
      omega
    have hd : Disjoint (range (n / 2 + 1)) (Ioc (n / 2) n) := by
      rw [disjoint_left]
      intro i hi hi'
      have hlo := (mem_Ioc.mp hi').1
      have hhi := mem_range.mp hi
      omega
    unfold prefixSum
    rw [hsplit, sum_union hd, add_sub_cancel_left]
  rw [hs] at he
  obtain ⟨t, ht⟩ := he
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hu
  obtain ⟨c, hc⟩ := hn
  have hx : (∑ i ∈ Ioc (n / 2) n, y i * prefixSum y (n - i)) = 2 * (t + c - b) := by
    omega
  unfold triangle
  rw [ha, hb, hx]
  have hid : (2*a+1)^2 + (2*b+1)^2 + 2*(2*(t+c-b)) =
      4*(a^2+a+b^2+t+c)+2 := by ring
  rw [hid]
  omega

/-- The coefficients where the triangular square is nonzero cover the entire
first half, up to one translation per nonzero input and three elementary images. -/
theorem triangle_support (C : ℤ) (y : ℕ → ℤ) (hC : Odd C) (M : ℕ) :
    let A := (range (M + 1)).filter fun i => y i ≠ 0
    let B := (range (M + 1)).filter fun i => triangle C y i ≠ 0
    M / 2 + 1 ≤ (A.card + 4) * B.card := by
  intro A B
  let bad := (range (M / 2 + 1)).filter fun i => ¬ Odd (prefixSum y i)
  have hb : bad.card ≤ B.card := by
    apply card_le_card_of_injOn (fun j => 2 * j)
    · intro j hj
      obtain ⟨hj, he⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hj
      have hindex : 2 * j < M + 1 := by omega
      exact mem_filter.mpr ⟨mem_range.mpr hindex, even_prefix_detected C y hC j he⟩
    · intro i _ j _ heq
      change 2 * i = 2 * j at heq
      omega
  let sums := (A ×ˢ bad).image fun ij => ij.1 + ij.2
  have hcover : range (M / 2 + 1) ⊆
      B ∪ bad ∪ bad.image (fun j => 2 * j) ∪ bad.image (fun j => 2 * j + 1) ∪ sums := by
    intro n hn
    have hn' := mem_range.mp hn
    simp only [mem_union]
    by_cases hnodd : Odd (prefixSum y n)
    · by_cases hu : Odd (prefixSum y (n / 2))
      · by_cases hc : ∀ i ∈ Ioc (n / 2) n, y i ≠ 0 → Odd (prefixSum y (n - i))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr
            ⟨mem_range.mpr (by omega), odd_prefix_detected C y hC n hnodd hu hc⟩))))
        · push Not at hc
          obtain ⟨i, hi, hy, he⟩ := hc
          have hi' := mem_Ioc.mp hi
          right
          apply mem_image.mpr
          exact ⟨(i, n - i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hy⟩,
            mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩⟩, by dsimp; omega⟩
      · have hbad : n / 2 ∈ bad := mem_filter.mpr ⟨mem_range.mpr (by omega), hu⟩
        rcases show 2 * (n / 2) = n ∨ 2 * (n / 2) + 1 = n by omega with h | h
        · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨_, hbad, h⟩)))
        · exact Or.inl (Or.inr (mem_image.mpr ⟨_, hbad, h⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hn, hnodd⟩))))
  have hcount := card_le_card hcover
  rw [card_range] at hcount
  have hsum : sums.card ≤ A.card * B.card := by
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ hb
  have him0 : (bad.image fun j => 2 * j).card ≤ bad.card := card_image_le
  have him1 : (bad.image fun j => 2 * j + 1).card ≤ bad.card := card_image_le
  have h0 := card_union_le B bad
  have h1 := card_union_le (B ∪ bad) (bad.image fun j => 2 * j)
  have h2 := card_union_le (B ∪ bad ∪ bad.image fun j => 2 * j) (bad.image fun j => 2 * j + 1)
  have h3 := card_union_le (B ∪ bad ∪ bad.image (fun j => 2 * j) ∪
    bad.image (fun j => 2 * j + 1)) sums
  rw [Nat.add_mul]
  omega

/-- Convert the triangular support count and a quadratic upper estimate
on its nonzero coefficients into an explicit cubic inequality. -/
theorem odd_support_bound (C : ℤ) (y : ℕ → ℤ) (hC : Odd C) (M p L : ℕ) :
    let A := (range (M + 1)).filter fun i => y i ≠ 0
    let B := (range (M + 1)).filter fun i => triangle C y i ≠ 0
    (p - 1) * B.card ≤ C.natAbs ^ 2 + L ^ 2 * A.card ^ 2 →
    (p - 1) * (M / 2 + 1) ≤
      (A.card + 4) * (C.natAbs ^ 2 + L ^ 2 * A.card ^ 2) := by
  intro A B hB
  have hA : M / 2 + 1 ≤ (A.card + 4) * B.card := triangle_support C y hC M
  calc
    _ ≤ (p - 1) * ((A.card + 4) * B.card) := Nat.mul_le_mul_left _ hA
    _ = (A.card + 4) * ((p - 1) * B.card) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hB

end A105751.DigitSupport
