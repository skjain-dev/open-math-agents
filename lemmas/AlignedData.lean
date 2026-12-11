import Mathlib

/-!
# A105751: the aligned index n = 2 p^m - 1

Notation: for `x : ℤ_[p]` and `n : ℕ`,
`P⁻ = ∏_{k=1}^n (k - x)`, `P⁺ = ∏_{k=1}^n (k + x)` and `F_n(x) = P⁻ - (-1)^n P⁺`.
For `x^2 = -1` the integer `a(n) = Im ∏_{k=0}^n (1 + k i)` of OEIS A105751 has
`v_p(a(n)) = v_p(F_n(x))`.

Let `p ≥ 5`, `m ≥ 1`, `0 < c < p^m` and `x ≡ c + ((p-1)/2) p^m (mod p^(m+1))`. At `n = 2 p^m - 1`:
no `k ∓ x` is divisible by `p^(m+1)`; `n` is a tie; `p * P⁻` divides `F_n(x)` (excess at least 1); and
`D = ∑ (1/(k - x) + 1/(k + x))` has norm exactly `p^m` (so `μ = 0`).
-/

-- audit: A105751.aligned_data

namespace A105751

open Finset

theorem aligned_data (p : ℕ) [Fact p.Prime] (m c : ℕ) (x : ℤ_[p]) (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hc0 : 0 < c) (hc : c < p ^ m)
    (hx : (p : ℤ_[p]) ^ (m + 1) ∣
      x - ((c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m)) :
    (∀ k ∈ Icc 1 (2 * p ^ m - 1), ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) + x) ∧
    ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)‖ =
      ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x)‖ ∧
    ((p : ℤ_[p]) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)) -
        (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x))) ∧
    ‖∑ k ∈ Icc 1 (2 * p ^ m - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ = (p : ℝ) ^ (m : ℤ) := by
  sorry

end A105751
