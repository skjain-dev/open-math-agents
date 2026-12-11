import Mathlib

/-!
# A105751: the moving-root lemma, part (ii)

Notation: for `x : ℤ_[p]` and `n : ℕ`,
`P⁻ = ∏_{k=1}^n (k - x)`, `P⁺ = ∏_{k=1}^n (k + x)` and `F_n(x) = P⁻ - (-1)^n P⁺`.
For `x^2 = -1` the integer `a(n) = Im ∏_{k=0}^n (1 + k i)` of OEIS A105751 has
`v_p(a(n)) = v_p(F_n(x))`.

Let `M` bound the valuations of all `k ∓ x`, let `n` be a tie (`‖P⁻‖ = ‖P⁺‖`), let
`D = ∑ (1/(k - x) + 1/(k + x))` have norm `p^(M - μ)`, and let the excess exceed `2μ`
(`p^(2μ+1) * P⁻` divides `F_n(x)`). Then `F_n` has exactly one root `ξ` in `ℤ_[p]` with
`ξ ≡ x (mod p^(M+μ+1))`.
-/

-- audit: A105751.moving_root_ii

namespace A105751

open Finset

theorem moving_root_ii (p : ℕ) [Fact p.Prime] (n M μ : ℕ) (x : ℤ_[p])
    (hM : ∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x)
    (htie : ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖)
    (hμ : ‖∑ k ∈ Icc 1 n, (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ =
      (p : ℝ) ^ ((M : ℤ) - (μ : ℤ)))
    (hexc : ((p : ℤ_[p]) ^ (2 * μ + 1) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)))) :
    ∃! ξ : ℤ_[p],
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)) ∧
      (p : ℤ_[p]) ^ (M + μ + 1) ∣ ξ - x := by
  sorry

end A105751
