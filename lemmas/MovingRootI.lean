import Mathlib

/-!
# A105751: the moving-root lemma, part (i)

Notation: for `x : ℤ_[p]` and `n : ℕ`,
`P⁻ = ∏_{k=1}^n (k - x)`, `P⁺ = ∏_{k=1}^n (k + x)` and `F_n(x) = P⁻ - (-1)^n P⁺`.
For `x^2 = -1` the integer `a(n) = Im ∏_{k=0}^n (1 + k i)` of OEIS A105751 has
`v_p(a(n)) = v_p(F_n(x))`.

If `ξ` is a root of `F_n`, no `k - x` or `k + x` with `1 ≤ k ≤ n` is divisible by `p^(M+1)`, and
`x ≡ ξ (mod p^(M+L+1))`, then `‖P⁻‖ = ‖P⁺‖` (the index `n` is a tie for `x`) and
`p^(L+1) * P⁻` divides `F_n(x)` (the excess is at least `L + 1`).
-/

-- audit: A105751.moving_root_i

namespace A105751

open Finset

theorem moving_root_i (p : ℕ) [Fact p.Prime] (n M L : ℕ) (x ξ : ℤ_[p])
    (hM : ∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x)
    (hroot : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)))
    (hclose : (p : ℤ_[p]) ^ (M + L + 1) ∣ x - ξ) :
    ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖ ∧
    ((p : ℤ_[p]) ^ (L + 1) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))) := by
  sorry

end A105751
