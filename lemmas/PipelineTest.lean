import Mathlib

-- audit: A105751.pipeline_test

namespace A105751

open Finset

/-- Statement of the moving-root lemma, part (i). -/
def MovingRootIStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n M L : ℕ) (x ξ : ℤ_[p]),
    (∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x) →
    (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)) →
    (p : ℤ_[p]) ^ (M + L + 1) ∣ x - ξ →
    ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖ ∧
    ((p : ℤ_[p]) ^ (L + 1) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)))

/-- Statement of the moving-root lemma, part (ii). -/
def MovingRootIIStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n M μ : ℕ) (x : ℤ_[p]),
    (∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x) →
    ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖ →
    ‖∑ k ∈ Icc 1 n, (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ =
      (p : ℝ) ^ ((M : ℤ) - (μ : ℤ)) →
    ((p : ℤ_[p]) ^ (2 * μ + 1) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))) →
    ∃! ξ : ℤ_[p],
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)) ∧
      (p : ℤ_[p]) ^ (M + μ + 1) ∣ ξ - x

/-- Statement of the aligned data at `n = 2 p^m - 1`. -/
def AlignedDataStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m c : ℕ) (x : ℤ_[p]), 5 ≤ p → 1 ≤ m → 0 < c → c < p ^ m →
    (p : ℤ_[p]) ^ (m + 1) ∣
      x - ((c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m) →
    (∀ k ∈ Icc 1 (2 * p ^ m - 1), ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) + x) ∧
    ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)‖ =
      ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x)‖ ∧
    ((p : ℤ_[p]) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)) -
        (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x))) ∧
    ‖∑ k ∈ Icc 1 (2 * p ^ m - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ = (p : ℝ) ^ (m : ℤ)

theorem pipeline_test (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ‖x‖ ≤ 1 := PadicInt.norm_le_one x

end A105751
