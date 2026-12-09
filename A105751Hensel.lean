import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! The simple-root step for the normalized A105751 polynomial. -/

namespace A105751

open Polynomial

theorem hensel_norm_at_zero {p : ℕ} [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (Q : Polynomial ℤ_[p]) (h₀ : ‖c₀‖ < 1) (h₁ : ‖c₁‖ = 1) :
    ∃ z : ℤ_[p], c₀ + z * (c₁ + z * Q.eval z) = 0 ∧ ‖z‖ = ‖c₀‖ := by
  let G : Polynomial ℤ_[p] := C c₀ + X * (C c₁ + X * Q)
  have hg₀ : G.aeval (0 : ℤ_[p]) = c₀ := by simp [G]
  have hg₁ : G.derivative.aeval (0 : ℤ_[p]) = c₁ := by
    simp [G, derivative_mul]
  have hnorm : ‖G.aeval (0 : ℤ_[p])‖ < ‖G.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa only [hg₀, hg₁, h₁, one_pow] using h₀
  obtain ⟨z, hz, hzsmall, _, _⟩ := hensels_lemma hnorm
  have hz_lt : ‖z‖ < 1 := by simpa only [sub_zero, hg₁, h₁] using hzsmall
  have hzq_lt : ‖z * Q.eval z‖ < ‖c₁‖ := by
    rw [norm_mul, h₁]
    calc
      ‖z‖ * ‖Q.eval z‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using hz_lt
  have hunit : ‖c₁ + z * Q.eval z‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hzq_lt), max_eq_left hzq_lt.le, h₁]
  have hz_eq : c₀ + z * (c₁ + z * Q.eval z) = 0 := by
    simpa [G, aeval_def] using hz
  refine ⟨z, hz_eq, ?_⟩
  have hc : z * (c₁ + z * Q.eval z) = -c₀ := eq_neg_of_add_eq_zero_right hz_eq
  simpa only [norm_mul, hunit, mul_one, norm_neg] using congrArg norm hc

theorem padic_five_sqrt_neg_one [Fact (Nat.Prime 5)] : ∃ r : ℤ_[5], r ^ 2 = -1 := by
  have h₀ : ‖(5 : ℤ_[5])‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).2
    exact dvd_refl _
  have h₁ : ‖(4 : ℤ_[5])‖ = 1 := by
    exact (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 4)).2 (by decide)
  obtain ⟨z, hz, _⟩ := hensel_norm_at_zero (5 : ℤ_[5]) (4 : ℤ_[5]) 1 h₀ h₁
  simp only [eval_one] at hz
  refine ⟨2 + z, ?_⟩
  linear_combination hz

end A105751
