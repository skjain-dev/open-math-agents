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

lemma helperA (p : ℕ) [Fact p.Prime] (y : ℤ_[p]) (M : ℕ)
    (h : ¬ (p : ℤ_[p]) ^ (M + 1) ∣ y) : y ∣ (p : ℤ_[p]) ^ M := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h (dvd_zero _)
  have hv : y.valuation ≤ M := by
    by_contra hlt
    push_neg at hlt
    apply h
    rw [PadicInt.unitCoeff_spec hy]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ hlt) _
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, y = (u : ℤ_[p]) * (p : ℤ_[p]) ^ y.valuation :=
    ⟨_, PadicInt.unitCoeff_spec hy⟩
  generalize y.valuation = v at hu hv
  subst hu
  refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (M - v), ?_⟩
  have e : (p : ℤ_[p]) ^ M = (p : ℤ_[p]) ^ v * (p : ℤ_[p]) ^ (M - v) := by
    rw [← pow_add]
    congr 1
    omega
  have hinv : (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul]
    simp
  rw [e]
  linear_combination (-((p : ℤ_[p]) ^ v * (p : ℤ_[p]) ^ (M - v))) * hinv

lemma facLem (p : ℕ) [Fact p.Prime] (M L : ℕ) (a d : ℤ_[p])
    (hA : ¬ (p : ℤ_[p]) ^ (M + 1) ∣ a) (hd : (p : ℤ_[p]) ^ (M + L + 1) ∣ d) :
    ∃ t : ℤ_[p], a + d = a * (1 + (p : ℤ_[p]) ^ (L + 1) * t) := by
  obtain ⟨w, hw⟩ := helperA p a M hA
  obtain ⟨s, hs⟩ := hd
  refine ⟨w * s, ?_⟩
  have e : (p : ℤ_[p]) ^ (M + L + 1) = (p : ℤ_[p]) ^ M * (p : ℤ_[p]) ^ (L + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hs, e, hw]
  ring

lemma prodLem (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (s : Finset ℕ) (f g : ℕ → ℤ_[p])
    (h : ∀ k ∈ s, ∃ t : ℤ_[p], g k = f k * (1 + c * t)) :
    ∃ T : ℤ_[p], ∏ k ∈ s, g k = (∏ k ∈ s, f k) * (1 + c * T) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T, hT⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨t, ht⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨t + T + c * t * T, ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ht, hT]
    ring

lemma unitNorm (p : ℕ) [Fact p.Prime] (L : ℕ) (T : ℤ_[p]) :
    ‖(1 : ℤ_[p]) + (p : ℤ_[p]) ^ (L + 1) * T‖ = 1 := by
  have hc : ‖(p : ℤ_[p]) ^ (L + 1)‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_pow_self _ (Nat.succ_ne_zero L))
  have hlt : ‖(p : ℤ_[p]) ^ (L + 1) * T‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_one, norm_mul]
    calc ‖(p : ℤ_[p]) ^ (L + 1)‖ * ‖T‖ ≤ ‖(p : ℤ_[p]) ^ (L + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one T) (norm_nonneg _)
      _ < 1 := by simpa using hc
  rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_one]

theorem moving_root_i (p : ℕ) [Fact p.Prime] (n M L : ℕ) (x ξ : ℤ_[p])
    (hM : ∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x)
    (hroot : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)))
    (hclose : (p : ℤ_[p]) ^ (M + L + 1) ∣ x - ξ) :
    ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖ ∧
    ((p : ℤ_[p]) ^ (L + 1) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))) := by
  have h1 : ∀ k ∈ Icc 1 n, ∃ t : ℤ_[p], ((k : ℤ_[p]) - ξ) =
      ((k : ℤ_[p]) - x) * (1 + (p : ℤ_[p]) ^ (L + 1) * t) := by
    intro k hk
    obtain ⟨t, ht⟩ := facLem p M L ((k : ℤ_[p]) - x) (x - ξ) (hM k hk).1 hclose
    exact ⟨t, by rw [← ht]; ring⟩
  have h2 : ∀ k ∈ Icc 1 n, ∃ t : ℤ_[p], ((k : ℤ_[p]) + ξ) =
      ((k : ℤ_[p]) + x) * (1 + (p : ℤ_[p]) ^ (L + 1) * t) := by
    intro k hk
    have hd : (p : ℤ_[p]) ^ (M + L + 1) ∣ ξ - x := by
      have : ξ - x = -(x - ξ) := by ring
      rw [this]
      exact (dvd_neg).2 hclose
    obtain ⟨t, ht⟩ := facLem p M L ((k : ℤ_[p]) + x) (ξ - x) (hM k hk).2 hd
    exact ⟨t, by rw [← ht]; ring⟩
  obtain ⟨T₁, hT₁⟩ := prodLem p ((p : ℤ_[p]) ^ (L + 1)) (Icc 1 n)
    (fun k => (k : ℤ_[p]) - x) (fun k => (k : ℤ_[p]) - ξ) h1
  obtain ⟨T₂, hT₂⟩ := prodLem p ((p : ℤ_[p]) ^ (L + 1)) (Icc 1 n)
    (fun k => (k : ℤ_[p]) + x) (fun k => (k : ℤ_[p]) + ξ) h2
  have hroot' : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * (1 + (p : ℤ_[p]) ^ (L + 1) * T₁) =
      (-1) ^ n * ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) *
        (1 + (p : ℤ_[p]) ^ (L + 1) * T₂)) := by
    rw [← hT₁, ← hT₂]
    exact hroot
  have n1 := unitNorm p L T₁
  have n2 := unitNorm p L T₂
  have hε : ‖((-1 : ℤ_[p]) ^ n)‖ = 1 := by simp
  constructor
  · have := congrArg norm hroot'
    rw [norm_mul, norm_mul, norm_mul, n1, n2, hε] at this
    simpa using this
  · have hu : IsUnit (1 + (p : ℤ_[p]) ^ (L + 1) * T₂) := PadicInt.isUnit_iff.2 n2
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    refine ⟨(T₂ - T₁) * w, ?_⟩
    linear_combination w * hroot' + ((-1 : ℤ_[p]) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))
      - (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) * hw

end A105751
