import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! The simple-root step for the normalized A105751 polynomial. -/

namespace A105751

open Polynomial

private theorem hensel_norm_at_zero_of_lt_sq {p : ℕ} [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (Q : Polynomial ℤ_[p]) (h₀ : ‖c₀‖ < ‖c₁‖ ^ 2) :
    ∃ z : ℤ_[p], c₀ + z * (c₁ + z * Q.eval z) = 0 ∧
      ‖z‖ < ‖c₁‖ ∧ ‖z‖ * ‖c₁‖ = ‖c₀‖ := by
  let G : Polynomial ℤ_[p] := C c₀ + X * (C c₁ + X * Q)
  have hg₀ : G.aeval (0 : ℤ_[p]) = c₀ := by simp [G]
  have hg₁ : G.derivative.aeval (0 : ℤ_[p]) = c₁ := by
    simp [G, derivative_mul]
  have hnorm : ‖G.aeval (0 : ℤ_[p])‖ < ‖G.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa only [hg₀, hg₁] using h₀
  obtain ⟨z, hz, hzsmall, _, _⟩ := hensels_lemma hnorm
  have hz_lt : ‖z‖ < ‖c₁‖ := by simpa only [sub_zero, hg₁] using hzsmall
  have hzq_lt : ‖z * Q.eval z‖ < ‖c₁‖ := by
    rw [norm_mul]
    calc
      ‖z‖ * ‖Q.eval z‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < ‖c₁‖ := by simpa only [mul_one] using hz_lt
  have hnorm_sum : ‖c₁ + z * Q.eval z‖ = ‖c₁‖ := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hzq_lt), max_eq_left hzq_lt.le]
  have hz_eq : c₀ + z * (c₁ + z * Q.eval z) = 0 := by
    simpa [G, aeval_def] using hz
  refine ⟨z, hz_eq, hz_lt, ?_⟩
  have hc : z * (c₁ + z * Q.eval z) = -c₀ := eq_neg_of_add_eq_zero_right hz_eq
  simpa only [norm_mul, hnorm_sum, norm_neg] using congrArg norm hc

theorem hensel_norm_at_zero {p : ℕ} [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (Q : Polynomial ℤ_[p]) (h₀ : ‖c₀‖ < 1) (h₁ : ‖c₁‖ = 1) :
    ∃ z : ℤ_[p], c₀ + z * (c₁ + z * Q.eval z) = 0 ∧ ‖z‖ = ‖c₀‖ := by
  obtain ⟨z, hz, _, hnorm⟩ := hensel_norm_at_zero_of_lt_sq c₀ c₁ Q (by simpa [h₁] using h₀)
  exact ⟨z, hz, by simpa [h₁] using hnorm⟩

private theorem hensel_coefficients_of_lt_sq {p : ℕ} [Fact p.Prime] (G : Polynomial ℤ_[p])
    (h₀ : ‖G.coeff 0‖ < ‖G.coeff 1‖ ^ 2) :
    ∃ z : ℤ_[p], G.eval z = 0 ∧ ‖z‖ < ‖G.coeff 1‖ ∧
      ‖z‖ * ‖G.coeff 1‖ = ‖G.coeff 0‖ := by
  obtain ⟨z, hz, hz_lt, hnorm⟩ :=
    hensel_norm_at_zero_of_lt_sq (G.coeff 0) (G.coeff 1) G.divX.divX h₀
  refine ⟨z, ?_, hz_lt, hnorm⟩
  have hG : C (G.coeff 0) + X * (C (G.coeff 1) + X * G.divX.divX) = G := calc
    _ = X * (X * G.divX.divX + C (G.divX.coeff 0)) + C (G.coeff 0) := by
      simp only [coeff_divX, zero_add]
      ring
    _ = X * G.divX + C (G.coeff 0) := by rw [X_mul_divX_add]
    _ = G := X_mul_divX_add G
  rw [← hG]
  simpa using hz

theorem hensel_coefficients_at_zero {p : ℕ} [Fact p.Prime] (G : Polynomial ℤ_[p])
    (h₀ : ‖G.coeff 0‖ < 1) (h₁ : ‖G.coeff 1‖ = 1) :
    ∃ z : ℤ_[p], G.eval z = 0 ∧ ‖z‖ = ‖G.coeff 0‖ := by
  obtain ⟨z, hz, _, hnorm⟩ := hensel_coefficients_of_lt_sq G (by simpa [h₁] using h₀)
  exact ⟨z, hz, by simpa [h₁] using hnorm⟩

/-- In the two-slope regime, the two roots account for the norm throughout the open unit disk. -/
theorem hensel_two_root_depths {p : ℕ} [Fact p.Prime] (G : Polynomial ℤ_[p])
    (h₀ : ‖G.coeff 0‖ < ‖G.coeff 1‖ ^ 2) (h₁ : ‖G.coeff 1‖ < 1)
    (h₂ : ‖G.coeff 2‖ = 1) :
    ∃ z w : ℤ_[p], G.eval z = 0 ∧ G.eval w = 0 ∧ ‖z‖ < ‖w‖ ∧
      ‖z‖ * ‖w‖ = ‖G.coeff 0‖ ∧ ‖w‖ = ‖G.coeff 1‖ ∧
        ∀ t : ℤ_[p], ‖t‖ < 1 → ‖G.eval t‖ = ‖t - z‖ * ‖t - w‖ := by
  obtain ⟨z, hz, hz_lt, hz_norm⟩ := hensel_coefficients_of_lt_sq G h₀
  have hdiv : X - C z ∣ G := dvd_iff_isRoot.mpr hz
  obtain ⟨Q, hG⟩ := hdiv
  have hcoef (k : ℕ) : Q.coeff k = G.coeff (k + 1) + z * Q.coeff (k + 1) := by
    rw [hG, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    ring
  have hbound (x : ℤ_[p]) : ‖z * x‖ ≤ ‖z‖ := by
    rw [norm_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one x) (norm_nonneg z)
  have hsmall0 : ‖z * Q.coeff 1‖ < ‖G.coeff 1‖ := (hbound _).trans_lt hz_lt
  have hsmall1 : ‖z * Q.coeff 2‖ < ‖G.coeff 2‖ := by
    rw [h₂]
    exact (hbound _).trans_lt (hz_lt.trans h₁)
  have hnorm0 : ‖Q.coeff 0‖ = ‖G.coeff 1‖ := by
    rw [hcoef 0, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall0), max_eq_left hsmall0.le]
  have hnorm1 : ‖Q.coeff 1‖ = 1 := by
    rw [hcoef 1, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall1), max_eq_left hsmall1.le, h₂]
  obtain ⟨w, hw, hw_norm⟩ := hensel_coefficients_at_zero Q (by rw [hnorm0]; exact h₁) hnorm1
  have hw_norm' := hw_norm.trans hnorm0
  refine ⟨z, w, hz, ?_, ?_, ?_, hw_norm', ?_⟩
  · simp [hG, hw]
  · simpa only [hw_norm'] using hz_lt
  · simpa only [hw_norm'] using hz_norm
  · have hdivQ : X - C w ∣ Q := dvd_iff_isRoot.mpr hw
    obtain ⟨U, hQ⟩ := hdivQ
    have hU₀ : U.coeff 0 = Q.coeff 1 + w * U.coeff 1 := by
      rw [hQ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      ring
    have hsmall_mul (x y : ℤ_[p]) (hx : ‖x‖ < 1) : ‖x * y‖ < 1 := by
      rw [norm_mul]
      calc
        ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one y) (norm_nonneg x)
        _ < 1 := by simpa only [mul_one] using hx
    have hw_lt : ‖w‖ < 1 := by simpa only [hw_norm'] using h₁
    have hsmallU : ‖w * U.coeff 1‖ < ‖Q.coeff 1‖ := by
      rw [hnorm1]
      exact hsmall_mul w _ hw_lt
    have hunitU : ‖U.coeff 0‖ = 1 := by
      rw [hU₀, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmallU), max_eq_left hsmallU.le, hnorm1]
    intro t ht
    have heval : U.eval t = t * U.divX.eval t + U.coeff 0 := by
      simpa only [eval_add, eval_mul, eval_X, eval_C] using
        (congrArg (fun P : Polynomial ℤ_[p] => P.eval t) (X_mul_divX_add U)).symm
    have hsmallEval : ‖t * U.divX.eval t‖ < ‖U.coeff 0‖ := by
      rw [hunitU]
      exact hsmall_mul t _ ht
    have hUeval : ‖U.eval t‖ = 1 := by
      rw [heval, PadicInt.norm_add_eq_max_of_ne (ne_of_lt hsmallEval), max_eq_right hsmallEval.le, hunitU]
    simp [hG, hQ, norm_mul, hUeval]

/-- A unit difference in the first coefficients gives a root at exactly the constant depth. -/
theorem hensel_normalized_products {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℤ_[p])
    (R : ℤ_[p]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (hR : ‖1 - R‖ < 1) (hlinear : ‖P.coeff 1 - Q.coeff 1‖ = 1) :
    ∃ z : ℤ_[p], P.eval z = R * Q.eval z ∧ ‖z‖ = ‖1 - R‖ := by
  let G := P - C R * Q
  have hG₀ : G.coeff 0 = 1 - R := by simp [G, hP, hQ]
  have hG₁ : G.coeff 1 = (P.coeff 1 - Q.coeff 1) + (1 - R) * Q.coeff 1 := by
    simp only [G, coeff_sub, coeff_C_mul]
    ring
  have hsmall : ‖(1 - R) * Q.coeff 1‖ < ‖P.coeff 1 - Q.coeff 1‖ := by
    rw [norm_mul, hlinear]
    calc
      ‖1 - R‖ * ‖Q.coeff 1‖ ≤ ‖1 - R‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using hR
  have hunit : ‖G.coeff 1‖ = 1 := by
    rw [hG₁, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall), max_eq_left hsmall.le, hlinear]
  obtain ⟨z, hz, hnorm⟩ := hensel_coefficients_at_zero G (hG₀ ▸ hR) hunit
  refine ⟨z, ?_, hnorm.trans (congrArg norm hG₀)⟩
  simpa [G, sub_eq_zero] using hz

/-- Two-root lifting for the difference of the normalized split products. -/
theorem hensel_normalized_two_products {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℤ_[p])
    (R : ℤ_[p]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (hR : ‖1 - R‖ < ‖P.coeff 1 - Q.coeff 1‖ ^ 2)
    (h₁ : ‖P.coeff 1 - Q.coeff 1‖ < 1) (h₂ : ‖P.coeff 2 - Q.coeff 2‖ = 1) :
    ∃ z w : ℤ_[p], ‖z‖ < ‖w‖ ∧ ‖z‖ * ‖w‖ = ‖1 - R‖ ∧
      ‖w‖ = ‖P.coeff 1 - Q.coeff 1‖ ∧
        ∀ t : ℤ_[p], ‖t‖ < 1 → ‖P.eval t - R * Q.eval t‖ = ‖t - z‖ * ‖t - w‖ := by
  let G := P - C R * Q
  have hg₀ : G.coeff 0 = 1 - R := by simp [G, hP, hQ]
  have hg (j : ℕ) : G.coeff j = (P.coeff j - Q.coeff j) + (1 - R) * Q.coeff j := by
    simp only [G, coeff_sub, coeff_C_mul]
    ring
  have hsmall : ‖1 - R‖ < ‖P.coeff 1 - Q.coeff 1‖ := by
    apply hR.trans_le
    rw [pow_two]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h₁.le (norm_nonneg (P.coeff 1 - Q.coeff 1))
  have hbound (j : ℕ) : ‖(1 - R) * Q.coeff j‖ ≤ ‖1 - R‖ := by
    rw [norm_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (Q.coeff j)) (norm_nonneg (1 - R))
  have hsmall₁ : ‖(1 - R) * Q.coeff 1‖ < ‖P.coeff 1 - Q.coeff 1‖ :=
    (hbound 1).trans_lt hsmall
  have hsmall₂ : ‖(1 - R) * Q.coeff 2‖ < ‖P.coeff 2 - Q.coeff 2‖ := by
    rw [h₂]
    exact (hbound 2).trans_lt (hsmall.trans h₁)
  have hg₁ : ‖G.coeff 1‖ = ‖P.coeff 1 - Q.coeff 1‖ := by
    rw [hg 1, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall₁), max_eq_left hsmall₁.le]
  have hg₂ : ‖G.coeff 2‖ = 1 := by
    rw [hg 2, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall₂), max_eq_left hsmall₂.le, h₂]
  obtain ⟨z, w, _, _, hzw, hnorm, hw, heval⟩ := hensel_two_root_depths G
    (by simpa only [hg₀, hg₁] using hR) (by simpa only [hg₁] using h₁) hg₂
  refine ⟨z, w, hzw, by simpa only [hg₀] using hnorm, hw.trans hg₁, ?_⟩
  intro t ht
  simpa [G] using heval t ht

theorem normalized_linear_product_coeffs {R ι : Type*} [CommRing R]
    (s : Finset ι) (u : ι → R) :
    let P := ∏ i ∈ s, (1 + C (u i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 = ∑ i ∈ s, u i := by
  classical
  have h :
      (∏ i ∈ s, (1 + C (u i) * X)).eval 0 = 1 ∧
      (∏ i ∈ s, (1 + C (u i) * X)).derivative.eval 0 = ∑ i ∈ s, u i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      constructor
      · simp [ih.1]
      · simp [derivative_mul, ih.1, ih.2]
  simpa only [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add, mul_one]
    using h

theorem normalized_linear_coefficient {p : ℕ} [Fact p.Prime] (a b d q : ℤ_[p])
    (ha : (a : ℚ_[p]) ≠ 0) (hdepth : ‖q‖ ≤ ‖a * b‖) :
    ∃ x : ℤ_[p], (x : ℚ_[p]) = (q : ℚ_[p]) * (d : ℚ_[p]) / (a : ℚ_[p]) := by
  have hab : ‖a * b‖ ≤ ‖a‖ := by
    rw [norm_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (norm_nonneg a)
  have hqd : ‖q‖ * ‖d‖ ≤ ‖q‖ := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (norm_nonneg q)
  have hnorm : ‖(q : ℚ_[p]) * (d : ℚ_[p]) / (a : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, norm_mul, (div_le_iff₀ (norm_pos_iff.mpr ha))]
    simpa only [PadicInt.padic_norm_e_of_padicInt, one_mul] using
      hqd.trans (hdepth.trans hab)
  exact ⟨⟨_, hnorm⟩, rfl⟩

theorem split_product_coordinates {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 = -1)
    (A B : ℕ → R) (ha : A 0 = 1) (hb : B 0 = 0)
    (step : ∀ n : ℕ, let k : R := (n : R) + 1
      A (n + 1) = A n - k * B n ∧ B (n + 1) = B n + k * A n) (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), (1 + (k : R) * r)) = A n + r * B n := by
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := step n
    rw [Finset.prod_range_succ, ih, hA, hB]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination ((n : R) + 1) * B n * hr

theorem split_coefficient_difference {K : Type*} [Field K] {r : K} (hr : r ^ 2 = -1)
    (k q : K) (hk : 1 + k ^ 2 ≠ 0) :
    q * (k * r) / (1 + k * r) - q * (-(k * r)) / (1 - k * r) =
      2 * r * q * k / (1 + k ^ 2) := by
  have hprod : (1 + k * r) * (1 - k * r) = 1 + k ^ 2 := by
    linear_combination -(k ^ 2) * hr
  have hn := mul_ne_zero_iff.mp (hprod.symm ▸ hk)
  rw [← hprod]
  field_simp [hn.1, hn.2]
  <;> ring

theorem clear_normalized_product {K ι : Type*} [Field K] (s : Finset ι)
    (a b : ι → K) (x : K) (ha : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i) * (∏ i ∈ s, (1 + (b i / a i) * x)) =
      ∏ i ∈ s, (a i + b i * x) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  field_simp [ha i hi]
  <;> ring

theorem norm_root_transport {p : ℕ} [Fact p.Prime] (r q z : ℤ_[p])
    (hr : r ^ 2 = -1) (hz : ‖z‖ < 1) :
    ‖(r : ℚ_[p]) - (r : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p]))‖ = ‖q‖ * ‖z‖ := by
  have hr_unit : ‖r‖ = 1 := by
    have h : ‖r‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg norm hr
    nlinarith [norm_nonneg r]
  have hsmall : ‖q * z‖ < 1 := by
    rw [norm_mul]
    calc
      ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg z)
      _ < 1 := by simpa only [one_mul] using hz
  have hu : ‖(1 : ℤ_[p]) + q * z‖ = 1 := by
    have hlt : ‖q * z‖ < ‖(1 : ℤ_[p])‖ := by simpa only [norm_one] using hsmall
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_one]
  have hu' : ‖(1 : ℚ_[p]) + (q : ℚ_[p]) * (z : ℚ_[p])‖ = 1 := by
    exact hu
  have hn : (1 : ℚ_[p]) + (q : ℚ_[p]) * (z : ℚ_[p]) ≠ 0 := by
    intro h
    simpa [h] using hu'
  have hquot :
      (r : ℚ_[p]) - (r : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p])) =
        (r : ℚ_[p]) * (q : ℚ_[p]) * (z : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p])) := by
    field_simp [hn]
    <;> ring
  rw [hquot]
  simp only [norm_div, norm_mul, hu', PadicInt.padic_norm_e_of_padicInt, hr_unit, one_mul,
    div_one]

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
