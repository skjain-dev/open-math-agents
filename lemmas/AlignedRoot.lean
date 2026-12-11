import Mathlib

/-!
# A105751: aligned roots, and generic x have unbounded excess

Notation: for `x : ℤ_[p]` and `n : ℕ`,
`P⁻ = ∏_{k=1}^n (k - x)`, `P⁺ = ∏_{k=1}^n (k + x)` and `F_n(x) = P⁻ - (-1)^n P⁺`.
For `x^2 = -1` the integer `a(n) = Im ∏_{k=0}^n (1 + k i)` of OEIS A105751 has
`v_p(a(n)) = v_p(F_n(x))`, and the excess of `x` at `n` is `v_p(F_n(x)) - v_p(P⁻)`.

* `aligned_root`: for `p ≥ 5`, `m ≥ 1`, `0 < c < p^m`, the polynomial `F_n` with `n = 2 p^m - 1` has
  exactly one root in the class `c + ((p-1)/2) p^m + p^(m+1) ℤ_[p]`.
* `generic_excess`: for `p ≥ 5` and any `φ : ℕ → ℕ`, the set of `x : ℤ_[p]` with
  `F_n(x) ≠ 0` and excess larger than `φ n` for infinitely many `n` is dense and a G-delta set.

The file is self-contained: it repeats the moving-root lemma (parts (i), (ii) and the distance of the
root) and the data of the aligned index, then proves the two theorems.
-/

-- audit: A105751.aligned_root A105751.generic_excess

namespace A105751

open Finset

section MovingRootPartOne

lemma helperA (p : ℕ) [Fact p.Prime] (y : ℤ_[p]) (M : ℕ)
    (h : ¬ (p : ℤ_[p]) ^ (M + 1) ∣ y) : y ∣ (p : ℤ_[p]) ^ M := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h (dvd_zero _)
  have hv : y.valuation ≤ M := by
    by_contra hlt
    rw [not_le] at hlt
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

end MovingRootPartOne

section MovingRootPartTwo

lemma padicInt_eq_of_coe_eq {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    (h : (a : ℚ_[p]) = (b : ℚ_[p])) : a = b := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← PadicInt.padic_norm_e_of_padicInt]
  have hsub : ((a - b : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) - (b : ℚ_[p]) := rfl
  rw [hsub, h, sub_self, norm_zero]

lemma padicInt_coe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℤ_[p]) :
    ((∑ i ∈ s, f i : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ s, (f i : ℚ_[p]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (f i : ℚ_[p]) + ((∑ x ∈ s, f x : ℤ_[p]) : ℚ_[p]) = (f i : ℚ_[p]) + ∑ x ∈ s, (f x : ℚ_[p])
    rw [ih]

lemma dvd_of_norm_le {p : ℕ} [Fact p.Prime] (a b : ℤ_[p]) (ha : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) :
    a ∣ b := by
  have ha' : (a : ℚ_[p]) ≠ 0 := fun h0 => ha (padicInt_eq_of_coe_eq (by simpa using h0))
  have hn : ‖(b : ℚ_[p]) / (a : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr ha')]
    simpa only [PadicInt.padic_norm_e_of_padicInt] using h
  refine ⟨⟨_, hn⟩, ?_⟩
  apply padicInt_eq_of_coe_eq
  show (b : ℚ_[p]) = (a : ℚ_[p]) * ((b : ℚ_[p]) / (a : ℚ_[p]))
  field_simp

lemma dvd_pow_of_not_dvd {p : ℕ} [Fact p.Prime] (M : ℕ) (y : ℤ_[p])
    (h : ¬ (p : ℤ_[p]) ^ (M + 1) ∣ y) : y ≠ 0 ∧ y ∣ (p : ℤ_[p]) ^ M := by
  have hy : y ≠ 0 := fun h0 => h (by rw [h0]; exact dvd_zero _)
  refine ⟨hy, dvd_of_norm_le _ _ hy ?_⟩
  have h1 : ¬ ‖y‖ ≤ (p : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; exact h
  rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at h1
  rw [PadicInt.norm_p_pow]
  have : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by push_cast; ring
  rw [this] at h1
  exact not_lt.mp h1

lemma pow_succ_dvd_iff {p : ℕ} [Fact p.Prime] (μ : ℕ) (s : ℤ_[p]) :
    (p : ℤ_[p]) ^ (μ + 1) ∣ s ↔ ‖s‖ < (p : ℝ) ^ (-(μ : ℤ)) := by
  have h : -(μ : ℤ) - 1 = -((μ + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one, h, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

lemma hensel_core {p : ℕ} [Fact p.Prime] (G : Polynomial ℤ_[p]) (μ : ℕ)
    (h0 : (p : ℤ_[p]) ^ (2 * μ + 1) ∣ G.eval 0)
    (h1 : ‖G.derivative.eval 0‖ = (p : ℝ) ^ (-(μ : ℤ))) :
    ∃! z : ℤ_[p], G.eval z = 0 ∧ (p : ℤ_[p]) ^ (μ + 1) ∣ z := by
  have e : ∀ (H : Polynomial ℤ_[p]) (y : ℤ_[p]), H.aeval y = H.eval y := fun H y => by simp
  have hn : ‖G.aeval (0 : ℤ_[p])‖ < ‖G.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    rw [e, e, h1]
    have h2 : ‖G.eval 0‖ ≤ (p : ℝ) ^ (-((2 * μ + 1 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; exact h0
    rw [PadicInt.norm_le_pow_iff_norm_lt_pow_add_one] at h2
    have h3 : ((p : ℝ) ^ (-(μ : ℤ))) ^ 2 = (p : ℝ) ^ (-((2 * μ + 1 : ℕ) : ℤ) + 1) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [h3]; exact h2
  obtain ⟨z, hz, hzs, -, huniq⟩ := hensels_lemma hn
  rw [e, h1, sub_zero] at hzs
  rw [e] at hz
  refine ⟨z, ⟨hz, (pow_succ_dvd_iff μ z).2 hzs⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  apply huniq y (by rw [e]; exact hy1)
  rw [e, h1, sub_zero]; exact (pow_succ_dvd_iff μ y).1 hy2

section PolyPart

open Polynomial

lemma prod_lin_eval0 {R ι : Type*} [CommRing R] (s : Finset ι) (u : ι → R) :
    (∏ i ∈ s, (1 + C (u i) * X)).eval 0 = 1 ∧
      (∏ i ∈ s, (1 + C (u i) * X)).derivative.eval 0 = ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    constructor
    · simp [ih.1]
    · simp [Polynomial.derivative_mul, ih.1, ih.2]

lemma G_data {p : ℕ} [Fact p.Prime] (n : ℕ) (a b : ℕ → ℤ_[p]) (u : ℤ_[p])
    (G : Polynomial ℤ_[p])
    (hG : G = (∏ k ∈ Icc 1 n, (1 + C (-a k) * X)) - C u * ∏ k ∈ Icc 1 n, (1 + C (b k) * X)) :
    G.eval 0 = 1 - u ∧
      G.derivative.eval 0 = -(∑ k ∈ Icc 1 n, a k) - u * ∑ k ∈ Icc 1 n, b k := by
  obtain ⟨h1, h2⟩ := prod_lin_eval0 (Icc 1 n) (fun k => -a k)
  obtain ⟨h3, h4⟩ := prod_lin_eval0 (Icc 1 n) b
  subst hG
  constructor
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [h1, h3]; ring
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [h2, h4, Finset.sum_neg_distrib]

lemma poly_exists_unique {p : ℕ} [Fact p.Prime] (n μ : ℕ) (a b : ℕ → ℤ_[p]) (u : ℤ_[p])
    (G : Polynomial ℤ_[p])
    (hG : G = (∏ k ∈ Icc 1 n, (1 + C (-a k) * X)) - C u * ∏ k ∈ Icc 1 n, (1 + C (b k) * X))
    (h1u : (p : ℤ_[p]) ^ (2 * μ + 1) ∣ 1 - u)
    (hsum : ‖∑ k ∈ Icc 1 n, (a k + b k)‖ = (p : ℝ) ^ (-(μ : ℤ))) :
    ∃! z : ℤ_[p], G.eval z = 0 ∧ (p : ℤ_[p]) ^ (μ + 1) ∣ z := by
  obtain ⟨e0, e1⟩ := G_data n a b u G hG
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply hensel_core
  · rw [e0]; exact h1u
  · rw [e1]
    have hrw : -(∑ k ∈ Icc 1 n, a k) - u * ∑ k ∈ Icc 1 n, b k =
        -(∑ k ∈ Icc 1 n, (a k + b k)) + (1 - u) * ∑ k ∈ Icc 1 n, b k := by
      rw [Finset.sum_add_distrib]; ring
    rw [hrw]
    have hu' : ‖1 - u‖ ≤ (p : ℝ) ^ (-((2 * μ + 1 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; exact h1u
    have hlt : ‖(1 - u) * ∑ k ∈ Icc 1 n, b k‖ < ‖-(∑ k ∈ Icc 1 n, (a k + b k))‖ := by
      rw [norm_neg, hsum, norm_mul]
      calc ‖1 - u‖ * ‖∑ k ∈ Icc 1 n, b k‖ ≤ ‖1 - u‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = ‖1 - u‖ := mul_one _
        _ ≤ (p : ℝ) ^ (-((2 * μ + 1 : ℕ) : ℤ)) := hu'
        _ < (p : ℝ) ^ (-(μ : ℤ)) := zpow_lt_zpow_right₀ hp (by push_cast; omega)
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_neg, hsum]

lemma moving_core {p : ℕ} [Fact p.Prime] (n M μ : ℕ) (x : ℤ_[p]) (a b : ℕ → ℤ_[p]) (u : ℤ_[p])
    (ha : ∀ k ∈ Icc 1 n, (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) - x) * a k)
    (hb : ∀ k ∈ Icc 1 n, (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) + x) * b k)
    (hPne : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) ≠ 0)
    (hPu : (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * u)
    (h1u : (p : ℤ_[p]) ^ (2 * μ + 1) ∣ 1 - u)
    (hsum : ‖∑ k ∈ Icc 1 n, (a k + b k)‖ = (p : ℝ) ^ (-(μ : ℤ))) :
    ∃! ξ : ℤ_[p],
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)) ∧
      (p : ℤ_[p]) ^ (M + μ + 1) ∣ ξ - x := by
  obtain ⟨G, hG⟩ : ∃ G : Polynomial ℤ_[p],
      G = (∏ k ∈ Icc 1 n, (1 + C (-a k) * X)) - C u * ∏ k ∈ Icc 1 n, (1 + C (b k) * X) :=
    ⟨_, rfl⟩
  have key : ∀ s : ℤ_[p],
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - (x + (p : ℤ_[p]) ^ M * s))) -
        (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + (x + (p : ℤ_[p]) ^ M * s))) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * G.eval s := by
    intro s
    have h1 : ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - (x + (p : ℤ_[p]) ^ M * s)) =
        (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * ∏ k ∈ Icc 1 n, (1 + (-a k) * s) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      linear_combination (-s) * ha k hk
    have h2 : ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + (x + (p : ℤ_[p]) ^ M * s)) =
        (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) * ∏ k ∈ Icc 1 n, (1 + b k * s) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      linear_combination s * hb k hk
    have h3 : G.eval s = (∏ k ∈ Icc 1 n, (1 + (-a k) * s)) -
        u * ∏ k ∈ Icc 1 n, (1 + b k * s) := by
      simp only [hG, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    rw [h1, h2, h3]
    linear_combination (-(∏ k ∈ Icc 1 n, (1 + b k * s))) * hPu
  obtain ⟨z, ⟨hz1, hz2⟩, huniq⟩ := poly_exists_unique n μ a b u G hG h1u hsum
  refine ⟨x + (p : ℤ_[p]) ^ M * z, ⟨?_, ?_⟩, ?_⟩
  · have := key z
    rw [hz1, mul_zero] at this
    exact sub_eq_zero.mp this
  · have h : x + (p : ℤ_[p]) ^ M * z - x = (p : ℤ_[p]) ^ M * z := by ring
    rw [h, show M + μ + 1 = M + (μ + 1) by ring, pow_add]
    exact mul_dvd_mul_left _ hz2
  · rintro ξ ⟨hξ1, t, ht⟩
    have hs : ξ = x + (p : ℤ_[p]) ^ M * ((p : ℤ_[p]) ^ (μ + 1) * t) := by
      rw [show M + μ + 1 = M + (μ + 1) by ring, pow_add] at ht
      linear_combination ht
    have hk := key ((p : ℤ_[p]) ^ (μ + 1) * t)
    rw [← hs, hξ1, sub_self] at hk
    have hG0 : G.eval ((p : ℤ_[p]) ^ (μ + 1) * t) = 0 :=
      (mul_eq_zero.mp hk.symm).resolve_left hPne
    have := huniq _ ⟨hG0, dvd_mul_right _ _⟩
    rw [hs, this]

end PolyPart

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
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hk : ∀ k ∈ Icc 1 n,
      ((k : ℤ_[p]) - x ≠ 0 ∧ (k : ℤ_[p]) - x ∣ (p : ℤ_[p]) ^ M) ∧
      ((k : ℤ_[p]) + x ≠ 0 ∧ (k : ℤ_[p]) + x ∣ (p : ℤ_[p]) ^ M) :=
    fun k hk => ⟨dvd_pow_of_not_dvd M _ (hM k hk).1, dvd_pow_of_not_dvd M _ (hM k hk).2⟩
  have hex : ∀ k : ℕ, ∃ a b : ℤ_[p], k ∈ Icc 1 n →
      (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) - x) * a ∧ (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) + x) * b := by
    intro k
    by_cases h : k ∈ Icc 1 n
    · obtain ⟨⟨_, a, ha⟩, ⟨_, b, hb⟩⟩ := hk k h
      exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose a b hab using hex
  have hPne : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk' => (hk k hk').1.1
  obtain ⟨u₀, hu₀⟩ := dvd_of_norm_le _ _ hPne htie.ge
  obtain ⟨g, hg⟩ := hexc
  have h1u : (p : ℤ_[p]) ^ (2 * μ + 1) ∣ 1 - (-1) ^ n * u₀ := by
    refine ⟨g, ?_⟩
    apply mul_left_cancel₀ hPne
    linear_combination hg + (-1) ^ n * hu₀
  have hPu : (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * ((-1) ^ n * u₀) := by
    linear_combination (-1) ^ n * hu₀
  have hsum : ‖∑ k ∈ Icc 1 n, (a k + b k)‖ = (p : ℝ) ^ (-(μ : ℤ)) := by
    have hq : ((∑ k ∈ Icc 1 n, (a k + b k) : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ M *
        ∑ k ∈ Icc 1 n, (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹) := by
      rw [padicInt_coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk' => ?_
      obtain ⟨h1, h2⟩ := hab k hk'
      have hq1 : (p : ℚ_[p]) ^ M = ((k : ℚ_[p]) - (x : ℚ_[p])) * (a k : ℚ_[p]) := by
        have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h1
        simpa using this
      have hq2 : (p : ℚ_[p]) ^ M = ((k : ℚ_[p]) + (x : ℚ_[p])) * (b k : ℚ_[p]) := by
        have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h2
        simpa using this
      have c1 : ((k : ℚ_[p]) - (x : ℚ_[p])) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hq1; exact pow_ne_zero M hp0 hq1
      have c2 : ((k : ℚ_[p]) + (x : ℚ_[p])) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hq2; exact pow_ne_zero M hp0 hq2
      have e1 : (a k : ℚ_[p]) = (p : ℚ_[p]) ^ M * ((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ c1).mpr (by rw [hq1]; ring)
      have e2 : (b k : ℚ_[p]) = (p : ℚ_[p]) ^ M * ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ c2).mpr (by rw [hq2]; ring)
      push_cast
      rw [e1, e2]; ring
    have hpM : ‖(p : ℚ_[p]) ^ M‖ = (p : ℝ) ^ (-(M : ℤ)) := by
      first
        | (rw [norm_pow, padicNormE.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg])
        | simp [norm_pow]
    have hp1 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← PadicInt.padic_norm_e_of_padicInt, hq, norm_mul, hμ, hpM, ← zpow_add₀ hp1]
    congr 1; ring
  exact moving_core n M μ x a b ((-1) ^ n * u₀) (fun k hk' => (hab k hk').1)
    (fun k hk' => (hab k hk').2) hPne hPu h1u hsum

section DistPart

open Polynomial

lemma poly_dist {p : ℕ} [Fact p.Prime] (n μ j : ℕ) (a b : ℕ → ℤ_[p]) (u : ℤ_[p])
    (G : Polynomial ℤ_[p])
    (hG : G = (∏ k ∈ Icc 1 n, (1 + C (-a k) * X)) - C u * ∏ k ∈ Icc 1 n, (1 + C (b k) * X))
    (h1u : (p : ℤ_[p]) ^ (2 * μ + 1 + j) ∣ 1 - u)
    (hsum : ‖∑ k ∈ Icc 1 n, (a k + b k)‖ = (p : ℝ) ^ (-(μ : ℤ)))
    (z : ℤ_[p]) (hz : G.eval z = 0) (hz2 : (p : ℤ_[p]) ^ (μ + 1) ∣ z) :
    (p : ℤ_[p]) ^ (μ + 1 + j) ∣ z := by
  obtain ⟨e0, e1⟩ := G_data n a b u G hG
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(μ : ℤ)) := zpow_pos (by linarith) _
  have hu' : ‖1 - u‖ ≤ (p : ℝ) ^ (-((2 * μ + 1 + j : ℕ) : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; exact h1u
  have hD : ‖G.derivative.eval 0‖ = (p : ℝ) ^ (-(μ : ℤ)) := by
    rw [e1]
    have hrw : -(∑ k ∈ Icc 1 n, a k) - u * ∑ k ∈ Icc 1 n, b k =
        -(∑ k ∈ Icc 1 n, (a k + b k)) + (1 - u) * ∑ k ∈ Icc 1 n, b k := by
      rw [Finset.sum_add_distrib]; ring
    rw [hrw]
    have hlt : ‖(1 - u) * ∑ k ∈ Icc 1 n, b k‖ < ‖-(∑ k ∈ Icc 1 n, (a k + b k))‖ := by
      rw [norm_neg, hsum, norm_mul]
      calc ‖1 - u‖ * ‖∑ k ∈ Icc 1 n, b k‖ ≤ ‖1 - u‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ = ‖1 - u‖ := mul_one _
        _ ≤ (p : ℝ) ^ (-((2 * μ + 1 + j : ℕ) : ℤ)) := hu'
        _ < (p : ℝ) ^ (-(μ : ℤ)) := zpow_lt_zpow_right₀ hp (by push_cast; omega)
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_neg, hsum]
  have hzn : ‖z‖ < (p : ℝ) ^ (-(μ : ℤ)) := (pow_succ_dvd_iff μ z).1 hz2
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion G 0 z
  have hcz : ‖c * z‖ < ‖G.derivative.eval 0‖ := by
    rw [hD, norm_mul]
    calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖z‖ := one_mul _
      _ < _ := hzn
  have hsn : ‖G.derivative.eval 0 + c * z‖ = (p : ℝ) ^ (-(μ : ℤ)) := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hcz), max_eq_left hcz.le, hD]
  have heq : 1 - u = -((G.derivative.eval 0 + c * z) * z) := by
    have h := hc
    rw [zero_add, hz, e0] at h
    linear_combination (-1 : ℤ_[p]) * h
  have hnorm : ‖1 - u‖ = (p : ℝ) ^ (-(μ : ℤ)) * ‖z‖ := by
    rw [heq, norm_neg, norm_mul, hsn]
  have h1 : (p : ℝ) ^ (-(μ : ℤ)) * ‖z‖ ≤
      (p : ℝ) ^ (-(μ : ℤ)) * (p : ℝ) ^ (-((μ + 1 + j : ℕ) : ℤ)) := by
    rw [← hnorm]
    refine hu'.trans (le_of_eq ?_)
    rw [← zpow_add₀ hp0]; congr 1; push_cast; ring
  have hfin := le_of_mul_le_mul_left h1 hpos
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hfin
  exact hfin

lemma moving_key {p : ℕ} [Fact p.Prime] (n M : ℕ) (x : ℤ_[p]) (a b : ℕ → ℤ_[p]) (u : ℤ_[p])
    (G : Polynomial ℤ_[p])
    (hG : G = (∏ k ∈ Icc 1 n, (1 + C (-a k) * X)) - C u * ∏ k ∈ Icc 1 n, (1 + C (b k) * X))
    (ha : ∀ k ∈ Icc 1 n, (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) - x) * a k)
    (hb : ∀ k ∈ Icc 1 n, (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) + x) * b k)
    (hPu : (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * u) (s : ℤ_[p]) :
    (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - (x + (p : ℤ_[p]) ^ M * s))) -
        (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + (x + (p : ℤ_[p]) ^ M * s))) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * G.eval s := by
  have h1 : ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - (x + (p : ℤ_[p]) ^ M * s)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * ∏ k ∈ Icc 1 n, (1 + (-a k) * s) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    linear_combination (-s) * ha k hk
  have h2 : ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + (x + (p : ℤ_[p]) ^ M * s)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) * ∏ k ∈ Icc 1 n, (1 + b k * s) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    linear_combination s * hb k hk
  have h3 : G.eval s = (∏ k ∈ Icc 1 n, (1 + (-a k) * s)) -
      u * ∏ k ∈ Icc 1 n, (1 + b k * s) := by
    simp only [hG, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  rw [h1, h2, h3]
  linear_combination (-(∏ k ∈ Icc 1 n, (1 + b k * s))) * hPu

end DistPart

theorem moving_root_dist (p : ℕ) [Fact p.Prime] (n M μ j : ℕ) (x ξ : ℤ_[p])
    (hM : ∀ k ∈ Icc 1 n, ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) - x ∧
      ¬ (p : ℤ_[p]) ^ (M + 1) ∣ (k : ℤ_[p]) + x)
    (htie : ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖ = ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)‖)
    (hμ : ‖∑ k ∈ Icc 1 n, (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ =
      (p : ℝ) ^ ((M : ℤ) - (μ : ℤ)))
    (hexc : ((p : ℤ_[p]) ^ (2 * μ + 1 + j) * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))))
    (hroot : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - ξ)) = (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + ξ)))
    (hclose : (p : ℤ_[p]) ^ (M + μ + 1) ∣ ξ - x) :
    (p : ℤ_[p]) ^ (M + μ + 1 + j) ∣ ξ - x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hk : ∀ k ∈ Icc 1 n,
      ((k : ℤ_[p]) - x ≠ 0 ∧ (k : ℤ_[p]) - x ∣ (p : ℤ_[p]) ^ M) ∧
      ((k : ℤ_[p]) + x ≠ 0 ∧ (k : ℤ_[p]) + x ∣ (p : ℤ_[p]) ^ M) :=
    fun k hk => ⟨dvd_pow_of_not_dvd M _ (hM k hk).1, dvd_pow_of_not_dvd M _ (hM k hk).2⟩
  have hex : ∀ k : ℕ, ∃ a b : ℤ_[p], k ∈ Icc 1 n →
      (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) - x) * a ∧ (p : ℤ_[p]) ^ M = ((k : ℤ_[p]) + x) * b := by
    intro k
    by_cases h : k ∈ Icc 1 n
    · obtain ⟨⟨_, a, ha⟩, ⟨_, b, hb⟩⟩ := hk k h
      exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose a b hab using hex
  have hPne : (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk' => (hk k hk').1.1
  obtain ⟨u₀, hu₀⟩ := dvd_of_norm_le _ _ hPne htie.ge
  obtain ⟨g, hg⟩ := hexc
  have h1u : (p : ℤ_[p]) ^ (2 * μ + 1 + j) ∣ 1 - (-1) ^ n * u₀ := by
    refine ⟨g, ?_⟩
    apply mul_left_cancel₀ hPne
    linear_combination hg + (-1) ^ n * hu₀
  have hPu : (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) =
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) * ((-1) ^ n * u₀) := by
    linear_combination (-1) ^ n * hu₀
  have hsum : ‖∑ k ∈ Icc 1 n, (a k + b k)‖ = (p : ℝ) ^ (-(μ : ℤ)) := by
    have hq : ((∑ k ∈ Icc 1 n, (a k + b k) : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ M *
        ∑ k ∈ Icc 1 n, (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹) := by
      rw [padicInt_coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk' => ?_
      obtain ⟨h1, h2⟩ := hab k hk'
      have hq1 : (p : ℚ_[p]) ^ M = ((k : ℚ_[p]) - (x : ℚ_[p])) * (a k : ℚ_[p]) := by
        have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h1
        simpa using this
      have hq2 : (p : ℚ_[p]) ^ M = ((k : ℚ_[p]) + (x : ℚ_[p])) * (b k : ℚ_[p]) := by
        have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h2
        simpa using this
      have c1 : ((k : ℚ_[p]) - (x : ℚ_[p])) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hq1; exact pow_ne_zero M hp0 hq1
      have c2 : ((k : ℚ_[p]) + (x : ℚ_[p])) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hq2; exact pow_ne_zero M hp0 hq2
      have e1 : (a k : ℚ_[p]) = (p : ℚ_[p]) ^ M * ((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ c1).mpr (by rw [hq1]; ring)
      have e2 : (b k : ℚ_[p]) = (p : ℚ_[p]) ^ M * ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ c2).mpr (by rw [hq2]; ring)
      push_cast
      rw [e1, e2]; ring
    have hpM : ‖(p : ℚ_[p]) ^ M‖ = (p : ℝ) ^ (-(M : ℤ)) := by
      first
        | (rw [norm_pow, padicNormE.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg])
        | simp [norm_pow]
    have hp1 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← PadicInt.padic_norm_e_of_padicInt, hq, norm_mul, hμ, hpM, ← zpow_add₀ hp1]
    congr 1; ring
  obtain ⟨G, hG⟩ : ∃ G : Polynomial ℤ_[p],
      G = (∏ k ∈ Icc 1 n, (1 + Polynomial.C (-a k) * Polynomial.X)) -
        Polynomial.C ((-1) ^ n * u₀) *
          ∏ k ∈ Icc 1 n, (1 + Polynomial.C (b k) * Polynomial.X) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hclose
  have hs : ξ = x + (p : ℤ_[p]) ^ M * ((p : ℤ_[p]) ^ (μ + 1) * w) := by
    rw [show M + μ + 1 = M + (μ + 1) by ring, pow_add] at hw
    linear_combination hw
  have hk := moving_key n M x a b ((-1) ^ n * u₀) G hG (fun k hk' => (hab k hk').1)
    (fun k hk' => (hab k hk').2) hPu ((p : ℤ_[p]) ^ (μ + 1) * w)
  rw [← hs, hroot, sub_self] at hk
  have hG0 : G.eval ((p : ℤ_[p]) ^ (μ + 1) * w) = 0 :=
    (mul_eq_zero.mp hk.symm).resolve_left hPne
  have hd := poly_dist n μ j a b ((-1) ^ n * u₀) G hG h1u hsum _ hG0 (dvd_mul_right _ _)
  have hxx : ξ - x = (p : ℤ_[p]) ^ M * ((p : ℤ_[p]) ^ (μ + 1) * w) := by rw [hs]; ring
  rw [hxx, show M + μ + 1 + j = M + (μ + 1 + j) by ring, pow_add]
  exact mul_dvd_mul_left _ hd

end MovingRootPartTwo

section AlignedIndex

section helpers

variable {p : ℕ} [Fact p.Prime]

lemma pnat_ne_zero : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

/-- If `p^(e+1)` does not divide `y` then `y` divides `p^e`. -/
lemma dvd_pow_of_not_dvd_al {y : ℤ_[p]} {e : ℕ} (h : ¬ (p : ℤ_[p]) ^ (e + 1) ∣ y) :
    y ∣ (p : ℤ_[p]) ^ e := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h (dvd_zero _)
  obtain ⟨v, u, hu⟩ : ∃ (v : ℕ) (u : ℤ_[p]ˣ), y = (u : ℤ_[p]) * (p : ℤ_[p]) ^ v :=
    ⟨y.valuation, PadicInt.unitCoeff hy, PadicInt.unitCoeff_spec hy⟩
  have hv : v ≤ e := by
    by_contra hlt
    push_neg at hlt
    apply h
    rw [hu]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ hlt) _
  refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (e - v), ?_⟩
  have h1 : (p : ℤ_[p]) ^ e = (p : ℤ_[p]) ^ (e - v) * (p : ℤ_[p]) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have h2 : (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Units.mul_inv u
  rw [h1, hu]
  linear_combination (-((p : ℤ_[p]) ^ (e - v) * (p : ℤ_[p]) ^ v)) * h2

lemma int_not_dvd_of_lt (M j : ℤ) (hj0 : j ≠ 0) (h1 : -M < j) (h2 : j < M) : ¬ M ∣ j := by
  intro h
  rcases lt_or_gt_of_ne hj0 with hneg | hpos
  · have := Int.le_of_dvd (by omega) ((dvd_neg).2 h)
    omega
  · have := Int.le_of_dvd hpos h
    omega

lemma nat_not_dvd (q P D c k : ℕ) (hD : 2 * q ≤ D) (hP : D + 3 * q ≤ P) (hc : c < q)
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2 * q) :
    ¬ (P : ℤ) ∣ (k : ℤ) - ((c : ℤ) + D) ∧ ¬ (P : ℤ) ∣ (k : ℤ) + ((c : ℤ) + D) := by
  constructor
  · exact int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)
  · exact int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)

lemma part_one (m c k d : ℕ) (hd3 : 2 ≤ d) (hd4 : d + 3 ≤ p) (hc : c < p ^ m)
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2 * p ^ m) (x t : ℤ_[p])
    (hx : x = (c : ℤ_[p]) + (d : ℤ_[p]) * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * t) :
    ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) - x ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ (k : ℤ_[p]) + x := by
  have hD : 2 * p ^ m ≤ d * p ^ m := Nat.mul_le_mul_right _ hd3
  have hP : d * p ^ m + 3 * p ^ m ≤ p ^ (m + 1) := by
    have h1 : (d + 3) * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hd4
    calc d * p ^ m + 3 * p ^ m = (d + 3) * p ^ m := by ring
      _ ≤ p * p ^ m := h1
      _ = p ^ (m + 1) := by ring
  obtain ⟨h1, h2⟩ := nat_not_dvd (p ^ m) (p ^ (m + 1)) (d * p ^ m) c k hD hP hc hk1 hk
  constructor
  · intro h
    apply h1
    have h3 : (p : ℤ_[p]) ^ (m + 1) ∣
        ((((k : ℤ) - ((c : ℤ) + ((d * p ^ m : ℕ) : ℤ)) : ℤ)) : ℤ_[p]) := by
      have : ((((k : ℤ) - ((c : ℤ) + ((d * p ^ m : ℕ) : ℤ)) : ℤ)) : ℤ_[p]) =
          ((k : ℤ_[p]) - x) + (p : ℤ_[p]) ^ (m + 1) * t := by
        rw [hx]; push_cast; ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    have h4 := (PadicInt.pow_p_dvd_int_iff (m + 1) _).1 h3
    exact_mod_cast h4
  · intro h
    apply h2
    have h3 : (p : ℤ_[p]) ^ (m + 1) ∣
        ((((k : ℤ) + ((c : ℤ) + ((d * p ^ m : ℕ) : ℤ)) : ℤ)) : ℤ_[p]) := by
      have : ((((k : ℤ) + ((c : ℤ) + ((d * p ^ m : ℕ) : ℤ)) : ℤ)) : ℤ_[p]) =
          ((k : ℤ_[p]) + x) - (p : ℤ_[p]) ^ (m + 1) * t := by
        rw [hx]; push_cast; ring
      rw [this]
      exact dvd_sub h (dvd_mul_right _ _)
    have h4 := (PadicInt.pow_p_dvd_int_iff (m + 1) _).1 h3
    exact_mod_cast h4

lemma dvd_cases (q z : ℤ) (hq : 0 < q) (h1 : -q < z) (h2 : z < 2 * q) (hd : q ∣ z) :
    z = 0 ∨ z = q := by
  obtain ⟨r, rfl⟩ := hd
  have h3 : -1 < r := by
    by_contra h
    push_neg at h
    nlinarith
  have h4 : r < 2 := by
    by_contra h
    push_neg at h
    nlinarith
  have h5 : r = 0 ∨ r = 1 := by omega
  rcases h5 with rfl | rfl <;> omega

lemma minus_cases (q c k : ℕ) (hc : c < q) (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2 * q)
    (h : (q : ℤ) ∣ (k : ℤ) - c) : k = c ∨ k = c + q := by
  have := dvd_cases (q : ℤ) ((k : ℤ) - c) (by omega) (by omega) (by omega) h
  omega

lemma plus_cases (q c k : ℕ) (hc : c < q) (hk1 : 1 ≤ k) (hk : k + 1 ≤ 2 * q)
    (h : (q : ℤ) ∣ (k : ℤ) + c) : k + c = q ∨ k + c = 2 * q := by
  have h' : (q : ℤ) ∣ (k : ℤ) + c - q := dvd_sub h (dvd_refl _)
  have := dvd_cases (q : ℤ) ((k : ℤ) + c - q) (by omega) (by omega) (by omega) h'
  omega

lemma pm_dvd_plus (m c k q : ℕ) (hq : q = p ^ m) (x ρ : ℤ_[p])
    (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ)
    (h : (p : ℤ_[p]) ^ m ∣ (k : ℤ_[p]) + x) : (q : ℤ) ∣ (k : ℤ) + c := by
  subst hq
  have h1 : (p : ℤ_[p]) ^ m ∣ (((k : ℤ) + c : ℤ) : ℤ_[p]) := by
    have : (((k : ℤ) + c : ℤ) : ℤ_[p]) = ((k : ℤ_[p]) + x) - (p : ℤ_[p]) ^ m * ρ := by
      rw [hx]; push_cast; ring
    rw [this]
    exact dvd_sub h (dvd_mul_right _ _)
  have h2 := (PadicInt.pow_p_dvd_int_iff m _).1 h1
  exact_mod_cast h2

lemma pm_dvd_minus (m c k q : ℕ) (hq : q = p ^ m) (x ρ : ℤ_[p])
    (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ)
    (h : (p : ℤ_[p]) ^ m ∣ (k : ℤ_[p]) - x) : (q : ℤ) ∣ (k : ℤ) - c := by
  subst hq
  have h1 : (p : ℤ_[p]) ^ m ∣ (((k : ℤ) - c : ℤ) : ℤ_[p]) := by
    have : (((k : ℤ) - c : ℤ) : ℤ_[p]) = ((k : ℤ_[p]) - x) + (p : ℤ_[p]) ^ m * ρ := by
      rw [hx]; push_cast; ring
    rw [this]
    exact dvd_add h (dvd_mul_right _ _)
  have h2 := (PadicInt.pow_p_dvd_int_iff m _).1 h1
  exact_mod_cast h2

lemma not_dvd_plus (m c k q : ℕ) (hq : q = p ^ m) (hc : c < q) (hk1 : 1 ≤ k)
    (hk : k + 1 ≤ 2 * q) (hk3 : k + c ≠ q) (hk4 : k + c ≠ 2 * q) (x ρ : ℤ_[p])
    (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ) :
    ¬ (p : ℤ_[p]) ^ m ∣ (k : ℤ_[p]) + x := by
  intro h
  rcases plus_cases q c k hc hk1 hk (pm_dvd_plus m c k q hq x ρ hx h) with h5 | h5
  · exact hk3 h5
  · exact hk4 h5

lemma not_dvd_minus (m c k q : ℕ) (hq : q = p ^ m) (hc : c < q) (hk1 : 1 ≤ k)
    (hk : k + 1 ≤ 2 * q) (hk3 : k ≠ c) (hk4 : k ≠ c + q) (x ρ : ℤ_[p])
    (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ) :
    ¬ (p : ℤ_[p]) ^ m ∣ (k : ℤ_[p]) - x := by
  intro h
  rcases minus_cases q c k hc hk1 hk (pm_dvd_minus m c k q hq x ρ hx h) with h5 | h5
  · exact hk3 h5
  · exact hk4 h5

lemma norm_aux (j : ℤ) (hj : ¬ (p : ℤ) ∣ j) (t : ℤ_[p]) :
    ‖(j : ℤ_[p]) + (p : ℤ_[p]) * t‖ = 1 := by
  have h1 : ‖(j : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 (fun h => hj ((PadicInt.norm_int_lt_one_iff_dvd j).1 h)))
  have h2 : ‖(p : ℤ_[p]) * t‖ < 1 := by
    rw [mul_comm]
    exact PadicInt.norm_lt_one_mul ((PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _))
  have h3 : ‖(j : ℤ_[p])‖ ≠ ‖(p : ℤ_[p]) * t‖ := by
    rw [h1]; exact h2.ne'
  rw [PadicInt.norm_add_eq_max_of_ne h3, h1]
  exact max_eq_left h2.le

lemma rho_facts (d : ℕ) (hd2 : 2 * d + 1 = p) (hd3 : 2 ≤ d) (hd4 : d + 3 ≤ p) (t ρ : ℤ_[p])
    (hρ : ρ = (d : ℤ_[p]) + (p : ℤ_[p]) * t) :
    ‖ρ‖ = 1 ∧ ‖(1 : ℤ_[p]) - ρ‖ = 1 ∧ ‖(1 : ℤ_[p]) + ρ‖ = 1 ∧ ‖(2 : ℤ_[p]) + ρ‖ = 1 ∧
      ‖4 * ρ ^ 2 + 4 * ρ - 2‖ = 1 ∧ ∃ s : ℤ_[p], 4 * ρ + 2 = (p : ℤ_[p]) * s := by
  have hdz : (2 : ℤ_[p]) * d + 1 = p := by exact_mod_cast hd2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := norm_aux (p := p) (d : ℤ)
      (int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)) t
    rw [hρ]
    exact_mod_cast this
  · have := norm_aux (p := p) (1 - (d : ℤ))
      (int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)) (-t)
    have e : (1 : ℤ_[p]) - ρ = ((1 - (d : ℤ) : ℤ) : ℤ_[p]) + (p : ℤ_[p]) * (-t) := by
      rw [hρ]; push_cast; ring
    rw [e]
    exact this
  · have := norm_aux (p := p) ((d : ℤ) + 1)
      (int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)) t
    have e : (1 : ℤ_[p]) + ρ = (((d : ℤ) + 1 : ℤ) : ℤ_[p]) + (p : ℤ_[p]) * t := by
      rw [hρ]; push_cast; ring
    rw [e]
    exact this
  · have := norm_aux (p := p) ((d : ℤ) + 2)
      (int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega)) t
    have e : (2 : ℤ_[p]) + ρ = (((d : ℤ) + 2 : ℤ) : ℤ_[p]) + (p : ℤ_[p]) * t := by
      rw [hρ]; push_cast; ring
    rw [e]
    exact this
  · have := norm_aux (p := p) (-3)
      (int_not_dvd_of_lt _ _ (by omega) (by omega) (by omega))
      ((p : ℤ_[p]) * (1 + 2 * t) ^ 2)
    have e : 4 * ρ ^ 2 + 4 * ρ - 2 =
        ((-3 : ℤ) : ℤ_[p]) + (p : ℤ_[p]) * ((p : ℤ_[p]) * (1 + 2 * t) ^ 2) := by
      rw [hρ]; push_cast
      linear_combination (2 * (d : ℤ_[p]) + 1 + (p : ℤ_[p]) + 4 * (p : ℤ_[p]) * t) * hdz
    rw [e]
    exact this
  · refine ⟨2 + 4 * t, ?_⟩
    rw [hρ]
    linear_combination 2 * hdz

lemma pair_alg (Q ρ : ℤ_[p]) (hu1 : ‖(1 : ℤ_[p]) + ρ‖ = 1) (hu2 : ‖(2 : ℤ_[p]) + ρ‖ = 1)
    (hs : ∃ s : ℤ_[p], 4 * ρ + 2 = (p : ℤ_[p]) * s) :
    ∃ T : ℤ_[p], (Q * (ρ - 1)) * (Q * ρ) =
      (Q * (1 + ρ)) * (Q * (2 + ρ)) * (1 + (p : ℤ_[p]) * T) := by
  obtain ⟨s, hs⟩ := hs
  have hU : ‖((1 : ℤ_[p]) + ρ) * (2 + ρ)‖ = 1 := by rw [norm_mul, hu1, hu2, one_mul]
  obtain ⟨u, hu'⟩ : ∃ u : ℤ_[p], ((1 : ℤ_[p]) + ρ) * (2 + ρ) * u = 1 :=
    (PadicInt.isUnit_iff.2 hU).exists_right_inv
  refine ⟨-s * u, ?_⟩
  linear_combination (-Q ^ 2) * hs + (Q ^ 2 * (p : ℤ_[p]) * s) * hu'

lemma term_prod_aux (m' q : ℕ) (hq : q = p ^ (m' + 1)) (a : ℤ_[p])
    (h : ¬ (p : ℤ_[p]) ^ (m' + 1) ∣ a) :
    ∃ T : ℤ_[p], a - 2 * (q : ℤ_[p]) = a * (1 + (p : ℤ_[p]) * T) := by
  subst hq
  obtain ⟨w, hw⟩ := dvd_pow_of_not_dvd_al h
  refine ⟨-2 * w, ?_⟩
  push_cast
  linear_combination (-2 * (p : ℤ_[p])) * hw

lemma term_sum_aux (m' q : ℕ) (hq : q = p ^ (m' + 1)) (a : ℤ_[p])
    (h : ¬ (p : ℤ_[p]) ^ (m' + 1) ∣ a) :
    ∃ z : ℤ_[p], (q : ℚ_[p]) * (a : ℚ_[p])⁻¹ = (p : ℚ_[p]) * (z : ℚ_[p]) := by
  subst hq
  obtain ⟨w, hw⟩ := dvd_pow_of_not_dvd_al h
  refine ⟨w, ?_⟩
  have hne : (a : ℚ_[p]) ≠ 0 := by
    intro h0
    have h00 : a = 0 := PadicInt.ext (h0.trans PadicInt.coe_zero.symm)
    rw [h00, zero_mul] at hw
    exact pow_ne_zero m' (pnat_ne_zero (p := p)) hw
  have hwQ : (p : ℚ_[p]) ^ m' = (a : ℚ_[p]) * (w : ℚ_[p]) := by
    have h2 : (((p : ℤ_[p]) ^ m' : ℤ_[p]) : ℚ_[p]) = ((a * w : ℤ_[p]) : ℚ_[p]) := by rw [hw]
    rw [PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast] at h2
    exact h2
  rw [Nat.cast_pow, pow_succ, hwQ]
  calc (a : ℚ_[p]) * (w : ℚ_[p]) * (p : ℚ_[p]) * (a : ℚ_[p])⁻¹
      = ((a : ℚ_[p]) * (a : ℚ_[p])⁻¹) * ((w : ℚ_[p]) * (p : ℚ_[p])) := by ring
    _ = (p : ℚ_[p]) * (w : ℚ_[p]) := by rw [mul_inv_cancel₀ hne, one_mul, mul_comm]

lemma prod_aux {ι : Type*} (s : Finset ι) (f g : ι → ℤ_[p])
    (h : ∀ i ∈ s, ∃ T : ℤ_[p], g i = f i * (1 + (p : ℤ_[p]) * T)) :
    ∃ T : ℤ_[p], ∏ i ∈ s, g i = (∏ i ∈ s, f i) * (1 + (p : ℤ_[p]) * T) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T1, h1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨T2, h2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨T1 + T2 + (p : ℤ_[p]) * T1 * T2, ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, h1, h2]
    ring

lemma prod_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ_[p]) (a b : ι)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h2 : ∃ T : ℤ_[p], g a * g b = f a * f b * (1 + (p : ℤ_[p]) * T))
    (h : ∀ i ∈ (s.erase a).erase b, ∃ T : ℤ_[p], g i = f i * (1 + (p : ℤ_[p]) * T)) :
    ∃ T : ℤ_[p], ∏ i ∈ s, g i = (∏ i ∈ s, f i) * (1 + (p : ℤ_[p]) * T) := by
  obtain ⟨T0, h0⟩ := h2
  obtain ⟨T1, h1⟩ := prod_aux ((s.erase a).erase b) f g h
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  refine ⟨T0 + T1 + (p : ℤ_[p]) * T0 * T1, ?_⟩
  rw [← Finset.mul_prod_erase s g ha, ← Finset.mul_prod_erase (s.erase a) g hb',
    ← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase (s.erase a) f hb', h1]
  linear_combination ((∏ i ∈ (s.erase a).erase b, f i) * (1 + (p : ℤ_[p]) * T1)) * h0

lemma prod_reflect {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∏ k ∈ Icc 1 (N - 1), f (N - k) = ∏ k ∈ Icc 1 (N - 1), f k := by
  refine Finset.prod_nbij' (fun k => N - k) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have ha' := Finset.mem_Icc.1 ha
    show N - a ∈ Icc 1 (N - 1)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro a ha
    have ha' := Finset.mem_Icc.1 ha
    show N - a ∈ Icc 1 (N - 1)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro a ha
    have ha' := Finset.mem_Icc.1 ha
    show N - (N - a) = a
    omega
  · intro a ha
    have ha' := Finset.mem_Icc.1 ha
    show N - (N - a) = a
    omega
  · intro a _
    rfl

lemma part_prod (m c q : ℕ) (hq : q = p ^ m) (hm : 1 ≤ m) (hc0 : 0 < c) (hc : c < q)
    (x ρ : ℤ_[p]) (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ)
    (hu1 : ‖(1 : ℤ_[p]) + ρ‖ = 1) (hu2 : ‖(2 : ℤ_[p]) + ρ‖ = 1)
    (hs : ∃ s : ℤ_[p], 4 * ρ + 2 = (p : ℤ_[p]) * s) :
    ∃ T : ℤ_[p], ∏ k ∈ Icc 1 (2 * q - 1), ((k : ℤ_[p]) - x) =
      (-1 : ℤ_[p]) ^ (2 * q - 1) * (∏ k ∈ Icc 1 (2 * q - 1), ((k : ℤ_[p]) + x)) *
        (1 + (p : ℤ_[p]) * T) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hrefl : ∏ k ∈ Icc 1 (2 * q - 1), ((k : ℤ_[p]) - x) =
      ∏ k ∈ Icc 1 (2 * q - 1), ((-1 : ℤ_[p]) * (((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p]))) := by
    have h0 := prod_reflect (2 * q) (fun k : ℕ => (k : ℤ_[p]) - x)
    refine Eq.trans h0.symm ?_
    apply Finset.prod_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have hcast : ((2 * q - k : ℕ) : ℤ_[p]) = 2 * (q : ℤ_[p]) - k := by
      rw [Nat.cast_sub (show k ≤ 2 * q by omega)]
      all_goals first | (push_cast; ring) | push_cast | simp
    show ((2 * q - k : ℕ) : ℤ_[p]) - x = (-1 : ℤ_[p]) * (((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p]))
    rw [hcast]
    ring
  have hcard : (Icc 1 (2 * q - 1)).card = 2 * q - 1 := by
    rw [Nat.card_Icc]; omega
  have hprod : ∏ k ∈ Icc 1 (2 * q - 1),
      ((-1 : ℤ_[p]) * (((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p]))) =
      (-1 : ℤ_[p]) ^ (2 * q - 1) *
        ∏ k ∈ Icc 1 (2 * q - 1), (((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p])) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hk1m : q - c ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hk2m : 2 * q - c ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hne : q - c ≠ 2 * q - c := by omega
  have e1 : ((q - c : ℕ) : ℤ_[p]) + c = q := by
    have : q - c + c = q := by omega
    exact_mod_cast this
  have e2 : ((2 * q - c : ℕ) : ℤ_[p]) + c = 2 * q := by
    have : 2 * q - c + c = 2 * q := by omega
    exact_mod_cast this
  have hb1 : ((q - c : ℕ) : ℤ_[p]) + x - 2 * (q : ℤ_[p]) = (q : ℤ_[p]) * (ρ - 1) := by
    rw [hx]; linear_combination e1
  have hb2 : ((2 * q - c : ℕ) : ℤ_[p]) + x - 2 * (q : ℤ_[p]) = (q : ℤ_[p]) * ρ := by
    rw [hx]; linear_combination e2
  have ha1 : ((q - c : ℕ) : ℤ_[p]) + x = (q : ℤ_[p]) * (1 + ρ) := by
    rw [hx]; linear_combination e1
  have ha2 : ((2 * q - c : ℕ) : ℤ_[p]) + x = (q : ℤ_[p]) * (2 + ρ) := by
    rw [hx]; linear_combination e2
  have h2 : ∃ T : ℤ_[p],
      (((q - c : ℕ) : ℤ_[p]) + x - 2 * (q : ℤ_[p])) *
        (((2 * q - c : ℕ) : ℤ_[p]) + x - 2 * (q : ℤ_[p])) =
      (((q - c : ℕ) : ℤ_[p]) + x) * (((2 * q - c : ℕ) : ℤ_[p]) + x) *
        (1 + (p : ℤ_[p]) * T) := by
    obtain ⟨T0, hT0⟩ := pair_alg (q : ℤ_[p]) ρ hu1 hu2 hs
    refine ⟨T0, ?_⟩
    rw [hb1, hb2, ha1, ha2]
    exact hT0
  have hrest : ∀ i ∈ ((Icc 1 (2 * q - 1)).erase (q - c)).erase (2 * q - c), ∃ T : ℤ_[p],
      ((i : ℤ_[p]) + x) - 2 * (q : ℤ_[p]) = ((i : ℤ_[p]) + x) * (1 + (p : ℤ_[p]) * T) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi3, hi4⟩ := Finset.mem_erase.1 hi2
    have hi5 := Finset.mem_Icc.1 hi4
    exact term_prod_aux m' q hq _
      (not_dvd_plus (m' + 1) c i q hq hc hi5.1 (by omega) (by omega) (by omega) x ρ hx)
  obtain ⟨T, hT⟩ := prod_two (Icc 1 (2 * q - 1)) (fun k : ℕ => (k : ℤ_[p]) + x)
    (fun k : ℕ => ((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p])) (q - c) (2 * q - c) hk1m hk2m hne
    h2 hrest
  refine ⟨T, ?_⟩
  have hT' : ∏ k ∈ Icc 1 (2 * q - 1), (((k : ℤ_[p]) + x) - 2 * (q : ℤ_[p])) =
      (∏ k ∈ Icc 1 (2 * q - 1), ((k : ℤ_[p]) + x)) * (1 + (p : ℤ_[p]) * T) := hT
  rw [hrefl, hprod, hT']
  ring

lemma conclude23 (Pm Pp ε T : ℤ_[p]) (hε : ‖ε‖ = 1)
    (h : Pm = ε * Pp * (1 + (p : ℤ_[p]) * T)) :
    ‖Pm‖ = ‖Pp‖ ∧ (p : ℤ_[p]) * Pm ∣ Pm - ε * Pp := by
  have hnd : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have h1 := Int.le_of_dvd one_pos hd
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have h1 : ‖(1 : ℤ_[p]) + (p : ℤ_[p]) * T‖ = 1 := by
    have := norm_aux (p := p) 1 hnd T
    rwa [Int.cast_one] at this
  constructor
  · rw [h, norm_mul, norm_mul, hε, h1, one_mul, mul_one]
  · obtain ⟨u, hu'⟩ : ∃ u : ℤ_[p], ((1 : ℤ_[p]) + (p : ℤ_[p]) * T) * u = 1 :=
      (PadicInt.isUnit_iff.2 h1).exists_right_inv
    refine ⟨u * T, ?_⟩
    linear_combination (1 - (p : ℤ_[p]) * u * T) * h - (ε * Pp * (p : ℤ_[p]) * T) * hu'

lemma sum_exists {ι : Type*} (s : Finset ι) (τ : ι → ℚ_[p])
    (h : ∀ i ∈ s, ∃ z : ℤ_[p], τ i = (p : ℚ_[p]) * (z : ℚ_[p])) :
    ∃ z : ℤ_[p], ∑ i ∈ s, τ i = (p : ℚ_[p]) * (z : ℚ_[p]) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z1, h1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨z2, h2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨z1 + z2, ?_⟩
    rw [Finset.sum_insert hi, h1, h2, PadicInt.coe_add]
    ring

lemma sum_two {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (s : Finset ι) (f : ι → M)
    (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∑ i ∈ s, f i = f a + f b + ∑ i ∈ (s.erase a).erase b, f i := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb', add_assoc]

lemma sum_core (s : Finset ℕ) (f g : ℕ → ℚ_[p]) (a b a' b' : ℕ) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (ha' : a' ∈ s) (hb' : b' ∈ s) (hab' : a' ≠ b') (V : ℚ_[p])
    (hV : f a + f b + g a' + g b' = V)
    (hf : ∀ i ∈ (s.erase a).erase b, ∃ z : ℤ_[p], f i = (p : ℚ_[p]) * (z : ℚ_[p]))
    (hg : ∀ i ∈ (s.erase a').erase b', ∃ z : ℤ_[p], g i = (p : ℚ_[p]) * (z : ℚ_[p])) :
    ∃ z : ℤ_[p], ∑ i ∈ s, (f i + g i) = V + (p : ℚ_[p]) * (z : ℚ_[p]) := by
  subst hV
  obtain ⟨z1, hz1⟩ := sum_exists _ f hf
  obtain ⟨z2, hz2⟩ := sum_exists _ g hg
  refine ⟨z1 + z2, ?_⟩
  rw [Finset.sum_add_distrib, sum_two s f a b ha hb hab, sum_two s g a' b' ha' hb' hab',
    hz1, hz2, PadicInt.coe_add]
  ring

lemma four_terms {K : Type*} [Field K] (q ρ c k1 k2 k3 k4 : K) (hq : q ≠ 0) (h0 : ρ ≠ 0)
    (h1 : 1 - ρ ≠ 0) (h2 : 1 + ρ ≠ 0) (h3 : 2 + ρ ≠ 0)
    (hk1 : k1 = c) (hk2 : k2 = c + q) (hk3 : k3 + c = q) (hk4 : k4 + c = 2 * q) :
    q * (k1 - (c + q * ρ))⁻¹ + q * (k2 - (c + q * ρ))⁻¹ + q * (k3 + (c + q * ρ))⁻¹ +
      q * (k4 + (c + q * ρ))⁻¹ =
    (4 * ρ ^ 2 + 4 * ρ - 2) / (ρ * (1 - ρ) * (1 + ρ) * (2 + ρ)) := by
  have e1 : k1 - (c + q * ρ) = -(q * ρ) := by rw [hk1]; ring
  have e2 : k2 - (c + q * ρ) = q * (1 - ρ) := by rw [hk2]; ring
  have e3 : k3 + (c + q * ρ) = q * (1 + ρ) := by linear_combination hk3
  have e4 : k4 + (c + q * ρ) = q * (2 + ρ) := by linear_combination hk4
  rw [e1, e2, e3, e4]
  first
    | (field_simp; ring)
    | field_simp

lemma coe_two : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by
  first | rfl | simp

lemma coe_four : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := by
  first | rfl | simp

lemma coe_ne_zero_of_norm {z : ℤ_[p]} (h : ‖z‖ = 1) : (z : ℚ_[p]) ≠ 0 := by
  intro h0
  have : z = 0 := PadicInt.ext (h0.trans PadicInt.coe_zero.symm)
  rw [this, norm_zero] at h
  exact zero_ne_one h

lemma part_sum (m c q : ℕ) (hq : q = p ^ m) (hm : 1 ≤ m) (hc0 : 0 < c) (hc : c < q)
    (x ρ : ℤ_[p]) (hx : x = (c : ℤ_[p]) + (q : ℤ_[p]) * ρ)
    (hu0 : ‖ρ‖ = 1) (hu1 : ‖(1 : ℤ_[p]) - ρ‖ = 1) (hu2 : ‖(1 : ℤ_[p]) + ρ‖ = 1)
    (hu3 : ‖(2 : ℤ_[p]) + ρ‖ = 1) (hN : ‖4 * ρ ^ 2 + 4 * ρ - 2‖ = 1) :
    ‖∑ k ∈ Icc 1 (2 * q - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ =
      (p : ℝ) ^ (m : ℤ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hqne : (q : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hxQ : (x : ℚ_[p]) = (c : ℚ_[p]) + (q : ℚ_[p]) * (ρ : ℚ_[p]) := by
    rw [hx]
    all_goals first
      | (simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast]; done)
      | rfl
  have h0 : (ρ : ℚ_[p]) ≠ 0 := coe_ne_zero_of_norm hu0
  have h1 : (1 : ℚ_[p]) - (ρ : ℚ_[p]) ≠ 0 := by
    have := coe_ne_zero_of_norm hu1
    rwa [PadicInt.coe_sub, PadicInt.coe_one] at this
  have h2 : (1 : ℚ_[p]) + (ρ : ℚ_[p]) ≠ 0 := by
    have := coe_ne_zero_of_norm hu2
    rwa [PadicInt.coe_add, PadicInt.coe_one] at this
  have h3 : (2 : ℚ_[p]) + (ρ : ℚ_[p]) ≠ 0 := by
    have := coe_ne_zero_of_norm hu3
    rwa [PadicInt.coe_add, coe_two] at this
  have hmul : (q : ℚ_[p]) * ∑ k ∈ Icc 1 (2 * q - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹) =
      ∑ k ∈ Icc 1 (2 * q - 1),
        ((q : ℚ_[p]) * ((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ +
          (q : ℚ_[p]) * ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcm : c ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcqm : c + q ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hk1m : q - c ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hk2m : 2 * q - c ∈ Icc 1 (2 * q - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hrm : ∀ i ∈ ((Icc 1 (2 * q - 1)).erase c).erase (c + q), ∃ z : ℤ_[p],
      (q : ℚ_[p]) * ((i : ℚ_[p]) - (x : ℚ_[p]))⁻¹ = (p : ℚ_[p]) * (z : ℚ_[p]) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi3, hi4⟩ := Finset.mem_erase.1 hi2
    have hi5 := Finset.mem_Icc.1 hi4
    have hna := not_dvd_minus (m' + 1) c i q hq hc hi5.1 (by omega) hi3 hi1 x ρ hx
    obtain ⟨z, hz⟩ := term_sum_aux m' q hq ((i : ℤ_[p]) - x) hna
    refine ⟨z, ?_⟩
    rw [PadicInt.coe_sub, PadicInt.coe_natCast] at hz
    exact hz
  have hrp : ∀ i ∈ ((Icc 1 (2 * q - 1)).erase (q - c)).erase (2 * q - c), ∃ z : ℤ_[p],
      (q : ℚ_[p]) * ((i : ℚ_[p]) + (x : ℚ_[p]))⁻¹ = (p : ℚ_[p]) * (z : ℚ_[p]) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_erase.1 hi
    obtain ⟨hi3, hi4⟩ := Finset.mem_erase.1 hi2
    have hi5 := Finset.mem_Icc.1 hi4
    have hna := not_dvd_plus (m' + 1) c i q hq hc hi5.1 (by omega) (by omega) (by omega) x ρ hx
    obtain ⟨z, hz⟩ := term_sum_aux m' q hq ((i : ℤ_[p]) + x) hna
    refine ⟨z, ?_⟩
    rw [PadicInt.coe_add, PadicInt.coe_natCast] at hz
    exact hz
  obtain ⟨V, hVdef⟩ : ∃ V : ℚ_[p], V = (4 * (ρ : ℚ_[p]) ^ 2 + 4 * (ρ : ℚ_[p]) - 2) /
      ((ρ : ℚ_[p]) * (1 - (ρ : ℚ_[p])) * (1 + (ρ : ℚ_[p])) * (2 + (ρ : ℚ_[p]))) := ⟨_, rfl⟩
  have hk3 : ((q - c : ℕ) : ℚ_[p]) + (c : ℚ_[p]) = (q : ℚ_[p]) := by
    have : q - c + c = q := by omega
    exact_mod_cast this
  have hk4 : ((2 * q - c : ℕ) : ℚ_[p]) + (c : ℚ_[p]) = 2 * (q : ℚ_[p]) := by
    have : 2 * q - c + c = 2 * q := by omega
    exact_mod_cast this
  have hV : (q : ℚ_[p]) * ((c : ℚ_[p]) - (x : ℚ_[p]))⁻¹ +
      (q : ℚ_[p]) * (((c + q : ℕ) : ℚ_[p]) - (x : ℚ_[p]))⁻¹ +
      (q : ℚ_[p]) * (((q - c : ℕ) : ℚ_[p]) + (x : ℚ_[p]))⁻¹ +
      (q : ℚ_[p]) * (((2 * q - c : ℕ) : ℚ_[p]) + (x : ℚ_[p]))⁻¹ = V := by
    rw [hVdef, hxQ]
    exact four_terms (q : ℚ_[p]) (ρ : ℚ_[p]) (c : ℚ_[p]) _ _ _ _ hqne h0 h1 h2 h3 rfl
      (Nat.cast_add c q) hk3 hk4
  obtain ⟨z, hz⟩ := sum_core (Icc 1 (2 * q - 1))
    (fun k : ℕ => (q : ℚ_[p]) * ((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹)
    (fun k : ℕ => (q : ℚ_[p]) * ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)
    c (c + q) (q - c) (2 * q - c) hcm hcqm (by omega) hk1m hk2m (by omega) V hV hrm hrp
  have hS : (q : ℚ_[p]) * ∑ k ∈ Icc 1 (2 * q - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹) =
      V + (p : ℚ_[p]) * (z : ℚ_[p]) := hmul.trans hz
  have hDen : ‖ρ * (1 - ρ) * (1 + ρ) * (2 + ρ)‖ = 1 := by
    rw [norm_mul, norm_mul, norm_mul, hu0, hu1, hu2, hu3] <;> norm_num
  have hU : ‖V‖ = 1 := by
    have hn : (4 * (ρ : ℚ_[p]) ^ 2 + 4 * (ρ : ℚ_[p]) - 2) =
        ((4 * ρ ^ 2 + 4 * ρ - 2 : ℤ_[p]) : ℚ_[p]) := by
      first
        | (simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
            coe_two, coe_four]; done)
        | rfl
    have hd' : ((ρ : ℚ_[p]) * (1 - (ρ : ℚ_[p])) * (1 + (ρ : ℚ_[p])) * (2 + (ρ : ℚ_[p]))) =
        ((ρ * (1 - ρ) * (1 + ρ) * (2 + ρ) : ℤ_[p]) : ℚ_[p]) := by
      first
        | (simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_one,
            coe_two]; done)
        | rfl
    rw [hVdef, hn, hd', norm_div, PadicInt.padic_norm_e_of_padicInt,
      PadicInt.padic_norm_e_of_padicInt, hN, hDen, div_one]
  have hpz : ‖(p : ℚ_[p]) * (z : ℚ_[p])‖ < 1 := by
    have hz1 : ‖(z : ℚ_[p])‖ ≤ 1 := by
      rw [PadicInt.padic_norm_e_of_padicInt]
      exact PadicInt.norm_le_one z
    calc ‖(p : ℚ_[p]) * (z : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ * ‖(z : ℚ_[p])‖ := norm_mul _ _
      _ ≤ ‖(p : ℚ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact Padic.norm_p_lt_one
  have hne : ‖V‖ ≠ ‖(p : ℚ_[p]) * (z : ℚ_[p])‖ := by
    rw [hU]; exact hpz.ne'
  have hqS : ‖(q : ℚ_[p]) * ∑ k ∈ Icc 1 (2 * q - 1),
        (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ = 1 := by
    rw [hS, Padic.add_eq_max_of_ne hne, hU]
    exact max_eq_left hpz.le
  have hnq : ‖(q : ℚ_[p])‖ = (p : ℝ) ^ (-((m' + 1 : ℕ) : ℤ)) := by
    rw [hq, Nat.cast_pow, Padic.norm_p_pow]
  rw [norm_mul, hnq] at hqS
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1' : (p : ℝ) ^ (-((m' + 1 : ℕ) : ℤ)) * (p : ℝ) ^ (((m' + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ hpR]; simp
  have h2' : (p : ℝ) ^ (-((m' + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hpR
  exact mul_left_cancel₀ h2' (hqS.trans h1'.symm)

end helpers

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
  have hpp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (p - 1) / 2 := ⟨_, rfl⟩
  have hd2 : 2 * d + 1 = p := by omega
  have hd3 : 2 ≤ d := by omega
  have hd4 : d + 3 ≤ p := by omega
  rw [← hd] at hx
  obtain ⟨t, ht⟩ := hx
  have hx1 : x = (c : ℤ_[p]) + (d : ℤ_[p]) * (p : ℤ_[p]) ^ m + (p : ℤ_[p]) ^ (m + 1) * t := by
    linear_combination ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ_[p], ρ = (d : ℤ_[p]) + (p : ℤ_[p]) * t := ⟨_, rfl⟩
  have hxq : x = (c : ℤ_[p]) + ((p ^ m : ℕ) : ℤ_[p]) * ρ := by
    rw [hx1, hρ]; push_cast; ring
  obtain ⟨u0, u1, u2, u3, uN, hs⟩ := rho_facts d hd2 hd3 hd4 t ρ hρ
  obtain ⟨T, hT⟩ := part_prod m c (p ^ m) rfl hm hc0 hc x ρ hxq u2 u3 hs
  have hε : ‖(-1 : ℤ_[p]) ^ (2 * p ^ m - 1)‖ = 1 := by
    rw [norm_pow, norm_neg, norm_one, one_pow]
  obtain ⟨hn, hdv⟩ := conclude23 _ _ _ T hε hT
  refine ⟨?_, hn, hdv, ?_⟩
  · intro k hk
    have hk' := Finset.mem_Icc.1 hk
    exact part_one m c k d hd3 hd4 hc hk'.1 (by omega) x t hx1
  · exact part_sum m c (p ^ m) rfl hm hc0 hc x ρ hxq u0 u1 u2 u3 uN

end AlignedIndex

theorem aligned_root (p : ℕ) [Fact p.Prime] (m c : ℕ) (x : ℤ_[p]) (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hc0 : 0 < c) (hc : c < p ^ m)
    (hx : (p : ℤ_[p]) ^ (m + 1) ∣
      x - ((c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m)) :
    ∃! ξ : ℤ_[p],
      (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - ξ)) =
        (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + ξ)) ∧
      (p : ℤ_[p]) ^ (m + 1) ∣ ξ - x := by
  obtain ⟨hM, htie, hexc, hμ⟩ := aligned_data p m c x hp hm hc0 hc hx
  have hμ' : ‖∑ k ∈ Icc 1 (2 * p ^ m - 1),
      (((k : ℚ_[p]) - (x : ℚ_[p]))⁻¹ + ((k : ℚ_[p]) + (x : ℚ_[p]))⁻¹)‖ =
      (p : ℝ) ^ ((m : ℤ) - ((0 : ℕ) : ℤ)) := by
    rw [Nat.cast_zero, sub_zero]; exact hμ
  have hexc' : ((p : ℤ_[p]) ^ (2 * 0 + 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x))) ∣
      ((∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)) -
        (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x))) := by
    rw [mul_zero, zero_add, pow_one]; exact hexc
  exact moving_root_ii p (2 * p ^ m - 1) m 0 x hM htie hμ' hexc'


lemma near_root (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (m c e : ℕ) (hm : 1 ≤ m)
    (hc0 : 0 < c) (hc : c < p ^ m) :
    ∃ x : ℤ_[p], (p : ℤ_[p]) ^ (m + 1) ∣
      x - ((c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m) ∧
    (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)) -
      (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x)) ≠ 0 ∧
    ‖(∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)) -
      (-1) ^ (2 * p ^ m - 1) * (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + x))‖ <
      (p : ℝ) ^ (-(e : ℤ)) * ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - x)‖ := by
  obtain ⟨x₀, hx0⟩ : ∃ x₀ : ℤ_[p],
      x₀ = (c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m := ⟨_, rfl⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨ξ, ⟨hroot, hξ⟩, huniq⟩ := aligned_root p m c x₀ hp hm hc0 hc
    (by rw [hx0, sub_self]; exact dvd_zero _)
  have hpz : (p : ℤ_[p]) ^ (m + e + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h1 : (p : ℤ_[p]) ^ (m + 1) ∣ (ξ + (p : ℤ_[p]) ^ (m + e + 1)) - x₀ := by
    have : (ξ + (p : ℤ_[p]) ^ (m + e + 1)) - x₀ = (ξ - x₀) + (p : ℤ_[p]) ^ (m + e + 1) := by ring
    rw [this]; exact dvd_add hξ (pow_dvd_pow _ (by omega))
  have hdv : (p : ℤ_[p]) ^ (m + 1) ∣ (ξ + (p : ℤ_[p]) ^ (m + e + 1)) -
      ((c : ℤ_[p]) + (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ m) := by
    rw [← hx0]; exact h1
  obtain ⟨hM, -, -, -⟩ := aligned_data p m c (ξ + (p : ℤ_[p]) ^ (m + e + 1)) hp hm hc0 hc hdv
  have hne : ξ + (p : ℤ_[p]) ^ (m + e + 1) ≠ ξ := by
    intro h; apply hpz; simpa using h
  have hnr : (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - (ξ + (p : ℤ_[p]) ^ (m + e + 1)))) ≠
      (-1) ^ (2 * p ^ m - 1) *
        (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) + (ξ + (p : ℤ_[p]) ^ (m + e + 1)))) :=
    fun h => hne (huniq _ ⟨h, h1⟩)
  have hclose : (p : ℤ_[p]) ^ (m + e + 1) ∣ (ξ + (p : ℤ_[p]) ^ (m + e + 1)) - ξ := by
    rw [add_sub_cancel_left]
  obtain ⟨-, t, ht⟩ := moving_root_i p (2 * p ^ m - 1) m e _ ξ hM hroot hclose
  have hF := sub_ne_zero.2 hnr
  have hP : (∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - (ξ + (p : ℤ_[p]) ^ (m + e + 1)))) ≠ 0 := by
    intro h; apply hF; rw [ht, h]; simp
  have hpos := norm_pos_iff.2 hP
  have hle := PadicInt.norm_le_one t
  have hlt : (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) < (p : ℝ) ^ (-(e : ℤ)) :=
    zpow_lt_zpow_right₀ hp1 (by push_cast; omega)
  refine ⟨ξ + (p : ℤ_[p]) ^ (m + e + 1), hdv, hF, ?_⟩
  calc _ = (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) *
          ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - (ξ + (p : ℤ_[p]) ^ (m + e + 1)))‖ * ‖t‖ := by
        rw [ht, norm_mul, norm_mul, PadicInt.norm_p_pow]
    _ ≤ (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) *
          ‖∏ k ∈ Icc 1 (2 * p ^ m - 1), ((k : ℤ_[p]) - (ξ + (p : ℤ_[p]) ^ (m + e + 1)))‖ :=
        mul_le_of_le_one_right (by positivity) hle
    _ < _ := mul_lt_mul_of_pos_right hlt hpos

theorem generic_excess (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (φ : ℕ → ℕ) :
    Dense {x : ℤ_[p] | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) ≠ 0 ∧
      ‖(∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))‖ <
        (p : ℝ) ^ (-(φ n : ℤ)) * ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖} ∧
    IsGδ {x : ℤ_[p] | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) ≠ 0 ∧
      ‖(∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))‖ <
        (p : ℝ) ^ (-(φ n : ℤ)) * ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖} := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Set ℤ_[p], ∀ N, U N = {x : ℤ_[p] | ∃ n : ℕ, N ≤ n ∧
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) ≠ 0 ∧
      ‖(∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))‖ <
        (p : ℝ) ^ (-(φ n : ℤ)) * ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖} := ⟨_, fun _ => rfl⟩
  have hS : {x : ℤ_[p] | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) ≠ 0 ∧
      ‖(∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x))‖ <
        (p : ℝ) ^ (-(φ n : ℤ)) * ‖∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)‖} = ⋂ N, U N := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, hU]
  have hPc : ∀ n : ℕ, Continuous fun x : ℤ_[p] => ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x) :=
    fun n => continuous_finset_prod _ (fun k _ => continuous_const.sub continuous_id)
  have hQc : ∀ n : ℕ, Continuous fun x : ℤ_[p] => ∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x) :=
    fun n => continuous_finset_prod _ (fun k _ => continuous_const.add continuous_id)
  have hFc : ∀ n : ℕ, Continuous fun x : ℤ_[p] =>
      (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) - x)) - (-1) ^ n * (∏ k ∈ Icc 1 n, ((k : ℤ_[p]) + x)) :=
    fun n => (hPc n).sub (continuous_const.mul (hQc n))
  have hopen : ∀ N, IsOpen (U N) := by
    intro N
    rw [hU, isOpen_iff_mem_nhds]
    rintro x ⟨n, hN, h1, h2⟩
    have o1 := (isOpen_ne_fun (hFc n) continuous_const).mem_nhds (x := x) h1
    have o2 := (isOpen_lt (hFc n).norm (continuous_const.mul (hPc n).norm)).mem_nhds (x := x) h2
    filter_upwards [o1, o2] with y hy1 hy2
    exact ⟨n, hN, hy1, hy2⟩
  have hdense : ∀ N, Dense (U N) := by
    intro N
    rw [hU, Metric.dense_iff]
    intro y ε hε
    obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨J, hJ⟩ : ∃ J, J = max N K := ⟨_, rfl⟩
    have hNJ : N ≤ J := by omega
    have hKJ : K ≤ J := by omega
    have hpJ : 0 < p ^ J := pow_pos (by omega) J
    have happ := PadicInt.appr_lt y J
    have hc : y.appr J + p ^ J < p ^ (J + 1) := by
      rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (p ^ J) (show 2 ≤ p by omega)]
    obtain ⟨x, hx1, hx2, hx3⟩ := near_root p hp (J + 1) (y.appr J + p ^ J) (φ (2 * p ^ (J + 1) - 1))
      (by omega) (by omega) hc
    have hlt : J + 1 < p ^ (J + 1) := Nat.lt_pow_self (by omega)
    refine ⟨x, ?_, 2 * p ^ (J + 1) - 1, by omega, hx2, hx3⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : (p : ℤ_[p]) ^ J ∣ x - (((y.appr J + p ^ J : ℕ) : ℤ_[p]) +
        (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (J + 1)) :=
      dvd_trans (pow_dvd_pow _ (by omega)) hx1
    have h2 : (p : ℤ_[p]) ^ J ∣ (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (J + 1) :=
      Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    have h3 : (p : ℤ_[p]) ^ J ∣ y - (y.appr J : ℤ_[p]) :=
      Ideal.mem_span_singleton.1 (PadicInt.appr_spec J y)
    have hdvd : (p : ℤ_[p]) ^ J ∣ x - y := by
      have e : x - y = (x - (((y.appr J + p ^ J : ℕ) : ℤ_[p]) +
          (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (J + 1))) +
          (((p - 1) / 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (J + 1) + (p : ℤ_[p]) ^ J -
          (y - (y.appr J : ℤ_[p])) := by push_cast; ring
      rw [e]
      exact dvd_sub (dvd_add (dvd_add h1 h2) dvd_rfl) h3
    have hn := (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) J).2 (Ideal.mem_span_singleton.2 hdvd)
    have hz : (p : ℝ) ^ (-(J : ℤ)) ≤ (p : ℝ) ^ (-(K : ℤ)) :=
      zpow_le_zpow_right₀ hp1.le (by omega)
    exact lt_of_le_of_lt (hn.trans hz) hK
  rw [hS]
  exact ⟨dense_iInter_of_isOpen_nat hopen hdense, IsGδ.iInter_of_isOpen hopen⟩

end A105751
