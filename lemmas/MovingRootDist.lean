import Mathlib

/-!
# A105751: the moving-root lemma, part (ii), with the distance of the root

Notation: for `x : ℤ_[p]` and `n : ℕ`,
`P⁻ = ∏_{k=1}^n (k - x)`, `P⁺ = ∏_{k=1}^n (k + x)` and `F_n(x) = P⁻ - (-1)^n P⁺`.
For `x^2 = -1` the integer `a(n) = Im ∏_{k=0}^n (1 + k i)` of OEIS A105751 has
`v_p(a(n)) = v_p(F_n(x))`.

Let `M` bound the valuations of all `k ∓ x`, let `n` be a tie (`‖P⁻‖ = ‖P⁺‖`), let
`D = ∑ (1/(k - x) + 1/(k + x))` have norm `p^(M - μ)`, and let the excess exceed `2μ`
(`p^(2μ+1) * P⁻` divides `F_n(x)`). Then `F_n` has exactly one root `ξ` in `ℤ_[p]` with
`ξ ≡ x (mod p^(M+μ+1))` (`moving_root_ii`), and if the excess is at least `2μ+1+j` then
`ξ ≡ x (mod p^(M+μ+1+j))` (`moving_root_dist`).
-/

-- audit: A105751.moving_root_ii A105751.moving_root_dist

namespace A105751

open Finset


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

end A105751
