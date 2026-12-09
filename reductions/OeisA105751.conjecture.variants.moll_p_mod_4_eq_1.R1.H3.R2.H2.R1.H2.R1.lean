import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1
import Mathlib

/-! ## Moving-root reduction at `p = 5` for `R1.H3.R2.H2.R1.H2`

We split `R1.H3.R2.H2.R1.H2` into `p = 5` (`H1`) and `5 < p` (`H2`), and
further reduce the `p = 5` branch to the moving-root separation estimate
`v_5(r - α_n) - M = o(n)` for a Hensel root `α_n ∈ ℤ_[5]` of
`F_n(X) = ∏_{k=1}^n (k - X) - (-1)^n ∏_{k=1}^n (k + X)` in the critical disk
`r + 5^(M+1) ℤ_[5]`, where `M = max_{0 ≤ k ≤ n} v_5(1 + k^2)` and `r^2 = -1`.

Using `derivative_depth_at_scale` from `R1.H3.R2.H2.R1`, the `p = 5` denominator
depth `v_5((5^m E_n / B_n).den)` is bounded above by `e_n = v_5((A_n / B_n).den)`
(and in fact equals `e_n` for `n ≥ 2`). Whenever `e_n > 0`, the two products
`∏ (k ± r)` tie at valuation `h_n = v_5(A_n)`. Scaling `F_n(r - 5^M T)` by `5^(-h_n)`
produces a local polynomial `G` with `i + j ≤ 4` critical roots modulo `5`.
By `local_isometry` (adapted from `A105751Local`), `G` has a nonvanishing constant
divided-difference residue on `5ℤ`, so Hensel lifting constructs a sequence
`a_k ∈ ℤ` converging in `ℤ_[5]` to a root `α` of `F_n` satisfying
`5^(M + 1) ∣ r - α` and `5^(M + e_n) ∣ r - α`.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1_H2_R1

open Finset Filter
open scoped Topology

/-- Moving-root separation bound at `p = 5`: for any `5`-adic square root `r` of `-1`,
any root `α` of `F_n(X)` in the critical disk `r + 5^(M+1) ℤ_[5]` satisfies
`4 * (v_5(r - α) - M) ≤ δ * n` eventually whenever the imaginary part `B_n` is nonzero. -/
def H1 : Prop :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ r : ℤ_[5], r ^ 2 = -1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let B : ℤ := (∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im
    let M : ℕ := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    B ≠ 0 → ∀ α : ℤ_[5],
      (∏ k ∈ range n, (((k + 1 : ℕ) : ℤ_[5]) - α)) =
        (-1 : ℤ_[5]) ^ n * (∏ k ∈ range n, (((k + 1 : ℕ) : ℤ_[5]) + α)) →
      (5 : ℤ_[5]) ^ (M + 1) ∣ r - α →
      ∃ L : ℕ, (4 : ℚ) * (L : ℚ) ≤ δ * (n : ℚ) ∧ ¬ ((5 : ℤ_[5]) ^ (M + L + 1) ∣ r - α)

/-- Sublinear denominator valuation of the scaled logarithmic derivative for split primes `p > 5`. -/
def H2 : Prop :=
  ∀ A B D E : ℕ → ℚ, A 0 = 1 → B 0 = 0 → D 0 = 0 → E 0 = 0 →
    (∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
      A (j + 1) = A j - k * B j ∧ B (j + 1) = B j + k * A j ∧
      D (j + 1) = D j - k * E j - k * B j ∧ E (j + 1) = E j + k * D j + k * A j) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let m := (range (n + 1)).sup (fun k => padicValNat p (1 + k ^ 2))
      ((p : ℚ) - 1) * (padicValNat p ((p : ℚ) ^ m * E n / B n).den : ℚ) ≤ δ * n

section Helpers

/-! ### Local isometry on `5ℤ` (adapted from `A105751Local` without helper `def`s) -/

private lemma slope_value {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)
    {f : R → R} {d : ZMod 5}
    (hf : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, f x - f y = (x - y) * w ∧ ρ w = d)
    {x : R} (hx : ρ x = 0) : ρ (f x) = ρ (f 0) := by
  obtain ⟨w, hw, _⟩ := hf x 0 hx (map_zero ρ)
  have h := congrArg ρ hw
  simpa [hx, sub_eq_zero] using h

private lemma slope_mul {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)
    {f g : R → R} {d e : ZMod 5}
    (hf : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, f x - f y = (x - y) * w ∧ ρ w = d)
    (hg : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, g x - g y = (x - y) * w ∧ ρ w = e) :
    ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w,
      f x * g x - f y * g y = (x - y) * w ∧
      ρ w = d * ρ (g 0) + ρ (f 0) * e := by
  intro x y hx hy
  obtain ⟨w, hw, hw'⟩ := hf x y hx hy
  obtain ⟨z, hz, hz'⟩ := hg x y hx hy
  refine ⟨w * g x + f y * z, ?_, ?_⟩
  · linear_combination g x * hw + f y * hz
  · rw [map_add, map_mul, map_mul, hw', hz', slope_value ρ hg hx, slope_value ρ hf hy]

private lemma flat_product {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)
    {ι : Type*} (s : Finset ι) (b c : ι → R)
    (hc : ∀ j ∈ s, ρ (c j) = 0) :
    ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w,
      (∏ j ∈ s, (b j + c j * x)) - (∏ j ∈ s, (b j + c j * y)) = (x - y) * w ∧ ρ w = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y _ _
    exact ⟨0, by simp, map_zero ρ⟩
  | @insert i s hi ih =>
    have hf : ∀ x y, ρ x = 0 → ρ y = 0 →
        ∃ w, (b i + c i * x) - (b i + c i * y) = (x - y) * w ∧ ρ w = 0 := by
      intro x y _ _
      exact ⟨c i, by ring, hc i (by simp)⟩
    have hg := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi, zero_mul, mul_zero, add_zero] using slope_mul ρ hf hg

private lemma segment_slope {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)
    (i : Fin 3) (a c : R) :
    let seg (k : Fin 3) (z : R) : R := if k = 0 then 1 else if k = 1 then z else z * (z + 1)
    let deriv (k : Fin 3) (z : ZMod 5) : ZMod 5 := if k = 0 then 0 else if k = 1 then 1 else 2 * z + 1
    ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w,
      seg i (a + c * x) - seg i (a + c * y) = (x - y) * w ∧
      ρ w = ρ c * deriv i (ρ a) := by
  intro seg deriv x y hx hy
  by_cases h : i = 0
  · exact ⟨0, by simp [seg, h], by simp [deriv, h]⟩
  by_cases h' : i = 1
  · exact ⟨c, by simp [seg, h']; ring, by simp [deriv, h']⟩
  refine ⟨c * (2 * a + c * x + c * y + 1), ?_, ?_⟩
  · simp only [seg, h, h', if_false]
    ring
  · simp [deriv, h, h', hx, hy, two_mul]

private lemma critical_table : ∀ (i j : Fin 3) (a : ZMod 5),
    i.val + j.val > 0 → i.val ≤ j.val + 1 → j.val ≤ i.val + 1 →
    (if i = 0 then (1 : ZMod 5) else if i = 1 then a else a * (a + 1)) ≠ 0 →
    (if j = 0 then (1 : ZMod 5) else if j = 1 then 1 - a else (1 - a) * (1 - a + 1)) ≠ 0 →
    (if i = 0 then (0 : ZMod 5) else if i = 1 then 1 else 2 * a + 1) *
      (if j = 0 then (1 : ZMod 5) else if j = 1 then 1 - a else (1 - a) * (1 - a + 1)) +
    (if i = 0 then (1 : ZMod 5) else if i = 1 then a else a * (a + 1)) *
      (if j = 0 then (0 : ZMod 5) else if j = 1 then 1 else 2 * (1 - a) + 1) ≠ 0 := by
  decide +kernel

private lemma local_isometry {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)
    (f g : R → R)
    (hf : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, f x - f y = (x - y) * w ∧ ρ w = 0)
    (hg : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, g x - g y = (x - y) * w ∧ ρ w = 0)
    (i j : Fin 3) (a : R) (hpos : i.val + j.val > 0)
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1)
    (htie : ρ (f 0 * (if i = 0 then 1 else if i = 1 then a else a * (a + 1))) =
      ρ (g 0 * (if j = 0 then 1 else if j = 1 then 1 - a else (1 - a) * (1 - a + 1))))
    (hne : ρ (f 0 * (if i = 0 then 1 else if i = 1 then a else a * (a + 1))) ≠ 0) :
    let seg (k : Fin 3) (z : R) : R := if k = 0 then 1 else if k = 1 then z else z * (z + 1)
    let G := fun t => f t * seg i (a + t) - g t * seg j (1 - a - t)
    ∃ D : ZMod 5, D ≠ 0 ∧ ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, G x - G y = (x - y) * w ∧ ρ w = D := by
  intro seg G
  let deriv (k : Fin 3) (z : ZMod 5) : ZMod 5 := if k = 0 then 0 else if k = 1 then 1 else 2 * z + 1
  let segZ (k : Fin 3) (z : ZMod 5) : ZMod 5 := if k = 0 then 1 else if k = 1 then z else z * (z + 1)
  have map_seg (k : Fin 3) (z : R) : ρ (seg k z) = segZ k (ρ z) := by
    dsimp [seg, segZ]
    split_ifs <;> simp
  have h1 := slope_mul ρ hf (segment_slope ρ i a 1)
  have h2 := slope_mul ρ hg (segment_slope ρ j (1 - a) (-1))
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, map_one, map_neg, map_sub,
    zero_mul, zero_add] at h1 h2
  let D : ZMod 5 := ρ (f 0) * deriv i (ρ a) - ρ (g 0) * (-deriv j (1 - ρ a))
  refine ⟨D, ?_, ?_⟩
  · rw [map_mul, map_seg] at hne
    rw [map_mul, map_mul, map_seg, map_seg, map_sub, map_one] at htie
    have hfi := mul_ne_zero_iff.mp hne
    have hgj := mul_ne_zero_iff.mp (htie ▸ hne : ρ (g 0) * segZ j (1 - ρ a) ≠ 0)
    have htab := critical_table i j (ρ a) hpos hij hji hfi.2 hgj.2
    intro hD
    apply mul_ne_zero hfi.1 htab
    dsimp only [D, segZ, deriv] at hD htie ⊢
    linear_combination segZ j (1 - ρ a) * hD + deriv j (1 - ρ a) * htie
  · intro x y hx hy
    obtain ⟨b, hb, hb'⟩ := h1 x y hx hy
    obtain ⟨c, hc, hc'⟩ := h2 x y hx hy
    refine ⟨b - c, ?_, ?_⟩
    · dsimp [G]
      linear_combination hb - hc
    · rw [map_sub, hb', hc']
      rfl

/-! ### `5`-adic Hensel limits from coherent integer sequences -/

private lemma hensel_neg_one_seq :
    ∃ r : ℕ → ℕ, ∀ k : ℕ, 5 ^ (k + 1) ∣ r k ^ 2 + 1 ∧ ∃ x : ℕ, r (k + 1) = r k + x * 5 ^ (k + 1) := by
  let step : ∀ k : ℕ, {r : ℕ // 5 ^ (k + 1) ∣ r ^ 2 + 1} →
      {r : ℕ // 5 ^ (k + 2) ∣ r ^ 2 + 1} := by
    intro k ⟨r, c, hc⟩
    have hnr : ¬ 5 ∣ r := by
      intro h
      have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans (dvd_pow_self 5 (Nat.succ_ne_zero k)) ⟨c, hc⟩
      have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
      omega
    have h2r : (2 * (r : ZMod 5)) ≠ 0 := by
      intro h
      have h5 : 5 ∣ 2 * r := (ZMod.natCast_eq_zero_iff (2 * r) 5).mp (by push_cast; exact h)
      exact hnr ((Nat.Prime.dvd_mul (by decide)).mp h5 |>.resolve_left (by decide))
    let x : ℕ := ((-(c : ZMod 5)) / (2 * (r : ZMod 5))).val
    have hx : (2 * r * x + c : ZMod 5) = 0 := by
      have hxv : (x : ZMod 5) = -(c : ZMod 5) / (2 * (r : ZMod 5)) := ZMod.natCast_zmod_val _
      push_cast
      rw [hxv, mul_assoc, mul_div_cancel₀ _ h2r, neg_add_cancel]
    obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff (2 * r * x + c) 5).mp (by simpa using hx)
    have hpow : 5 ^ (k + 1 + 1) = 5 ^ (k + 1) * 5 := pow_succ 5 (k + 1)
    have hpow2 : (5 ^ (k + 1)) ^ 2 = 5 ^ (k + 1 + 1) * 5 ^ k := by
      rw [← pow_mul, hpow]
      ring
    have hdvd : 5 ^ (k + 2) ∣ (r + x * 5 ^ (k + 1)) ^ 2 + 1 := by
      refine ⟨d + x ^ 2 * 5 ^ k, ?_⟩
      calc
        (r + x * 5 ^ (k + 1)) ^ 2 + 1
            = (r ^ 2 + 1) + 2 * r * x * 5 ^ (k + 1) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by ring
        _ = 5 ^ (k + 1) * (2 * r * x + c) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by rw [hc]; ring
        _ = 5 ^ (k + 1) * (5 * d) + x ^ 2 * (5 ^ (k + 1 + 1) * 5 ^ k) := by rw [hd, hpow2]
        _ = 5 ^ (k + 2) * (d + x ^ 2 * 5 ^ k) := by rw [hpow]; ring
    exact ⟨r + x * 5 ^ (k + 1), hdvd⟩
  let seq : ∀ k : ℕ, {r : ℕ // 5 ^ (k + 1) ∣ r ^ 2 + 1} :=
    Nat.rec ⟨2, by norm_num⟩ (fun k s => step k s)
  refine ⟨fun k => (seq k).1, fun k => ⟨(seq k).2, ?_⟩⟩
  change ∃ x : ℕ, (step k (seq k)).1 = (seq k).1 + x * 5 ^ (k + 1)
  exact ⟨_, rfl⟩

private lemma int_seq_dvd_diff {s : ℕ → ℤ}
    (hs : ∀ k : ℕ, (5 : ℤ) ^ (k + 1) ∣ s (k + 1) - s k) :
    ∀ {N m : ℕ}, N ≤ m → (5 : ℤ) ^ (N + 1) ∣ s m - s N := by
  intro N m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : N + 1 ≤ N + d + 1)) (hs (N + d))
    rw [show N + (d + 1) = (N + d) + 1 by omega]
    simpa only [sub_add_sub_cancel] using dvd_add hstep ih

private lemma padicInt_norm_dvd_le (t : ℤ) (k : ℕ) (h : (5 : ℤ) ^ k ∣ t) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ‖(t : ℤ_[5])‖ ≤ ((5 : ℝ)⁻¹) ^ k := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨c, hc⟩ := h
  have hcast : (t : ℤ_[5]) = (5 : ℤ_[5]) ^ k * (c : ℤ_[5]) := by exact_mod_cast hc
  have hnorm5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 5))
  rw [hcast]
  calc
    ‖(5 : ℤ_[5]) ^ k * (c : ℤ_[5])‖
        ≤ ‖(5 : ℤ_[5]) ^ k‖ * ‖(c : ℤ_[5])‖ := norm_mul_le _ _
    _ ≤ ‖(5 : ℤ_[5]) ^ k‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = ‖(5 : ℤ_[5]) ^ k‖ := mul_one _
    _ ≤ ‖(5 : ℤ_[5])‖ ^ k := norm_pow_le _ _
    _ = ((5 : ℝ)⁻¹) ^ k := by rw [hnorm5]

private lemma nat_lt_five_pow (m : ℕ) : m < 5 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma padicInt_cauchy_of_dvd (s : ℕ → ℤ)
    (hs : ∀ k : ℕ, (5 : ℤ) ^ (k + 1) ∣ s (k + 1) - s k) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ x : ℤ_[5], Tendsto (fun k => (s k : ℤ_[5])) atTop (𝓝 x) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmN := int_seq_dvd_diff hs hm
  have hnN := int_seq_dvd_diff hs hn
  have hdiff : (5 : ℤ) ^ (N + 1) ∣ s m - s n := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hmN hnN
  have hnorm := padicInt_norm_dvd_le (s m - s n) (N + 1) hdiff
  have hpow : (N + 1 : ℝ) ≤ (5 : ℝ) ^ (N + 1) := by
    exact_mod_cast (nat_lt_five_pow (N + 1)).le
  have hinv : ((5 : ℝ)⁻¹) ^ (N + 1) ≤ 1 / ((N : ℝ) + 1) := by
    rw [← inv_pow, one_div]
    gcongr
  calc
    dist ((s m : ℤ_[5])) ((s n : ℤ_[5]))
        = ‖((s m - s n : ℤ) : ℤ_[5])‖ := by rw [dist_eq_norm]; push_cast; rfl
    _ ≤ ((5 : ℝ)⁻¹) ^ (N + 1) := hnorm
    _ ≤ 1 / ((N : ℝ) + 1) := hinv
    _ < ε := hN

private lemma padicInt_tendsto_zero_of_dvd (t : ℕ → ℤ)
    (ht : ∀ k : ℕ, (5 : ℤ) ^ (k + 1) ∣ t k) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Tendsto (fun k => (t k : ℤ_[5])) atTop (𝓝 0) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  have hdvd : (5 : ℤ) ^ (N + 1) ∣ t k :=
    dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : N + 1 ≤ k + 1)) (ht k)
  have hnorm := padicInt_norm_dvd_le (t k) (N + 1) hdvd
  have hpow : (N + 1 : ℝ) ≤ (5 : ℝ) ^ (N + 1) := by
    exact_mod_cast (nat_lt_five_pow (N + 1)).le
  have hinv : ((5 : ℝ)⁻¹) ^ (N + 1) ≤ 1 / ((N : ℝ) + 1) := by
    rw [← inv_pow, one_div]
    gcongr
  calc
    dist ((t k : ℤ_[5])) 0 = ‖(t k : ℤ_[5])‖ := dist_zero_right _
    _ ≤ ((5 : ℝ)⁻¹) ^ (N + 1) := hnorm
    _ ≤ 1 / ((N : ℝ) + 1) := hinv
    _ < ε := hN

private lemma padicInt_dvd_of_seq_dvd (s : ℕ → ℤ)
    (hs : ∀ k : ℕ, (5 : ℤ) ^ (k + 1) ∣ s (k + 1) - s k)
    (x : ℤ_[5]) (hx : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; Tendsto (fun k => (s k : ℤ_[5])) atTop (𝓝 x))
    (L K : ℕ) (hLK : L ≤ K) (hK : (5 : ℤ) ^ L ∣ s K) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (5 : ℤ_[5]) ^ L ∣ x := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv_all (k : ℕ) : (5 : ℤ) ^ L ∣ s (K + k) := by
    have h1 := int_seq_dvd_diff hs (by omega : K ≤ K + k)
    have h2 := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : L ≤ K + 1)) h1
    simpa only [sub_add_cancel] using dvd_add h2 hK
  let q : ℕ → ℤ := fun k => s (K + k) / (5 : ℤ) ^ L
  have hq_mul (k : ℕ) : s (K + k) = (5 : ℤ) ^ L * q k :=
    (Int.mul_ediv_cancel' (hdiv_all k)).symm
  have hq_cauchy (k : ℕ) : (5 : ℤ) ^ (k + 1) ∣ q (k + 1) - q k := by
    have h5L_ne : (5 : ℤ) ^ L ≠ 0 := by positivity
    have hstep : (5 : ℤ) ^ (K + k + 1) ∣ (5 : ℤ) ^ L * (q (k + 1) - q k) := by
      rw [mul_sub, ← hq_mul (k + 1), ← hq_mul k, show K + (k + 1) = K + k + 1 by omega]
      exact hs (K + k)
    have hsplit : (5 : ℤ) ^ (K + k + 1) = (5 : ℤ) ^ L * (5 : ℤ) ^ (K - L + k + 1) := by
      rw [← pow_add, show L + (K - L + k + 1) = K + k + 1 by omega]
    rw [hsplit] at hstep
    obtain ⟨c, hc⟩ := hstep
    refine ⟨(5 : ℤ) ^ (K - L) * c, ?_⟩
    have hmul : q (k + 1) - q k = (5 : ℤ) ^ (K - L + k + 1) * c :=
      mul_left_cancel₀ h5L_ne (by linear_combination hc)
    rw [hmul, show K - L + k + 1 = (k + 1) + (K - L) by omega, pow_add]
    ring
  obtain ⟨y, hy⟩ := padicInt_cauchy_of_dvd q hq_cauchy
  have hx' : Tendsto (fun k => (s (K + k) : ℤ_[5])) atTop (𝓝 x) :=
    hx.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have hmul_lim : Tendsto (fun k => (s (K + k) : ℤ_[5])) atTop (𝓝 ((5 : ℤ_[5]) ^ L * y)) := by
    have heq : (fun k => (s (K + k) : ℤ_[5])) = fun k => (5 : ℤ_[5]) ^ L * (q k : ℤ_[5]) := by
      funext k
      exact_mod_cast hq_mul k
    rw [heq]
    exact tendsto_const_nhds.mul hy
  refine ⟨y, tendsto_nhds_unique hx' hmul_lim⟩

/-! ### Coordinates, denominators, and the `F_n(r) = (-r)^n 2 r B_n` congruence -/

private lemma coords_eq_gaussianInt (A B : ℕ → ℚ) (ha : A 0 = 1) (hb : B 0 = 0)
    (hab : ∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
      A (j + 1) = A j - k * B j ∧ B (j + 1) = B j + k * A j) :
    ∀ n : ℕ,
      let z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
      A n = (z.re : ℚ) ∧ B n = (z.im : ℚ) := by
  intro n
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := hab n
    have hz : ∏ k ∈ range (n + 2), (⟨1, (k : ℤ)⟩ : GaussianInt) =
        (∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)) * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ :=
      Finset.prod_range_succ _ (n + 1)
    rw [hz, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    rw [hA, hB, ih.1, ih.2]
    constructor <;> ring

private lemma padicValNat_int_div_den_pos (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hpos : 0 < padicValNat p ((a : ℚ) / (b : ℚ)).den) :
    a ≠ 0 ∧ b ≠ 0 ∧ padicValInt p a < padicValInt p b ∧
      padicValNat p ((a : ℚ) / (b : ℚ)).den = padicValInt p b - padicValInt p a := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hpos
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hpos
  have hval_int (c : ℤ) : padicValRat p (c : ℚ) = (padicValInt p c : ℤ) := by
    unfold padicValRat
    simp
  have hparts := (OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1.val_parts
    p ((a : ℚ) / (b : ℚ))).2
  rw [padicValRat.div (by exact_mod_cast ha0) (by exact_mod_cast hb0), hval_int, hval_int] at hparts
  refine ⟨ha0, hb0, ?_, ?_⟩ <;> omega

private lemma zmod_prod_eq_coords (n K : ℕ) (r₀ : ℤ)
    (hr : (5 : ℤ) ^ (K + 1) ∣ r₀ ^ 2 + 1) :
    let z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    (((∏ k ∈ range n, ((k + 1 : ℤ) - r₀)) : ℤ) : ZMod (5 ^ (K + 1))) =
      (-r₀ : ZMod (5 ^ (K + 1))) ^ n * ((z.re : ZMod (5 ^ (K + 1))) + r₀ * (z.im : ZMod (5 ^ (K + 1)))) ∧
    ((((-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀)) : ℤ) : ZMod (5 ^ (K + 1))) =
      (-r₀ : ZMod (5 ^ (K + 1))) ^ n * ((z.re : ZMod (5 ^ (K + 1))) - r₀ * (z.im : ZMod (5 ^ (K + 1)))) := by
  have hr2 : ((r₀ : ZMod (5 ^ (K + 1))) ^ 2 + 1) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (r₀ ^ 2 + 1) (5 ^ (K + 1))).mpr
      (by simpa only [Nat.cast_pow] using hr)
    push_cast at h ⊢
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : ∏ k ∈ range (n + 2), (⟨1, (k : ℤ)⟩ : GaussianInt) =
        (∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)) * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ :=
      Finset.prod_range_succ _ (n + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hz, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    rw [ih.1, ih.2]
    set R := (r₀ : ZMod (5 ^ (K + 1)))
    set A := ((∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re : ZMod (5 ^ (K + 1)))
    set B := ((∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ZMod (5 ^ (K + 1)))
    constructor
    · linear_combination -(-R) ^ n * (A + R * B + (n + 1) * B) * hr2
    · linear_combination -(-R) ^ n * (A - R * B - (n + 1) * B) * hr2

/-! ### Critical-disk Hensel lifting via `local_isometry` -/

private lemma pow_five_sum_prod {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    ∏ k ∈ s, (5 : ℤ) ^ (e k) = (5 : ℤ) ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]

private lemma prod_padicValInt {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ k ∈ s, f k ≠ 0) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    padicValInt 5 (∏ k ∈ s, f k) = ∑ k ∈ s, padicValInt 5 (f k) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∏ k ∈ s, f k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValInt.mul hfi hfs,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma range_mod_count_succ_bij (n q b : ℕ) (hq : 0 < q) (hb : 0 < b) (hbq : b < q) :
    ∀ l : ℕ, l < (n + q - b) / q ↔ b + l * q ≤ n := by
  intro l
  rw [show l < (n + q - b) / q ↔ l + 1 ≤ (n + q - b) / q by omega,
    Nat.le_div_iff_mul_le hq, add_one_mul]
  omega

private lemma critical_hensel_local (n : ℕ) (hn : 5 ≤ n)
    (h e : ℕ) (he_pos : 0 < e)
    (hz : let z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
          z.re ≠ 0 ∧ z.im ≠ 0 ∧ padicValInt 5 z.re = h ∧ padicValInt 5 z.im = h + e)
    (K : ℕ) (hKe : h + e ≤ K)
    (hKM : (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2)) ≤ K)
    (r₀ : ℤ) (hr₀_nn : 0 ≤ r₀) (hr₀ : (5 : ℤ) ^ (K + 1) ∣ r₀ ^ 2 + 1) :
    let M : ℕ := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    let F (x : ℤ) : ℤ := (∏ k ∈ range n, ((k + 1 : ℤ) - x)) - (-1 : ℤ) ^ n * (∏ k ∈ range n, ((k + 1 : ℤ) + x))
    ∃ a : ℤ, (5 : ℤ) ^ (M + e) ∣ r₀ - a ∧ (5 : ℤ) ^ (h + K + 1) ∣ F a ∧
      ∀ b : ℤ, (5 : ℤ) ^ (M + 1) ∣ r₀ - b → (5 : ℤ) ^ (h + K + 1) ∣ F b → (5 : ℤ) ^ (M + K + 1) ∣ a - b := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro M F
  have hM1 : 1 ≤ M := by
    have h2 : padicValNat 5 (1 + 2 ^ 2) ≤ M :=
      Finset.le_sup (f := fun k => padicValNat 5 (1 + k ^ 2)) (mem_range.mpr (by omega))
    have hv2 : padicValNat 5 (1 + 2 ^ 2) = 1 := by
      rw [show 1 + 2 ^ 2 = 5 by norm_num, padicValNat.self (by decide)]
    omega
  have h5nr₀ : ¬ (5 : ℤ) ∣ r₀ := by
    intro h5
    have h5sq : (5 : ℤ) ∣ r₀ ^ 2 + 1 :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (Nat.succ_le_succ (Nat.zero_le K))) hr₀
    have h5one : (5 : ℤ) ∣ 1 := (Int.dvd_add_right (dvd_pow h5 (by decide))).mp h5sq
    omega
  have hM_dvd : (5 : ℤ) ^ (M + 1) ∣ r₀ ^ 2 + 1 :=
    dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : M + 1 ≤ K + 1)) hr₀
  have hvk_le (k : ℕ) (hk : k ∈ range n) : padicValNat 5 (1 + (k + 1) ^ 2) ≤ M :=
    Finset.le_sup (f := fun m => padicValNat 5 (1 + m ^ 2)) (mem_range.mpr (by rw [mem_range] at hk; omega))
  have hfac_bound (k : ℕ) (hk : k ∈ range n) :
      ((k + 1 : ℤ) - r₀ ≠ 0 ∧ padicValInt 5 ((k + 1 : ℤ) - r₀) ≤ M) ∧
      ((k + 1 : ℤ) + r₀ ≠ 0 ∧ padicValInt 5 ((k + 1 : ℤ) + r₀) ≤ M) := by
    have hnot (s : ℤ) (hs : s = -r₀ ∨ s = r₀) : ¬ (5 : ℤ) ^ (M + 1) ∣ (k + 1 : ℤ) + s := by
      intro hd
      have hid : ((1 + (k + 1) ^ 2 : ℕ) : ℤ) =
          ((k + 1 : ℤ) - r₀) * ((k + 1 : ℤ) + r₀) + (r₀ ^ 2 + 1) := by
        push_cast; ring
      have hd1 : (5 : ℤ) ^ (M + 1) ∣ ((k + 1 : ℤ) - r₀) * ((k + 1 : ℤ) + r₀) := by
        rcases hs with rfl | rfl
        · exact dvd_mul_of_dvd_left (by simpa [sub_eq_add_neg] using hd) _
        · exact dvd_mul_of_dvd_right hd _
      have hd2 : (5 : ℤ) ^ (M + 1) ∣ ((1 + (k + 1) ^ 2 : ℕ) : ℤ) := by
        rw [hid]; exact dvd_add hd1 hM_dvd
      have hdN : 5 ^ (M + 1) ∣ 1 + (k + 1) ^ 2 := by exact_mod_cast hd2
      have hle := (padicValNat_dvd_iff_le (by positivity : 1 + (k + 1) ^ 2 ≠ 0)).mp hdN
      have := hvk_le k hk
      omega
    have h1 := hnot (-r₀) (Or.inl rfl)
    have h2 := hnot r₀ (Or.inr rfl)
    rw [← sub_eq_add_neg] at h1
    have hne1 : (k + 1 : ℤ) - r₀ ≠ 0 := fun h0 => h1 (h0 ▸ dvd_zero _)
    have hne2 : (k + 1 : ℤ) + r₀ ≠ 0 := fun h0 => h2 (h0 ▸ dvd_zero _)
    have hle1 : padicValInt 5 ((k + 1 : ℤ) - r₀) ≤ M := by
      by_contra! hgt
      exact h1 ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr (Or.inr (by omega)))
    have hle2 : padicValInt 5 ((k + 1 : ℤ) + r₀) ≤ M := by
      by_contra! hgt
      exact h2 ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr (Or.inr (by omega)))
    exact ⟨⟨hne1, hle1⟩, ⟨hne2, hle2⟩⟩
  let q : ℕ := 5 ^ M
  have hq0 : 0 < q := by positivity
  have h5q : 5 ∣ q := dvd_pow_self 5 (by omega)
  have hq_odd : q % 2 = 1 := by
    have : (5 : ℕ) ^ M % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    exact this
  let b : ℕ := r₀.natAbs % q
  let b' : ℕ := q - b
  have hr₀_eq : (r₀.natAbs : ℤ) = r₀ := Int.natAbs_of_nonneg hr₀_nn
  have hb_lt : b < q := Nat.mod_lt _ hq0
  have hb_pos : 0 < b := by
    by_contra h0
    have hqd : q ∣ r₀.natAbs := Nat.dvd_of_mod_eq_zero (by omega)
    exact h5nr₀ (by rw [← hr₀_eq]; exact_mod_cast dvd_trans h5q hqd)
  have hb'_lt : b' < q := by omega
  have hb'_pos : 0 < b' := by omega
  have hbb' : b ≠ b' := by omega
  let a_int : ℤ := ((b : ℤ) - r₀) / (q : ℤ)
  have hqa : (q : ℤ) * a_int = (b : ℤ) - r₀ := by
    apply Int.mul_ediv_cancel'
    have hmod : (r₀.natAbs : ℤ) % (q : ℤ) = (b : ℤ) := by exact_mod_cast (rfl : r₀.natAbs % q = b)
    rw [hr₀_eq] at hmod
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hqa' : (q : ℤ) * (1 - a_int) = (b' : ℤ) + r₀ := by
    have hbb : (b' : ℤ) + (b : ℤ) = (q : ℤ) := by exact_mod_cast (by omega : b' + b = q)
    linarith
  let S₁ : Finset ℕ := (range n).filter (fun k => (k + 1) % q = b)
  let S₂ : Finset ℕ := (range n).filter (fun k => (k + 1) % q = b')
  have hS1_iff (k : ℕ) (hk : k ∈ range n) :
      k ∈ S₁ ↔ padicValInt 5 ((k + 1 : ℤ) - r₀) = M := by
    have hbd := (hfac_bound k hk).1
    rw [mem_filter, and_iff_right hk]
    have hdvd_iff : (q : ℤ) ∣ (k + 1 : ℤ) - r₀ ↔ padicValInt 5 ((k + 1 : ℤ) - r₀) = M := by
      rw [show (q : ℤ) = (5 : ℤ) ^ M by simp [q],
        padicValInt_dvd_iff_of_ne_one (p := 5) (by decide), or_iff_right hbd.1]
      omega
    rw [← hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hbz : (b : ZMod q) = (r₀ : ZMod q) := by
      have : ((r₀.natAbs : ℕ) : ZMod q) = (b : ZMod q) := by
        rw [← ZMod.natCast_mod]
      push_cast at this
      rw [hr₀_eq] at this
      exact this.symm
    constructor
    · intro hmod
      have hkz : ((k + 1 : ℕ) : ZMod q) = (b : ZMod q) := by
        rw [← ZMod.natCast_mod (k + 1) q, hmod]
      push_cast at hkz ⊢
      rw [hkz, hbz, sub_self]
    · intro hsub
      push_cast at hsub
      have hkz : ((k + 1 : ℕ) : ZMod q) = (b : ZMod q) := by
        push_cast; rw [hbz]; exact sub_eq_zero.mp hsub
      have := (ZMod.natCast_eq_natCast_iff' (k + 1) b q).mp hkz
      rwa [Nat.mod_eq_of_lt hb_lt] at this
  have hS2_iff (k : ℕ) (hk : k ∈ range n) :
      k ∈ S₂ ↔ padicValInt 5 ((k + 1 : ℤ) + r₀) = M := by
    have hbd := (hfac_bound k hk).2
    rw [mem_filter, and_iff_right hk]
    have hdvd_iff : (q : ℤ) ∣ (k + 1 : ℤ) + r₀ ↔ padicValInt 5 ((k + 1 : ℤ) + r₀) = M := by
      rw [show (q : ℤ) = (5 : ℤ) ^ M by simp [q],
        padicValInt_dvd_iff_of_ne_one (p := 5) (by decide), or_iff_right hbd.1]
      omega
    rw [← hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hbz : (b' : ZMod q) = -(r₀ : ZMod q) := by
      have hb_eq : (b : ZMod q) = (r₀ : ZMod q) := by
        have : ((r₀.natAbs : ℕ) : ZMod q) = (b : ZMod q) := by rw [← ZMod.natCast_mod]
        push_cast at this; rw [hr₀_eq] at this; exact this.symm
      have hsum : ((b' + b : ℕ) : ZMod q) = 0 := by rw [show b' + b = q by omega]; simp
      push_cast at hsum
      rw [hb_eq] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    constructor
    · intro hmod
      have hkz : ((k + 1 : ℕ) : ZMod q) = (b' : ZMod q) := by
        rw [← ZMod.natCast_mod (k + 1) q, hmod]
      push_cast at hkz ⊢
      rw [hkz, hbz, neg_add_cancel]
    · intro hadd
      push_cast at hadd
      have hkz : ((k + 1 : ℕ) : ZMod q) = (b' : ZMod q) := by
        push_cast; rw [hbz]; exact eq_neg_of_add_eq_zero_left hadd
      have := (ZMod.natCast_eq_natCast_iff' (k + 1) b' q).mp hkz
      rwa [Nat.mod_eq_of_lt hb'_lt] at this
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact hbb' ((mem_filter.mp hk1).2.symm.trans (mem_filter.mp hk2).2)
  let i : ℕ := (n + q - b) / q
  let j : ℕ := (n + q - b') / q
  have hS1_bij {α : Type*} [CommMonoid α] (fn : ℕ → α) :
      ∏ k ∈ S₁, fn k = ∏ l ∈ range i, fn (b + l * q - 1) := by
    symm
    refine Finset.prod_bij (fun l _ => b + l * q - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      have hle := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l).mp (mem_range.mp hl)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b + l * q), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hb_lt]
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l₁).mp (mem_range.mp hl₁)
      have h2 := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l₂).mp (mem_range.mp hl₂)
      have heq' : b + l₁ * q = b + l₂ * q := by omega
      have hmul : l₁ * q = l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' hmul
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨(k + 1) / q, mem_range.mpr ((range_mod_count_succ_bij n q b hq0 hb_pos hb_lt _).mpr ?_), ?_⟩
      · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
      · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
  have hS2_bij {α : Type*} [CommMonoid α] (fn : ℕ → α) :
      ∏ k ∈ S₂, fn k = ∏ l ∈ range j, fn (b' + l * q - 1) := by
    symm
    refine Finset.prod_bij (fun l _ => b' + l * q - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      have hle := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l).mp (mem_range.mp hl)
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b' + l * q), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hb'_lt]
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l₁).mp (mem_range.mp hl₁)
      have h2 := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l₂).mp (mem_range.mp hl₂)
      have heq' : b' + l₁ * q = b' + l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' (by omega)
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨(k + 1) / q, mem_range.mpr ((range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt _).mpr ?_), ?_⟩
      · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
      · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
  have hi_card : S₁.card = i := by
    have h2 : ∑ _k ∈ S₁, (1 : ℕ) = ∑ _l ∈ range i, (1 : ℕ) := by
      symm
      refine Finset.sum_bij (fun l _ => b + l * q - 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro l hl
        have hle := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l).mp (mem_range.mp hl)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b + l * q), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l₁).mp (mem_range.mp hl₁)
        have h2 := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l₂).mp (mem_range.mp hl₂)
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨(k + 1) / q, mem_range.mpr ((range_mod_count_succ_bij n q b hq0 hb_pos hb_lt _).mpr ?_), ?_⟩
        · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
        · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
    simpa using h2
  have hj_card : S₂.card = j := by
    have h2 : ∑ _k ∈ S₂, (1 : ℕ) = ∑ _l ∈ range j, (1 : ℕ) := by
      symm
      refine Finset.sum_bij (fun l _ => b' + l * q - 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro l hl
        have hle := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l).mp (mem_range.mp hl)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b' + l * q), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l₁).mp (mem_range.mp hl₁)
        have h2 := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l₂).mp (mem_range.mp hl₂)
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨(k + 1) / q, mem_range.mpr ((range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt _).mpr ?_), ?_⟩
        · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
        · have hdm := Nat.div_add_mod (k + 1) q; rw [hk2, mul_comm] at hdm; omega
    simpa using h2
  have hij_le : i ≤ j + 1 := by
    calc
      i ≤ ((n + q - b') + q) / q := Nat.div_le_div_right (by omega)
      _ = j + 1 := Nat.add_div_right _ hq0
  have hji_le : j ≤ i + 1 := by
    calc
      j ≤ ((n + q - b) + q) / q := Nat.div_le_div_right (by omega)
      _ = i + 1 := Nat.add_div_right _ hq0
  have hbr1 (l : ℕ) (hl : l < i) : ¬ (5 : ℤ) ∣ a_int + (l : ℤ) := by
    intro h5
    have hle := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l).mp hl
    have hk : b + l * q - 1 ∈ range n := mem_range.mpr (by omega)
    have h5d : (5 : ℤ) ^ (M + 1) ∣ ((b + l * q - 1 + 1 : ℕ) : ℤ) - r₀ := by
      have heq : ((b + l * q - 1 + 1 : ℕ) : ℤ) - r₀ = (q : ℤ) * (a_int + (l : ℤ)) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b + l * q)]
        push_cast
        linarith [hqa]
      rw [heq, show (5 : ℤ) ^ (M + 1) = (q : ℤ) * 5 by simp [q, pow_succ]]
      exact mul_dvd_mul_left _ h5
    have hleM := (hfac_bound (b + l * q - 1) hk).1
    have hgt : M + 1 ≤ padicValInt 5 ((b + l * q - 1 + 1 : ℕ) - r₀) := by
      have := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp h5d
      exact this.resolve_left hleM.1
    omega
  have hbr2 (l : ℕ) (hl : l < j) : ¬ (5 : ℤ) ∣ 1 - a_int + (l : ℤ) := by
    intro h5
    have hle := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l).mp hl
    have hk : b' + l * q - 1 ∈ range n := mem_range.mpr (by omega)
    have h5d : (5 : ℤ) ^ (M + 1) ∣ ((b' + l * q - 1 + 1 : ℕ) : ℤ) + r₀ := by
      have heq : ((b' + l * q - 1 + 1 : ℕ) : ℤ) + r₀ = (q : ℤ) * (1 - a_int + (l : ℤ)) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b' + l * q)]
        push_cast
        linarith [hqa']
      rw [heq, show (5 : ℤ) ^ (M + 1) = (q : ℤ) * 5 by simp [q, pow_succ]]
      exact mul_dvd_mul_left _ h5
    have hleM := (hfac_bound (b' + l * q - 1) hk).2
    have hgt : M + 1 ≤ padicValInt 5 ((b' + l * q - 1 + 1 : ℕ) + r₀) := by
      have := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp h5d
      exact this.resolve_left hleM.1
    omega
  have hij_pos : 0 < i + j := by
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
      Finset.exists_mem_eq_sup (range (n + 1)) ⟨0, mem_range.mpr (by omega)⟩
        (fun k => padicValNat 5 (1 + k ^ 2))
    have hk₀_ne : k₀ ≠ 0 := by
      intro h0
      rw [h0] at hk₀_eq
      change M = padicValNat 5 (1 + 0 ^ 2) at hk₀_eq
      norm_num at hk₀_eq
      omega
    have hk₀_range : k₀ - 1 ∈ range n := mem_range.mpr (by rw [mem_range] at hk₀_mem; omega)
    have hq_dvd : q ∣ 1 + k₀ ^ 2 := by
      have := (padicValNat_dvd_iff_le (by positivity : 1 + k₀ ^ 2 ≠ 0)).mpr le_rfl
      rwa [← hk₀_eq] at this
    have hprod_q : ((q : ℤ)) ∣ ((k₀ : ℤ) - r₀) * ((k₀ : ℤ) + r₀) := by
      have hid : ((k₀ : ℤ) - r₀) * ((k₀ : ℤ) + r₀) = ((1 + k₀ ^ 2 : ℕ) : ℤ) - (r₀ ^ 2 + 1) := by
        push_cast; ring
      rw [hid]
      exact dvd_sub (by exact_mod_cast hq_dvd) (dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : M ≤ K + 1)) hr₀)
    have hnotboth : ¬ ((5 : ℤ) ∣ (k₀ : ℤ) - r₀ ∧ (5 : ℤ) ∣ (k₀ : ℤ) + r₀) := by
      rintro ⟨h1, h2⟩
      have h2r : (5 : ℤ) ∣ 2 * r₀ := by
        rw [show 2 * r₀ = ((k₀ : ℤ) + r₀) - ((k₀ : ℤ) - r₀) by ring]
        exact dvd_sub h2 h1
      have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      exact h5nr₀ ((hp5.dvd_or_dvd h2r).resolve_left (by decide))
    have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hcase : padicValInt 5 ((k₀ : ℤ) - r₀) = M ∨ padicValInt 5 ((k₀ : ℤ) + r₀) = M := by
      by_cases h51 : (5 : ℤ) ∣ (k₀ : ℤ) - r₀
      · have hd : (5 : ℤ) ^ M ∣ (k₀ : ℤ) - r₀ :=
          hp5.pow_dvd_of_dvd_mul_right M (fun h52 => hnotboth ⟨h51, h52⟩) hprod_q
        left
        have hbd := (hfac_bound (k₀ - 1) hk₀_range).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k₀)] at hbd
        have hge : M ≤ padicValInt 5 ((k₀ : ℤ) - r₀) :=
          ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hd).resolve_left hbd.1
        omega
      · have hd : (5 : ℤ) ^ M ∣ (k₀ : ℤ) + r₀ :=
          hp5.pow_dvd_of_dvd_mul_left M h51 hprod_q
        right
        have hbd := (hfac_bound (k₀ - 1) hk₀_range).2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k₀)] at hbd
        have hge : M ≤ padicValInt 5 ((k₀ : ℤ) + r₀) :=
          ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hd).resolve_left hbd.1
        omega
    rcases hcase with hcase | hcase
    · have hkS1 : k₀ - 1 ∈ S₁ := (hS1_iff (k₀ - 1) hk₀_range).mpr (by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k₀)]; exact hcase)
      have hc : 0 < S₁.card := Finset.card_pos.mpr ⟨k₀ - 1, hkS1⟩
      omega
    · have hkS2 : k₀ - 1 ∈ S₂ := (hS2_iff (k₀ - 1) hk₀_range).mpr (by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k₀)]; exact hcase)
      have hc : 0 < S₂.card := Finset.card_pos.mpr ⟨k₀ - 1, hkS2⟩
      omega
  have hij_sum : i + j ≤ 4 := by
    by_contra hcon
    have h5 : 5 ≤ i + j := by omega
    let x : ZMod 5 := -((a_int : ZMod 5) - (j : ZMod 5))
    have hx_lt : x.val < 5 := ZMod.val_lt x
    have hxz : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
    by_cases hxj : x.val < j
    · let l := j - 1 - x.val
      have hl : l < j := by omega
      have hlz : (l : ZMod 5) = (j : ZMod 5) - 1 - x := by
        have hsub : x.val + 1 ≤ j := by omega
        have : l + (x.val + 1) = j := by omega
        have hz' := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz'
        rw [hxz] at hz'
        linear_combination hz'
      have hne := hbr2 l hl
      apply hne
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hlz]
      dsimp only [x]
      ring
    · let l := x.val - j
      have hl : l < i := by omega
      have hlz : (l : ZMod 5) = x - (j : ZMod 5) := by
        have : l + j = x.val := by omega
        have hz' := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz'
        rw [hxz] at hz'
        linear_combination hz'
      have hne := hbr1 l hl
      apply hne
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hlz]
      dsimp only [x]
      ring
  have hi3 : i < 3 := by omega
  have hj3 : j < 3 := by omega
  let iF : Fin 3 := ⟨i, hi3⟩
  let jF : Fin 3 := ⟨j, hj3⟩
  -- Factor `P_pos` and `P_neg` at `r₀ - q * T`
  let d₁ (k : ℕ) : ℕ := padicValInt 5 ((k + 1 : ℤ) - r₀)
  let d₂ (k : ℕ) : ℕ := padicValInt 5 ((k + 1 : ℤ) + r₀)
  let u₁ (k : ℕ) : ℤ := ((k + 1 : ℤ) - r₀) / (5 : ℤ) ^ (d₁ k)
  let u₂ (k : ℕ) : ℤ := ((k + 1 : ℤ) + r₀) / (5 : ℤ) ^ (d₂ k)
  have hu₁_mul (k : ℕ) : (k + 1 : ℤ) - r₀ = (5 : ℤ) ^ (d₁ k) * u₁ k :=
    (Int.mul_ediv_cancel' (padicValInt_dvd _)).symm
  have hu₂_mul (k : ℕ) : (k + 1 : ℤ) + r₀ = (5 : ℤ) ^ (d₂ k) * u₂ k :=
    (Int.mul_ediv_cancel' (padicValInt_dvd _)).symm
  have hu₁_ndvd (k : ℕ) (hk : k ∈ range n) : ¬ (5 : ℤ) ∣ u₁ k := by
    intro h5
    have hbd := (hfac_bound k hk).1
    have hpow : (5 : ℤ) ^ (d₁ k + 1) ∣ (k + 1 : ℤ) - r₀ := by
      rw [hu₁_mul k, pow_succ]
      exact mul_dvd_mul_left _ h5
    have hle := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hpow).resolve_left hbd.1
    change d₁ k + 1 ≤ d₁ k at hle
    omega
  have hu₂_ndvd (k : ℕ) (hk : k ∈ range n) : ¬ (5 : ℤ) ∣ u₂ k := by
    intro h5
    have hbd := (hfac_bound k hk).2
    have hpow : (5 : ℤ) ^ (d₂ k + 1) ∣ (k + 1 : ℤ) + r₀ := by
      rw [hu₂_mul k, pow_succ]
      exact mul_dvd_mul_left _ h5
    have hle := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hpow).resolve_left hbd.1
    change d₂ k + 1 ≤ d₂ k at hle
    omega
  have hsum_d1 : ∑ k ∈ range n, d₁ k = h := by
    have hprod_ne : ∏ k ∈ range n, ((k + 1 : ℤ) - r₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => (hfac_bound k hk).1.1)
    rw [← prod_padicValInt (range n) _ (fun k hk => (hfac_bound k hk).1.1)]
    have hzmod := (zmod_prod_eq_coords n K r₀ hr₀).1
    set Z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    have hdvd_Z : (5 : ℤ) ^ h ∣ Z.re + r₀ * Z.im := by
      have h1 : (5 : ℤ) ^ h ∣ Z.re := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      have h2 : (5 : ℤ) ^ (h + 1) ∣ Z.im := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      exact dvd_add h1 (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h ≤ h + 1)) h2) _)
    have hndvd_Z : ¬ (5 : ℤ) ^ (h + 1) ∣ Z.re + r₀ * Z.im := by
      intro hd
      have h2 : (5 : ℤ) ^ (h + 1) ∣ Z.im := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      have h1 : (5 : ℤ) ^ (h + 1) ∣ Z.re := by
        simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_of_dvd_right h2 _)
      have hle := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp h1).resolve_left hz.1
      omega
    have hndvd_rhs : ¬ (5 : ℤ) ^ (h + 1) ∣ (-r₀) ^ n * (Z.re + r₀ * Z.im) := by
      intro hd
      have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      have h5nr : ¬ (5 : ℤ) ∣ (-r₀) ^ n := fun hpow => h5nr₀ (by
        have := hp5.dvd_of_dvd_pow hpow
        simpa using this)
      have hp1 : (5 : ℤ) ^ (h + 1) ∣ Z.re + r₀ * Z.im :=
        hp5.pow_dvd_of_dvd_mul_right (h + 1) h5nr hd
      exact hndvd_Z hp1
    have hmod_eq : ((∏ k ∈ range n, ((k + 1 : ℤ) - r₀) - (-r₀) ^ n * (Z.re + r₀ * Z.im) : ℤ) :
        ZMod (5 ^ (K + 1))) = 0 := by
      push_cast; rw [hzmod, sub_self]
    have hdvd_diff : (5 : ℤ) ^ (K + 1) ∣
        ∏ k ∈ range n, ((k + 1 : ℤ) - r₀) - (-r₀) ^ n * (Z.re + r₀ * Z.im) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (K + 1))).mp hmod_eq
      simpa only [Nat.cast_pow] using h
    have hdvd_diff' : (5 : ℤ) ^ (h + 1) ∣
        ∏ k ∈ range n, ((k + 1 : ℤ) - r₀) - (-r₀) ^ n * (Z.re + r₀ * Z.im) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h + 1 ≤ K + 1)) hdvd_diff
    have hp_dvd : (5 : ℤ) ^ h ∣ ∏ k ∈ range n, ((k + 1 : ℤ) - r₀) := by
      have hdiff_h := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h ≤ h + 1)) hdvd_diff'
      simpa only [sub_add_cancel] using dvd_add hdiff_h (dvd_mul_of_dvd_right hdvd_Z _)
    have hp_ndvd : ¬ (5 : ℤ) ^ (h + 1) ∣ ∏ k ∈ range n, ((k + 1 : ℤ) - r₀) := by
      intro hp
      exact hndvd_rhs (by simpa only [sub_sub_cancel] using dvd_sub hp hdvd_diff')
    have hge := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hp_dvd).resolve_left hprod_ne
    have hlt : padicValInt 5 (∏ k ∈ range n, ((k + 1 : ℤ) - r₀)) < h + 1 := by
      by_contra! hle
      exact hp_ndvd ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr (Or.inr hle))
    omega
  have hsum_d2 : ∑ k ∈ range n, d₂ k = h := by
    have hprod_ne : ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => (hfac_bound k hk).2.1)
    rw [← prod_padicValInt (range n) _ (fun k hk => (hfac_bound k hk).2.1)]
    have hzmod := (zmod_prod_eq_coords n K r₀ hr₀).2
    set Z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    have hdvd_Z : (5 : ℤ) ^ h ∣ Z.re - r₀ * Z.im := by
      have h1 : (5 : ℤ) ^ h ∣ Z.re := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      have h2 : (5 : ℤ) ^ (h + 1) ∣ Z.im := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      exact dvd_sub h1 (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h ≤ h + 1)) h2) _)
    have hndvd_Z : ¬ (5 : ℤ) ^ (h + 1) ∣ Z.re - r₀ * Z.im := by
      intro hd
      have h2 : (5 : ℤ) ^ (h + 1) ∣ Z.im := (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr
        (Or.inr (by omega))
      have h1 : (5 : ℤ) ^ (h + 1) ∣ Z.re := by
        simpa only [sub_add_cancel] using dvd_add hd (dvd_mul_of_dvd_right h2 _)
      have hle := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp h1).resolve_left hz.1
      omega
    have hndvd_rhs : ¬ (5 : ℤ) ^ (h + 1) ∣ (-r₀) ^ n * (Z.re - r₀ * Z.im) := by
      intro hd
      have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      have h5nr : ¬ (5 : ℤ) ∣ (-r₀) ^ n := fun hpow => h5nr₀ (by
        have := hp5.dvd_of_dvd_pow hpow; simpa using this)
      exact hndvd_Z (hp5.pow_dvd_of_dvd_mul_right (h + 1) h5nr hd)
    have hmod_eq : (((-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) - (-r₀) ^ n * (Z.re - r₀ * Z.im) : ℤ) :
        ZMod (5 ^ (K + 1))) = 0 := by
      push_cast; rw [hzmod, sub_self]
    have hdvd_diff : (5 : ℤ) ^ (K + 1) ∣
        (-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) - (-r₀) ^ n * (Z.re - r₀ * Z.im) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (K + 1))).mp hmod_eq
      simpa only [Nat.cast_pow] using h
    have hdvd_diff' : (5 : ℤ) ^ (h + 1) ∣
        (-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) - (-r₀) ^ n * (Z.re - r₀ * Z.im) :=
      dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h + 1 ≤ K + 1)) hdvd_diff
    have hp_dvd : (5 : ℤ) ^ h ∣ ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) := by
      have hdiff_h := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h ≤ h + 1)) hdvd_diff'
      have hmul : (5 : ℤ) ^ h ∣ (-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) := by
        simpa only [sub_add_cancel] using dvd_add hdiff_h (dvd_mul_of_dvd_right hdvd_Z _)
      have hmul2 : (5 : ℤ) ^ h ∣ (-1 : ℤ) ^ n * ((-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀)) :=
        dvd_mul_of_dvd_right hmul _
      have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      simpa only [← mul_assoc, hsq, one_mul] using hmul2
    have hp_ndvd : ¬ (5 : ℤ) ^ (h + 1) ∣ ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) := by
      intro hp
      have hmul : (5 : ℤ) ^ (h + 1) ∣ (-1 : ℤ) ^ n * ∏ k ∈ range n, ((k + 1 : ℤ) + r₀) :=
        dvd_mul_of_dvd_right hp _
      exact hndvd_rhs (by simpa only [sub_sub_cancel] using dvd_sub hmul hdvd_diff')
    have hge := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mp hp_dvd).resolve_left hprod_ne
    have hlt : padicValInt 5 (∏ k ∈ range n, ((k + 1 : ℤ) + r₀)) < h + 1 := by
      by_contra! hle
      exact hp_ndvd ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr (Or.inr hle))
    omega
  -- Define `f, g, G` on `ℤ`
  let S₁' := (range n).filter (fun k => k ∉ S₁)
  let S₂' := (range n).filter (fun k => k ∉ S₂)
  let f (T : ℤ) : ℤ := ∏ k ∈ S₁', (u₁ k + (5 : ℤ) ^ (M - d₁ k) * T)
  let g (T : ℤ) : ℤ := (-1 : ℤ) ^ n * ∏ k ∈ S₂', (u₂ k - (5 : ℤ) ^ (M - d₂ k) * T)
  let seg (k : Fin 3) (z : ℤ) : ℤ := if k = 0 then 1 else if k = 1 then z else z * (z + 1)
  let G (T : ℤ) : ℤ := f T * seg iF (a_int + T) - g T * seg jF (1 - a_int - T)
  have hF_eq (T : ℤ) : F (r₀ - (q : ℤ) * T) = (5 : ℤ) ^ h * G T := by
    have hsplit1 : ∏ k ∈ range n, ((k + 1 : ℤ) - (r₀ - (q : ℤ) * T)) =
        (∏ k ∈ S₁, ((k + 1 : ℤ) - (r₀ - (q : ℤ) * T))) *
        (∏ k ∈ S₁', ((k + 1 : ℤ) - (r₀ - (q : ℤ) * T))) := by
      have heq : S₁ = (range n).filter (fun k => (k + 1) % q = b) := rfl
      have heq' : S₁' = (range n).filter (fun k => ¬ ((k + 1) % q = b)) := by
        ext k; simp [S₁', S₁]
      rw [heq, heq']
      exact (Finset.prod_filter_mul_prod_filter_not (range n) (fun k => (k + 1) % q = b) _).symm
    have hsplit2 : ∏ k ∈ range n, ((k + 1 : ℤ) + (r₀ - (q : ℤ) * T)) =
        (∏ k ∈ S₂, ((k + 1 : ℤ) + (r₀ - (q : ℤ) * T))) *
        (∏ k ∈ S₂', ((k + 1 : ℤ) + (r₀ - (q : ℤ) * T))) := by
      have heq : S₂ = (range n).filter (fun k => (k + 1) % q = b') := rfl
      have heq' : S₂' = (range n).filter (fun k => ¬ ((k + 1) % q = b')) := by
        ext k; simp [S₂', S₂]
      rw [heq, heq']
      exact (Finset.prod_filter_mul_prod_filter_not (range n) (fun k => (k + 1) % q = b') _).symm
    have hcrit1 : ∏ k ∈ S₁, ((k + 1 : ℤ) - (r₀ - (q : ℤ) * T)) = (5 : ℤ) ^ (M * i) * seg iF (a_int + T) := by
      rw [hS1_bij]
      have hterm : ∏ l ∈ range i, (((b + l * q - 1 : ℕ) + 1 : ℤ) - (r₀ - (q : ℤ) * T)) =
          ∏ l ∈ range i, ((q : ℤ) * (a_int + T + (l : ℤ))) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hle := (range_mod_count_succ_bij n q b hq0 hb_pos hb_lt l).mp (mem_range.mp hl)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b + l * q)]
        push_cast
        linarith [hqa]
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        show (q : ℤ) ^ i = (5 : ℤ) ^ (M * i) by simp [q, pow_mul]]
      congr 1
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with hi0 | hi1 | hi2
      · simp [seg, iF, hi0]
      · simp [seg, iF, hi1, Finset.prod_range_one]
      · simp [seg, iF, hi2, Finset.prod_range_succ, Finset.prod_range_one, add_assoc]
    have hcrit2 : ∏ k ∈ S₂, ((k + 1 : ℤ) + (r₀ - (q : ℤ) * T)) = (5 : ℤ) ^ (M * j) * seg jF (1 - a_int - T) := by
      rw [hS2_bij]
      have hterm : ∏ l ∈ range j, (((b' + l * q - 1 : ℕ) + 1 : ℤ) + (r₀ - (q : ℤ) * T)) =
          ∏ l ∈ range j, ((q : ℤ) * (1 - a_int - T + (l : ℤ))) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hle := (range_mod_count_succ_bij n q b' hq0 hb'_pos hb'_lt l).mp (mem_range.mp hl)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b' + l * q)]
        push_cast
        linarith [hqa']
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        show (q : ℤ) ^ j = (5 : ℤ) ^ (M * j) by simp [q, pow_mul]]
      congr 1
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with hj0 | hj1 | hj2
      · simp [seg, jF, hj0]
      · simp [seg, jF, hj1, Finset.prod_range_one]
      · simp [seg, jF, hj2, Finset.prod_range_succ, Finset.prod_range_one, add_assoc]
    have hnc1 : ∏ k ∈ S₁', ((k + 1 : ℤ) - (r₀ - (q : ℤ) * T)) =
        (5 : ℤ) ^ (∑ k ∈ S₁', d₁ k) * f T := by
      rw [← pow_five_sum_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k hk
      have hkr : k ∈ range n := (mem_filter.mp hk).1
      have hdle : d₁ k ≤ M := (hfac_bound k hkr).1.2
      have hpow : (5 : ℤ) ^ (d₁ k) * (5 : ℤ) ^ (M - d₁ k) = (q : ℤ) := by
        rw [← pow_add, Nat.add_sub_cancel' hdle]
        simp [q]
      calc
        (k + 1 : ℤ) - (r₀ - (q : ℤ) * T) = ((k + 1 : ℤ) - r₀) + (q : ℤ) * T := by ring
        _ = (5 : ℤ) ^ (d₁ k) * u₁ k + (5 : ℤ) ^ (d₁ k) * (5 : ℤ) ^ (M - d₁ k) * T := by rw [hu₁_mul k, hpow]
        _ = (5 : ℤ) ^ (d₁ k) * (u₁ k + (5 : ℤ) ^ (M - d₁ k) * T) := by ring
    have hnc2 : ∏ k ∈ S₂', ((k + 1 : ℤ) + (r₀ - (q : ℤ) * T)) =
        (5 : ℤ) ^ (∑ k ∈ S₂', d₂ k) * ∏ k ∈ S₂', (u₂ k - (5 : ℤ) ^ (M - d₂ k) * T) := by
      rw [← pow_five_sum_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k hk
      have hkr : k ∈ range n := (mem_filter.mp hk).1
      have hdle : d₂ k ≤ M := (hfac_bound k hkr).2.2
      have hpow : (5 : ℤ) ^ (d₂ k) * (5 : ℤ) ^ (M - d₂ k) = (q : ℤ) := by
        rw [← pow_add, Nat.add_sub_cancel' hdle]
        simp [q]
      calc
        (k + 1 : ℤ) + (r₀ - (q : ℤ) * T) = ((k + 1 : ℤ) + r₀) - (q : ℤ) * T := by ring
        _ = (5 : ℤ) ^ (d₂ k) * u₂ k - (5 : ℤ) ^ (d₂ k) * (5 : ℤ) ^ (M - d₂ k) * T := by rw [hu₂_mul k, hpow]
        _ = (5 : ℤ) ^ (d₂ k) * (u₂ k - (5 : ℤ) ^ (M - d₂ k) * T) := by ring
    have hexp1 : M * i + ∑ k ∈ S₁', d₁ k = h := by
      have hpart := Finset.sum_filter_add_sum_filter_not (range n) (fun k => k ∈ S₁) d₁
      have hS1_sum : ∑ k ∈ (range n).filter (fun k => k ∈ S₁), d₁ k = M * i := by
        have hsub : (range n).filter (fun k => k ∈ S₁) = S₁ := by
          ext k; simp only [mem_filter, and_iff_right_iff_imp]; intro hk; exact (mem_filter.mp hk).1
        rw [hsub]
        calc
          ∑ k ∈ S₁, d₁ k = ∑ _k ∈ S₁, M := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (hS1_iff k (mem_filter.mp hk).1).mp hk
          _ = M * i := by simp [hi_card, mul_comm]
      have hS1'_sum : (range n).filter (fun k => ¬ k ∈ S₁) = S₁' := rfl
      rw [hS1_sum, hS1'_sum, hsum_d1] at hpart
      exact hpart
    have hexp2 : M * j + ∑ k ∈ S₂', d₂ k = h := by
      have hpart := Finset.sum_filter_add_sum_filter_not (range n) (fun k => k ∈ S₂) d₂
      have hS2_sum : ∑ k ∈ (range n).filter (fun k => k ∈ S₂), d₂ k = M * j := by
        have hsub : (range n).filter (fun k => k ∈ S₂) = S₂ := by
          ext k; simp only [mem_filter, and_iff_right_iff_imp]; intro hk; exact (mem_filter.mp hk).1
        rw [hsub]
        calc
          ∑ k ∈ S₂, d₂ k = ∑ _k ∈ S₂, M := by
            apply Finset.sum_congr rfl
            intro k hk
            exact (hS2_iff k (mem_filter.mp hk).1).mp hk
          _ = M * j := by simp [hj_card, mul_comm]
      have hS2'_sum : (range n).filter (fun k => ¬ k ∈ S₂) = S₂' := rfl
      rw [hS2_sum, hS2'_sum, hsum_d2] at hpart
      exact hpart
    dsimp only [F, G]
    rw [hsplit1, hsplit2, hcrit1, hcrit2, hnc1, hnc2]
    calc
      (5 : ℤ) ^ (M * i) * seg iF (a_int + T) * ((5 : ℤ) ^ (∑ k ∈ S₁', d₁ k) * f T) -
          (-1 : ℤ) ^ n * ((5 : ℤ) ^ (M * j) * seg jF (1 - a_int - T) *
            ((5 : ℤ) ^ (∑ k ∈ S₂', d₂ k) * ∏ k ∈ S₂', (u₂ k - (5 : ℤ) ^ (M - d₂ k) * T)))
          = (5 : ℤ) ^ (M * i + ∑ k ∈ S₁', d₁ k) * (f T * seg iF (a_int + T)) -
            (5 : ℤ) ^ (M * j + ∑ k ∈ S₂', d₂ k) * (g T * seg jF (1 - a_int - T)) := by
              dsimp only [g]
              rw [pow_add, pow_add]
              ring
      _ = (5 : ℤ) ^ h * (f T * seg iF (a_int + T) - g T * seg jF (1 - a_int - T)) := by
            rw [hexp1, hexp2]; ring
  -- Now verify `(5 : ℤ) ^ e ∣ G 0` and apply `local_isometry` on `ℤ`
  have he_dvd_G0 : (5 : ℤ) ^ e ∣ G 0 := by
    have hzmod := zmod_prod_eq_coords n K r₀ hr₀
    set Z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
    have hF_mod : ((F r₀ - (-r₀) ^ n * (2 * r₀ * Z.im) : ℤ) : ZMod (5 ^ (K + 1))) = 0 := by
      dsimp only [F]
      push_cast
      rw [hzmod.1, hzmod.2]
      ring
    have hF_diff : (5 : ℤ) ^ (K + 1) ∣ F r₀ - (-r₀) ^ n * (2 * r₀ * Z.im) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ (K + 1))).mp hF_mod
      simpa only [Nat.cast_pow] using this
    have hZ_dvd : (5 : ℤ) ^ (h + e) ∣ Z.im :=
      (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) _ _).mpr (Or.inr hz.2.2.2.le)
    have hF_dvd : (5 : ℤ) ^ (h + e) ∣ F r₀ := by
      have h1 := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h + e ≤ K + 1)) hF_diff
      have h2 := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hZ_dvd _) ((-r₀) ^ n)
      simpa only [sub_add_cancel] using dvd_add h1 h2
    have hFeq0 : F r₀ = (5 : ℤ) ^ h * G 0 := by simpa using hF_eq 0
    rw [hFeq0, pow_add] at hF_dvd
    obtain ⟨c, hc⟩ := hF_dvd
    exact ⟨c, mul_left_cancel₀ (by positivity : (5 : ℤ) ^ h ≠ 0) (by linear_combination hc)⟩
  let ρ : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  have hf_slope : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, f x - f y = (x - y) * w ∧ ρ w = 0 := by
    apply flat_product ρ S₁' u₁ (fun k => (5 : ℤ) ^ (M - d₁ k))
    intro k hk
    have hkr := (mem_filter.mp hk).1
    have hne : d₁ k ≠ M := fun heq => (mem_filter.mp hk).2 ((hS1_iff k hkr).mpr heq)
    have hlt : d₁ k < M := lt_of_le_of_ne (hfac_bound k hkr).1.2 hne
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ M - d₁ k), pow_add, pow_one]
    simp [ρ]
  have hg_slope : ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, g x - g y = (x - y) * w ∧ ρ w = 0 := by
    have hprod := flat_product ρ S₂' u₂ (fun k => -(5 : ℤ) ^ (M - d₂ k)) (by
      intro k hk
      have hkr := (mem_filter.mp hk).1
      have hne : d₂ k ≠ M := fun heq => (mem_filter.mp hk).2 ((hS2_iff k hkr).mpr heq)
      have hlt : d₂ k < M := lt_of_le_of_ne (hfac_bound k hkr).2.2 hne
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ M - d₂ k), pow_add, pow_one]
      simp [ρ])
    intro x y hx hy
    obtain ⟨w, hw, hw'⟩ := hprod x y hx hy
    refine ⟨(-1 : ℤ) ^ n * w, ?_, ?_⟩
    · dsimp only [g]
      have hsub : ∀ k ∈ S₂', u₂ k - (5 : ℤ) ^ (M - d₂ k) * x = u₂ k + (-(5 : ℤ) ^ (M - d₂ k)) * x :=
        fun _ _ => by ring
      have hsub' : ∀ k ∈ S₂', u₂ k - (5 : ℤ) ^ (M - d₂ k) * y = u₂ k + (-(5 : ℤ) ^ (M - d₂ k)) * y :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl hsub, Finset.prod_congr rfl hsub']
      linear_combination (-1 : ℤ) ^ n * hw
    · simp [ρ, hw']
  have hG0_zmod : ρ (G 0) = 0 := by
    have h5G0 : (5 : ℤ) ∣ G 0 := dvd_trans (pow_dvd_pow (5 : ℤ) he_pos) he_dvd_G0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (G 0) 5).mpr h5G0
  have htie : ρ (f 0 * seg iF a_int) = ρ (g 0 * seg jF (1 - a_int)) := by
    have h : G 0 = f 0 * seg iF a_int - g 0 * seg jF (1 - a_int) := by simp [G]
    have h0 := congrArg ρ h
    rw [hG0_zmod, map_sub] at h0
    exact (sub_eq_zero.mp h0.symm)
  have hne : ρ (f 0 * seg iF a_int) ≠ 0 := by
    rw [map_mul]
    apply mul_ne_zero
    · dsimp only [f]
      simp only [mul_zero, add_zero, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      intro h5
      exact hu₁_ndvd k (mem_filter.mp hk).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd (u₁ k) 5).mp h5)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with hi0 | hi1 | hi2
      · simp [seg, iF, hi0]
      · simp only [seg, iF, hi1, Fin.mk_one, one_ne_zero, ↓reduceIte]
        intro h5
        exact hbr1 0 (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5)
      · have hne0 : (a_int : ZMod 5) ≠ 0 :=
          fun h5 => hbr1 0 (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5)
        have hne1 : ((a_int + 1 : ℤ) : ZMod 5) ≠ 0 :=
          fun h5 => hbr1 1 (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast at h5 ⊢; exact h5))
        simp only [seg, iF, hi2]
        rw [show (⟨2, hi3⟩ : Fin 3) = 0 ↔ False by decide,
          show (⟨2, hi3⟩ : Fin 3) = 1 ↔ False by decide]
        simp only [↓reduceIte, map_mul]
        exact mul_ne_zero hne0 (by push_cast at hne1 ⊢; exact hne1)
  obtain ⟨D, hD_ne, hG_iso⟩ := local_isometry ρ f g hf_slope hg_slope iF jF a_int hij_pos hij_le hji_le htie hne
  -- Hensel iteration on `G` to construct `T_seq t` with `5 ∣ T_seq t` and `5^(t+1) ∣ G (T_seq t)`
  let nextT : ∀ t : ℕ, {T : ℤ // (5 : ℤ) ∣ T ∧ (5 : ℤ) ^ (t + 1) ∣ G T} →
      {T : ℤ // (5 : ℤ) ∣ T ∧ (5 : ℤ) ^ (t + 2) ∣ G T} := by
    intro t ⟨T, h5T, c, hc⟩
    let d : ℤ := (((-(c : ZMod 5) / D).val : ℕ) : ℤ)
    let T' : ℤ := T + (5 : ℤ) ^ (t + 1) * d
    have h5T' : (5 : ℤ) ∣ T' :=
      dvd_add h5T (dvd_mul_of_dvd_left (dvd_pow_self (5 : ℤ) (Nat.succ_ne_zero t)) d)
    obtain ⟨w, hw, hw'⟩ := hG_iso T' T ((ZMod.intCast_zmod_eq_zero_iff_dvd T' 5).mpr h5T')
      ((ZMod.intCast_zmod_eq_zero_iff_dvd T 5).mpr h5T)
    have h5cw : (5 : ℤ) ∣ c + d * w := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd_eq : (d : ZMod 5) = -(c : ZMod 5) / D := by
        dsimp only [d]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      push_cast
      rw [hd_eq, hw', div_mul_cancel₀ _ hD_ne, add_neg_cancel]
    obtain ⟨m, hm⟩ := h5cw
    refine ⟨T', h5T', m, ?_⟩
    calc
      G T' = G T + (T' - T) * w := by linarith [hw]
      _ = (5 : ℤ) ^ (t + 1) * (c + d * w) := by dsimp only [T']; rw [hc]; ring
      _ = (5 : ℤ) ^ (t + 2) * m := by rw [hm, pow_succ]; ring
  let T_seq : ∀ t : ℕ, {T : ℤ // (5 : ℤ) ∣ T ∧ (5 : ℤ) ^ (t + 1) ∣ G T} :=
    Nat.rec ⟨0, dvd_zero 5, dvd_trans (pow_dvd_pow (5 : ℤ) he_pos) he_dvd_G0⟩ nextT
  let T : ℤ := (T_seq K).1
  have h5T : (5 : ℤ) ∣ T := (T_seq K).2.1
  have hGT : (5 : ℤ) ^ (K + 1) ∣ G T := (T_seq K).2.2
  refine ⟨r₀ - (q : ℤ) * T, ?_, ?_, ?_⟩
  · -- `(5 : ℤ) ^ (M + e) ∣ r₀ - (r₀ - q * T)`
    obtain ⟨w, hw, hw'⟩ := hG_iso 0 T (map_zero ρ) ((ZMod.intCast_zmod_eq_zero_iff_dvd T 5).mpr h5T)
    have hnw : ¬ (5 : ℤ) ∣ w := fun h5 => hD_ne (hw' ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mpr h5)
    have he_dvd_Tw : (5 : ℤ) ^ e ∣ (-T) * w := by
      rw [← hw]
      exact dvd_sub he_dvd_G0 (dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : e ≤ K + 1)) hGT)
    have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have he_dvd_T : (5 : ℤ) ^ e ∣ T := by
      simpa using hp5.pow_dvd_of_dvd_mul_left e hnw he_dvd_Tw
    rw [sub_sub_cancel, pow_add]
    exact mul_dvd_mul_left (q : ℤ) he_dvd_T
  · -- `(5 : ℤ) ^ (h + K + 1) ∣ F (r₀ - q * T)`
    rw [hF_eq T, show h + K + 1 = h + (K + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ hGT
  · -- Uniqueness
    intro b hb1 hbF
    obtain ⟨u, hu⟩ := hb1
    have hb_eq : b = r₀ - (q : ℤ) * (5 * u) := by
      rw [show (5 : ℤ) ^ (M + 1) = (q : ℤ) * 5 by simp [q, pow_succ]] at hu
      linarith
    have h5Tb : (5 : ℤ) ∣ 5 * u := dvd_mul_right 5 u
    have hGTb : (5 : ℤ) ^ (K + 1) ∣ G (5 * u) := by
      rw [hb_eq, hF_eq (5 * u), show h + K + 1 = h + (K + 1) by omega, pow_add] at hbF
      obtain ⟨c, hc⟩ := hbF
      exact ⟨c, mul_left_cancel₀ (by positivity : (5 : ℤ) ^ h ≠ 0) (by linear_combination hc)⟩
    obtain ⟨w, hw, hw'⟩ := hG_iso T (5 * u) ((ZMod.intCast_zmod_eq_zero_iff_dvd T 5).mpr h5T)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (5 * u) 5).mpr h5Tb)
    have hnw : ¬ (5 : ℤ) ∣ w := fun h5 => hD_ne (hw' ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mpr h5)
    have hK_dvd_Tw : (5 : ℤ) ^ (K + 1) ∣ (T - 5 * u) * w := by
      rw [← hw]
      exact dvd_sub hGT hGTb
    have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hK_dvd_T : (5 : ℤ) ^ (K + 1) ∣ T - 5 * u :=
      hp5.pow_dvd_of_dvd_mul_left (K + 1) hnw hK_dvd_Tw
    have hdiff : (r₀ - (q : ℤ) * T) - b = -((q : ℤ) * (T - 5 * u)) := by rw [hb_eq]; ring
    rw [hdiff, show M + K + 1 = M + (K + 1) by omega, pow_add]
    exact dvd_neg.mpr (mul_dvd_mul_left (q : ℤ) hK_dvd_T)

end Helpers

/-! ### Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 A B D E ha hb hd he hstep p hp hmod δ hδ
  have hp2 := hp.two_le
  rcases (by omega : p = 5 ∨ 5 < p) with rfl | hgt5
  · -- Case `p = 5`: construct `r : ℤ_[5]` with `r^2 = -1`, then apply `h1` via Hensel lifting
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨r_seq, hr_seq⟩ := hensel_neg_one_seq
    have hr_cauchy (k : ℕ) : (5 : ℤ) ^ (k + 1) ∣ (r_seq (k + 1) : ℤ) - (r_seq k : ℤ) := by
      obtain ⟨x, hx⟩ := (hr_seq k).2
      exact ⟨(x : ℤ), by push_cast [hx]; ring⟩
    obtain ⟨r, hr_lim⟩ := padicInt_cauchy_of_dvd (fun k => (r_seq k : ℤ)) hr_cauchy
    have hr_sq : r ^ 2 = -1 := by
      have hlim_sq : Tendsto (fun k => ((r_seq k : ℤ) ^ 2 + 1 : ℤ_[5])) atTop (𝓝 (r ^ 2 + 1)) := by
        simpa using (hr_lim.pow 2).add tendsto_const_nhds
      have hlim_zero : Tendsto (fun k => (((r_seq k : ℤ) ^ 2 + 1 : ℤ) : ℤ_[5])) atTop (𝓝 0) :=
        padicInt_tendsto_zero_of_dvd (fun k => (r_seq k : ℤ) ^ 2 + 1)
          (fun k => by exact_mod_cast (hr_seq k).1)
      have hlim_sq' : Tendsto (fun k => (((r_seq k : ℤ) ^ 2 + 1 : ℤ) : ℤ_[5])) atTop (𝓝 (r ^ 2 + 1)) := by
        simpa using hlim_sq
      exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique hlim_sq' hlim_zero)
    have hsep := h1 r hr_sq δ hδ
    filter_upwards [hsep, eventually_ge_atTop 5] with n hsep_n hn5
    cases n with
    | zero => omega
    | succ j =>
      let m := (range (j + 2)).sup (fun k => padicValNat 5 (1 + k ^ 2))
      change ((5 : ℚ) - 1) * (padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den : ℚ)
        ≤ δ * ((j + 1 : ℕ) : ℚ)
      have hall (k : ℕ) (hk : k ≤ j + 1) : padicValNat 5 (1 + k ^ 2) ≤ m :=
        Finset.le_sup (f := fun k => padicValNat 5 (1 + k ^ 2)) (mem_range.mpr (by omega))
      by_cases hbzero : B (j + 1) = 0
      · rw [hbzero, div_zero]
        simp only [show (0 : ℚ).den = 1 by rfl, padicValNat.one, Nat.cast_zero, mul_zero]
        positivity
      have hdepth := OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1.derivative_depth_at_scale
        5 m j hall A B D E hd he hstep hbzero
      have hle_e : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den ≤
          padicValNat 5 (A (j + 1) / B (j + 1)).den := by
        simpa only [Nat.cast_ofNat] using (hdepth.le.trans (Nat.sub_le _ _))
      by_cases he0 : padicValNat 5 (A (j + 1) / B (j + 1)).den = 0
      · have h0 : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den = 0 := by omega
        rw [h0]
        simp only [Nat.cast_zero, mul_zero]
        positivity
      have he_pos : 0 < padicValNat 5 (A (j + 1) / B (j + 1)).den := Nat.pos_of_ne_zero he0
      have hcoords := coords_eq_gaussianInt A B ha hb (fun k => ⟨(hstep k).1, (hstep k).2.1⟩) (j + 1)
      let Z := ∏ k ∈ range (j + 2), (⟨1, (k : ℤ)⟩ : GaussianInt)
      have hAB_eq : A (j + 1) / B (j + 1) = (Z.re : ℚ) / (Z.im : ℚ) := by
        rw [hcoords.1, hcoords.2]
      rw [hAB_eq] at he_pos
      obtain ⟨hZre, hZim, hlt_val, he_eq⟩ := padicValNat_int_div_den_pos 5 he_pos
      let h := padicValInt 5 Z.re
      let e := padicValNat 5 ((Z.re : ℚ) / (Z.im : ℚ)).den
      have hZ_info : Z.re ≠ 0 ∧ Z.im ≠ 0 ∧ padicValInt 5 Z.re = h ∧ padicValInt 5 Z.im = h + e :=
        ⟨hZre, hZim, rfl, by dsimp [h, e]; omega⟩
      have he_pos' : 0 < e := he_pos
      -- Build the coherent Hensel sequence `a_seq k` approximating a root `α` of `F_{j+1}`
      let off := h + m + e
      have hlocal (k : ℕ) := critical_hensel_local (j + 1) hn5 h e he_pos' hZ_info
        (off + k) (by omega) (by change m ≤ off + k; omega)
        (r_seq (off + k) : ℤ) (Int.natCast_nonneg _)
        (by exact_mod_cast (hr_seq (off + k)).1)
      let a_seq (k : ℕ) : ℤ := (hlocal k).choose
      have ha_prop (k : ℕ) := (hlocal k).choose_spec
      have ha_cauchy (k : ℕ) : (5 : ℤ) ^ (k + 1) ∣ a_seq (k + 1) - a_seq k := by
        have hstep_r : (5 : ℤ) ^ (off + k + 1) ∣ (r_seq (off + k + 1) : ℤ) - (r_seq (off + k) : ℤ) := by
          obtain ⟨x, hx⟩ := (hr_seq (off + k)).2
          exact ⟨(x : ℤ), by push_cast [hx]; ring⟩
        have hm1 : (5 : ℤ) ^ (m + 1) ∣ (r_seq (off + k) : ℤ) - a_seq (k + 1) := by
          have h1' : (5 : ℤ) ^ (m + 1) ∣ (r_seq (off + k + 1) : ℤ) - a_seq (k + 1) :=
            dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : m + 1 ≤ m + e)) (ha_prop (k + 1)).1
          have h2' : (5 : ℤ) ^ (m + 1) ∣ (r_seq (off + k + 1) : ℤ) - (r_seq (off + k) : ℤ) :=
            dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : m + 1 ≤ off + k + 1)) hstep_r
          simpa only [sub_sub_sub_cancel_left] using dvd_sub h1' h2'
        have hF1 : (5 : ℤ) ^ (h + (off + k) + 1) ∣
            (∏ l ∈ range (j + 1), ((l + 1 : ℤ) - a_seq (k + 1))) -
              (-1 : ℤ) ^ (j + 1) * (∏ l ∈ range (j + 1), ((l + 1 : ℤ) + a_seq (k + 1))) :=
          dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : h + (off + k) + 1 ≤ h + (off + (k + 1)) + 1))
            (ha_prop (k + 1)).2.1
        have huniq := (ha_prop k).2.2 (a_seq (k + 1)) hm1 hF1
        exact dvd_neg.mp (by
          simpa using dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k + 1 ≤ m + (off + k) + 1)) huniq)
      obtain ⟨α, hα_lim⟩ := padicInt_cauchy_of_dvd a_seq ha_cauchy
      have hα_root :
          (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) - α)) =
            (-1 : ℤ_[5]) ^ (j + 1) * (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) + α)) := by
        let F_Z5 (x : ℤ_[5]) : ℤ_[5] :=
          (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) - x)) -
            (-1 : ℤ_[5]) ^ (j + 1) * (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) + x))
        have hcont : Continuous F_Z5 := by
          apply Continuous.sub
          · exact continuous_finset_prod _ (fun k _ => continuous_const.sub continuous_id)
          · exact continuous_const.mul
              (continuous_finset_prod _ (fun k _ => continuous_const.add continuous_id))
        have hlim1 : Tendsto (fun k => F_Z5 (a_seq k : ℤ_[5])) atTop (𝓝 (F_Z5 α)) :=
          (hcont.tendsto α).comp hα_lim
        have hlim0 : Tendsto (fun k => F_Z5 (a_seq k : ℤ_[5])) atTop (𝓝 0) := by
          have heq : (fun k => F_Z5 (a_seq k : ℤ_[5])) =
              fun k => (((∏ l ∈ range (j + 1), ((l + 1 : ℤ) - a_seq k)) -
                (-1 : ℤ) ^ (j + 1) * (∏ l ∈ range (j + 1), ((l + 1 : ℤ) + a_seq k)) : ℤ) : ℤ_[5]) := by
            funext k
            dsimp only [F_Z5]
            push_cast
            rfl
          rw [heq]
          apply padicInt_tendsto_zero_of_dvd
          intro k
          exact dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k + 1 ≤ h + (off + k) + 1))
            (ha_prop k).2.1
        exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
      have hr_diff_cauchy (k : ℕ) :
          (5 : ℤ) ^ (k + 1) ∣ ((r_seq (off + (k + 1)) : ℤ) - a_seq (k + 1)) -
            ((r_seq (off + k) : ℤ) - a_seq k) := by
        have h1' : (5 : ℤ) ^ (k + 1) ∣ (r_seq (off + k + 1) : ℤ) - (r_seq (off + k) : ℤ) :=
          dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : k + 1 ≤ off + k + 1))
            (by obtain ⟨x, hx⟩ := (hr_seq (off + k)).2; exact ⟨(x : ℤ), by push_cast [hx]; ring⟩)
        have heq : ((r_seq (off + (k + 1)) : ℤ) - a_seq (k + 1)) - ((r_seq (off + k) : ℤ) - a_seq k) =
            ((r_seq (off + k + 1) : ℤ) - (r_seq (off + k) : ℤ)) - (a_seq (k + 1) - a_seq k) := by ring
        rw [heq]
        exact dvd_sub h1' (ha_cauchy k)
      have hdiff_lim : Tendsto (fun k => (((r_seq (off + k) : ℤ) - a_seq k : ℤ) : ℤ_[5]))
          atTop (𝓝 (r - α)) := by
        have h1' : Tendsto (fun k => ((r_seq (off + k) : ℤ) : ℤ_[5])) atTop (𝓝 r) :=
          hr_lim.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
        simpa using h1'.sub hα_lim
      have hme_dvd : (5 : ℤ_[5]) ^ (m + e) ∣ r - α :=
        padicInt_dvd_of_seq_dvd (fun k => (r_seq (off + k) : ℤ) - a_seq k) hr_diff_cauchy
          (r - α) hdiff_lim (m + e) (m + e) le_rfl
          (dvd_trans (pow_dvd_pow (5 : ℤ) le_rfl) (ha_prop (m + e)).1)
      have hm1_dvd : (5 : ℤ_[5]) ^ (m + 1) ∣ r - α :=
        dvd_trans (pow_dvd_pow (5 : ℤ_[5]) (by omega : m + 1 ≤ m + e)) hme_dvd
      obtain ⟨L, hL_bound, hL_ndvd⟩ := hsep_n hZim α hα_root hm1_dvd
      have he_le_L : e ≤ L := by
        by_contra! hgt
        exact hL_ndvd (dvd_trans (pow_dvd_pow (5 : ℤ_[5]) (by omega : m + L + 1 ≤ m + e)) hme_dvd)
      have hfinal : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den ≤ L := by
        rw [hAB_eq] at hle_e
        exact le_trans hle_e he_le_L
      calc
        ((5 : ℚ) - 1) * (padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den : ℚ)
            ≤ 4 * (L : ℚ) := by
              rw [show (5 : ℚ) - 1 = 4 by norm_num]
              exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfinal) (by norm_num)
        _ ≤ δ * ((j + 1 : ℕ) : ℚ) := hL_bound
  · -- Case `5 < p`
    exact h2 A B D E ha hb hd he hstep p hp hmod hgt5 δ hδ

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1_H2_R1
