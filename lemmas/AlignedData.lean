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

section helpers

variable {p : ℕ} [Fact p.Prime]

lemma pnat_ne_zero : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

/-- If `p^(e+1)` does not divide `y` then `y` divides `p^e`. -/
lemma dvd_pow_of_not_dvd {y : ℤ_[p]} {e : ℕ} (h : ¬ (p : ℤ_[p]) ^ (e + 1) ∣ y) :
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
  obtain ⟨w, hw⟩ := dvd_pow_of_not_dvd h
  refine ⟨-2 * w, ?_⟩
  push_cast
  linear_combination (-2 * (p : ℤ_[p])) * hw

lemma term_sum_aux (m' q : ℕ) (hq : q = p ^ (m' + 1)) (a : ℤ_[p])
    (h : ¬ (p : ℤ_[p]) ^ (m' + 1) ∣ a) :
    ∃ z : ℤ_[p], (q : ℚ_[p]) * (a : ℚ_[p])⁻¹ = (p : ℚ_[p]) * (z : ℚ_[p]) := by
  subst hq
  obtain ⟨w, hw⟩ := dvd_pow_of_not_dvd h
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

end A105751
