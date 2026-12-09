import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1
import Mathlib

-- Credit: @skjain-dev

/-! ## Splitting the scaled rational-sum estimate at p = 5

The first hypothesis of reduction `R1.H3.R2.H2.R1` asks for sublinear
`p`-adic valuation of the numerator of `p^m * ∑ k ≤ n, k/(1+k^2)` for all
split primes `p ≡ 1 (mod 4)`.

This reduction separates `p = 5` from `5 < p` and proves the `p = 5` case in
full: for every `n ≥ 2`, the `5`-adic valuation of `(5^m * s_n).num` is zero.
Indeed, after clearing the `5`-free parts of `1 + k^2`, only the critical
indices with `5^m ∣ 1 + k^2` survive modulo `5`. Lifting `r^2 ≡ -1 (mod 5^(m+1))`
reduces `2 * 5^m * s_n (mod 5)` to a short consecutive alternating harmonic sum
of length `i + j ≤ 4` with `|i - j| ≤ 1`, which never vanishes in `ZMod 5`.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1_H1_R1

open Finset Filter

private lemma hensel_neg_one_succ (k : ℕ) : ∃ r : ℕ, 5 ^ (k + 1) ∣ r ^ 2 + 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction k with
  | zero => exact ⟨2, by norm_num⟩
  | succ k ih =>
    obtain ⟨r, c, hc⟩ := ih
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
      rw [hxv, ← mul_assoc, mul_div_cancel₀ _ h2r, neg_add_cancel]
    obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff (2 * r * x + c) 5).mp (by simpa using hx)
    refine ⟨r + x * 5 ^ (k + 1), d + x ^ 2 * 5 ^ k, ?_⟩
    have hpow : 5 ^ (k + 1 + 1) = 5 ^ (k + 1) * 5 := pow_succ 5 (k + 1)
    have hpow2 : (5 ^ (k + 1)) ^ 2 = 5 ^ (k + 1 + 1) * 5 ^ k := by
      rw [← pow_mul, ← pow_add, show (k + 1) * 2 = k + 1 + 1 + k by omega]
    calc
      (r + x * 5 ^ (k + 1)) ^ 2 + 1
          = (r ^ 2 + 1) + 2 * r * x * 5 ^ (k + 1) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by ring
      _ = 5 ^ (k + 1) * (2 * r * x + c) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by rw [hc]; ring
      _ = 5 ^ (k + 1) * (5 * d) + x ^ 2 * (5 ^ (k + 1 + 1) * 5 ^ k) := by rw [hd, hpow2]
      _ = 5 ^ (k + 1 + 1) * (d + x ^ 2 * 5 ^ k) := by rw [hpow]; ring

private lemma critical_table_five (i j : Fin 5) (α : ZMod 5)
    (hpos : 0 < i.val + j.val) (hle : i.val + j.val ≤ 4)
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1)
    (h1 : ∀ l : Fin 5, l.val < i.val → α + (l.val : ZMod 5) ≠ 0)
    (h2 : ∀ l : Fin 5, l.val < j.val → α - 1 - (l.val : ZMod 5) ≠ 0) :
    (∑ l ∈ range i.val, (α + (l : ZMod 5))⁻¹) -
      (∑ l ∈ range j.val, (α - 1 - (l : ZMod 5))⁻¹) ≠ 0 := by
  have hsum_eq (m : ℕ) (hm : m ≤ 2) (f : ℕ → ZMod 5) :
      ∑ l ∈ range m, f l = if m = 0 then 0 else if m = 1 then f 0 else f 0 + f 1 := by
    rcases m with _ | _ | _ | m'
    · simp
    · simp
    · simp [Finset.sum_range_succ]
    · omega
  rw [hsum_eq i.val (by omega), hsum_eq j.val (by omega)]
  revert i j α hpos hle hij hji h1 h2
  decide +kernel

private lemma mod_pow_five_roots {m r k : ℕ} (hm : 1 ≤ m) (hr : 5 ^ (m + 1) ∣ r ^ 2 + 1) :
    5 ^ m ∣ 1 + k ^ 2 ↔ k % 5 ^ m = r % 5 ^ m ∨ k % 5 ^ m = 5 ^ m - r % 5 ^ m := by
  let q := 5 ^ m
  let b := r % q
  have hq0 : 0 < q := by positivity
  have h5q : 5 ∣ q := dvd_pow_self 5 (by omega)
  have hqr : q ∣ r ^ 2 + 1 := dvd_trans (pow_dvd_pow 5 (Nat.le_succ m)) hr
  have hnr : ¬ 5 ∣ r := by
    intro h
    have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans h5q hqr
    have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
    omega
  have hb_lt : b < q := Nat.mod_lt r hq0
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    exact hnr (dvd_trans h5q (Nat.dvd_of_mod_eq_zero hb0))
  have hb'_lt : q - b < q := by omega
  have hbz : (b : ZMod q) = (r : ZMod q) := (ZMod.natCast_mod r q)
  have hb'z : ((q - b : ℕ) : ZMod q) = -(r : ZMod q) := by
    have hsum : b + (q - b) = q := by omega
    have hz : ((b + (q - b) : ℕ) : ZMod q) = 0 := by rw [hsum]; simp
    push_cast at hz
    rw [hbz] at hz
    exact eq_neg_of_add_eq_zero_right hz
  constructor
  · intro hk
    have hpz : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hkz : (5 : ℤ) ^ m ∣ 1 + (k : ℤ) ^ 2 := by exact_mod_cast hk
    have hrz : (5 : ℤ) ^ m ∣ 1 + (r : ℤ) ^ 2 := by
      have hqr' : 5 ^ m ∣ 1 + r ^ 2 := by rw [Nat.add_comm]; exact hqr
      exact_mod_cast hqr'
    have hprod : (5 : ℤ) ^ m ∣ ((k : ℤ) - r) * ((k : ℤ) + r) := by
      rw [show ((k : ℤ) - r) * ((k : ℤ) + r) = (1 + (k : ℤ) ^ 2) - (1 + (r : ℤ) ^ 2) by ring]
      exact dvd_sub hkz hrz
    have hpr : ¬ (5 : ℤ) ∣ (r : ℤ) := by exact_mod_cast hnr
    have hpTwo : ¬ (5 : ℤ) ∣ (2 : ℤ) := by decide
    have not_both (hsub : (5 : ℤ) ∣ (k : ℤ) - r) (hadd : (5 : ℤ) ∣ (k : ℤ) + r) : False := by
      have htwoR : (5 : ℤ) ∣ 2 * (r : ℤ) := by
        rw [show (2 : ℤ) * r = ((k : ℤ) + r) - ((k : ℤ) - r) by ring]
        exact dvd_sub hadd hsub
      exact (hpz.dvd_or_dvd htwoR).elim hpTwo hpr
    have hqZ : (q : ℤ) = (5 : ℤ) ^ m := Nat.cast_pow 5 m
    by_cases hsub : (5 : ℤ) ∣ (k : ℤ) - r
    · left
      have hdvd := hpz.pow_dvd_of_dvd_mul_right m (not_both hsub) hprod
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) - r) q).mpr (hqZ ▸ hdvd)
      push_cast at hzero
      have hkz' : (k : ZMod q) = (r : ZMod q) := sub_eq_zero.mp hzero
      rw [← hbz] at hkz'
      have hmod := (ZMod.natCast_eq_natCast_iff' k b q).mp hkz'
      rwa [Nat.mod_eq_of_lt hb_lt] at hmod
    · right
      have hdvd := hpz.pow_dvd_of_dvd_mul_left m hsub hprod
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) + r) q).mpr (hqZ ▸ hdvd)
      push_cast at hzero
      have hkz' : (k : ZMod q) = -(r : ZMod q) := eq_neg_of_add_eq_zero_left hzero
      rw [← hb'z] at hkz'
      have hmod := (ZMod.natCast_eq_natCast_iff' k (q - b) q).mp hkz'
      rwa [Nat.mod_eq_of_lt hb'_lt] at hmod
  · intro h
    have hsq : ((1 + k ^ 2 : ℕ) : ZMod q) = 0 := by
      have hrz : ((1 + r ^ 2 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + r ^ 2) q).mpr (by rw [Nat.add_comm]; exact hqr)
      rcases h with hk | hk
      · have hkz : (k : ZMod q) = (r : ZMod q) := by
          rw [← ZMod.natCast_mod k q, hk, ZMod.natCast_mod]
        push_cast
        rw [hkz]
        simpa using hrz
      · have hkz : (k : ZMod q) = -(r : ZMod q) := by
          rw [← ZMod.natCast_mod k q, hk, hb'z]
        push_cast
        rw [hkz, neg_sq]
        simpa using hrz
    exact (ZMod.natCast_eq_zero_iff (1 + k ^ 2) q).mp hsq

private lemma range_mod_count_bij (n q b : ℕ) (hq : 0 < q) (_hb : b < q) :
    ∀ l : ℕ, l < (n + q - b) / q ↔ b + l * q < n + 1 := by
  intro l
  rw [Nat.lt_div_iff_mul_lt hq]
  omega

private lemma sum_five_num_val_zero (n : ℕ) (hn : 2 ≤ n) :
    let m := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    let s := ∑ k ∈ range (n + 1), (k : ℚ) / (1 + (k : ℚ) ^ 2)
    padicValInt 5 ((5 : ℚ) ^ m * s).num = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro m s
  have hm1 : 1 ≤ m := by
    have h2 : padicValNat 5 (1 + 2 ^ 2) ≤ m :=
      Finset.le_sup (f := fun k => padicValNat 5 (1 + k ^ 2)) (mem_range.mpr (by omega))
    have hv2 : padicValNat 5 (1 + 2 ^ 2) = 1 := by
      rw [show 1 + 2 ^ 2 = 5 by norm_num, padicValNat.self (by decide)]
    omega
  let q : ℕ := 5 ^ m
  have hq0 : 0 < q := by positivity
  have h5q : 5 ∣ q := dvd_pow_self 5 (by omega)
  have hq_odd : q % 2 = 1 := by
    have : (5 : ℕ) ^ m % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    exact this
  let v (k : ℕ) : ℕ := padicValNat 5 (1 + k ^ 2)
  let u (k : ℕ) : ℕ := (1 + k ^ 2) / 5 ^ (v k)
  have hvk_le (k : ℕ) (hk : k ∈ range (n + 1)) : v k ≤ m :=
    Finset.le_sup (f := v) hk
  have hdk (k : ℕ) : 1 + k ^ 2 = 5 ^ (v k) * u k := by
    have hdvd : 5 ^ (v k) ∣ 1 + k ^ 2 :=
      (padicValNat_dvd_iff_le (by positivity : 1 + k ^ 2 ≠ 0)).mpr le_rfl
    exact (Nat.mul_div_cancel' hdvd).symm
  have hunk (k : ℕ) : ¬ 5 ∣ u k := by
    intro h
    have hpow : 5 ^ (v k + 1) ∣ 1 + k ^ 2 := by
      rw [hdk k, pow_succ]
      exact mul_dvd_mul_left _ h
    have hle := (padicValNat_dvd_iff_le (by positivity : 1 + k ^ 2 ≠ 0)).mp hpow
    change v k + 1 ≤ v k at hle
    omega
  let U : ℕ := ∏ k ∈ range (n + 1), u k
  have hU_ndvd : ¬ 5 ∣ U := by
    intro h
    obtain ⟨k, hk, hkd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (by decide)) u).mp h
    exact hunk k hkd
  have hU_pos : 0 < U := Finset.prod_pos fun k _ => by
    have := hdk k
    have hpos : 0 < 1 + k ^ 2 := by positivity
    exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at this; omega
  let M : ℕ := ∑ k ∈ range (n + 1), k * 5 ^ (m - v k) * (∏ j ∈ (range (n + 1)).erase k, u j)
  have hfrac : (5 : ℚ) ^ m * s = (M : ℚ) / (U : ℚ) := by
    have hU0 : (U : ℚ) ≠ 0 := by exact_mod_cast hU_pos.ne'
    apply (eq_div_iff hU0).2
    dsimp only [s, M]
    rw [Finset.mul_sum, Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have hu_prod : (∏ j ∈ (range (n + 1)).erase k, (u j : ℚ)) * (u k : ℚ) = (U : ℚ) := by
      dsimp only [U]
      push_cast
      exact Finset.prod_erase_mul (range (n + 1)) (fun j => (u j : ℚ)) hk
    have hle : v k ≤ m := hvk_le k hk
    have hdkq : (1 : ℚ) + (k : ℚ) ^ 2 = (5 : ℚ) ^ (v k) * (u k : ℚ) := by
      exact_mod_cast hdk k
    have hpowm : (5 : ℚ) ^ m = (5 : ℚ) ^ (m - v k) * (5 : ℚ) ^ (v k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h1k : (1 : ℚ) + (k : ℚ) ^ 2 ≠ 0 := by positivity
    have huk0 : (u k : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdkq
      exact h1k hdkq
    rw [← hu_prod]
    field_simp [h1k, huk0]
    rw [hdkq, hpowm]
    ring
  -- Express M mod 5 in terms of the critical indices S = {k ≤ n | v k = m}.
  let S : Finset ℕ := (range (n + 1)).filter (fun k => v k = m)
  have hM_mod5 : (M : ZMod 5) =
      (U : ZMod 5) * ∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5) := by
    rw [Finset.mul_sum]
    dsimp only [M]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hvm : v k = m
    · rw [if_pos hvm, hvm, Nat.sub_self, pow_zero]
      have hu_prod : (u k : ZMod 5) * (∏ j ∈ (range (n + 1)).erase k, (u j : ZMod 5)) = (U : ZMod 5) := by
        dsimp only [U]
        push_cast
        rw [mul_comm]
        exact Finset.prod_erase_mul (range (n + 1)) (fun j => (u j : ZMod 5)) hk
      have hukz : (u k : ZMod 5) ≠ 0 := by
        intro h
        exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
      rw [← hu_prod]
      field_simp [hukz]
    · have hlt : v k < m := lt_of_le_of_ne (hvk_le k hk) hvm
      have h5z : (5 : ZMod 5) = 0 := by decide
      have h5pow : (5 : ZMod 5) ^ (m - v k) = 0 := by
        rw [h5z, zero_pow (by omega)]
      rw [if_neg hvm, h5pow]
      simp
  -- Hensel root r with 5^(m+1) ∣ r^2 + 1
  obtain ⟨r, hr⟩ := hensel_neg_one_succ m
  have hqr : q ∣ r ^ 2 + 1 := dvd_trans (pow_dvd_pow 5 (Nat.le_succ m)) hr
  have hnr : ¬ 5 ∣ r := by
    intro h
    have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans h5q hqr
    have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
    omega
  have hrz : (r : ZMod 5) ≠ 0 := by
    intro h
    exact hnr ((ZMod.natCast_eq_zero_iff r 5).mp h)
  let b : ℕ := r % q
  let b' : ℕ := q - b
  have hb_lt : b < q := Nat.mod_lt r hq0
  have hb_pos : 0 < b := by
    by_contra h
    exact hnr (dvd_trans h5q (Nat.dvd_of_mod_eq_zero (by omega)))
  have hb'_lt : b' < q := by omega
  have hb'_pos : 0 < b' := by omega
  have hbb' : b ≠ b' := by omega
  let S₁ : Finset ℕ := (range (n + 1)).filter (fun k => k % q = b)
  let S₂ : Finset ℕ := (range (n + 1)).filter (fun k => k % q = b')
  have hS_eq : S = S₁ ∪ S₂ := by
    ext k
    simp only [S, S₁, S₂, mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hvm⟩
      have hqd : q ∣ 1 + k ^ 2 := by
        dsimp only [q]
        rw [← hvm]
        exact (padicValNat_dvd_iff_le (by positivity)).mpr le_rfl
      rcases (mod_pow_five_roots hm1 hr).mp hqd with hmod | hmod
      · exact Or.inl ⟨hk, hmod⟩
      · exact Or.inr ⟨hk, hmod⟩
    · rintro (⟨hk, hmod⟩ | ⟨hk, hmod⟩)
      · refine ⟨hk, le_antisymm (hvk_le k (mem_range.mpr hk)) ?_⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mp ((mod_pow_five_roots hm1 hr).mpr (Or.inl hmod))
      · refine ⟨hk, le_antisymm (hvk_le k (mem_range.mpr hk)) ?_⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mp ((mod_pow_five_roots hm1 hr).mpr (Or.inr hmod))
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (mem_filter.mp hk1).2
    have h2 := (mem_filter.mp hk2).2
    exact hbb' (h1.symm.trans h2)
  let i : ℕ := (n + q - b) / q
  let j : ℕ := (n + q - b') / q
  have hS1_sum (f : ℕ → ZMod 5) : ∑ k ∈ S₁, f k = ∑ l ∈ range i, f (b + l * q) := by
    symm
    refine Finset.sum_bij (fun l _ => b + l * q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      rw [mem_range] at hl
      have hlt := (range_mod_count_bij n q b hq0 hb_lt l).mp hl
      refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    · intro l₁ _ l₂ _ heq
      have hmul : l₁ * q = l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' hmul
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨k / q, mem_range.mpr ?_, ?_⟩
      · rw [range_mod_count_bij n q b hq0 hb_lt]
        have hdiv : b + (k / q) * q = k := by
          have := Nat.div_add_mod k q
          rw [hk2] at this
          linarith
        omega
      · have := Nat.div_add_mod k q
        rw [hk2] at this
        linarith
  have hS2_sum (f : ℕ → ZMod 5) : ∑ k ∈ S₂, f k = ∑ l ∈ range j, f (b' + l * q) := by
    symm
    refine Finset.sum_bij (fun l _ => b' + l * q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      rw [mem_range] at hl
      have hlt := (range_mod_count_bij n q b' hq0 hb'_lt l).mp hl
      refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]
    · intro l₁ _ l₂ _ heq
      have hmul : l₁ * q = l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' hmul
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨k / q, mem_range.mpr ?_, ?_⟩
      · rw [range_mod_count_bij n q b' hq0 hb'_lt]
        have hdiv : b' + (k / q) * q = k := by
          have := Nat.div_add_mod k q
          rw [hk2] at this
          linarith
        omega
      · have := Nat.div_add_mod k q
        rw [hk2] at this
        linarith
  have hS_sum (f : ℕ → ZMod 5) :
      ∑ k ∈ S, f k = (∑ l ∈ range i, f (b + l * q)) + (∑ l ∈ range j, f (b' + l * q)) := by
    rw [hS_eq, Finset.sum_union hS_disj, hS1_sum, hS2_sum]
  -- Evaluate 2 * (k / u k) in ZMod 5 on both branches.
  obtain ⟨c, hc⟩ := hr
  have hdvd_ba : (q : ℤ) ∣ (b : ℤ) - r := by
    refine ⟨-((r / q : ℕ) : ℤ), ?_⟩
    have hdiv : q * (r / q) + b = r := Nat.div_add_mod r q
    have hdivZ : (q : ℤ) * ((r / q : ℕ) : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hdiv
    linarith
  let a : ℤ := ((b : ℤ) - r) / (q : ℤ)
  have hba : (b : ℤ) = (r : ℤ) + a * (q : ℤ) := by
    have := Int.ediv_mul_cancel hdvd_ba
    linarith
  have hb'a : (b' : ℤ) = -(r : ℤ) + (1 - a) * (q : ℤ) := by
    have : (b' : ℤ) = (q : ℤ) - b := by dsimp only [b']; omega
    rw [this, hba]
    ring
  let α : ZMod 5 := (a : ZMod 5)
  have hqz : (q : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff q 5).mpr h5q
  have hbr1 (l : ℕ) (hl : l < i) :
      α + (l : ZMod 5) ≠ 0 ∧
      2 * ((↑(b + l * q) : ZMod 5) / (u (b + l * q) : ZMod 5)) = (α + (l : ZMod 5))⁻¹ := by
    let k := b + l * q
    have hk_lt : k < n + 1 := (range_mod_count_bij n q b hq0 hb_lt l).mp hl
    have hvm : v k = m := by
      have hkS : k ∈ S := hS_eq ▸ mem_union_left S₂ (mem_filter.mpr ⟨mem_range.mpr hk_lt, by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]⟩)
      exact (mem_filter.mp hkS).2
    have hqu : (q : ℤ) * (u k : ℤ) = 1 + (k : ℤ) ^ 2 := by
      have := hdk k
      rw [hvm] at this
      exact_mod_cast this.symm
    have hkz_int : (k : ℤ) = (r : ℤ) + (a + l) * (q : ℤ) := by
      dsimp only [k]
      push_cast
      rw [hba]
      ring
    have hu_eq : (q : ℤ) * (u k : ℤ) =
        (q : ℤ) * (5 * (c : ℤ) + 2 * (r : ℤ) * (a + l) + (a + l) ^ 2 * (q : ℤ)) := by
      rw [hqu, hkz_int]
      have hcr : 1 + (r : ℤ) ^ 2 = (q : ℤ) * (5 * (c : ℤ)) := by
        have : 5 ^ (m + 1) = q * 5 := by rw [pow_succ]
        rw [this] at hc
        exact_mod_cast (by linarith : 1 + r ^ 2 = q * (5 * c))
      calc
        1 + ((r : ℤ) + (a + l) * q) ^ 2
            = (1 + (r : ℤ) ^ 2) + 2 * (r : ℤ) * (a + l) * q + (a + l) ^ 2 * q * q := by ring
        _ = (q : ℤ) * (5 * (c : ℤ)) + 2 * (r : ℤ) * (a + l) * q + (a + l) ^ 2 * q * q := by rw [hcr]
        _ = _ := by ring
    have hu_int : (u k : ℤ) = 5 * (c : ℤ) + 2 * (r : ℤ) * (a + l) + (a + l) ^ 2 * (q : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hq0.ne') hu_eq
    have huz : (u k : ZMod 5) = 2 * (r : ZMod 5) * (α + (l : ZMod 5)) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hu_int
      push_cast at this
      rw [show (5 : ZMod 5) = 0 by decide, hqz] at this
      simpa [α] using this
    have huz0 : (u k : ZMod 5) ≠ 0 := by
      intro h
      exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
    have hα0 : α + (l : ZMod 5) ≠ 0 := by
      intro h
      rw [h, mul_zero] at huz
      exact huz0 huz
    have hk_mod : (k : ZMod 5) = (r : ZMod 5) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hkz_int
      push_cast at this
      rw [hqz] at this
      simpa using this
    refine ⟨hα0, ?_⟩
    rw [hk_mod, huz]
    field_simp [hrz, hα0]
    rw [div_self (by decide)]
  have hbr2 (l : ℕ) (hl : l < j) :
      α - 1 - (l : ZMod 5) ≠ 0 ∧
      2 * ((↑(b' + l * q) : ZMod 5) / (u (b' + l * q) : ZMod 5)) = -(α - 1 - (l : ZMod 5))⁻¹ := by
    let k := b' + l * q
    have hk_lt : k < n + 1 := (range_mod_count_bij n q b' hq0 hb'_lt l).mp hl
    have hvm : v k = m := by
      have hkS : k ∈ S := hS_eq ▸ mem_union_right S₁ (mem_filter.mpr ⟨mem_range.mpr hk_lt, by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]⟩)
      exact (mem_filter.mp hkS).2
    have hqu : (q : ℤ) * (u k : ℤ) = 1 + (k : ℤ) ^ 2 := by
      have := hdk k
      rw [hvm] at this
      exact_mod_cast this.symm
    have hkz_int : (k : ℤ) = -(r : ℤ) + (1 - a + l) * (q : ℤ) := by
      dsimp only [k]
      push_cast
      rw [hb'a]
      ring
    have hu_eq : (q : ℤ) * (u k : ℤ) =
        (q : ℤ) * (5 * (c : ℤ) - 2 * (r : ℤ) * (1 - a + l) + (1 - a + l) ^ 2 * (q : ℤ)) := by
      rw [hqu, hkz_int]
      have hcr : 1 + (r : ℤ) ^ 2 = (q : ℤ) * (5 * (c : ℤ)) := by
        have : 5 ^ (m + 1) = q * 5 := by rw [pow_succ]
        rw [this] at hc
        exact_mod_cast (by linarith : 1 + r ^ 2 = q * (5 * c))
      calc
        1 + (-(r : ℤ) + (1 - a + l) * q) ^ 2
            = (1 + (r : ℤ) ^ 2) - 2 * (r : ℤ) * (1 - a + l) * q + (1 - a + l) ^ 2 * q * q := by ring
        _ = (q : ℤ) * (5 * (c : ℤ)) - 2 * (r : ℤ) * (1 - a + l) * q + (1 - a + l) ^ 2 * q * q := by rw [hcr]
        _ = _ := by ring
    have hu_int : (u k : ℤ) = 5 * (c : ℤ) - 2 * (r : ℤ) * (1 - a + l) + (1 - a + l) ^ 2 * (q : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hq0.ne') hu_eq
    have huz : (u k : ZMod 5) = 2 * (r : ZMod 5) * (α - 1 - (l : ZMod 5)) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hu_int
      push_cast at this
      rw [show (5 : ZMod 5) = 0 by decide, hqz] at this
      rw [this]
      dsimp only [α]
      ring
    have huz0 : (u k : ZMod 5) ≠ 0 := by
      intro h
      exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
    have hα0 : α - 1 - (l : ZMod 5) ≠ 0 := by
      intro h
      rw [h, mul_zero] at huz
      exact huz0 huz
    have hk_mod : (k : ZMod 5) = -(r : ZMod 5) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hkz_int
      push_cast at this
      rw [hqz] at this
      simpa using this
    refine ⟨hα0, ?_⟩
    rw [hk_mod, huz]
    field_simp [hrz, hα0]
    rw [div_self (by decide)]
  -- Bounds on i and j: 0 < i + j, |i - j| <= 1, i + j <= 4.
  have hij_pos : 0 < i + j := by
    have hne : (range (n + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
    obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup (range (n + 1)) hne v
    have hk0S : k0 ∈ S := mem_filter.mpr ⟨hk0, hmax.symm⟩
    have hcard : 0 < S.card := Finset.card_pos.mpr ⟨k0, hk0S⟩
    have hi_card : i = S₁.card := by
      rw [← Finset.card_range i]
      refine Finset.card_bij (fun l _ => b + l * q) ?_ ?_ ?_
      · intro l hl
        rw [mem_range] at hl
        refine mem_filter.mpr ⟨mem_range.mpr ((range_mod_count_bij n q b hq0 hb_lt l).mp hl), ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
      · intro l₁ _ l₂ _ heq
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨k / q, mem_range.mpr ((range_mod_count_bij n q b hq0 hb_lt _).mpr ?_), ?_⟩
        · have := Nat.div_add_mod k q; rw [hk2, mul_comm] at this; omega
        · have := Nat.div_add_mod k q; rw [hk2] at this; linarith
    have hj_card : j = S₂.card := by
      rw [← Finset.card_range j]
      refine Finset.card_bij (fun l _ => b' + l * q) ?_ ?_ ?_
      · intro l hl
        rw [mem_range] at hl
        refine mem_filter.mpr ⟨mem_range.mpr ((range_mod_count_bij n q b' hq0 hb'_lt l).mp hl), ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]
      · intro l₁ _ l₂ _ heq
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨k / q, mem_range.mpr ((range_mod_count_bij n q b' hq0 hb'_lt _).mpr ?_), ?_⟩
        · have := Nat.div_add_mod k q; rw [hk2, mul_comm] at this; omega
        · have := Nat.div_add_mod k q; rw [hk2] at this; linarith
    rw [hS_eq, Finset.card_union_of_disjoint hS_disj, ← hi_card, ← hj_card] at hcard
    exact hcard
  have hij_le : i ≤ j + 1 := by
    have hnum : n + q - b ≤ (n + q - b') + q := by omega
    calc
      i ≤ ((n + q - b') + q) / q := Nat.div_le_div_right hnum
      _ = j + 1 := Nat.add_div_right _ hq0
  have hji_le : j ≤ i + 1 := by
    have hnum : n + q - b' ≤ (n + q - b) + q := by omega
    calc
      j ≤ ((n + q - b) + q) / q := Nat.div_le_div_right hnum
      _ = i + 1 := Nat.add_div_right _ hq0
  have hij_sum : i + j ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ i + j := by omega
    let x : ZMod 5 := -(α - (j : ZMod 5))
    have hx_lt : x.val < 5 := ZMod.val_lt x
    have hxz : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
    by_cases hxj : x.val < j
    · let l := j - 1 - x.val
      have hl : l < j := by omega
      have hlz : (l : ZMod 5) = (j : ZMod 5) - 1 - x := by
        have hsub : x.val + 1 ≤ j := by omega
        have : l + (x.val + 1) = j := by omega
        have hz := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz
        rw [hxz] at hz
        linear_combination hz
      have hne := (hbr2 l hl).1
      apply hne
      rw [hlz]
      dsimp only [x]
      ring
    · let l := x.val - j
      have hl : l < i := by omega
      have hlz : (l : ZMod 5) = x - (j : ZMod 5) := by
        have : l + j = x.val := by omega
        have hz := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz
        rw [hxz] at hz
        linear_combination hz
      have hne := (hbr1 l hl).1
      apply hne
      rw [hlz]
      dsimp only [x]
      ring
  have h2sum_ne : 2 * (∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5)) ≠ 0 := by
    rw [hS_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hs1 : (∑ l ∈ range i, 2 * ((↑(b + l * q) : ZMod 5) / (u (b + l * q) : ZMod 5))) =
        ∑ l ∈ range i, (α + (l : ZMod 5))⁻¹ := by
      apply Finset.sum_congr rfl
      intro l hl
      exact (hbr1 l (mem_range.mp hl)).2
    have hs2 : (∑ l ∈ range j, 2 * ((↑(b' + l * q) : ZMod 5) / (u (b' + l * q) : ZMod 5))) =
        -(∑ l ∈ range j, (α - 1 - (l : ZMod 5))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      exact (hbr2 l (mem_range.mp hl)).2
    rw [hs1, hs2, ← sub_eq_add_neg]
    exact critical_table_five ⟨i, by omega⟩ ⟨j, by omega⟩ α hij_pos hij_sum hij_le hji_le
      (fun l hl => (hbr1 l.val hl).1) (fun l hl => (hbr2 l.val hl).1)
  have hM_ndvd : ¬ 5 ∣ M := by
    intro h
    have hMz : (M : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff M 5).mpr h
    rw [hM_mod5] at hMz
    have hUz : (U : ZMod 5) ≠ 0 := fun hz => hU_ndvd ((ZMod.natCast_eq_zero_iff U 5).mp hz)
    have hsum0 : ∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5) = 0 :=
      (mul_eq_zero.mp hMz).resolve_left hUz
    apply h2sum_ne
    rw [hsum0, mul_zero]
  have hM_pos : 0 < M := by
    by_contra h
    have h0 : M = 0 := by omega
    exact hM_ndvd (h0 ▸ dvd_zero 5)
  have hval_rat : padicValRat 5 ((5 : ℚ) ^ m * s) = 0 := by
    rw [hfrac, padicValRat.div (by exact_mod_cast hM_pos.ne') (by exact_mod_cast hU_pos.ne'),
      padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hM_ndvd, padicValNat.eq_zero_of_not_dvd hU_ndvd]
    simp
  have hpart := (OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1.val_parts
    5 ((5 : ℚ) ^ m * s)).1
  rw [hval_rat] at hpart
  omega

/-- Sublinear valuation of the normalized rational sum at `p = 5` (proved). -/
def H1 : Prop :=
  ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let m := (range (n+1)).sup (fun k => padicValNat 5 (1+k^2))
    let s := ∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)
    (4 : ℚ) * (padicValInt 5 ((5 : ℚ)^m * s).num : ℚ) ≤ δ * n

/-- Sublinear valuation of the normalized rational sum for split primes `p > 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
    let s := ∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)
    ((p : ℚ)-1) * (padicValInt p ((p : ℚ)^m * s).num : ℚ) ≤ δ * n

theorem sum_five_sublinear : H1 := by
  intro δ hδ
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz := sum_five_num_val_zero n hn
  dsimp only at hz ⊢
  rw [hz]
  norm_num
  positivity

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1.H1 := by
  intro h5 hgt p hp hmod δ hδ
  have hp2 := hp.two_le
  have h5or : p = 5 ∨ 5 < p := by omega
  rcases h5or with rfl | hgt5
  · simpa only [Nat.cast_ofNat, show (5 : ℚ) - 1 = 4 by norm_num] using h5 δ hδ
  · exact hgt p hp hmod hgt5 δ hδ

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1_H1_R1
