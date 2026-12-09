import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2
import Mathlib

-- Credit: @skjain-dev

/-! ## A derivative reduction for the rational orbit attached to A105751

For the prefix product of 1 + k i x, let A, B be its real and imaginary
coordinates at x = 1, and D, E their derivatives. Use q = p^m, where
m is the largest valuation of 1 + k² in the prefix. The product rule gives
E = T B + S A, with S = ∑ k/(1+k²) and T = ∑ k²/(1+k²). Both qS and qT
are integral at p. Consequently the denominator valuation of qE/B equals
that of A/B minus the valuation of qS, with subtraction truncated at zero.
The two estimates below bound the loss and the remaining denominator depth.

This refines the rational orbit step in @i-kacba's reduction (PR #121844)
of the upper bound in @ZenimXD's reduction (PR #1276). The underlying
sequence is OEIS A105751, with its split-prime asymptotic attributed to Moll.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1

open Finset Filter

theorem unit_circle (u v : ℕ → ℚ) (hu : u 0 = 1) (hv : v 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      (1 + k^2) * u (n+1) = (1 - k^2) * u n - 2*k*v n ∧
      (1 + k^2) * v (n+1) = 2*k*u n + (1 - k^2) * v n) (n : ℕ) :
    u n ^ 2 + v n ^ 2 = 1 := by
  induction n with
  | zero => simp [hu, hv]
  | succ n ih =>
    let k : ℚ := n + 1
    have hk : (1 + k^2)^2 ≠ 0 := by positivity
    obtain ⟨hx, hy⟩ := step n
    apply mul_left_cancel₀ hk
    calc
      _ = ((1 + k^2) * u (n+1))^2 + ((1 + k^2) * v (n+1))^2 := by ring
      _ = (1 + k^2)^2 * (u n^2 + v n^2) := by
        dsimp [k]
        rw [hx, hy]
        ring
      _ = _ := by rw [ih]

variable {p : ℕ} [Fact p.Prime]

theorem val_parts (p : ℕ) [Fact p.Prime] (x : ℚ) :
    (padicValInt p x.num : ℤ) = max (padicValRat p x) 0 ∧
    (padicValNat p x.den : ℤ) = max (-padicValRat p x) 0 := by
  have hp : p.Prime := Fact.out
  have h : padicValInt p x.num = 0 ∨ padicValNat p x.den = 0 := by
    by_cases hd : p ∣ x.den
    · left
      change padicValNat p x.num.natAbs = 0
      apply padicValNat.eq_zero_of_not_dvd
      intro hn
      have hdvd := Nat.dvd_gcd hn hd
      rw [x.reduced.gcd_eq_one] at hdvd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
    · exact Or.inr (padicValNat.eq_zero_of_not_dvd hd)
  unfold padicValRat
  omega

theorem circle_denominator (hp : 2 < p) (u v : ℚ) (hc : u^2 + v^2 = 1) :
    padicValInt p (1-u).num = 2 * padicValNat p (v / (1-u)).den := by
  by_cases hu : 1-u = 0
  · simp [hu]
  let t := v / (1-u)
  have hid : (1-u) * (t^2 + 1) = 2 := by
    dsimp [t]
    field_simp
    nlinarith
  have hn : t^2 + 1 ≠ 0 := by positivity
  have htwo : padicValRat p 2 = 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using (show padicValRat p (↑(2 : ℕ)) = 0 by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
      simp)
  have hprod := padicValRat.mul (p := p) hu hn
  rw [hid, htwo] at hprod
  have hnum := (val_parts p (1-u)).1
  have hden := (val_parts p t).2
  change padicValInt p (1-u).num = 2 * padicValNat p t.den
  have hs : padicValRat p (t^2) = 2 * padicValRat p t := by
    rw [padicValRat.pow]
    norm_num
  have ho : padicValRat p 1 = 0 := by simp
  by_cases ht : padicValRat p t < 0
  · have ht0 : t ≠ 0 := by
      intro h
      simp [h] at ht
    have he := padicValRat.add_eq_of_lt (p := p) hn (pow_ne_zero 2 ht0)
      one_ne_zero (by omega)
    omega
  · have he := padicValRat.min_le_padicValRat_add (p := p) hn
    omega

theorem translate_den (p : ℕ) [Fact p.Prime] (z k : ℚ)
    (hk : 0 ≤ padicValRat p k) :
    padicValNat p (z-k).den = padicValNat p z.den := by
  have h1 := (val_parts p (z-k)).2
  have h2 := (val_parts p z).2
  by_cases hz : z = 0
  · rw [hz, zero_sub]
    rw [hz, zero_sub, padicValRat.neg] at h1
    rw [hz, padicValRat.zero] at h2
    omega
  by_cases ht : z-k = 0
  · rw [ht, sub_eq_zero.mp ht]
    rw [ht, padicValRat.zero] at h1
    rw [sub_eq_zero.mp ht] at h2
    omega
  have ha := padicValRat.min_le_padicValRat_add (p := p)
    (show z + -k ≠ 0 by rwa [← sub_eq_add_neg])
  rw [padicValRat.neg, ← sub_eq_add_neg] at ha
  have hb := padicValRat.min_le_padicValRat_add (p := p)
    (show z-k+k ≠ 0 by rwa [sub_add_cancel])
  rw [sub_add_cancel] at hb
  omega

theorem scale_den (p : ℕ) [Fact p.Prime] (s t : ℚ) (hs : s ≠ 0)
    (hs0 : 0 ≤ padicValRat p s) :
    padicValNat p (s*t).den = padicValNat p t.den - padicValInt p s.num := by
  by_cases ht : t = 0
  · simp [ht]
  have h := (val_parts p (s*t)).2
  rw [padicValRat.mul hs ht] at h
  have ht' := (val_parts p t).2
  have hs' := (val_parts p s).1
  omega

/-- A and B are the coordinates of the product of 1+kix at x=1.
    D and E are their derivatives there, using the product rule. -/
theorem product_derivative (A B D E : ℕ → ℚ) (hd : D 0 = 0) (he : E 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ)+1
      A (n+1) = A n - k*B n ∧ B (n+1) = B n + k*A n ∧
      D (n+1) = D n - k*E n - k*B n ∧ E (n+1) = E n + k*D n + k*A n)
    (n : ℕ) :
    D n = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * A n - (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * B n ∧
    E n = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * B n + (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * A n := by
  induction n with
  | zero => simp [hd, he]
  | succ n ih =>
    obtain ⟨ha, hb, hd', he'⟩ := step n
    have hs : (∑ k ∈ range (n+1+1), (k : ℚ) / (1+(k : ℚ)^2)) = (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) + ((n : ℚ)+1)/(1+((n : ℚ)+1)^2) := by

      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    have hr : (∑ k ∈ range (n+1+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) + ((n : ℚ)+1)^2/(1+((n : ℚ)+1)^2) := by

      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [hd', he', ha, hb, ih.1, ih.2, hs, hr]
    constructor <;> field_simp <;> ring

/-- Exact loss of depth on passing to the scaled logarithmic derivative.
    At five the angle sum has unit scaled value in the maximal-depth model. -/
theorem log_derivative_depth (p : ℕ) [Fact p.Prime] (A B E q : ℚ) (n : ℕ)
    (hb : B ≠ 0) (he : E = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * B + (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * A)
    (hs : q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) ≠ 0) (hs0 : 0 ≤ padicValRat p (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2))))
    (hr0 : 0 ≤ padicValRat p (q*(∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)))) :
    padicValNat p (q*E/B).den =
      padicValNat p (A/B).den - padicValInt p (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2))).num := by
  have h : q*E/B = (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)))*(A/B) - (-(q*(∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)))) := by
    rw [he]
    field_simp
    ring
  rw [h, translate_den p _ _ (by rw [padicValRat.neg]; exact hr0),
    scale_den p _ _ hs hs0]

/-- Clearing the largest depth among the individual norms suffices for
    both rational sums, even if cancellation raises their valuations. -/
theorem scaled_sum_integral (p : ℕ) [Fact p.Prime] (m n : ℕ)
    (h : ∀ k ≤ n, padicValNat p (1+k^2) ≤ m) (f : ℕ → ℕ)
    (hf : f 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < f k) :
    0 ≤ padicValRat p ((p : ℚ)^m *
      ∑ k ∈ range (n+1), (f k : ℚ) / (1+(k : ℚ)^2)) := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have hrest := ih (fun k hk => h k (by omega))
    have hterm : 0 ≤ padicValRat p ((p : ℚ)^m *
        ((f (n+1) : ℚ) / (1+((n+1 : ℕ) : ℚ)^2))) := by
      have hp' := hp.pos
      have hk := hpos (n+1) (by omega)
      have hc : (1 : ℚ) + ((n+1 : ℕ) : ℚ)^2 = ↑(1+(n+1)^2 : ℕ) := by simp
      rw [hc, padicValRat.mul (by positivity) (by positivity),
        padicValRat.div (by positivity) (by positivity), padicValRat.pow,
        padicValRat.self hp.one_lt, padicValRat.of_nat, padicValRat.of_nat, mul_one]
      have := h (n+1) (by omega)
      omega
    rw [Finset.sum_range_succ, mul_add]
    apply le_trans (le_min hrest hterm)
    apply padicValRat.min_le_padicValRat_add
    have hp' := hp.pos
    have hk := hpos (n+1) (by omega)
    positivity

theorem derivative_depth_at_scale (p : ℕ) [Fact p.Prime] (m n : ℕ)
    (hall : ∀ k ≤ n+1, padicValNat p (1+k^2) ≤ m)
    (A B D E : ℕ → ℚ) (hd : D 0 = 0) (he : E 0 = 0)
    (step : ∀ j : ℕ, let k : ℚ := (j : ℚ)+1
      A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
      D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j)
    (hb : B (n+1) ≠ 0) :
    padicValNat p ((p : ℚ)^m * E (n+1) / B (n+1)).den =
      padicValNat p (A (n+1) / B (n+1)).den -
        padicValInt p ((p : ℚ)^m * (∑ k ∈ range (n+1+1), (k : ℚ) / (1+(k : ℚ)^2))).num := by
  have hp : p.Prime := Fact.out
  have hp' := hp.pos
  apply log_derivative_depth p _ _ _ _ _ hb (product_derivative A B D E hd he step (n+1)).2
  · unfold angleSum
    rw [Finset.sum_range_succ]
    positivity
  · exact scaled_sum_integral p m (n+1) hall (fun k => k) rfl (fun _ hk => hk)
  · have hr : (∑ k ∈ range (n+1+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) =
        ∑ k ∈ range (n+1+1), (↑(k^2 : ℕ) : ℚ) / (1+(k : ℚ)^2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_pow]
    rw [hr]
    exact scaled_sum_integral p m (n+1) hall (fun k => k^2) (by decide)
      (fun _ hk => by positivity)

lemma coords_exist :
    ∃ A B D E : ℕ → ℚ, A 0 = 1 ∧ B 0 = 0 ∧ D 0 = 0 ∧ E 0 = 0 ∧
      (∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
        A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
        D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j) := by
  let s : ℕ → (ℚ × ℚ) × (ℚ × ℚ) :=
    Nat.rec (motive := fun _ => (ℚ × ℚ) × (ℚ × ℚ)) ((1, 0), (0, 0)) (fun j z =>
      let k : ℚ := (j : ℚ) + 1
      ((z.1.1 - k*z.1.2, z.1.2 + k*z.1.1),
       (z.2.1 - k*z.2.2 - k*z.1.2, z.2.2 + k*z.2.1 + k*z.1.1)))
  refine ⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2.1,
    fun n => (s n).2.2, rfl, rfl, rfl, rfl, ?_⟩
  intro j
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma coords_chart (u v A B : ℕ → ℚ) (hu : u 0 = 1) (hv : v 0 = 0)
    (ha : A 0 = 1) (hb : B 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      (1 + k^2) * u (n+1) = (1 - k^2) * u n - 2*k*v n ∧
      (1 + k^2) * v (n+1) = 2*k*u n + (1 - k^2) * v n)
    (hab : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      A (n+1) = A n - k*B n ∧ B (n+1) = B n + k*A n)
    (n : ℕ) : (B n = 0 → u n = 1) ∧ v n / (1-u n) = A n / B n := by
  have hinv : ∀ m : ℕ,
      0 < A m^2 + B m^2 ∧
      (A m^2 + B m^2) * u m = A m^2 - B m^2 ∧
      (A m^2 + B m^2) * v m = 2*A m*B m := by
    intro m
    induction m with
    | zero => simp [ha, hb, hu, hv]
    | succ m ih =>
      obtain ⟨hq, h1, h2⟩ := ih
      let k : ℚ := (m : ℚ) + 1
      obtain ⟨hsu, hsv⟩ := step m
      obtain ⟨hA, hB⟩ := hab m
      dsimp only at hsu hsv hA hB
      have hq' : A (m+1)^2 + B (m+1)^2 =
          (1+k^2) * (A m^2+B m^2) := by
        rw [hA, hB]
        dsimp [k]
        ring
      have h1' : (A (m+1)^2+B (m+1)^2) * u (m+1) =
          A (m+1)^2-B (m+1)^2 := by
        rw [hq']
        calc
          (1+k^2) * (A m^2+B m^2) * u (m+1) =
              (A m^2+B m^2) * ((1+k^2)*u (m+1)) := by ring
          _ = (A m^2+B m^2) * ((1-k^2)*u m-2*k*v m) := by rw [hsu]
          _ = (A m^2-B m^2)*(1-k^2)-4*k*A m*B m := by
            linear_combination (1-k^2)*h1 - 2*k*h2
          _ = A (m+1)^2-B (m+1)^2 := by
            rw [hA, hB]
            dsimp only [k]
            ring
      have h2' : (A (m+1)^2+B (m+1)^2) * v (m+1) =
          2*A (m+1)*B (m+1) := by
        rw [hq']
        calc
          (1+k^2) * (A m^2+B m^2) * v (m+1) =
              (A m^2+B m^2) * ((1+k^2)*v (m+1)) := by ring
          _ = (A m^2+B m^2) * (2*k*u m+(1-k^2)*v m) := by rw [hsv]
          _ = 2*k*(A m^2-B m^2)+2*(1-k^2)*A m*B m := by
            linear_combination 2*k*h1 + (1-k^2)*h2
          _ = 2*A (m+1)*B (m+1) := by
            rw [hA, hB]
            dsimp only [k]
            ring
      refine ⟨?_, h1', h2'⟩
      rw [hq']
      exact mul_pos (by positivity) hq
  obtain ⟨hq, h1, h2⟩ := hinv n
  have hqne : A n^2+B n^2 ≠ 0 := ne_of_gt hq
  have hd : (A n^2+B n^2)*(1-u n) = 2*B n^2 := by
    linear_combination -h1
  have hz (hB : B n = 0) : u n = 1 := by
    have hzero : (A n^2+B n^2)*(1-u n) = 0 := by simpa [hB] using hd
    linarith [(mul_eq_zero.mp hzero).resolve_left hqne]
  refine ⟨hz, ?_⟩
  by_cases hB : B n = 0
  · simp [hz hB, hB]
  · have hden : 1-u n ≠ 0 := by
      intro h
      rw [h, mul_zero] at hd
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)) hd.symm
    apply (div_eq_div_iff hden hB).2
    apply mul_left_cancel₀ hqne
    linear_combination B n * h2 + A n * h1

/-- Sublinear valuation of the normalized rational sum of k/(1+k²). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
    let s := ∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)
    ((p : ℚ)-1) * (padicValInt p ((p : ℚ)^m * s).num : ℚ) ≤ δ * n

/-- Sublinear denominator valuation of the scaled logarithmic derivative. -/
def H2 : Prop :=
  ∀ A B D E : ℕ → ℚ, A 0 = 1 → B 0 = 0 → D 0 = 0 → E 0 = 0 →
    (∀ j : ℕ, let k : ℚ := (j : ℚ)+1
      A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
      D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
      ((p : ℚ)-1) * (padicValNat p ((p : ℚ)^m * E n / B n).den : ℚ) ≤ δ * n

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2.H2 := by
  intro hsum hder u v hu hv huv p hp hmod ε hε
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, B, D, E, ha, hb, hd, he, hstep⟩ := coords_exist
  have hab (n : ℕ) := And.intro (hstep n).1 (hstep n).2.1
  have hchart := coords_chart u v A B hu hv ha hb huv hab
  have hcircle := unit_circle u v hu hv huv
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hp0 : 0 ≤ (p : ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hs := hsum p hp hmod (ε/4) (by positivity)
  have ht := hder A B D E ha hb hd he hstep p hp hmod (ε/4) (by positivity)
  filter_upwards [hs, ht, eventually_ge_atTop 1] with n hs ht hn
  cases n with
  | zero => omega
  | succ j =>
    let m := (range (j+1+1)).sup (fun k => padicValNat p (1+k^2))
    let s := ∑ k ∈ range (j+1+1), (k : ℚ) / (1+(k : ℚ)^2)
    let a := padicValInt p ((p : ℚ)^m * s).num
    let b := padicValNat p ((p : ℚ)^m * E (j+1) / B (j+1)).den
    let e := padicValNat p (A (j+1) / B (j+1)).den
    change ((p : ℚ)-1) * (a : ℚ) ≤ (ε/4) * ↑(j+1 : ℕ) at hs
    change ((p : ℚ)-1) * (b : ℚ) ≤ (ε/4) * ↑(j+1 : ℕ) at ht
    by_cases hzero : B (j+1) = 0
    · rw [(hchart (j+1)).1 hzero]
      simp <;> positivity
    have hall (k : ℕ) (hk : k ≤ j+1) : padicValNat p (1+k^2) ≤ m :=
      Finset.le_sup (f := fun k => padicValNat p (1+k^2))
        (Finset.mem_range.mpr (by omega : k < j+1+1))
    have heq : b = e-a :=
      derivative_depth_at_scale p m j hall A B D E hd he hstep hzero
    have hle : (e : ℚ) ≤ (a : ℚ) + b := by
      exact_mod_cast (show e ≤ a+b by omega)
    have hcoord : padicValInt p (1-u (j+1)).num = 2*e := by
      rw [circle_denominator hp2 _ _ (hcircle _), (hchart _).2]
    rw [hcoord, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hle hp0]

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R1
