import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Supporting lemmas for the rational recurrence in A105751.R1.H3.R2.H2. -/
namespace A105751Rational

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

theorem quotient_den (p : ℕ) [Fact p.Prime] (a x : ℚ) (ha : a ≠ 0)
    (hv : 0 ≤ padicValRat p a) :
    padicValNat p (a / x).den = padicValInt p x.num - padicValInt p a.num := by
  by_cases hx : x = 0
  · simp [hx]
  have hd := (val_parts p (a/x)).2
  rw [padicValRat.div ha hx] at hd
  have hn := (val_parts p x).1
  have hm := (val_parts p a).1
  omega

theorem chart_step {u v U V k : ℚ} (hc : u^2 + v^2 = 1)
    (hx : (1 + k^2)*U = (1-k^2)*u - 2*k*v)
    (hy : (1 + k^2)*V = 2*k*u + (1-k^2)*v)
    (hu : 1+u ≠ 0) (hd : v/(1+u)+k ≠ 0) :
    V/(1-U) = (1+k^2)/(v/(1+u)+k) - k := by
  have he : (1+k^2)*(1-U) = (1+u)*(v/(1+u)+k)^2 := by
    rw [mul_sub, mul_one, hx]
    field_simp
    nlinarith
  have hn : 1-U ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact mul_ne_zero hu (pow_ne_zero 2 hd) he.symm
  have hf : (1+k^2)*V = (1+u)*(v/(1+u)+k)*(1-k*(v/(1+u))) := by
    rw [hy]
    field_simp
    linear_combination k * hc
  have hk : 1+k^2 ≠ 0 := by positivity
  rw [← mul_div_mul_left V (1-U) hk, he, hf]
  generalize v/(1+u) = t at hd ⊢
  field_simp
  ring

theorem next_depth (p : ℕ) [Fact p.Prime] {u v U V : ℚ} (k : ℕ)
    (hc : u^2 + v^2 = 1)
    (hx : (1 + (k : ℚ)^2)*U = (1-(k : ℚ)^2)*u - 2*k*v)
    (hy : (1 + (k : ℚ)^2)*V = 2*k*u + (1-(k : ℚ)^2)*v) :
    padicValNat p (V/(1-U)).den =
      if 1+u = 0 then 0 else
        padicValInt p (v/(1+u)+k).num - padicValNat p (1+k^2) := by
  have hk : (1 : ℚ) + (k : ℚ)^2 ≠ 0 := by positivity
  split
  next hu =>
    have h : u = -1 := by linarith
    have hv : v = 0 := by nlinarith [sq_nonneg v]
    rw [h, hv] at hx hy
    have he : (1+(k : ℚ)^2)*(1-U) = 2 := by rw [mul_sub, hx]; ring
    rw [← mul_div_mul_left V (1-U) hk, he, hy]
    have ht : (2*(k : ℚ)*(-1)+(1-(k : ℚ)^2)*0)/2 = -(k : ℚ) := by ring
    rw [ht]
    simp
  next hu =>
    by_cases hd : v/(1+u)+(k : ℚ) = 0
    · have hn : (1+(k : ℚ)^2)*(1-U) = (1+u)*(v/(1+u)+k)^2 := by
        rw [mul_sub, mul_one, hx]
        field_simp
        nlinarith
      rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      have hz := (mul_eq_zero.mp hn).resolve_left hk
      simp [hz, hd]
    rw [chart_step hc hx hy hu hd, translate_den p _ _ (zero_le_padicValRat_of_nat k)]
    have hn : (1 : ℚ) + (k : ℚ)^2 = ↑(1+k^2 : ℕ) := by simp
    have cast_num (m : ℕ) : padicValInt p (m : ℚ).num = padicValNat p m := by
      simp
    rw [quotient_den p _ _ hk (by rw [hn]; exact zero_le_padicValRat_of_nat _), hn, cast_num]

theorem spike_iff (hp : 2 < p) {u v U V : ℚ} (k L : ℕ)
    (hc : u^2 + v^2 = 1) (hc' : U^2 + V^2 = 1)
    (hx : (1 + (k : ℚ)^2)*U = (1-(k : ℚ)^2)*u - 2*k*v)
    (hy : (1 + (k : ℚ)^2)*V = 2*k*u + (1-(k : ℚ)^2)*v) :
    2*L < padicValInt p (1-U).num ↔
      1+u ≠ 0 ∧ (v/(1+u)+k).num ≠ 0 ∧
      (p : ℤ)^(padicValNat p (1+k^2)+L+1) ∣ (v/(1+u)+k).num := by
  rw [circle_denominator hp U V hc', next_depth p k hc hx hy, padicValInt_dvd_iff]
  by_cases hu : 1+u = 0
  · simp [hu]
  rw [if_neg hu, and_iff_right hu]
  by_cases hz : (v/(1+u)+k).num = 0
  · simp [hz]
  rw [and_iff_right hz, or_iff_right hz]
  omega

open Filter

/-- A conditional route to the full rational step. The missing hypothesis is
    avoidance of a moving congruence at every sufficiently large index. -/
theorem rational_step_of_avoidance
    (avoid : ∀ u v : ℕ → ℚ, u 0 = 1 → v 0 = 0 →
      (∀ n : ℕ, let k : ℚ := (n : ℚ)+1
        (1+k^2)*u (n+1) = (1-k^2)*u n - 2*k*v n ∧
        (1+k^2)*v (n+1) = 2*k*u n + (1-k^2)*v n) →
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∃ L : ℕ,
        ((p : ℚ)-1) * ((2*L : ℕ) : ℚ) ≤ ε * ↑(n+1 : ℕ) ∧
        (1+u n ≠ 0 → (v n/(1+u n)+↑(n+1 : ℕ)).num ≠ 0 →
          ¬(p : ℤ)^(padicValNat p (1+(n+1)^2)+L+1) ∣ (v n/(1+u n)+↑(n+1 : ℕ)).num)) :
    ∀ u v : ℕ → ℚ, u 0 = 1 → v 0 = 0 →
      (∀ n : ℕ, let k : ℚ := (n : ℚ)+1
        (1+k^2)*u (n+1) = (1-k^2)*u n - 2*k*v n ∧
        (1+k^2)*v (n+1) = 2*k*u n + (1-k^2)*v n) →
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ ε : ℚ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ((p : ℚ)-1)*(padicValInt p (1-u n).num : ℚ) ≤ ε*(n : ℚ) := by
  intro u v hu hv step p hp hm ε hε
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hp0 : 0 ≤ (p : ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hc := unit_circle u v hu hv step
  obtain ⟨N, hN⟩ := eventually_atTop.1 (avoid u v hu hv step p hp hm ε hε)
  apply eventually_atTop.2
  refine ⟨N+1, ?_⟩
  rintro (_ | n) hn
  · omega
  obtain ⟨L, hL, havoid⟩ := hN n (by omega)
  have hs := step n
  dsimp only at hs
  have hi := spike_iff hp2 (n+1) L (hc n) (hc (n+1))
    (by simpa only [Nat.cast_add, Nat.cast_one] using hs.1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hs.2)
  have hle : padicValInt p (1-u (n+1)).num ≤ 2*L := by
    by_contra! h
    obtain ⟨ha, hb, hd⟩ := hi.mp h
    exact havoid ha hb hd
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hp0) hL

/-- Multiplication by a nonzero integral scalar removes precisely its
    valuation from the denominator, with subtraction truncated at zero. -/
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

/-- The two sums in the logarithmic derivative of the Gaussian product. -/
def angleSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (k : ℚ) / (1+(k : ℚ)^2)

def radialSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)

/-- A and B are the coordinates of the product of 1+kix at x=1.
    D and E are their derivatives there, using the product rule. -/
theorem product_derivative (A B D E : ℕ → ℚ) (hd : D 0 = 0) (he : E 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ)+1
      A (n+1) = A n - k*B n ∧ B (n+1) = B n + k*A n ∧
      D (n+1) = D n - k*E n - k*B n ∧ E (n+1) = E n + k*D n + k*A n)
    (n : ℕ) :
    D n = radialSum n * A n - angleSum n * B n ∧
    E n = radialSum n * B n + angleSum n * A n := by
  induction n with
  | zero => simp [angleSum, radialSum, hd, he]
  | succ n ih =>
    obtain ⟨ha, hb, hd', he'⟩ := step n
    have hs : angleSum (n+1) = angleSum n + ((n : ℚ)+1)/(1+((n : ℚ)+1)^2) := by
      unfold angleSum
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    have hr : radialSum (n+1) = radialSum n + ((n : ℚ)+1)^2/(1+((n : ℚ)+1)^2) := by
      unfold radialSum
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [hd', he', ha, hb, ih.1, ih.2, hs, hr]
    constructor <;> field_simp <;> ring

/-- Exact loss of depth on passing to the scaled logarithmic derivative.
    At five the angle sum has unit scaled value in the maximal-depth model. -/
theorem log_derivative_depth (p : ℕ) [Fact p.Prime] (A B E q : ℚ) (n : ℕ)
    (hb : B ≠ 0) (he : E = radialSum n * B + angleSum n * A)
    (hs : q*angleSum n ≠ 0) (hs0 : 0 ≤ padicValRat p (q*angleSum n))
    (hr0 : 0 ≤ padicValRat p (q*radialSum n)) :
    padicValNat p (q*E/B).den =
      padicValNat p (A/B).den - padicValInt p (q*angleSum n).num := by
  have h : q*E/B = (q*angleSum n)*(A/B) - (-(q*radialSum n)) := by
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
      ∑ k ∈ Finset.range (n+1), (f k : ℚ) / (1+(k : ℚ)^2)) := by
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
        padicValInt p ((p : ℚ)^m * angleSum (n+1)).num := by
  have hp : p.Prime := Fact.out
  have hp' := hp.pos
  apply log_derivative_depth p _ _ _ _ _ hb (product_derivative A B D E hd he step (n+1)).2
  · unfold angleSum
    rw [Finset.sum_range_succ]
    positivity
  · exact scaled_sum_integral p m (n+1) hall (fun k => k) rfl (fun _ hk => hk)
  · have hr : radialSum (n+1) =
        ∑ k ∈ Finset.range (n+1+1), (↑(k^2 : ℕ) : ℚ) / (1+(k : ℚ)^2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_pow]
    rw [hr]
    exact scaled_sum_integral p m (n+1) hall (fun k => k^2) (by decide)
      (fun _ hk => by positivity)

end A105751Rational

namespace A105751Local

variable {R : Type*} [CommRing R] (ρ : R →+* ZMod 5)

/-- The residue of a divided difference on the kernel of the residue map. -/
def Slope (f : R → R) (d : ZMod 5) : Prop :=
  ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, f x - f y = (x-y)*w ∧ ρ w = d

theorem Slope.value {f : R → R} {d : ZMod 5} (hf : Slope ρ f d)
    {x : R} (hx : ρ x = 0) : ρ (f x) = ρ (f 0) := by
  obtain ⟨w, hw, _⟩ := hf x 0 hx (map_zero ρ)
  have h := congrArg ρ hw
  simpa [hx, sub_eq_zero] using h

theorem slope_mul {f g : R → R} {d e : ZMod 5}
    (hf : Slope ρ f d) (hg : Slope ρ g e) :
    Slope ρ (fun t => f t * g t) (d * ρ (g 0) + ρ (f 0) * e) := by
  intro x y hx hy
  obtain ⟨w, hw, hw'⟩ := hf x y hx hy
  obtain ⟨z, hz, hz'⟩ := hg x y hx hy
  refine ⟨w * g x + f y * z, ?_, ?_⟩
  · linear_combination g x * hw + f y * hz
  · rw [map_add, map_mul, map_mul, hw', hz', Slope.value ρ hg hx, Slope.value ρ hf hy]

/-- Any number of lower-depth factors can be absorbed into a flat multiplier. -/
theorem flat_product {ι : Type*} (s : Finset ι) (b c : ι → R)
    (hc : ∀ j ∈ s, ρ (c j) = 0) :
    Slope ρ (fun t => ∏ j ∈ s, (b j + c j * t)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y _ _
    exact ⟨0, by simp, map_zero ρ⟩
  | @insert i s hi ih =>
    have hf : Slope ρ (fun t => b i + c i * t) 0 := by
      intro x y _ _
      exact ⟨c i, by ring, hc i (by simp)⟩
    have hg := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi, zero_mul, mul_zero, add_zero] using slope_mul ρ hf hg

def segment (i : Fin 3) (a : R) : R :=
  if i = 0 then 1 else if i = 1 then a else a*(a+1)

def derivative (i : Fin 3) (a : ZMod 5) : ZMod 5 :=
  if i = 0 then 0 else if i = 1 then 1 else 2*a+1

theorem segment_slope (i : Fin 3) (a c : R) :
    Slope ρ (fun t => segment i (a+c*t)) (ρ c * derivative i (ρ a)) := by
  intro x y hx hy
  by_cases h : i = 0
  · exact ⟨0, by simp [segment, h], by simp [derivative, h]⟩
  by_cases h' : i = 1
  · exact ⟨c, by simp [segment, h']; ring, by simp [derivative, h']⟩
  refine ⟨c*(2*a+c*x+c*y+1), ?_, ?_⟩
  · simp only [segment, h, h', if_false]
    ring
  · simp [derivative, h, h', hx, hy, two_mul]

theorem critical_table : ∀ (i j : Fin 3) (a : ZMod 5),
    i.val+j.val > 0 → i.val ≤ j.val+1 → j.val ≤ i.val+1 →
    segment i a ≠ 0 → segment j (1-a) ≠ 0 →
    derivative i a * segment j (1-a) + segment i a * derivative j (1-a) ≠ 0 := by
  decide +kernel

theorem scaled_segment (f : R → R) (hf : Slope ρ f 0) (i : Fin 3) (a c : R) :
    Slope ρ (fun t => f t * segment i (a+c*t))
      (ρ (f 0) * (ρ c * derivative i (ρ a))) := by
  simpa only [zero_mul, zero_add] using slope_mul ρ hf (segment_slope ρ i a c)

theorem map_segment (i : Fin 3) (a : R) : ρ (segment i a) = segment i (ρ a) := by
  unfold segment
  split_ifs <;> simp

/-- For a tied pair of nonzero leading residues, the normalized difference
    preserves all distances inside the zero residue class. -/
theorem local_isometry (f g : R → R) (hf : Slope ρ f 0) (hg : Slope ρ g 0)
    (i j : Fin 3) (a : R) (hpos : i.val+j.val > 0)
    (hij : i.val ≤ j.val+1) (hji : j.val ≤ i.val+1)
    (htie : ρ (f 0 * segment i a) = ρ (g 0 * segment j (1-a)))
    (hne : ρ (f 0 * segment i a) ≠ 0) :
    let G := fun t => f t * segment i (a+t) - g t * segment j (1-a-t)
    ∀ x y, ρ x = 0 → ρ y = 0 → ∃ w, G x - G y = (x-y)*w ∧ ρ w ≠ 0 := by
  intro G x y hx hy
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b, hb, hb'⟩ := scaled_segment ρ f hf i a 1 x y hx hy
  obtain ⟨c, hc, hc'⟩ := scaled_segment ρ g hg j (1-a) (-1) x y hx hy
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, map_one, map_neg, map_sub] at hb hc hb' hc'
  refine ⟨b-c, ?_, ?_⟩
  · dsimp [G]
    linear_combination hb - hc
  · rw [map_mul, map_segment] at hne
    rw [map_mul, map_mul, map_segment, map_segment, map_sub, map_one] at htie
    have hfi := (mul_ne_zero_iff.mp hne)
    have hgj := mul_ne_zero_iff.mp (htie ▸ hne : ρ (g 0) * segment j (1-ρ a) ≠ 0)
    have htab := critical_table i j (ρ a) hpos hij hji hfi.2 hgj.2
    rw [map_sub, hb', hc']
    intro h
    apply mul_ne_zero hfi.1 htab
    linear_combination segment j (1-ρ a) * h + derivative j (1-ρ a) * htie

end A105751Local

#print axioms A105751Rational.unit_circle
#print axioms A105751Rational.circle_denominator
#print axioms A105751Rational.next_depth
#print axioms A105751Rational.spike_iff
#print axioms A105751Rational.rational_step_of_avoidance
#print axioms A105751Local.local_isometry
#print axioms A105751Rational.product_derivative
#print axioms A105751Rational.log_derivative_depth
#print axioms A105751Rational.derivative_depth_at_scale
