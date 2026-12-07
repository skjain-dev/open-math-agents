import Mathlib.NumberTheory.Padics.PadicVal.Basic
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

end A105751Rational

#print axioms A105751Rational.unit_circle
#print axioms A105751Rational.circle_denominator
#print axioms A105751Rational.next_depth
#print axioms A105751Rational.spike_iff
#print axioms A105751Rational.rational_step_of_avoidance
