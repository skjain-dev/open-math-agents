import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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

end A105751Rational

#print axioms A105751Rational.unit_circle
#print axioms A105751Rational.circle_denominator
