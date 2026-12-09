import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! Arithmetic certificates for the obstruction to a single reflected descent. -/

namespace A105751

/-- If the offset is shorter than the power dividing the center, a center
below the boundary cannot reflect an index just above that boundary. -/
theorem prime_power_reflection_obstruction (p m a c s j : ℕ) (hp : 1 < p)
    (hc : 0 < c) (hcs : c + s = p ^ m + a) (hdvd : p ^ j ∣ c)
    (hs : s < p ^ j) : p ^ m ≤ c ∧ s ≤ a := by
  have hq : p ^ m ≤ c := by
    by_contra! h
    have hj : j ≤ m := by
      by_contra! hj
      have hlarge : p ^ (m + 1) ≤ c :=
        Nat.le_of_dvd hc (dvd_trans (pow_dvd_pow p (by omega)) hdvd)
      have hp0 : 0 < p ^ m := pow_pos (by omega) _
      rw [pow_succ] at hlarge
      nlinarith
    have hdiv : p ^ j ∣ p ^ m - c := Nat.dvd_sub (pow_dvd_pow p hj) hdvd
    have hgap : p ^ j ≤ p ^ m - c := Nat.le_of_dvd (by omega) hdiv
    omega
  exact ⟨hq, by omega⟩

theorem five_reflection_obstruction_of_depth (m a c s j b : ℕ)
    (hc : 0 < c) (hcs : c + s = 5 ^ m + a) (hdvd : 5 ^ j ∣ c)
    (hb : b < 5 ^ j) (hroot : 5 ^ j ∣ 1 + b ^ 2)
    (hdepth : ∀ k ≤ s, ¬5 ^ j ∣ 1 + k ^ 2) : 5 ^ m ≤ c ∧ s ≤ a := by
  have hs : s < 5 ^ j := by
    by_contra! h
    exact hdepth b (by omega) hroot
  exact prime_power_reflection_obstruction 5 m a c s j (by decide) hc hcs hdvd hs

/-- The two coordinates of the Gaussian prefix product. -/
def descentCoordinates : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let z := descentCoordinates n
    (z.1 - (n + 1 : ℤ) * z.2, z.2 + (n + 1 : ℤ) * z.1)

def descentSplitResidue (n : ℕ) (r : ℤ) : ℤ :=
  (descentCoordinates n).1 + r * (descentCoordinates n).2

theorem descent_split_modEq (n : ℕ) {d r r' : ℤ} (h : Int.ModEq d r r') :
    Int.ModEq d (descentSplitResidue n r) (descentSplitResidue n r') := by
  simpa only [descentSplitResidue] using
    (h.mul_right (descentCoordinates n).2).add_left (descentCoordinates n).1

/-- The modulus in each entry is one power of five beyond the exact depth. -/
theorem descent_offset_residues :
    descentSplitResidue 1 14557 % 5 = 3 ∧
    descentSplitResidue 1 (-14557) % 5 = 4 ∧
    descentSplitResidue 4 14557 % 25 = 10 ∧
    descentSplitResidue 4 (-14557) % 25 = 20 ∧
    descentSplitResidue 8 14557 % 625 = 250 ∧
    descentSplitResidue 8 (-14557) % 125 = 75 ∧
    descentSplitResidue 18 14557 % 15625 = 3125 ∧
    descentSplitResidue 18 (-14557) % 15625 = 12500 := by
  decide +kernel

end A105751
