import Mathlib.Tactic

-- audit: A105751.Directions.transfer_iff A105751.Directions.small_vector
-- audit: A105751.Directions.product_test A105751.Directions.sum_test

/-! Recovering a congruence from a nearby primitive direction.
The first column of the transfer matrix is the candidate direction.
All divisions by common factors are recorded by the multiplier g. -/
namespace A105751.Directions

variable {p a b c d u v r s g w : ℤ} {K t : ℕ}

/-- A normalized direction remains primitive at p after transfer when
its second coordinate vanishes modulo p and the first column is primitive. -/
lemma scale_unit (hp : Prime p) (ha : ¬ (p ∣ a ∧ p ∣ b))
    (hu : ¬ (p ∣ u ∧ p ∣ v))
    (hc : g * c = a * u + b * r) (hd : g * d = a * v + b * s)
    (hb : p ∣ b) : ¬ p ∣ g := by
  have hpa : ¬ p ∣ a := fun h => ha ⟨h, hb⟩
  intro hg
  have h1 : p ∣ a * u := by
    rw [show a * u = g * c - b * r by rw [hc]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left hb _)
  have h2 : p ∣ a * v := by
    rw [show a * v = g * d - b * s by rw [hd]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left hb _)
  exact hu ⟨(hp.dvd_or_dvd h1).resolve_left hpa, (hp.dvd_or_dvd h2).resolve_left hpa⟩

/-- Exact loss is the depth of the determinant. The sample need not have
both components nonzero modulo p. -/
theorem transfer_iff (hp : Prime p) (hK : 0 < K)
    (ha : ¬ (p ∣ a ∧ p ∣ b)) (hu : ¬ (p ∣ u ∧ p ∣ v))
    (hc : g * c = a * u + b * r) (hd : g * d = a * v + b * s)
    (hw : u * s - v * r = p ^ t * w) (hn : ¬ p ∣ w) :
    p ^ K ∣ b ↔ p ^ (t + K) ∣ u * d - v * c := by
  have hdet : g * (u * d - v * c) = p ^ t * (w * b) := by
    calc
      _ = u * (g * d) - v * (g * c) := by ring
      _ = (u * s - v * r) * b := by rw [hc, hd]; ring
      _ = _ := by rw [hw]; ring
  constructor
  · intro hb
    have hpb : p ∣ b := dvd_trans (by simpa using pow_dvd_pow p (show 1 ≤ K by omega)) hb
    apply hp.pow_dvd_of_dvd_mul_left (t+K) (scale_unit hp ha hu hc hd hpb)
    rw [hdet, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hb w)
  · intro h
    apply hp.pow_dvd_of_dvd_mul_left K hn
    obtain ⟨z, hz⟩ := h
    refine ⟨g * z, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero t hp.ne_zero)
    rw [← hdet, hz, pow_add]
    ring

/-- A short lattice vector detects the first column up to parallelism.
There is no requirement that the short vector be primitive. -/
theorem small_vector {x y : ℤ} (hp : Prime p) (hK : 0 < K)
    (ha : ¬ (p ∣ a ∧ p ∣ b))
    (hc : g * c = a * u + b * r) (hd : g * d = a * v + b * s)
    (hb : p ^ K ∣ b) (hxy : p ^ K ∣ c * y - d * x)
    (hsize : (x^2 + y^2) * (u^2 + v^2) < (p ^ K)^2) :
    u * y - v * x = 0 := by
  have hpb : p ∣ b := dvd_trans (by simpa using pow_dvd_pow p (show 1 ≤ K by omega)) hb
  have hpa : ¬ p ∣ a := fun h => ha ⟨h, hpb⟩
  have hdiv : p ^ K ∣ u * y - v * x := by
    apply hp.pow_dvd_of_dvd_mul_left K hpa
    rw [show a * (u * y - v * x) = g * (c * y - d * x) - b * (r * y - s * x) by
      calc
        _ = g * c * y - g * d * x - b * (r * y - s * x) := by rw [hc, hd]; ring
        _ = _ := by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hxy _) (dvd_mul_of_dvd_left hb _)
  obtain ⟨z, hz⟩ := hdiv
  by_contra h
  have hnz : z ≠ 0 := by
    intro he
    apply h
    rw [hz, he, mul_zero]
  have hsq : (1 : ℤ) ≤ z ^ 2 := by
    rcases lt_or_gt_of_ne hnz with hl | hl
    · have : z ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ z := by omega
      nlinarith
  have hid : (x^2+y^2)*(u^2+v^2) = (u*y-v*x)^2 + (u*x+v*y)^2 := by ring
  rw [hid, hz, mul_pow] at hsize
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (p^K)), sq_nonneg (u*x+v*y)]

/-- Multiplication by the primitive Gaussian block, conjugated if needed. -/
theorem product_test (hp : Prime p) (hK : 0 < K)
    (ha : ¬ (p ∣ a ∧ p ∣ b)) (hu : ¬ (p ∣ u ∧ p ∣ v))
    (hc : g * c = a * u - b * v) (hd : g * d = a * v + b * u)
    (hw : u ^ 2 + v ^ 2 = p ^ t * w) (hn : ¬ p ∣ w) :
    p ^ K ∣ b ↔ p ^ (t + K) ∣ u * d - v * c := by
  apply transfer_iff (r := -v) (s := u) (g := g) (w := w) hp hK ha hu
  · rw [hc]; ring
  · exact hd
  · rw [← hw]; ring
  · exact hn

/-- Adding the signed block sum u/v to b/a and removing common factors. -/
theorem sum_test (hp : Prime p) (hK : 0 < K)
    (ha : ¬ (p ∣ a ∧ p ∣ b)) (hu : ¬ (p ∣ u ∧ p ∣ v))
    (hc : g * c = a * u + b * v) (hd : g * d = a * v)
    (hw : v = p ^ t * w) (hn : ¬ p ∣ w) :
    p ^ K ∣ b ↔ p ^ (2*t + K) ∣ u * d - v * c := by
  apply transfer_iff (r := v) (s := 0) (g := g) (w := -(w^2)) hp hK ha hu
  · exact hc
  · rw [hd]; ring
  · rw [hw, mul_comm 2 t, pow_mul]; ring
  · intro h
    have hv : p ∣ w^2 := by simpa using h
    exact hn (hp.dvd_of_dvd_pow hv)

end A105751.Directions
