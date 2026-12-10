import FormalConjectures.OEIS.«105751»

-- Standalone compile of the R1.H3.R1.H1 refutation. H1 is copied verbatim from
-- reductions/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.lean.
namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ,
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)
end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1

/-!
Refutation of step `OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1`.

The step claims `(p - 1) * v_p(a n) ≤ n + (p - 1) * (log_p (n + 1) + 1)` for every split prime `p`
and every `n`. It fails at `p = 41`, `n = 35`:

  a 35 = 14560160535796063065607576663689600000000 = 41 ^ 2 * 8661606505530079158600581001600000000,

and `41` does not divide the cofactor, so `v_41(a 35) = 2`. The left side is `40 * 2 = 80`, while the
right side is `35 + 40 * (log_41 36 + 1) = 35 + 40 = 75`.

Other counterexamples: `p = 13`, `n = 117` (v = 12) and `n = 154` (v = 16); `p = 5`, `n = 282947`.
-/

namespace OMA.Refute_OeisA105751_R1_H3_R1_H1

lemma prod_complex_eq_gaussianInt (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), ((1 : ℂ) + (k : ℂ) * Complex.I) =
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).re : ℂ) +
      ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n + 1), Finset.prod_range_succ (n := n + 1), ih]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im : ℂ) *
      ((n : ℂ) + 1) * hI2

lemma a_eq_gaussianInt_im (n : ℕ) :
    OeisA105751.a n = (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im := by
  unfold OeisA105751.a
  dsimp only
  rw [prod_complex_eq_gaussianInt]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  exact Int.floor_intCast _

lemma a_35 : OeisA105751.a 35 = 14560160535796063065607576663689600000000 := by
  rw [a_eq_gaussianInt_im]
  decide

lemma val_a_35 : padicValInt 41 (OeisA105751.a 35) = 2 := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [a_35, padicValInt]
  have h : Int.natAbs (14560160535796063065607576663689600000000 : ℤ) =
      41 ^ 2 * 8661606505530079158600581001600000000 := by norm_num
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by norm_num)]

end OMA.Refute_OeisA105751_R1_H3_R1_H1

theorem OMA.disproof : ¬ (OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H1) := by
  intro h
  have h35 := h 41 (by norm_num) (by norm_num) 35
  have hlog : Nat.log 41 (35 + 1) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by norm_num))
  rw [OMA.Refute_OeisA105751_R1_H3_R1_H1.val_a_35, hlog] at h35
  norm_num at h35

#print axioms OMA.disproof
