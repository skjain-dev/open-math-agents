import Mathlib.Tactic

-- audit: A105751.Salie.on_target A105751.Salie.off_target A105751.Salie.cubic_gap
-- audit: A105751.Salie.sharp_off A105751.Salie.primitive_gap

/-! Exact combinatorics of the cubic correlation for a set with unique
three-term sums. The application uses residues of square roots of split
ratios. The arithmetic uniqueness and the Fourier expansion are separate. -/
namespace A105751.Salie

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def UniqueThree (s : Finset G) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, ∀ e ∈ s, ∀ f ∈ s,
    a + b + c = d + e + f → c = d ∨ c = e ∨ c = f

def pairs (s : Finset G) (y c : G) : Finset (G × G) :=
  (s ×ˢ s).filter (fun t => t.1 + t.2 = y + c)

def count (s : Finset G) (y : G) : ℕ :=
  ∑ c ∈ s, (pairs s y c).card

variable {s : Finset G} {y : G}

omit [DecidableEq G] in
lemma two (h : UniqueThree s) {a b d e : G}
    (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s) (he : e ∈ s)
    (eq : a + b = d + e) : (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  have hz := h b hb d hd a ha d hd e he d hd (by rw [show b + d + a = a + b + d by abel, eq])
  rcases hz with hd1 | he1 | hd1
  · subst a
    exact Or.inl ⟨rfl, add_left_cancel eq⟩
  · subst a
    rw [add_comm d e] at eq
    exact Or.inr ⟨rfl, add_left_cancel eq⟩
  · subst a
    exact Or.inl ⟨rfl, add_left_cancel eq⟩

lemma pair_eq (h : UniqueThree s) {a b c : G} (ha : a ∈ s) (hb : b ∈ s)
    (eq : a + b = y + c) : pairs s y c = {(a,b),(b,a)} := by
  ext ⟨u,v⟩
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hu,hv⟩, hev⟩
    exact two h hu hv ha hb (hev.trans eq.symm)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨⟨ha,hb⟩,eq⟩
    · exact ⟨⟨hb,ha⟩,(add_comm _ _).trans eq⟩

theorem on_target (h : UniqueThree s) (hy : y ∈ s) :
    count s y + 1 = 2 * s.card := by
  unfold count
  rw [← Finset.add_sum_erase _ _ hy, pair_eq h hy hy rfl]
  have es : (∑ c ∈ s.erase y, (pairs s y c).card) = (s.erase y).card * 2 := by
    calc
      _ = ∑ _c ∈ s.erase y, 2 := by
        refine Finset.sum_congr rfl ?_
        intro c hc
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hc
        rw [pair_eq h hy hm rfl]
        simp [hne, Ne.symm hne]
      _ = _ := by simp
  rw [es, Finset.card_erase_of_mem hy]
  have hs := Finset.card_pos.mpr (show s.Nonempty from ⟨y, hy⟩)
  simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
  omega

lemma miss_both (h : UniqueThree s) (hy : y ∉ s) :
    count s y ≤ 2 ∧ 5 * count s y ≤ 2 * (2 * s.card - 1) := by
  unfold count
  by_cases hex : ∃ c ∈ s, (pairs s y c).Nonempty
  · obtain ⟨c, hc, ⟨a,b⟩, hab⟩ := hex
    obtain ⟨⟨ha,hb⟩, eq⟩ := (show (a ∈ s ∧ b ∈ s) ∧ a+b=y+c by
      simpa only [pairs, Finset.mem_filter, Finset.mem_product] using hab)
    rw [Finset.sum_eq_single_of_mem c hc]
    · rw [pair_eq h ha hb eq]
      have hac : a ≠ c := by
        intro h
        subst c
        rw [add_comm a b] at eq
        exact hy ((add_right_cancel eq) ▸ hb)
      have hbc : b ≠ c := by
        intro h
        subst c
        exact hy ((add_right_cancel eq) ▸ ha)
      by_cases hsame : a = b
      · subst b
        have sub : ({a,c} : Finset G) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have bound := Finset.card_le_card sub
        simp [hac] at bound
        simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
        omega
      · have sub : ({a,b,c} : Finset G) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have bound := Finset.card_le_card sub
        simp [hsame,hac,hbc] at bound
        have small : ({(a,b),(b,a)} : Finset (G × G)).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
    · intro f hf hfc
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨d,e⟩ hde
      obtain ⟨⟨hd,he⟩,eq'⟩ := (show (d ∈ s ∧ e ∈ s) ∧ d+e=y+f by
        simpa only [pairs, Finset.mem_filter, Finset.mem_product] using hde)
      have ht := h a ha b hb f hf d hd e he c hc (by rw [eq,eq']; abel)
      rcases ht with hfd | hfe | heq
      · subst f
        rw [add_comm d e] at eq'
        exact hy ((add_right_cancel eq') ▸ he)
      · subst f
        exact hy ((add_right_cancel eq') ▸ hd)
      · exact hfc heq
  · have hz : ∀ c ∈ s, (pairs s y c).card = 0 := by
      intro c hc
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
        (fun hn => hex ⟨c,hc,hn⟩))
    rw [Finset.sum_eq_zero hz]
    omega

theorem off_target (h : UniqueThree s) (hy : y ∉ s) :
    count s y ≤ 2 := (miss_both h hy).1

theorem sharp_off (h : UniqueThree s) (hy : y ∉ s) :
    5 * count s y ≤ 2 * (2 * s.card - 1) := (miss_both h hy).2

/-- The two levels need only be linked by monotonicity of their counts
and the upper bound on the lower-precision count. Clear all denominators
so that the statement also handles a negative correlation. -/
theorem primitive_gap (h : UniqueThree s) {p l : ℕ} (hp : 2 ≤ p)
    (lo : count s y ≤ l) (hi : l ≤ 2 * s.card - 1) :
    y ∈ s ↔ 5 * l + (p - 1) * (2 * (2 * s.card - 1)) < p * (5 * count s y) := by
  constructor
  · intro hy
    have hon := on_target h hy
    have hsize : 2 * s.card - 1 = count s y := by omega
    have pos : 0 < (p - 1) * count s y := Nat.mul_pos (by omega) (by omega)
    have eq : l = count s y := by omega
    rw [eq, hsize]
    have ep : p = (p - 1) + 1 := by omega
    conv_rhs => lhs; rw [ep]
    nlinarith
  · intro ht
    by_contra hy
    have mul := Nat.mul_le_mul_left (p - 1) (sharp_off h hy)
    have ep : p = (p - 1) + 1 := by omega
    have e : p * (5 * count s y) = (p - 1) * (5 * count s y) + 5 * count s y := by
      conv_lhs => lhs; rw [ep]
      ring
    omega

theorem cubic_gap (h : UniqueThree s) (hs : 2 ≤ s.card) :
    y ∈ s ↔ 2 < count s y := by
  constructor
  · intro hy
    have := on_target h hy
    omega
  · intro ht
    by_contra hy
    exact (not_lt_of_ge (off_target h hy)) ht

end A105751.Salie
