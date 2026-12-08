import Graham.BitBudget

namespace Graham
open scoped BigOperators
noncomputable section
open Classical
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Translation by a vector with bit one equates the two level sizes in
any translation-invariant region. -/
theorem bit_fibers (E : Finset V) (f : V →+ ZMod 2) (u : V)
    (hu : f u = 1) (invar : ∀ x, x+u ∈ E ↔ x ∈ E) (b : ZMod 2) :
    2*(E.filter (fun x => f x = b)).card = E.card := by
  let B := E.filter (fun x => f x = b)
  have heq : B.image (fun x => x+u) = E \ B := by
    ext y
    obtain ⟨x,rfl⟩ : ∃ x, x+u = y := ⟨y-u, sub_add_cancel y u⟩
    simp only [Finset.mem_image, add_left_inj, exists_eq_right, Finset.mem_sdiff,
      B, Finset.mem_filter, invar, map_add, hu]
    have flip : ∀ a b : ZMod 2, a = b ↔ a+1 ≠ b := by decide
    by_cases hx : x ∈ E <;> simp [hx, flip (f x) b]
  have hc := Finset.card_image_of_injective B (add_left_injective u)
  rw [heq, Finset.card_sdiff (Finset.filter_subset _ E)] at hc
  have hle : B.card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
  change E.card-B.card = B.card at hc
  change 2*B.card = E.card
  omega

theorem nonzero_bit_one (f : V →+ ZMod 2) (hf : f ≠ 0) : ∃ u, f u = 1 := by
  by_contra! no
  apply hf
  ext x
  exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (f x) |>.resolve_right (no x)

/-- For the *actual* legal continuation of arbitrary earlier legal columns,
bit one of any nonzero functional is always available. -/
theorem legal_one_bit (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) (f : V →+ ZMod 2)
    (hf : f ≠ 0) (hA : A.Nonempty) (hc : 2^A.card ≤ Fintype.card V)
    (old : legalOn A ((Finset.Icc (t-d) t).erase t) w) :
    ∃ v ∈ legalExtensions A d t w, f v = 1 := by
  obtain ⟨u,hu⟩ := nonzero_bit_one f hf
  have size := bit_fibers Finset.univ f u hu (by simp) 1
  rw [Finset.card_univ] at size
  have budget := forbidden_bit_budget A w t f hA
  by_contra! no
  have hs : Finset.univ.filter (fun v => f v = 1) ⊆
      (forbiddenSet A w t).filter (fun v => f v = 1) := by
    intro v hv
    have hbit := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨by
      by_contra hn
      exact no v (legal_extension_of_avoid _ _ _ _ old v hn) hbit, hbit⟩
  have := Finset.card_le_card hs
  omega

/-- If the bit g vanishes on all preceding columns anchored at the maximum
pattern point, that anchor rules out no vector with g=1. -/
theorem budget_off_last (A : Finset ℤ) (a t : ℤ) (w : ℤ → V) (g : V →+ ZMod 2)
    (hA : A.Nonempty) (ha : ∀ i ∈ A, i < a)
    (hg : ∀ i ∈ A, g (w (i+(t-a))) = 0) :
    2*((forbiddenSet (insert a A) w t).filter (fun v => g v = 1)).card + 2 ≤ 2^A.card := by
  have hs : (forbiddenSet (insert a A) w t).filter (fun v => g v = 1) ⊆
      (forbiddenSet A w t).filter (fun v => g v = 1) := by
    intro v hv
    obtain ⟨hm,hbit⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨?_,hbit⟩
    rcases Finset.mem_union.mp (forbidden_insert A a ha t w hm) with h | h
    · exact h
    · obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp h
      rw [map_neg,map_sum,Finset.sum_eq_zero (fun i hi => hg i ((Finset.mem_powerset.mp hR) hi))] at hbit
      simp at hbit
  have := forbidden_bit_budget A w t g hA
  have := Finset.card_le_card hs
  omega

end
end Graham
