import Graham.Cyclic

namespace Graham

/-- In the part containing the right endpoint, either one endpoint is forced,
or the full translate lies in the free portion. Coordinates are lifted to
the integer line so the same proof covers the cut at residue zero. -/
theorem translate_at_cut {t d start finish : ℤ} (hd : 0 ≤ d)
    (hpart : start ≤ t+d ∧ t+d < finish) (A : Finset ℤ)
    (h₀ : 0 ∈ A) (hdA : d ∈ A) (hspan : ∀ a ∈ A, 0 ≤ a ∧ a ≤ d) :
    (∃ a ∈ A, start ≤ t+a ∧ t+a < start+d) ∨
    (∀ a ∈ A, start+d ≤ t+a ∧ t+a < finish) := by
  by_cases ht : t < start
  · exact Or.inl ⟨d, hdA, hpart.1, by omega⟩
  · by_cases hf : t < start+d
    · exact Or.inl ⟨0, h₀, by omega, by omega⟩
    · right
      intro a ha
      obtain ⟨h1,h2⟩ := hspan a ha
      constructor <;> omega

/-- On a lifted short arc, two candidate cuts would be closer than h.
The d-1 sites to the left account for cuts whose forced prefixes enter it. -/
theorem short_arc_cut_unique {d h lo hi : ℤ} (hd : 1 ≤ d)
    (harc : hi-lo+1 ≤ 5*d+1) (hh : h = 6*d+1)
    {C : Set ℤ} (hsep : ∀ a ∈ C, ∀ b ∈ C, a < b → h ≤ b-a)
    {a b : ℤ} (ha : a ∈ C) (hb : b ∈ C)
    (ha' : lo-(d-1) ≤ a ∧ a ≤ hi) (hb' : lo-(d-1) ≤ b ∧ b ≤ hi) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := hsep a ha b hb h
    omega
  · exact h
  · have := hsep b hb a ha h
    omega

/-- The two endpoints of a cut pair partition the 2r cut indices without
overlap. This is also used to count bad pairs from disjoint forced runs. -/
theorem cut_pair_indices (r : ℕ) (i : Fin (2*r)) :
    ∃! j : Fin r, i.val = j.val ∨ i.val = 2*r-1-j.val := by
  rcases lt_or_ge i.val r with hi | hi
  · refine ⟨⟨i.val, hi⟩, Or.inl rfl, ?_⟩
    intro j hj
    apply Fin.ext
    rcases hj with h | h <;> dsimp at * <;> omega
  · refine ⟨⟨2*r-1-i.val, by have := i.isLt; omega⟩, Or.inr ?_, ?_⟩
    · dsimp
      have := i.isLt
      omega
    · intro j hj
      apply Fin.ext
      rcases hj with h | h <;> dsimp at * <;> omega

end Graham
