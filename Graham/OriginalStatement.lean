import Graham.Pattern
import Graham.ManuscriptLemmas

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All cardinalities attained by families with the intersection condition
for distinct members, as in the first page of each version. -/
def attainedSizes (B : Finset (Finset V)) : Finset ℕ :=
  (Finset.univ.filter (IntersectingOver B)).image Finset.card

private theorem attained_nonempty (B : Finset (Finset V)) : (attainedSizes B).Nonempty := by
  have ok : IntersectingOver B ∅ := by intro X hx; simp at hx
  exact ⟨0,Finset.mem_image.mpr ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,rfl⟩⟩

/-- The numerical extremal function v(B) in the original paper. -/
def extremalValue (B : Finset (Finset V)) := (attainedSizes B).max' (attained_nonempty B)

theorem extremalValue_eq_iff (B : Finset (Finset V)) (N : ℕ) :
    extremalValue B = N ↔ ExactMaximum B N := by
  have attained : extremalValue B ∈ attainedSizes B := Finset.max'_mem _ _
  obtain ⟨F,hF,hmax⟩ := Finset.mem_image.mp attained
  have ok := (Finset.mem_filter.mp hF).2
  have bound (G : Finset (Finset V)) (hg : IntersectingOver B G) : G.card ≤ extremalValue B :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,rfl⟩)
  constructor
  · rintro rfl
    exact ⟨bound,F,ok,hmax⟩
  · rintro ⟨upper,G,hg,heq⟩
    exact le_antisymm (hmax ▸ upper F ok) (heq ▸ bound G hg)

/-- Literal numerical statement of Theorem 2 on p. 1 of the twelve-page draft. -/
def OriginalTheoremTwo : Prop :=
  ∀ (A : Finset ℤ) (hA : A.Nonempty), 2 ≤ A.card →
    ∀ (n : ℕ) [NeZero n], 2^(32*A.card*(A.max' hA-A.min' hA).toNat) ≤ n →
      extremalValue (orbit (A.image (fun a : ℤ => (a : ZMod n)))) = 2^(n-A.card)

/-- A proof of either version's conclusion can be used at the same modulus
for the other version. This equivalence does not assert either conclusion. -/
theorem original_iff_rewritten : OriginalTheoremTwo ↔ ArticleTheoremTwo := by
  constructor
  · intro old A ha hk n inst hn
    exact (extremalValue_eq_iff _ _).mp (old A ha hk n hn)
  · intro newProof A ha hk n inst hn
    exact (extremalValue_eq_iff _ _).mpr (newProof A ha hk n hn)

/-- The lower half of the original Lemma 10 uses g(T) = p + Fourier(w,T).
This is precisely the last assertion in rewritten Lemma 15, at the same
normalization of the signed mass. -/
theorem original_shifted_floor (m : Finset V → ℝ) (p : ℝ) :
    (∀ T, 0 ≤ p + fourier m T) ↔ (∀ T, -p ≤ fourier m T) := by
  constructor <;> intro h T <;> linarith [h T]

end
end Graham
