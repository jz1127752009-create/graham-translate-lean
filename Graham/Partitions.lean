import Graham.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Graham.Cyclic

namespace Graham

open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {Ω : J → Type*} [∀ j, Fintype (Ω j)]

/-- Form the global set from all prescribed sites and the chosen free-part sets. -/
def joinParts (forced : Finset I) (free : ∀ j, Ω j → Finset I) (x : ∀ j, Ω j) : Finset I :=
  forced ∪ Finset.univ.biUnion (fun j => free j (x j))

/-- Law of the global blocking set obtained from independent samples in each part. -/
def partitionMass (w : ∀ j, Ω j → ℝ) (forced : Finset I) (free : ∀ j, Ω j → Finset I)
    (D : Finset I) : ℝ := ∑ x : ∀ j, Ω j,
  if joinParts forced free x = D then ∏ j, w j (x j) else 0

theorem partitionMass_total (w : ∀ j, Ω j → ℝ) (forced : Finset I)
    (free : ∀ j, Ω j → Finset I) (hw : ∀ j, ∑ v, w j v = 1) :
    ∑ D, partitionMass w forced free D = 1 := by
  classical
  unfold partitionMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Fintype.prod_sum]
  simp [hw]

theorem partitionMass_nonneg (w : ∀ j, Ω j → ℝ) (forced : Finset I)
    (free : ∀ j, Ω j → Finset I) (hw : ∀ j v, 0 ≤ w j v) (D : Finset I) :
    0 ≤ partitionMass w forced free D := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact Finset.prod_nonneg (fun j _ => hw j (x j))
  · exact le_rfl

/-- A crossing translate has a forced site. Every other translate is hit
within one free part on every sample of nonzero mass. -/
theorem partitionMass_supported (B : Finset (Finset I)) (w : ∀ j, Ω j → ℝ)
    (forced : Finset I) (free : ∀ j, Ω j → Finset I)
    (cover : ∀ L ∈ B, (∃ i ∈ L, i ∈ forced) ∨
      ∃ j, ∀ v, w j v ≠ 0 → ∃ i ∈ L, i ∈ free j v)
    {D : Finset I} (hD : ¬ Blocking B D) : partitionMass w forced free D = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with h
  · by_contra hn
    apply hD
    intro L hL
    rw [← h]
    rcases cover L hL with ⟨i, hi, hf⟩ | ⟨j, hj⟩
    · exact ⟨i, hi, Finset.mem_union_left _ hf⟩
    · have hpos : w j (x j) ≠ 0 := fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ j) hz)
      obtain ⟨i, hi, hf⟩ := hj (x j) hpos
      exact ⟨i, hi, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hf⟩)⟩
  · rfl

/-- Independence of the parts turns the global Fourier coefficient into a
product of local coefficients once the character has been factored by sites. -/
theorem partition_fourier (w : ∀ j, Ω j → ℝ) (forced : Finset I)
    (free : ∀ j, Ω j → Finset I) (U : Finset I) (c : ∀ j, Ω j → ℝ)
    (factors : ∀ x, walsh U (joinParts forced free x) = ∏ j, c j (x j)) :
    fourier (partitionMass w forced free) U = ∏ j, ∑ v, w j v * c j v := by
  classical
  unfold fourier partitionMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [factors]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun x _ => (Finset.prod_mul_distrib).symm)

/-- Factor the character by its uniquely determined parts. The formula permits
arbitrary forced sites and arbitrary cardinalities of the free sets. -/
theorem character_join_by_part (owner : I → J) (forced : Finset I)
    (free : ∀ j, Ω j → Finset I)
    (howner : ∀ j v i, i ∈ free j v → owner i = j)
    (U : Finset I) (x : ∀ j, Ω j) :
    walsh U (joinParts forced free x) =
      ∏ j, walsh (U.filter (fun i => owner i = j)) (forced ∪ free j (x j)) := by
  classical
  unfold walsh
  rw [← Finset.prod_fiberwise U owner (signAt (joinParts forced free x))]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i hi
  have hij := (Finset.mem_filter.mp hi).2
  have hm : i ∈ joinParts forced free x ↔ i ∈ forced ∪ free j (x j) := by
    constructor
    · intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
        have eq : l = j := (howner l _ i hl).symm.trans hij
        subst l
        exact Finset.mem_union_right _ hl
    · intro hm
      rcases Finset.mem_union.mp hm with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
  simp only [signAt, hm]

end
end Graham
