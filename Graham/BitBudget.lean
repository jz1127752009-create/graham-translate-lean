import Graham.Greedy
import Mathlib.Data.Finset.Max

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Potential obstructions from translates with the same last pattern point. -/
def subsetValues (E : Finset ℤ) (w : ℤ → V) : Finset V :=
  E.powerset.image (fun R => -(∑ i ∈ R, w i))

/-- Once an earlier position has nonzero bit, deleting it encodes
every forbidden value of bit one by a subset of the remaining positions. -/
theorem subsetValues_ones (E : Finset ℤ) (w : ℤ → V) (f : V →+ ZMod 2) :
    ((subsetValues E w).filter (fun v => f v = 1)).card ≤ 2^(E.card-1) := by
  by_cases hn : ∃ c ∈ E, f (w c) ≠ 0
  · obtain ⟨c,hc,hf⟩ := hn
    let val (R : Finset ℤ) := -(∑ i ∈ R, w i)
    let pick (R : Finset ℤ) := if f (val R) = 1 then val R else -(w c) + val R
    have hsub : (subsetValues E w).filter (fun v => f v = 1) ⊆
        (E.erase c).powerset.image pick := by
      intro v hv
      obtain ⟨hm,hbit⟩ := Finset.mem_filter.mp hv
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hm
      have hr := Finset.mem_powerset.mp hR
      refine Finset.mem_image.mpr ⟨R.erase c, Finset.mem_powerset.mpr (Finset.erase_subset_erase c hr), ?_⟩
      change pick (R.erase c) = val R
      by_cases h : c ∈ R
      · have hv : val R = -(w c) + val (R.erase c) := by
          unfold val
          rw [← Finset.add_sum_erase R w h, neg_add]
        have hbit' : f (val R) = 1 := hbit
        rw [hv, map_add, map_neg] at hbit'
        have hz : f (val (R.erase c)) ≠ 1 := by
          intro e
          rw [e] at hbit'
          exact hf (by simpa using hbit')
        simp [pick,hz,hv]
      · simpa [h,pick,Finset.erase_eq_of_not_mem h] using
          (if_pos (show f (val R) = 1 from hbit) : pick R = val R)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Finset.card_powerset,Finset.card_erase_of_mem hc]))
  · push_neg at hn
    have hem : (subsetValues E w).filter (fun v => f v = 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨hm,hbit⟩ := Finset.mem_filter.mp hx
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hm
      rw [map_neg, map_sum, Finset.sum_eq_zero (fun i hi => hn i ((Finset.mem_powerset.mp hR) hi))] at hbit
      simpa using hbit
    simp [hem]

/-- A translate newly introduced by appending the largest point a either
already belonged to the old pattern, or has a as the last point. -/
theorem forbidden_insert (A : Finset ℤ) (a : ℤ) (ha : ∀ x ∈ A, x < a) (t : ℤ) (w : ℤ → V) :
    forbiddenSet (insert a A) w t ⊆
      forbiddenSet A w t ∪ subsetValues A (fun i => w (i+(t-a))) := by
  intro v hv
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hS₀,hS⟩ := Finset.mem_erase.mp hS
  have hsub := Finset.mem_powerset.mp hS
  by_cases h : a ∈ S
  · have hm : S.max' (Finset.nonempty_iff_ne_empty.mpr hS₀) = a := by
      apply le_antisymm _ (S.le_max' _ h)
      have hx := hsub (S.max'_mem (Finset.nonempty_iff_ne_empty.mpr hS₀))
      rcases Finset.mem_insert.mp hx with e | e
      · exact e.le
      · exact (ha _ e).le
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨S.erase a, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      obtain ⟨hne,h₁⟩ := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (hsub h₁)).resolve_left hne
    · simp [forbiddenValue, Finset.nonempty_iff_ne_empty.mpr hS₀, hm]
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨S, Finset.mem_erase.mpr ⟨hS₀, Finset.mem_powerset.mpr ?_⟩, rfl⟩
    intro i hi
    exact (Finset.mem_insert.mp (hsub hi)).resolve_left (fun e => h (e ▸ hi))

/-- Strictly fewer than half the vectors can be forbidden at bit one.
No assumptions on the earlier columns or on the functional are required. -/
theorem forbidden_bit_budget (A : Finset ℤ) (w : ℤ → V) (t : ℤ) (f : V →+ ZMod 2)
    (hA : A.Nonempty) : 2*((forbiddenSet A w t).filter (fun v => f v = 1)).card + 2 ≤ 2^A.card := by
  induction A using Finset.induction_on_max with
  | h0 => simp at hA
  | step a A ha ih =>
    have hnot : a ∉ A := fun h => (lt_irrefl a) (ha a h)
    rw [Finset.card_insert_of_not_mem hnot, pow_succ]
    rcases A.eq_empty_or_nonempty with rfl | hn
    · have hsingle : ({a} : Finset ℤ).powerset.erase ∅ = {{a}} := by
        ext S
        simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h, he|he⟩
          · contradiction
          · exact he
        · rintro rfl
          simp
      simp [forbiddenSet,hsingle,forbiddenValue,Finset.filter_singleton]
    · have hs := Finset.filter_subset_filter (p := fun v => f v = 1) (forbidden_insert A a ha t w)
      rw [Finset.filter_union] at hs
      have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have hh := subsetValues_ones A (fun i => w (i+(t-a))) f
      have old := ih hn
      have hx : 2^(A.card-1)*2 = 2^A.card := by
        rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hn)]
      omega

end
end Graham
