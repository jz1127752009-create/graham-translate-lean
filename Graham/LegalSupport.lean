import Graham.Prescribe
import Graham.Cyclic

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

private theorem binary_double (x : V) : x+x = 0 := by
  calc
    x+x = ((1:ZMod 2)+1) • x := by simp [add_smul]
    _ = 0 := by rw [show (1:ZMod 2)+1=0 by decide,zero_smul]

/-- Independence in the paper's subset-sum convention implies distinct
sums over all subsets of the pattern. -/
theorem subset_sum_injective (B : Finset ℤ) (w : ℤ → V)
    (indep : ∀ S ⊆ B, S.Nonempty → (∑ i ∈ S,w i) ≠ 0) :
    Set.InjOn (fun S : Finset ℤ => ∑ i ∈ S,w i) B.powerset := by
  intro S hS T hT eq
  change (∑ i ∈ S,w i) = ∑ i ∈ T,w i at eq
  have dec (X Y : Finset ℤ) : (∑ i ∈ X \ Y,w i) + (∑ i ∈ X ∩ Y,w i) = ∑ i ∈ X,w i := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      by_cases hi : i ∈ Y <;> simp [hi]
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)
  have eq' : (∑ i ∈ S \ T,w i) = ∑ i ∈ T \ S,w i := by
    rw [← dec S T, ← dec T S, Finset.inter_comm T S] at eq
    exact add_right_cancel eq
  have hz : (∑ i ∈ ((S \ T) ∪ (T \ S)),w i) = 0 := by
    rw [Finset.sum_union,eq',binary_double]
    exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have sub : (S \ T) ∪ (T \ S) ⊆ B := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_powerset.mp hS (Finset.mem_sdiff.mp h).1
    · exact Finset.mem_powerset.mp hT (Finset.mem_sdiff.mp h).1
  by_contra! hne
  apply indep _ sub _ hz
  by_contra! hn
  have hem := Finset.not_nonempty_iff_eq_empty.mp hn
  apply hne
  ext i
  have hi : i ∉ (S \ T) ∪ (T \ S) := by simp [hem]
  simp only [Finset.mem_union,Finset.mem_sdiff] at hi
  tauto

/-- A full ordinary translate in a legal interval is hit by each nonzero
row functional. This supplies the free-part blocking property. -/
theorem legal_rows_hit (A J : Finset ℤ) (s : ℤ) (w : ℤ → V)
    (hw : legalOn A J w) (full : A.image (fun i => i+s) ⊆ J)
    (size : Fintype.card V = 2^A.card) (f : V →+ ZMod 2) (hf : f ≠ 0) :
    ∃ i ∈ A.image (fun i => i+s), f (w i) = 1 := by
  let B := A.image (fun i => i+s)
  have hB : B.card = A.card := Finset.card_image_of_injective _ (add_left_injective _)
  have hind : ∀ S ⊆ B, S.Nonempty → (∑ i ∈ S,w i) ≠ 0 :=
    fun S hs => hw s S (fun _ hi => Finset.mem_inter.mpr ⟨hs hi,full (hs hi)⟩)
  let sums := B.powerset.image (fun R => ∑ i ∈ R,w i)
  have all : sums = Finset.univ := by
    apply Finset.eq_univ_of_card
    change (B.powerset.image _).card = _
    rw [Finset.card_image_iff.mpr (subset_sum_injective B w hind),Finset.card_powerset,hB,size]
  obtain ⟨u,hu⟩ := nonzero_bit_one f hf
  have hu' : u ∈ sums := all ▸ Finset.mem_univ _
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hu'
  by_contra! hn
  have hz : ∀ i ∈ S, f (w i) = 0 := by
    intro i hi
    exact ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _).resolve_right
      (hn i (Finset.mem_powerset.mp hS hi))
  rw [map_sum,Finset.sum_eq_zero hz] at hu
  exact zero_ne_one hu

end
end Graham
