import Graham.BitChoices
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Pi

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

abbrev Column (k : ℕ) := Fin k → ZMod 2

def dotForm {k : ℕ} (c : Column k) : Column k →+ ZMod 2 where
  toFun v := ∑ i, c i * v i
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

theorem dotForm_injective (k : ℕ) : Function.Injective (@dotForm k) := by
  intro x y h
  funext i
  have he := DFunLike.congr_fun h (fun j => if j = i then (1 : ZMod 2) else 0)
  simpa [dotForm, mul_ite] using he

/-- Fewer than k assigned positions have a common nonzero annihilating
functional, by comparing evaluations of all 2^k coordinate functionals. -/
theorem annihilator_of_few {k : ℕ} (A : Finset ℤ) (hk : A.card < k)
    (v : ℤ → Column k) : ∃ g : Column k →+ ZMod 2, g ≠ 0 ∧ ∀ i ∈ A, g (v i) = 0 := by
  let obs (c : Column k) (i : A) := dotForm c (v i.val)
  have card : Fintype.card (A → ZMod 2) < Fintype.card (Column k) := by
    simpa [Column, Fintype.card_fun, ZMod.card] using (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)
  obtain ⟨c,c',hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt obs card
  refine ⟨dotForm c-dotForm c', sub_ne_zero.mpr (fun h => hne (dotForm_injective k h)), ?_⟩
  intro i hi
  exact sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)

/-- Quantitative two-bit prescription. If an old column in the translate
anchored at its maximum has f-value one, either f-value is legal at t. -/
theorem legal_either_bit (A : Finset ℤ) (a t d : ℤ) (w : ℤ → Column (A.card+1))
    (f : Column (A.card+1) →+ ZMod 2) (hA : A.Nonempty) (ha : ∀ i ∈ A, i < a)
    (marked : ∃ i ∈ A, f (w (i+(t-a))) = 1)
    (old : legalOn (insert a A) ((Finset.Icc (t-d) t).erase t) w) (b : ZMod 2) :
    ∃ v ∈ legalExtensions (insert a A) d t w, f v = b := by
  obtain ⟨g,hg0,hg⟩ := annihilator_of_few A (Nat.lt_succ_self A.card) (fun i => w (i+(t-a)))
  obtain ⟨u,hu⟩ := nonzero_bit_one g hg0
  let E := Finset.univ.filter (fun v => g v = 1)
  have hc := bit_fibers Finset.univ g u hu (by simp) 1
  change 2*E.card = Fintype.card (Column (A.card+1)) at hc
  simp only [Column, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ] at hc
  obtain ⟨i,hi,hfi⟩ := marked
  have size := bit_fibers E f (w (i+(t-a))) hfi (by simp [E, hg i hi]) b
  have budget := budget_off_last A a t w g hA ha hg
  by_contra! no
  have hs : E.filter (fun v => f v = b) ⊆
      (forbiddenSet (insert a A) w t).filter (fun v => g v = 1) := by
    intro v hv
    obtain ⟨hE,hb⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨by
      by_contra hn
      exact no v (legal_extension_of_avoid _ _ _ _ old v hn) hb, (Finset.mem_filter.mp hE).2⟩
  have cmp := Finset.card_le_card hs
  let count := (E.filter (fun v => f v = b)).card
  have hc' : 2*count = E.card := by
    convert size using 2
  have cmp' : count ≤ ((forbiddenSet (insert a A) w t).filter (fun v => g v = 1)).card := by
    convert cmp using 1
  omega

/-- At least q/4+1 continuations are available at a full entrance,
where q=2^(A.card+1). The counting proof also applies to a shorter
entrance whose earlier sites satisfy the legal-memory condition. -/
theorem quantitative_legal_choices (A : Finset ℤ) (a t d : ℤ) (w : ℤ → Column (A.card+1))
    (hA : A.Nonempty) (ha : ∀ i ∈ A, i < a)
    (old : legalOn (insert a A) ((Finset.Icc (t-d) t).erase t) w) :
    2^(A.card-1)+1 ≤ (legalExtensions (insert a A) d t w).card := by
  obtain ⟨g,hg0,hg⟩ := annihilator_of_few A (Nat.lt_succ_self A.card) (fun i => w (i+(t-a)))
  obtain ⟨u,hu⟩ := nonzero_bit_one g hg0
  let E := Finset.univ.filter (fun v => g v = 1)
  let bad := (forbiddenSet (insert a A) w t).filter (fun v => g v = 1)
  have hc := bit_fibers Finset.univ g u hu (by simp) 1
  change 2*E.card = Fintype.card (Column (A.card+1)) at hc
  simp only [Column,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ] at hc
  have hb : 2*bad.card+2 ≤ 2^A.card := budget_off_last A a t w g hA ha hg
  have small : bad ⊆ E := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  have hs : E \ bad ⊆ legalExtensions (insert a A) d t w := by
    intro v hv
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hv
    apply legal_extension_of_avoid _ _ _ _ old
    intro hh
    exact hn (Finset.mem_filter.mpr ⟨hh,(Finset.mem_filter.mp he).2⟩)
  have cnt := Finset.card_le_card hs
  rw [Finset.card_sdiff small] at cnt
  have pow : 2^(A.card-1)*2 = 2^A.card := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.mpr hA)]
  omega

end
end Graham
