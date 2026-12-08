import Graham.Windows
import Mathlib.Combinatorics.Pigeonhole

namespace Graham

open scoped BigOperators

/-- The one-based bit prescription 1^d 0^d 1^d e 1^d 0^d. -/
def windowBit (d : ℕ) (e : ZMod 2) (j : ℕ) : ZMod 2 :=
  if j ≤ d then 1 else if j ≤ 2*d then 0 else if j ≤ 3*d then 1
  else if j = 3*d+1 then e else if j ≤ 4*d+1 then 1 else 0

/-- Every zero can be appended under the paper's rule: the index d sites
earlier belongs to the same complete pattern and carries a one. -/
theorem zero_has_earlier_one {d j : ℕ} (hd : 0 < d) (hj : 1 ≤ j)
    (hmax : j ≤ 5*d+1) (e : ZMod 2) (hz : windowBit d e j = 0) :
    d < j ∧ windowBit d e (j-d) = 1 := by
  have hjd : d < j := by
    by_contra! h
    simp [windowBit, h] at hz
  refine ⟨hjd, ?_⟩
  by_cases h₂ : j ≤ 2*d
  · simp [windowBit, show j-d ≤ d by omega]
  by_cases h₃ : j ≤ 3*d
  · simp [windowBit, not_le.mpr hjd, h₂, h₃] at hz
  by_cases hc : j = 3*d+1
  · simp [windowBit, show ¬j-d ≤ d by omega, show ¬j-d ≤ 2*d by omega, show j-d ≤ 3*d by omega]
  have h₄ : ¬j ≤ 4*d+1 := by
    intro h
    simp [windowBit, not_le.mpr hjd, h₂, h₃, hc, h] at hz
  simp [windowBit, show ¬j-d ≤ d by omega, show ¬j-d ≤ 2*d by omega,
    show ¬j-d ≤ 3*d by omega, show j-d ≠ 3*d+1 by omega, show j-d ≤ 4*d+1 by omega]

theorem zero_buffers {d j : ℕ} (e : ZMod 2)
    (hj : (d < j ∧ j ≤ 2*d) ∨ (4*d+1 < j ∧ j ≤ 5*d+1)) :
    windowBit d e j = 0 := by
  unfold windowBit
  rcases hj with hj | hj <;> split_ifs <;> first | rfl | omega

/-- Choose the middle bit so the marked sites in the changed range
have odd sum. The other marked sites may be in arbitrary positions. -/
theorem choose_middle_bit (d : ℕ) (U : Finset ℕ) (hm : 3*d+1 ∈ U) :
    ∃ e, (∑ j ∈ U, windowBit d e j) = 1 := by
  let mark := 3*d+1
  let other := ∑ j ∈ U.erase mark, windowBit d 0 j
  let e : ZMod 2 := 1-other
  refine ⟨e, ?_⟩
  have center : windowBit d e mark = e := by
    unfold windowBit mark
    split_ifs <;> first | rfl | omega
  have off (j : ℕ) (hj : j ∈ U.erase mark) : windowBit d e j = windowBit d 0 j := by
    have hne : j ≠ 3*d+1 := (Finset.mem_erase.mp hj).1
    simp only [windowBit, hne, if_false]
  rw [← Finset.add_sum_erase U (windowBit d e) (show mark ∈ U from hm), center,
    Finset.sum_congr rfl off]
  change 1-other+other = 1
  abel

/-- A single residue class provides sufficiently many marks with disjoint
length-m windows. This replaces the greedy selection in the written proof. -/
theorem separated_marks (U : Finset ℤ) (m a : ℕ) [NeZero m] (hm : m*a ≤ U.card) :
    ∃ M ⊆ U, a ≤ M.card ∧
      ∀ x ∈ M, ∀ y ∈ M, x < y → (m : ℤ) ≤ y-x := by
  classical
  let f (i : ℤ) := (i : ZMod m)
  obtain ⟨r,_,hr⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (s := U) (t := Finset.univ) (n := a) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty (by simpa using hm)
  refine ⟨U.filter (fun j => f j = r), Finset.filter_subset _ _, hr, ?_⟩
  intro x hx y hy hxy
  have h := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  exact Int.le_of_dvd (sub_pos.mpr hxy) ((ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp h)

end Graham
