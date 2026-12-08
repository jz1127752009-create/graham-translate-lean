import Graham.RowCertificate
import Mathlib.Tactic.Abel
import Graham.SpectralCeiling

namespace Graham

/-- Greedy three-colouring of the edges x -- x+t. When inserting a vertex,
only its predecessor and successor can already have a conflicting colour. -/
private theorem three_colours {I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup I]
    {t : I} (ht : t ≠ 0) : ∃ c : I → Fin 3, ∀ x, c x ≠ c (x+t) := by
  let third : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
  have step (S : Finset I) :
      ∃ c : I → Fin 3, ∀ x ∈ S, x+t ∈ S → c x ≠ c (x+t) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨k,hn,hp⟩ := third (c (a+t)) (c (a-t))
      refine ⟨fun x => if x = a then k else c x, ?_⟩
      intro x hx hx'
      by_cases he : x = a
      · subst x
        have hs : a+t ≠ a := by simpa using ht
        simpa [hs] using hn
      · by_cases hnext : x+t = a
        · have hpred : x = a-t := eq_sub_iff_add_eq.mpr hnext
          have hdiff : c x ≠ k := by rw [hpred]; exact hp.symm
          simpa [he, hnext] using hdiff
        · have hxs := (Finset.mem_insert.mp hx).resolve_left he
          have hys := (Finset.mem_insert.mp hx').resolve_left hnext
          simpa [he, hnext] using hc x hxs hys
  obtain ⟨c,hc⟩ := step Finset.univ
  exact ⟨c, fun x => hc x (Finset.mem_univ _) (Finset.mem_univ _)⟩

private def colourColumn (c : Fin 3) : Finset (Fin 2) :=
  if c = 0 then {0} else if c = 1 then {1} else {0,1}

private theorem two_columns_hit (L : Finset (Fin 2)) (hL : L ≠ ∅)
    (a b : Fin 3) (hab : a ≠ b) :
    walsh L (colourColumn a) = -1 ∨ walsh L (colourColumn b) = -1 := by
  rw [walsh_swap L (colourColumn a), walsh_swap L (colourColumn b)]
  have hbits : 0 ∈ L ∨ 1 ∈ L := by
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hL
    fin_cases i <;> simp_all
  by_cases h0 : (0 : Fin 2) ∈ L <;> by_cases h1 : (1 : Fin 2) ∈ L <;>
    fin_cases a <;> fin_cases b <;> norm_num [colourColumn, walsh, signAt, h0, h1] at *

/-- Unconditional two-point case, including composite moduli and all
nonzero steps regardless of their additive order. -/
theorem cyclic_two_points (n : ℕ) [NeZero n] (A : Finset (ZMod n)) (hk : A.card = 2) :
    ExactMaximum (orbit A) (2^(n-2)) := by
  classical
  obtain ⟨a,b,hab,hA⟩ := Finset.card_eq_two.mp hk
  have ht : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨c,hc⟩ := three_colours ht
  let M (i : ZMod n) := colourColumn (c i)
  have span (R : Finset (Fin 2)) (hR : R ≠ ∅) : Blocking (orbit A) (rowSupport M R) := by
    intro B hB
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hB
    have hdiff : c (a+s) ≠ c (b+s) := by
      convert hc (a+s) using 2 <;> abel
    rcases two_columns_hit R hR _ _ hdiff with h | h
    · refine ⟨a+s, Finset.mem_image.mpr ⟨a, by simp [hA], rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine ⟨b+s, Finset.mem_image.mpr ⟨b, by simp [hA], rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have bound := exactMaximum_of_rows (self_mem_orbit A) M (by simp [hk]) span
  simpa only [ZMod.card, hk] using bound

end Graham
