import Graham.Prescribe
import Graham.BitWindow

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

/-- Realize a full prescribed bit word after any legal entrance memory.
All its transitions are uniform legal steps of mass at least 1/q. -/
theorem realize_bits (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (s : ℤ) (w : ℤ → Column (A.card+1)) (f : Column (A.card+1) →+ ZMod 2) (hf : f ≠ 0)
    (b : ℕ → ZMod 2) (m : ℕ)
    (rule : ∀ j, 1 ≤ j → j ≤ m → b j = 0 → d < j ∧ b (j-d) = 1)
    (entrance : legalOn (insert (d:ℤ) A) (Finset.Icc (s-d) s) w) :
    ∃ v : ℤ → Column (A.card+1), (∀ i, i ≤ s → v i = w i) ∧
      (∀ j : ℕ, j ≤ m → legalOn (insert (d:ℤ) A) (Finset.Icc (s+j-d) (s+j)) v) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m → f (v (s+j)) = b j ∧
        ((2:ℝ)^(A.card+1))⁻¹ ≤ stepWeight (insert (d:ℤ) A) d (s+j) v) := by
  let X := insert (d:ℤ) A
  have hd₀ : 0 < d := by have := hA 0 h₀; omega
  have hcard : Fintype.card (Column (A.card+1)) = 2^X.card := by
    have hn : (d:ℤ) ∉ A := fun h => (lt_irrefl _) (hA _ h)
    simp [Column,X,Finset.card_insert_of_not_mem hn,Fintype.card_fun,ZMod.card]
  induction m with
  | zero =>
    refine ⟨w,fun _ _ => rfl,?_,?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using entrance
    · intro j hj hj'
      omega
  | succ m ih =>
    obtain ⟨v,hpast,hleg,hstep⟩ := ih (fun j h₁ h₂ => rule j h₁ (by omega))
    let t : ℤ := s+(m+1:ℕ)
    have old : legalOn X ((Finset.Icc (t-d) t).erase t) v := by
      intro a U hU hn
      apply hleg m le_rfl a U _ hn
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp (hU hi)
      obtain ⟨he,hi'⟩ := Finset.mem_erase.mp h₂
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi'
      dsimp [t] at *
      exact Finset.mem_inter.mpr ⟨h₁, Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
    obtain ⟨c,hc,hb⟩ : ∃ c ∈ legalExtensions X d t v, f c = b (m+1) := by
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (b (m+1)) with hz | ho
      · obtain ⟨hj,hprev⟩ := rule (m+1) (by omega) le_rfl hz
        apply legal_either_bit A d t d v f ⟨0,h₀⟩ hA _ old
        refine ⟨0,h₀,?_⟩
        have hp := (hstep (m+1-d) (by omega) (by omega)).1.trans hprev
        dsimp [t]
        convert hp using 3 <;> omega
      · rw [ho]
        exact legal_one_bit X d t v f hf ⟨d,Finset.mem_insert_self _ _⟩ hcard.ge old
    let v' := Function.update v t c
    have earlier (i : ℤ) (hi : i < t) : v' i = v i := Function.update_of_ne hi.ne _ _
    have at_t : v' t = c := Function.update_self _ _ _
    refine ⟨v',fun i hi => (earlier i (by dsimp [t]; omega)).trans (hpast i hi), ?_, ?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with h | rfl
      · apply (legalOn_congr _ _ _ v' ?_).mp (hleg j (by omega))
        intro i hI
        exact (earlier i (by have := (Finset.mem_Icc.mp hI).2; dsimp [t]; omega)).symm
      · exact (mem_legalExtensions X d t v c).mp hc
    · intro j hj hm
      rcases lt_or_eq_of_le hm with h | rfl
      · obtain ⟨hbit,hw⟩ := hstep j hj (by omega)
        have hbefore : s+j < t := by dsimp [t]; omega
        rw [earlier _ hbefore]
        exact ⟨hbit, (stepWeight_local X (by omega : 0 ≤ (d:ℤ)) (s+j) v' v
          (fun i _ hi => earlier _ (lt_of_le_of_lt hi hbefore))) ▸ hw⟩
      · change f (v' t) = _ ∧ _ ≤ stepWeight X d t v'
        rw [at_t]
        refine ⟨hb, ?_⟩
        have he : legalExtensions X d t v' = legalExtensions X d t v := by
          ext z
          simp [mem_legalExtensions, v', Function.update_idem]
        simp only [stepWeight, at_t, he, hc, if_true]
        apply inv_anti₀ (by exact_mod_cast Finset.card_pos.mpr ⟨c,hc⟩)
        exact_mod_cast (show (legalExtensions X d t v).card ≤ 2^(A.card+1) by
          simpa [Column, Fintype.card_fun, ZMod.card] using Finset.card_le_univ (legalExtensions X d t v))

end
end Graham
