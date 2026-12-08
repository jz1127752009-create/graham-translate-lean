import Graham.Estimates

namespace Graham

open Classical
open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- At most half the vectors of an additive subgroup have bit one. This also
covers a subgroup contained in the kernel, where there are none. -/
theorem bit_one_half (H : AddSubgroup V) (f : V →+ ZMod 2) :
    2 * (Finset.univ.filter (fun x : V => x ∈ H ∧ f x = 1)).card ≤
      (Finset.univ.filter (fun x : V => x ∈ H)).card := by
  classical
  let whole := Finset.univ.filter (fun x : V => x ∈ H)
  let ones := Finset.univ.filter (fun x : V => x ∈ H ∧ f x = 1)
  change 2*ones.card ≤ whole.card
  have hsub : ones ⊆ whole := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  by_cases hn : ones.Nonempty
  · obtain ⟨z, hz⟩ := hn
    obtain ⟨hzH, hz1⟩ := (Finset.mem_filter.mp hz).2
    have hinj : ones.card ≤ (whole \ ones).card := by
      apply Finset.card_le_card_of_injOn (fun x => x-z)
      · intro x hx
        obtain ⟨hxH, hx1⟩ := (Finset.mem_filter.mp hx).2
        have hzero : f (x-z) = 0 := by rw [map_sub, hx1, hz1, sub_self]
        simp [whole, ones, H.sub_mem hxH hzH, hzero]
      · intro x _ y _ h
        simpa using congrArg (fun t => t+z) h
    rw [Finset.card_sdiff hsub] at hinj
    have := Finset.card_le_card hsub
    omega
  · have hz : ones = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hz]

private theorem powers_two_sum_succ (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 : ℕ)^i) + 1 = 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Greedy column choices after the largest forbidden hyperplane has been
removed. The index m in this statement is k-2. -/
theorem extension_card (m : ℕ) (outer : Finset V) (forbid : ℕ → Finset V)
    (ho : outer.card = 2^(m+1))
    (hs : ∀ i ∈ Finset.range m, (outer ∩ forbid i).card ≤ 2^i) :
    2^m+1 ≤ (outer \ (Finset.range m).biUnion forbid).card := by
  classical
  let blocked := (Finset.range m).biUnion (fun i => outer ∩ forbid i)
  have hb : blocked.card ≤ ∑ i ∈ Finset.range m, 2^i :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum hs)
  have hsub : blocked ⊆ outer := by
    intro x hx
    obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hx').1
  have heq : outer \ (Finset.range m).biUnion forbid = outer \ blocked := by
    ext x
    by_cases h : x ∈ outer <;> simp [blocked, h]
  rw [heq, Finset.card_sdiff hsub, ho, pow_succ]
  have := powers_two_sum_succ m
  omega

/-- If E contains more than q/4 choices and each bit level occupies at most
q/4 sites of the surrounding half-space, either bit can be prescribed. -/
theorem prescribe_bit (outer E : Finset V) (g : V → ZMod 2) (b : ZMod 2) (t : ℕ)
    (he : E ⊆ outer) (hsize : t < E.card)
    (hopp : (outer.filter fun x => g x ≠ b).card ≤ t) : ∃ x ∈ E, g x = b := by
  by_contra! hf
  have hsub : E ⊆ outer.filter (fun x => g x ≠ b) :=
    fun x hx => Finset.mem_filter.mpr ⟨he hx, hf x hx⟩
  exact (not_le_of_gt hsize) ((Finset.card_le_card hsub).trans hopp)

end
end Graham
