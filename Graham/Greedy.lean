import Graham.LegalPaths

namespace Graham

open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- A possible dependence ending at t is indexed by the nonempty subset
of pattern positions taking part in it. Its largest position aligns with t. -/
def forbiddenValue (w : ℤ → V) (t : ℤ) (S : Finset ℤ) : V :=
  if h : S.Nonempty then
    -(∑ a ∈ S.erase (S.max' h), w (a+(t-S.max' h))) else 0

def forbiddenSet (A : Finset ℤ) (w : ℤ → V) (t : ℤ) : Finset V :=
  (A.powerset.erase ∅).image (forbiddenValue w t)

theorem legal_extension_of_avoid (A : Finset ℤ) (d t : ℤ) (w : ℤ → V)
    (old : legalOn A ((Finset.Icc (t-d) t).erase t) w)
    (v : V) (hv : v ∉ forbiddenSet A w t) : v ∈ legalExtensions A d t w := by
  classical
  apply (mem_legalExtensions A d t w v).mpr
  intro s U hu hU zeroSum
  by_cases ht : t ∈ U
  · let S := U.image (fun i => i-s)
    have hs : S.Nonempty := hU.image _
    have hS : S ⊆ A := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hu hi)).1
      simpa [← eq] using ha
    have hmax : S.max' hs = t-s := by
      apply le_antisymm
      · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (S.max'_mem hs)
        have := (Finset.mem_Icc.mp (Finset.mem_inter.mp (hu hi)).2).2
        omega
      · exact S.le_max' _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
    have erase : S.erase (t-s) = (U.erase t).image (fun i => i-s) := by
      ext a
      constructor
      · intro h
        obtain ⟨hne,hh⟩ := Finset.mem_erase.mp h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
        exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨by omega,hi⟩,rfl⟩
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_image.mpr ⟨i,hh,rfl⟩⟩
    have hsums : forbiddenValue w t S = -(∑ i ∈ U.erase t, w i) := by
      rw [forbiddenValue, dif_pos hs, hmax, erase, Finset.sum_image]
      · simp
      · intro i _ j _ eq
        omega
    have hsum : (∑ i ∈ U.erase t, Function.update w t v i) = ∑ i ∈ U.erase t, w i :=
      Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
    rw [← Finset.add_sum_erase U _ ht, Function.update_self, hsum] at zeroSum
    apply hv
    exact Finset.mem_image.mpr ⟨S,Finset.mem_erase.mpr ⟨hs.ne_empty,Finset.mem_powerset.mpr hS⟩,
      hsums.trans (eq_neg_of_add_eq_zero_left zeroSum).symm⟩
  · apply old s U (fun i hi => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hu hi)).1, Finset.mem_erase.mpr
        ⟨fun eq => ht (eq ▸ hi), (Finset.mem_inter.mp (hu hi)).2⟩⟩) hU
    rw [← zeroSum]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ t := fun eq => ht (eq ▸ hi)
    exact (Function.update_of_ne hne _ _).symm

/-- Greedy extension for ordinary translates. There are at most 2^k-1
forbidden values, even when all earlier columns have already been fixed. -/
theorem exists_legal_extension (A : Finset ℤ) (d t : ℤ) (w : ℤ → V)
    (hcard : 2^A.card ≤ Fintype.card V)
    (old : legalOn A ((Finset.Icc (t-d) t).erase t) w) :
    (legalExtensions A d t w).Nonempty := by
  classical
  let family := A.powerset.erase ∅
  let bad := family.image (forbiddenValue w t)
  have hem : (∅ : Finset ℤ) ∈ A.powerset := by simp
  have hsize : bad.card < Fintype.card V := calc
    bad.card ≤ family.card := Finset.card_image_le
    _ < A.powerset.card := Finset.card_erase_lt_of_mem hem
    _ ≤ Fintype.card V := by simpa using hcard
  obtain ⟨v,hv⟩ : ∃ v : V, v ∉ bad := by
    by_contra! all
    have he : bad = Finset.univ := Finset.eq_univ_of_forall all
    simpa [he] using hsize
  exact ⟨v, legal_extension_of_avoid A d t w old v hv⟩

/-- Distinct singleton patterns forbid the same zero vector. Consequently
every legal memory has at least two different continuations for k ≥ 2. -/
theorem two_legal_extensions (A : Finset ℤ) (d t : ℤ) (w : ℤ → V)
    (hk : 2 ≤ A.card) (hcard : 2^A.card ≤ Fintype.card V)
    (old : legalOn A ((Finset.Icc (t-d) t).erase t) w) :
    2 ≤ (legalExtensions A d t w).card := by
  classical
  let F := A.powerset.erase ∅
  have ne : ¬ Set.InjOn (forbiddenValue w t) F := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hk
    intro inj
    have hf (x : ℤ) (hx : x ∈ A) : ({x} : Finset ℤ) ∈ F := by simp [F,hx]
    have eq := inj (hf a ha) (hf b hb) (by simp [forbiddenValue])
    exact hab (by simpa using eq)
  have hlt : (forbiddenSet A w t).card < F.card :=
    lt_of_le_of_ne Finset.card_image_le (fun he => ne (Finset.card_image_iff.mp he))
  have comp : (forbiddenSet A w t)ᶜ ⊆ legalExtensions A d t w :=
    fun v hv => legal_extension_of_avoid _ _ _ _ old v (Finset.mem_compl.mp hv)
  have h := Finset.card_le_card comp
  rw [Finset.card_compl] at h
  have hh : F.card = 2^A.card-1 := by simp [F,Finset.card_erase_of_mem]
  omega

/-- Independent columns on every intersection with an ordinary translate,
including the partial translates at the endpoints. -/
theorem ordinary_legal_word (A : Finset ℤ) (hcard : 2^A.card ≤ Fintype.card V)
    (a : ℤ) (n : ℕ) : ∃ w : ℤ → V, legalOn A (Finset.Ico a (a+n)) w := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro s U hu hn
    obtain ⟨i,hi⟩ := hn
    simpa using (Finset.mem_inter.mp (hu hi)).2
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let t : ℤ := a+n
    have hI : (Finset.Icc (t-(n:ℤ)) t).erase t = Finset.Ico a (a+n) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico, t]
      omega
    obtain ⟨v,hv⟩ := exists_legal_extension A (n:ℤ) t w hcard (hI.symm ▸ hw)
    use Function.update w t v
    have hJ : Finset.Ico a (a+(n+1:ℕ)) = Finset.Icc (t-(n:ℤ)) t := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.cast_add, Nat.cast_one, t]
      omega
    rw [hJ]
    exact (mem_legalExtensions _ _ _ _ _).mp hv


end
end Graham
