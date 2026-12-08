import Graham.LegalPaths

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

/-- Integer coordinates and prescribed bits of one successful block. -/
structure MarkedBlock (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    (d : ℤ) (U : Finset ℤ) where
  first : ℤ
  last : ℤ
  tested : Finset ℤ
  bit : ℤ → ZMod 2
  form : V →ₗ[ZMod 2] ZMod 2
  contains : Finset.Icc first last ⊆ tested
  leftGuard : ∀ i, first-d ≤ i → i < first → i ∈ tested ∧ bit i = 0
  rightGuard : ∀ i, last-d < i → i ≤ last → i ∈ tested ∧ bit i = 0
  odd : (∑ i ∈ U, if i ∈ Finset.Icc first last then bit i else 0) = 1

variable {d : ℤ} {U : Finset ℤ}

def MarkedBlock.matches (B : MarkedBlock V d U) (w : ℤ → V) : Prop :=
  ∀ i ∈ B.tested, B.form (w i) = B.bit i

/-- Finite class of full paths on which both prescribed blocks succeed. -/
def PairWords (J : Finset ℤ) (B C : MarkedBlock V d U) : Set (ℤ → V) :=
  {w | (∀ i, i ∉ J → w i = 0) ∧ B.matches w ∧ C.matches w}

instance pairWordsFintype (J : Finset ℤ) (B C : MarkedBlock V d U) :
    Fintype (PairWords J B C) := by
  apply Fintype.ofInjective (fun (w : PairWords J B C) (i : J) => w.val i.val)
  intro x y eq
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ J
  · exact congrFun eq ⟨i,hi⟩
  · exact (x.property.1 i hi).trans (y.property.1 i hi).symm

private theorem stays_in_pair (J : Finset ℤ) (B C : MarkedBlock V d U)
    (dis : Disjoint B.tested C.tested) (u : V) (hu : B.form u = 0) (w : ℤ → V)
    (hw : w ∈ PairWords J B C) :
    changeWindow (Finset.Icc B.first B.last) B.form u w ∈ PairWords J B C := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hz := hw.1 i hi
    simp [changeWindow,hz,shear]
  · intro i hi
    exact (changeWindow_bit _ _ hu w i).trans (hw.2.1 i hi)
  · intro i hi
    have hn : i ∉ Finset.Icc B.first B.last :=
      fun h => Finset.disjoint_left.mp dis (B.contains h) hi
    simpa [changeWindow,hn] using hw.2.2 i hi

private theorem transformed_pair (J : Finset ℤ) (B C : MarkedBlock V d U)
    (dis : Disjoint B.tested C.tested) (u : V) (hu : B.form u = 0)
    (A steps : Finset ℤ) (hd : 0 ≤ d) (entrance : (ℤ → V) → ℝ)
    (fixed : ∀ w, entrance (changeWindow (Finset.Icc B.first B.last) B.form u w) = entrance w) :
    ∃ e : PairWords J B C ≃ PairWords J B C,
      (∀ x, entrance (e x).val * (∏ t ∈ steps, stepWeight A d t (e x).val) =
        entrance x.val * (∏ t ∈ steps, stepWeight A d t x.val)) ∧
      ∀ x, (∑ i ∈ U, (e x).val i) = (∑ i ∈ U, x.val i) + u := by
  let e := successfulWindowEquiv (PairWords J B C) _ _ u hu (stays_in_pair J B C dis u hu)
  refine ⟨e,?_,?_⟩
  · intro x
    change entrance (changeWindow _ _ _ _) * _ = _
    rw [fixed]
    congr 1
    apply legal_path_weight_invariant _ _ _ _ _ hu _ _ _ hd
    · intro i hl hr
      obtain ⟨hi,hzero⟩ := B.leftGuard i hl hr
      exact (x.property.2.1 i hi).trans hzero
    · intro i hl hr
      obtain ⟨hi,hzero⟩ := B.rightGuard i hl hr
      exact (x.property.2.1 i hi).trans hzero
  · intro x
    apply changeWindow_sum
    convert B.odd using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ Finset.Icc B.first B.last
    · simpa only [hi, if_true] using x.property.2.1 i (B.contains hi)
    · simp [hi]

/-- For actual products of uniform legal-step weights, the success class has
exactly equal mass in every fiber of the marked-site column sum.
The entrance mass may be arbitrary on coordinates before the blocks. -/
theorem legal_pair_uniform (J : Finset ℤ) (B C : MarkedBlock V d U)
    (dis : Disjoint B.tested C.tested) (distinct : B.form ≠ C.form) (nz : C.form ≠ 0)
    (A steps : Finset ℤ) (hd : 0 ≤ d) (entrance : (ℤ → V) → ℝ)
    (fixedB : ∀ u, B.form u = 0 → ∀ w,
      entrance (changeWindow (Finset.Icc B.first B.last) B.form u w) = entrance w)
    (fixedC : ∀ u, C.form u = 0 → ∀ w,
      entrance (changeWindow (Finset.Icc C.first C.last) C.form u w) = entrance w) (v : V) :
    let mass (x : PairWords J B C) := entrance x.val * ∏ t ∈ steps, stepWeight A d t x.val
    let total (x : PairWords J B C) := ∑ i ∈ U, x.val i
    (Fintype.card V : ℝ) * fiberMass mass total v = ∑ x, mass x := by
  dsimp only
  obtain ⟨z,hz,hz'⟩ := separating_vector B.form C.form distinct nz
  apply two_window_fiber B.form C.form hz hz'
  · exact fun u hu => transformed_pair J B C dis u hu A steps hd entrance (fixedB u hu)
  · intro u hu
    have swap : PairWords J B C = PairWords J C B := by
      ext w
      simp [PairWords, and_left_comm, and_comm]
    rw [swap]
    exact transformed_pair J C B dis.symm u hu A steps hd entrance (fixedC u hu)

end
end Graham
