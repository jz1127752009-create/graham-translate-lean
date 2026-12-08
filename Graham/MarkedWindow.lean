import Graham.PrescribedPath
import Graham.GoodPair

namespace Graham

open scoped BigOperators
noncomputable section
open Classical
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Build the two zero guards and the odd translation from the marked position.
s is the integer just before the first of the 5d+1 prescribed sites. -/
theorem marked_window_at (d : ℕ) (hd : 0 < d) (s : ℤ) (U : Finset ℤ)
    (hmark : s+3*(d:ℤ)+1 ∈ U) (f : V →ₗ[ZMod 2] ZMod 2) :
    ∃ (B : MarkedBlock V (d:ℤ) U) (e : ZMod 2),
      B.first = s+2*d+1 ∧ B.last = s+5*d+1 ∧
      B.tested = Finset.Icc (s+1) (s+5*d+1) ∧ B.form = f ∧
      B.bit = fun i => windowBit d e (i-s).toNat := by
  let X := Finset.Icc (s+2*d+1) (s+5*d+1)
  let rank (i : ℤ) := (i-s).toNat
  let active := U.filter (fun i => i ∈ X)
  let R := active.image rank
  have center : 3*d+1 ∈ R := by
    refine Finset.mem_image.mpr ⟨s+3*(d:ℤ)+1,Finset.mem_filter.mpr ⟨hmark,?_⟩,?_⟩
    · apply Finset.mem_Icc.mpr; constructor <;> omega
    · dsimp [rank]; omega
  obtain ⟨e,he⟩ := choose_middle_bit d R center
  let B : MarkedBlock V (d:ℤ) U := {
    first := s+2*d+1
    last := s+5*d+1
    tested := Finset.Icc (s+1) (s+5*d+1)
    bit := fun i => windowBit d e (rank i)
    form := f
    contains := fun i hi => by
      obtain ⟨hb,hc⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega,hc⟩
    leftGuard := fun i hl hr => by
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,zero_buffers e (Or.inl ?_)⟩
      dsimp [rank]; constructor <;> omega
    rightGuard := fun i hl hr => by
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,hr⟩,zero_buffers e (Or.inr ?_)⟩
      dsimp [rank]; constructor <;> omega
    odd := by
      change (∑ i ∈ U, if i ∈ X then windowBit d e (rank i) else 0) = 1
      rw [← Finset.sum_filter]
      change (∑ i ∈ active, windowBit d e (rank i)) = 1
      rw [← he]
      apply Eq.symm
      apply Finset.sum_image
      intro i hi j hj eq
      have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).2).1
      have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).2).1
      dsimp [rank] at eq
      omega
  }
  exact ⟨B,e,rfl,rfl,rfl,rfl,rfl⟩

end
end Graham
