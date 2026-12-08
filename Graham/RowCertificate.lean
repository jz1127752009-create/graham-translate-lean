import Graham.Interval
import Graham.Cyclic

namespace Graham

open scoped BigOperators
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- A uniform nonzero row functional on a global binary column matrix gives a
certificate when each pattern spans all k coordinates. The spanning condition
is stated in its dual form: every nonzero functional hits every pattern. -/
def certificateOfRows (B : Finset (Finset I)) (M : I → Finset K)
    (span : ∀ L : Finset K, L ≠ ∅ → Blocking B (rowSupport M L)) :
    Certificate B ((2 : ℝ)^Fintype.card K)⁻¹ where
  mass D := ((2 : ℝ)^Fintype.card K)⁻¹ *
    ∑ L : Finset K, if L ≠ ∅ ∧ rowSupport M L = D then (1 : ℝ) else 0
  supported D h := by
    have hterm (L : Finset K) : ¬ (L ≠ ∅ ∧ rowSupport M L = D) := by
      rintro ⟨hl,rfl⟩
      exact h (span L hl)
    simp [hterm]
  total := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have count (L : Finset K) : (∑ D : Finset I, if L ≠ ∅ ∧ rowSupport M L = D then
      (1 : ℝ) else 0) = 1 - (if L = ∅ then 1 else 0) := by
      by_cases h : L = ∅ <;> simp [h]
    simp_rw [count]
    rw [Finset.sum_sub_distrib]
    simp [mul_sub, Fintype.card_finset]
  spectralFloor U := by
    let q : ℝ := 2^Fintype.card K
    have hq : 0 < q := by dsimp [q]; positivity
    have hterm (L : Finset K) :
        (∑ D : Finset I, (if L ≠ ∅ ∧ rowSupport M L = D then (1 : ℝ) else 0) * walsh U D) =
        if L = ∅ then 0 else walsh U (rowSupport M L) := by
      by_cases h : L = ∅ <;> simp [h, ite_mul]
    unfold fourier
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hterm]
    rw [nonzero_row_character]
    change -q⁻¹ ≤ q⁻¹ * ((if columnSum M U = ∅ then q else 0)-1)
    split_ifs <;> simp [mul_sub, hq.ne'] <;> linarith

/-- Sharp upper bound and an attaining family, directly from a column
assignment. Unlike the signed-cut proof, this sufficient condition asks for
one matrix on the entire ground set. -/
theorem exactMaximum_of_rows {B : Finset (Finset I)} {L : Finset I} (hL : L ∈ B)
    (M : I → Finset K) (hk : Fintype.card K = L.card)
    (span : ∀ R : Finset K, R ≠ ∅ → Blocking B (rowSupport M R)) :
    ExactMaximum B (2^(Fintype.card I - L.card)) := by
  apply exactMaximum_of_certificate hL
  simpa only [hk] using certificateOfRows B M span

end
end Graham
