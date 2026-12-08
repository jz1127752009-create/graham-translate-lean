import Graham.WordLaw
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Graham

open scoped BigOperators Matrix

/-- The finite stationary law used in Section 3.1. Positivity, but neither
irreducibility nor aperiodicity, is needed for its construction. -/
theorem stationary_distribution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      ∀ j, ∑ i, π i * P i j = π j := by
  classical
  have hright : P *ᵥ (1 : S → ℝ) = 1 := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using hr i
  have hdet : (1-P).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨(1 : S → ℝ), one_ne_zero, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hright, sub_self]⟩
  obtain ⟨h, hne, hleft⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hleft
  have hh (j : S) : h j = ∑ i, h i * P i j := congrFun hleft j
  let u (i : S) := |h i|
  have hle (j : S) : u j ≤ ∑ i, u i * P i j := by
    calc
      u j = |∑ i, h i * P i j| := congrArg abs (hh j)
      _ ≤ ∑ i, |h i * P i j| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp [u, abs_mul, abs_of_nonneg (hp _ _)]
  have htot : (∑ j, ∑ i, u i * P i j) = ∑ j, u j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hr, mul_one]
  have heq (j : S) : ∑ i, u i * P i j = u j := by
    have hgap : (∑ j, ((∑ i, u i * P i j) - u j)) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    have hone := Finset.single_le_sum (f := fun j => (∑ i, u i * P i j) - u j)
      (fun j _ => sub_nonneg.mpr (hle j)) (Finset.mem_univ j)
    rw [hgap] at hone
    exact le_antisymm (sub_nonpos.mp hone) (hle j)
  have hpos : 0 < ∑ i, u i := by
    obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (abs_pos.mpr hi) (Finset.single_le_sum
      (f := u) (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))
  refine ⟨fun i => u i / ∑ j, u j, fun i => div_nonneg (abs_nonneg _) hpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · intro j
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, heq]

/-- Stationary entrance distribution for the actual uniform legal-column law. -/
theorem stationary_legal_memory {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (A : Finset ℤ) (d : ℕ) (hcard : 2^A.card ≤ Fintype.card V) :
    ∃ π : Memory A d V → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      ∀ j, ∑ i, π i * legalTransition i j = π j := by
  classical
  letI := memory_nonempty (V := V) A d hcard
  exact stationary_distribution legalTransition legalTransition_nonneg
    (fun s => legalTransition_total s hcard)

/-- One normalized, two-sided consistent law for every interval length.
It samples each appended column uniformly from the actual legal set. -/
theorem consistent_legal_words {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (A : Finset ℤ) (d : ℕ) (hcard : 2^A.card ≤ Fintype.card V) :
    ∃ π : Memory A d V → ℝ,
      let μ := wordMass π legalEmission
      μ [] = 1 ∧ (∀ w, 0 ≤ μ w) ∧ (∀ w, ∑ v, μ (v::w) = μ w) ∧
      (∀ w, ∑ v, μ (w++[v]) = μ w) := by
  classical
  obtain ⟨π,hp,ht,hs⟩ := stationary_legal_memory (V := V) A d hcard
  use π
  refine ⟨by simpa [wordMass,pathMass] using ht,?_,?_,?_⟩
  · intro w
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (hp _) (pathMass_nonneg _ _ _ _)
    intro i v j
    unfold legalEmission
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  · apply wordMass_drop_left
    simpa only [legalEmission_transition] using hs
  · exact wordMass_drop_right π legalEmission (fun s => legalEmission_total s hcard)

end Graham
