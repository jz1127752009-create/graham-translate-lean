import Graham.Fourier
import Mathlib.Data.Fintype.Powerset

namespace Graham

open scoped BigOperators
noncomputable section

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

private theorem sign_prod_cases {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases hf i with h | h <;> rcases ih with g | g <;> simp [h, g]

private theorem sign_cases (X : Finset K) (i : K) : signAt X i = 1 ∨ signAt X i = -1 := by
  by_cases hi : i ∈ X <;> simp [signAt, hi]

/-- Coordinates with value 1 over F₂, encoded by the real character -1. -/
def rowSupport (M : I → Finset K) (L : Finset K) : Finset I :=
  Finset.univ.filter fun j => walsh L (M j) = -1

/-- Binary sum of the columns of M at the positions in U. -/
def columnSum (M : I → Finset K) (U : Finset I) : Finset K :=
  Finset.univ.filter fun i => (∏ j ∈ U, signAt (M j) i) = -1

theorem character_rowSupport (M : I → Finset K) (L : Finset K) (U : Finset I) :
    walsh U (rowSupport M L) = walsh L (columnSum M U) := by
  have hr (j : I) : signAt (rowSupport M L) j = walsh L (M j) := by
    have hcase : walsh L (M j) = 1 ∨ walsh L (M j) = -1 :=
      sign_prod_cases L (signAt (M j)) (sign_cases _)
    rcases hcase with h | h <;> norm_num [signAt, rowSupport, h]
  have hc (i : K) : signAt (columnSum M U) i = ∏ j ∈ U, signAt (M j) i := by
    change (if i ∈ columnSum M U then -1 else 1) = _
    simp only [columnSum, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sign_prod_cases U (fun j => signAt (M j) i) (fun j => sign_cases (M j) i) with h | h <;>
      rw [h] <;> norm_num
  unfold walsh
  simp_rw [hr, hc]
  unfold walsh
  exact Finset.prod_comm

theorem character_sum (S : Finset K) :
    (∑ L : Finset K, walsh L S) = if S = ∅ then (2 : ℝ)^Fintype.card K else 0 := by
  classical
  calc
    _ = ∏ i : K, (signAt S i + 1) := by
      simpa [walsh] using (Fintype.prod_add (signAt S) (fun _ => (1 : ℝ))).symm
    _ = _ := by
      split_ifs with h
      · subst S
        norm_num [signAt]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [signAt, hi])

/-- Total character of the nonzero row functionals, with multiplicities. -/
theorem nonzero_row_character (M : I → Finset K) (U : Finset I) :
    (∑ L : Finset K, if L = ∅ then 0 else walsh U (rowSupport M L)) =
      (if columnSum M U = ∅ then (2 : ℝ)^Fintype.card K else 0) - 1 := by
  classical
  have h (L : Finset K) : (if L = ∅ then 0 else walsh U (rowSupport M L)) =
      walsh L (columnSum M U) - (if L = ∅ then 1 else 0) := by
    by_cases hl : L = ∅
    · simp [hl, walsh_empty_left]
    · simp [hl, character_rowSupport]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, character_sum]
  simp

/-- Probability mass u_J, obtained by choosing a legal matrix and then a
uniform nonzero row functional. The weight w of the matrices is explicit. -/
def intervalMass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (M : Ω → I → Finset K)
    (D : Finset I) : ℝ :=
  (∑ x, w x * ∑ L : Finset K,
    if L ≠ ∅ ∧ rowSupport (M x) L = D then (1 : ℝ) else 0) /
      ((2 : ℝ)^Fintype.card K - 1)

/-- The free-interval Fourier identity in Lemma 15, with both sides
multiplied by q-1. It is valid for every distribution on column matrices. -/
theorem interval_fourier {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → I → Finset K) (hw : ∑ x, w x = 1) (hK : 0 < Fintype.card K)
    (U : Finset I) :
    ((2 : ℝ)^Fintype.card K - 1) * fourier (intervalMass w M) U =
      (2 : ℝ)^Fintype.card K * (∑ x, if columnSum (M x) U = ∅ then w x else 0) - 1 := by
  classical
  let q : ℝ := 2^Fintype.card K
  have hq : 1 < q := one_lt_pow₀ (by norm_num) hK.ne'
  have hden : q-1 ≠ 0 := by linarith
  have hsingle (x : Ω) (L : Finset K) :
      (∑ D : Finset I, (if L ≠ ∅ ∧ rowSupport (M x) L = D then (1 : ℝ) else 0) * walsh U D)
      = if L = ∅ then 0 else walsh U (rowSupport (M x) L) := by
    by_cases h : L = ∅ <;> simp [h, ite_mul]
  have heval (x : Ω) :
      (∑ D : Finset I, (∑ L : Finset K, if L ≠ ∅ ∧ rowSupport (M x) L = D then
        (1 : ℝ) else 0) * walsh U D) =
        (if columnSum (M x) U = ∅ then q else 0) - 1 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hsingle]
    exact nonzero_row_character (M x) U
  change (q-1) * _ = q * _ - 1
  unfold fourier intervalMass
  rw [Finset.mul_sum]
  change (∑ D : Finset I, (q-1)*((_/(q-1))*walsh U D)) = _
  simp_rw [← mul_assoc, mul_div_cancel₀ _ hden, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, heval, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, hw, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

end
end Graham
