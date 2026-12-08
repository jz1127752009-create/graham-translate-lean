import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! The cube is the powerset of a finite type. We absorb the paper's factor
`2^(-n)` into the weight. All sums and all entries may be real and signed. -/
namespace Graham

noncomputable section

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def delta (X Y : Finset V) : Finset V := (X \ Y) ∪ (Y \ X)

def signAt (X : Finset V) (i : V) : ℝ := if i ∈ X then -1 else 1

def walsh (T X : Finset V) : ℝ := ∏ i ∈ T, signAt X i

def fourier (m : Finset V → ℝ) (T : Finset V) : ℝ := ∑ D, m D * walsh T D

omit [Fintype V] in
theorem walsh_empty_left (X : Finset V) : walsh ∅ X = 1 := by simp [walsh]
omit [Fintype V] in
theorem walsh_empty_right (T : Finset V) : walsh T ∅ = 1 := by simp [walsh, signAt]

private theorem expand_signs (f : V → ℝ) :
    (∑ T : Finset V, ∏ i ∈ T, f i) = ∏ i, (f i + 1) := by
  classical
  simpa using (Fintype.prod_add f (fun _ => (1 : ℝ))).symm

private theorem triple_sum (D X Y : Finset V) :
    (∑ T : Finset V, walsh T D * walsh T X * walsh T Y) =
      if D = delta X Y then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  let f := fun i : V => signAt D i * signAt X i * signAt Y i
  have expand : (∑ T : Finset V, walsh T D * walsh T X * walsh T Y) =
      ∏ i, (f i + 1) := by
    rw [← expand_signs]
    apply Finset.sum_congr rfl
    intro T _
    simp [f, walsh, Finset.prod_mul_distrib]
  rw [expand]
  split_ifs with heq
  · subst D
    have he : ∀ i : V, f i + 1 = 2 := by
      intro i
      dsimp [f]
      by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
        norm_num [signAt, delta, hx, hy]
    simp [he]
  · obtain ⟨i, hi⟩ : ∃ i : V, ¬ (i ∈ D ↔ i ∈ delta X Y) := by
      by_contra! h
      exact heq (Finset.ext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    dsimp [f]
    by_cases hd : i ∈ D <;> by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
      simp_all [signAt, delta]

theorem inverse_kernel (m : Finset V → ℝ) (X Y : Finset V) :
    (∑ T, fourier m T * walsh T X * walsh T Y) =
      (2 : ℝ) ^ Fintype.card V * m (delta X Y) := by
  classical
  calc
    _ = ∑ T : Finset V, ∑ D : Finset V,
        m D * (walsh T D * walsh T X * walsh T Y) := by
          simp only [fourier, Finset.sum_mul, mul_assoc]
    _ = ∑ D : Finset V, m D * (∑ T : Finset V,
        walsh T D * walsh T X * walsh T Y) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [triple_sum]
      simp [mul_ite, mul_comm]

private theorem square_sum (m : Finset V → ℝ) (F : Finset (Finset V)) :
    (∑ T : Finset V, fourier m T * (∑ X ∈ F, walsh T X)^2) =
      ∑ X ∈ F, ∑ Y ∈ F, (2 : ℝ) ^ Fintype.card V * m (delta X Y) := by
  classical
  calc
    _ = ∑ T : Finset V, ∑ X ∈ F, ∑ Y ∈ F,
        fourier m T * walsh T X * walsh T Y := by
          apply Finset.sum_congr rfl
          intro T _
          calc
            _ = (∑ X ∈ F, fourier m T * walsh T X) * (∑ Y ∈ F, walsh T Y) := by
              rw [← Finset.mul_sum]
              ring
            _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = ∑ X ∈ F, ∑ Y ∈ F, ∑ T : Finset V,
        fourier m T * walsh T X * walsh T Y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun X _ => Finset.sum_comm)
    _ = _ := by simp_rw [inverse_kernel]

/-- Fourier form of the ratio bound. The diagonal mass of the shifted
weight is p, its total mass is one, and it vanishes at off-diagonal
differences inside F. No positivity of the entries of m is used. -/
theorem card_le_of_spectrum (F : Finset (Finset V)) (m : Finset V → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hm : ∑ D, m D = 1) (hpos : ∀ T, 0 ≤ fourier m T)
    (hentries : ∀ X ∈ F, ∀ Y ∈ F, m (delta X Y) = if X = Y then p else 0) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card V * p := by
  classical
  have he : fourier m ∅ = 1 := by simpa [fourier, walsh_empty_left] using hm
  have h := Finset.single_le_sum
    (f := fun T : Finset V => fourier m T * (∑ X ∈ F, walsh T X)^2)
    (fun T _ => mul_nonneg (hpos T) (sq_nonneg _)) (Finset.mem_univ (∅ : Finset V))
  rw [square_sum] at h
  have hrow (X : Finset V) (hx : X ∈ F) :
      (∑ Y ∈ F, (2 : ℝ)^Fintype.card V * m (delta X Y)) = (2 : ℝ)^Fintype.card V * p := by
    calc
      _ = ∑ Y ∈ F, if X = Y then (2 : ℝ)^Fintype.card V * p else 0 := by
        apply Finset.sum_congr rfl
        intro Y hy
        rw [hentries X hx Y hy]
        split_ifs <;> simp
      _ = _ := by simp [hx]
  have hs : (∑ X ∈ F, ∑ Y ∈ F, (2 : ℝ)^Fintype.card V * m (delta X Y)) =
      (F.card : ℝ) * ((2 : ℝ)^Fintype.card V * p) := by
    calc
      _ = ∑ _X ∈ F, (2 : ℝ)^Fintype.card V * p := Finset.sum_congr rfl hrow
      _ = _ := by simp
  simp only [hs, he, walsh_empty_left, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  by_cases hF : F.card = 0
  · rw [hF, Nat.cast_zero]
    exact mul_nonneg (by positivity) hp
  · have hcard : 0 < (F.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hF
    rw [pow_two] at h
    exact le_of_mul_le_mul_left h hcard

end
end Graham
