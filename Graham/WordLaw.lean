import Graham.Chain

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

variable {S X : Type*} [Fintype S] [Fintype X]

/-- K records both the emitted letter and the next state. -/
def pathMass (K : S → X → S → ℝ) : List X → S → ℝ
  | [], _ => 1
  | x :: xs, i => ∑ j, K i x j * pathMass K xs j

def wordMass (π : S → ℝ) (K : S → X → S → ℝ) (xs : List X) : ℝ :=
  ∑ i, π i * pathMass K xs i

theorem pathMass_nonneg (K : S → X → S → ℝ) (hK : ∀ i x j, 0 ≤ K i x j)
    (xs : List X) (i : S) : 0 ≤ pathMass K xs i := by
  induction xs generalizing i with
  | nil => exact zero_le_one
  | cons x xs ih =>
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hK _ _ _) (ih j))

theorem pathMass_drop_right (K : S → X → S → ℝ) (total : ∀ i, ∑ x, ∑ j, K i x j = 1)
    (xs : List X) (i : S) : ∑ x, pathMass K (xs ++ [x]) i = pathMass K xs i := by
  induction xs generalizing i with
  | nil => simpa [pathMass] using total i
  | cons y ys ih =>
    simp only [List.cons_append, pathMass]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]

theorem wordMass_drop_right (π : S → ℝ) (K : S → X → S → ℝ)
    (total : ∀ i, ∑ x, ∑ j, K i x j = 1) (xs : List X) :
    ∑ x, wordMass π K (xs ++ [x]) = wordMass π K xs := by
  unfold wordMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, pathMass_drop_right K total]

theorem wordMass_drop_left (π : S → ℝ) (K : S → X → S → ℝ)
    (stationary : ∀ j, (∑ i, π i * ∑ x, K i x j) = π j) (xs : List X) :
    ∑ x, wordMass π K (x :: xs) = wordMass π K xs := by
  calc
    _ = ∑ x, ∑ i, ∑ j, π i * K i x j * pathMass K xs j := by
      simp only [wordMass, pathMass, Finset.mul_sum, mul_assoc]
    _ = ∑ j, (∑ i, π i * ∑ x, K i x j) * pathMass K xs j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => enter [2,x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = wordMass π K xs := by simp only [stationary, wordMass]

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

def legalEmission {A : Finset ℤ} {d : ℕ} (s : Memory A d V) (v : V) (s' : Memory A d V) : ℝ :=
  (∑ c : choices s, if c.val = v ∧ appendChoice s c = s' then 1 else 0) / (choices s).card

theorem legalEmission_transition {A : Finset ℤ} {d : ℕ} (s s' : Memory A d V) :
    ∑ v, legalEmission s v s' = legalTransition s s' := by
  unfold legalEmission legalTransition
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : appendChoice s c = s' <;> simp [h]

theorem legalEmission_total {A : Finset ℤ} {d : ℕ} (s : Memory A d V)
    (hcard : 2^A.card ≤ Fintype.card V) : ∑ v, ∑ s', legalEmission s v s' = 1 := by
  rw [Finset.sum_comm]
  simp only [legalEmission_transition, legalTransition_total s hcard]

end
end Graham
