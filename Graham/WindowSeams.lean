import Graham.Windows
import Mathlib.Data.Int.Interval

namespace Graham

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A transition sees only the preceding d columns and the appended column.
On transitions ending inside the changed range, every visible column undergoes
the same shear. In the left buffer this follows from its prescribed zero bits. -/
theorem window_at_inside_step (w : ℤ → V) (h : V →ₗ[ZMod 2] ZMod 2) (u : V)
    {a b d t i : ℤ} (ht : a ≤ t ∧ t ≤ b) (hi : t-d ≤ i ∧ i ≤ t)
    (left : ∀ j, a-d ≤ j → j < a → h (w j) = 0) :
    changeWindow (Finset.Icc a b) h u w i = shear h u (w i) := by
  by_cases hw : a ≤ i
  · have hij : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hw, by omega⟩
    simp [changeWindow, hij]
  · have hij : i ∉ Finset.Icc a b := by simp [Finset.mem_Icc, hw]
    simp [changeWindow, hij, shear_fixed _ _ _ (left i (by omega) (by omega))]

/-- A transition ending outside the window is unchanged. When it crosses
the right seam, the only changed-range sites that it sees are in the zero buffer. -/
theorem window_at_outside_step (w : ℤ → V) (h : V →ₗ[ZMod 2] ZMod 2) (u : V)
    {a b d t i : ℤ} (ht : ¬(a ≤ t ∧ t ≤ b)) (hi : t-d ≤ i ∧ i ≤ t)
    (right : ∀ j, b-d < j → j ≤ b → h (w j) = 0) :
    changeWindow (Finset.Icc a b) h u w i = w i := by
  by_cases hw : i ∈ Finset.Icc a b
  · obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hw
    exact changeWindow_boundary _ h u w i (right i (by omega) h₂)
  · simp [changeWindow, hw]

/-- Product of the legal-step probabilities is preserved across both seams
whenever each transition law is invariant under a simultaneous shear. -/
theorem window_preserves_path_weight (steps : Finset ℤ) (w : ℤ → V)
    (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (a b d : ℤ)
    (weight : ℤ → (ℤ → V) → ℝ)
    (locality : ∀ t ∈ steps, ∀ v v' : ℤ → V,
      (∀ i, t-d ≤ i → i ≤ t → v i = v' i) → weight t v = weight t v')
    (invariant : ∀ t ∈ steps, weight t (fun i => shear h u (w i)) = weight t w)
    (left : ∀ j, a-d ≤ j → j < a → h (w j) = 0)
    (right : ∀ j, b-d < j → j ≤ b → h (w j) = 0) :
    (∏ t ∈ steps, weight t (changeWindow (Finset.Icc a b) h u w)) =
    ∏ t ∈ steps, weight t w := by
  apply Finset.prod_congr rfl
  intro t ht
  by_cases hin : a ≤ t ∧ t ≤ b
  · exact (locality t ht _ _ (fun _ h₁ h₂ =>
      window_at_inside_step w h u hin ⟨h₁,h₂⟩ left)).trans (invariant t ht)
  · exact locality t ht _ _ (fun _ h₁ h₂ =>
      window_at_outside_step w h u hin ⟨h₁,h₂⟩ right)

end Graham
