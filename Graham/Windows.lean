import Graham.Estimates

namespace Graham

open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {I : Type*} [DecidableEq I]

/-- Apply the transvection to exactly the positions in the chosen window. -/
def changeWindow (J : Finset I) (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (word : I → V)
    (i : I) : V := if i ∈ J then shear h u (word i) else word i

theorem changeWindow_bit (J : Finset I) (h : V →ₗ[ZMod 2] ZMod 2) {u : V}
    (hu : h u = 0) (w : I → V) (i : I) : h (changeWindow J h u w i) = h (w i) := by
  by_cases hi : i ∈ J <;> simp [changeWindow, hi, shear_preserves_bit, hu]

theorem changeWindow_involutive (J : Finset I) (h : V →ₗ[ZMod 2] ZMod 2) {u : V}
    (hu : h u = 0) : Function.Involutive (changeWindow J h u) := by
  intro w
  funext i
  by_cases hi : i ∈ J
  · simpa [changeWindow, hi] using shear_involutive h hu (w i)
  · simp [changeWindow, hi]

/-- Shared boundary columns whose prescribed bit is zero are fixed individually. -/
theorem changeWindow_boundary (J : Finset I) (h : V →ₗ[ZMod 2] ZMod 2)
    (u : V) (w : I → V) (i : I) (hi : h (w i) = 0) :
    changeWindow J h u w i = w i := by
  by_cases hm : i ∈ J <;> simp [changeWindow, hm, shear_fixed, hi]

theorem changeWindow_sum (J U : Finset I) (h : V →ₗ[ZMod 2] ZMod 2)
    (u : V) (w : I → V) (hodd : (∑ i ∈ U, if i ∈ J then h (w i) else 0) = 1) :
    (∑ i ∈ U, changeWindow J h u w i) = (∑ i ∈ U, w i) + u := by
  have atSite (i : I) :
      changeWindow J h u w i = w i + (if i ∈ J then h (w i) else 0) • u := by
    by_cases hi : i ∈ J <;> simp [changeWindow, shear, hi]
  simp_rw [atSite]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hodd, one_smul]

/-- When two words agree up to one global symmetry on every local transition,
the product of all the transition weights is preserved. -/
theorem local_weight_product {T : Type*} (steps : Finset T) (sites : T → Finset I)
    (weight : T → (I → V) → ℝ) (w w' : I → V)
    (locality : ∀ t ∈ steps, ∀ a b : I → V,
      (∀ i ∈ sites t, a i = b i) → weight t a = weight t b)
    (symmetry : ∀ t ∈ steps, ∃ g : V → V,
      weight t (fun i => g (w i)) = weight t w ∧
      ∀ i ∈ sites t, w' i = g (w i)) :
    (∏ t ∈ steps, weight t w') = ∏ t ∈ steps, weight t w := by
  apply Finset.prod_congr rfl
  intro t ht
  obtain ⟨g, hg, hsites⟩ := symmetry t ht
  exact (locality t ht _ _ hsites).trans hg


/-- Distinct nonzero binary linear forms supply the witness needed to split
an arbitrary increment between their two kernels. -/
theorem separating_vector (f g : V →ₗ[ZMod 2] ZMod 2) (hne : f ≠ g) (hg : g ≠ 0) :
    ∃ z, f z = 0 ∧ g z = 1 := by
  classical
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  obtain ⟨y,hy⟩ : ∃ y, g y = 1 := by
    by_contra! hall
    apply hg
    ext x
    exact (bit (g x)).resolve_right (hall x)
  rcases bit (f x) with hfx | hfx
  · exact ⟨x, hfx, (bit (g x)).resolve_left (by intro h; exact hx (hfx.trans h.symm))⟩
  · have hgx : g x = 0 := (bit (g x)).resolve_right (by intro h; exact hx (hfx.trans h.symm))
    rcases bit (f y) with hfy | hfy
    · exact ⟨y,hfy,hy⟩
    · exact ⟨x+y, by rw [map_add, hfx, hfy]; decide, by simp [hgx,hy]⟩

/-- Restrict the concrete window operation to any class of successful words
which is closed under the transvection. The same map supplies its inverse. -/
def successfulWindowEquiv (G : Set (I → V)) (J : Finset I)
    (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (hu : h u = 0)
    (closed : ∀ w ∈ G, changeWindow J h u w ∈ G) : G ≃ G where
  toFun w := ⟨changeWindow J h u w.val, closed w.val w.property⟩
  invFun w := ⟨changeWindow J h u w.val, closed w.val w.property⟩
  left_inv w := Subtype.ext (changeWindow_involutive J h hu w.val)
  right_inv w := Subtype.ext (changeWindow_involutive J h hu w.val)

section Fibers

variable [Fintype V] [DecidableEq V] {Ω : Type*} [Fintype Ω]

/-- On words satisfying both bit prescriptions, the two kernel actions give
equal mass to *each* possible column sum. No independence of windows is used. -/
theorem two_window_fiber (f g : V →ₗ[ZMod 2] ZMod 2)
    {z : V} (hfz : f z = 0) (hgz : g z = 1) (w : Ω → ℝ) (S : Ω → V)
    (left : ∀ a, f a = 0 → ∃ e : Ω ≃ Ω,
      (∀ x, w (e x) = w x) ∧ ∀ x, S (e x) = S x + a)
    (right : ∀ b, g b = 0 → ∃ e : Ω ≃ Ω,
      (∀ x, w (e x) = w x) ∧ ∀ x, S (e x) = S x + b)
    (v : V) : (Fintype.card V : ℝ) * fiberMass w S v = ∑ x, w x := by
  apply mass_of_equal_fibers
  intro u
  obtain ⟨a, b, ha, hb, hab⟩ := split_between_kernels f g hfz hgz (v-u)
  obtain ⟨e, hew, hes⟩ := left a ha
  obtain ⟨e', hew', hes'⟩ := right b hb
  apply fiberMass_eq_of_relabel w S u v (e.trans e')
  · intro x
    simp [hew, hew']
  · intro x
    change S (e' (e x)) = v ↔ S x = u
    rw [hes', hes, add_assoc, hab]
    constructor
    · intro h
      calc
        S x = (S x + (v-u)) - (v-u) := by abel
        _ = v - (v-u) := by rw [h]
        _ = u := by abel
    · rintro rfl
      abel

/-- Once successful words have equal weighted fibers, their contribution to
every real character of total sum zero vanishes. -/
theorem cancel_uniform_fibers (w : Ω → ℝ) (S : Ω → V) (χ : V → ℝ)
    (v : V) (uniform : ∀ u, fiberMass w S u = fiberMass w S v)
    (hχ : ∑ u, χ u = 0) : ∑ x, w x * χ (S x) = 0 := by
  classical
  calc
    _ = ∑ x, ∑ u, (if S x = u then w x else 0) * χ u := by simp [ite_mul]
    _ = ∑ u, fiberMass w S u * χ u := by
      rw [Finset.sum_comm]
      simp only [fiberMass, Finset.sum_mul]
    _ = fiberMass w S v * ∑ u, χ u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by rw [uniform u])
    _ = 0 := by rw [hχ, mul_zero]

end Fibers
end
end Graham
