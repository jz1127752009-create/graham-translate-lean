import Graham.WindowSeams

namespace Graham

open scoped BigOperators
noncomputable section

variable {V : Type*} [AddCommGroup V]

/-- In characteristic two, independence of the indexed columns means that
no nonempty subset of them has zero sum. Intersections with the window are
included even at the ends of the integer interval. -/
def legalOn (A J : Finset ℤ) (w : ℤ → V) : Prop :=
  ∀ s : ℤ, ∀ U : Finset ℤ, U ⊆ (A.image (fun i => i+s)) ∩ J →
    U.Nonempty → (∑ i ∈ U, w i) ≠ 0

theorem legalOn_congr (A J : Finset ℤ) (w w' : ℤ → V)
    (h : ∀ i ∈ J, w i = w' i) : legalOn A J w ↔ legalOn A J w' := by
  have eq (s : ℤ) (U : Finset ℤ) (hu : U ⊆ (A.image (fun i => i+s)) ∩ J) :
      (∑ i ∈ U, w i) = ∑ i ∈ U, w' i :=
    Finset.sum_congr rfl (fun i hi => h i (Finset.mem_inter.mp (hu hi)).2)
  constructor <;> intro hl s U hu hU
  · rw [← eq s U hu]
    exact hl s U hu hU
  · rw [eq s U hu]
    exact hl s U hu hU

theorem legalOn_map (A J : Finset ℤ) (e : V ≃+ V) (w : ℤ → V) :
    legalOn A J (fun i => e (w i)) ↔ legalOn A J w := by
  unfold legalOn
  simp only [← map_sum, ne_eq, map_eq_zero_iff e e.injective]

variable [Fintype V] [DecidableEq V]

/-- All possible new columns at t, given the preceding d sites. -/
def legalExtensions (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    legalOn A (Finset.Icc (t-d) t) (Function.update w t v)

theorem mem_legalExtensions (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) (v : V) :
    v ∈ legalExtensions A d t w ↔ legalOn A (Finset.Icc (t-d) t) (Function.update w t v) := by
  classical
  simp [legalExtensions]

theorem extensions_local (A : Finset ℤ) (d t : ℤ) (w w' : ℤ → V)
    (ha : ∀ i, t-d ≤ i → i ≤ t → w i = w' i) :
    legalExtensions A d t w = legalExtensions A d t w' := by
  ext v
  rw [mem_legalExtensions, mem_legalExtensions]
  apply legalOn_congr
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  by_cases he : i = t <;> simp [Function.update, he, ha i h₁ h₂]

theorem extensions_map (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) (e : V ≃+ V) (v : V) :
    e v ∈ legalExtensions A d t (fun i => e (w i)) ↔ v ∈ legalExtensions A d t w := by
  rw [mem_legalExtensions, mem_legalExtensions, ← legalOn_map _ _ e (Function.update w t v)]
  apply legalOn_congr
  intro i _
  by_cases he : i = t <;> simp [Function.update, he]

/-- P's entry for the column at t, with the 2^{-n} cube normalization
handled separately in the spectral argument. -/
def stepWeight (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) : ℝ :=
  if w t ∈ legalExtensions A d t w then ((legalExtensions A d t w).card : ℝ)⁻¹ else 0

theorem stepWeight_invariant (A : Finset ℤ) (d t : ℤ) (w : ℤ → V) (e : V ≃+ V) :
    stepWeight A d t (fun i => e (w i)) = stepWeight A d t w := by
  classical
  have eq : (legalExtensions A d t w).image e = legalExtensions A d t (fun i => e (w i)) := by
    ext y
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [extensions_map]
    simp
  have hcard := Finset.card_image_of_injective (legalExtensions A d t w) e.injective
  rw [eq] at hcard
  unfold stepWeight
  simp only [extensions_map, hcard]

theorem stepWeight_local (A : Finset ℤ) {d : ℤ} (hd : 0 ≤ d) (t : ℤ) (w w' : ℤ → V)
    (ha : ∀ i, t-d ≤ i → i ≤ t → w i = w' i) : stepWeight A d t w = stepWeight A d t w' := by
  unfold stepWeight
  rw [extensions_local A d t w w' ha, ha t (by omega) le_rfl]

variable [Module (ZMod 2) V]

def shearAddEquiv (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (hu : h u = 0) : V ≃+ V where
  toFun := shear h u
  invFun := shear h u
  left_inv := shear_involutive h hu
  right_inv := shear_involutive h hu
  map_add' x y := by simp only [shear, map_add, add_smul]; abel

/-- The concrete uniform-legal-extension path weights of the paper are
preserved, including all transitions whose memory crosses a window seam. -/
theorem legal_path_weight_invariant (A steps : Finset ℤ) (w : ℤ → V)
    (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (hu : h u = 0) (a b d : ℤ) (hd : 0 ≤ d)
    (left : ∀ j, a-d ≤ j → j < a → h (w j) = 0)
    (right : ∀ j, b-d < j → j ≤ b → h (w j) = 0) :
    (∏ t ∈ steps, stepWeight A d t (changeWindow (Finset.Icc a b) h u w)) =
    ∏ t ∈ steps, stepWeight A d t w :=
  window_preserves_path_weight steps w h u a b d (stepWeight A d)
    (fun t _ => stepWeight_local A hd t)
    (fun t _ => stepWeight_invariant A d t w (shearAddEquiv h u hu)) left right

end
end Graham
