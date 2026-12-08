import Graham.Fourier
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Quantitative parts of the two-window and paired-cut argument.  The window
and partition hypotheses in these lemmas still have to be obtained from the
legal-column Markov chain to instantiate them for the article. -/
namespace Graham

open scoped BigOperators

section Relabel
variable {Ω : Type*} [Fintype Ω] {V : Type*} [DecidableEq V]

noncomputable def fiberMass (w : Ω → ℝ) (S : Ω → V) (v : V) : ℝ :=
  ∑ x, if S x = v then w x else 0

theorem fiberMass_eq_of_relabel (w : Ω → ℝ) (S : Ω → V) (v u : V)
    (e : Ω ≃ Ω) (hw : ∀ x, w (e x) = w x)
    (he : ∀ x, S (e x) = u ↔ S x = v) :
    fiberMass w S v = fiberMass w S u := by
  classical
  unfold fiberMass
  apply Fintype.sum_equiv e
  intro x
  simp only [hw, he]

theorem mass_of_equal_fibers [Fintype V] (w : Ω → ℝ) (S : Ω → V) (v : V)
    (hu : ∀ u, fiberMass w S u = fiberMass w S v) :
    (Fintype.card V : ℝ) * fiberMass w S v = ∑ x, w x := by
  classical
  calc
    _ = ∑ _u : V, fiberMass w S v := by simp
    _ = ∑ u : V, fiberMass w S u := by
      apply Finset.sum_congr rfl
      intro u _
      exact (hu u).symm
    _ = _ := by
      unfold fiberMass
      rw [Finset.sum_comm]
      simp

end Relabel

section Transvection
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def shear (h : V →ₗ[ZMod 2] ZMod 2) (u : V) (x : V) : V :=
  x + h x • u

theorem shear_preserves_bit (h : V →ₗ[ZMod 2] ZMod 2) {u : V}
    (hu : h u = 0) (x : V) : h (shear h u x) = h x := by
  simp [shear, hu]

theorem shear_fixed (h : V →ₗ[ZMod 2] ZMod 2) (u x : V) (hx : h x = 0) :
    shear h u x = x := by simp [shear, hx]

theorem shear_involutive (h : V →ₗ[ZMod 2] ZMod 2) {u : V} (hu : h u = 0) :
    Function.Involutive (shear h u) := by
  intro x
  change (x + h x • u) + h (shear h u x) • u = x
  rw [shear_preserves_bit h hu, add_assoc, ← add_smul]
  have hz : h x + h x = 0 := by
    generalize h x = b
    fin_cases b <;> decide
  simp [hz]

theorem shear_sum {ι : Type*} (J : Finset ι) (h : V →ₗ[ZMod 2] ZMod 2)
    (u : V) (v : ι → V) (hodd : ∑ j ∈ J, h (v j) = 1) :
    (∑ j ∈ J, shear h u (v j)) = (∑ j ∈ J, v j) + u := by
  simp only [shear, Finset.sum_add_distrib, ← Finset.sum_smul, hodd, one_smul]

/-- A vector in ker f with g-value one gives the required splitting of
every prescribed increment between the two local transformations. -/
theorem split_between_kernels (f g : V →ₗ[ZMod 2] ZMod 2)
    {z : V} (hz : f z = 0) (hz' : g z = 1) (v : V) :
    ∃ a b, f a = 0 ∧ g b = 0 ∧ a + b = v := by
  refine ⟨g v • z, v - g v • z, ?_, ?_, ?_⟩
  · simp [hz]
  · simp [hz']
  · abel

end Transvection

section Cuts
variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def pairedValue (p : ℝ) (H : J → ℝ) (star : ℝ) : ℝ :=
  p + (1-p) * ((∑ j, H j) - star) / ((Fintype.card J : ℝ) - 1)

/-- Cancellation on a short arc meeting one cut. The unique cut-pair
and the all-cut partition can have an arbitrary common local character. -/
theorem one_cut_cancels (j₀ : J) (H : J → ℝ) (p base star : ℝ)
    (hr : 1 < Fintype.card J) (h₀ : H j₀ = star)
    (hrest : ∀ j, j ≠ j₀ → H j = base) :
    pairedValue p H star = p + (1-p)*base := by
  classical
  have hfun (j : J) : H j = base + (if j = j₀ then star-base else 0) := by
    by_cases hj : j = j₀
    · subst j; simp [h₀]
    · simp [hj, hrest j hj]
  have hr' : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have hh : (1 : ℝ) < Fintype.card J := by exact_mod_cast hr
    linarith
  unfold pairedValue
  simp_rw [hfun]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp [hr'] <;> ring

/-- The lower estimate for a two-part partition when both parts meet the
test set and neither contains a forced site of that set. -/
theorem two_factor_floor (p x y : ℝ) (hp : 0 ≤ p) (hp' : p < 1)
    (hx : -p/(1-p) ≤ x) (hy : -p/(1-p) ≤ y)
    (hx' : x ≤ 1/2) (hy' : y ≤ 1/2) :
    p/2 ≤ p+(1-p)*(x*y) := by
  have hden : 0 < 1-p := by linarith
  have h1 := (div_le_iff₀ hden).mp hx
  have h2 := (div_le_iff₀ hden).mp hy
  by_cases hxy : 0 ≤ x*y
  · nlinarith [mul_nonneg hden.le hxy]
  · rcases lt_or_ge x 0 with hxn | hxp
    · have hyp : 0 ≤ y := by
        by_contra! h
        exact hxy (mul_nonneg_of_nonpos_of_nonpos hxn.le h.le)
      nlinarith [mul_nonneg (show 0 ≤ x*(1-p)+p by linarith) hyp,
        mul_nonneg hp (show 0 ≤ 1/2-y by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ y*(1-p)+p by linarith) hxp,
        mul_nonneg hp (show 0 ≤ 1/2-x by linarith)]

/-- Quantitative effect of the exceptional cut-pairs. -/
theorem sparse_floor (r K η g : ℝ) (hr : 1 < r) (hK : 0 ≤ K)
    (hbudget : 4*(K+1) ≤ η*(r-1))
    (hg : η - 2*K/r - 2/(r-1) ≤ g) : η/2 ≤ g := by
  have hden : 0 < r-1 := by linarith
  have hc : 2*K/r ≤ 2*K/(r-1) :=
    div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  have hb : (2*K+2)/(r-1) ≤ η/2 :=
    (div_le_iff₀ hden).mpr (by nlinarith)
  rw [add_div] at hb
  linarith

theorem dense_floor (p E g mean : ℝ) (hm : p/2 < mean)
    (he : E ≤ p/2) (hg : mean - E ≤ g) : 0 < g := by linarith

end Cuts

end Graham
