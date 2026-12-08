import Graham.GoodPair

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
variable {d : ℤ} {U : Finset ℤ}

omit [Fintype V] [DecidableEq V] in
private theorem match_outside (E B : MarkedBlock V d U) (dis : Disjoint B.tested E.tested)
    (u : V) (w : ℤ → V) :
    E.matches (changeWindow (Finset.Icc B.first B.last) B.form u w) ↔ E.matches w := by
  have eq (i : ℤ) (hi : i ∈ E.tested) : changeWindow (Finset.Icc B.first B.last) B.form u w i = w i :=
    if_neg (fun h => Finset.disjoint_left.mp dis (B.contains h) hi)
  constructor <;> intro h i hi <;> simpa only [eq i hi] using h i hi

/-- On paths whose first successful pair is (B,C), every zero-mean
character of the total marked column sum has zero contribution. Earlier
tests can depend arbitrarily on the columns in their disjoint blocks. -/
theorem first_success_cancels {I : Type*}
    (earlier : I → MarkedBlock V d U × MarkedBlock V d U) (B C : MarkedBlock V d U)
    (dis : Disjoint B.tested C.tested)
    (away : ∀ i, ∀ L ∈ [B,C], Disjoint L.tested (earlier i).1.tested ∧
      Disjoint L.tested (earlier i).2.tested)
    (diff : B.form ≠ C.form) (nz : C.form ≠ 0)
    (J A steps : Finset ℤ) (hd : 0 ≤ d) (entrance : (ℤ → V) → ℝ)
    (fixed : ∀ L ∈ [B,C], ∀ u, L.form u = 0 → ∀ w,
      entrance (changeWindow (Finset.Icc L.first L.last) L.form u w) = entrance w)
    (χ : V → ℝ) (hχ : ∑ v, χ v = 0) :
    let failures (w : ℤ → V) := ∀ i, ¬((earlier i).1.matches w ∧ (earlier i).2.matches w)
    (∑ x : PairWords J B C, (if failures x.val then entrance x.val else 0) *
      (∏ t ∈ steps, stepWeight A d t x.val) * χ (∑ j ∈ U, x.val j)) = 0 := by
  let failures (w : ℤ → V) := ∀ i, ¬((earlier i).1.matches w ∧ (earlier i).2.matches w)
  let weight (w : ℤ → V) := if failures w then entrance w else 0
  have inv (L : MarkedBlock V d U) (hL : L ∈ [B,C]) (u : V) (hu : L.form u = 0) (w : ℤ → V) :
      weight (changeWindow (Finset.Icc L.first L.last) L.form u w) = weight w := by
    have iff : failures (changeWindow (Finset.Icc L.first L.last) L.form u w) ↔ failures w := by
      unfold failures
      apply forall_congr'
      intro i
      rw [match_outside _ L (away i L hL).1,match_outside _ L (away i L hL).2]
    simp only [weight,iff,fixed L hL u hu w]
  have allv := legal_pair_uniform J B C dis diff nz A steps hd weight (inv B (by simp)) (inv C (by simp))
  let mass (x : PairWords J B C) := weight x.val * ∏ t ∈ steps, stepWeight A d t x.val
  let sums (x : PairWords J B C) := ∑ j ∈ U, x.val j
  change (∑ x, mass x * χ (sums x)) = 0
  apply cancel_uniform_fibers mass sums χ 0 _ hχ
  intro v
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hc ((allv v).trans (allv 0).symm)

end
end Graham
