import Graham.PathProduct
import Graham.MarkedWindow

namespace Graham
open scoped BigOperators
noncomputable section
open Classical
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
variable {A : Finset ℤ} {d n : ℕ} {U : Finset ℤ}

/-- Pointwise shear on a finite continuation. -/
private def move (t : ℤ) (B : MarkedBlock V (d:ℤ) U) (u : V) (x : Fin n → V) (i : Fin n) : V :=
  if t+i.val ∈ Finset.Icc B.first B.last then shear B.form u (x i) else x i

private theorem extend_move (s : Memory A d V) (t : ℤ) (B : MarkedBlock V (d:ℤ) U)
    (inside : B.tested ⊆ Finset.Ico t (t+n)) (u : V) (x : Fin n → V) :
    extendWord s t (move t B u x) =
      changeWindow (Finset.Icc B.first B.last) B.form u (extendWord s t x) := by
  funext j
  by_cases hj : t ≤ j ∧ j < t+n
  · let i : Fin n := ⟨(j-t).toNat,by omega⟩
    have eq : t+(i.val:ℤ) = j := by dsimp [i]; omega
    rw [← eq,extendWord_now]
    simp only [move,changeWindow,extendWord_now]
  · have no : j ∉ Finset.Icc B.first B.last := fun h => hj (Finset.mem_Ico.mp (inside (B.contains h)))
    simp [changeWindow,no,extendWord,hj]

private theorem finite_shear (s : Memory A d V) (t : ℤ) (B : MarkedBlock V (d:ℤ) U)
    (inside : B.tested ⊆ Finset.Ico t (t+n)) (u : V) (hu : B.form u = 0)
    (G : (Fin n → V) → Prop) (thisMatch : ∀ x, G x → B.matches (extendWord s t x))
    (closed : ∀ x, G x → G (move t B u x)) :
    ∃ e : {x // G x} ≃ {x // G x},
      (∀ x, pathMass legalEmission (List.ofFn (e x).val) s = pathMass legalEmission (List.ofFn x.val) s) ∧
      ∀ x, (∑ j ∈ U, extendWord s t (e x).val j) = (∑ j ∈ U, extendWord s t x.val j) + u := by
  let trans (x : {x // G x}) : {x // G x} := ⟨move t B u x.val, closed x.val x.property⟩
  have inv : Function.Involutive trans := by
    intro x
    apply Subtype.ext
    funext i
    by_cases hi : t+i.val ∈ Finset.Icc B.first B.last <;>
      simp [trans,move,hi]
    exact shear_involutive B.form hu _
  refine ⟨⟨trans, trans, inv, inv⟩,?_,?_⟩
  · intro x
    have product (f : Fin n → V) : pathMass legalEmission (List.ofFn f) s =
        ∏ i : Fin n, stepWeight A d (t+i.val) (extendWord s t f) := by
      simpa only [extendWord_now] using
        pathMass_step_product s t (extendWord s t f) (fun i => (extendWord_past s t f i).symm) n
    change pathMass legalEmission (List.ofFn (move t B u x.val)) s = _
    rw [product,product,extend_move s t B inside]
    apply Finset.prod_congr rfl
    intro i _
    have fixed := legal_path_weight_invariant A {t+(i.val:ℤ)} (extendWord s t x.val)
      B.form u hu B.first B.last (d:ℤ) (by positivity)
      (fun j hl hr => ((thisMatch x x.property) j (B.leftGuard j hl hr).1).trans (B.leftGuard j hl hr).2)
      (fun j hl hr => ((thisMatch x x.property) j (B.rightGuard j hl hr).1).trans (B.rightGuard j hl hr).2)
    simpa using fixed
  · intro x
    change (∑ j ∈ U, extendWord s t (move t B u x.val) j) = _
    rw [extend_move s t B inside]
    apply changeWindow_sum
    convert B.odd using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ Finset.Icc B.first B.last
    · simpa only [hi,if_true] using (thisMatch x.val x.property) i (B.contains hi)
    · simp [hi]

private theorem pass_after (s : Memory A d V) (t : ℤ) (B C : MarkedBlock V (d:ℤ) U)
    (dis : Disjoint B.tested C.tested) (inside : B.tested ⊆ Finset.Ico t (t+n))
    (u : V) (hu : B.form u = 0) (x : Fin n → V)
    (hB : B.matches (extendWord s t x)) (hC : C.matches (extendWord s t x)) :
    B.matches (extendWord s t (move t B u x)) ∧ C.matches (extendWord s t (move t B u x)) := by
  rw [extend_move s t B inside]
  constructor <;> intro i hi
  · exact (changeWindow_bit _ _ hu _ i).trans (hB i hi)
  · have no : i ∉ Finset.Icc B.first B.last := fun h => Finset.disjoint_left.mp dis (B.contains h) hi
    simpa [changeWindow,no] using hC i hi

/-- On the very same finite word space as the legal Markov chain, conditioning
on both successful windows makes the marked column sum uniform. This holds
with a fixed entrance memory and without any assumption on the exit. -/
theorem finite_pair_fibers (s : Memory A d V) (t : ℤ) (B C : MarkedBlock V (d:ℤ) U)
    (dis : Disjoint B.tested C.tested) (insideB : B.tested ⊆ Finset.Ico t (t+n))
    (insideC : C.tested ⊆ Finset.Ico t (t+n)) (diff : B.form ≠ C.form) (nz : C.form ≠ 0) (v : V) :
    let good (x : Fin n → V) := B.matches (extendWord s t x) ∧ C.matches (extendWord s t x)
    let w (x : {x // good x}) := pathMass legalEmission (List.ofFn x.val) s
    let S (x : {x // good x}) := ∑ i ∈ U, extendWord s t x.val i
    (Fintype.card V : ℝ) * fiberMass w S v = ∑ x, w x := by
  intro good w S
  obtain ⟨z,hz,hz'⟩ := separating_vector B.form C.form diff nz
  apply two_window_fiber B.form C.form hz hz'
  · intro u hu
    exact finite_shear s t B insideB u hu good (fun _ h => h.1)
      (fun x h => pass_after s t B C dis insideB u hu x h.1 h.2)
  · intro u hu
    exact finite_shear s t C insideC u hu good (fun _ h => h.2)
      (fun x h => (pass_after s t C B dis.symm insideC u hu x h.2 h.1).symm)

private theorem slice_sum {Ω : Type*} [Fintype Ω] (G : Ω → Prop) [DecidablePred G] [Fintype {x // G x}] (w : Ω → ℝ) :
    (∑ x : {x // G x}, w x.val) = ∑ x, if G x then w x else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter G) (fun x => by simp) w,Finset.sum_filter]

/-- On finite continuations with a fixed entrance, the first successful pair
contributes zero to any zero-mean function of the sum of the marked columns. -/
theorem finite_first_hit {a : ℕ} (s : Memory A d V) (t : ℤ)
    (B C : Fin a → MarkedBlock V (d:ℤ) U) (j : Fin a)
    (dis : Disjoint (B j).tested (C j).tested)
    (insideB : (B j).tested ⊆ Finset.Ico t (t+n)) (insideC : (C j).tested ⊆ Finset.Ico t (t+n))
    (earlier : ∀ i < j, ∀ L ∈ [B j,C j], ∀ E ∈ [B i,C i], Disjoint L.tested E.tested)
    (diff : (B j).form ≠ (C j).form) (nz : (C j).form ≠ 0) (χ : V → ℝ)
    (hχ : ∑ v, χ v = 0) :
    let pass (i : Fin a) (x : Fin n → V) := (B i).matches (extendWord s t x) ∧ (C i).matches (extendWord s t x)
    ∑ x : Fin n → V, (if pass j x ∧ ∀ i < j, ¬ pass i x then
      pathMass legalEmission (List.ofFn x) s * χ (∑ l ∈ U, extendWord s t x l) else 0) = 0 := by
  intro pass
  let G (x : Fin n → V) := pass j x ∧ ∀ i < j, ¬ pass i x
  let w (x : {x // G x}) := pathMass legalEmission (List.ofFn x.val) s
  let S (x : {x // G x}) := ∑ l ∈ U, extendWord s t x.val l
  have keep (L : MarkedBlock V (d:ℤ) U) (hL : L ∈ [B j,C j]) (inside : L.tested ⊆ Finset.Ico t (t+n))
      (u : V) (x : Fin n → V) (hx : G x) (i : Fin a) (hi : i < j) : ¬pass i (move t L u x) := by
    intro h
    apply hx.2 i hi
    have recover (E : MarkedBlock V (d:ℤ) U) (hE : E ∈ [B i,C i]) :
        E.matches (extendWord s t (move t L u x)) → E.matches (extendWord s t x) := by
      rw [extend_move s t L inside]
      intro hm l hl
      have outside : l ∉ Finset.Icc L.first L.last := fun h =>
        Finset.disjoint_left.mp (earlier i hi L hL E hE) (L.contains h) hl
      simpa [changeWindow,outside] using hm l hl
    exact ⟨recover _ (by simp) h.1,recover _ (by simp) h.2⟩
  obtain ⟨z,hz,hz'⟩ := separating_vector _ _ diff nz
  have unif (v : V) : (Fintype.card V : ℝ) * fiberMass w S v = ∑ x, w x := by
    apply two_window_fiber _ _ hz hz'
    · intro u hu
      apply finite_shear s t (B j) insideB u hu G (fun _ h => h.1.1)
      intro x hx
      exact ⟨pass_after s t _ _ dis insideB u hu x hx.1.1 hx.1.2, keep _ (by simp) insideB u x hx⟩
    · intro u hu
      apply finite_shear s t (C j) insideC u hu G (fun _ h => h.1.2)
      intro x hx
      exact ⟨(pass_after s t _ _ dis.symm insideC u hu x hx.1.2 hx.1.1).symm, keep _ (by simp) insideC u x hx⟩
  rw [← slice_sum G (fun x => pathMass legalEmission (List.ofFn x) s * χ (∑ l ∈ U, extendWord s t x l))]
  apply cancel_uniform_fibers w S χ 0 _ hχ
  exact fun v => mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0)
    ((unif v).trans (unif 0).symm)

/-- Bound the complete Fourier sum by the mass of words realizing no
successful pair. The sums on both sides use the identical legal path law. -/
theorem finite_character_le_failures {a : ℕ} (s : Memory A d V) (t : ℤ)
    (B C : Fin a → MarkedBlock V (d:ℤ) U)
    (dis : ∀ j, Disjoint (B j).tested (C j).tested)
    (insideB : ∀ j, (B j).tested ⊆ Finset.Ico t (t+n))
    (insideC : ∀ j, (C j).tested ⊆ Finset.Ico t (t+n))
    (earlier : ∀ j i, i < j → ∀ L ∈ [B j,C j], ∀ E ∈ [B i,C i], Disjoint L.tested E.tested)
    (diff : ∀ j, (B j).form ≠ (C j).form) (nz : ∀ j, (C j).form ≠ 0)
    (χ : V → ℝ) (hχ : ∑ v, χ v = 0) (habs : ∀ v, |χ v| ≤ 1) :
    let pass (i : Fin a) (x : Fin n → V) := (B i).matches (extendWord s t x) ∧ (C i).matches (extendWord s t x)
    |∑ x : Fin n → V, pathMass legalEmission (List.ofFn x) s * χ (∑ l ∈ U, extendWord s t x l)| ≤
      ∑ x : Fin n → V, if ∀ i, ¬pass i x then pathMass legalEmission (List.ofFn x) s else 0 := by
  intro pass
  let hit (j : Fin a) (x : Fin n → V) := pass j x ∧ ∀ i < j, ¬pass i x
  let w (x : Fin n → V) := pathMass legalEmission (List.ofFn x) s
  let f (x : Fin n → V) := w x * χ (∑ l ∈ U, extendWord s t x l)
  have splitWord (x : Fin n → V) : f x =
      (if ∀ i, ¬pass i x then f x else 0) + ∑ j, if hit j x then f x else 0 := by
    by_cases h : ∀ i, ¬pass i x
    · have no (j : Fin a) : ¬hit j x := fun hj => h j hj.1
      simp [h,no]
    · let I := Finset.univ.filter (fun i => pass i x)
      have ne : I.Nonempty := by push_neg at h; obtain ⟨i,hi⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      let j := I.min' ne
      have hj : hit j x := ⟨(Finset.mem_filter.mp (I.min'_mem ne)).2,
        fun i hi hp => (not_le_of_gt hi) (I.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))⟩
      have uniq (i : Fin a) : hit i x ↔ i=j := by
        constructor
        · intro hi
          rcases lt_trichotomy i j with eq|eq|eq
          · exact False.elim (hj.2 i eq hi.1)
          · exact eq
          · exact False.elim (hi.2 j eq hj.1)
        · rintro rfl; exact hj
      simp [h,uniq]
  have zero (j : Fin a) : (∑ x, if hit j x then f x else 0) = 0 :=
    finite_first_hit s t B C j (dis j) (insideB j) (insideC j) (earlier j) (diff j) (nz j) χ hχ
  have eq : (∑ x, f x) = ∑ x, if ∀ i, ¬pass i x then f x else 0 := by
    calc
      _ = _ := Finset.sum_congr rfl (fun x _ => splitWord x)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun x j => if hit j x then f x else 0)]; simp [zero]
  change |∑ x, f x| ≤ _
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∀ i, ¬pass i x
  · have pos : 0 ≤ w x := by
      apply pathMass_nonneg
      intro a v b
      unfold legalEmission
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (by positivity)
    simp only [if_pos h,f,abs_mul,abs_of_nonneg pos]
    exact (mul_le_mul_of_nonneg_left (habs _) pos).trans_eq (mul_one _)
  · simp [h]

/-- A lower bound for the actual probability of the two prescriptions
gives a lower bound for the marked-sum zero event on the full path space. -/
theorem zero_mass_from_pair (s : Memory A d V) (t : ℤ) (B C : MarkedBlock V (d:ℤ) U)
    (dis : Disjoint B.tested C.tested) (insideB : B.tested ⊆ Finset.Ico t (t+n))
    (insideC : C.tested ⊆ Finset.Ico t (t+n)) (diff : B.form ≠ C.form) (nz : C.form ≠ 0)
    (P : ℕ → V → Prop) (forces : ∀ x : Fin n → V, passesSites P 0 x →
      B.matches (extendWord s t x) ∧ C.matches (extendWord s t x))
    (δ : ℝ) (bound : δ ≤ testedBlock P (fun _ => 1) 0 n s) :
    δ / Fintype.card V ≤ ∑ x : Fin n → V, if (∑ i ∈ U, extendWord s t x i) = 0
      then pathMass legalEmission (List.ofFn x) s else 0 := by
  let law (x : Fin n → V) := pathMass legalEmission (List.ofFn x) s
  let good (x : Fin n → V) := B.matches (extendWord s t x) ∧ C.matches (extendWord s t x)
  let total (x : Fin n → V) := ∑ i ∈ U, extendWord s t x i
  let zeroLaw (x : Fin n → V) := if total x = 0 then law x else 0
  have pos (x : Fin n → V) : 0 ≤ law x := by
    apply pathMass_nonneg
    intro a v b; unfold legalEmission; apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have zpos (x : Fin n → V) : 0 ≤ zeroLaw x := by dsimp [zeroLaw]; split_ifs <;> first | exact pos _ | exact le_rfl
  have eq := finite_pair_fibers s t B C dis insideB insideC diff nz 0
  change (Fintype.card V : ℝ) * (∑ x : {x // good x}, zeroLaw x.val) = ∑ x : {x // good x}, law x.val at eq
  have eq' : (Fintype.card V : ℝ) * (∑ x, if good x then zeroLaw x else 0) =
      ∑ x, if good x then law x else 0 := calc
    _ = _ := congrArg (fun a : ℝ => (Fintype.card V : ℝ)*a) (slice_sum good zeroLaw).symm
    _ = _ := eq
    _ = _ := slice_sum good law
  have floor : δ ≤ ∑ x, if good x then law x else 0 := by
    rw [testedBlock_word_sum] at bound
    apply bound.trans
    apply Finset.sum_le_sum
    intro x _
    by_cases hp : passesSites P 0 x
    · rw [if_pos hp,if_pos (show good x from forces x hp)]
    · by_cases hg : good x <;> simp [hp,hg,pos]
  have sub : (∑ x, if good x then zeroLaw x else 0) ≤ ∑ x, zeroLaw x :=
    Finset.sum_le_sum (fun x _ => by by_cases hg : good x <;> simp [hg,zpos])
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card V)).mpr
  rw [mul_comm]
  exact (floor.trans_eq eq'.symm).trans (mul_le_mul_of_nonneg_left sub (by positivity))

end
end Graham
