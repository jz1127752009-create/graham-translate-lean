import Graham.Windows

namespace Graham

open scoped BigOperators
noncomputable section

variable {S Ω : Type*} [Fintype Ω]

/-- A signed window operator, conditional on its entrance state. -/
def windowOperator (w : S → Ω → ℝ) (exitState : S → Ω → S) (sign : S → Ω → ℝ)
    (f : S → ℝ) (s : S) : ℝ := ∑ x, w s x * sign s x * f (exitState s x)

/-- A weight-preserving involution with opposite signs cancels on good paths.
Fixing the exit lets the future depend arbitrarily on the ending state. -/
theorem cancel_at_exit (w sign : Ω → ℝ) (exitState : Ω → S) (f : S → ℝ)
    (e : Ω ≃ Ω) (hw : ∀ x, w (e x) = w x) (hs : ∀ x, sign (e x) = -sign x)
    (he : ∀ x, exitState (e x) = exitState x) :
    ∑ x, w x * sign x * f (exitState x) = 0 := by
  have hz : (∑ x, w x * sign x * f (exitState x)) =
      ∑ x, -(w x * sign x * f (exitState x)) := by
    apply Fintype.sum_equiv e
    intro x
    rw [hw, hs, he]
    ring
  rw [Finset.sum_neg_distrib] at hz
  linarith

/-- Bound the failure contribution using its *conditional* mass at each
entrance state. Disjoint windows need no assumption of stochastic independence. -/
theorem window_contraction (w : S → Ω → ℝ) (exitState : S → Ω → S)
    (sign : S → Ω → ℝ) (good : S → Ω → Prop) [∀ s x, Decidable (good s x)]
    (δ C : ℝ) (hC : 0 ≤ C) (f : S → ℝ) (hf : ∀ s, |f s| ≤ C)
    (hw : ∀ s x, 0 ≤ w s x) (hs : ∀ s x, |sign s x| ≤ 1)
    (hbad : ∀ s, (∑ x, if good s x then 0 else w s x) ≤ 1-δ)
    (hcancel : ∀ s, (∑ x, if good s x then w s x * sign s x * f (exitState s x) else 0) = 0)
    (s : S) : |windowOperator w exitState sign f s| ≤ (1-δ)*C := by
  classical
  let a (x : Ω) := w s x * sign s x * f (exitState s x)
  have hsplit (x : Ω) :
      a x = (if good s x then a x else 0) + (if good s x then 0 else a x) := by
    by_cases h : good s x <;> simp [h]
  have hcut : windowOperator w exitState sign f s = ∑ x, if good s x then 0 else a x := by
    change (∑ x, a x) = _
    conv_lhs => enter [2, x]; rw [hsplit x]
    rw [Finset.sum_add_distrib, show (∑ x, if good s x then a x else 0) = 0 from hcancel s,
      zero_add]
  rw [hcut]
  calc
    _ ≤ ∑ x, |if good s x then 0 else a x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (if good s x then 0 else w s x)*C := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : good s x
      · simp [h]
      · simp only [h, if_false, a, abs_mul, abs_of_nonneg (hw s x)]
        calc
          _ ≤ (w s x * 1) * C :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hs s x) (hw s x)) (hf _)
              (abs_nonneg _) (by simpa using hw s x)
          _ = _ := by ring
    _ ≤ (1-δ)*C := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hbad s) hC

/-- Exponential decay under repeated good-pair cancellation. -/
theorem repeated_contraction (T : ℕ → (S → ℝ) → S → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (bound : ∀ i f C, 0 ≤ C → (∀ s, |f s| ≤ C) → ∀ s, |T i f s| ≤ ρ*C)
    (f : S → ℝ) (hf : ∀ s, |f s| ≤ 1) (a : ℕ) (s : S) :
    |(Nat.rec (motive := fun _ => S → ℝ) f (fun i prev => T i prev) a) s| ≤ ρ^a := by
  induction a generalizing s with
  | zero => simpa using hf s
  | succ a ih =>
    simpa [pow_succ, mul_comm] using
      bound a (Nat.rec (motive := fun _ => S → ℝ) f (fun i prev => T i prev) a) (ρ^a) (pow_nonneg hρ a) ih s

/-- The lower probability of a prescribed word follows by backward induction.
Use the entrance-state sets to express which zero-bit prescriptions are legal. -/
theorem prescribed_word_mass {A : Type*} [Fintype A] [DecidableEq A]
    (next : S → A → S) (w : S → A → ℝ) (admissible : ℕ → S → Prop)
    (test : ℕ → A → Prop) [∀ i v, Decidable (test i v)] (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ s v, 0 ≤ w s v)
    (choose : ∀ i s, admissible (i+1) s →
      ∃ v, test i v ∧ c ≤ w s v ∧ admissible i (next s v)) (m : ℕ) :
    let mass := Nat.rec (motive := fun _ => S → ℝ) (fun _ => 1)
      (fun i tail s => ∑ v, if test i v then w s v * tail (next s v) else 0)
    ∀ s, admissible m s → c^m ≤ mass m s := by
  let mass := Nat.rec (motive := fun _ => S → ℝ) (fun _ => 1)
    (fun i tail s => ∑ v, if test i v then w s v * tail (next s v) else 0)
  change ∀ s, admissible m s → c^m ≤ mass m s
  have hnon (j : ℕ) : ∀ s, 0 ≤ mass j s := by
    induction j with
    | zero => intro s; exact zero_le_one
    | succ j ih =>
      intro s
      apply Finset.sum_nonneg
      intro v _
      split_ifs <;> first | exact mul_nonneg (hw _ _) (ih _) | exact le_rfl
  induction m with
  | zero => intro s _; simp [mass]
  | succ m ih =>
    intro s ha
    obtain ⟨v, ht, hv, hend⟩ := choose m s ha
    change c^(m+1) ≤ ∑ u, if test m u then w s u * mass m (next s u) else 0
    calc
      _ = c*c^m := by rw [pow_succ, mul_comm]
      _ ≤ w s v * mass m (next s v) :=
        mul_le_mul hv (ih _ hend) (pow_nonneg hc _) (hw _ _)
      _ ≤ _ := by
        have hle := Finset.single_le_sum (f := fun u => if test m u then w s u * mass m (next s u) else 0)
          (s := Finset.univ) (fun u _ => by dsimp only; split_ifs <;> first | exact mul_nonneg (hw _ _) (hnon _ _) | exact le_rfl)
          (Finset.mem_univ v)
        simpa [ht] using hle

end
end Graham
