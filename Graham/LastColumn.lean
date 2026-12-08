import Graham.WordLaw
import Mathlib.Data.List.OfFn

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {A : Finset ℤ} {d : ℕ}

theorem legal_emission_nonneg (s : Memory A d V) (x : V) (j : Memory A d V) :
    0 ≤ legalEmission s x j := by
  unfold legalEmission
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

private theorem emission_atom (s : Memory A d V) (v : V) :
    (∑ j, legalEmission s v j) = (if v ∈ choices s then 1 else 0) / ((choices s).card : ℝ) := by
  unfold legalEmission
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  have single (c : choices s) :
      (∑ j : Memory A d V, if c.val = v ∧ appendChoice s c = j then (1:ℝ) else 0) =
        if c.val = v then 1 else 0 := by
    by_cases h : c.val = v <;> simp [h]
  simp_rw [single]
  by_cases hv : v ∈ choices s
  · let c : choices s := ⟨v,hv⟩
    have eq (i : choices s) : i.val = v ↔ i = c := by
      change i.val = c.val ↔ i = c
      exact Subtype.ext_iff.symm
    simp [eq,hv]
  · have ne (i : choices s) : i.val ≠ v := fun h => hv (h ▸ i.property)
    simp [ne,hv]

private theorem path_last_atom (hk : 2 ≤ A.card) (hc : 2^A.card ≤ Fintype.card V)
    (xs : List V) (v : V) (s : Memory A d V) :
    pathMass legalEmission (xs++[v]) s ≤ pathMass legalEmission xs s / 2 := by
  induction xs generalizing s with
  | nil =>
    have old : (Finset.Icc ((d:ℤ)-d) d).erase (d:ℤ) = Finset.Ico 0 (d:ℤ) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
    have card := two_legal_extensions A d d (readMemory s.val) hk hc (old.symm ▸ s.property)
    change 2 ≤ (choices s).card at card
    have card' : (2:ℝ) ≤ (choices s).card := by exact_mod_cast card
    simp only [List.nil_append,pathMass,mul_one]
    rw [emission_atom]
    by_cases h : v ∈ choices s
    · simpa [h] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) card'
    · simp [h]
  | cons x xs ih =>
    simp only [List.cons_append,pathMass]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ih j) (legal_emission_nonneg _ _ _))

theorem path_total_words (hc : 2^A.card ≤ Fintype.card V) (n : ℕ) (s : Memory A d V) :
    (∑ f : Fin n → V, pathMass legalEmission (List.ofFn f) s) = 1 := by
  induction n generalizing s with
  | zero => simp [pathMass]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => V)
    rw [← e.sum_comp (fun f => pathMass legalEmission (List.ofFn f) s), Fintype.sum_prod_type]
    change (∑ x : V, ∑ f : Fin n → V, pathMass legalEmission (List.ofFn (Fin.cons x f)) s) = 1
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,pathMass]
    apply Eq.trans _ (legalEmission_total s hc)
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ih,mul_one]

/-- Given all preceding columns, the last marked column has at most one
value that makes the selected sum zero. This also works for any prescribed
last value depending on the preceding word. -/
theorem last_column_event_le_half (hk : 2 ≤ A.card) (hc : 2^A.card ≤ Fintype.card V)
    (π : Memory A d V → ℝ) (hπ : ∀ s, 0 ≤ π s) (ht : ∑ s, π s = 1)
    (n : ℕ) (target : (Fin n → V) → V) :
    (∑ f : Fin n → V, wordMass π legalEmission (List.ofFn f ++ [target f])) ≤ 1/2 := by
  unfold wordMass
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ s, ∑ f : Fin n → V, π s * (pathMass legalEmission (List.ofFn f) s / 2) :=
      Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun f _ =>
        mul_le_mul_of_nonneg_left (path_last_atom hk hc _ _ s) (hπ s)))
    _ = 1/2 := by
      simp_rw [← mul_div_assoc,← Finset.sum_div,← Finset.mul_sum,path_total_words hc,mul_one]
      rw [ht]

/-- Equation (12) for the event that a sum over a nonempty set of sites
vanishes. The final site belongs to the set; U selects its earlier sites.
The variable F is its coefficient as in the row-character identity (8). -/
theorem interval_basic_bound (hk : 2 ≤ A.card) (hc : 2^A.card ≤ Fintype.card V)
    (π : Memory A d V → ℝ) (hπ : ∀ s, 0 ≤ π s) (ht : ∑ s, π s = 1)
    (n : ℕ) (U : Finset (Fin n)) (p F : ℝ) (hp : 0 < p) (hp' : p < 1)
    (identity : (1-p)*F =
      (∑ f : Fin n → V, wordMass π legalEmission (List.ofFn f ++ [-(∑ i ∈ U, f i)])) - p) :
    -p/(1-p) ≤ F ∧ F < 1/2 := by
  let z := ∑ f : Fin n → V, wordMass π legalEmission (List.ofFn f ++ [-(∑ i ∈ U, f i)])
  have h₀ : 0 ≤ z := Finset.sum_nonneg (fun f _ => Finset.sum_nonneg (fun s _ =>
    mul_nonneg (hπ s) (pathMass_nonneg legalEmission legal_emission_nonneg _ s)))
  have h₁ : z ≤ 1/2 := last_column_event_le_half hk hc π hπ ht n _
  change (1-p)*F = z-p at identity
  have den := sub_pos.mpr hp'
  constructor
  · rw [div_le_iff₀ den]; nlinarith
  · apply (mul_lt_mul_left den).mp
    linarith

end
end Graham
