import Graham.Pattern
import Graham.PairedCuts
import Graham.Threshold
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

private theorem prob_character {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V → ℝ)
    (hw : ∀ D, 0 ≤ w D) (total : ∑ D, w D = 1) (T : Finset V) :
    |fourier w T| ≤ 1 := by
  have hsign (D : Finset V) : |walsh T D| = 1 := by
    unfold walsh
    rw [Finset.abs_prod]
    have hz (i : V) : |signAt D i| = 1 := by by_cases hi : i ∈ D <;> simp [signAt,hi]
    simp [hz]
  calc
    _ ≤ ∑ D, |w D * walsh T D| := Finset.abs_sum_le_sum_abs _ _
    _ = 1 := by simp [abs_mul,hsign,abs_of_nonneg (hw _),total]

/-- At the article's actual threshold, it suffices to prove coverage and
two local character estimates for the cut distributions. -/
theorem sharp_of_cut_estimates {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V))
    (L : Finset V) (hL : L ∈ B) (d n : ℕ) (hn : 2^(32*L.card*d) ≤ n)
    (hd : 1 ≤ d) (hk : 2 ≤ L.card) :
    let r := n/(2*(6*d+1))
    let q := 2^L.card
    let b := q^(2*(5*d+1))
    let K := 2*d+8*(5*d+1)*q*b
    let p := ((q:ℝ))⁻¹
    let η := (((q*b:ℕ):ℝ))⁻¹
    ∀ (W : Fin r → Finset V → ℝ) (star : Finset V → ℝ),
    (∀ j D, 0 ≤ W j D) → (∀ D, 0 ≤ star D) →
    (∀ j, ∑ D, W j D = 1) → (∑ D, star D = 1) →
    (∀ D, ¬Blocking B D → (∀ j, W j D = 0) ∧ star D = 0) →
    (∀ T, (∃ (j : Fin r) (base : ℝ), fourier (W j) T = fourier star T ∧
        (∀ i, i ≠ j → fourier (W i) T = base) ∧ 0 ≤ p+(1-p)*base) ∨
      (∃ E : Finset (Fin r), E.card ≤ K ∧
        ∀ j, j ∉ E → η ≤ p+(1-p)*fourier (W j) T)) →
    ExactMaximum B (2^(Fintype.card V-L.card)) := by
  intro r q b K p η W star pos pos' sums sum' support cases
  have budget : (2*K+2)*q*b ≤ r := cut_pair_budget L.card d n hk hd hn
  have hq : 1 ≤ q := Nat.pow_pos (by decide)
  have hb : 1 ≤ b := Nat.pow_pos (by omega)
  have hor : 1 < r := by
    have hs : 2*K+2 ≤ (2*K+2)*q*b := calc
      _ = (2*K+2)*1*1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hb
    omega
  have hr : 1 < Fintype.card (Fin r) := by simpa using hor
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := by
    change (q:ℝ)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have den : (1:ℝ) ≤ (↑(q*b:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ q*b from Nat.mul_pos hq hb)
  have hη : η ≤ 1 := inv_le_one_of_one_le₀ den
  have hd' : 0 < (↑(q*b:ℕ):ℝ) := by linarith
  have hcount : (2*(K:ℝ)+2) ≤ (r:ℝ)*η := by
    change _ ≤ (r:ℝ)*((↑(q*b:ℕ):ℝ))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hd']
    exact_mod_cast (show (2*K+2)*(q*b) ≤ r by simpa only [Nat.mul_assoc] using budget)
  have hm (x : ℝ) (hx : |x| ≤ 1) : -1 ≤ p+(1-p)*x ∧ p+(1-p)*x ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ x+1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h₂)]
  have floor (T : Finset V) : 0 ≤ pairedValue p (fun j => fourier (W j) T) (fourier star T) := by
    apply paired_floor_from_cases _ _ _ hr
    rcases cases T with hs | ⟨E,he,hg⟩
    · exact Or.inl hs
    · refine Or.inr ⟨E,η,hη,(hm _ (prob_character star pos' sum' T)).2,?_,hg,?_⟩
      · exact fun j _ => (hm _ (prob_character (W j) (pos j) (sums j) T)).1
      · rw [Fintype.card_fin]
        have he' : (E.card:ℝ) ≤ K := by exact_mod_cast he
        linarith
  apply exactMaximum_of_certificate hL
  simpa only [p,q,Nat.cast_pow,Nat.cast_ofNat] using
    certificateOfPairedCuts p W star hr sums sum' support floor

end
end Graham
