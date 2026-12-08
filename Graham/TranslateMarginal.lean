import Graham.PairedCuts
import Graham.SpectralCeiling

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem restriction_kernel (B R D : Finset V) (hr : R ⊆ B) :
    (∑ T ∈ B.powerset, walsh T R * walsh T D) =
      if D ∩ B = R then (2:ℝ)^B.card else 0 := by
  classical
  let g (i : V) := signAt R i * signAt D i
  have expansion : (∑ T ∈ B.powerset, walsh T R * walsh T D) =
      ∏ i ∈ B, (g i + 1) := by
    simpa [g,walsh,Finset.prod_mul_distrib] using (Finset.prod_add g (fun _ => (1:ℝ)) B).symm
  rw [expansion]
  split_ifs with h
  · have terms (i : V) (hi : i ∈ B) : g i + 1 = 2 := by
      have e : i ∈ R ↔ i ∈ D := by rw [← h]; simp [hi]
      by_cases hm : i ∈ D <;> norm_num [g,signAt,e,hm]
    rw [Finset.prod_congr rfl terms]
    simp
  · obtain ⟨i,hi,hd⟩ : ∃ i ∈ B, ¬(i ∈ D ↔ i ∈ R) := by
      by_contra hn
      push_neg at hn
      apply h
      ext i
      by_cases hi : i ∈ B
      · simpa [hi] using hn i hi
      · simp [hi, show i ∉ R from fun hr' => hi (hr hr')]
    apply Finset.prod_eq_zero hi
    by_cases hx : i ∈ R <;> by_cases hy : i ∈ D <;> simp_all [g,signAt]

/-- Fourier inversion on the coordinates of a single translate.
Only Fourier coefficients at subsets of B enter the answer. -/
theorem flat_translate_marginal (B R : Finset V) (hr : R ⊆ B) (m : Finset V → ℝ)
    (emptyCoeff : fourier m ∅ = 1-((2:ℝ)^B.card)⁻¹)
    (otherCoeff : ∀ T ⊆ B, T ≠ ∅ → fourier m T = -((2:ℝ)^B.card)⁻¹) :
    (∑ D, if D ∩ B = R then m D else 0) = if R = ∅ then 0 else ((2:ℝ)^B.card)⁻¹ := by
  let q := (2:ℝ)^B.card
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have inv (w : Finset V → ℝ) : (∑ T ∈ B.powerset, walsh T R * fourier w T) =
      q*(∑ D, if D ∩ B = R then w D else 0) := by
    calc
      _ = ∑ T ∈ B.powerset, ∑ D, w D * (walsh T R * walsh T D) := by
        simp only [fourier,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_congr rfl; intro D _; ring
      _ = ∑ D, w D * (∑ T ∈ B.powerset, walsh T R * walsh T D) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro D _
        rw [restriction_kernel B R D hr]
        split_ifs <;> simp [q,mul_comm]
  have coeff (T : Finset V) (ht : T ∈ B.powerset) :
      fourier m T = (if T = ∅ then 1 else 0) - q⁻¹ := by
    by_cases h : T = ∅
    · subst T; simpa [q] using emptyCoeff
    · simpa [h,q] using otherCoeff T (Finset.mem_powerset.mp ht) h
  have total : (∑ T ∈ B.powerset, walsh T R) = if R = ∅ then q else 0 := by
    simpa [q,walsh_empty_right,eq_comm (a := (∅ : Finset V))] using restriction_kernel B R ∅ hr
  have id := inv m
  rw [Finset.sum_congr rfl (fun T ht => congrArg (fun a : ℝ => walsh T R*a) (coeff T ht))] at id
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset,if_true,walsh_empty_left] at id
  rw [total] at id
  by_cases h : R = ∅
  · rw [if_pos h, mul_inv_cancel₀ hq, sub_self] at id
    exact (mul_eq_zero.mp id.symm).resolve_left hq |>.trans (if_pos h).symm
  · rw [if_neg h, zero_mul, sub_zero] at id
    rw [if_neg h]
    apply mul_left_cancel₀ hq
    rw [mul_inv_cancel₀ hq]
    exact id.symm

/-- The exact (unnormalized) marginal in manuscript Lemma 14.
Inputs are only the normalization and the nonconstant short-arc coefficients
in equations (7)–(9) of the supplement. No long-arc estimates are used. -/
theorem lemma14_of_short_coefficients {r : ℕ} (B R : Finset V) (hR : R ⊆ B)
    (hr : 1 < r) (hk : 0 < B.card) (W : Fin r → Finset V → ℝ) (star : Finset V → ℝ)
    (normW : ∀ j, ∑ D, W j D = 1) (normStar : ∑ D, star D = 1)
    (short : ∀ T ⊆ B, T ≠ ∅ →
      fourier (pairedMass ((2:ℝ)^B.card)⁻¹ W star) T = -((2:ℝ)^B.card)⁻¹) :
    (∑ D, if D ∩ B = R then ((∑ j, W j D) - star D) else 0) =
      ((r:ℝ)-1)*(if R = ∅ then 0 else 1)/((2:ℝ)^B.card-1) := by
  let q := (2:ℝ)^B.card
  have hq' : 1 < q := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega)
  have hq : q ≠ 0 := by linarith
  have hq1 : q-1 ≠ 0 := by linarith
  have hr' : (r:ℝ)-1 ≠ 0 := by
    have : (1:ℝ)<r := by exact_mod_cast hr
    linarith
  have hz : fourier (pairedMass q⁻¹ W star) ∅ = 1-q⁻¹ := by
    simpa only [fourier,walsh_empty_left,mul_one] using
      pairedMass_total q⁻¹ W star (by simpa using hr) normW normStar
  have hm := flat_translate_marginal B R hR _ hz short
  let s := ∑ D, if D ∩ B = R then ((∑ j, W j D) - star D) else 0
  have factor : ((1-q⁻¹)/((r:ℝ)-1))*s = if R = ∅ then 0 else q⁻¹ := by
    simpa only [s,Finset.mul_sum,mul_ite,mul_zero,pairedMass,Fintype.card_fin,q] using hm
  change s = ((r:ℝ)-1)*(if R = ∅ then 0 else 1)/(q-1)
  field_simp [hq,hr'] at factor
  field_simp [hq1]
  split_ifs at factor ⊢ <;> nlinarith

end
end Graham
