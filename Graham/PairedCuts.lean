import Graham.Cyclic
import Graham.Estimates

namespace Graham

open scoped BigOperators
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

/-- Equation (4), with the Boolean-cube factor absorbed into the mass. -/
def pairedMass (p : ℝ) (W : J → Finset V → ℝ) (star : Finset V → ℝ)
    (D : Finset V) : ℝ :=
  ((1-p) / ((Fintype.card J : ℝ)-1)) * ((∑ j, W j D) - star D)

theorem pairedMass_total (p : ℝ) (W : J → Finset V → ℝ) (star : Finset V → ℝ)
    (hr : 1 < Fintype.card J) (hW : ∀ j, ∑ D, W j D = 1)
    (hs : ∑ D, star D = 1) : ∑ D, pairedMass p W star D = 1-p := by
  have hd : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < Fintype.card J := by exact_mod_cast hr
    linarith
  unfold pairedMass
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [hW]
  simp [hs, hd]

theorem fourier_pairedMass (p : ℝ) (W : J → Finset V → ℝ)
    (star : Finset V → ℝ) (T : Finset V) :
    fourier (pairedMass p W star) T =
      ((1-p) / ((Fintype.card J : ℝ)-1)) *
        ((∑ j, fourier (W j) T) - fourier star T) := by
  unfold fourier pairedMass
  simp_rw [mul_assoc, sub_mul, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm]

/-- Equation (11) of the supplement. Subtracting the average leaves only
the all-cut coefficient and one copy of the average, divided by r-1. -/
theorem paired_average_error {r : ℕ} (hr : 1 < r) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (H : Fin r → ℝ) (star : ℝ) (hh : ∀ j, |H j| ≤ 1) (hs : |star| ≤ 1) :
    let avg := (∑ j, H j)/(r:ℝ)
    |pairedValue p H star - p - (1-p)*avg| ≤ 2/((r:ℝ)-1) := by
  let avg := (∑ j, H j)/(r:ℝ)
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith
  have den : 0 < (r:ℝ)-1 := by linarith
  have habs : |avg| ≤ 1 := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => hh j)).trans_eq (by simp))
  have delta : |avg-star| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have eq : pairedValue p H star - p - (1-p)*avg = (1-p)*(avg-star)/((r:ℝ)-1) := by
    unfold pairedValue avg
    simp only [Fintype.card_fin]
    field_simp [den.ne',pos.ne']
    ring
  change |pairedValue p H star - p - (1-p)*avg| ≤ _
  rw [eq,abs_div,abs_of_pos den,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp')]
  apply div_le_div_of_nonneg_right _ den.le
  exact (mul_le_mul_of_nonneg_left delta (sub_nonneg.mpr hp')).trans (by linarith)

/-- Positivity of the shifted partition coefficient is the only spectral
estimate needed after the partition weights have been constructed. -/
def certificateOfPairedCuts {B : Finset (Finset V)} (p : ℝ)
    (W : J → Finset V → ℝ) (star : Finset V → ℝ) (hr : 1 < Fintype.card J)
    (hW : ∀ j, ∑ D, W j D = 1) (hs : ∑ D, star D = 1)
    (supp : ∀ D, ¬ Blocking B D → (∀ j, W j D = 0) ∧ star D = 0)
    (floor : ∀ T, 0 ≤ pairedValue p (fun j => fourier (W j) T) (fourier star T)) :
    Certificate B p where
  mass := pairedMass p W star
  supported D h := by
    obtain ⟨hW₀, hs₀⟩ := supp D h
    simp [pairedMass, hW₀, hs₀]
  total := pairedMass_total p W star hr hW hs
  spectralFloor T := by
    rw [fourier_pairedMass]
    have h := floor T
    unfold pairedValue at h
    linarith only [show 0 ≤ p + (1-p) / ((Fintype.card J : ℝ)-1) *
      ((∑ j, fourier (W j) T) - fourier star T) by
        convert h using 1 <;> ring]

/-- Sparse case in Lemma 15. Each exceptional pair may contribute as little as
-1. The estimate applies to the actual sum, before dividing by r-1. -/
theorem sparse_pair_sum [DecidableEq J] (E : Finset J) (g : J → ℝ) (star η : ℝ)
    (hη : η ≤ 1) (hstar : star ≤ 1) (bad : ∀ j ∈ E, -1 ≤ g j)
    (good : ∀ j, j ∉ E → η ≤ g j)
    (hcount : 2*(E.card : ℝ)+1 ≤ (Fintype.card J : ℝ)*η) :
    0 ≤ (∑ j, g j) - star := by
  classical
  have hb : (∑ _j ∈ E, (-1 : ℝ)) ≤ ∑ j ∈ E, g j := Finset.sum_le_sum bad
  have hg : (∑ _j ∈ Eᶜ, η) ≤ ∑ j ∈ Eᶜ, g j :=
    Finset.sum_le_sum (fun j hj => good j (Finset.mem_compl.mp hj))
  have hcard : (E.card : ℝ) + (Eᶜ.card : ℝ) = Fintype.card J := by
    exact_mod_cast (show E.card + Eᶜ.card = Fintype.card J by
      rw [Finset.card_compl]; have := Finset.card_le_univ E; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at hb hg
  rw [← Finset.sum_add_sum_compl E]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.card by positivity) (sub_nonneg.mpr hη),
    congrArg (fun x : ℝ => x*η) hcard]

theorem shifted_pair_sum (p : ℝ) (H : J → ℝ) (star : ℝ) (hr : 1 < Fintype.card J) :
    ((Fintype.card J : ℝ)-1)*pairedValue p H star =
      (∑ j, (p+(1-p)*H j)) - (p+(1-p)*star) := by
  have hr' : (Fintype.card J : ℝ)-1 ≠ 0 := by
    have h : (1 : ℝ) < Fintype.card J := by exact_mod_cast hr
    linarith
  unfold pairedValue
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hr'] <;> ring

/-- Short arcs cancel exactly. On any other arc, positivity follows by
summing shifted contributions from the ordinary and exceptional cut pairs.
The dense case uses an empty exceptional set. -/
theorem paired_floor_from_cases [DecidableEq J] (p : ℝ) (H : J → ℝ) (star : ℝ)
    (hr : 1 < Fintype.card J)
    (cases :
      (∃ (i : J) (base : ℝ), H i = star ∧ (∀ j, j ≠ i → H j = base) ∧
        0 ≤ p+(1-p)*base) ∨
      (∃ (E : Finset J) (η : ℝ), η ≤ 1 ∧ p+(1-p)*star ≤ 1 ∧
        (∀ j ∈ E, -1 ≤ p+(1-p)*H j) ∧ (∀ j, j ∉ E → η ≤ p+(1-p)*H j) ∧
        2*(E.card : ℝ)+1 ≤ (Fintype.card J : ℝ)*η)) :
    0 ≤ pairedValue p H star := by
  rcases cases with ⟨i, base, hi, hrest, hb⟩ | ⟨E, η, hη, hs, hbad, hgood, hc⟩
  · rw [one_cut_cancels i H p base star hr hi hrest]
    exact hb
  · have h := sparse_pair_sum E (fun j => p+(1-p)*H j) (p+(1-p)*star) η
      hη hs hbad hgood hc
    rw [← shifted_pair_sum p H star hr] at h
    have hh : (1 : ℝ) < Fintype.card J := by exact_mod_cast hr
    exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hh)

end
end Graham
