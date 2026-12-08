import Graham.Cyclic

namespace Graham

open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem walsh_swap (T S : Finset V) : walsh T S = walsh S T := by
  simp [walsh, signAt, Finset.inter_comm]

theorem walsh_delta (T X Y : Finset V) : walsh T (delta X Y) = walsh T X * walsh T Y := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> norm_num [signAt, delta, hx, hy]

/-- Fourier coefficients sum to zero on each coset of the coordinate cube
of a translate. Only the vanishing of the weight at sets missing B is used. -/
theorem coset_fourier_sum (B T : Finset V) (m : Finset V → ℝ)
    (supp : ∀ S, Disjoint B S → m S = 0) :
    ∑ R ∈ B.powerset, fourier m (delta T R) = 0 := by
  classical
  have char (R S : Finset V) : walsh (delta T R) S = walsh S T * walsh R S := by
    rw [walsh_swap (delta T R) S, walsh_delta, walsh_swap S R]
  unfold fourier
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hd : Disjoint B S
  · simp [supp S hd]
  · obtain ⟨i, hi, hs⟩ := Finset.not_disjoint_iff.mp hd
    have orth : ∑ R ∈ B.powerset, walsh R S = 0 := by
      calc
        _ = ∏ j ∈ B, (signAt S j + 1) := by
          simpa [walsh] using (Finset.prod_add (signAt S) (fun _ => (1 : ℝ)) B).symm
        _ = 0 := Finset.prod_eq_zero hi (by simp [signAt, hs])
    simp_rw [char, ← mul_assoc]
    rw [← Finset.mul_sum, orth, mul_zero]

/-- Lemma 18, also valid at frequencies contained in a translate. -/
theorem certificate_spectral_ceiling {B : Finset (Finset V)} {p : ℝ}
    (c : Certificate B p) {L : Finset V} (hL : L ∈ B) (T : Finset V) :
    fourier c.mass T ≤ ((2 : ℝ)^L.card - 1)*p := by
  classical
  have vanish := coset_fourier_sum L T c.mass (fun S h => c.supported S (by
    intro hl
    obtain ⟨i, hi, hs⟩ := hl L hL
    exact Finset.disjoint_left.mp h hi hs))
  have hem : (∅ : Finset V) ∈ L.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hsum := Finset.add_sum_erase L.powerset (fun R => fourier c.mass (delta T R)) hem
  rw [vanish] at hsum
  simp only [delta, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty] at hsum
  have low : (∑ _R ∈ L.powerset.erase ∅, -p) ≤
      ∑ R ∈ L.powerset.erase ∅, fourier c.mass (delta T R) :=
    Finset.sum_le_sum fun R _ => c.spectralFloor _
  have hcard : ((L.powerset.erase ∅).card : ℝ) = (2 : ℝ)^L.card-1 := by
    have h := Finset.card_erase_add_one hem
    rw [Finset.card_powerset] at h
    have h' : ((L.powerset.erase ∅).card : ℝ) + 1 = (2 : ℝ)^L.card := by exact_mod_cast h
    linarith
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at low
  change fourier c.mass T + (∑ R ∈ L.powerset.erase ∅, fourier c.mass (delta T R)) = 0 at hsum
  linarith

/-- The support and the sharp floor already imply the claimed values at all
nonempty subfrequencies of a translate. This bypasses Lemma 14 when applying
the ratio bound and recovers the conclusion of Lemma 17 afterwards. -/
theorem tight_subfrequencies {B : Finset (Finset V)} {L T : Finset V}
    (hL : L ∈ B) (hT : T ⊆ L) (hne : T ≠ ∅)
    (c : Certificate B ((2 : ℝ)^L.card)⁻¹) :
    fourier c.mass T = -((2 : ℝ)^L.card)⁻¹ := by
  classical
  let p : ℝ := ((2 : ℝ)^L.card)⁻¹
  have hcos := coset_fourier_sum L ∅ c.mass (fun S h => c.supported S (by
    intro hb
    obtain ⟨i, hi, hs⟩ := hb L hL
    exact Finset.disjoint_left.mp h hi hs))
  simp only [delta, Finset.empty_sdiff, Finset.sdiff_empty, Finset.empty_union] at hcos
  let U := L.powerset.erase ∅
  have hem : (∅ : Finset V) ∈ L.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hT' : T ∈ U := Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hT⟩
  have h0 : fourier c.mass ∅ = 1-p := by
    simpa [fourier, walsh_empty_left, p] using c.total
  have hs := Finset.add_sum_erase L.powerset (fourier c.mass) hem
  change fourier c.mass ∅ + (∑ R ∈ U, fourier c.mass R) = _ at hs
  rw [hcos, h0] at hs
  have hcard : (U.card : ℝ) + 1 = (2 : ℝ)^L.card := by
    exact_mod_cast (Finset.card_erase_add_one hem).trans (Finset.card_powerset L)
  have hprod : ((U.card : ℝ)+1)*p = 1 := by
    rw [hcard]; dsimp [p]; exact mul_inv_cancel₀ (by positivity)
  have hall : (∑ R ∈ U, (fourier c.mass R + p)) = 0 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith
  have nonneg (R : Finset V) : 0 ≤ fourier c.mass R + p := by
    have hf : -p ≤ fourier c.mass R := c.spectralFloor R
    linarith
  have hle := Finset.single_le_sum (f := fun R => fourier c.mass R + p)
    (fun R _ => nonneg R) hT'
  rw [hall] at hle
  change fourier c.mass T = -p
  linarith [nonneg T]

end
end Graham
