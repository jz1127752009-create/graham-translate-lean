import Graham.Prescribe
import Mathlib.Algebra.Module.Pi
import Graham.Pattern
import Graham.PairedCuts

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

/-- Lemma 8, on every finite integer interval, including intervals too short
to contain a translate. A legal word is independent on every partial translate. -/
theorem lemma8_all_ones (A : Finset ℤ) (hA : A.Nonempty) (a : ℤ) (n : ℕ)
    (f : Column A.card →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    ∃ w : ℤ → Column A.card, legalOn A (Finset.Ico a (a+n)) w ∧
      ∀ i ∈ Finset.Ico a (a+n), f (w i) = 1 := by
  have hc : 2^A.card ≤ Fintype.card (Column A.card) := by simp [Column, ZMod.card]
  have nz : f.toAddMonoidHom ≠ 0 := by
    intro h
    apply hf
    ext x
    exact DFunLike.congr_fun h x
  induction n with
  | zero =>
    obtain ⟨w,hw⟩ := ordinary_legal_word A hc a 0
    exact ⟨w, hw, by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,bits⟩ := ih
    let t : ℤ := a+n
    have old : (Finset.Icc (t-(n:ℤ)) t).erase t = Finset.Ico a (a+n) := by
      ext i
      simp only [Finset.mem_erase,Finset.mem_Icc,Finset.mem_Ico,t]
      omega
    obtain ⟨v,hv,hbit⟩ := legal_one_bit A n t w f.toAddMonoidHom nz hA hc (old.symm ▸ hw)
    refine ⟨Function.update w t v, ?_, ?_⟩
    · have interval : Finset.Ico a (a+(n+1:ℕ)) = Finset.Icc (t-(n:ℤ)) t := by
        ext i
        simp only [Finset.mem_Ico,Finset.mem_Icc,t,Nat.cast_add,Nat.cast_one]
        omega
      rw [interval]
      exact (mem_legalExtensions _ _ _ _ _).mp hv
    · intro i hi
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
      by_cases eq : i = t
      · subst i
        simpa only [Function.update_self] using hbit
      · rw [Function.update_of_ne eq]
        apply bits
        exact Finset.mem_Ico.mpr ⟨hl,by dsimp [t] at eq; omega⟩

private theorem two_cut_pairs (A : Finset ℤ) (hA : A.Nonempty) (hk : 2 ≤ A.card)
    (n : ℕ) (hn : 2^(32*A.card*(A.max' hA-A.min' hA).toNat) ≤ n) :
    1 < n / (2*(6*(A.max' hA-A.min' hA).toNat+1)) := by
  let d := (A.max' hA-A.min' hA).toNat
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hk
  have h₁ := A.min'_le a ha
  have h₂ := A.le_max' a ha
  have h₃ := A.min'_le b hb
  have h₄ := A.le_max' b hb
  have hd : 1 ≤ d := by dsimp [d]; omega
  have large := Nat.lt_two_pow_self (n := 32*A.card*d)
  have coeff : 32*d ≤ (32*A.card)*d := Nat.mul_le_mul_right d (by omega)
  change 2 ≤ n/(2*(6*d+1))
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  change 2^(32*A.card*d) ≤ n at hn
  omega

/-- At a modulus in the range of Theorem 2, Lemma 13's mass and support
and the last assertion of Lemma 15 for equation (4) imply the full result.
All inputs concerning W are explicit theorem parameters. -/
theorem theorem2_at_modulus_of_13_15 (A : Finset ℤ) (hA : A.Nonempty) (hk : 2 ≤ A.card)
    (n : ℕ) [NeZero n] (hn : 2^(32*A.card*(A.max' hA-A.min' hA).toNat) ≤ n) :
    let X := A.image (fun a : ℤ => (a : ZMod n))
    let r := n / (2*(6*(A.max' hA-A.min' hA).toNat+1))
    let p := ((2:ℝ)^A.card)⁻¹
    ∀ (W : Fin r → Finset (ZMod n) → ℝ) (star : Finset (ZMod n) → ℝ),
      (∀ i, ∑ D, W i D = 1) → (∑ D, star D = 1) →
      (∀ D, ¬ Blocking (orbit X) D → (∀ i, W i D = 0) ∧ star D = 0) →
      (∀ T, -p ≤ fourier (pairedMass p W star) T) →
      ExactMaximum (orbit X) (2^(n-A.card)) := by
  intro X r p W star normalized starNormalized supported floor
  have hr : 1 < Fintype.card (Fin r) := by simpa [r] using two_cut_pairs A hA hk n hn
  let cert : Certificate (orbit X) p := {
    mass := pairedMass p W star
    total := pairedMass_total p W star hr normalized starNormalized
    supported := fun D h => by
      obtain ⟨hw,hs⟩ := supported D h
      simp [pairedMass,hw,hs]
    spectralFloor := floor }
  have size : X.card = A.card := pattern_card_mod A hA n (pattern_diameter_lt hk hn)
  have cert' : Certificate (orbit X) ((2:ℝ)^X.card)⁻¹ := size.symm ▸ cert
  simpa only [size] using cyclicMaximum_of_certificate X cert'

end
end Graham
