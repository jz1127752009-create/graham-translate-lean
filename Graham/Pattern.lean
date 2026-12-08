import Graham.Cyclic

namespace Graham

/-- Reduction modulo a circumference exceeding the diameter preserves the pattern. -/
theorem pattern_card_mod (A : Finset ℤ) (ha : A.Nonempty) (n : ℕ) [NeZero n]
    (hd : (A.max' ha - A.min' ha).toNat < n) :
    (A.image (fun a : ℤ => (a : ZMod n))).card = A.card := by
  apply Finset.card_image_iff.mpr
  intro a ha' b hb' hab
  have ha₁ := A.min'_le a ha'
  have ha₂ := A.le_max' a ha'
  have hb₁ := A.min'_le b hb'
  have hb₂ := A.le_max' b hb'
  have hdiff := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp hab
  rcases lt_trichotomy a b with h | h | h
  · have := Int.le_of_dvd (show 0 < b - a by omega) hdiff
    omega
  · exact h
  · have hrev := (ZMod.intCast_eq_intCast_iff_dvd_sub b a n).mp hab.symm
    have := Int.le_of_dvd (show 0 < a - b by omega) hrev
    omega

theorem pattern_diameter_lt {k d n : ℕ} (hk : 2 ≤ k)
    (hn : 2^(32*k*d) ≤ n) : d < n := by
  have h : d ≤ 32*k*d := by
    calc
      d = 1*d := (one_mul d).symm
      _ ≤ (32*k)*d := Nat.mul_le_mul_right d (by omega)
  exact lt_of_le_of_lt h (lt_of_lt_of_le Nat.lt_two_pow_self hn)

/-- The lower bound in Theorem 2 requires no spectral hypothesis. -/
theorem article_lower_bound (A : Finset ℤ) (ha : A.Nonempty) (hk : 2 ≤ A.card)
    (n : ℕ) [NeZero n] (hn : 2^(32*A.card*(A.max' ha - A.min' ha).toNat) ≤ n) :
    ∃ F, IntersectingOver (orbit (A.image (fun a : ℤ => (a : ZMod n)))) F ∧
      F.card = 2^(n-A.card) := by
  let X := A.image (fun a : ℤ => (a : ZMod n))
  have hcard : X.card = A.card := pattern_card_mod A ha n (pattern_diameter_lt hk hn)
  refine ⟨kernelFamily X, kernel_intersecting (self_mem_orbit X), ?_⟩
  rw [kernel_card, ZMod.card, hcard]

/-- Theorem 2 follows from constructing the certificate on the reduced pattern.
The premise is precisely the remaining existence statement. -/
theorem article_of_certificates
    (hc : ∀ (A : Finset ℤ) (ha : A.Nonempty), 2 ≤ A.card →
      ∀ (n : ℕ) [NeZero n], 2^(32*A.card*(A.max' ha - A.min' ha).toNat) ≤ n →
        Nonempty (Certificate (orbit (A.image (fun a : ℤ => (a : ZMod n))))
          ((2 : ℝ)^A.card)⁻¹)) :
    ArticleTheoremTwo := by
  intro A ha hk n inst hn
  let X := A.image (fun a : ℤ => (a : ZMod n))
  have hcard : X.card = A.card := pattern_card_mod A ha n (pattern_diameter_lt hk hn)
  obtain ⟨c⟩ := hc A ha hk n hn
  have c' : Certificate (orbit X) ((2 : ℝ)^X.card)⁻¹ := by
    rw [hcard]
    exact c
  simpa only [hcard] using cyclicMaximum_of_certificate X c'

end Graham
