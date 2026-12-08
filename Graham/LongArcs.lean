import Graham.PairedCuts
import Graham.Threshold

namespace Graham

open scoped BigOperators

/-- Rational bound on exponential decay. The product formulation includes
δ=1 without a division by 1-δ. -/
theorem decay_times_linear (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a : ℕ) :
    (1-δ)^a * (1 + (a : ℝ)*δ) ≤ 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : (1-δ)*(1+((a : ℝ)+1)*δ) ≤ 1+(a : ℝ)*δ := by
      nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ (a : ℝ)+1 by positivity)]
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg (sub_nonneg.mpr h1) _)).trans ih

/-- Dense-case conversion of the marked-pair decay into the required small
Fourier coefficient. In the manuscript, a is at least 2q/δ. -/
theorem dense_window_bound {δ q z : ℝ} {a : ℕ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hq : 0 < q) (ha : 2*q ≤ (a : ℝ)*δ) (hz : |z| ≤ (1-δ)^a) :
    |z| < q⁻¹/2 := by
  have hden : 0 < 1 + (a : ℝ)*δ := by positivity
  have hpow := (le_div_iff₀ hden).mpr (decay_times_linear δ h0 h1 a)
  have hcut : 1 / (1 + (a : ℝ)*δ) < q⁻¹/2 := by
    rw [inv_eq_one_div, div_div, div_lt_div_iff₀ hden (by positivity)]
    linarith
  exact lt_of_le_of_lt (hz.trans hpow) hcut

/-- Contribution of a partition with no prescribed test sites. Both a split
across two nonempty free parts and a single free part containing a wide test
set are allowed. -/
theorem good_long_pair {p η x y z : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hη : η ≤ p/2)
    (cases : (-p/(1-p) ≤ x ∧ -p/(1-p) ≤ y ∧ x ≤ 1/2 ∧ y ≤ 1/2) ∨
             (p+(1-p)*(x*y) = z ∧ η ≤ z)) :
    η ≤ p+(1-p)*(x*y) := by
  rcases cases with ⟨hx,hy,hx',hy'⟩ | ⟨he,hz⟩
  · exact hη.trans (two_factor_floor p x y hp hp' hx hy hx' hy')
  · rwa [he]

end Graham
