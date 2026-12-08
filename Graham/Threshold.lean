import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Graham

/-- Polynomial factor in the count of cut pairs. -/
private theorem polynomial_allowance (d : ℕ) (hd : 1 ≤ d) :
    3108*d*d ≤ 4^(6*d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      decide
    have hp : 1 ≤ d := by omega
    have hs : d+1 ≤ 2*d := by omega
    have hsq := Nat.mul_le_mul hs hs
    calc
      3108*(d+1)*(d+1) ≤ 3108*(2*d)*(2*d) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3108 hsq
      _ = (3108*d*d)*4 := by ring
      _ ≤ 4^(6*d)*4^6 := Nat.mul_le_mul (ih hp) (by decide)
      _ = 4^(6*(d+1)) := by rw [← pow_add]; congr 1

/-- Equation (15) of the four-page supplement in integer arithmetic. Here
b = δ⁻¹, and the right side is the number of cut pairs available. -/
theorem supplement_cut_budget (k d n : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hn : 2^(32*k*d) ≤ n) :
    let q := 2^k
    let h := 6*d+1
    let m := 5*d+1
    let b := q^(2*m)
    let K := 2*d+8*m*q*b
    1+4*(K+1)*q*b ≤ n/(2*h) := by
  let q := 2^k
  let h := 6*d+1
  let m := 5*d+1
  let b := q^(2*m)
  let K := 2*d+8*m*q*b
  change 1+4*(K+1)*q*b ≤ n/(2*h)
  have hq : 4 ≤ q := by
    change 2^2 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) hk
  have hb : 1 ≤ b := Nat.pow_pos (by omega : 0 < q)
  have hm : 2*d+1 ≤ m := by dsimp [m]; omega
  have hm' : m ≤ m*q*b := calc
    m = m*1*1 := by simp
    _ ≤ m*q*b := Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) hb
  have hK : K+1 ≤ 9*m*q*b := by dsimp [K]; nlinarith
  have hmpos : 0 < m := by dsimp [m]; omega
  have hqpos : 0 < q := by omega
  have hbpos : 0 < b := by omega
  have hscale : 0 < m*q^2*b^2 := Nat.mul_pos (Nat.mul_pos hmpos (Nat.pow_pos hqpos)) (Nat.pow_pos hbpos)
  have hbound : 1+4*(K+1)*q*b ≤ 37*(m*q^2*b^2) := calc
    _ ≤ 1+4*(9*m*q*b)*q*b := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK))) _
    _ = 1+36*(m*q^2*b^2) := by ring
    _ ≤ _ := by omega
  have hh : h ≤ 7*d := by dsimp [h]; omega
  have hmm : m ≤ 6*d := by dsimp [m]; omega
  have hpoly : 3108*d*d ≤ q^(6*d) :=
    (polynomial_allowance d hd).trans (Nat.pow_le_pow_left hq _)
  have hpos : 0 < 2*h := by dsimp [h]; omega
  apply (Nat.le_div_iff_mul_le hpos).mpr
  calc
    (1+4*(K+1)*q*b)*(2*h) ≤ (37*(m*q^2*b^2))*(2*h) := Nat.mul_le_mul_right _ hbound
    _ = 74*(h*m)*(q^2 * b^2) := by ring
    _ ≤ 74*((7*d)*(6*d))*(q^2*b^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hmm))
    _ = (3108*d*d) * q^(20*d+6) := by
      dsimp [b, m]
      rw [← pow_mul q (2*(5*d+1)) 2, ← pow_add]
      congr 1 <;> ring
    _ ≤ q^(6*d) * q^(20*d+6) := Nat.mul_le_mul_right _ hpoly
    _ ≤ q^(32*d) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = 2^(32*k*d) := by
      dsimp [q]
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ n := hn

/-- The weaker count used by the direct, unaveraged bound. -/
theorem cut_pair_budget (k d n : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hn : 2^(32*k*d) ≤ n) :
    let q := 2^k
    let h := 6*d+1
    let m := 5*d+1
    let b := q^(2*m)
    let K := 2*d+8*m*q*b
    (2*K+2)*q*b ≤ n/(2*h) := by
  dsimp only
  have H := supplement_cut_budget k d n hk hd hn
  dsimp only at H
  apply le_trans _ H
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end Graham
