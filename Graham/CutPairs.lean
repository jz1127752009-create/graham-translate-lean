import Graham.CutGeometry

namespace Graham
open Classical

/-- The prescribed sites for cut pair i, in the representatives 0,...,n-1.
The last prescribed run also ends before n since 2rh ≤ n. -/
def pairRuns {n : ℕ} [NeZero n] (h d r : ℕ) (i : Fin r) : Finset (ZMod n) :=
  Finset.univ.filter (fun x =>
    (i.val*h ≤ x.val ∧ x.val < i.val*h+d) ∨
    ((2*r-1-i.val)*h ≤ x.val ∧ x.val < (2*r-1-i.val)*h+d))

theorem runs_disjoint {n : ℕ} [NeZero n] (h d r : ℕ) (hd : d ≤ h) {i j : Fin r} (hne : i ≠ j) :
    Disjoint (pairRuns (n := n) h d r i) (pairRuns h d r j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have unique (a b : ℕ) (ha : a*h ≤ x.val ∧ x.val < a*h+d)
      (hb : b*h ≤ x.val ∧ x.val < b*h+d) : a = b := by
    rcases lt_trichotomy a b with hab|hab|hab
    · have hle := Nat.mul_le_mul_right h (show a+1 ≤ b by omega)
      rw [Nat.add_mul,one_mul] at hle; omega
    · exact hab
    · have hle := Nat.mul_le_mul_right h (show b+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hle; omega
  have hi := i.isLt
  have hj := j.isLt
  apply hne
  apply Fin.ext
  rcases (Finset.mem_filter.mp hx).2 with h1|h1 <;>
    rcases (Finset.mem_filter.mp hy).2 with h2|h2 <;> have := unique _ _ h1 h2 <;> omega

/-- Each exceptional pair owns a distinct point of the test set. -/
theorem exceptional_pair_count {n : ℕ} [NeZero n] (h d r : ℕ) (hd : d ≤ h)
    (D : Finset (ZMod n)) :
    (Finset.univ.filter (fun i : Fin r => ((pairRuns h d r i) ∩ D).Nonempty)).card ≤ D.card := by
  classical
  let good (i : Fin r) := (pairRuns (n := n) h d r i ∩ D).Nonempty
  let hit (i : Fin r) := if hi : good i then hi.choose else 0
  have valid (i : Fin r) (hi : good i) : hit i ∈ pairRuns h d r i ∩ D := by
    simp [hit, hi, hi.choose_spec]
  apply Finset.card_le_card_of_injOn hit
  · intro i hi
    exact (Finset.mem_inter.mp (valid i (Finset.mem_filter.mp hi).2)).2
  · intro i hi j hj eq
    by_contra ne
    have hx := (Finset.mem_inter.mp (valid i (Finset.mem_filter.mp hi).2)).1
    have hy := (Finset.mem_inter.mp (valid j (Finset.mem_filter.mp hj).2)).1
    exact Finset.disjoint_left.mp (runs_disjoint h d r hd ne) hx (eq ▸ hy)

/-- The cut run has a representative inside the cycle even at the final cut.
At 2r-1 the following gap may exceed h. -/
theorem last_run_fits (n h d r : ℕ) (hd : d ≤ h) (hr : 2*r*h ≤ n)
    (i : Fin (2*r)) : i.val*h+d ≤ n := by
  have hb := Nat.mul_le_mul_right h (show i.val+1 ≤ 2*r from i.isLt)
  rw [Nat.add_mul,one_mul] at hb
  omega

end Graham
