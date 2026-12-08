import Graham.Partitions
import Graham.LegalSupport
import Graham.CutGeometry

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {J : Type*} [Fintype J] {n : ℕ} [NeZero n]
variable {Ω : J → Type*} [∀ j, Fintype (Ω j)]
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]

/-- Representatives of the forced prefixes, including a prefix in a lifted
part which wraps past residue zero. -/
def prefixSites (lo : J → ℤ) (d : ℤ) : Finset (ZMod n) :=
  Finset.univ.biUnion (fun j => (Finset.Ico (lo j) (lo j+d)).image (fun x : ℤ => (x : ZMod n)))

def freeRowSites (lo hi : J → ℤ) (d : ℤ) (cols : ∀ j, Ω j → ℤ → V)
    (row : ∀ j, Ω j → V →+ ZMod 2) (j : J) (a : Ω j) : Finset (ZMod n) :=
  ((Finset.Ico (lo j+d) (hi j)).filter (fun i => row j a (cols j a i) = 1)).image
    (fun x : ℤ => (x : ZMod n))

/-- Lemma 13 for cuts on the cycle, expressed using integer lifts of their
parts. The covering assumption concerns only the endpoints. The local law on
(matrix, nonzero row) may be any normalized law supported on legal samples. -/
theorem cut_law_blocking (A : Finset ℤ) (d : ℤ) (hd : 0 ≤ d) (h₀ : 0 ∈ A) (hdA : d ∈ A)
    (hspan : ∀ a ∈ A, 0 ≤ a ∧ a ≤ d) (hsize : Fintype.card V = 2^A.card)
    (lo hi : J → ℤ)
    (cover : ∀ y : ZMod n, ∃ j, ∃ z ∈ Finset.Ico (lo j) (hi j), (z : ZMod n) = y)
    (cols : ∀ j, Ω j → ℤ → V) (row : ∀ j, Ω j → V →+ ZMod 2)
    (w : ∀ j, Ω j → ℝ) (hw : ∀ j a, 0 ≤ w j a) (total : ∀ j, ∑ a, w j a = 1)
    (legal : ∀ j a, w j a ≠ 0 → legalOn A (Finset.Ico (lo j+d) (hi j)) (cols j a))
    (nz : ∀ j a, w j a ≠ 0 → row j a ≠ 0) :
    let W := partitionMass w (prefixSites (n := n) lo d) (freeRowSites lo hi d cols row)
    (∀ D, 0 ≤ W D) ∧ (∑ D, W D = 1) ∧
      ∀ D, ¬ Blocking (orbit (A.image (fun x : ℤ => (x : ZMod n)))) D → W D = 0 := by
  refine ⟨partitionMass_nonneg _ _ _ hw,partitionMass_total _ _ _ total,?_⟩
  intro D miss
  apply partitionMass_supported _ _ _ _ _ miss
  intro L hL
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨j,z,hz,hres⟩ := cover (t+(d:ZMod n))
  let b := z-d
  have hb : (b:ZMod n) = t := by dsimp [b]; rw [Int.cast_sub,hres]; abel
  have inL (a : ℤ) (ha : a ∈ A) :
      ((b+a:ℤ):ZMod n) ∈ (A.image (fun x : ℤ => (x : ZMod n))).image (fun x => x+t) := by
    rw [Int.cast_add,hb,add_comm]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩
  have hp : lo j ≤ b+d ∧ b+d < hi j := by simpa [b] using Finset.mem_Ico.mp hz
  rcases translate_at_cut hd hp A h₀ hdA hspan with ⟨a,ha,h₁,h₂⟩ | full
  · left
    refine ⟨_,inL a ha,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    exact Finset.mem_image.mpr ⟨b+a,Finset.mem_Ico.mpr ⟨h₁,h₂⟩,rfl⟩
  · right
    refine ⟨j,?_⟩
    intro a ha
    have ins : A.image (fun i => i+b) ⊆ Finset.Ico (lo j+d) (hi j) := by
      intro i h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      simpa [add_comm] using Finset.mem_Ico.mpr (full x hx)
    obtain ⟨i,hiA,hit⟩ := legal_rows_hit A _ b _ (legal j a ha) ins hsize (row j a) (nz j a ha)
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hiA
    refine ⟨(i:ZMod n),?_,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨ins hiA,hit⟩,rfl⟩⟩
    simpa [← he,add_comm x b] using inL x hx

/-- The two actual cuts a,b give the lifts [a,b) and [b,a+n). -/
theorem pair_lifts_cover (a b : ℤ) (y : ZMod n) :
    let z := a + ((y-(a:ZMod n)).val:ℤ)
    ((z:ZMod n) = y) ∧ (z ∈ Finset.Ico a b ∨ z ∈ Finset.Ico b (a+n)) := by
  dsimp only
  constructor
  · push_cast
    simp
  · have h := (y-(a:ZMod n)).val_lt
    simp only [Finset.mem_Ico]
    omega

/-- The all-cut partition has the longer last interval when 2rh < n. -/
theorem all_lifts_cover (h r : ℕ) (hh : 0 < h) (hr : 0 < r) (y : ZMod n) :
    ∃ j : Fin (2*r), ∃ z ∈ Finset.Ico ((j.val*h:ℕ):ℤ)
        (if j.val+1 < 2*r then (((j.val+1)*h:ℕ):ℤ) else (n:ℤ)), (z:ZMod n) = y := by
  let u := min (y.val/h) (2*r-1)
  have hj : u < 2*r := by dsimp [u]; omega
  have hleft : u*h ≤ y.val := (Nat.le_div_iff_mul_le hh).mp (min_le_left _ _)
  refine ⟨⟨u,hj⟩,(y.val:ℤ),Finset.mem_Ico.mpr ⟨by exact_mod_cast hleft,?_⟩,by simp⟩
  change (y.val:ℤ) < if u+1 < 2*r then (((u+1)*h:ℕ):ℤ) else (n:ℤ)
  split_ifs with small
  · have eq : u = y.val/h := by dsimp [u] at *; omega
    have hupper : y.val < (u+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (by omega)
    exact_mod_cast hupper
  · exact_mod_cast y.val_lt

end
end Graham
