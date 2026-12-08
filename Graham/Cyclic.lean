import Graham.Fourier
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

namespace Graham

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def IntersectingOver (B F : Finset (Finset V)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → ∃ L ∈ B, L ⊆ X ∧ L ⊆ Y

def Blocking (B : Finset (Finset V)) (D : Finset V) : Prop :=
  ∀ L ∈ B, ∃ i ∈ L, i ∈ D

/-- The mass function here equals 2^(-n) times the weight in equation (4). -/
structure Certificate (B : Finset (Finset V)) (p : ℝ) where
  mass : Finset V → ℝ
  supported : ∀ D, ¬ Blocking B D → mass D = 0
  total : ∑ D, mass D = 1 - p
  spectralFloor : ∀ T, -p ≤ fourier mass T

theorem upper_of_certificate {F B : Finset (Finset V)} {p : ℝ}
    (hp : 0 ≤ p) (hne : B.Nonempty) (hf : IntersectingOver B F)
    (cert : Certificate B p) :
    (F.card : ℝ) ≤ (2 : ℝ)^Fintype.card V * p := by
  classical
  let m := fun D : Finset V => cert.mass D + if D = ∅ then p else 0
  have h0 : cert.mass ∅ = 0 := by
    apply cert.supported
    intro h
    obtain ⟨L,hL⟩ := hne
    obtain ⟨i,_,hi⟩ := h L hL
    simpa using hi
  apply card_le_of_spectrum F m p hp
  · simp [m, Finset.sum_add_distrib, cert.total]
  · intro T
    have he : fourier m T = fourier cert.mass T + p := by
      simp [fourier, m, add_mul, Finset.sum_add_distrib, ite_mul, walsh_empty_right]
    rw [he]
    linarith [cert.spectralFloor T]
  · intro X hX Y hY
    by_cases he : X = Y
    · subst Y
      simp [m, delta, h0]
    · obtain ⟨L,hL,hLX,hLY⟩ := hf X hX Y hY he
      have hd : delta X Y ≠ ∅ := by
        intro hd
        apply he
        ext i
        have hnot : i ∉ delta X Y := by simp [hd]
        simp [delta] at hnot
        tauto
      have hmiss : ¬ Blocking B (delta X Y) := by
        intro h
        obtain ⟨i,hi,hD⟩ := h L hL
        simpa [delta, hLX hi, hLY hi] using hD
      simp [m, cert.supported _ hmiss, hd, he]

def kernelFamily (L : Finset V) : Finset (Finset V) :=
  Lᶜ.powerset.image (fun S => L ∪ S)

theorem kernel_iff (L S : Finset V) : S ∈ kernelFamily L ↔ L ⊆ S := by
  classical
  constructor
  · intro h
    obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.subset_union_left
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨S \ L, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      simpa using (Finset.mem_sdiff.mp hi).2
    · ext i
      by_cases hi : i ∈ L
      · simp [hi, h hi]
      · simp [hi]

theorem kernel_card (L : Finset V) :
    (kernelFamily L).card = 2^(Fintype.card V - L.card) := by
  classical
  unfold kernelFamily
  rw [Finset.card_image_iff.mpr]
  · simp [Finset.card_compl]
  · intro S hS T hT eq
    change L ∪ S = L ∪ T at eq
    have hs : S ⊆ Lᶜ := Finset.mem_powerset.mp hS
    have ht : T ⊆ Lᶜ := Finset.mem_powerset.mp hT
    ext i
    by_cases hi : i ∈ L
    · have hnS : i ∉ S := fun h => (Finset.mem_compl.mp (hs h)) hi
      have hnT : i ∉ T := fun h => (Finset.mem_compl.mp (ht h)) hi
      simp [hnS, hnT]
    · have hu : i ∈ L ∪ S ↔ i ∈ L ∪ T := by rw [eq]
      simpa [hi] using hu

theorem kernel_intersecting {L : Finset V} {B : Finset (Finset V)}
    (hL : L ∈ B) : IntersectingOver B (kernelFamily L) := by
  intro X hX Y hY _
  exact ⟨L, hL, (kernel_iff _ _).mp hX, (kernel_iff _ _).mp hY⟩

def ExactMaximum (B : Finset (Finset V)) (N : ℕ) : Prop :=
  (∀ F, IntersectingOver B F → F.card ≤ N) ∧
    ∃ F, IntersectingOver B F ∧ F.card = N

theorem exactMaximum_of_certificate {B : Finset (Finset V)} {L : Finset V}
    (hL : L ∈ B) (cert : Certificate B ((2 : ℝ)^L.card)⁻¹) :
    ExactMaximum B (2^(Fintype.card V - L.card)) := by
  constructor
  · intro F hF
    have h := upper_of_certificate (by positivity) ⟨L, hL⟩ hF cert
    have hk : L.card ≤ Fintype.card V := Finset.card_le_univ _
    have hs : Fintype.card V = (Fintype.card V - L.card) + L.card := by omega
    have hpow : (2 : ℝ)^Fintype.card V =
        (2 : ℝ)^(Fintype.card V - L.card) * 2^L.card := by
      conv_lhs => rw [hs, pow_add]
    rw [hpow] at h
    have hn : (2 : ℝ)^L.card ≠ 0 := by positivity
    have hc : (F.card : ℝ) ≤ (2 : ℝ)^(Fintype.card V - L.card) := by
      simpa [mul_assoc, hn] using h
    exact_mod_cast hc
  · exact ⟨kernelFamily L, kernel_intersecting hL, kernel_card L⟩

section Cycle

variable {n : ℕ} [NeZero n]

def orbit (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  Finset.univ.image (fun t : ZMod n => A.image (fun x => x+t))

theorem self_mem_orbit (A : Finset (ZMod n)) : A ∈ orbit A := by
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_univ _, by simp⟩

theorem cyclicMaximum_of_certificate (A : Finset (ZMod n))
    (c : Certificate (orbit A) ((2 : ℝ)^A.card)⁻¹) :
    ExactMaximum (orbit A) (2^(n-A.card)) := by
  simpa using exactMaximum_of_certificate (self_mem_orbit A) c

end Cycle

/-- Literal integer-pattern target. A proposition declaration records the goal;
the certificate-existence assertion for the cut construction is still open here. -/
def ArticleTheoremTwo : Prop :=
  ∀ (A : Finset ℤ) (hA : A.Nonempty), 2 ≤ A.card →
    ∀ (n : ℕ) [NeZero n],
      2^(32 * A.card * (A.max' hA - A.min' hA).toNat) ≤ n →
      ExactMaximum (orbit (A.image (fun a : ℤ => (a : ZMod n)))) (2^(n - A.card))

end Graham
