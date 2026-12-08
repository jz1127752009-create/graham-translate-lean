import Graham.WindowFibers
import Mathlib.LinearAlgebra.Pi

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

private theorem two_projections (k : ℕ) (hk : 2 ≤ k) :
    ∃ f g : Column k →ₗ[ZMod 2] ZMod 2, f ≠ 0 ∧ g ≠ 0 ∧ f ≠ g := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let proj (l : Fin k) : Column k →ₗ[ZMod 2] ZMod 2 := LinearMap.proj l
  have nz (l : Fin k) : proj l ≠ 0 := by
    intro h
    have eq := DFunLike.congr_fun h (fun _ : Fin k => (1:ZMod 2))
    exact one_ne_zero eq
  refine ⟨proj i,proj j,nz _,nz _,?_⟩
  intro h
  let witness (l : Fin k) : ZMod 2 := if l = i then 1 else 0
  have eq : witness i = witness j := DFunLike.congr_fun h witness
  have ne : j ≠ i := by intro hij; have := congrArg Fin.val hij; simp [j,i] at this
  simp [witness,ne] at eq

/-- Equation (13) on a finite interval containing two marked sites.
The bound holds conditionally at *every* entrance memory and the law on
the right is the actual uniform-legal-extension word law. -/
theorem wide_marks_zero (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (U : Finset ℤ) (t : ℤ) (gap : ℕ)
    (hleft : t+3*(d:ℤ) ∈ U) (hright : t+(5*d+1+gap:ℕ)+3*(d:ℤ) ∈ U)
    (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    let m := 5*d+1
    let n := m+gap+m
    let q : ℝ := 2^(A.card+1)
    q⁻¹^(2*m)/q ≤ ∑ x : Fin n → Column (A.card+1),
      if (∑ i ∈ U, extendWord s t x i) = 0 then pathMass legalEmission (List.ofFn x) s else 0 := by
  intro m n q
  let V := Column (A.card+1)
  have hd : 0 < d := by have := hA 0 h₀; omega
  have hk : 2 ≤ A.card+1 := by have := Finset.card_pos.mpr (show A.Nonempty from ⟨0,h₀⟩); omega
  obtain ⟨f,g,hf,hg,hfg⟩ := two_projections (A.card+1) hk
  have nonzero (l : V →ₗ[ZMod 2] ZMod 2) (h : l ≠ 0) : l.toAddMonoidHom ≠ 0 := by
    intro he; apply h; apply LinearMap.ext; intro v; exact DFunLike.congr_fun he v
  let a := t-1
  let b := t+(m+gap:ℕ)-1
  have hm₁ : a+3*(d:ℤ)+1 ∈ U := by convert hleft using 1 <;> dsimp [a] <;> omega
  have hm₂ : b+3*(d:ℤ)+1 ∈ U := by convert hright using 1 <;> dsimp [b,m] <;> omega
  obtain ⟨B,e₁,_,_,btested,bform,bbit⟩ := marked_window_at (V := V) d hd a U hm₁ f
  obtain ⟨C,e₂,_,_,ctested,cform,cbit⟩ := marked_window_at (V := V) d hd b U hm₂ g
  have endsB (j : ℤ) (hj : j ∈ B.tested) : t ≤ j ∧ j < t+m := by
    rw [btested] at hj; obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    dsimp [a,m] at *; constructor <;> omega
  have endsC (j : ℤ) (hj : j ∈ C.tested) : t+(m+gap:ℕ) ≤ j ∧ j < t+n := by
    rw [ctested] at hj; obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    dsimp [b,n,m] at *; constructor <;> omega
  have dis : Disjoint B.tested C.tested := Finset.disjoint_left.mpr (fun j hj hk => by
    have hl := (endsB j hj).2; have hr := (endsC j hk).1; omega)
  have insB : B.tested ⊆ Finset.Ico t (t+n) := by
    intro j hj; have h := endsB j hj; apply Finset.mem_Ico.mpr; dsimp [n]; omega
  have insC : C.tested ⊆ Finset.Ico t (t+n) := by
    intro j hj; have h := endsC j hj; apply Finset.mem_Ico.mpr; omega
  let P (j : ℕ) (v : V) := if j ≤ m then f v = windowBit d e₁ j else
    if j ≤ m+gap then True else g v = windowBit d e₂ (j-(m+gap))
  have pass (x : Fin n → V) (hx : passesSites P 0 x) :
      B.matches (extendWord s t x) ∧ C.matches (extendWord s t x) := by
    have atSite (j : ℤ) (hj : t ≤ j ∧ j < t+n) : P ((j-t).toNat+1) (extendWord s t x j) := by
      let i : Fin n := ⟨(j-t).toNat,by omega⟩
      have eq : t+(i.val:ℤ)=j := by dsimp [i]; omega
      have col := extendWord_now s t x i
      rw [eq] at col
      rw [col]
      simpa only [Nat.zero_add] using hx i
    constructor <;> intro j hj
    · have range := endsB j hj
      have hit := atSite j (Finset.mem_Ico.mp (insB hj))
      have cond : (j-t).toNat+1 ≤ m := by omega
      rw [bform,bbit]
      simpa only [P,if_pos cond,show (j-a).toNat=(j-t).toNat+1 by dsimp [a]; omega] using hit
    · have range := endsC j hj
      have hit := atSite j (Finset.mem_Ico.mp (insC hj))
      have cond : ¬(j-t).toNat+1 ≤ m := by omega
      have cond' : ¬(j-t).toNat+1 ≤ m+gap := by omega
      rw [cform,cbit]
      simpa only [P,if_neg cond,if_neg cond',show (j-b).toNat=(j-t).toNat+1-(m+gap) by dsimp [b]; omega] using hit
  have mass : q⁻¹^(2*m) ≤ testedBlock P (fun _ => 1) 0 n s := by
    rw [testedBlock_product_sum P 0 n t s]
    exact two_window_product_mass A d h₀ hA _ _ (nonzero f hf) (nonzero g hg) e₁ e₂ gap t s
  have hv : (Fintype.card V:ℝ) = q := by simp [V,Column,q,ZMod.card]
  rw [← hv] at mass ⊢
  exact zero_mass_from_pair s t B C dis insB insC (by simpa [bform,cform] using hfg)
    (by simpa [cform] using hg) P pass _ mass

/-- The two endpoints of every sufficiently wide set give legal placements
for the pair of windows. Integrating the pointwise result against any
entrance distribution includes the manuscript's stationary choice. -/
theorem wide_set_zero (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (U : Finset ℤ) (hU : U.Nonempty) (wide : (5*(d:ℤ)+1) ≤ U.max' hU - U.min' hU)
    (π : Memory (insert (d:ℤ) A) d (Column (A.card+1)) → ℝ) (pos : ∀ s, 0 ≤ π s) (total : ∑ s, π s = 1) :
    let m := 5*d+1
    let t := U.min' hU - 3*(d:ℤ)
    let gap := (U.max' hU-U.min' hU).toNat-m
    let q : ℝ := 2^(A.card+1)
    q⁻¹^(2*m)/q ≤ ∑ s, π s * ∑ x : Fin (m+gap+m) → Column (A.card+1),
      if (∑ i ∈ U, extendWord s t x i) = 0 then pathMass legalEmission (List.ofFn x) s else 0 := by
  intro m t gap q
  have e₁ : t+3*(d:ℤ)=U.min' hU := by dsimp [t]; omega
  have e₂ : t+(m+gap:ℕ)+3*(d:ℤ)=U.max' hU := by dsimp [t,gap,m]; omega
  calc
    _ = ∑ s, π s * (q⁻¹^(2*m)/q) := by rw [← Finset.sum_mul,total,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
      (wide_marks_zero A d h₀ hA U t gap (e₁ ▸ U.min'_mem hU) (e₂ ▸ U.max'_mem hU) s) (pos s))

end
end Graham
