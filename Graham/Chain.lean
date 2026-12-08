import Graham.Greedy
import Mathlib.Algebra.BigOperators.Field

namespace Graham

open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Extend a memory word by zeros solely to evaluate formulas in integer coordinates. -/
def readMemory {d : ℕ} (s : Fin d → V) (i : ℤ) : V :=
  if h : 0 ≤ i ∧ i < d then s ⟨i.toNat, by omega⟩ else 0

def Memory (A : Finset ℤ) (d : ℕ) (V : Type*) [AddCommGroup V] :=
  {s : Fin d → V // legalOn A (Finset.Ico 0 (d:ℤ)) (readMemory s)}

noncomputable instance {A : Finset ℤ} {d : ℕ} : Fintype (Memory A d V) :=
  Fintype.ofFinite {s : Fin d → V // legalOn A (Finset.Ico 0 (d:ℤ)) (readMemory s)}

theorem memory_nonempty (A : Finset ℤ) (d : ℕ) (hcard : 2^A.card ≤ Fintype.card V) :
    Nonempty (Memory A d V) := by
  obtain ⟨w, hw⟩ := ordinary_legal_word (V := V) A hcard 0 d
  simp only [zero_add] at hw
  let s (i : Fin d) := w i.val
  refine ⟨⟨s, (legalOn_congr _ _ w _ ?_).mp hw⟩⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  simp [readMemory, h₁, h₂, s, Int.toNat_of_nonneg h₁]

def choices {A : Finset ℤ} {d : ℕ} (s : Memory A d V) : Finset V :=
  legalExtensions A (d:ℤ) d (readMemory s.val)

theorem choices_nonempty {A : Finset ℤ} {d : ℕ} (s : Memory A d V)
    (hcard : 2^A.card ≤ Fintype.card V) : (choices s).Nonempty := by
  apply exists_legal_extension _ _ _ _ hcard
  have eq : (Finset.Icc ((d:ℤ)-d) d).erase (d:ℤ) = Finset.Ico 0 (d:ℤ) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [eq]
  exact s.property

/-- A legal word on [0,d] restricts to a legal word on [1,d], shifted by one. -/
theorem legal_next {A : Finset ℤ} {d : ℕ} (w : ℤ → V)
    (h : legalOn A (Finset.Icc 0 (d:ℤ)) w) :
    legalOn A (Finset.Ico 0 (d:ℤ)) (fun i => w (i+1)) := by
  intro s U hU hn z
  apply h (s+1) (U.image (fun i => i+1)) ?_ (hn.image _)
  · rw [Finset.sum_image]
    · exact z
    · intro i _ j _ eq; omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp (hU hj)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨hb,hc⟩ := Finset.mem_Ico.mp h₂
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

def appendChoice {A : Finset ℤ} {d : ℕ} (s : Memory A d V) (c : choices s) :
    Memory A d V := by
  let w := Function.update (readMemory s.val) (d:ℤ) c.val
  have hl : legalOn A (Finset.Icc 0 (d:ℤ)) w := by
    simpa [w] using (mem_legalExtensions A (d:ℤ) d (readMemory s.val) c.val).mp c.property
  let word (i : Fin d) := w ((i.val:ℤ)+1)
  refine ⟨word, (legalOn_congr _ _ _ _ ?_).mp (legal_next w hl)⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  simp [word, readMemory, h₁, h₂, Int.toNat_of_nonneg h₁]

/-- Uniform law on the legal new columns, pushed forward to the next memory. -/
def legalTransition {A : Finset ℤ} {d : ℕ} (s s' : Memory A d V) : ℝ :=
  (∑ c : choices s, if appendChoice s c = s' then 1 else 0) / (choices s).card

theorem legalTransition_nonneg {A : Finset ℤ} {d : ℕ} (s s' : Memory A d V) :
    0 ≤ legalTransition s s' := by
  unfold legalTransition
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem legalTransition_total {A : Finset ℤ} {d : ℕ} (s : Memory A d V)
    (hcard : 2^A.card ≤ Fintype.card V) : ∑ s', legalTransition s s' = 1 := by
  have hc : ((choices s).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (choices_nonempty s hcard)
  unfold legalTransition
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hc]

end
end Graham
