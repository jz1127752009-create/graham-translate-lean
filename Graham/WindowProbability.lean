import Graham.PrescribedPath
import Graham.WordLaw

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {X : Finset ℤ} {d : ℕ}

/-- The uniform legal extension kernel with a condition on the emitted column. -/
def testedStep (P : V → Prop) (tail : Memory X d V → ℝ) (s : Memory X d V) : ℝ :=
  (∑ c : choices s, if P c.val then tail (appendChoice s c) else 0) / (choices s).card

theorem testedStep_emission (P : V → Prop) (tail : Memory X d V → ℝ) (s : Memory X d V) :
    testedStep P tail s = ∑ v, ∑ j, if P v then legalEmission s v j * tail j else 0 := by
  let value (v : V) (j : Memory X d V) := if P v then tail j else 0
  have term (v : V) (j : Memory X d V) : (if P v then legalEmission s v j * tail j else 0) =
      (∑ c : choices s, if c.val = v ∧ appendChoice s c = j then value v j else 0) / (choices s).card := by
    by_cases h : P v
    · simp only [value,h,if_true,legalEmission,div_mul_eq_mul_div,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    · simp [h,value]
  simp_rw [term,← Finset.sum_div]
  unfold testedStep
  congr 1
  conv_rhs => enter [2,v]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have inner (v : V) : (∑ j : Memory X d V, if c.val = v ∧ appendChoice s c = j then value v j else 0) =
      if c.val = v then value v (appendChoice s c) else 0 := by
    by_cases hv : c.val = v <;> simp [hv]
  simp_rw [inner]
  simp [value]

private theorem testedStep_nonneg (P : V → Prop) (tail : Memory X d V → ℝ) (h : ∀ s, 0 ≤ tail s)
    (s : Memory X d V) : 0 ≤ testedStep P tail s := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun c _ => by split_ifs <;> first | exact h _ | exact le_rfl)

/-- Iterate the tested kernel in site order. The terminal payoff accounts
for any tests still to be performed after this block. -/
def testedBlock (P : ℕ → V → Prop) (tail : Memory X d V → ℝ) (i : ℕ) :
    ℕ → Memory X d V → ℝ
  | 0 => tail
  | n+1 => testedStep (P (i+1)) (testedBlock P tail (i+1) n)

private theorem testedBlock_nonneg (P : ℕ → V → Prop) (tail : Memory X d V → ℝ)
    (ht : ∀ s, 0 ≤ tail s) (i n : ℕ) (s : Memory X d V) : 0 ≤ testedBlock P tail i n s := by
  induction n generalizing i s with
  | zero => exact ht _
  | succ n ih => exact testedStep_nonneg _ _ (ih _) s

private theorem free_steps_floor (hc : 2^X.card ≤ Fintype.card V)
    (tail : Memory X d V → ℝ) (C : ℝ) (ht : ∀ s, C ≤ tail s) (i n : ℕ) (s : Memory X d V) :
    C ≤ testedBlock (fun _ _ => True) tail i n s := by
  induction n generalizing i s with
  | zero => exact ht _
  | succ n ih =>
    have hp : (0 : ℝ) < (choices s).card := by exact_mod_cast Finset.card_pos.mpr (choices_nonempty s hc)
    apply (le_div_iff₀ hp).mpr
    have h := Finset.sum_le_sum (s := Finset.univ (α := choices s))
      (f := fun _ => C) (g := fun c => testedBlock (fun _ _ => True) tail (i+1) n (appendChoice s c))
      (fun c _ => ih _ _)
    simpa [mul_comm] using h

private theorem append_at (s : Memory X d V) (c : choices s) (u : Fin d) :
    (appendChoice s c).val u = if h : u.val+1 < d then s.val ⟨u.val+1,h⟩ else c.val := by
  change Function.update (readMemory s.val) (d:ℤ) c.val ((u.val:ℤ)+1) = _
  split_ifs with h
  · have lt : (u.val:ℤ)+1 < d := by omega
    simp [Function.update_of_ne lt.ne,readMemory,lt,show (0:ℤ) ≤ (u.val:ℤ)+1 by omega]
  · have eq : (u.val:ℤ)+1 = d := by omega
    rw [eq,Function.update_self]

/-- A whole prescribed block succeeds from *each* legal memory, including
a memory of zero stationary probability. The terminal payoff can depend on
the exit memory, subject only to its uniform lower bound. -/
theorem bit_block_floor (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f : Column (A.card+1) →+ ZMod 2) (hf : f ≠ 0) (b : ℕ → ZMod 2) (m : ℕ)
    (rule : ∀ j, 1 ≤ j → j ≤ m → b j = 0 → d < j ∧ b (j-d) = 1)
    (tail : Memory (insert (d:ℤ) A) d (Column (A.card+1)) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (ht : ∀ s, C ≤ tail s) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    (((2:ℝ)^(A.card+1))⁻¹)^m*C ≤ testedBlock (fun j v => f v = b j) tail 0 m s := by
  let X := insert (d:ℤ) A
  let V := Column (A.card+1)
  let q : ℝ := 2^(A.card+1)
  have hd : 0 < d := by have := hA 0 h₀; omega
  have neq : (d:ℤ) ∉ A := fun h => (lt_irrefl _) (hA _ h)
  have hc : Fintype.card V = 2^X.card := by simp [V,Column,X,neq,ZMod.card]
  let matchBits (i : ℕ) (s : Memory X d V) :=
    ∀ u : Fin d, d ≤ i+u.val → f (s.val u) = b (i+u.val+1-d)
  have extend (i : ℕ) (s : Memory X d V) (hi : i < m) (hs : matchBits i s) :
      ∃ c : choices s, f c.val = b (i+1) ∧ matchBits (i+1) (appendChoice s c) := by
    have eq : (Finset.Icc ((d:ℤ)-d) d).erase (d:ℤ) = Finset.Ico 0 (d:ℤ) := by
      ext j; simp only [Finset.mem_erase,Finset.mem_Icc,Finset.mem_Ico]; omega
    have old : legalOn X ((Finset.Icc ((d:ℤ)-d) d).erase (d:ℤ)) (readMemory s.val) := by
      rw [eq]; exact s.property
    obtain ⟨v,hv,bit⟩ : ∃ v ∈ choices s, f v = b (i+1) := by
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (b (i+1)) with hz|ho
      · obtain ⟨hi',hold⟩ := rule (i+1) (by omega) (by omega) hz
        apply legal_either_bit A d d d (readMemory s.val) f ⟨0,h₀⟩ hA _ old
        refine ⟨0,h₀,?_⟩
        have h := hs ⟨0,hd⟩ (by dsimp; omega)
        simpa [readMemory,hd] using h.trans (by simpa using hold)
      · rw [ho]
        exact legal_one_bit X d d (readMemory s.val) f hf ⟨d,Finset.mem_insert_self _ _⟩ hc.ge old
    let c : choices s := ⟨v,hv⟩
    refine ⟨c,bit,?_⟩
    intro u hu
    rw [append_at]
    split_ifs with h
    · exact (hs ⟨u.val+1,h⟩ (by dsimp; omega)).trans (by congr 1; dsimp; omega)
    · have eq' : i+1+u.val+1-d=i+1 := by omega
      simpa only [eq'] using bit
  have inductionStep (n i : ℕ) (hi : i+n ≤ m) (s : Memory X d V) (hs : matchBits i s) :
      q⁻¹^n*C ≤ testedBlock (fun j v => f v = b j) tail i n s := by
    induction n generalizing i s with
    | zero => simpa [testedBlock] using ht s
    | succ n ih =>
      obtain ⟨c,bit,hn⟩ := extend i s (by omega) hs
      let tail' := testedBlock (fun j v => f v = b j) tail (i+1) n
      have nonneg (j : Memory X d V) : 0 ≤ tail' j :=
        testedBlock_nonneg _ _ (fun t => hC.trans (ht t)) _ _ _
      have sum := Finset.single_le_sum (s := Finset.univ)
        (f := fun u : choices s => if f u.val = b (i+1) then tail' (appendChoice s u) else 0)
        (fun u _ => by dsimp only; split_ifs <;> first | exact nonneg _ | exact le_rfl)
        (Finset.mem_univ c)
      dsimp only at sum
      rw [if_pos bit] at sum
      have card : (0:ℝ) < (choices s).card := by exact_mod_cast Finset.card_pos.mpr ⟨c.val,c.property⟩
      have cap : ((choices s).card:ℝ) ≤ q := by
        dsimp [q]
        exact_mod_cast (show (choices s).card ≤ 2^(A.card+1) by
          simpa [V,Column,ZMod.card] using Finset.card_le_univ (choices s))
      have hq : 0 < q := by dsimp [q]; positivity
      apply (le_div_iff₀ card).mpr
      calc
        q⁻¹^(n+1)*C*(((choices s).card):ℝ) ≤ q⁻¹^(n+1)*C*q :=
          mul_le_mul_of_nonneg_left cap (mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.le) _) hC)
        _ = q⁻¹^n*C := by rw [pow_succ]; field_simp; ring
        _ ≤ tail' (appendChoice s c) := ih (i+1) (by omega) _ hn
        _ ≤ _ := sum
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro u _
          by_cases h : f u.val = b (i+1) <;> simp [tail',h]
  apply inductionStep m 0 (by omega) s
  intro u hu
  omega

/-- The two prescriptions used in (13) and (14) have joint probability at
least q^(-2m) from every entrance, with any number of unrestricted steps
between them. No independence of windows is required. -/
theorem two_window_success (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f g : Column (A.card+1) →+ ZMod 2) (hf : f ≠ 0) (hg : g ≠ 0)
    (e₁ e₂ : ZMod 2) (gap : ℕ) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    let m := 5*d+1
    let run (l : Column (A.card+1) →+ ZMod 2) (e : ZMod 2) (tail : Memory (insert (d:ℤ) A) d (Column (A.card+1)) → ℝ) :=
      testedBlock (fun j v => l v = windowBit d e j) tail 0 m
    (((2:ℝ)^(A.card+1))⁻¹)^(2*m) ≤
      run f e₁ (testedBlock (fun _ _ => True) (run g e₂ (fun _ => 1)) 0 gap) s := by
  let m := 5*d+1
  let c : ℝ := ((2:ℝ)^(A.card+1))⁻¹
  let run (l : Column (A.card+1) →+ ZMod 2) (e : ZMod 2) (tail : Memory (insert (d:ℤ) A) d (Column (A.card+1)) → ℝ) :=
    testedBlock (fun j v => l v = windowBit d e j) tail 0 m
  have hd : 0 < d := by have := hA 0 h₀; omega
  have neq : (d:ℤ) ∉ A := fun h => (lt_irrefl _) (hA _ h)
  have hc : 2^(insert (d:ℤ) A).card ≤ Fintype.card (Column (A.card+1)) := by simp [Column,neq,ZMod.card]
  have right (t) : c^m ≤ run g e₂ (fun _ => 1) t := by
    simpa [c,run,m] using bit_block_floor A d h₀ hA g hg _ m
      (fun j hj hmax => zero_has_earlier_one hd hj hmax e₂) (fun _ => 1) 1 zero_le_one (fun _ => le_rfl) t
  have gapBound := free_steps_floor hc _ _ right 0 gap
  change c^(2*m) ≤ run f e₁ _ s
  rw [two_mul,pow_add]
  exact bit_block_floor A d h₀ hA f hf _ m (fun j hj hmax => zero_has_earlier_one hd hj hmax e₁)
    _ (c^m) (by dsimp [c]; positivity) gapBound s

end
end Graham
