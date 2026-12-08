import Graham.WindowProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

namespace Graham
open scoped BigOperators
noncomputable section
open Classical
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {A : Finset ℤ} {d : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem legal_translate (A J : Finset ℤ) (t : ℤ) (w : ℤ → V) :
    legalOn A (J.image (fun i => t+i)) w ↔ legalOn A J (fun i => w (t+i)) := by
  have forward (J : Finset ℤ) (t : ℤ) (w : ℤ → V)
      (h : legalOn A (J.image (fun i => t+i)) w) : legalOn A J (fun i => w (t+i)) := by
    intro s U hU hne
    have sub : U.image (fun i => t+i) ⊆ A.image (fun i => i+(t+s)) ∩ J.image (fun i => t+i) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hm,hj⟩ := Finset.mem_inter.mp (hU hi)
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,by omega⟩,Finset.mem_image_of_mem _ hj⟩
    have nozero := h (t+s) _ sub (hne.image _)
    rwa [Finset.sum_image (fun a _ b _ he => by omega)] at nozero
  refine ⟨forward J t w,?_⟩
  intro h
  have h' := forward (J.image (fun i => t+i)) (-t) (fun i => w (t+i))
  simpa [Finset.image_image,Function.comp_def] using h' (by simpa [Finset.image_image] using h)

private theorem memory_choices_at (s : Memory A d V) (t : ℤ) (w : ℤ → V)
    (hist : ∀ i : Fin d, s.val i = w (t-d+i.val)) :
    choices s = legalExtensions A d t w := by
  let off := t-d
  have dom : (Finset.Icc ((d:ℤ)-d) d).image (fun i => off+i) = Finset.Icc (t-d) t := by
    ext i; constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by dsimp [off]; omega,by dsimp [off]; omega⟩
    · intro hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_image.mpr ⟨i-off,Finset.mem_Icc.mpr ⟨by dsimp [off]; omega,by dsimp [off]; omega⟩,by omega⟩
  ext v
  unfold choices
  rw [mem_legalExtensions,mem_legalExtensions,← dom,legal_translate]
  apply legalOn_congr
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  by_cases eq : i = d
  · subst i
    rw [Function.update_self,show off+(d:ℤ)=t by dsimp [off]; omega,Function.update_self]
  · have lt : i < d := by omega
    have zero : 0 ≤ i := by omega
    have heq : off+i ≠ t := by dsimp [off]; omega
    simp only [Function.update_of_ne eq,Function.update_of_ne heq,readMemory,dif_pos (And.intro zero lt)]
    simpa [off,Int.toNat_of_nonneg zero] using hist ⟨i.toNat,by omega⟩

private theorem path_cons_choice (s : Memory A d V) (v : V) (xs : List V) :
    pathMass legalEmission (v::xs) s =
      if h : v ∈ choices s then ((choices s).card : ℝ)⁻¹ *
        pathMass legalEmission xs (appendChoice s ⟨v,h⟩) else 0 := by
  change (∑ j, ((∑ c : choices s, if c.val = v ∧ appendChoice s c = j then 1 else 0) / ((choices s).card:ℝ)) * pathMass legalEmission xs j) = _
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]
  have inner (c : choices s) :
      (∑ j : Memory A d V, ((if c.val = v ∧ appendChoice s c = j then (1:ℝ) else 0) *
        pathMass legalEmission xs j)) =
        if c.val = v then pathMass legalEmission xs (appendChoice s c) else 0 := by
    by_cases h : c.val=v <;> simp [h,ite_mul]
  simp_rw [inner]
  by_cases h : v ∈ choices s
  · let c : choices s := ⟨v,h⟩
    have eq (x : choices s) : x.val = v ↔ x = c := by
      change x.val = c.val ↔ x=c
      exact Subtype.ext_iff.symm
    simp [eq,c,h,div_eq_inv_mul]
  · have ne (x : choices s) : x.val ≠ v := fun he => h (he ▸ x.property)
    simp [ne,h]

/-- The probability of each individual word from its entrance memory is
exactly the product over the actual integer sites. Illegal continuations
have zero weight on both sides. -/
theorem pathMass_step_product (s : Memory A d V) (t : ℤ) (w : ℤ → V)
    (hist : ∀ i : Fin d, s.val i = w (t-d+i.val)) (n : ℕ) :
    pathMass legalEmission (List.ofFn (fun i : Fin n => w (t+i.val))) s =
      ∏ i : Fin n, stepWeight A d (t+i.val) w := by
  induction n generalizing s t with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ,path_cons_choice]
    simp only [Fin.val_zero,Int.natCast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    have choices_eq := memory_choices_at s t w hist
    by_cases h : w t ∈ choices s
    · rw [dif_pos h]
      have h' : w t ∈ legalExtensions A d t w := choices_eq ▸ h
      have hw : stepWeight A d t w = ((choices s).card : ℝ)⁻¹ := by simp [stepWeight,h',choices_eq]
      rw [hw]
      congr 1
      let c : choices s := ⟨w t,h⟩
      have next (i : Fin d) : (appendChoice s c).val i = w (t+1-d+i.val) := by
        change Function.update (readMemory s.val) (d:ℤ) c.val ((i.val:ℤ)+1) = _
        by_cases he : (i.val:ℤ)+1=d
        · rw [he,Function.update_self]
          change w t = w _
          congr 1; omega
        · have hp : 0 ≤ (i.val:ℤ)+1 := by omega
          have hl : (i.val:ℤ)+1 < d := by omega
          rw [Function.update_of_ne he]
          simp only [readMemory,dif_pos (And.intro hp hl)]
          rw [hist,Int.toNat_of_nonneg hp]
          congr 1; omega
      simpa only [add_right_comm t (1:ℤ),add_assoc] using ih (appendChoice s c) (t+1) next
    · have h' : w t ∉ legalExtensions A d t w := choices_eq ▸ h
      simp [h,stepWeight,h']

/-- The joint mass of the initial memory and all subsequent columns, using
the same entrance law and transition product as the manuscript's a_J(M). -/
theorem joint_path_product (π : Memory A d V → ℝ) (s : Memory A d V) (t : ℤ) (w : ℤ → V)
    (hist : ∀ i : Fin d, s.val i = w (t-d+i.val)) (n : ℕ) :
    π s * pathMass legalEmission (List.ofFn (fun i : Fin n => w (t+i.val))) s =
      π s * ∏ i : Fin n, stepWeight A d (t+i.val) w := by
  rw [pathMass_step_product s t w hist]

def passesSites (P : ℕ → V → Prop) (i : ℕ) {n : ℕ} (f : Fin n → V) : Prop :=
  ∀ u, P (i+u.val+1) (f u)

omit [AddCommGroup V] [Fintype V] [DecidableEq V] in
private theorem passesSites_cons (P : ℕ → V → Prop) (i : ℕ) {n : ℕ} (x : V) (f : Fin n → V) :
    passesSites P i (Fin.cons x f) ↔ P (i+1) x ∧ passesSites P (i+1) f := by
  simp only [passesSites,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
  simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The probability computed by testing each new column equals the sum of
complete word masses over the corresponding event, for every entrance. -/
theorem testedBlock_word_sum (P : ℕ → V → Prop) (i n : ℕ) (s : Memory A d V) :
    testedBlock P (fun _ => 1) i n s =
      ∑ f : Fin n → V, if passesSites P i f
        then pathMass legalEmission (List.ofFn f) s else 0 := by
  induction n generalizing i s with
  | zero => simp [passesSites,testedBlock,pathMass]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => V)
    rw [← e.sum_comp (fun f => if passesSites P i f then pathMass legalEmission (List.ofFn f) s else 0),
      Fintype.sum_prod_type,testedBlock,testedStep_emission]
    change _ = ∑ x : V, ∑ f : Fin n → V, if passesSites P i (Fin.cons x f) then pathMass legalEmission (List.ofFn (Fin.cons x f)) s else 0
    simp_rw [passesSites_cons,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P (i+1) x
    · simp only [hx,true_and,if_true,pathMass]
      simp_rw [ih,Finset.mul_sum,mul_ite,mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : passesSites P (i+1) f <;> simp [hf]
    · simp [hx]

/-- Extend a finite continuation by the given entrance memory to the left,
using zero outside the sampled sites. -/
def extendWord (s : Memory A d V) (t : ℤ) {n : ℕ} (f : Fin n → V) (j : ℤ) : V :=
  if h : t ≤ j ∧ j < t+n then f ⟨(j-t).toNat,by omega⟩
  else readMemory s.val (j-(t-d))

omit [Fintype V] [DecidableEq V] in
theorem extendWord_past (s : Memory A d V) (t : ℤ) {n : ℕ} (f : Fin n → V) (i : Fin d) :
    extendWord s t f (t-d+i.val) = s.val i := by
  have h : ¬(t ≤ t-d+(i.val:ℤ) ∧ t-d+(i.val:ℤ) < t+n) := by omega
  simp [extendWord,h,readMemory,show t-d+(i.val:ℤ)-(t-d)=i.val by omega,i.isLt]

omit [Fintype V] [DecidableEq V] in
theorem extendWord_now (s : Memory A d V) (t : ℤ) {n : ℕ} (f : Fin n → V) (i : Fin n) :
    extendWord s t f (t+i.val) = f i := by
  have h : t ≤ t+(i.val:ℤ) ∧ t+(i.val:ℤ) < t+n := by constructor <;> omega
  simp [extendWord,h]

/-- The same event on the same finite sample space, expressed directly by
the integer transition products in a_J(M). -/
theorem testedBlock_product_sum (P : ℕ → V → Prop) (i n : ℕ) (t : ℤ) (s : Memory A d V) :
    testedBlock P (fun _ => 1) i n s =
      ∑ f : Fin n → V, if passesSites P i f
        then ∏ u : Fin n, stepWeight A d (t+u.val) (extendWord s t f) else 0 := by
  rw [testedBlock_word_sum]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs
  · have h := pathMass_step_product s t (extendWord s t f) (fun j => (extendWord_past s t f j).symm) n
    simpa only [extendWord_now] using h
  · rfl

theorem testedBlock_append (P : ℕ → V → Prop) (g : Memory A d V → ℝ) (i n m : ℕ) :
    testedBlock P g i (n+m) = testedBlock P (testedBlock P g (i+n) m) i n := by
  induction n generalizing i with
  | zero => simp [testedBlock]
  | succ n ih =>
    rw [Nat.succ_add]
    change testedStep (P (i+1)) (testedBlock P g (i+1) (n+m)) = testedStep (P (i+1)) (testedBlock P (testedBlock P g (i+(n+1)) m) (i+1) n)
    rw [ih,show i+1+n = i+(n+1) by omega]

theorem testedBlock_reindex (P Q : ℕ → V → Prop) (g : Memory A d V → ℝ) (i j n : ℕ)
    (h : ∀ k, 0 < k → k ≤ n → ∀ v, P (i+k) v ↔ Q (j+k) v) :
    testedBlock P g i n = testedBlock Q g j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have eq := ih (i+1) (j+1) (fun k hk hk' v => by
      simpa only [Nat.add_assoc] using h (1+k) (by omega) (by omega) v)
    rw [testedBlock,testedBlock,eq]
    have p : P (i+1) = Q (j+1) := funext (fun v => propext (h 1 (by omega) (by omega) v))
    rw [p]

/-- The joint probability of both bit windows in the integer path-product
representation, summing all unprescribed columns in the gap. -/
theorem two_window_product_mass (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f g : Column (A.card+1) →+ ZMod 2) (hf : f ≠ 0) (hg : g ≠ 0)
    (e₁ e₂ : ZMod 2) (gap : ℕ) (t : ℤ) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    let m := 5*d+1
    let P (j : ℕ) (v : Column (A.card+1)) := if j ≤ m then f v = windowBit d e₁ j
      else if j ≤ m+gap then True else g v = windowBit d e₂ (j-(m+gap))
    (((2:ℝ)^(A.card+1))⁻¹)^(2*m) ≤
      ∑ x : Fin (m+gap+m) → Column (A.card+1), if passesSites P 0 x then
        ∏ u : Fin (m+gap+m), stepWeight (insert (d:ℤ) A) d (t+u.val) (extendWord s t x) else 0 := by
  intro m P
  rw [← testedBlock_product_sum]
  let S := Memory (insert (d:ℤ) A) d (Column (A.card+1))
  have left (z : S → ℝ) : testedBlock P z 0 m = testedBlock (fun j v => f v = windowBit d e₁ j) z 0 m :=
    testedBlock_reindex _ _ _ _ _ _ (fun k _ hk v => by simp [P,hk])
  have middle (z : S → ℝ) : testedBlock P z m gap = testedBlock (fun _ _ => True) z 0 gap :=
    testedBlock_reindex _ _ _ _ _ _ (fun k hk hk' v => by
      simp only [P,if_neg (show ¬m+k ≤ m by omega),if_pos (show m+k ≤ m+gap by omega),iff_self])
  have right (z : S → ℝ) : testedBlock P z (m+gap) m = testedBlock (fun j v => g v = windowBit d e₂ j) z 0 m :=
    testedBlock_reindex _ _ _ _ _ _ (fun k hk _ v => by
      simp only [P,if_neg (show ¬m+gap+k ≤ m by omega),if_neg (show ¬m+gap+k ≤ m+gap by omega),Nat.zero_add,show (m+gap+k)-(m+gap)=k by omega,iff_self])
  rw [testedBlock_append P _ 0 (m+gap) m, Nat.zero_add, right, testedBlock_append P _ 0 m gap,
    Nat.zero_add, middle,left]
  exact two_window_success A d h₀ hA f g hf hg e₁ e₂ gap s

end
end Graham
