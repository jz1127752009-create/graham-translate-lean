import Graham.WideInterval
import Graham.LastColumn

namespace Graham
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
variable {X : Finset ℤ} {d : ℕ}

/-- Mass of an emitted word, followed by a payoff at its final memory. -/
def pathContinuation (g : Memory X d V → ℝ) : List V → Memory X d V → ℝ
  | [], s => g s
  | x :: xs, s => ∑ j, legalEmission s x j * pathContinuation g xs j

theorem pathContinuation_one (xs : List V) (s : Memory X d V) :
    pathContinuation (fun _ => 1) xs s = pathMass legalEmission xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [pathMass,pathContinuation,ih]

theorem pathContinuation_bounds (g : Memory X d V → ℝ) (C : ℝ) (hg : ∀ s, 0 ≤ g s ∧ g s ≤ C)
    (xs : List V) (s : Memory X d V) :
    0 ≤ pathContinuation g xs s ∧ pathContinuation g xs s ≤ pathMass legalEmission xs s*C := by
  induction xs generalizing s with
  | nil => simpa [pathContinuation,pathMass] using hg s
  | cons x xs ih =>
    simp only [pathContinuation,pathMass,Finset.sum_mul]
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (legal_emission_nonneg _ _ _) (ih j).1)
    · apply Finset.sum_le_sum
      intro j _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih j).2 (legal_emission_nonneg _ _ _)

/-- Finite event kernel. Each permitted complete word carries the ordinary
legal emission law and an arbitrary continuation at its exit. -/
def wordEvent {n : ℕ} (P : (Fin n → V) → Prop) (g : Memory X d V → ℝ) (s : Memory X d V) : ℝ :=
  ∑ x : Fin n → V, if P x then pathContinuation g (List.ofFn x) s else 0

theorem event_bounds {n : ℕ} (P : (Fin n → V) → Prop) (g : Memory X d V → ℝ)
    (C : ℝ) (hg : ∀ s, 0 ≤ g s ∧ g s ≤ C) (s : Memory X d V) :
    0 ≤ wordEvent P g s ∧ wordEvent P g s ≤ wordEvent P (fun _ => 1) s*C := by
  unfold wordEvent
  simp_rw [pathContinuation_one,Finset.sum_mul]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact (pathContinuation_bounds g C hg _ _).1
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact (pathContinuation_bounds g C hg _ _).2
    · simp

theorem event_complement {n : ℕ} (hc : 2^X.card ≤ Fintype.card V)
    (P : (Fin n → V) → Prop) (s : Memory X d V) :
    wordEvent (fun x => ¬P x) (fun _ => 1) s = 1 - wordEvent P (fun _ => 1) s := by
  apply eq_sub_of_add_eq
  unfold wordEvent
  simp_rw [pathContinuation_one]
  rw [← Finset.sum_add_distrib,← path_total_words hc n s]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

/-- Number of free columns before the pair and between its two windows, and
the two middle bits determined by the marked positions. -/
structure PairPlacement where
  before : ℕ
  gap : ℕ
  leftBit : ZMod 2
  rightBit : ZMod 2

def pairTests (d : ℕ) (f₁ f₂ : V →+ ZMod 2) (pair : PairPlacement) (j : ℕ) (v : V) : Prop :=
  let m := 5*d+1
  if j ≤ m then f₁ v = windowBit d pair.leftBit j
  else if j ≤ m+pair.gap then True else f₂ v = windowBit d pair.rightBit (j-(m+pair.gap))

def pairPasses (d : ℕ) (f₁ f₂ : V →+ ZMod 2) (pair : PairPlacement)
    (x : Fin ((5*d+1)+pair.gap+(5*d+1)) → V) : Prop :=
  passesSites (pairTests d f₁ f₂ pair) 0 x

/-- Probability that every pair fails, including all unrestricted columns
in the intervening gaps. Composing kernels keeps all dependence on the
intermediate memories. -/
def allPairsFail (f₁ f₂ : V →+ ZMod 2) :
    List PairPlacement → Memory X d V → ℝ
  | [], _ => 1
  | pair :: ps, s =>
    wordEvent (n := pair.before) (fun _ => True)
      (wordEvent (fun x => ¬pairPasses d f₁ f₂ pair x) (allPairsFail f₁ f₂ ps)) s

theorem pair_success_mass (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f₁ f₂ : Column (A.card+1) →+ ZMod 2) (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0)
    (pair : PairPlacement) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    (((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1)) ≤ wordEvent (pairPasses d f₁ f₂ pair) (fun _ => 1) s := by
  have h := two_window_product_mass A d h₀ hA f₁ f₂ h₁ h₂ pair.leftBit pair.rightBit pair.gap 0 s
  let P := pairTests d f₁ f₂ pair
  have bound : (((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1)) ≤
      testedBlock P (fun _ => 1) 0 ((5*d+1)+pair.gap+(5*d+1)) s := by
    rw [testedBlock_product_sum P 0 _ 0 s]; exact h
  rw [testedBlock_word_sum] at bound
  simpa only [P,wordEvent,pairPasses,pathContinuation_one] using bound

/-- Original Lemma 9, probability estimate in the proof of (12). For every
number of pairs, the full failure event has conditional mass at most
(1 - q^(-2m))^a. Entrance memory and all gap lengths are arbitrary. -/
theorem all_pairs_fail_bound (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f₁ f₂ : Column (A.card+1) →+ ZMod 2) (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0)
    (ps : List PairPlacement) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1))) :
    let δ := (((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1))
    0 ≤ allPairsFail f₁ f₂ ps s ∧ allPairsFail f₁ f₂ ps s ≤ (1-δ)^ps.length := by
  let δ := (((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1))
  let S := Memory (insert (d:ℤ) A) d (Column (A.card+1))
  change 0 ≤ _ ∧ _ ≤ (1-δ)^ps.length
  have hδ : δ ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)
  have ne : (d:ℤ) ∉ A := fun h => (lt_irrefl _) (hA _ h)
  have hc : 2^(insert (d:ℤ) A).card ≤ Fintype.card (Column (A.card+1)) := by simp [Column,ne,ZMod.card]
  induction ps generalizing s with
  | nil => simp [allPairsFail]
  | cons pair ps ih =>
    let fail x := ¬pairPasses d f₁ f₂ pair x
    let C := (1-δ)^ps.length
    have hC : 0 ≤ C := pow_nonneg (sub_nonneg.mpr hδ) _
    have hf (t : S) : wordEvent fail (fun _ => 1) t ≤ 1-δ := by
      rw [show wordEvent fail (fun _ => 1) t = _ from event_complement hc _ t]
      linarith [show δ ≤ wordEvent (pairPasses d f₁ f₂ pair) (fun _ => 1) t from
        pair_success_mass A d h₀ hA f₁ f₂ h₁ h₂ pair t]
    have hpair (t : S) : 0 ≤ wordEvent fail (allPairsFail f₁ f₂ ps) t ∧
        wordEvent fail (allPairsFail f₁ f₂ ps) t ≤ (1-δ)*C := by
      obtain ⟨hn,he⟩ := event_bounds fail _ C ih t
      exact ⟨hn,he.trans (mul_le_mul_of_nonneg_right (hf t) hC)⟩
    have hfree : wordEvent (n := pair.before) (fun _ => True) (fun _ => 1) s = 1 := by
      simpa only [wordEvent,if_true,pathContinuation_one] using path_total_words hc pair.before s
    have h := event_bounds (n := pair.before) (fun _ => True) _ _ hpair s
    rw [hfree,one_mul] at h
    simpa only [allPairsFail,List.length_cons,pow_succ',C] using h

private theorem continue_event {n : ℕ} (Q : (Fin n → V) → Prop) (g : Memory X d V → ℝ)
    (xs : List V) (s : Memory X d V) :
    pathContinuation (wordEvent Q g) xs s =
      ∑ y : Fin n → V, if Q y then pathContinuation g (xs ++ List.ofFn y) s else 0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.cons_append,pathContinuation,ih,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : Q y <;> simp [hy]

/-- Concatenate events on the left and right parts of one finite word. -/
def thenEvent {m n : ℕ} (P : (Fin m → V) → Prop) (Q : (Fin n → V) → Prop)
    (x : Fin (m+n) → V) : Prop :=
  P (fun i => x (Fin.castAdd n i)) ∧ Q (fun i => x (Fin.natAdd m i))

theorem wordEvent_append {m n : ℕ} (P : (Fin m → V) → Prop) (Q : (Fin n → V) → Prop)
    (g : Memory X d V → ℝ) (s : Memory X d V) :
    wordEvent (thenEvent P Q) g s = wordEvent P (wordEvent Q g) s := by
  let e := Fin.appendEquiv (α := V) m n
  change (∑ x, if thenEvent P Q x then pathContinuation g (List.ofFn x) s else 0) = _
  rw [← e.sum_comp (fun x => if thenEvent P Q x then pathContinuation g (List.ofFn x) s else 0),
    Fintype.sum_prod_type]
  change (∑ x : Fin m → V, ∑ y : Fin n → V, if thenEvent P Q (Fin.append x y) then
    pathContinuation g (List.ofFn (Fin.append x y)) s else 0) = _
  unfold wordEvent
  apply Finset.sum_congr rfl
  intro x _
  change _ = if P x then pathContinuation (wordEvent Q g) (List.ofFn x) s else 0
  rw [continue_event]
  simp only [thenEvent,Fin.append_left,Fin.append_right,List.ofFn_fin_append]
  by_cases hx : P x <;> simp [hx]

def placementSites (d : ℕ) : List PairPlacement → ℕ
  | [] => 0
  | a::as => a.before + ((5*d+1 + a.gap + (5*d+1)) + placementSites d as)

/-- Direct test on the coordinates of one full word: every indicated pair
fails, and the free columns in between are unrestricted. -/
def missesEvery (d : ℕ) (f₁ f₂ : V →+ ZMod 2) :
    (ps : List PairPlacement) → (Fin (placementSites d ps) → V) → Prop
  | [], _ => True
  | a::as, x => thenEvent (m := a.before) (fun _ => True)
      (thenEvent (fun y => ¬pairPasses d f₁ f₂ a y) (missesEvery d f₁ f₂ as)) x

theorem allPairsFail_word_event (f₁ f₂ : V →+ ZMod 2)
    (ps : List PairPlacement) (s : Memory X d V) :
    wordEvent (missesEvery d f₁ f₂ ps) (fun _ => 1) s = allPairsFail f₁ f₂ ps s := by
  induction ps generalizing s with
  | nil => simp [placementSites,wordEvent,missesEvery,allPairsFail,pathContinuation_one,pathMass]
  | cons a as ih =>
    change wordEvent (thenEvent _ (thenEvent _ (missesEvery d f₁ f₂ as))) _ _ = _
    rw [wordEvent_append]
    have he (t : Memory X d V) :
        wordEvent (thenEvent (fun y => ¬pairPasses d f₁ f₂ a y) (missesEvery d f₁ f₂ as)) (fun _ => 1) t =
        wordEvent (fun y => ¬pairPasses d f₁ f₂ a y) (allPairsFail f₁ f₂ as) t := by
      rw [wordEvent_append,funext ih]
    rw [funext he]
    rfl

/-- The all-failure bound on full words with the article's actual
stationary column law. It holds for any normalized entrance distribution. -/
theorem all_fail_word_mass (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f₁ f₂ : Column (A.card+1) →+ ZMod 2) (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0)
    (ps : List PairPlacement) (π : Memory (insert (d:ℤ) A) d (Column (A.card+1)) → ℝ)
    (hπ : ∀ s, 0 ≤ π s) (ht : ∑ s, π s = 1) :
    (∑ x : Fin (placementSites d ps) → Column (A.card+1), if missesEvery d f₁ f₂ ps x then
      wordMass π legalEmission (List.ofFn x) else 0) ≤
      (1-(((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1)))^ps.length := by
  let C := (1-(((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1)))^ps.length
  calc
    _ = ∑ s, π s * wordEvent (missesEvery d f₁ f₂ ps) (fun _ => 1) s := by
      simp only [wordEvent,pathContinuation_one,Finset.mul_sum,mul_ite,mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : missesEvery d f₁ f₂ ps x <;> simp [hx,wordMass]
    _ ≤ ∑ s, π s * C := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
      ((allPairsFail_word_event f₁ f₂ ps s).le.trans (all_pairs_fail_bound A d h₀ hA f₁ f₂ h₁ h₂ ps s).2) (hπ s))
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

/-- Decay at a fixed entrance for concrete placements once their local bit
tests have been identified with the marked blocks. The interval and path law
are shared by the cancellation and probability arguments. -/
theorem placed_character_bound (A : Finset ℤ) (d : ℕ) (h₀ : 0 ∈ A) (hA : ∀ i ∈ A, i < (d:ℤ))
    (f₁ f₂ : Column (A.card+1) →+ ZMod 2) (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0)
    (ps : List PairPlacement) (s : Memory (insert (d:ℤ) A) d (Column (A.card+1)))
    (t : ℤ) (U : Finset ℤ) (B C : Fin ps.length → MarkedBlock (Column (A.card+1)) (d:ℤ) U)
    (dis : ∀ j, Disjoint (B j).tested (C j).tested)
    (insideB : ∀ j, (B j).tested ⊆ Finset.Ico t (t + placementSites d ps))
    (insideC : ∀ j, (C j).tested ⊆ Finset.Ico t (t + placementSites d ps))
    (earlier : ∀ j i, i < j → ∀ L ∈ [B j,C j], ∀ E ∈ [B i,C i], Disjoint L.tested E.tested)
    (diff : ∀ j, (B j).form ≠ (C j).form) (nz : ∀ j, (C j).form ≠ 0)
    (sites : ∀ x : Fin (placementSites d ps) → Column (A.card+1),
      (∀ i, ¬((B i).matches (extendWord s t x) ∧ (C i).matches (extendWord s t x))) →
      missesEvery d f₁ f₂ ps x)
    (χ : Column (A.card+1) → ℝ) (hχ : ∑ v, χ v = 0) (habs : ∀ v, |χ v| ≤ 1) :
    |∑ x : Fin (placementSites d ps) → Column (A.card+1),
      pathMass legalEmission (List.ofFn x) s * χ (∑ l ∈ U, extendWord s t x l)| ≤
      (1-(((2:ℝ)^(A.card+1))⁻¹)^(2*(5*d+1)))^ps.length := by
  apply (finite_character_le_failures s t B C dis insideB insideC earlier diff nz χ hχ habs).trans
  apply le_trans _ ((allPairsFail_word_event f₁ f₂ ps s).le.trans (all_pairs_fail_bound A d h₀ hA f₁ f₂ h₁ h₂ ps s).2)
  change _ ≤ ∑ x, if missesEvery d f₁ f₂ ps x then pathContinuation _ (List.ofFn x) s else 0
  simp only [pathContinuation_one]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∀ i, ¬((B i).matches (extendWord s t x) ∧ (C i).matches (extendWord s t x))
  · rw [if_pos h,if_pos (sites x h)]
  · have hw := pathMass_nonneg legalEmission legal_emission_nonneg (List.ofFn x) s
    rw [if_neg h]
    split_ifs
    · exact hw
    · exact le_rfl

end
end Graham
