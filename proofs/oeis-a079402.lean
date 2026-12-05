import OMAStatements.S_oeis_a079402

/-!
The permutation is encoded by the lengths of its longest increasing and decreasing
subsequences ending at each position. Ranking the grid by position and by value gives
a pair of standard tableaux. The tableau count satisfies the corner-removal recurrence,
which is also satisfied by the factorial-scaled determinant. A Vandermonde evaluation
then gives the indicated product.
-/

open OMA.S_oeis_a079402

noncomputable section
namespace SquareTableauCorrespondence

abbrev Cell (n : ℕ) := Fin n × Fin n

private def Chain {α : Type*} [Preorder α] (R : α → α → Prop) (m : ℕ) (i : α) : Prop :=
  ∃ s : Fin (m + 1) → α, StrictMono s ∧
    (∀ ⦃a b⦄, a < b → R (s a) (s b)) ∧ s (Fin.last m) = i

private theorem chain_zero {α : Type*} [Preorder α] (R : α → α → Prop) (i : α) :
    Chain R 0 i := by
  refine ⟨fun _ => i, ?_, ?_, rfl⟩
  · intro a b h
    exact False.elim (by omega)
  · intro a b h
    exact False.elim (by omega)

private theorem snoc_relation {α : Type*} {m : ℕ} {R : α → α → Prop}
    (s : Fin (m+1) → α) (x : α) (hs : ∀ ⦃a b⦄, a < b → R (s a) (s b))
    (hx : ∀ a, R (s a) x) :
    ∀ ⦃a b : Fin (m+2)⦄, a < b →
      R ((Fin.snoc s x : Fin (m+2) → α) a) ((Fin.snoc s x : Fin (m+2) → α) b) := by
  intro a b hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · simpa only [Fin.snoc_castSucc] using hs (show a < b from hab)
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hx a
  · exact (not_lt_of_ge (Fin.le_last b) hab).elim

private theorem chain_extend {α : Type*} [Preorder α] {R : α → α → Prop}
    (ht : ∀ ⦃a b c : α⦄, R a b → R b c → R a c) {m : ℕ} {i j : α} (hc : Chain R m i) (hij : i < j)
    (hr : R i j) : Chain R (m+1) j := by
  obtain ⟨s, hs, hR, hsi⟩ := hc
  have hpos (a : Fin (m+1)) : s a < j := by
    have he : s a ≤ i := hsi ▸ hs.monotone (Fin.le_last a)
    exact he.trans_lt hij
  have hmem (a : Fin (m+1)) : R (s a) j := by
    by_cases ha : a = Fin.last m
    · simpa only [ha, hsi] using hr
    · exact ht (hR (lt_of_le_of_ne (Fin.le_last a) ha)) (by simpa only [hsi] using hr)
  exact ⟨Fin.snoc s j, snoc_relation s j hs hpos, snoc_relation s j hR hmem, Fin.snoc_last ..⟩

private def trend {n : ℕ} (σ : AvoidingPermutations n) (up : Bool)
    (i j : Fin (n*n)) : Prop :=
  if up then σ.val i < σ.val j else σ.val j < σ.val i

private theorem trend_transitive {n : ℕ} (σ : AvoidingPermutations n) (up : Bool) :
    ∀ ⦃i j k : Fin (n*n)⦄, trend σ up i j → trend σ up j k → trend σ up i k := by
  cases up
  · intro i j k h₁ h₂
    exact (show σ.val k < σ.val j from h₂).trans h₁
  · intro i j k h₁ h₂
    exact (show σ.val i < σ.val j from h₁).trans h₂

private theorem chain_short {n : ℕ} (σ : AvoidingPermutations n) (up : Bool)
    {m : ℕ} {i : Fin (n*n)} (hm : Chain (trend σ up) m i) : m < n := by
  by_contra! h
  obtain ⟨s, hs, ht, _⟩ := hm
  let embedding := Fin.castLE (Nat.succ_le_succ h)
  have he : StrictMono embedding := Fin.strictMono_castLE _
  apply σ.property
  refine ⟨s ∘ embedding, hs.comp he, ?_⟩
  cases up
  · exact Or.inr (fun _ _ hlt => ht (he hlt))
  · exact Or.inl (fun _ _ hlt => ht (he hlt))

private def chainSizes {n : ℕ} (σ : AvoidingPermutations n) (up : Bool) (i : Fin (n*n)) : Set ℕ :=
  {m | Chain (trend σ up) m i}

private theorem sizes_finite {n : ℕ} (σ : AvoidingPermutations n) (up : Bool) (i : Fin (n*n)) :
    (chainSizes σ up i).Finite :=
  (Set.finite_Iio n).subset fun _ hm => chain_short σ up hm

private theorem rank_mem {n : ℕ} (σ : AvoidingPermutations n) (up : Bool) (i : Fin (n*n)) :
    sSup (chainSizes σ up i) ∈ chainSizes σ up i :=
  Set.Nonempty.csSup_mem ⟨0, chain_zero _ _⟩ (sizes_finite σ up i)

private def rank {n : ℕ} (σ : AvoidingPermutations n) (up : Bool) (i : Fin (n*n)) : Fin n :=
  ⟨sSup (chainSizes σ up i), chain_short σ up (rank_mem σ up i)⟩

private theorem rank_grows {n : ℕ} (σ : AvoidingPermutations n) (up : Bool)
    {i j : Fin (n*n)} (hij : i < j) (ht : trend σ up i j) : rank σ up i < rank σ up j := by
  have hnew : sSup (chainSizes σ up i) + 1 ∈ chainSizes σ up j :=
    chain_extend (trend_transitive σ up) (rank_mem σ up i) hij ht
  exact Nat.lt_of_succ_le (le_csSup (sizes_finite σ up j).bddAbove hnew)

/-- The longest increasing and decreasing subsequence lengths, both zero-indexed. -/
def grid {n : ℕ} (σ : AvoidingPermutations n) (i : Fin (n*n)) : Cell n :=
  (rank σ true i, rank σ false i)

theorem grid_increasing {n : ℕ} (σ : AvoidingPermutations n) {i j : Fin (n*n)}
    (hij : i < j) (h : σ.val i < σ.val j) :
    (grid σ i).1 < (grid σ j).1 := rank_grows σ true hij h

theorem grid_decreasing {n : ℕ} (σ : AvoidingPermutations n) {i j : Fin (n*n)}
    (hij : i < j) (h : σ.val j < σ.val i) :
    (grid σ i).2 < (grid σ j).2 := rank_grows σ false hij h

private theorem grid_injective {n : ℕ} (σ : AvoidingPermutations n) : Function.Injective (grid σ) := by
  have hdiff {i j : Fin (n*n)} (hij : i < j) : grid σ i ≠ grid σ j := by
    intro h
    rcases lt_or_gt_of_ne (fun he => (ne_of_lt hij) (σ.val.injective he)) with h₁ | h₂
    · exact (ne_of_lt (grid_increasing σ hij h₁)) (congrArg Prod.fst h)
    · exact (ne_of_lt (grid_decreasing σ hij h₂)) (congrArg Prod.snd h)
  intro i j h
  rcases lt_trichotomy i j with h₁ | h₁ | h₁
  · exact (hdiff h₁ h).elim
  · exact h₁
  · exact (hdiff h₁ h.symm).elim

/-- An extremal permutation fills all cells of the square grid exactly once. -/
theorem grid_bijective {n : ℕ} (σ : AvoidingPermutations n) : Function.Bijective (grid σ) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨grid_injective σ, by simp [Cell]⟩


/-- A standard tableau on the square grid, indexed by increasing row and column coordinates. -/
def Tableau (n : ℕ) := {P : Cell n ≃ Fin (n*n) // Monotone P}

private def gridEquiv {n : ℕ} (σ : AvoidingPermutations n) : Fin (n*n) ≃ Cell n :=
  Equiv.ofBijective (grid σ) (grid_bijective σ)

private def flip (n : ℕ) : Cell n ≃ Cell n :=
  Equiv.prodCongr (Equiv.refl (Fin n)) Fin.revPerm

private theorem flip_involutive (n : ℕ) (z : Cell n) : flip n (flip n z) = z := by
  exact Prod.ext rfl (Fin.rev_rev z.2)

private theorem grid_fixed {n : ℕ} (σ : AvoidingPermutations n) (z : Cell n) :
    grid σ ((gridEquiv σ).symm z) = z := (gridEquiv σ).apply_symm_apply z

private def positions {n : ℕ} (σ : AvoidingPermutations n) : Tableau n :=
  ⟨(gridEquiv σ).symm, by
    intro a b hab
    by_contra! h
    rcases lt_or_gt_of_ne (fun he => (ne_of_lt h) (σ.val.injective he)) with hv | hv
    · have hg := grid_increasing σ h hv
      rw [grid_fixed, grid_fixed] at hg
      exact (not_lt_of_ge hab.1) hg
    · have hg := grid_decreasing σ h hv
      rw [grid_fixed, grid_fixed] at hg
      exact (not_lt_of_ge hab.2) hg⟩

private def values {n : ℕ} (σ : AvoidingPermutations n) : Tableau n :=
  ⟨(flip n).trans ((gridEquiv σ).symm.trans σ.val), by
    intro a b hab
    let i := (gridEquiv σ).symm (flip n a)
    let j := (gridEquiv σ).symm (flip n b)
    change σ.val i ≤ σ.val j
    by_contra! h
    have ha : grid σ i = flip n a := grid_fixed σ _
    have hb : grid σ j = flip n b := grid_fixed σ _
    rcases lt_trichotomy i j with hij | heq | hji
    · have hg := grid_decreasing σ hij h
      rw [ha, hb] at hg
      have hrev : (flip n b).2 ≤ (flip n a).2 := Fin.rev_le_rev.mpr hab.2
      exact (not_lt_of_ge hrev) hg
    · exact (ne_of_lt h) (by rw [heq])
    · have hg := grid_increasing σ hji h
      rw [hb, ha] at hg
      exact (not_lt_of_ge hab.1) hg⟩

/-- The tableaux record the position order and the value order in the rank grid. -/
def toTableaux {n : ℕ} (σ : AvoidingPermutations n) : Tableau n × Tableau n :=
  (positions σ, values σ)

private def reconstruction {n : ℕ} (P Q : Tableau n) : Equiv.Perm (Fin (n*n)) :=
  P.val.symm.trans ((flip n).trans Q.val)

private theorem reconstructed_first_grows {n : ℕ} (P Q : Tableau n) {i j : Fin (n*n)}
    (hij : i < j) (hval : reconstruction P Q i < reconstruction P Q j) :
    (P.val.symm i).1 < (P.val.symm j).1 := by
  by_contra! h
  let a := P.val.symm i
  let b := P.val.symm j
  have h₁ : b.1 ≤ a.1 := h
  have h₂ : a.2 < b.2 := by
    by_contra! h₂
    have hle : b ≤ a := ⟨h₁, h₂⟩
    have ht := P.property hle
    change P.val (P.val.symm j) ≤ P.val (P.val.symm i) at ht
    simp only [Equiv.apply_symm_apply, not_le_of_gt hij] at ht
  have hrev : (flip n b).2 ≤ (flip n a).2 := Fin.rev_le_rev.mpr h₂.le
  have hcell : flip n b ≤ flip n a := ⟨h₁, hrev⟩
  exact (not_le_of_gt hval) (Q.property hcell)

private theorem reconstructed_second_grows {n : ℕ} (P Q : Tableau n) {i j : Fin (n*n)}
    (hij : i < j) (hval : reconstruction P Q j < reconstruction P Q i) :
    (P.val.symm i).2 < (P.val.symm j).2 := by
  by_contra! h
  let a := P.val.symm i
  let b := P.val.symm j
  have h₂ : b.2 ≤ a.2 := h
  have h₁ : a.1 < b.1 := by
    by_contra! h₁
    have hle : b ≤ a := ⟨h₁, h₂⟩
    have ht := P.property hle
    change P.val (P.val.symm j) ≤ P.val (P.val.symm i) at ht
    simp only [Equiv.apply_symm_apply, not_le_of_gt hij] at ht
  have hrev : (flip n a).2 ≤ (flip n b).2 := Fin.rev_le_rev.mpr h₂
  have hcell : flip n a ≤ flip n b := ⟨h₁.le, hrev⟩
  exact (not_le_of_gt hval) (Q.property hcell)

private theorem reconstructed_avoids {n : ℕ} (P Q : Tableau n) :
    ¬ HasLongMonotoneSubsequence n (reconstruction P Q) := by
  rintro ⟨s, hs, hv | hv⟩
  · have hm : StrictMono (fun a => (P.val.symm (s a)).1) :=
      fun _ _ h => reconstructed_first_grows P Q (hs h) (hv h)
    have h := Fintype.card_le_of_injective _ hm.injective
    simp at h
  · have hm : StrictMono (fun a => (P.val.symm (s a)).2) :=
      fun _ _ h => reconstructed_second_grows P Q (hs h) (hv h)
    have h := Fintype.card_le_of_injective _ hm.injective
    simp at h

/-- Read the two tableaux as a permutation with no longer monotone subsequence. -/
def fromTableaux {n : ℕ} (T : Tableau n × Tableau n) : AvoidingPermutations n :=
  ⟨reconstruction T.1 T.2, reconstructed_avoids T.1 T.2⟩

theorem from_to {n : ℕ} (σ : AvoidingPermutations n) :
    fromTableaux (toTableaux σ) = σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change σ.val ((gridEquiv σ).symm (flip n (flip n ((gridEquiv σ) i)))) = σ.val i
  rw [flip_involutive, Equiv.symm_apply_apply]

theorem toTableaux_injective (n : ℕ) :
    Function.Injective (@toTableaux n) := fun _ _ h =>
  (from_to _).symm.trans ((congrArg fromTableaux h).trans (from_to _))


private theorem last_at_least {m n : ℕ} (f : Fin (m+1) → Fin n) (hf : StrictMono f) :
    m ≤ (f (Fin.last m)).val := by
  have h (i : Fin (m+1)) : i.val ≤ (f i).val := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf i.castSucc_lt_succ))
  exact h (Fin.last m)

private theorem read_grid_le {n : ℕ} (P Q : Tableau n) (i : Fin (n*n)) :
    grid (fromTableaux (P,Q)) i ≤ P.val.symm i := by
  let σ := fromTableaux (P,Q)
  change rank σ true i ≤ (P.val.symm i).1 ∧ rank σ false i ≤ (P.val.symm i).2
  constructor
  · have hR : Chain (trend σ true) (rank σ true i).val i := rank_mem σ true i
    obtain ⟨s, hs, hr, hlast⟩ := hR
    have hmono : StrictMono (fun sidx => (P.val.symm (s sidx)).1) :=
      fun _ _ hlt => reconstructed_first_grows P Q (hs hlt) (hr hlt)
    have hbound := last_at_least _ hmono
    apply Fin.le_iff_val_le_val.mpr
    simpa only [hlast] using hbound
  · have hR : Chain (trend σ false) (rank σ false i).val i := rank_mem σ false i
    obtain ⟨s, hs, hr, hlast⟩ := hR
    have hmono : StrictMono (fun sidx => (P.val.symm (s sidx)).2) :=
      fun _ _ hlt => reconstructed_second_grows P Q (hs hlt) (hr hlt)
    have hbound := last_at_least _ hmono
    apply Fin.le_iff_val_le_val.mpr
    simpa only [hlast] using hbound

private theorem eq_at_of_sum {ι : Type*} [Fintype ι] (f g : ι → ℕ)
    (h : ∀ i, f i ≤ g i) (hs : ∑ i, f i = ∑ i, g i) (i : ι) : f i = g i := by
  refine le_antisymm (h i) (le_of_not_gt ?_)
  intro hi
  have hlt := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩
  exact (ne_of_lt hlt) hs

theorem reconstructed_grid {n : ℕ} (P Q : Tableau n) :
    gridEquiv (fromTableaux (P,Q)) = P.val.symm := by
  let E := gridEquiv (fromTableaux (P,Q))
  have hle (i : Fin (n*n)) : E i ≤ P.val.symm i := read_grid_le P Q i
  have h₁ : (∑ i, (E i).1.val) = ∑ i, (P.val.symm i).1.val := by
    calc
      _ = ∑ a : Cell n, a.1.val := Equiv.sum_comp E (fun a => a.1.val)
      _ = _ := (Equiv.sum_comp P.val.symm (fun a => a.1.val)).symm
  have h₂ : (∑ i, (E i).2.val) = ∑ i, (P.val.symm i).2.val := by
    calc
      _ = ∑ a : Cell n, a.2.val := Equiv.sum_comp E (fun a => a.2.val)
      _ = _ := (Equiv.sum_comp P.val.symm (fun a => a.2.val)).symm
  apply Equiv.ext
  intro i
  exact Prod.ext
    (Fin.ext (eq_at_of_sum _ _ (fun j => (hle j).1) h₁ i))
    (Fin.ext (eq_at_of_sum _ _ (fun j => (hle j).2) h₂ i))

theorem to_from {n : ℕ} (T : Tableau n × Tableau n) :
    toTableaux (fromTableaux T) = T := by
  obtain ⟨P,Q⟩ := T
  have hx := reconstructed_grid P Q
  apply Prod.ext
  · apply Subtype.ext
    change (gridEquiv (fromTableaux (P,Q))).symm = P.val
    rw [hx, Equiv.symm_symm]
  · apply Subtype.ext
    apply Equiv.ext
    intro a
    change (fromTableaux (P,Q)).val ((gridEquiv (fromTableaux (P,Q))).symm (flip n a)) = Q.val a
    rw [hx, Equiv.symm_symm]
    change Q.val (flip n (P.val.symm (P.val (flip n a)))) = Q.val a
    rw [Equiv.symm_apply_apply, flip_involutive]

/-- Erdős–Szekeres extremal permutations correspond to ordered pairs of standard square tableaux. -/
def tableauxEquiv (n : ℕ) : AvoidingPermutations n ≃ Tableau n × Tableau n where
  toFun := toTableaux
  invFun := fromTableaux
  left_inv := from_to
  right_inv := to_from

theorem count_eq_tableau_square (n : ℕ) :
    Nat.card (AvoidingPermutations n) = Nat.card (Tableau n) ^ 2 := by
  rw [Nat.card_congr (tableauxEquiv n), Nat.card_prod, pow_two]


open scoped Matrix BigOperators

/-- The factorial-normalized falling-factorial matrix from the tableau count. -/
def factorialMatrix {n : ℕ} (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (descPochhammer ℚ j.val).eval (a i : ℚ) / (Nat.factorial (a i) : ℚ)

theorem factorialMatrix_det {n : ℕ} (a : Fin n → ℕ) :
    (∏ i, (Nat.factorial (a i) : ℚ)) * (factorialMatrix a).det =
      (Matrix.vandermonde (fun i => (a i : ℚ))).det := by
  have hs : Matrix.diagonal (fun i => (Nat.factorial (a i) : ℚ)) * factorialMatrix a =
      Matrix.of (fun i j => (descPochhammer ℚ j.val).eval (a i : ℚ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, factorialMatrix, Matrix.of_apply]
    have hn : (Nat.factorial (a i) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (a i)
    field_simp
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, hs]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => (a i : ℚ)) (fun j => descPochhammer ℚ j.val)
    (fun j => descPochhammer_natDegree ℚ j.val) (fun j => monic_descPochhammer ℚ j.val)).symm

theorem square_factorialMatrix_det (n : ℕ) :
    (∏ k ∈ Finset.range n, (Nat.factorial (n+k) : ℚ)) *
      (factorialMatrix (fun k : Fin n => n+k.val)).det =
      ∏ k ∈ Finset.range n, (Nat.factorial k : ℚ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => (Nat.factorial (n+k) : ℚ))]
  rw [factorialMatrix_det]
  push_cast
  rw [show (fun i : Fin n => (n : ℚ) + (i.val : ℚ)) =
      (fun i : Fin n => (i.val : ℚ) + (n : ℚ)) by funext i; exact add_comm _ _]
  rw [Matrix.det_vandermonde_add]
  cases n with
  | zero => simp
  | succ n =>
      rw [Matrix.det_vandermonde_id_eq_superFactorial]
      exact_mod_cast (Nat.prod_range_succ_factorial n).symm

/-- Evaluation of the factorial determinant gives the cleared product formula. -/
theorem square_product_of_tableau_det (n : ℕ)
    (h : (Nat.card (Tableau n) : ℚ) =
      (Nat.factorial (n*n) : ℚ) * (factorialMatrix (fun k : Fin n => n+k.val)).det) :
    Nat.card (AvoidingPermutations n) * (∏ k ∈ Finset.range n, Nat.factorial (n+k)) ^ 2 =
      (Nat.factorial (n*n) * ∏ k ∈ Finset.range n, Nat.factorial k) ^ 2 := by
  have he : Nat.card (Tableau n) * (∏ k ∈ Finset.range n, Nat.factorial (n+k)) =
      Nat.factorial (n*n) * (∏ k ∈ Finset.range n, Nat.factorial k) := by
    have hq : (Nat.card (Tableau n) : ℚ) * (∏ k ∈ Finset.range n, (Nat.factorial (n+k) : ℚ)) =
        (Nat.factorial (n*n) : ℚ) * (∏ k ∈ Finset.range n, (Nat.factorial k : ℚ)) := by
      rw [h, mul_assoc, mul_comm ((factorialMatrix (fun k : Fin n => n+k.val)).det),
        square_factorialMatrix_det]
    exact_mod_cast hq
  rw [count_eq_tableau_square, ← mul_pow, he]


private theorem det_weight_one_product {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (i : Fin n) (v : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    (∏ j, (M.updateRow i (fun k => v k * M i k)) (σ j) j) =
      (∏ j, M (σ j) j) * v (σ.symm i) := by
  let k := σ.symm i
  have hk : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  have hσk : σ k = i := σ.apply_symm_apply i
  calc
    _ = (∏ j ∈ Finset.univ.erase k, (M.updateRow i (fun l => v l * M i l)) (σ j) j) *
        (M.updateRow i (fun l => v l * M i l)) (σ k) k :=
      (Finset.prod_erase_mul _ _ hk).symm
    _ = (∏ j ∈ Finset.univ.erase k, M (σ j) j) * (v k * M (σ k) k) := by
      rw [hσk, Matrix.updateRow_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : σ j ≠ i := by
        intro hs
        exact (Finset.ne_of_mem_erase hj) (σ.injective (hs.trans hσk.symm))
      rw [Matrix.updateRow_ne hji]
    _ = _ := by rw [← Finset.prod_erase_mul _ _ hk]; ring

/-- Sum of determinants with one row at a time multiplied entrywise
by the difference between row and column weights. -/
theorem det_shift_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (a b : Fin n → ℚ) :
    (∑ i, (M.updateRow i (fun j => (a i-b j)*M i j)).det) =
      ((∑ i, a i) - (∑ j, b j)) * M.det := by
  let term (σ : Equiv.Perm (Fin n)) : ℚ :=
    (↑(Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ j, M (σ j) j
  calc
    _ = ∑ i, ∑ σ : Equiv.Perm (Fin n), term σ * (a i - b (σ.symm i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [det_weight_one_product]
      dsimp [term]
      ring
    _ = ∑ σ : Equiv.Perm (Fin n), term σ * ((∑ i, a i) - (∑ j, b j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Equiv.sum_comp σ.symm b]
    _ = _ := by rw [← Finset.sum_mul, Matrix.det_apply', mul_comm]

private def decrement {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update a i (a i - 1)

private def shiftAt {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  (factorialMatrix a).updateRow i
    (fun j => ((a i : ℚ) - j.val) * factorialMatrix a i j)

private theorem eval_descShift (s j : ℕ) (hs : 0 < s) :
    ((s : ℚ) - j) * ((descPochhammer ℚ j).eval (s : ℚ) / (Nat.factorial s : ℚ)) =
      (descPochhammer ℚ j).eval ((s - 1 : ℕ) : ℚ) / (Nat.factorial (s - 1) : ℚ) := by
  have hright : (descPochhammer ℚ (j+1)).eval (s : ℚ) =
      ((s : ℚ) - j) * (descPochhammer ℚ j).eval (s : ℚ) := by
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    ring
  have hleft : (descPochhammer ℚ (j+1)).eval (s : ℚ) =
      (s : ℚ) * (descPochhammer ℚ j).eval ((s-1 : ℕ) : ℚ) := by
    rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_sub (Nat.succ_le_of_lt hs)]
    norm_num
  have hfac : (Nat.factorial s : ℚ) = (s : ℚ) * (Nat.factorial (s-1) : ℚ) := by
    cases s with
    | zero => omega
    | succ s => simp [Nat.factorial_succ]
  rw [← mul_div_assoc, ← hright, hleft, hfac]
  have hsz : (s : ℚ) ≠ 0 := by positivity
  have hfn : (Nat.factorial (s-1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (s-1)
  field_simp

private theorem shiftAt_eq {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (hi : 0 < a i) :
    shiftAt a i = factorialMatrix (decrement a i) := by
  ext r c
  by_cases h : r = i
  · subst r
    simp only [shiftAt, Matrix.updateRow_self, factorialMatrix, Matrix.of_apply,
      decrement, Function.update_self]
    exact eval_descShift (a i) c.val hi
  · simp [shiftAt, Matrix.updateRow_ne h, factorialMatrix, decrement, Function.update_of_ne h]

theorem sum_factorial_shifts {n : ℕ} (a : Fin n → ℕ) :
    (∑ i, (shiftAt a i).det) =
      ((∑ i, (a i : ℚ)) - (∑ j : Fin n, (j.val : ℚ))) * (factorialMatrix a).det :=
  det_shift_sum _ _ _


private def CanRemove {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : Prop :=
  0 < a i ∧ StrictMono (decrement a i)

local instance {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : Decidable (CanRemove a i) :=
  Classical.propDecidable _

private theorem shift_zero_at_zero {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (h : a i = 0) :
    (shiftAt a i).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp only [shiftAt, Matrix.updateRow_self, factorialMatrix, Matrix.of_apply, h, Nat.cast_zero]
  have he := descPochhammer_eval_eq_descFactorial ℚ 0 j.val
  norm_num at he
  rw [he]
  by_cases hj : j.val = 0
  · simp [hj]
  · have hzero : (0 : ℕ).descFactorial j.val = 0 := Nat.descFactorial_of_lt (Nat.pos_of_ne_zero hj)
    simp [hzero]

private theorem decrement_le {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) :
    decrement a i j ≤ a j := by
  by_cases h : j = i
  · rw [h]
    simp [decrement]
  · rw [decrement, Function.update_of_ne h]

private theorem badRemovalHasPredecessor {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (i : Fin n) (h : ¬ StrictMono (decrement a i)) :
    ∃ p : Fin n, p.val + 1 = i.val ∧ a p + 1 = a i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      rw [Fin.strictMono_iff_lt_succ] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      let p := j.castSucc
      let q := j.succ
      have hpq : p < q := j.castSucc_lt_succ
      have haq := ha hpq
      have hnot : decrement a i q ≤ decrement a i p := hj
      have hq : q = i := by
        by_contra hqi
        have hright : decrement a i q = a q := Function.update_of_ne hqi _ _
        exact (not_le_of_gt ((decrement_le a i p).trans_lt haq)) (hright ▸ hnot)
      have hp : p ≠ i := hq ▸ (ne_of_lt hpq)
      have hleft : decrement a i p = a p := Function.update_of_ne hp _ _
      have hright : decrement a i q = a q - 1 := by
        rw [hq]
        exact Function.update_self _ _ _
      have hbound : a q - 1 ≤ a p := hleft ▸ hright ▸ hnot
      have hstep : a p + 1 = a q := by omega
      exact ⟨p, hq ▸ (rfl : p.val + 1 = q.val), hq ▸ hstep⟩

private theorem shift_zero_if_not_strict {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (i : Fin n) (hi : 0 < a i) (h : ¬ StrictMono (decrement a i)) :
    (shiftAt a i).det = 0 := by
  rw [shiftAt_eq a i hi]
  obtain ⟨p,hpi,hpa⟩ := badRemovalHasPredecessor a ha i h
  have hp : p ≠ i := by
    intro e
    rw [e] at hpi
    omega
  have heq : decrement a i p = decrement a i i := by
    rw [show decrement a i p = a p from Function.update_of_ne hp _ _,
      show decrement a i i = a i - 1 from Function.update_self _ _ _]
    omega
  refine Matrix.det_zero_of_row_eq hp ?_
  funext k
  simp [factorialMatrix, heq]

theorem sum_valid_factorial_shifts {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) :
    (∑ i, if CanRemove a i then (factorialMatrix (decrement a i)).det else 0) =
      ((∑ i, (a i : ℚ)) - (∑ i : Fin n, (i.val : ℚ))) * (factorialMatrix a).det := by
  classical
  rw [← sum_factorial_shifts a]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : CanRemove a i
  · rw [if_pos h, shiftAt_eq a i h.1]
  · rw [if_neg h]
    by_cases hi : 0 < a i
    · exact (shift_zero_if_not_strict a ha i hi (fun hm => h ⟨hi, hm⟩)).symm
    · exact (shift_zero_at_zero a i (by omega)).symm

private def HistoryOk {n : ℕ} : (Fin n → ℕ) → List (Fin n) → Prop
  | a, [] => a = fun i => i.val
  | a, i :: w => CanRemove a i ∧ HistoryOk (decrement a i) w

/-- Row indices for a history of removals, from the endpoint back to the initial staircase. -/
def History {n : ℕ} (d : ℕ) (a : Fin n → ℕ) :=
  {w : Fin d → Fin n // HistoryOk a (List.ofFn w)}

instance {n d : ℕ} (a : Fin n → ℕ) : Finite (History d a) := by
  unfold History
  infer_instance

private def splitHistory {n : ℕ} (d : ℕ) (a : Fin n → ℕ) :
    History (d+1) a ≃ Σ i : {i : Fin n // CanRemove a i}, History d (decrement a i.val) where
  toFun w := by
    have h : CanRemove a (w.val 0) ∧ HistoryOk (decrement a (w.val 0)) (List.ofFn (Fin.tail w.val)) := by
      change CanRemove a (w.val 0) ∧ HistoryOk (decrement a (w.val 0))
        (List.ofFn (fun j : Fin d => w.val j.succ))
      simpa only [List.ofFn_succ, HistoryOk] using w.property
    exact ⟨⟨w.val 0,h.1⟩,⟨Fin.tail w.val,h.2⟩⟩
  invFun h := by
    refine ⟨Fin.cons h.1.val h.2.val, ?_⟩
    rw [List.ofFn_succ, Fin.cons_zero]
    change CanRemove a h.1.val ∧
      HistoryOk (decrement a h.1.val)
        (List.ofFn (Fin.tail (Fin.cons h.1.val h.2.val : Fin (d+1) → Fin n)))
    rw [Fin.tail_cons]
    exact ⟨h.1.property,h.2.property⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail w.val)
  right_inv h := by
    obtain ⟨⟨i,hi⟩,⟨w,hw⟩⟩ := h
    dsimp only
    simp only [Fin.tail_cons]
    rfl

theorem card_history_succ {n : ℕ} (d : ℕ) (a : Fin n → ℕ) :
    Nat.card (History (d+1) a) =
      ∑ i, if CanRemove a i then Nat.card (History d (decrement a i)) else 0 := by
  classical
  rw [Nat.card_congr (splitHistory d a), Nat.card_sigma, ← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=CanRemove a)
      (fun i => Nat.card (History d (decrement a i))))


private theorem state_ge_index {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) (i : Fin n) :
    i.val ≤ a i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha j.castSucc_lt_succ))

private theorem card_history_staircase (n : ℕ) :
    Nat.card (History 0 (fun i : Fin n => i.val)) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨fun i => Fin.elim0 i, ?_⟩, fun w => Subtype.ext ?_⟩
  · simp [HistoryOk]
  · funext i
    exact Fin.elim0 i

private theorem staircase_det (n : ℕ) :
    (factorialMatrix (fun i : Fin n => i.val)).det = 1 := by
  let v : Fin n → ℕ := fun i => i.val
  have hprod : (∏ i, (Nat.factorial (v i) : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact_mod_cast Nat.factorial_ne_zero (v i)
  have he : (Matrix.vandermonde (fun i => (v i : ℚ))).det =
      ∏ i, (Nat.factorial (v i) : ℚ) := by
    dsimp [v]
    cases n with
    | zero => simp
    | succ n =>
        rw [Matrix.det_vandermonde_id_eq_superFactorial,
          Fin.prod_univ_eq_prod_range (fun k : ℕ => (Nat.factorial k : ℚ))]
        exact_mod_cast (Nat.prod_range_succ_factorial n).symm
  apply mul_left_cancel₀ hprod
  rw [factorialMatrix_det, he, mul_one]

private theorem sum_decrement {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (hp : 0 < a i) :
    (∑ j, decrement a i j) + 1 = ∑ j, a j := by
  have he : (∑ j ∈ Finset.univ.erase i, decrement a i j) = ∑ j ∈ Finset.univ.erase i, a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  calc
    _ = ((∑ j ∈ Finset.univ.erase i, decrement a i j) + decrement a i i) + 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _ = (∑ j ∈ Finset.univ.erase i, a j) + a i := by
      rw [he]
      have hz : decrement a i i = a i - 1 := Function.update_self _ _ _
      omega
    _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

/-- The determinant counts precisely the histories that stay strictly ordered. -/
theorem history_count_det {n d : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (hs : (∑ i, a i) = d + ∑ i : Fin n, i.val) :
    (Nat.card (History d a) : ℚ) = (Nat.factorial d : ℚ) * (factorialMatrix a).det := by
  induction d generalizing a with
  | zero =>
      have he : a = fun i => i.val := by
        funext i
        exact (eq_at_of_sum _ _ (state_ge_index a ha) (by simpa using hs.symm) i).symm
      subst a
      rw [card_history_staircase, staircase_det, Nat.factorial_zero, Nat.cast_one, mul_one]
  | succ d ih =>
      rw [card_history_succ]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      calc
        _ = ∑ i, if CanRemove a i then (Nat.factorial d : ℚ) *
            (factorialMatrix (decrement a i)).det else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : CanRemove a i
          · rw [if_pos hi, if_pos hi]
            apply ih _ hi.2
            have hdec := sum_decrement a i hi.1
            omega
          · rw [if_neg hi, if_neg hi]
        _ = (Nat.factorial d : ℚ) * (∑ i, if CanRemove a i then
              (factorialMatrix (decrement a i)).det else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        _ = _ := by
          rw [sum_valid_factorial_shifts a ha]
          have hsq := congrArg (fun m : ℕ => (m : ℚ)) hs
          push_cast at hsq
          have he : (∑ i, (a i : ℚ)) - (∑ i : Fin n, (i.val : ℚ)) = (d : ℚ) + 1 := by
            linarith
          rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          ring

theorem rectangular_history_count (n : ℕ) :
    (Nat.card (History (n*n) (fun i : Fin n => n+i.val)) : ℚ) =
      (Nat.factorial (n*n) : ℚ) * (factorialMatrix (fun i : Fin n => n+i.val)).det := by
  apply history_count_det
  · exact fun _ _ h => Nat.add_lt_add_left h n
  · simp [Finset.sum_add_distrib]


private theorem length_mono {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) :
    Monotone (fun i : Fin n => a i - i.val) := by
  cases n with
  | zero =>
      intro i _ _
      exact Fin.elim0 i
  | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro j
      have h := ha j.castSucc_lt_succ
      change a j.castSucc - j.val ≤ a j.succ - (j.val+1)
      omega

private theorem allowed_above_index {n : ℕ} {a : Fin n → ℕ} {i : Fin n}
    (hi : CanRemove a i) : i.val < a i := by
  have h := state_ge_index (decrement a i) hi.2 i
  have hdec : decrement a i i = a i - 1 := Function.update_self _ _ _
  have ha := hi.1
  omega

private def IsShapeCell {n : ℕ} (a : Fin n → ℕ) (p : Cell n) : Prop :=
  p.1.rev.val + p.2.val < a p.1.rev

abbrev ShapeCell {n : ℕ} (a : Fin n → ℕ) := {p : Cell n // IsShapeCell a p}

abbrev ShapeTableau {n : ℕ} (d : ℕ) (a : Fin n → ℕ) :=
  {P : ShapeCell a ≃ Fin d // Monotone P}

private def corner {n : ℕ} (a : Fin n → ℕ) (hcap : ∀ j, a j ≤ j.val+n)
    (i : Fin n) (hi : CanRemove a i) : ShapeCell a := by
  have hs := allowed_above_index hi
  let j : Fin n := ⟨a i - i.val - 1, by have hb := hcap i; omega⟩
  refine ⟨(i.rev,j), ?_⟩
  change i.rev.rev.val + (a i - i.val - 1) < a i.rev.rev
  rw [Fin.rev_rev]
  omega

private theorem corner_row {n : ℕ} (a : Fin n → ℕ) (hcap : ∀ j, a j ≤ j.val+n)
    (i : Fin n) (hi : CanRemove a i) : (corner a hcap i hi).val.1 = i.rev := rfl

private theorem corner_col {n : ℕ} (a : Fin n → ℕ) (hcap : ∀ j, a j ≤ j.val+n)
    (i : Fin n) (hi : CanRemove a i) :
    (corner a hcap i hi).val.2.val = a i - i.val - 1 := rfl

private theorem corner_maximal {n : ℕ} (a : Fin n → ℕ) (hcap : ∀ j, a j ≤ j.val+n)
    (i : Fin n) (hi : CanRemove a i) {x : ShapeCell a}
    (hx : corner a hcap i hi ≤ x) : x = corner a hcap i hi := by
  let r := x.val.1.rev
  have hr : r ≤ i := by
    have hrow : i.rev ≤ x.val.1 := hx.1
    simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hrow
  have hc : a i - i.val - 1 ≤ x.val.2.val := hx.2
  have hcell : r.val + x.val.2.val < a r := x.property
  by_cases he : r = i
  · apply Subtype.ext
    apply Prod.ext
    · have he' := congrArg Fin.rev he
      simpa only [r, Fin.rev_rev, corner_row] using he'
    · apply Fin.ext
      rw [corner_col]
      rw [he] at hcell
      omega
  · exfalso
    have hdec := length_mono (decrement a i) hi.2 hr
    change decrement a i r - r.val ≤ decrement a i i - i.val at hdec
    have hleft : decrement a i r = a r := Function.update_of_ne he _ _
    have hright : decrement a i i = a i - 1 := Function.update_self _ _ _
    rw [hleft, hright] at hdec
    omega

private def addCell {n : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (z : ShapeCell (decrement a i)) : ShapeCell a :=
  ⟨z.val, lt_of_lt_of_le z.property (decrement_le a i z.val.1.rev)⟩

private theorem after_iff_ne_corner {n : ℕ} (a : Fin n → ℕ)
    (hcap : ∀ j, a j ≤ j.val+n) (i : Fin n) (hi : CanRemove a i) (z : ShapeCell a) :
    IsShapeCell (decrement a i) z.val ↔ z ≠ corner a hcap i hi := by
  have hs := allowed_above_index hi
  constructor
  · intro h he
    subst z
    change i.rev.rev.val + (a i - i.val - 1) < decrement a i i.rev.rev at h
    rw [Fin.rev_rev, show decrement a i i = a i - 1 from Function.update_self _ _ _] at h
    omega
  · intro hneq
    let r := z.val.1.rev
    have hz : r.val + z.val.2.val < a r := z.property
    by_cases hr : r = i
    · have hcol : z.val.2.val ≠ a i - i.val - 1 := by
        intro he
        apply hneq
        apply Subtype.ext
        apply Prod.ext
        · have hr' := congrArg Fin.rev hr
          simpa only [r, Fin.rev_rev, corner_row] using hr'
        · apply Fin.ext
          rwa [corner_col]
      change r.val + z.val.2.val < decrement a i r
      rw [hr, show decrement a i i = a i - 1 from Function.update_self _ _ _]
      rw [hr] at hz
      omega
    · change r.val + z.val.2.val < decrement a i r
      rw [show decrement a i r = a r from Function.update_of_ne hr _ _]
      exact hz

private def removeCornerEquiv {n : ℕ} (a : Fin n → ℕ)
    (hcap : ∀ j, a j ≤ j.val+n) (i : Fin n) (hi : CanRemove a i) :
    ShapeCell (decrement a i) ≃ {z : ShapeCell a // z ≠ corner a hcap i hi} where
  toFun z := ⟨addCell a i z,(after_iff_ne_corner a hcap i hi _).mp z.property⟩
  invFun z := ⟨z.val.val,(after_iff_ne_corner a hcap i hi _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev TopCell (α : Type*) [Preorder α] := {z : α // ∀ q, z ≤ q → q = z}

private def topCellEquiv {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (hcap : ∀ j, a j ≤ j.val+n) :
    {i : Fin n // CanRemove a i} ≃ TopCell (ShapeCell a) := by
  let findRow (z : TopCell (ShapeCell a)) : {i : Fin n // CanRemove a i} := by
    let i := z.val.val.1.rev
    have hz : i.val + z.val.val.2.val < a i := z.val.property
    refine ⟨i, ?_⟩
    refine ⟨by omega, ?_⟩
    by_contra hbad
    obtain ⟨p,hp,hpa⟩ := badRemovalHasPredecessor a ha i hbad
    let q : ShapeCell a := ⟨(p.rev,z.val.val.2), by
      change p.rev.rev.val + z.val.val.2.val < a p.rev.rev
      rw [Fin.rev_rev]
      omega⟩
    have hrow : z.val.val.1 ≤ p.rev := by
      apply Fin.rev_le_rev.mp
      rw [Fin.rev_rev]
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have he : q = z.val := z.property q ⟨hrow,le_rfl⟩
    have hr : p = i := by
      simpa only [q, Fin.rev_rev, i] using congrArg (fun x : ShapeCell a => x.val.1.rev) he
    rw [hr] at hp
    omega
  refine
    { toFun := fun i => ⟨corner a hcap i.val i.property, fun q hq => corner_maximal a hcap _ _ hq⟩
      invFun := findRow
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    apply Subtype.ext
    change i.val.rev.rev = i.val
    exact Fin.rev_rev _
  · intro z
    let i := findRow z
    have he : z.val.val.1 = i.val.rev := by
      change z.val.val.1 = z.val.val.1.rev.rev
      rw [Fin.rev_rev]
    have hlow : z.val.val.2.val ≤ a i.val - i.val.val - 1 := by
      have hz : i.val.val + z.val.val.2.val < a i.val := z.val.property
      omega
    apply Subtype.ext
    apply z.property
    exact ⟨le_of_eq he, hlow⟩

private abbrev Labelling (d : ℕ) (α : Type*) [Preorder α] :=
  {e : α ≃ Fin d // Monotone e}

private def extendEquiv {α : Type*} [DecidableEq α] {d : ℕ} (c : α)
    (e : {z : α // z ≠ c} ≃ Fin d) : α ≃ Fin (d+1) where
  toFun z := if h : z = c then Fin.last d else (e ⟨z,h⟩).castSucc
  invFun j := if h : j = Fin.last d then c else (e.symm (j.castPred h)).val
  left_inv z := by
    by_cases h : z = c
    · simp [h]
    · simp [h, Fin.castPred_castSucc]
  right_inv j := by
    by_cases h : j = Fin.last d
    · simp [h]
    · simp [h, (e.symm (j.castPred h)).property, Fin.castSucc_castPred]

private theorem extendEquiv_top {α : Type*} [DecidableEq α] {d : ℕ} (c : α)
    (e : {z : α // z ≠ c} ≃ Fin d) : extendEquiv c e c = Fin.last d := by
  simp [extendEquiv]

private theorem extendEquiv_ne {α : Type*} [DecidableEq α] {d : ℕ} (c : α)
    (e : {z : α // z ≠ c} ≃ Fin d) {z : α} (h : z ≠ c) :
    extendEquiv c e z = (e ⟨z,h⟩).castSucc := by
  simp [extendEquiv, h]

private def extendLabelling {α : Type*} [Preorder α] [DecidableEq α] {d : ℕ}
    (c : TopCell α) (e : Labelling d {z : α // z ≠ c.val}) : Labelling (d+1) α := by
  refine ⟨extendEquiv c.val e.val, ?_⟩
  intro x y hxy
  by_cases hx : x = c.val
  · have hy := c.property y (hx ▸ hxy)
    rw [hx, hy]
  · by_cases hy : y = c.val
    · rw [hy, extendEquiv_top]
      exact Fin.le_last _
    · rw [extendEquiv_ne _ _ hx, extendEquiv_ne _ _ hy]
      exact Fin.castSucc_le_castSucc_iff.mpr (e.property (show
        (⟨x,hx⟩ : {z : α // z ≠ c.val}) ≤ ⟨y,hy⟩ from hxy))

private def lastCell {α : Type*} [Preorder α] {d : ℕ} (T : Labelling (d+1) α) :
    TopCell α := by
  refine ⟨T.val.symm (Fin.last d), fun z hz => T.val.injective ?_⟩
  have h := T.property hz
  rw [Equiv.apply_symm_apply] at h ⊢
  exact le_antisymm (Fin.le_last _) h

private def restrictEquiv {α : Type*} {d : ℕ} (e : α ≃ Fin (d+1)) :
    {z : α // z ≠ e.symm (Fin.last d)} ≃ Fin d where
  toFun z := (e z.val).castPred (by
    intro h
    exact z.property (e.injective (h.trans (e.apply_symm_apply _).symm)))
  invFun j := ⟨e.symm j.castSucc, by
    intro h
    exact Fin.castSucc_ne_last j (e.symm.injective h)⟩
  left_inv z := by
    apply Subtype.ext
    simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]
  right_inv j := by
    apply Fin.ext
    change (e (e.symm j.castSucc)).val = j.val
    rw [Equiv.apply_symm_apply]
    rfl

private def restrictLabelling {α : Type*} [Preorder α] {d : ℕ} (T : Labelling (d+1) α) :
    Labelling d {z : α // z ≠ (lastCell T).val} :=
  ⟨restrictEquiv T.val, fun _ _ h => T.property h⟩

private def splitLabelling {α : Type*} [Preorder α] (d : ℕ) :
    Labelling (d+1) α ≃
      Σ c : TopCell α, Labelling d {z : α // z ≠ c.val} := by
  classical
  refine (Equiv.ofBijective (fun h : Σ c : TopCell α, Labelling d {z : α // z ≠ c.val} =>
    extendLabelling h.1 h.2) ⟨?_,?_⟩).symm
  · intro a b hab
    obtain ⟨c,e⟩ := a
    obtain ⟨q,f⟩ := b
    have heq : extendLabelling c e = extendLabelling q f := hab
    have hc : c = q := by
      apply Subtype.ext
      apply (extendLabelling q f).val.injective
      have h1 : (extendLabelling c e).val c.val = Fin.last d := extendEquiv_top _ _
      have h2 : (extendLabelling q f).val q.val = Fin.last d := extendEquiv_top _ _
      rw [← heq] at h2 ⊢
      exact h1.trans h2.symm
    subst q
    congr 1
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.castSucc_inj.mp
    have h := congrArg (fun T : Labelling (d+1) α => T.val x.val) heq
    change extendEquiv c.val e.val x.val = extendEquiv c.val f.val x.val at h
    simpa only [extendEquiv_ne _ _ x.property] using h
  · intro T
    refine ⟨⟨lastCell T, restrictLabelling T⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change extendEquiv (T.val.symm (Fin.last d)) (restrictEquiv T.val) z = T.val z
    by_cases h : z = T.val.symm (Fin.last d)
    · rw [h, extendEquiv_top]
      exact (T.val.apply_symm_apply _).symm
    · rw [extendEquiv_ne _ _ h]
      exact Fin.castSucc_castPred (T.val z) (fun he =>
        h (T.val.injective (he.trans (T.val.apply_symm_apply _).symm)))

private def transferLabelling {α β : Type*} [Preorder α] [Preorder β] (e : α ≃ β)
    (h : Monotone e) (h' : Monotone e.symm) (d : ℕ) : Labelling d α ≃ Labelling d β where
  toFun T := ⟨e.symm.trans T.val, T.property.comp h'⟩
  invFun T := ⟨e.trans T.val, T.property.comp h⟩
  left_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change T.val (e.symm (e z)) = T.val z
    rw [Equiv.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change T.val (e (e.symm z)) = T.val z
    rw [Equiv.apply_symm_apply]

private theorem card_shape_succ {n : ℕ} (d : ℕ) (a : Fin n → ℕ) (ha : StrictMono a)
    (hcap : ∀ j, a j ≤ j.val+n) :
    Nat.card (ShapeTableau (d+1) a) =
      ∑ i, if CanRemove a i then Nat.card (ShapeTableau d (decrement a i)) else 0 := by
  classical
  let e := topCellEquiv a ha hcap
  let E : (Σ i : {i : Fin n // CanRemove a i}, ShapeTableau d (decrement a i.val)) ≃
      Σ c : TopCell (ShapeCell a), Labelling d {z : ShapeCell a // z ≠ c.val} :=
    Equiv.sigmaCongr e (fun i => transferLabelling (removeCornerEquiv a hcap i.val i.property)
      (fun _ _ h => h) (fun _ _ h => h) d)
  change Nat.card (Labelling (d+1) (ShapeCell a)) = _
  rw [Nat.card_congr ((splitLabelling d).trans E.symm), Nat.card_sigma, ← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=CanRemove a)
      (fun i => Nat.card (ShapeTableau d (decrement a i))))

private theorem card_shape_staircase (n : ℕ) :
    Nat.card (ShapeTableau 0 (fun i : Fin n => i.val)) = 1 := by
  have hempty (z : ShapeCell (fun i : Fin n => i.val)) : False := by
    have h : z.val.1.rev.val + z.val.2.val < z.val.1.rev.val := z.property
    omega
  let E : ShapeCell (fun i : Fin n => i.val) ≃ Fin 0 :=
    { toFun := fun z => (hempty z).elim
      invFun := Fin.elim0
      left_inv := fun z => (hempty z).elim
      right_inv := fun i => Fin.elim0 i }
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨E,fun z _ _ => (hempty z).elim⟩, fun T => ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact (hempty z).elim

theorem card_shape_histories {n d : ℕ} (a : Fin n → ℕ) (ha : StrictMono a)
    (hcap : ∀ j, a j ≤ j.val+n) (hs : (∑ i, a i) = d + ∑ i : Fin n, i.val) :
    Nat.card (ShapeTableau d a) = Nat.card (History d a) := by
  induction d generalizing a with
  | zero =>
      have he : a = fun i => i.val := by
        funext i
        exact (eq_at_of_sum _ _ (state_ge_index a ha) (by simpa using hs.symm) i).symm
      subst a
      rw [card_shape_staircase, card_history_staircase]
  | succ d ih =>
      rw [card_shape_succ d a ha hcap, card_history_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : CanRemove a i
      · rw [if_pos hi, if_pos hi]
        apply ih _ hi.2 (fun j => (decrement_le a i j).trans (hcap j))
        have hdec := sum_decrement a i hi.1
        omega
      · rw [if_neg hi, if_neg hi]

private def squareShapeEquiv (n : ℕ) :
    ShapeCell (fun i : Fin n => n+i.val) ≃ Cell n where
  toFun := Subtype.val
  invFun z := ⟨z,by
    change z.1.rev.val + z.2.val < n + z.1.rev.val
    have h := z.2.isLt
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counting tableaux by successive removal of the cell with largest label. -/
theorem rectangular_tableau_count (n : ℕ) :
    (Nat.card (Tableau n) : ℚ) =
      (Nat.factorial (n*n) : ℚ) * (factorialMatrix (fun i : Fin n => n+i.val)).det := by
  let E : ShapeTableau (n*n) (fun i : Fin n => n+i.val) ≃ Tableau n :=
    transferLabelling (squareShapeEquiv n) (fun _ _ h => h) (fun _ _ h => h) (n*n)
  rw [← Nat.card_congr E, card_shape_histories]
  · exact rectangular_history_count n
  · exact fun _ _ h => Nat.add_lt_add_left h n
  · intro i
    exact (Nat.add_comm n i.val).le
  · simp [Finset.sum_add_distrib]

end SquareTableauCorrespondence

/-- The A079402 product formula, including the empty square. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a079402.main := by
  intro n
  exact SquareTableauCorrespondence.square_product_of_tableau_det n
    (SquareTableauCorrespondence.rectangular_tableau_count n)
