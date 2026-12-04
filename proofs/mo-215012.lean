import OMAStatements.S_mo_215012
import Mathlib

/-!
The same sample has no information about the hidden coordinate when
none of the Bernoulli trials succeeds. Averaging the probability of
retaining a coordinate gives the bound for every randomized rule.

Source: https://mathoverflow.net/questions/215012
The two-coordinate counterexample in the discussion is due to usul.
-/

namespace OMA.S_mo_215012

open Finset
open scoped BigOperators

private theorem avg_const (p c : ℝ) : avg p (fun _ => c) = c := by
  unfold avg
  ring

private theorem variance_const (p c : ℝ) : variance p (fun _ => c) = 0 := by
  simp [variance, avg_const]

private theorem avg_nonneg_of_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {x : Bool → ℝ} (hx : ∀ b, 0 ≤ x b) : 0 ≤ avg p x := by
  unfold avg
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (hx false)) (mul_nonneg hp (hx true))

private theorem avg_spike {p : ℝ} (hp : 0 < p) :
    avg p (fun b => if b then 2 / p else 0) = 2 := by
  simp only [avg, Bool.false_eq_true, if_false, if_true, mul_zero, zero_add]
  field_simp

private theorem variance_spike {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    variance p (fun b => if b then 2 / p else 0) ≤ (100 / p + 2) ^ 2 / 100 := by
  have hv : variance p (fun b => if b then 2 / p else 0) = 4 * (1 - p) / p := by
    rw [variance, avg_spike hp]
    simp only [Bool.false_eq_true, if_false, if_true]
    field_simp [hp.ne']
    ring
  have hm : (1 - p) * p ≤ 1 :=
    mul_le_one₀ (by linarith) (by positivity) hp1
  rw [hv]
  apply (div_le_iff₀ hp).2
  field_simp [hp.ne']
  nlinarith [sq_nonneg p]

private theorem anchor_large {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    100 ≤ 100 / p := by
  apply (le_div_iff₀ hp).2
  linarith

private theorem spike_large {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    2 ≤ 2 / p := by
  apply (le_div_iff₀ hp).2
  linarith

private theorem one_random_independent {I : Type*} [Fintype I] {p : ℝ}
    (X : I → Bool → ℝ) (j : I) (hx : ∀ i ≠ j, X i false = X i true) :
    independent p X := by
  classical
  intro E
  have hconst (i : I) (hi : i ≠ j) (b : Bool) : X i b = X i false := by
    cases b
    · rfl
    · exact (hx i hi).symm
  by_cases hall : ∀ i ≠ j, X i false ∈ E i
  · have hiff (b : Bool) : (∀ i, X i b ∈ E i) ↔ X j b ∈ E j := by
      refine ⟨fun h => h j, fun hj i => ?_⟩
      by_cases hi : i = j
      · simpa [hi] using hj
      · rw [hconst i hi b]
        exact hall i hi
    simp_rw [hiff]
    rw [Finset.prod_eq_single j]
    · intro i _ hi
      have hc : (fun b => if X i b ∈ E i then (1 : ℝ) else 0) = fun _ => 1 := by
        funext b
        simp [hconst i hi b, hall i hi]
      rw [hc, avg_const]
    · simp
  · push Not at hall
    obtain ⟨i, hij, hi⟩ := hall
    have hnone (b : Bool) : ¬ ∀ l, X l b ∈ E l := by
      intro h
      exact hi (hconst i hij b ▸ h i)
    have hzero : avg p (fun b => if X i b ∈ E i then (1 : ℝ) else 0) = 0 := by
      simp [hconst i hij true, hi, avg]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [hnone, avg]

private theorem fixed_anchor (p : ℝ) : fixedFive p 0 = fun _ => 100 / p := by
  funext b
  simp [fixedFive]

private theorem fixed_spike (p : ℝ) : fixedFive p 1 = fun b => if b then 2 / p else 0 := by
  funext b
  simp [fixedFive]

private theorem fixed_other (p : ℝ) (i : Fin 5) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    fixedFive p i = fun _ => 1 / 4 := by
  funext b
  simp [fixedFive, h0, h1]

private theorem fixed_nonneg {p : ℝ} (hp : 0 < p) (i : Fin 5) (b : Bool) :
    0 ≤ fixedFive p i b := by
  unfold fixedFive
  split_ifs <;> positivity

private theorem fixed_valid {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    valid p (fixedFive p) ({0, 1} : Finset (Fin 5)) := by
  classical
  have hc : ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} := by decide
  have hm : (∑ i ∈ ({0, 1} : Finset (Fin 5)), avg p (fixedFive p i)) =
      100 / p + 2 := by
    simp [fixed_anchor, fixed_spike, avg_const, avg_spike hp]
  have hv : (∑ i ∈ ({0, 1} : Finset (Fin 5)), variance p (fixedFive p i)) =
      variance p (fun b => if b then 2 / p else 0) := by
    simp [fixed_anchor, fixed_spike, variance_const]
  have c2 := fixed_other p 2 (by decide) (by decide)
  have c3 := fixed_other p 3 (by decide) (by decide)
  have c4 := fixed_other p 4 (by decide) (by decide)
  refine ⟨fixed_nonneg hp, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    linarith [anchor_large hp hp1]
  · have h2 : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) := by decide
    have h34 : (3 : Fin 5) ≠ 4 := by decide
    rw [hc, Finset.sum_insert h2, Finset.sum_pair h34, c2, c3, c4]
    norm_num [avg_const]
  · rw [hm, hv]
    exact variance_spike hp hp1
  · rw [hc]
    norm_num [Finset.sum_insert, Finset.sum_pair, c2, c3, c4, variance_const]

private theorem fixed_residual {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool)
    (T : Finset (Fin 5)) (ht : IsTopFour (fun i => fixedFive p i b) T) :
    residual p (fixedFive p) T < 2 ↔ b = true := by
  classical
  have hcomp : Tᶜ.card = 1 := by simp [Finset.card_compl, ht.1]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp
  have hjT : j ∉ T := Finset.mem_compl.mp (hj.symm ▸ Finset.mem_singleton_self j)
  have hRest : residual p (fixedFive p) T = avg p (fixedFive p j) := by
    simp [residual, hj]
  have hOtherMem (i : Fin 5) (hi : i ≠ j) : i ∈ T := by
    by_contra hn
    have hm := Finset.mem_compl.mpr hn
    rw [hj, Finset.mem_singleton] at hm
    exact hi hm
  cases b
  · have hj1 : j = 1 := by
      by_contra hne
      have hmem : (1 : Fin 5) ∈ T := hOtherMem 1 (Ne.symm hne)
      have horder := ht.2 1 hmem j hjT
      change fixedFive p j false ≤ fixedFive p 1 false at horder
      rw [fixed_spike] at horder
      change fixedFive p j false ≤ 0 at horder
      by_cases h0 : j = 0
      · rw [h0, fixed_anchor] at horder
        linarith [anchor_large hp hp1]
      · rw [fixed_other p j h0 hne] at horder
        norm_num at horder
    rw [hRest, hj1, fixed_spike, avg_spike hp]
    norm_num
  · have hj0 : j ≠ 0 := by
      intro hz
      have hmem : (2 : Fin 5) ∈ T := hOtherMem 2 (by rw [hz]; decide)
      have horder := ht.2 2 hmem j hjT
      change fixedFive p j true ≤ fixedFive p 2 true at horder
      rw [hz, fixed_anchor, fixed_other p 2 (by decide) (by decide)] at horder
      linarith [anchor_large hp hp1]
    have hj1 : j ≠ 1 := by
      intro hz
      have hmem : (2 : Fin 5) ∈ T := hOtherMem 2 (by rw [hz]; decide)
      have horder := ht.2 2 hmem j hjT
      change fixedFive p j true ≤ fixedFive p 2 true at horder
      rw [hz, fixed_spike, fixed_other p 2 (by decide) (by decide)] at horder
      change 2 / p ≤ 1 / 4 at horder
      linarith [spike_large hp hp1]
    rw [hRest, fixed_other p j hj0 hj1, avg_const]
    norm_num

private theorem fixed_conclusion (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    independent p (fixedFive p) ∧ valid p (fixedFive p) {0, 1} ∧
    ∀ select : Bool → Finset (Fin 5),
      (∀ b, IsTopFour (fun i => fixedFive p i b) (select b)) →
      (∑ b : Bool, if residual p (fixedFive p) (select b) < 2 then bern p b else 0) = p := by
  refine ⟨one_random_independent (fixedFive p) 1 ?_, fixed_valid hp hp1, ?_⟩
  · intro i hi
    by_cases hz : i = 0
    · simp [hz, fixed_anchor]
    · simp [fixed_other p i hz hi]
  · intro select ht
    simp_rw [fun b => fixed_residual hp hp1 b (select b) (ht b)]
    simp [bern]

private theorem family_at_j {K : ℕ} (p : ℝ) (j : Fin K) :
    family p j (some j) = fun b => if b then 2 / p else 0 := by
  funext b
  simp [family]

private theorem family_other {K : ℕ} (p : ℝ) (j : Fin K)
    (i : Option (Fin K)) (hi : i ≠ some j) :
    family p j i = fun _ => if i = none then 100 / p else 0 := by
  funext b
  cases i with
  | none => simp [family]
  | some i =>
    have hne : i ≠ j := fun eq => hi (congrArg some eq)
    simp [family, hne]

private theorem family_nonneg {K : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin K)
    (i : Option (Fin K)) (b : Bool) : 0 ≤ family p j i b := by
  cases i with
  | none =>
    change 0 ≤ 100 / p
    positivity
  | some i =>
    simp only [family]
    split_ifs <;> positivity

private theorem family_moments {K : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (j : Fin K) :
    independent p (family p j) ∧ valid p (family p j) {none, some j} := by
  classical
  have hanchor : family p j none = fun _ => 100 / p := rfl
  have hspike := family_at_j p j
  have heq : (∑ i ∈ ({none, some j} : Finset (Option (Fin K))), avg p (family p j i)) =
      100 / p + 2 := by
    simp [hanchor, hspike, avg_const, avg_spike hp]
  have hvar : (∑ i ∈ ({none, some j} : Finset (Option (Fin K))), variance p (family p j i)) =
      variance p (fun b => if b then 2 / p else 0) := by
    simp [hanchor, hspike, variance_const]
  have hzero (i : Option (Fin K)) (hi : i ∈ ({none, some j} : Finset (Option (Fin K)))ᶜ) :
      family p j i = fun _ => 0 := by
    have hd : i ≠ none ∧ i ≠ some j := by simpa using hi
    simpa [hd.1] using family_other p j i hd.2
  refine ⟨one_random_independent (family p j) (some j) ?_, ?_⟩
  · intro i hi
    rw [family_other p j i hi]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact family_nonneg hp j
    · rw [heq]
      linarith [anchor_large hp hp1]
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi
        simp [hzero i hi, avg_const]
    · rw [heq, hvar]
      exact variance_spike hp hp1
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi
        simp [hzero i hi, variance_const]

private theorem residual_forces_selection {K : ℕ} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (j : Fin K) (T : Finset (Option (Fin K)))
    (h : residual p (family p j) T < 2) : some j ∈ T := by
  classical
  by_contra hn
  have hm : some j ∈ Tᶜ := Finset.mem_compl.mpr hn
  have hle : avg p (family p j (some j)) ≤ residual p (family p j) T :=
    Finset.single_le_sum (fun i _ => avg_nonneg_of_nonneg hp.le hp1 (family_nonneg hp j i)) hm
  rw [family_at_j, avg_spike hp] at hle
  exact (not_le_of_gt h) hle

private noncomputable def zeroObservations (p : ℝ) (r K : ℕ) :
    Fin r → Option (Fin K) → ℝ :=
  fun _ i => if i = none then 100 / p else 0

private noncomputable def retainChance {r K : ℕ} (p : ℝ) (d : Rule r K) (j : Fin K) : ℝ :=
  ∑ T : Finset (Option (Fin K)),
    if some j ∈ T then d (zeroObservations p r K) T else 0

private theorem retain_nonneg {r K : ℕ} {p : ℝ} (d : Rule r K) (hd : validRule d) (j : Fin K) :
    0 ≤ retainChance p d j := by
  unfold retainChance
  exact Finset.sum_nonneg fun T _ => by split_ifs <;> (first | exact hd.1 _ _ | exact le_rfl)

private theorem retain_sum_le {r K : ℕ} {p : ℝ} (d : Rule r K) (hd : validRule d) :
    (∑ j : Fin K, retainChance p d j) ≤ 4 := by
  classical
  let Z := zeroObservations p r K
  unfold retainChance
  change (∑ j : Fin K, ∑ T : Finset (Option (Fin K)), if some j ∈ T then d Z T else 0) ≤ 4
  rw [Finset.sum_comm]
  calc
    (∑ T : Finset (Option (Fin K)), ∑ j : Fin K, if some j ∈ T then d Z T else 0)
        ≤ ∑ T : Finset (Option (Fin K)), 4 * d Z T := by
      refine Finset.sum_le_sum fun T _ => ?_
      by_cases hc : 4 < T.card
      · simp [hd.2.2 Z T hc]
      · let J := (Finset.univ : Finset (Fin K)).filter (fun j => some j ∈ T)
        have hJ : J.card ≤ T.card := by
          calc
            J.card = (J.image some).card :=
              (Finset.card_image_of_injective J (Option.some_injective (Fin K))).symm
            _ ≤ T.card := Finset.card_le_card (by
              intro i hi
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
              exact (Finset.mem_filter.mp hj).2)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ.trans (Nat.le_of_not_gt hc)) (hd.1 Z T)
    _ = 4 := by rw [← Finset.mul_sum, hd.2.1, mul_one]

private theorem exists_small_retain {r K : ℕ} {p : ℝ} (hK : 0 < K) (d : Rule r K)
    (hd : validRule d) : ∃ j : Fin K, retainChance p d j ≤ 4 / (K : ℝ) := by
  classical
  by_contra hn
  push Not at hn
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hlt : (∑ _j : Fin K, (4 / (K : ℝ))) < ∑ j : Fin K, retainChance p d j :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => hn j)
  have hfour : (∑ _j : Fin K, (4 / (K : ℝ))) = 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  rw [hfour] at hlt
  exact (not_lt_of_ge (retain_sum_le d hd)) hlt

private theorem bern_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bern p b := by
  cases b <;> simp [bern, sub_nonneg.mpr hp1, hp.le]

private theorem probability_all_false {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (r : ℕ) :
    1 - (1 - p) ^ r ≤ (r : ℝ) * p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    have hq : (1 - p) ^ r ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
    have hqp : (1 - p) ^ r * p ≤ p := by
      simpa using mul_le_mul_of_nonneg_right hq hp.le
    nlinarith

private theorem bound_success {r K : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (d : Rule r K) (hd : validRule d) (j : Fin K) :
    success d p (family p j) ≤ (r : ℝ) * p + retainChance p d j := by
  classical
  let zeroBits : Fin r → Bool := fun _ => false
  let W (bits : Fin r → Bool) := ∏ t, bern p (bits t)
  let Obs (bits : Fin r → Bool) (t : Fin r) (i : Option (Fin K)) := family p j i (bits t)
  let Win (bits : Fin r → Bool) :=
    ∑ T : Finset (Option (Fin K)), if residual p (family p j) T < 2 then d (Obs bits) T else 0
  have hweights : (∑ bits : Fin r → Bool, W bits) = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum]
    simp [bern]
  have hz : W zeroBits = (1 - p) ^ r := by simp [W, zeroBits, bern]
  have hW (bits : Fin r → Bool) : 0 ≤ W bits :=
    Finset.prod_nonneg fun t _ => bern_nonneg hp hp1 (bits t)
  have hObs : Obs zeroBits = zeroObservations p r K := by
    funext t i
    cases i <;> simp [Obs, zeroBits, zeroObservations, family]
  have hWin (bits : Fin r → Bool) : Win bits ≤ 1 := by
    calc
      Win bits ≤ ∑ T, d (Obs bits) T := by
        refine Finset.sum_le_sum fun T _ => ?_
        change (if residual p (family p j) T < 2 then d (Obs bits) T else 0) ≤ _
        split_ifs
        · exact le_rfl
        · exact hd.1 _ _
      _ = 1 := hd.2.1 _
  have hzeroWin : Win zeroBits ≤ retainChance p d j := by
    unfold Win retainChance
    rw [hObs]
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases h : residual p (family p j) T < 2
    · simp [h, residual_forces_selection hp hp1 j T h]
    · simp only [h, if_false]
      split_ifs
      · exact hd.1 _ _
      · exact le_rfl
  let R := (Finset.univ : Finset (Fin r → Bool)).erase zeroBits
  have hRest : (∑ bits ∈ R, W bits) = 1 - W zeroBits := by
    have ht := Finset.sum_erase_add (Finset.univ : Finset (Fin r → Bool)) W
      (Finset.mem_univ zeroBits)
    change (∑ bits ∈ R, W bits) + W zeroBits = ∑ bits, W bits at ht
    linarith
  change (∑ bits : Fin r → Bool, W bits * Win bits) ≤ _
  calc
    (∑ bits : Fin r → Bool, W bits * Win bits)
        = (∑ bits ∈ R, W bits * Win bits) + W zeroBits * Win zeroBits :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ zeroBits)).symm
    _ ≤ (∑ bits ∈ R, W bits) + W zeroBits * retainChance p d j := by
      apply add_le_add
      · exact Finset.sum_le_sum fun bits _ => by
          simpa using mul_le_mul_of_nonneg_left (hWin bits) (hW bits)
      · exact mul_le_mul_of_nonneg_left hzeroWin (hW zeroBits)
    _ ≤ (r : ℝ) * p + retainChance p d j := by
      rw [hRest, hz]
      apply add_le_add (probability_all_false hp hp1 r)
      have hb : (1 - p) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
      simpa using mul_le_mul_of_nonneg_right hb (retain_nonneg d hd j)

private theorem general_conclusion (K r : ℕ) (p : ℝ) (hK : 0 < K) (hp : 0 < p)
    (hp1 : p ≤ 1) (d : Rule r K) (hd : validRule d) :
    ∃ j : Fin K, independent p (family p j) ∧ valid p (family p j) {none, some j} ∧
      success d p (family p j) ≤ (r : ℝ) * p + 4 / (K : ℝ) := by
  obtain ⟨j, hj⟩ := exists_small_retain (p := p) hK d hd
  exact ⟨j, (family_moments hp hp1 j).1, (family_moments hp hp1 j).2,
    (bound_success hp hp1 d hd j).trans (add_le_add le_rfl hj)⟩

private theorem prove_claim : type_of% @OMA.S_mo_215012.main := by
  refine ⟨fixed_conclusion, general_conclusion, ?_⟩
  intro r ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  let p : ℝ := min (1 / 2) (ε / (4 * ((r : ℝ) + 1)))
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  have hp1 : p ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hpε : (r : ℝ) * p ≤ ε / 4 := by
    calc
      (r : ℝ) * p ≤ ((r : ℝ) + 1) * p :=
        mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ ≤ ((r : ℝ) + 1) * (ε / (4 * ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by
        have hn : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hKε : 4 / (K : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hKpos).2
    have ht := (div_lt_iff₀ hε).mp hK
    nlinarith
  refine ⟨K, p, hKnat, hp, hp1, fun d hd => ?_⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := general_conclusion K r p hKnat hp hp1 d hd
  exact ⟨j, h₁, h₂, by linarith⟩

end OMA.S_mo_215012

theorem OMA.solution : type_of% @OMA.S_mo_215012.main :=
  OMA.S_mo_215012.prove_claim
