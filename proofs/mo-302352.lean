import OMAStatements.S_mo_302352
import Mathlib

open scoped Topology
open Filter Set MeasureTheory Polynomial
open OMA.S_mo_302352

-- Each quadratic factor multiplies a uniform bound on the coefficients by at most four.
private theorem coeff_mul_X_bound (p : ℝ[X]) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ k, |p.coeff k| ≤ M) (n k : ℕ) :
    |(p * X ^ n).coeff k| ≤ M := by
  rw [coeff_mul_X_pow']
  split
  · exact hp _
  · simpa using hM

private theorem coeff_quad_bound (p : ℝ[X]) (M x : ℝ) (hM : 0 ≤ M) (hx : |x| ≤ 2)
    (hp : ∀ k, |p.coeff k| ≤ M) (k : ℕ) :
    |(p * (X ^ 2 - C x * X + 1)).coeff k| ≤ 4 * M := by
  have hm : ∀ n, |(p * C x).coeff n| ≤ 2 * M := by
    intro n
    rw [coeff_mul_C, abs_mul]
    simpa only [mul_comm (2 : ℝ)] using
      mul_le_mul (hp n) hx (abs_nonneg _) hM
  have hm1 := coeff_mul_X_bound (p * C x) (2 * M) (by positivity) hm 1 k
  rw [pow_one] at hm1
  rw [mul_add, mul_sub, mul_assoc p (C x) X |>.symm, mul_one, coeff_add, coeff_sub]
  calc
    _ ≤ |(p * X ^ 2).coeff k - (p * C x * X).coeff k| + |p.coeff k| := abs_add_le _ _
    _ ≤ (|(p * X ^ 2).coeff k| + |(p * C x * X).coeff k|) + |p.coeff k| := by
      gcongr
      exact abs_sub_le _ 0 _ |>.trans_eq (by simp)
    _ ≤ 4 * M := by
      linarith [coeff_mul_X_bound p M hM hp 2 k, hp k]

private theorem coeff_prod_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i, |u i| ≤ 2) (k : ℕ) :
    |(∏ i ∈ s, (X ^ 2 - C (u i) * X + 1 : ℝ[X])).coeff k| ≤ (4 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ' (4 : ℝ) s.card,
      mul_comm (X ^ 2 - C (u i) * X + 1 : ℝ[X])]
    exact coeff_quad_bound (∏ j ∈ s, (X ^ 2 - C (u j) * X + 1 : ℝ[X]))
      ((4 : ℝ) ^ s.card) (u i) (by positivity) (hu i) ih k

private theorem body_abs_bound (n : ℕ) {x : Fin n → ℝ} (hx : x ∈ body n) (i : Fin n) :
    |x i| ≤ (4 : ℝ) ^ n := by
  obtain ⟨u, hu, rfl⟩ := hx
  unfold coeffVector
  simpa only [Finset.card_univ, Fintype.card_fin] using
    coeff_prod_bound Finset.univ u (fun j => abs_le.mpr (hu j)) (2 * n - (i.val + 1))

-- The floor and ceiling formulas control both sides of the interval counting error.
private theorem int_card_distance (l r : ℝ) (hlr : l ≤ r) :
    |((Finset.Icc ⌈l⌉ ⌊r⌋).card : ℝ) - (r - l)| ≤ 1 := by
  have hfl := Int.floor_le r
  have hcl := Int.le_ceil l
  have hfu := Int.sub_one_lt_floor r
  have hcu := Int.ceil_lt_add_one l
  rw [Int.card_Icc, abs_sub_le_iff]
  by_cases h : 0 ≤ ⌊r⌋ + 1 - ⌈l⌉
  · have hcast : ((⌊r⌋ + 1 - ⌈l⌉).toNat : ℝ) =
        (⌊r⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hcast]
    constructor <;> linarith
  · have hn : (⌊r⌋ + 1 - ⌈l⌉).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hn, Nat.cast_zero]
    constructor
    · linarith
    · have hcast : (⌊r⌋ : ℝ) + 1 ≤ (⌈l⌉ : ℝ) := by exact_mod_cast (show ⌊r⌋ + 1 ≤ ⌈l⌉ by omega)
      linarith

private noncomputable def coordInterval (B a h : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(-B - a) / h⌉ ⌊(B - a) / h⌋

private theorem mem_coordInterval {B a h : ℝ} {z : ℤ} (hh : 0 < h) :
    z ∈ coordInterval B a h ↔ -B ≤ a + z * h ∧ a + z * h ≤ B := by
  rw [coordInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hh,
    le_div_iff₀ hh]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

private theorem coord_card {B a h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) :
    |((coordInterval B a h).card : ℝ) * h - 2 * B| ≤ h := by
  have hle : (-B - a) / h ≤ (B - a) / h := by gcongr; linarith
  have hd := int_card_distance ((-B - a) / h) ((B - a) / h) hle
  change |((coordInterval B a h).card : ℝ) - ((B - a) / h - (-B - a) / h)| ≤ 1 at hd
  rw [abs_sub_le_iff] at hd ⊢
  have he : ((B - a) / h - (-B - a) / h) * h = 2 * B := by
    field_simp
    ring
  constructor
  · have ht := mul_le_mul_of_nonneg_right hd.1 hh.le
    rw [sub_mul, he, one_mul] at ht
    exact ht
  · have ht := mul_le_mul_of_nonneg_right hd.2 hh.le
    rw [sub_mul, he, one_mul] at ht
    exact ht

private noncomputable def gridBox (n : ℕ) (a h : Fin n → ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin n => coordInterval ((4 : ℝ) ^ n) (a i) (h i)

private theorem grid_subset_box (n : ℕ) (a h : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    gridPoints (body n) a h ⊆ (↑(gridBox n a h) : Set (Fin n → ℤ)) := by
  intro z hz
  change (fun i => a i + (z i : ℝ) * h i) ∈ body n at hz
  change z ∈ gridBox n a h
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_coordInterval (hh i)]
  exact abs_le.mp (body_abs_bound n hz i)

private theorem grid_card_bound (n : ℕ) (a h : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    ((gridPoints (body n) a h).ncard : ℝ) * (∏ i, h i) ≤
      ∏ i, (h i + 2 * (4 : ℝ) ^ n) := by
  have hcard := Set.ncard_le_ncard (grid_subset_box n a h hh) (gridBox n a h).finite_toSet
  rw [Set.ncard_coe_finset, gridBox, Fintype.card_piFinset] at hcard
  have hreal : ((gridPoints (body n) a h).ncard : ℝ) ≤
      ∏ i, ((coordInterval ((4 : ℝ) ^ n) (a i) (h i)).card : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ (∏ i, ((coordInterval ((4 : ℝ) ^ n) (a i) (h i)).card : ℝ)) * (∏ i, h i) :=
      mul_le_mul_of_nonneg_right hreal (Finset.prod_nonneg fun i _ => (hh i).le)
    _ = ∏ i, ((coordInterval ((4 : ℝ) ^ n) (a i) (h i)).card : ℝ) * h i :=
      Finset.prod_mul_distrib.symm
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i _
        exact mul_nonneg (Nat.cast_nonneg _) (hh i).le
      · intro i _
        have hd := (abs_sub_le_iff.mp (coord_card (B := (4 : ℝ) ^ n) (a := a i)
          (by positivity) (hh i))).1
        linarith

private theorem body_one :
    body 1 = Set.Icc (fun _ : Fin 1 => (-2 : ℝ)) (fun _ => 2) := by
  have hcoeff (u : Fin 1 → ℝ) (i : Fin 1) : coeffVector 1 u i = -u i := by
    fin_cases i
    norm_num [coeffVector, Fin.prod_univ_one, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    constructor <;> intro i
    · rw [hcoeff]
      exact neg_le_neg (hu i).2
    · rw [hcoeff]
      linarith [(hu i).1]
  · intro hx
    refine ⟨fun i => -x i, fun i => ⟨?_, ?_⟩, ?_⟩
    · linarith [hx.2 i]
    · linarith [hx.1 i]
    · funext i
      rw [hcoeff]
      exact neg_neg _

private theorem mesh_pos {m : ℕ} {h : Fin (m + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    0 < mesh h :=
  (hh 0).trans_le (Finset.le_sup' h (Finset.mem_univ 0))

private theorem mesh_const (m : ℕ) (D : ℝ) :
    mesh (fun _ : Fin (m + 1) => D) = D :=
  Finset.sup'_const Finset.univ_nonempty D

private theorem discrepancy_one (a h : Fin 1 → ℝ) (hh : ∀ i, 0 < h i) :
    discrepancy (body 1) a h ≤ 1 := by
  have hmesh : mesh h = h 0 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rw [Fin.eq_zero i]
    · exact Finset.le_sup' h (Finset.mem_univ _)
  have hvol : (volume (body 1)).toReal = 4 := by
    rw [body_one, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
    norm_num [Fin.prod_univ_one]
  have hgrid : (gridPoints (body 1) a h).ncard = (coordInterval 2 (a 0) (h 0)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun z _ => z 0) ?_ ?_ ?_
    · intro z hz
      change (fun i => a i + (z i : ℝ) * h i) ∈ body 1 at hz
      rw [body_one] at hz
      exact (mem_coordInterval (hh 0)).mpr ⟨hz.1 0, hz.2 0⟩
    · intro z _ w _ hz
      funext i
      rw [Fin.eq_zero i]
      exact hz
    · intro z hz
      rw [Finset.mem_coe, mem_coordInterval (hh 0)] at hz
      refine ⟨fun _ => z, ?_, rfl⟩
      change (fun i => a i + (z : ℝ) * h i) ∈ body 1
      rw [body_one]
      constructor <;> intro i <;> rw [Fin.eq_zero i]
      · exact hz.1
      · exact hz.2
  rw [discrepancy, hgrid, Fin.prod_univ_one, hvol, hmesh, div_le_iff₀ (hh 0), one_mul]
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using coord_card (B := 2) (a := a 0) (by norm_num) (hh 0)

-- The polynomial part of ((t + b)^n - b^n) / t is monotone for nonnegative t.
private def binomQuot (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => (t + b) * binomQuot b n t + b ^ n

private theorem binomQuot_eq (b t : ℝ) (n : ℕ) :
    (t + b) ^ n = t * binomQuot b n t + b ^ n := by
  induction n with
  | zero => simp [binomQuot]
  | succ n ih =>
    rw [pow_succ (t + b) n, pow_succ b n, ih, binomQuot]
    ring

private theorem binomQuot_nonneg {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ binomQuot b n t := by
  induction n with
  | zero => simp [binomQuot]
  | succ n ih =>
    simp only [binomQuot]
    exact add_nonneg (mul_nonneg (add_nonneg ht hb) ih) (pow_nonneg hb n)

private theorem binomQuot_mono {b t u : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htu : t ≤ u)
    (n : ℕ) : binomQuot b n t ≤ binomQuot b n u := by
  induction n with
  | zero => simp [binomQuot]
  | succ n ih =>
    simp only [binomQuot, add_le_add_iff_right]
    exact mul_le_mul (add_le_add_left htu b) ih (binomQuot_nonneg hb ht n)
      (add_nonneg (ht.trans htu) hb)

private theorem quot_le_bound {b t u : ℝ} (hb : 0 ≤ b) (ht : 1 ≤ t) (htu : t ≤ u) (n : ℕ) :
    (t + b) ^ n / t ≤ (u + b) ^ n / u + b ^ n := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hu' : 0 < u := ht'.trans_le htu
  have hform (s : ℝ) (hs : 0 < s) :
      (s + b) ^ n / s = binomQuot b n s + b ^ n / s := by
    rw [binomQuot_eq, add_div, mul_comm s, mul_div_cancel_right₀ _ hs.ne']
  rw [hform t ht', hform u hu']
  have h₁ := binomQuot_mono hb ht'.le htu n
  have h₂ : b ^ n / t ≤ b ^ n := (div_le_iff₀ ht').mpr (le_mul_of_one_le_right (pow_nonneg hb n) ht)
  have h₃ : 0 ≤ b ^ n / u := div_nonneg (pow_nonneg hb n) hu'.le
  linarith

private theorem all_errors_bounded (m : ℕ) (A : ℝ) (hA : A ∈ upperBounds (errors (body (m+1)) 1))
    (D : ℝ) : explicitBound m A D ∈ upperBounds (errors (body (m+1)) D) := by
  have hApos : 0 ≤ A := hA (Set.mem_insert _ _)
  intro e he
  have hmax : A ≤ explicitBound m A D := le_max_left _ _
  rcases he with he | ⟨a, h, hh, hmesh, he⟩
  · exact he.le.trans (hApos.trans hmax)
  rw [he]
  by_cases ht : mesh h ≤ 1
  · exact (hA (Or.inr ⟨a, h, hh, ht, rfl⟩)).trans hmax
  · let b : ℝ := 2 * (4 : ℝ) ^ (m+1)
    let v : ℝ := (volume (body (m+1))).toReal
    let t : ℝ := mesh h
    have hb : 0 ≤ b := by positivity
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    have ht' : 1 ≤ t := (lt_of_not_ge ht).le
    have htpos : 0 < t := zero_lt_one.trans_le ht'
    have htv : t ≤ max 1 D := hmesh.trans (le_max_right _ _)
    have hprod : ((gridPoints (body (m+1)) a h).ncard : ℝ) * (∏ i, h i) ≤
        (t + b) ^ (m+1) := by
      refine (grid_card_bound (m+1) a h hh).trans ?_
      calc
        _ ≤ ∏ _ : Fin (m+1), (t + b) := by
          apply Finset.prod_le_prod
          · intro i _
            exact add_nonneg (hh i).le hb
          · intro i _
            exact add_le_add_left (Finset.le_sup' h (Finset.mem_univ i)) b
        _ = _ := by simp
    have hnonneg : 0 ≤ ((gridPoints (body (m+1)) a h).ncard : ℝ) * (∏ i, h i) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hh i).le)
    have hdiff : |((gridPoints (body (m+1)) a h).ncard : ℝ) * (∏ i, h i) - v| ≤
        (t + b) ^ (m+1) + v := by
      rw [abs_sub_le_iff]
      have hp : 0 ≤ (t + b) ^ (m+1) := pow_nonneg (add_nonneg htpos.le hb) _
      constructor <;> linarith
    change |((gridPoints (body (m+1)) a h).ncard : ℝ) * (∏ i, h i) - v| / t ≤ _
    calc
      _ ≤ ((t + b) ^ (m+1) + v) / t := div_le_div_of_nonneg_right hdiff htpos.le
      _ ≤ (max 1 D + b) ^ (m+1) / max 1 D + b ^ (m+1) + v := by
        rw [add_div]
        exact add_le_add (quot_le_bound hb ht' htv (m+1))
          ((div_le_iff₀ htpos).mpr (le_mul_of_one_le_right hv ht'))
      _ ≤ _ := le_max_right _ _

private theorem best_lub (m : ℕ) (A : ℝ)
    (hA : A ∈ upperBounds (errors (body (m+1)) 1)) (D : ℝ) :
    IsLUB (errors (body (m+1)) D) (best (body (m+1)) D) :=
  isLUB_csSup ⟨0, Set.mem_insert _ _⟩ ⟨_, all_errors_bounded m A hA D⟩

-- A grid through a point of the body contributes at least one cell volume.
private theorem error_lower (m : ℕ) (A : ℝ)
    (hA : A ∈ upperBounds (errors (body (m+1)) 1)) {D : ℝ} (hD : 0 < D) :
    D ^ m - (volume (body (m+1))).toReal / D ≤ best (body (m+1)) D := by
  let a := coeffVector (m+1) (fun _ => 0)
  let h := fun _ : Fin (m+1) => D
  have hh : ∀ i, 0 < h i := fun _ => hD
  have ha : a ∈ body (m+1) := ⟨fun _ => 0, by intro i; norm_num, rfl⟩
  have hzero : (0 : Fin (m+1) → ℤ) ∈ gridPoints (body (m+1)) a h := by
    change (fun i => a i + ((0 : Fin (m+1) → ℤ) i : ℝ) * h i) ∈ body (m+1)
    simpa using ha
  have hfin := (gridBox (m+1) a h).finite_toSet.subset (grid_subset_box (m+1) a h hh)
  have hN : (1 : ℝ) ≤ ((gridPoints (body (m+1)) a h).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfin).mpr ⟨0, hzero⟩
  have hv : discrepancy (body (m+1)) a h ∈ errors (body (m+1)) D :=
    Or.inr ⟨a, h, hh, (mesh_const m D).le, rfl⟩
  refine le_trans ?_ ((best_lub m A hA D).1 hv)
  rw [discrepancy, mesh_const]
  have hconst : (∏ i, h i) = D ^ (m+1) := by simp [h]
  rw [hconst, le_div_iff₀ hD]
  have hpow : D ^ (m+1) ≤ ((gridPoints (body (m+1)) a h).ncard : ℝ) * D ^ (m+1) :=
    le_mul_of_one_le_left (pow_nonneg hD.le _) hN
  have hfield : (D ^ m - (volume (body (m+1))).toReal / D) * D =
      D ^ (m+1) - (volume (body (m+1))).toReal := by
    rw [sub_mul, pow_succ, div_mul_cancel₀ _ hD.ne']
  rw [hfield]
  exact (sub_le_sub_right hpow _).trans (le_abs_self _)

private theorem best_at_most_one (A : ℝ) (hA : A ∈ upperBounds (errors (body 1) 1)) (D : ℝ) :
    best (body 1) D ≤ 1 := by
  apply (best_lub 0 A hA D).2
  rintro e (he | ⟨a, h, hh, _, he⟩)
  · simp [he]
  · rw [he]
    exact discrepancy_one a h hh

private theorem normalized_limit (m : ℕ) (A : ℝ)
    (hA : A ∈ upperBounds (errors (body (m+1)) 1)) :
    Tendsto (fun D : ℝ => best (body (m+1)) D / D^m) atTop (𝓝 1) := by
  let v : ℝ := (volume (body (m+1))).toReal
  have hDv : Tendsto (fun D : ℝ => v / D) atTop (𝓝 0) :=
    (tendsto_id.const_div_atTop v)
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, div_one]
    have hlo : Tendsto (fun D : ℝ => 1 - v / D) atTop (𝓝 1) := by
      simpa only [sub_zero] using hconst.sub hDv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hconst ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      simpa only [pow_zero] using error_lower 0 A hA (zero_lt_one.trans_le hD)
    · exact Eventually.of_forall (best_at_most_one A hA)
  · let b : ℝ := 2 * (4 : ℝ) ^ (m+1)
    have hpow : Tendsto (fun D : ℝ => D^m) atTop atTop := tendsto_pow_atTop hm
    have hlo : Tendsto (fun D : ℝ => 1 - (v / D) / D^m) atTop (𝓝 1) := by
      simpa only [sub_zero] using hconst.sub (hDv.div_atTop hpow)
    have hbdiv : Tendsto (fun D : ℝ => b / D) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop b
    have hone : Tendsto (fun D : ℝ => (1 + b / D) ^ (m+1)) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using (hconst.add hbdiv).pow (m+1)
    have hsum : Tendsto (fun D : ℝ => (1 + b / D) ^ (m+1) + (b^(m+1) + v) / D^m)
        atTop (𝓝 1) := by
      simpa only [add_zero] using hone.add (hpow.const_div_atTop (b^(m+1) + v))
    have hmax : Tendsto (fun D : ℝ => max (A / D^m)
        ((1 + b / D) ^ (m+1) + (b^(m+1) + v) / D^m)) atTop (𝓝 1) := by
      simpa only [max_eq_right zero_le_one] using (hpow.const_div_atTop A).max hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmax ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      have hd : 0 < D := zero_lt_one.trans_le hD
      have hq : 0 < D^m := pow_pos hd m
      have hl := div_le_div_of_nonneg_right (error_lower m A hA hd) hq.le
      rwa [sub_div, div_self hq.ne'] at hl
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      have hd : 0 < D := zero_lt_one.trans_le hD
      have hq : 0 < D^m := pow_pos hd m
      have hu := div_le_div_of_nonneg_right ((best_lub m A hA D).2
        (all_errors_bounded m A hA D)) hq.le
      have he :
          ((D+b)^(m+1)/D + b^(m+1) + v) / D^m =
            (1 + b/D)^(m+1) + (b^(m+1)+v) / D^m := by
        rw [add_assoc, add_div, div_div, mul_comm D (D^m), ← pow_succ D m, ← div_pow]
        congr 2
        rw [add_div, div_self hd.ne']
      change best (body (m+1)) D / D^m ≤
        max (A / D^m) ((1 + b / D) ^ (m+1) + (b^(m+1) + v) / D^m)
      refine hu.trans ?_
      change max A ((max 1 D+b)^(m+1)/(max 1 D) + b^(m+1) + v) / D^m ≤ _
      rw [max_eq_right hD]
      by_cases hab : A ≤ ((D+b)^(m+1)/D + b^(m+1) + v)
      · rw [max_eq_right hab, he]
        exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge hab)]
        exact le_max_left _ _

theorem OMA.solution : type_of% @OMA.S_mo_302352.main := by
  intro m A hA
  exact ⟨fun D _ => ⟨all_errors_bounded m A hA D, best_lub m A hA D⟩,
    normalized_limit m A hA⟩
