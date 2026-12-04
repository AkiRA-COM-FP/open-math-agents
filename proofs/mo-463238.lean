import OMAStatements.S_mo_463238

open Set Filter Module
open scoped Topology BigOperators Pointwise

open OMA.S_mo_463238

/-!
The lower Bruhat interval of the permutation (2,3,5,4,1) has descent
polynomial 1 + 13X + 9X² + X³. To rule out this polynomial for a lattice
polytope, the proof compares the lattice points in two adjacent slices of the
interior of its homogenized cone.

The cone is decomposed into half-open simplicial cones by minimizing a
generic linear cost on the spaces of nonnegative coefficients. A generic
direction assigns boundary points to one simplex, with complementary
assignments for the closed cone and its interior. Reflecting each half-open
fundamental parallelepiped gives the reciprocity identity used for the
two slice counts. Adding an interior lattice point to the first closed
slice then contradicts those counts.
-/

namespace BruhatEhrhart

private theorem exists_positive_avoiding {ι J : Type} [Fintype ι] [Finite J]
    (W : J → Submodule ℝ (ι → ℝ)) (hW : ∀ j, W j ≠ ⊤) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ ∀ j, a ∉ W j := by
  classical
  let U : Set (ι → ℝ) := ⋂ i : ι, {a | 0 < a i}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (continuous_apply i))
  have hne : U.Nonempty := ⟨fun _ => 1, mem_iInter.mpr (fun _ => by change (0 : ℝ) < 1; exact zero_lt_one)⟩
  have hopen (j : J) : IsOpen ((W j : Set (ι → ℝ))ᶜ) :=
    (W j).closed_of_finiteDimensional.isOpen_compl
  have hdense (j : J) : Dense ((W j : Set (ι → ℝ))ᶜ) := by
    rw [← interior_eq_empty_iff_dense_compl]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro h
    exact hW j ((W j).eq_top_of_nonempty_interior' h)
  have hD := dense_iInter_of_isOpen hopen hdense
  obtain ⟨a, hpositive, hgood⟩ := hD.inter_open_nonempty U hU hne
  exact ⟨a, mem_iInter.mp hpositive, mem_iInter.mp hgood⟩


private def positiveSide (strict : Bool) (x : ℝ) : Prop :=
  if strict then 0 < x else 0 ≤ x

private def unitPiece (strict : Bool) (x : ℝ) : Prop :=
  if strict then 0 < x ∧ x ≤ 1 else 0 ≤ x ∧ x < 1

private theorem unitPiece_nonnegative {b : Bool} {x : ℝ} (hx : unitPiece b x) :
    0 ≤ x ∧ x ≤ 1 := by
  cases b
  · exact ⟨hx.1, hx.2.le⟩
  · exact ⟨hx.1.le, hx.2⟩

private theorem positiveSide_add_nat {b : Bool} {x : ℝ} (hx : unitPiece b x) (m : ℕ) :
    positiveSide b (x + m) := by
  cases b
  · exact add_nonneg hx.1 m.cast_nonneg
  · exact add_pos_of_pos_of_nonneg hx.1 m.cast_nonneg

private theorem unitPiece_reflect (b : Bool) (x : ℝ) :
    unitPiece (!b) (1 - x) ↔ unitPiece b x := by
  cases b <;> simp only [unitPiece, Bool.not_false, Bool.not_true, if_true, if_false,
    Bool.false_eq_true] <;> constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem existsUnique_sub_nat_unitPiece (b : Bool) (x : ℝ)
    (hx : positiveSide b x) : ∃! m : ℕ, unitPiece b (x - (m : ℝ)) := by
  cases b
  · change 0 ≤ x at hx
    refine ⟨⌊x⌋₊, ?_, ?_⟩
    · exact ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith only [Nat.lt_floor_add_one x]⟩
    · intro m hm
      change 0 ≤ x - (m : ℝ) ∧ x - (m : ℝ) < 1 at hm
      exact ((Nat.floor_eq_iff hx).mpr
        ⟨sub_nonneg.mp hm.1, by linarith only [hm.2]⟩).symm
  · change 0 < x at hx
    let t : ℕ := ⌈x⌉₊
    have ht : 0 < t := Nat.ceil_pos.mpr hx
    have he : t - 1 + 1 = t := by omega
    refine ⟨t - 1, ?_, ?_⟩
    · have hlt : ((t - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp (by change t - 1 < t; omega)
      have hh : x ≤ (t : ℝ) := Nat.le_ceil x
      have hn : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast he
      exact ⟨sub_pos.mpr hlt, by linarith only [hh, hn]⟩
    · intro m hm
      change 0 < x - (m : ℝ) ∧ x - (m : ℝ) ≤ 1 at hm
      have hceil : t = m + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr
        ⟨by simpa using sub_pos.mp hm.1, by push_cast; linarith only [hm.2]⟩
      omega

private theorem coeff_invOneSubPow_natCard (ι : Type) [Fintype ι] (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOneSubPow ℤ (Fintype.card ι)).val =
      (Nat.card {a : ι → ℕ // ∑ i, a i = m} : ℤ) := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype ι m),
    Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card]
  cases Fintype.card ι with
  | zero =>
    cases m <;> simp [PowerSeries.invOneSubPow_zero]
  | succ r =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq, show r + 1 + m - 1 = r + m by omega]
    exact_mod_cast (Nat.choose_symm_of_eq_add (rfl : r + m = r + m))

private theorem positiveSide_nonnegative {b : Bool} {x : ℝ} (hx : positiveSide b x) :
    0 ≤ x := by
  cases b
  · exact hx
  · exact hx.le

private theorem positiveSide_of_pos (b : Bool) {x : ℝ} (hx : 0 < x) :
    positiveSide b x := by
  cases b
  · exact hx.le
  · exact hx

private theorem eventually_positiveSide (a d : ℝ) (hd : d ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 < a + t * d) ↔ positiveSide (decide (d < 0)) a := by
  by_cases hn : a = 0
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    rw [hn, zero_add]
    rcases lt_or_gt_of_ne hd with hneg | hgt
    · simp [positiveSide, hneg, not_lt.mpr (mul_neg_of_pos_of_neg ht hneg).le]
    · simp [positiveSide, not_lt.mpr hgt.le, mul_pos ht hgt]
  · have hcont : Continuous (fun t : ℝ => a + t * d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have he : ∀ᶠ t : ℝ in 𝓝 0, a + t * d < 0 :=
        hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hneg))
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with t ht
      exact iff_of_false (not_lt.mpr ht.le)
        (fun h => (not_le.mpr hneg) (positiveSide_nonnegative h))
    · have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t * d :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hpos))
      filter_upwards [he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with t ht
      exact iff_of_true ht (positiveSide_of_pos _ hpos)


section FiniteCone

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

private def combination (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun a := ∑ i, a i • v i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.smul_sum, smul_smul]

private theorem combination_apply (v : ι → E) (a : ι → ℝ) :
    combination v a = ∑ i, a i • v i := rfl

private theorem combination_height (v : ι → E) (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) (a : ι → ℝ) :
    h (combination v a) = ∑ i, a i := by
  simp only [combination_apply, map_sum, map_smul, hh, smul_eq_mul, mul_one]

private def coefficientFiber (v : ι → E) (x : E) : Set (ι → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ combination v a = x}

private def optimal (v : ι → E) (cost : ι → ℝ) (x : E) (a : ι → ℝ) : Prop :=
  a ∈ coefficientFiber v x ∧ IsMinOn (combination cost) (coefficientFiber v x) a

private theorem coefficientFiber_isCompact (v : ι → E) (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) (x : E) : IsCompact (coefficientFiber v x) := by
  have hclosed : IsClosed (coefficientFiber v x) := by
    have he : coefficientFiber v x =
        (⋂ i : ι, {a : ι → ℝ | 0 ≤ a i}) ∩ (combination v) ⁻¹' ({x} : Set E) := by
      ext a
      simp [coefficientFiber]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_singleton.preimage (combination v).continuous_of_finiteDimensional)
  refine (isCompact_Icc : IsCompact (Icc (0 : ι → ℝ) (fun _ => h x))).of_isClosed_subset hclosed ?_
  intro a ha
  refine ⟨ha.1, fun i => ?_⟩
  change a i ≤ h x
  rw [← ha.2, combination_height v h hh]
  exact Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)

private theorem exists_optimal (v : ι → E) (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) (cost : ι → ℝ) {x : E}
    (hx : (coefficientFiber v x).Nonempty) : ∃ a, optimal v cost x a := by
  obtain ⟨a, ha, hm⟩ := (coefficientFiber_isCompact v h hh x).exists_isMinOn hx
    (combination cost).continuous_of_finiteDimensional.continuousOn
  exact ⟨a, ha, hm⟩

private noncomputable def positiveSupport (a : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => 0 < a i)

private theorem mem_positiveSupport {a : ι → ℝ} {i : ι} :
    i ∈ positiveSupport a ↔ 0 < a i := by
  classical
  simp [positiveSupport]

private def supportedOn (J : Finset ι) (a : ι → ℝ) : Prop :=
  ∀ i, i ∉ J → a i = 0

private theorem perturb_nonnegative {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : supportedOn (positiveSupport a) b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ (a + t • b) i := by
  rw [eventually_all]
  intro i
  by_cases hi : 0 < a i
  · have hh : Continuous (fun t : ℝ => a i + t * b i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < a i + t * b i :=
      hh.continuousAt.eventually (lt_mem_nhds (by simpa using hi))
    filter_upwards [he] with t ht
    exact ht.le
  · have hz : b i = 0 := hb i (by simpa only [mem_positiveSupport] using hi)
    exact Eventually.of_forall fun t => by simp [hz, ha i]

private def HasRelation (v : ι → E) (J : Finset ι) : Prop :=
  ∃ z : ι → ℝ, supportedOn J z ∧ combination v z = 0 ∧ z ≠ 0

private def GoodCost (v : ι → E) (cost : ι → ℝ) : Prop :=
  ∀ J, HasRelation v J →
    ∃ z : ι → ℝ, supportedOn J z ∧ combination v z = 0 ∧ combination cost z ≠ 0

private theorem exists_goodCost (v : ι → E) : ∃ cost, GoodCost v cost := by
  classical
  let D := {J : Finset ι // HasRelation v J}
  have hD (J : D) := J.property
  choose z hz using hD
  let W (J : D) := LinearMap.ker (combination (z J))
  have hW (J : D) : W J ≠ ⊤ := by
    intro he
    have hm : z J ∈ W J := by simp [he]
    have hzero : combination (z J) (z J) = 0 := LinearMap.mem_ker.mp hm
    obtain ⟨i, hi⟩ : ∃ i, z J i ≠ 0 := by
      by_contra! hm
      apply (hz J).2.2
      funext i
      exact hm i
    have hpos : 0 < ∑ i, (z J i) ^ 2 := Finset.sum_pos'
      (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact hpos.ne' (by simpa only [combination_apply, smul_eq_mul, pow_two] using hzero)
  obtain ⟨a, _, ha⟩ := exists_positive_avoiding W hW
  refine ⟨a, fun J hJ => ?_⟩
  let j : D := ⟨J, hJ⟩
  refine ⟨z j, (hz j).1, (hz j).2.1, fun h => ha j ?_⟩
  apply LinearMap.mem_ker.mpr
  rw [← h]
  simp only [combination_apply, smul_eq_mul, mul_comm]

private theorem zero_relation_of_optimal {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {x : E} {a z : ι → ℝ} (ha : optimal v cost x a)
    (hz : supportedOn (positiveSupport a) z) (h0 : combination v z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨b, hb, hb0, hbC⟩ := hc _ ⟨z, hz, h0, hne⟩
  obtain ⟨u, hu, hu0, huC⟩ : ∃ u : ι → ℝ,
      supportedOn (positiveSupport a) u ∧ combination v u = 0 ∧ combination cost u < 0 := by
    rcases lt_or_gt_of_ne hbC with hh | hh
    · exact ⟨b, hb, hb0, hh⟩
    · refine ⟨-b, ?_, by simp [hb0], by simpa using neg_neg_of_pos hh⟩
      intro i hi
      simp [hb i hi]
  have he := (perturb_nonnegative ha.1.1 hu).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hnon⟩ := (hpos.and he).exists
  have hmem : a + t • u ∈ coefficientFiber v x := by
    refine ⟨hnon, ?_⟩
    simp [ha.1.2, hu0]
  have hmin := ha.2 hmem
  change combination cost a ≤ combination cost (a + t • u) at hmin
  rw [map_add, map_smul, smul_eq_mul] at hmin
  linarith only [hmin, mul_neg_of_pos_of_neg ht huC]

private theorem optimal_unique {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {x : E} {a b : ι → ℝ}
    (ha : optimal v cost x a) (hb : optimal v cost x b) : a = b := by
  let d : ι → ℝ := (1 / 2 : ℝ) • (a + b)
  have hm : combination cost a = combination cost b :=
    le_antisymm (ha.2 hb.1) (hb.2 ha.1)
  have hd : optimal v cost x d := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact mul_nonneg (by norm_num) (add_nonneg (ha.1.1 i) (hb.1.1 i))
    · have he : combination v d = (1 / 2 : ℝ) • (x + x) := by
        simp only [d, map_smul, map_add, ha.1.2, hb.1.2]
      rw [he, ← two_smul ℝ x, smul_smul]
      norm_num
    · intro c hcc
      have he : combination cost d = combination cost a := by
        simp only [d, map_smul, map_add, ← hm, smul_eq_mul]
        ring
      rw [he]
      exact ha.2 hcc
  have hs : supportedOn (positiveSupport d) (a - b) := by
    intro i hi
    have hdi : ¬ 0 < d i := fun h => hi (mem_positiveSupport.mpr h)
    have hal := ha.1.1 i
    have hbl := hb.1.1 i
    change ¬ 0 < (1 / 2 : ℝ) * (a i + b i) at hdi
    change a i - b i = 0
    linarith [not_lt.mp hdi]
  apply sub_eq_zero.mp (zero_relation_of_optimal hc hd hs ?_)
  simp [ha.1.2, hb.1.2]

private theorem optimal_of_supported {v : ι → E} {cost : ι → ℝ}
    {x : E} {a b : ι → ℝ} (ha : optimal v cost x a)
    (hb : ∀ i, 0 ≤ b i) (hs : supportedOn (positiveSupport a) b) :
    optimal v cost (combination v b) b := by
  refine ⟨⟨hb, rfl⟩, ?_⟩
  intro c hc
  change combination cost b ≤ combination cost c
  by_contra! hbad
  have hns : supportedOn (positiveSupport a) (-b) := by
    intro i hi
    simp [hs i hi]
  have he := (perturb_nonnegative ha.1.1 hns).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hnon⟩ := (hpos.and he).exists
  have hm : a + t • (-b) + t • c ∈ coefficientFiber v x := by
    refine ⟨fun i => add_nonneg (hnon i) (mul_nonneg ht.le (hc.1 i)), ?_⟩
    simp only [map_add, map_smul, map_neg, ha.1.2, hc.2, smul_neg, add_assoc,
      neg_add_cancel, add_zero]
  have hmin := ha.2 hm
  change combination cost a ≤ combination cost (a + t • (-b) + t • c) at hmin
  have hlt := mul_lt_mul_of_pos_left hbad ht
  simp only [map_add, map_smul, map_neg, smul_eq_mul, mul_neg] at hmin
  linarith only [hmin, hlt]

private def zeroExtend [DecidableEq ι] (J : Finset ι) (a : J → ℝ) : ι → ℝ :=
  fun i => if hi : i ∈ J then a ⟨i, hi⟩ else 0

private theorem combination_zeroExtend [DecidableEq ι] (v : ι → E)
    (J : Finset ι) (b : J → ℝ) :
    combination v (zeroExtend J b) = ∑ i : J, b i • v i := by
  rw [combination_apply]
  calc
    _ = ∑ i ∈ J, zeroExtend J b i • v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi
      simp [zeroExtend, hi]
    _ = ∑ i : J, b i • v i := by
      rw [← Finset.sum_attach]
      simp [zeroExtend]

private theorem linearIndependent_support {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {x : E} {a : ι → ℝ} (ha : optimal v cost x a) :
    LinearIndependent ℝ (fun i : positiveSupport a => v i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro b hb j
  let J := positiveSupport a
  have hs : supportedOn J (zeroExtend J b) := fun i hi => by simp [zeroExtend, hi]
  have hz : combination v (zeroExtend J b) = 0 := by
    exact (combination_zeroExtend v J b).trans hb
  have he := zero_relation_of_optimal hc ha hs hz
  have hf := congrFun he (j : ι)
  simpa [zeroExtend, j.property] using hf

private theorem optimal_supports_agree {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {x : E} {a b : ι → ℝ}
    (ha : optimal v cost x a) (hb : optimal v cost x b) :
    positiveSupport a = positiveSupport b :=
  congrArg positiveSupport (optimal_unique hc ha hb)

private def supportSpan (v : ι → E) (J : Finset ι) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun j : J => v j))

private def FullCell (v : ι → E) (cost : ι → ℝ) :=
  {J : Finset ι // supportSpan v J = ⊤ ∧ ∃ x a, optimal v cost x a ∧ positiveSupport a = J}

private noncomputable def cellBasis {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost)
    (C : FullCell v cost) : Basis C.val ℝ E := by
  refine Basis.mk ?_ (le_of_eq C.property.1.symm)
  obtain ⟨x, a, ha, hJ⟩ := C.property.2
  rw [← hJ]
  exact linearIndependent_support hc ha

private theorem cellBasis_apply {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost)
    (C : FullCell v cost) (i : C.val) : cellBasis hc C i = v i := Basis.mk_apply _ _ _

private theorem zeroExtend_support [DecidableEq ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    zeroExtend (positiveSupport a) (fun i => a i) = a := by
  funext i
  by_cases hi : i ∈ positiveSupport a
  · simp [zeroExtend, hi]
  · have hz := le_antisymm (le_of_not_gt (fun h => hi (mem_positiveSupport.mpr h))) (ha i)
    simp [zeroExtend, hi, hz]

private theorem combination_mem_supportSpan [DecidableEq ι] (v : ι → E)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    combination v a ∈ supportSpan v (positiveSupport a) := by
  have he := combination_zeroExtend v (positiveSupport a) (fun i => a i)
  rw [zeroExtend_support ha] at he
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)

private def strictCell {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost)
    (C : FullCell v cost) (x : E) : Prop :=
  ∀ i, 0 < (cellBasis hc C).repr x i

private theorem strictCell_of_optimal {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {x : E} {a : ι → ℝ} (ha : optimal v cost x a)
    (htop : supportSpan v (positiveSupport a) = ⊤) :
    strictCell hc ⟨positiveSupport a, htop, ⟨x, a, ha, rfl⟩⟩ x := by
  classical
  let C : FullCell v cost := ⟨positiveSupport a, htop, ⟨x, a, ha, rfl⟩⟩
  let b := cellBasis hc C
  have hsum : (∑ i : C.val, a i • b i) = x := by
    simp only [b, cellBasis_apply]
    rw [← combination_zeroExtend, zeroExtend_support ha.1.1]
    exact ha.1.2
  intro i
  change 0 < b.repr x i
  rw [← hsum, map_sum]
  have hh : (∑ j : C.val, a j • b.repr (b j)) i = a i := by
    simp [Basis.repr_self, Finsupp.single_apply]
  simpa only [map_smul] using (show 0 < (∑ j : C.val, a j • b.repr (b j)) i by
    rw [hh]
    exact mem_positiveSupport.mp i.property)

private theorem optimal_of_strictCell [DecidableEq ι] {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) (C : FullCell v cost) {x : E} (hx : strictCell hc C x) :
    ∃ a, optimal v cost x a ∧ positiveSupport a = C.val := by
  let b := cellBasis hc C
  let a := zeroExtend C.val (fun i => b.repr x i)
  have hax : combination v a = x := by
    rw [combination_zeroExtend]
    simpa only [b, cellBasis_apply] using b.sum_repr x
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    by_cases hi : i ∈ C.val
    · simpa only [a, zeroExtend, dif_pos hi] using (hx ⟨i, hi⟩).le
    · simp [a, zeroExtend, hi]
  have hSupp : positiveSupport a = C.val := by
    ext i
    by_cases hi : i ∈ C.val
    · apply iff_of_true _ hi
      apply mem_positiveSupport.mpr
      dsimp only [a, zeroExtend]
      rw [dif_pos hi]
      exact hx ⟨i, hi⟩
    · simp [hi, mem_positiveSupport, a, zeroExtend]
  obtain ⟨u, a₀, ha₀, h₀⟩ := C.property.2
  have hs : supportedOn (positiveSupport a₀) a := by
    rw [h₀]
    intro i hi
    simp [a, zeroExtend, hi]
  exact ⟨a, hax ▸ optimal_of_supported ha₀ ha hs, hSupp⟩

private theorem strictCell_unique [DecidableEq ι] {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) {C D : FullCell v cost} {x : E}
    (hC : strictCell hc C x) (hD : strictCell hc D x) : C = D := by
  obtain ⟨a, ha, hsa⟩ := optimal_of_strictCell hc C hC
  obtain ⟨b, hb, hsb⟩ := optimal_of_strictCell hc D hD
  apply Subtype.ext
  rw [← hsa, ← hsb, optimal_unique hc ha hb]

private def closedCone (v : ι → E) : Set E := {x | (coefficientFiber v x).Nonempty}

private def positiveCone (v : ι → E) : Set E :=
  {x | ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ combination v a = x}

private theorem combination_surjective {v : ι → E}
    (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    Function.Surjective (combination v) := by
  classical
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine LinearMap.mem_range.mpr ⟨Pi.single i 1, ?_⟩
  simp [combination_apply, Pi.single_apply, Finset.sum_ite_eq']

private def GoodDirection {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost) (q : E) : Prop :=
  (∀ J, supportSpan v J ≠ ⊤ → q ∉ supportSpan v J) ∧
  ∀ (C : FullCell v cost) (i : C.val), (cellBasis hc C).repr q i ≠ 0

private theorem exists_goodDirection {v : ι → E} {cost : ι → ℝ}
    (hc : GoodCost v cost) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ q ∈ positiveCone v, GoodDirection hc q := by
  classical
  let T := {J : Finset ι // supportSpan v J ≠ ⊤}
  let K := Σ C : FullCell v cost, C.val
  let : Finite T := inferInstanceAs (Finite {J : Finset ι // supportSpan v J ≠ ⊤})
  let : Finite (FullCell v cost) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite K := inferInstanceAs (Finite (Σ C : FullCell v cost, C.val))
  let bad : T ⊕ K → Submodule ℝ E :=
    Sum.elim (fun J => supportSpan v J.val)
      (fun j => LinearMap.ker ((cellBasis hc j.1).coord j.2))
  have hbad : ∀ j, bad j ≠ ⊤ := by
    rintro (j | ⟨C, i⟩)
    · exact j.property
    · intro ht
      let b := cellBasis hc C
      have hm : b i ∈ bad (Sum.inr ⟨C, i⟩) := by simp [ht]
      have h0 : b.coord i (b i) = 0 := LinearMap.mem_ker.mp hm
      simp at h0
  let W (j : T ⊕ K) := (bad j).comap (combination v)
  have hW (j : T ⊕ K) : W j ≠ ⊤ := by
    intro he
    apply hbad j
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    obtain ⟨a, rfl⟩ := combination_surjective hv x
    exact (show a ∈ W j by simp [he])
  obtain ⟨a, ha, hqa⟩ := exists_positive_avoiding W hW
  refine ⟨combination v a, ⟨a, ha, rfl⟩, ?_, ?_⟩
  · intro J hJ h
    exact hqa (Sum.inl ⟨J, hJ⟩) h
  · intro C i h
    exact hqa (Sum.inr ⟨C, i⟩) (LinearMap.mem_ker.mpr h)

private theorem GoodDirection.neg {v : ι → E} {cost : ι → ℝ}
    {hc : GoodCost v cost} {q : E} (hq : GoodDirection hc q) : GoodDirection hc (-q) := by
  refine ⟨fun J hJ hn => hq.1 J hJ ?_, fun C i hn => hq.2 C i ?_⟩
  · simpa using (supportSpan v J).neg_mem hn
  · simpa using hn

private theorem existsUnique_strictCell {v : ι → E} (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) {cost : ι → ℝ} (hc : GoodCost v cost)
    {x : E} (hx : x ∈ closedCone v)
    (hreg : ∀ J, supportSpan v J ≠ ⊤ → x ∉ supportSpan v J) :
    ∃! C, strictCell hc C x := by
  classical
  obtain ⟨a, ha⟩ := exists_optimal v h hh cost hx
  have hm : x ∈ supportSpan v (positiveSupport a) :=
    ha.1.2 ▸ combination_mem_supportSpan v ha.1.1
  have he : supportSpan v (positiveSupport a) = ⊤ :=
    not_not.mp fun hne => hreg _ hne hm
  exact ⟨_, strictCell_of_optimal hc ha he, fun _ hC => strictCell_unique hc hC
    (strictCell_of_optimal hc ha he)⟩

private noncomputable def opensAt {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost)
    (C : FullCell v cost) (q : E) (i : C.val) : Bool :=
  decide ((cellBasis hc C).repr q i < 0)

private def halfCell {v : ι → E} {cost : ι → ℝ} (hc : GoodCost v cost)
    (C : FullCell v cost) (q x : E) : Prop :=
  ∀ i, positiveSide (opensAt hc C q i) ((cellBasis hc C).repr x i)

private theorem opensAt_neg {v : ι → E} {cost : ι → ℝ} {hc : GoodCost v cost} {q : E}
    (hq : GoodDirection hc q) (C : FullCell v cost) (i : C.val) :
    opensAt hc C (-q) i = !(opensAt hc C q i) := by
  have hn := hq.2 C i
  rcases lt_or_gt_of_ne hn with h | h
  · simp [opensAt, h, not_lt.mpr (neg_pos.mpr h).le]
  · simp [opensAt, not_lt.mpr h.le, neg_neg_of_pos h]

private theorem eventually_strictCell_iff {v : ι → E} {cost : ι → ℝ}
    {hc : GoodCost v cost} {q : E} (hq : GoodDirection hc q)
    (C : FullCell v cost) (x : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), strictCell hc C (x + t • q) ↔ halfCell hc C q x := by
  let b := cellBasis hc C
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : C.val,
      (0 < b.repr x i + t * b.repr q i) ↔
        positiveSide (opensAt hc C q i) (b.repr x i) := by
    rw [eventually_all]
    exact fun i => eventually_positiveSide _ _ (hq.2 C i)
  filter_upwards [he] with t ht
  change (∀ i, 0 < b.repr (x + t • q) i) ↔
    ∀ i, positiveSide (opensAt hc C q i) (b.repr x i)
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact forall_congr' ht

section Perturbation

variable [FiniteDimensional ℝ E]

private theorem eventually_notMem_translate (W : Submodule ℝ E)
    {q x : E} (hq : q ∉ W) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • q ∉ W := by
  by_cases hx : x ∈ W
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht hm
    have htq : t • q ∈ W := by
      simpa using W.sub_mem hm hx
    exact hq (by simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using W.smul_mem t⁻¹ htq)
  · have hcont : Continuous (fun t : ℝ => x + t • q) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : x + (0 : ℝ) • q ∈ (W : Set E)ᶜ := by simpa using hx
    have he := hcont.continuousAt.eventually
      (W.closed_of_finiteDimensional.isOpen_compl.mem_nhds hmem)
    exact he.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))

private theorem existsUnique_halfCell {v : ι → E} (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) {cost : ι → ℝ} {hc : GoodCost v cost}
    {q x : E} (hq : GoodDirection hc q)
    (hentry : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • q ∈ closedCone v) :
    ∃! C, halfCell hc C q x := by
  classical
  have hreg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ J, supportSpan v J ≠ ⊤ → x + t • q ∉ supportSpan v J := by
    rw [eventually_all]
    intro J
    by_cases he : supportSpan v J = ⊤
    · exact Eventually.of_forall fun t hne => (hne he).elim
    · exact (eventually_notMem_translate _ (hq.1 J he)).mono (fun _ h _ => h)
  let : Finite (FullCell v cost) := Finite.of_injective Subtype.val Subtype.val_injective
  have hstable : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ C, strictCell hc C (x + t • q) ↔ halfCell hc C q x := by
    rw [eventually_all]
    exact fun C => eventually_strictCell_iff hq C x
  obtain ⟨t, ht, htreg, hts⟩ := (hentry.and (hreg.and hstable)).exists
  obtain ⟨C, hC, huni⟩ := existsUnique_strictCell h hh hc ht htreg
  exact ⟨C, (hts C).mp hC, fun D hD => huni D ((hts D).mpr hD)⟩

private theorem closedCone_existsUnique_halfCell {v : ι → E} (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) {cost : ι → ℝ} {hc : GoodCost v cost}
    {q x : E} (hq : GoodDirection hc q) (hqpos : q ∈ positiveCone v)
    (hx : x ∈ closedCone v) : ∃! C, halfCell hc C q x := by
  obtain ⟨b, hb, hbq⟩ := hqpos
  obtain ⟨a, ha, hax⟩ := hx
  apply existsUnique_halfCell h hh hq
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  exact ⟨a + t • b, fun i => add_nonneg (ha i) (mul_nonneg ht.le (hb i).le),
    by simp [hax, hbq]⟩

private theorem positiveCone_existsUnique_halfCell {v : ι → E} (h : E →ₗ[ℝ] ℝ)
    (hh : ∀ i, h (v i) = 1) {cost : ι → ℝ} {hc : GoodCost v cost}
    {q x : E} (hq : GoodDirection hc q) (hqpos : q ∈ positiveCone v)
    (hx : x ∈ positiveCone v) : ∃! C, halfCell hc C (-q) x := by
  obtain ⟨b, hb, hbq⟩ := hqpos
  obtain ⟨a, ha, hax⟩ := hx
  apply existsUnique_halfCell h hh hq.neg
  have hs : supportedOn (positiveSupport a) (-b) := fun i hi =>
    (hi (mem_positiveSupport.mpr (ha i))).elim
  have he := (perturb_nonnegative (fun i => (ha i).le) hs).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [he] with t ht
  exact ⟨a + t • (-b), ht, by simp [hax, hbq]⟩

end Perturbation

private theorem halfCell_mem_closedCone {v : ι → E} {cost : ι → ℝ}
    {hc : GoodCost v cost} (C : FullCell v cost) {q x : E}
    (hx : halfCell hc C q x) : x ∈ closedCone v := by
  classical
  let b := cellBasis hc C
  let a := zeroExtend C.val (fun i => b.repr x i)
  refine ⟨a, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ C.val
    · simpa only [a, zeroExtend, dif_pos hi] using positiveSide_nonnegative (hx ⟨i, hi⟩)
    · simp [a, zeroExtend, hi]
  · rw [combination_zeroExtend]
    simpa only [b, cellBasis_apply] using b.sum_repr x

private theorem halfCell_neg_mem_positiveCone {v : ι → E} {cost : ι → ℝ}
    {hc : GoodCost v cost} {q x : E} (hq : GoodDirection hc q)
    (hqpos : q ∈ positiveCone v) (C : FullCell v cost) (hx : halfCell hc C (-q) x) :
    x ∈ positiveCone v := by
  classical
  obtain ⟨b, hb, hbq⟩ := hqpos
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs⟩ := (hpos.and (eventually_strictCell_iff hq.neg C x)).exists
  obtain ⟨a, ha, _⟩ := optimal_of_strictCell hc C (hs.mpr hx)
  refine ⟨a + t • b, fun i => add_pos_of_nonneg_of_pos (ha.1.1 i) (mul_pos ht (hb i)), ?_⟩
  simp only [map_add, map_smul, ha.1.2, hbq, smul_neg, add_assoc, neg_add_cancel, add_zero]

private theorem positiveCone_add_closedCone {v : ι → E} {p x : E}
    (hp : p ∈ positiveCone v) (hx : x ∈ closedCone v) : p + x ∈ positiveCone v := by
  obtain ⟨a, ha, hax⟩ := hp
  obtain ⟨b, hb, hbx⟩ := hx
  exact ⟨a + b, fun i => add_pos_of_pos_of_nonneg (ha i) (hb i), by rw [map_add, hax, hbx]⟩

end FiniteCone

open PowerSeries

private def gradeSlice {A : Type} (S : Set A) (g : A → ℤ) (n : ℕ) :=
  {z : A // z ∈ S ∧ g z = (n : ℤ)}

private noncomputable def gradeSeries {A : Type} (S : Set A) (g : A → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (gradeSlice S g n) : ℤ)

private theorem weakCount_with_shift (ι : Type) [Fintype ι] (a n : ℕ) :
    (Nat.card {m : ι → ℕ // a + ∑ i, m i = n} : ℤ) =
      if a ≤ n then PowerSeries.coeff (n - a) (invOneSubPow ℤ (Fintype.card ι)).val else 0 := by
  classical
  split_ifs with hle
  · let e : {m : ι → ℕ // a + ∑ i, m i = n} ≃ {m : ι → ℕ // ∑ i, m i = n - a} :=
      Equiv.refl _ |>.subtypeEquiv (fun m => by dsimp; omega)
    rw [Nat.card_congr e, coeff_invOneSubPow_natCard]
  · let : IsEmpty {m : ι → ℕ // a + ∑ i, m i = n} :=
      ⟨fun m => hle (by have h := m.property; omega)⟩
    simp

private theorem finite_weakCount_with_shift (ι : Type) [Fintype ι] (a n : ℕ) :
    Finite {m : ι → ℕ // a + ∑ i, m i = n} := by
  classical
  by_cases hle : a ≤ n
  · let e : {m : ι → ℕ // a + ∑ i, m i = n} ≃ {m : ι → ℕ // ∑ i, m i = n - a} :=
      Equiv.refl _ |>.subtypeEquiv (fun m => by dsimp; omega)
    exact Finite.of_injective
      (e.trans (Sym.equivNatSumOfFintype ι (n - a)).symm)
      (e.trans (Sym.equivNatSumOfFintype ι (n - a)).symm).injective
  · let : IsEmpty {m : ι → ℕ // a + ∑ i, m i = n} :=
      ⟨fun m => hle (by have h := m.property; omega)⟩
    infer_instance

private theorem gradeSeries_of_residues {A B ι : Type} [Fintype B] [Fintype ι]
    (S : Set A) (g : A → ℤ) (age : B → ℕ) (e : B × (ι → ℕ) ≃ S)
    (hg : ∀ p m, g (e (p, m)).val = ((age p + ∑ i, m i : ℕ) : ℤ)) :
    gradeSeries S g =
      (∑ p : B, (PowerSeries.X : PowerSeries ℤ) ^ age p) *
        (invOneSubPow ℤ (Fintype.card ι)).val := by
  classical
  apply PowerSeries.ext
  intro n
  let U (p : B) := {m : ι → ℕ // age p + ∑ i, m i = n}
  let : ∀ p : B, Finite (U p) := fun p => finite_weakCount_with_shift ι (age p) n
  let e₁ : (Σ p : B, U p) ≃ {z : B × (ι → ℕ) // age z.1 + ∑ i, z.2 i = n} :=
    { toFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {z : B × (ι → ℕ) // age z.1 + ∑ i, z.2 i = n} ≃
      {z : S // g z.val = (n : ℤ)} :=
    e.subtypeEquiv (fun z => by simpa [hg] using
      (show age z.1 + ∑ i, z.2 i = n ↔
        g (e z).val = (n : ℤ) by rw [hg z.1 z.2]; exact_mod_cast Iff.rfl))
  let e₃ : {z : S // g z.val = (n : ℤ)} ≃ gradeSlice S g n :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Nat.card_congr (e₁.trans (e₂.trans e₃))
  simp only [gradeSeries, PowerSeries.coeff_mk, ← he, Nat.card_sigma, Nat.cast_sum,
    Finset.sum_mul, map_sum, PowerSeries.coeff_X_pow_mul']
  exact Finset.sum_congr rfl (fun p _ => weakCount_with_shift ι (age p) n)


section LatticeBox

variable {A E ι : Type} [AddCommGroup A] [AddCommGroup E] [Module ℝ E] [Fintype ι]

private def raySum (v : ι → A) (m : ι → ℕ) : A := ∑ i, m i • v i

private theorem raySum_coord (b : Basis ι ℝ E) (φ : A →+ E) (v : ι → A)
    (hv : ∀ i, φ (v i) = b i) (m : ι → ℕ) (i : ι) :
    b.repr (φ (raySum v m)) i = (m i : ℝ) := by
  classical
  simp only [raySum, map_sum, map_nsmul, hv, Basis.repr_self]
  simp [Finsupp.single_apply]

private theorem raySum_grade (g : A →+ ℤ) (v : ι → A) (hv : ∀ i, g (v i) = 1)
    (m : ι → ℕ) : g (raySum v m) = ((∑ i, m i : ℕ) : ℤ) := by
  simp [raySum, hv]

private def orthant (b : Basis ι ℝ E) (φ : A →+ E) (f : ι → Bool) : Set A :=
  {z | ∀ i, positiveSide (f i) (b.repr (φ z) i)}

private def residues (b : Basis ι ℝ E) (φ : A →+ E) (f : ι → Bool) : Set A :=
  {z | ∀ i, unitPiece (f i) (b.repr (φ z) i)}

private noncomputable def residues_times_equiv_orthant (b : Basis ι ℝ E) (φ : A →+ E)
    (v : ι → A) (hv : ∀ i, φ (v i) = b i) (f : ι → Bool) :
    ((residues b φ f) × (ι → ℕ)) ≃ orthant b φ f := by
  classical
  let map : ((residues b φ f) × (ι → ℕ)) → orthant b φ f := fun (p, m) =>
    ⟨p.val + raySum v m, fun i => by
      simp only [map_add, Finsupp.add_apply, raySum_coord b φ v hv]
      exact positiveSide_add_nat (p.property i) (m i)⟩
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · rintro ⟨p, m⟩ ⟨p', m'⟩ he
    have hz : p.val + raySum v m = p'.val + raySum v m' := congrArg Subtype.val he
    have hm : m = m' := by
      funext i
      let x := b.repr (φ (p.val + raySum v m)) i
      have hx : positiveSide (f i) x := (map (p,m)).property i
      obtain ⟨n, _, hn⟩ := existsUnique_sub_nat_unitPiece (f i) x hx
      have h1 : unitPiece (f i) (x - (m i : ℝ)) := by
        dsimp only [x]
        simpa only [map_add, Finsupp.add_apply, raySum_coord b φ v hv, add_sub_cancel_right]
          using p.property i
      have h2 : unitPiece (f i) (x - (m' i : ℝ)) := by
        dsimp only [x]
        rw [hz]
        simpa only [map_add, Finsupp.add_apply, raySum_coord b φ v hv, add_sub_cancel_right]
          using p'.property i
      exact (hn _ h1).trans (hn _ h2).symm
    subst m'
    exact Prod.ext (Subtype.ext (add_right_cancel hz)) rfl
  · intro z
    have hs (i : ι) := existsUnique_sub_nat_unitPiece (f i) (b.repr (φ z.val) i) (z.property i)
    choose m hm _ using hs
    let p : A := z.val - raySum v m
    have hp : p ∈ residues b φ f := by
      intro i
      simpa only [p, map_sub, Finsupp.sub_apply, raySum_coord b φ v hv] using hm i
    refine ⟨(⟨p, hp⟩, m), Subtype.ext ?_⟩
    exact sub_add_cancel _ _

private theorem residues_times_equiv_orthant_apply (b : Basis ι ℝ E) (φ : A →+ E)
    (v : ι → A) (hv : ∀ i, φ (v i) = b i) (f : ι → Bool)
    (p : residues b φ f) (m : ι → ℕ) :
    ((residues_times_equiv_orthant b φ v hv f) (p, m)).val = p.val + raySum v m := rfl

private noncomputable def reflectResidues (b : Basis ι ℝ E) (φ : A →+ E)
    (v : ι → A) (hv : ∀ i, φ (v i) = b i) (f : ι → Bool) :
    residues b φ f ≃ residues b φ (fun i => !(f i)) := by
  let u := raySum v (fun _ => 1)
  have hc (i : ι) : b.repr (φ u) i = 1 := by simp only [u, raySum_coord b φ v hv, Nat.cast_one]
  have h (g : ι → Bool) (p : residues b φ g) :
      u - p.val ∈ residues b φ (fun i => !(g i)) := fun i => by
    simp only [map_sub, Finsupp.sub_apply, hc]
    exact (unitPiece_reflect (g i) _).mpr (p.property i)
  refine {
    toFun := fun p => ⟨u - p.val, h f p⟩
    invFun := fun p => ⟨u - p.val, fun i => by simpa using h (fun i => !(f i)) p i⟩
    left_inv := fun p => Subtype.ext (sub_sub_cancel _ _)
    right_inv := fun p => Subtype.ext (sub_sub_cancel _ _) }

private theorem reflectResidues_grade (b : Basis ι ℝ E) (φ : A →+ E) (g : A →+ ℤ)
    (v : ι → A) (hv : ∀ i, φ (v i) = b i) (hg : ∀ i, g (v i) = 1)
    (f : ι → Bool) (p : residues b φ f) :
    g ((reflectResidues b φ v hv f p).val) = (Fintype.card ι : ℤ) - g p.val := by
  change g (raySum v (fun _ => 1) - p.val) = _
  rw [map_sub, raySum_grade g v hg]
  simp

end LatticeBox


private theorem gradeSeries_of_unique_cover {A C : Type} [Fintype C]
    (S : Set A) (T : C → Set A) (g : A → ℤ) (hsub : ∀ c, T c ⊆ S)
    (hu : ∀ x ∈ S, ∃! c, x ∈ T c) (hfin : ∀ c n, Finite (gradeSlice (T c) g n)) :
    gradeSeries S g = ∑ c, gradeSeries (T c) g := by
  classical
  apply PowerSeries.ext
  intro n
  let B c := gradeSlice (T c) g n
  let : ∀ c, Finite (B c) := fun c => hfin c n
  let f : (Σ c : C, B c) → gradeSlice S g n := fun ⟨c,z⟩ =>
    ⟨z.val, hsub c z.property.1, z.property.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c,x⟩ ⟨d,y⟩ he
      have hz : x.val = y.val := congrArg Subtype.val he
      obtain ⟨j, _, hj⟩ := hu x.val (hsub c x.property.1)
      have hcd : c = d := (hj c x.property.1).trans (hj d (hz.symm ▸ y.property.1)).symm
      subst d
      congr
      exact Subtype.ext hz
    · intro z
      obtain ⟨c, hc, _⟩ := hu z.val z.property.1
      exact ⟨⟨c, ⟨z.val, hc, z.property.2⟩⟩, Subtype.ext rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  simp only [gradeSeries, PowerSeries.coeff_mk, ← h, Nat.card_sigma, Nat.cast_sum, map_sum]
  rfl

private noncomputable def numerator {B : Type} [Fintype B] (age : B → ℕ) :
    Polynomial ℤ := ∑ p, Polynomial.X ^ age p

private theorem orthant_numerator {A E ι : Type} [AddCommGroup A] [AddCommGroup E]
    [Module ℝ E] [Fintype ι]
    (b : Basis ι ℝ E) (φ : A →+ E) (g : A →+ ℤ) (v : ι → A)
    (hv : ∀ i, φ (v i) = b i) (hg : ∀ i, g (v i) = 1) (f : ι → Bool)
    [Fintype (residues b φ f)] (hpos : ∀ p ∈ residues b φ f, 0 ≤ g p) :
    gradeSeries (orthant b φ f) g * (1 - PowerSeries.X) ^ Fintype.card ι =
      ((numerator (fun p : residues b φ f => (g p.val).toNat) : Polynomial ℤ) :
        PowerSeries ℤ) := by
  classical
  let e := residues_times_equiv_orthant b φ v hv f
  have he (p : residues b φ f) (m : ι → ℕ) :
      g (e (p,m)).val = (((g p.val).toNat + ∑ i, m i : ℕ) : ℤ) := by
    simp only [e, residues_times_equiv_orthant_apply, map_add, raySum_grade g v hg,
      Nat.cast_add, Int.toNat_of_nonneg (hpos p.val p.property)]
  rw [gradeSeries_of_residues _ _ (fun p : residues b φ f => (g p.val).toNat) e he,
    mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow ℤ (Fintype.card ι)).val_inv, mul_one]
  change _ = Polynomial.coeToPowerSeries.ringHom (numerator _)
  rw [numerator, map_sum]
  simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem residues_grade_bounds {A E ι : Type} [AddCommGroup A] [AddCommGroup E]
    [Module ℝ E] [Fintype ι] (b : Basis ι ℝ E) (φ : A →+ E) (g : A →+ ℤ)
    (height : E →ₗ[ℝ] ℝ) (hh : ∀ i, height (b i) = 1)
    (hcompat : ∀ z, height (φ z) = (g z : ℝ)) (f : ι → Bool) {z : A}
    (hz : z ∈ residues b φ f) : 0 ≤ g z ∧ g z ≤ (Fintype.card ι : ℤ) := by
  have he : (g z : ℝ) = ∑ i, b.repr (φ z) i := calc
    _ = height (φ z) := (hcompat z).symm
    _ = height (∑ i, b.repr (φ z) i • b i) := congrArg height (b.sum_repr (φ z)).symm
    _ = _ := by simp only [map_sum, map_smul, hh, smul_eq_mul, mul_one]
  have hnon : 0 ≤ ∑ i, b.repr (φ z) i :=
    Finset.sum_nonneg fun i _ => (unitPiece_nonnegative (hz i)).1
  have hle : (∑ i, b.repr (φ z) i) ≤ ∑ _ : ι, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (unitPiece_nonnegative (hz i)).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
  rw [← he] at hnon hle
  exact ⟨by exact_mod_cast hnon, by exact_mod_cast hle⟩


section ConeReciprocity

variable {A E ι : Type} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

private theorem paired_cone_numerators
    (φ : A →+ E) (g : A →+ ℤ) (height : E →ₗ[ℝ] ℝ) (z : ι → A)
    (hg : ∀ i, g (z i) = 1)
    (hcompat : ∀ a, height (φ a) = (g a : ℝ))
    (hspan : Submodule.span ℝ (Set.range (fun i => φ (z i))) = ⊤)
    (hfinite : ∀ n : ℕ,
      {a | φ a ∈ closedCone (fun i => φ (z i)) ∧ g a ≤ (n : ℤ)}.Finite) :
    let r := Module.finrank ℝ E
    ∃ P Q : Polynomial ℤ,
      P.eval 1 ≠ 0 ∧
      gradeSeries (φ ⁻¹' closedCone (fun i => φ (z i))) g * (1 - PowerSeries.X) ^ r =
        (P : PowerSeries ℤ) ∧
      gradeSeries (φ ⁻¹' positiveCone (fun i => φ (z i))) g * (1 - PowerSeries.X) ^ r =
        (Q : PowerSeries ℤ) ∧
      (∀ k > r, P.coeff k = 0) ∧
      ∀ k, Q.coeff k = if k ≤ r then P.coeff (r - k) else 0 := by
  classical
  let v : ι → E := fun i => φ (z i)
  let r := Module.finrank ℝ E
  have hv (i : ι) : height (v i) = 1 := by simp only [v, hcompat, hg, Int.cast_one]
  obtain ⟨cost, hc⟩ := exists_goodCost v
  obtain ⟨q, hqpos, hq⟩ := exists_goodDirection hc hspan
  let Cell := FullCell v cost
  let b (C : Cell) := cellBasis hc C
  let : Finite Cell := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype Cell := Fintype.ofFinite Cell
  have hcard (C : Cell) : Fintype.card C.val = r := (Module.finrank_eq_card_basis (b C)).symm
  let R (u : E) (C : Cell) := residues (b C) φ (opensAt hc C u)
  let T (u : E) (C : Cell) := orthant (b C) φ (opensAt hc C u)
  have hR (u : E) (C : Cell) {p : A} (hp : p ∈ R u C) :
      0 ≤ g p ∧ g p ≤ (r : ℤ) := by
    have hh (i : C.val) : height (b C i) = 1 := by
      rw [cellBasis_apply]
      exact hv i
    simpa only [hcard C] using residues_grade_bounds (b C) φ g height hh hcompat
      (opensAt hc C u) hp
  have hRT (u : E) (C : Cell) {p : A} (hp : p ∈ R u C) : p ∈ T u C :=
    fun i => by simpa only [Nat.cast_zero, add_zero] using positiveSide_add_nat (hp i) 0
  have hT (u : E) (C : Cell) {p : A} (hp : p ∈ T u C) : φ p ∈ closedCone v :=
    halfCell_mem_closedCone C hp
  let FR (u : E) (C : Cell) : Fintype (R u C) := ((hfinite r).subset fun p hp =>
    ⟨hT u C (hRT u C hp), (hR u C hp).2⟩).fintype
  have hfin (u : E) (C : Cell) (n : ℕ) : Finite (gradeSlice (T u C) g n) := by
    have h : {p | p ∈ T u C ∧ g p = (n : ℤ)}.Finite :=
      (hfinite n).subset (fun p hp => ⟨hT u C hp.1, hp.2.le⟩)
    exact h
  let Qsum (u : E) : Polynomial ℤ :=
    ∑ C : Cell, @numerator (R u C) (FR u C) (fun p => (g p.val).toNat)
  have hmul (u : E) (S : Set A) (hsub : ∀ C : Cell, T u C ⊆ S)
      (hu : ∀ a ∈ S, ∃! C : Cell, a ∈ T u C) :
      gradeSeries S g * (1 - PowerSeries.X) ^ r = (Qsum u : PowerSeries ℤ) := by
    rw [gradeSeries_of_unique_cover S (T u) g hsub hu (hfin u), Finset.sum_mul]
    change _ = Polynomial.coeToPowerSeries.ringHom (Qsum u)
    rw [show Qsum u = _ from rfl, map_sum]
    apply Finset.sum_congr rfl
    intro C _
    rw [← hcard C]
    let : Fintype (R u C) := FR u C
    exact orthant_numerator (b C) φ g (fun i : C.val => z i)
      (fun i => (cellBasis_apply hc C i).symm) (fun i => hg i)
      (opensAt hc C u) (fun p hp => (hR u C hp).1)
  have hcclosed : gradeSeries (φ ⁻¹' closedCone v) g * (1 - PowerSeries.X) ^ r =
      (Qsum q : PowerSeries ℤ) :=
    hmul q _ (fun C _ h => hT q C h) (fun a ha =>
      closedCone_existsUnique_halfCell height hv hq hqpos ha)
  have hcopen : gradeSeries (φ ⁻¹' positiveCone v) g * (1 - PowerSeries.X) ^ r =
      (Qsum (-q) : PowerSeries ℤ) :=
    hmul (-q) _ (fun C _ h => halfCell_neg_mem_positiveCone hq hqpos C h) (fun a ha =>
      positiveCone_existsUnique_halfCell height hv hq hqpos ha)
  have hcoeff (u : E) (k : ℕ) : (Qsum u).coeff k =
      ∑ C : Cell, @Finset.sum (R u C) ℤ _ (FR u C).elems
        (fun p => if k = (g p.val).toNat then 1 else 0) := by
    simp only [Qsum, numerator, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    apply Finset.sum_congr rfl
    intro C _
    rfl
  have hzcone : (0 : E) ∈ closedCone v := ⟨0, fun _ => le_rfl, map_zero _⟩
  obtain ⟨C₀, hC₀, _⟩ := closedCone_existsUnique_halfCell height hv hq hqpos hzcone
  have hR₀ : (0 : A) ∈ R q C₀ := by
    intro i
    have hi : positiveSide (opensAt hc C₀ q i) 0 := by
      simpa only [map_zero, Finsupp.zero_apply] using hC₀ i
    cases e : opensAt hc C₀ q i with
    | false => simp [unitPiece]
    | true => simp [positiveSide, e] at hi
  have hEval : (Qsum q).eval 1 ≠ 0 := by
    change (∑ C : Cell, @numerator (R q C) (FR q C)
      (fun p => (g p.val).toNat)).eval 1 ≠ 0
    simp only [Polynomial.eval_finsetSum, numerator, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact ne_of_gt (Finset.sum_pos'
      (fun C _ => Int.natCast_nonneg (@Fintype.card (R q C) (FR q C)))
      ⟨C₀, Finset.mem_univ C₀, by
        let : Fintype (R q C₀) := FR q C₀
        have h : Nonempty (R q C₀) := ⟨⟨0,hR₀⟩⟩
        exact_mod_cast Fintype.card_pos_iff.mpr h⟩)
  refine ⟨Qsum q, Qsum (-q), hEval, hcclosed, hcopen, ?_, ?_⟩
  · intro k hk
    rw [hcoeff]
    refine Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun p _ => if_neg ?_
    have h := (hR q C p.property).2
    omega
  · intro k
    by_cases hk : k ≤ r
    · rw [if_pos hk, hcoeff, hcoeff]
      apply Finset.sum_congr rfl
      intro C _
      have hset : residues (b C) φ (fun i => !(opensAt hc C q i)) = R (-q) C := by
        apply congrArg (residues (b C) φ)
        funext i
        exact (opensAt_neg hq C i).symm
      let e : R q C ≃ R (-q) C :=
        (reflectResidues (b C) φ (fun i : C.val => z i)
          (fun i => (cellBasis_apply hc C i).symm) (opensAt hc C q)).trans (Equiv.setCongr hset)
      let : Fintype (R q C) := FR q C
      let : Fintype (R (-q) C) := FR (-q) C
      symm
      apply Fintype.sum_equiv e
      intro p
      have hEq : g (e p).val = (r : ℤ) - g p.val := by
        simpa only [e, Equiv.trans_apply, Equiv.setCongr_apply, hcard C]
          using reflectResidues_grade (b C) φ g (fun i : C.val => z i)
            (fun i => (cellBasis_apply hc C i).symm) (fun i => hg i) (opensAt hc C q) p
      have h₁ := (hR q C p.property).1
      have h₂ := (hR (-q) C (e p).property).1
      have he : r - k = (g p.val).toNat ↔ k = (g (e p).val).toNat := by omega
      change (if r - k = (g p.val).toNat then (1 : ℤ) else 0) =
        (if k = (g (e p).val).toNat then (1 : ℤ) else 0)
      exact if_congr he rfl rfl
    · rw [if_neg hk, hcoeff]
      refine Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun p _ => if_neg ?_
      have h := (hR (-q) C p.property).2
      omega

end ConeReciprocity


section LiftedPolytope

variable {ι : Type} {d : ℕ}

private abbrev IntAmbient (d : ℕ) := (Fin d → ℤ) × ℤ
private abbrev RealAmbient (d : ℕ) := (Fin d → ℝ) × ℝ

private def integerLift (d : ℕ) : IntAmbient d →+ RealAmbient d where
  toFun z := (fun i => (z.1 i : ℝ), z.2)
  map_zero' := by ext <;> simp
  map_add' z t := by ext <;> simp

private def liftedSpan (v : ι → Fin d → ℤ) : Submodule ℝ (RealAmbient d) :=
  Submodule.span ℝ (Set.range (fun i => integerLift d (v i, 1)))

private def liftedLattice (v : ι → Fin d → ℤ) : AddSubgroup (IntAmbient d) :=
  (liftedSpan v).toAddSubgroup.comap (integerLift d)

private def latticeLift (v : ι → Fin d → ℤ) : liftedLattice v →+ liftedSpan v where
  toFun z := ⟨integerLift d z.val, z.property⟩
  map_zero' := Subtype.ext (map_zero (integerLift d))
  map_add' z t := Subtype.ext (map_add (integerLift d) z.val t.val)

private def latticeGrade (v : ι → Fin d → ℤ) : liftedLattice v →+ ℤ where
  toFun z := z.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

private def liftedHeight (v : ι → Fin d → ℤ) : liftedSpan v →ₗ[ℝ] ℝ where
  toFun z := z.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def latticeGenerator (v : ι → Fin d → ℤ) (i : ι) : liftedLattice v :=
  ⟨(v i, 1), Submodule.subset_span ⟨i, rfl⟩⟩

private def liftedGenerator (v : ι → Fin d → ℤ) (i : ι) : liftedSpan v :=
  latticeLift v (latticeGenerator v i)

private theorem liftedGenerator_spans (v : ι → Fin d → ℤ) :
    Submodule.span ℝ (Set.range (liftedGenerator v)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (liftedSpan v).subtype) Subtype.val_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

variable [Fintype ι]

private theorem map_combination {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) (v : ι → E) (a : ι → ℝ) :
    f (combination v a) = combination (fun i => f (v i)) a := by
  simp only [combination_apply, map_sum, map_smul]

private theorem combination_single [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (i : ι) :
    combination v (Pi.single i 1) = v i := by
  simp [combination_apply, Pi.single_apply, Finset.sum_ite_eq']

private theorem mem_hull_iff_combination {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) {x : E} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧ combination v a = x := by
  classical
  have hset : (combination v) '' stdSimplex ℝ ι = convexHull ℝ (Set.range v) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    exact congrArg (fun f : ι → E => convexHull ℝ (Set.range f))
      (funext fun i => combination_single v i)
  rw [← hset]
  simp [stdSimplex, and_assoc]

private theorem lift_coefficient_components (v : ι → Fin d → ℤ) (a : ι → ℝ) :
    combination (fun i => integerLift d (v i, 1)) a =
      (combination (fun i j => (v i j : ℝ)) a, ∑ i, a i) := by
  apply Prod.ext
  · simp [combination_apply, Prod.fst_sum, integerLift]
  · simp [combination_apply, Prod.snd_sum, integerLift]

private theorem sum_nonnegative_eq_zero {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : (∑ i, a i) = 0) : a = 0 := by
  funext i
  change a i = 0
  have hl := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  rw [h] at hl
  exact le_antisymm hl (ha i)

private theorem lifted_combination_iff [Nonempty ι] (v : ι → Fin d → ℤ) (n : ℕ)
    (x : Fin d → ℤ) :
    (coefficientFiber (fun i => integerLift d (v i, 1)) (integerLift d (x, n))).Nonempty ↔
      (fun j => (x j : ℝ)) ∈ (n : ℝ) • convexHull ℝ (Set.range fun i j => (v i j : ℝ)) := by
  let w : ι → Fin d → ℝ := fun i j => v i j
  constructor
  · rintro ⟨a, ha, hae⟩
    rw [lift_coefficient_components] at hae
    have hx : combination w a = fun j => (x j : ℝ) := congrArg Prod.fst hae
    have hn : (∑ i, a i) = (n : ℝ) := by simpa [integerLift] using congrArg Prod.snd hae
    cases n with
    | zero =>
      have hzero := sum_nonnegative_eq_zero ha (by simpa using hn)
      rw [hzero, map_zero] at hx
      obtain ⟨i⟩ := ‹Nonempty ι›
      refine ⟨w i, subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
      simpa only [Nat.cast_zero, zero_smul] using hx
    | succ n =>
      have hp : 0 < (n + 1 : ℝ) := by positivity
      let c : ι → ℝ := (n + 1 : ℝ)⁻¹ • a
      have hc : combination w c ∈ convexHull ℝ (Set.range w) :=
        (mem_hull_iff_combination _).mpr ⟨c, fun i => mul_nonneg (inv_nonneg.mpr hp.le) (ha i),
          by simp [c, Pi.smul_apply, ← Finset.mul_sum, hn, hp.ne'], rfl⟩
      refine ⟨combination w c, hc, ?_⟩
      change (↑(n + 1) : ℝ) • combination w c = _
      push_cast
      change (n + 1 : ℝ) • combination w ((n + 1 : ℝ)⁻¹ • a) = _
      rw [map_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, hx]
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨a, ha, hs, hay⟩ := (mem_hull_iff_combination w).mp hy
    refine ⟨(n : ℝ) • a, fun i => mul_nonneg (Nat.cast_nonneg n) (ha i), ?_⟩
    rw [lift_coefficient_components]
    apply Prod.ext
    · change combination w ((n : ℝ) • a) = _
      rw [map_smul, hay]
      exact hxy
    · change (∑ i, (n : ℝ) * a i) = ((n : ℤ) : ℝ)
      rw [← Finset.mul_sum, hs, mul_one, Int.cast_natCast]

private theorem lifted_combination_coe (v : ι → Fin d → ℤ) (a : ι → ℝ) :
    ((combination (liftedGenerator v) a : liftedSpan v) : RealAmbient d) =
      combination (fun i => integerLift d (v i, 1)) a :=
  map_combination (liftedSpan v).subtype (liftedGenerator v) a

private theorem finite_liftedCone_grade_le (v : ι → Fin d → ℤ) (n : ℕ) :
    {p : liftedLattice v | latticeLift v p ∈ closedCone (liftedGenerator v) ∧
      latticeGrade v p ≤ (n : ℤ)}.Finite := by
  classical
  let bound (j : Fin d) : ℤ := (n : ℤ) * ∑ i, |v i j|
  let box : Set (Fin d → ℤ) := {z | ∀ j, z j ∈ Icc (-bound j) (bound j)}
  have hb : box.Finite := Set.Finite.pi' (fun j => Set.finite_Icc _ _)
  have hp : (box ×ˢ (Icc (0 : ℤ) n)).Finite := hb.prod (Set.finite_Icc _ _)
  refine (hp.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro p ⟨⟨a, ha, hae⟩, hnp⟩
  have he := (lifted_combination_coe v a).symm.trans (congrArg Subtype.val hae)
  rw [lift_coefficient_components] at he
  have hes : (∑ i, a i) = ((p.val.2 : ℤ) : ℝ) := congrArg Prod.snd he
  have hx : combination (fun i j => (v i j : ℝ)) a = (fun j => (p.val.1 j : ℝ)) :=
    congrArg Prod.fst he
  have hun : (∑ i, a i) ≤ (n : ℝ) := by
    change p.val.2 ≤ (n : ℤ) at hnp
    rw [hes]
    exact_mod_cast hnp
  have haN (i : ι) : a i ≤ (n : ℝ) :=
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans hun
  have hp0 : (0 : ℤ) ≤ p.val.2 := by
    have hsum : (0 : ℝ) ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
    rw [hes] at hsum
    exact_mod_cast hsum
  refine ⟨fun j => ?_, ⟨hp0, hnp⟩⟩
  have hc : (∑ i, a i * (v i j : ℝ)) = (p.val.1 j : ℝ) := by
    simpa only [combination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx j
  apply abs_le.mp
  have ht : |(p.val.1 j : ℝ)| ≤ (bound j : ℝ) := calc
    _ = |∑ i, a i * (v i j : ℝ)| := by rw [hc]
    _ ≤ ∑ i, |a i * (v i j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, a i * |(v i j : ℝ)| := Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (ha i)]
    _ ≤ ∑ i, (n : ℝ) * |(v i j : ℝ)| :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (haN i) (abs_nonneg _)
    _ = _ := by simp [bound, Finset.mul_sum]
  exact_mod_cast ht

private theorem raw_combination_mem_span (v : ι → Fin d → ℤ) (a : ι → ℝ) :
    combination (fun i => integerLift d (v i, 1)) a ∈ liftedSpan v := by
  rw [combination_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def hullGradeEquiv [Nonempty ι] (v : ι → Fin d → ℤ) (n : ℕ) :
    {x : Fin d → ℤ // (fun j => (x j : ℝ)) ∈
        (n : ℝ) • convexHull ℝ (Set.range fun i j => (v i j : ℝ))} ≃
      gradeSlice ((latticeLift v) ⁻¹' closedCone (liftedGenerator v)) (latticeGrade v) n := by
  let S : Set (Fin d → ℤ) := {x | (fun j => (x j : ℝ)) ∈
    (n : ℝ) • convexHull ℝ (Set.range fun i j => (v i j : ℝ))}
  let f (x : S) : gradeSlice ((latticeLift v) ⁻¹' closedCone (liftedGenerator v))
      (latticeGrade v) n := by
    have hL : (x.val, (n : ℤ)) ∈ liftedLattice v := by
      obtain ⟨a, _, hae⟩ := (lifted_combination_iff v n x.val).mpr x.property
      change integerLift d (x.val, (n : ℤ)) ∈ liftedSpan v
      rw [← hae]
      exact raw_combination_mem_span v a
    let p : liftedLattice v := ⟨(x.val, (n : ℤ)), hL⟩
    refine ⟨p, ?_, rfl⟩
    obtain ⟨a, ha, hae⟩ := (lifted_combination_iff v n x.val).mpr x.property
    exact ⟨a, ha, Subtype.ext ((lifted_combination_coe v a).trans hae)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun z => z.val.val.1) h)
  · intro z
    have hg : z.val.val.2 = (n : ℤ) := z.property.2
    have hz : z.val.val = (z.val.val.1, (n : ℤ)) := Prod.ext rfl hg
    obtain ⟨a, ha, hae⟩ := z.property.1
    have hraw : combination (fun i => integerLift d (v i, 1)) a =
        integerLift d (z.val.val.1, n) := by
      rw [← lifted_combination_coe v a, hae]
      exact congrArg (integerLift d) hz
    let x : S := ⟨z.val.val.1, (lifted_combination_iff v n _).mp ⟨a, ha, hraw⟩⟩
    exact ⟨x, Subtype.ext (Subtype.ext hz.symm)⟩

private theorem gradeSeries_lifted [Nonempty ι] (v : ι → Fin d → ℤ) :
    gradeSeries ((latticeLift v) ⁻¹' closedCone (liftedGenerator v)) (latticeGrade v) =
      OMA.S_mo_463238.ehrhartSeries (convexHull ℝ (Set.range fun i j => (v i j : ℝ))) := by
  apply PowerSeries.ext
  intro n
  have h := Nat.card_congr (hullGradeEquiv v n)
  simp only [gradeSeries, PowerSeries.coeff_mk, OMA.S_mo_463238.ehrhartSeries]
  exact_mod_cast h.symm

end LiftedPolytope


private def witness : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 4, 3, 0]
  invFun := ![4, 0, 1, 3, 2]
  left_inv := by decide
  right_inv := by decide

private instance bruhatDecidable {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    Decidable (bruhatLE u v) := by
  unfold bruhatLE
  infer_instance

private def descentCount {n : ℕ} (v : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, j.val = i.val + 1 ∧ v j < v i).card

private theorem descentCount_eq {n : ℕ} (v : Equiv.Perm (Fin n)) :
    descentCount v = descents v := by
  unfold descentCount descents
  congr 1

private def coefficientCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Equiv.Perm (Fin 5) =>
    bruhatLE v witness ∧ descentCount v = k).card


set_option maxHeartbeats 2000000 in
private theorem small_coefficients :
    coefficientCount 0 = 1 ∧ coefficientCount 1 = 13 ∧ coefficientCount 2 = 9 ∧
      coefficientCount 3 = 1 ∧ coefficientCount 4 = 0 ∧ coefficientCount 5 = 0 := by
  decide

private theorem witness_coeff (k : ℕ) :
    PowerSeries.coeff k (descentPolynomial witness) = (coefficientCount k : ℤ) := by
  classical
  unfold descentPolynomial coefficientCount
  simp only [map_sum, PowerSeries.coeff_X_pow, ← descentCount_eq]
  rw [Finset.sum_boole]
  congr 1
  apply congrArg Finset.card
  ext v
  simp [eq_comm]

private theorem coefficientCount_eq_zero_of_gt {k : ℕ} (hk : 5 < k) :
    coefficientCount k = 0 := by
  unfold coefficientCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro v _ hv
  have hb : descentCount v ≤ 5 := by
    unfold descentCount
    simpa using Finset.card_filter_le Finset.univ
      (fun i : Fin 5 => ∃ j : Fin 5, j.val = i.val + 1 ∧ v j < v i)
  omega

private theorem witness_polynomial :
    descentPolynomial witness = (1 : PowerSeries ℤ) +
      PowerSeries.C 13 * PowerSeries.X + PowerSeries.C 9 * PowerSeries.X ^ 2 +
      PowerSeries.X ^ 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := small_coefficients
  apply PowerSeries.ext
  intro k
  rw [witness_coeff]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_one]
  rcases le_or_gt k 5 with hk | hk
  · interval_cases k <;>
      norm_num [h0, h1, h2, h3, h4, h5]
  · have h₀ : k ≠ 0 := by omega
    have h₁ : k ≠ 1 := by omega
    have h₂ : k ≠ 2 := by omega
    have h₃ : k ≠ 3 := by omega
    simp [coefficientCount_eq_zero_of_gt hk, h₀, h₁, h₂, h₃]


open PowerSeries

private noncomputable def counterNumerator : Polynomial ℤ :=
  1 + Polynomial.C 13 * Polynomial.X ^ 1 + Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.X ^ 3

private noncomputable def reflectedNumerator : Polynomial ℤ :=
  1 + Polynomial.C 9 * Polynomial.X ^ 1 + Polynomial.C 13 * Polynomial.X ^ 2 + Polynomial.X ^ 3

private theorem normalized_series_eq (L : PowerSeries ℤ) (r : ℕ) (P : Polynomial ℤ)
    (h : L * (1 - PowerSeries.X) ^ r = (P : PowerSeries ℤ)) :
    L = (P : PowerSeries ℤ) * (invOneSubPow ℤ r).val := by
  rw [← h, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow ℤ r).inv_val, mul_one]

private theorem equal_normalizations (L : PowerSeries ℤ) (r s : ℕ) (P Q : Polynomial ℤ)
    (h₁ : L * (1 - PowerSeries.X) ^ r = (P : PowerSeries ℤ))
    (h₂ : L * (1 - PowerSeries.X) ^ s = (Q : PowerSeries ℤ))
    (hP : P.eval 1 ≠ 0) (hQ : Q.eval 1 ≠ 0) :
    r = s ∧ P = Q := by
  have impossible (a b : ℕ) (U V : Polynomial ℤ)
      (hU : L * (1 - PowerSeries.X) ^ a = (U : PowerSeries ℤ))
      (hV : L * (1 - PowerSeries.X) ^ b = (V : PowerSeries ℤ))
      (hne : V.eval 1 ≠ 0) (hlt : a < b) : False := by
    have hpow : a + (b - a) = b := by omega
    have hp : U * (1 - Polynomial.X) ^ (b - a) = V := by
      apply Polynomial.coe_injective
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, ← hU]
      rw [mul_assoc, ← pow_add, hpow, hV]
    have he := congrArg (Polynomial.eval 1) hp
    have hpos : b - a ≠ 0 := by omega
    simp [hpos] at he
    exact hne he.symm
  have hr : r = s := by
    rcases lt_trichotomy r s with ht | ht | ht
    · exact (impossible r s P Q h₁ h₂ hQ ht).elim
    · exact ht
    · exact (impossible s r Q P h₂ h₁ hP ht).elim
  exact ⟨hr, Polynomial.coe_injective ℤ (h₁.symm.trans (hr.symm ▸ h₂))⟩

private theorem reflect_counter {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.reflect r counterNumerator = Polynomial.X ^ (r - 3) * reflectedNumerator := by
  have h1 : r - 1 = (r - 3) + 2 := by omega
  have h2 : r - 2 = (r - 3) + 1 := by omega
  have h3 : r = (r - 3) + 3 := by omega
  have hXp : (Polynomial.X : Polynomial ℤ) ^ r =
      Polynomial.X ^ (r - 3) * Polynomial.X ^ 3 := by rw [← pow_add, ← h3]
  simp only [counterNumerator, reflectedNumerator, Polynomial.reflect_add, Polynomial.reflect_one,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_monomial,
    Polynomial.revAt_le (show 1 ≤ r by omega), Polynomial.revAt_le (show 2 ≤ r by omega),
    Polynomial.revAt_le hr, h1, h2, hXp, pow_add]
  ring

private theorem invOneSubPow_low (r : ℕ) :
    PowerSeries.constantCoeff (invOneSubPow ℤ r).val = 1 ∧
      PowerSeries.coeff 1 (invOneSubPow ℤ r).val = (r : ℤ) := by
  cases r with
  | zero => simp [invOneSubPow_zero]
  | succ r =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose]
    simp [Nat.choose_succ_self_right]

private theorem reversed_counts
    (r : ℕ) (C D : PowerSeries ℤ) (Q : Polynomial ℤ)
    (hC : C * (1 - PowerSeries.X) ^ r = (counterNumerator : PowerSeries ℤ))
    (hD : D * (1 - PowerSeries.X) ^ r = (Q : PowerSeries ℤ))
    (hdeg : ∀ k > r, counterNumerator.coeff k = 0)
    (hflip : ∀ k, Q.coeff k = if k ≤ r then counterNumerator.coeff (r - k) else 0) :
    PowerSeries.coeff 1 C = (r : ℤ) + 13 ∧
      PowerSeries.coeff (r - 3) D = 1 ∧
      PowerSeries.coeff (r - 3 + 1) D = (r : ℤ) + 9 := by
  have hr : 3 ≤ r := by
    by_contra! h
    have hn := hdeg 3 h
    norm_num [counterNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X] at hn
  have hQ : Q = Polynomial.reflect r counterNumerator := by
    ext k
    rw [hflip, Polynomial.coeff_reflect]
    by_cases hk : k ≤ r
    · rw [if_pos hk, Polynomial.revAt_le hk]
    · rw [if_neg hk, Polynomial.revAt_eq_self_of_lt (lt_of_not_ge hk), hdeg _ (lt_of_not_ge hk)]
  obtain ⟨h0, h1⟩ := invOneSubPow_low r
  have hC0 : PowerSeries.constantCoeff (counterNumerator : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    norm_num [counterNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hC1 : PowerSeries.coeff 1 (counterNumerator : PowerSeries ℤ) = 13 := by
    rw [Polynomial.coeff_coe]
    norm_num [counterNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hD0 : PowerSeries.constantCoeff (reflectedNumerator : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    norm_num [reflectedNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hD1 : PowerSeries.coeff 1 (reflectedNumerator : PowerSeries ℤ) = 9 := by
    rw [Polynomial.coeff_coe]
    norm_num [reflectedNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hclosed : PowerSeries.coeff 1
      ((counterNumerator : PowerSeries ℤ) * (invOneSubPow ℤ r).val) = (r : ℤ) + 13 := by
    simp only [PowerSeries.coeff_one_mul, h0, h1, hC0, hC1, mul_one]
    omega
  have hopen0 : PowerSeries.coeff 0
      ((reflectedNumerator : PowerSeries ℤ) * (invOneSubPow ℤ r).val) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, h0, hD0, one_mul]
  have hopen1 : PowerSeries.coeff 1
      ((reflectedNumerator : PowerSeries ℤ) * (invOneSubPow ℤ r).val) = (r : ℤ) + 9 := by
    simp only [PowerSeries.coeff_one_mul, h0, h1, hD0, hD1, mul_one]
    omega
  have he : D = PowerSeries.X ^ (r - 3) *
      ((reflectedNumerator : PowerSeries ℤ) * (invOneSubPow ℤ r).val) := by
    rw [normalized_series_eq _ _ _ hD, hQ, reflect_counter hr]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [normalized_series_eq _ _ _ hC]
    exact hclosed
  · rw [he, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    exact hopen0
  · rw [he, PowerSeries.coeff_X_pow_mul', if_pos (by omega : r - 3 ≤ r - 3 + 1),
      show r - 3 + 1 - (r - 3) = 1 by omega]
    exact hopen1


private theorem no_lifted_counterNumerator {ι : Type} [Fintype ι] [Nonempty ι] {d s : ℕ}
    (v : ι → Fin d → ℤ)
    (he : OMA.S_mo_463238.ehrhartSeries
        (convexHull ℝ (Set.range fun i j => (v i j : ℝ))) *
      (1 - PowerSeries.X) ^ s = (counterNumerator : PowerSeries ℤ)) : False := by
  classical
  let r := Module.finrank ℝ (liftedSpan v)
  let g := latticeGrade v
  let f := latticeLift v
  let S := f ⁻¹' closedCone (liftedGenerator v)
  let T := f ⁻¹' positiveCone (liftedGenerator v)
  have hNorm : gradeSeries S g * (1 - PowerSeries.X) ^ s =
      (counterNumerator : PowerSeries ℤ) := by
    rw [show gradeSeries S g = _ from gradeSeries_lifted v]
    exact he
  have hData := paired_cone_numerators f g (liftedHeight v) (latticeGenerator v)
    (fun _ => rfl) (fun _ => rfl) (liftedGenerator_spans v) (finite_liftedCone_grade_le v)
  obtain ⟨P, Q, hP, hS, hT, hdeg, hflip⟩ := hData
  have hCounter : counterNumerator.eval 1 ≠ 0 := by norm_num [counterNumerator]
  have hNormEq := equal_normalizations (gradeSeries S g) r s P counterNumerator
    hS hNorm hP hCounter
  have hEqP := hNormEq.2
  subst P
  have hcounts := reversed_counts r (gradeSeries S g) (gradeSeries T g) Q hS hT hdeg hflip
  obtain ⟨hC, hD0, hD1⟩ := hcounts
  simp only [gradeSeries, PowerSeries.coeff_mk] at hC hD0 hD1
  have hpos : 0 < Nat.card (gradeSlice T g (r - 3)) := by omega
  obtain ⟨z⟩ := (Nat.card_pos_iff.mp hpos).1
  have hfin : Finite (gradeSlice T g (r - 3 + 1)) := by
    apply Set.Finite.subset (finite_liftedCone_grade_le v (r - 3 + 1))
    intro a ha
    obtain ⟨b, hb, hba⟩ : f a ∈ positiveCone (liftedGenerator v) := ha.1
    exact ⟨⟨b, fun i => (hb i).le, hba⟩, ha.2.le⟩
  let : Finite (gradeSlice T g (r - 3 + 1)) := hfin
  let injection (p : gradeSlice S g 1) : gradeSlice T g (r - 3 + 1) :=
    ⟨z.val + p.val, by
      change f (z.val + p.val) ∈ positiveCone (liftedGenerator v)
      rw [map_add]
      exact positiveCone_add_closedCone z.property.1 p.property.1,
      by rw [map_add, z.property.2, p.property.2, Nat.cast_add, Nat.cast_one]⟩
  have hle := Nat.card_le_card_of_injective injection
    (fun x y h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
  omega

private theorem neg_main : ¬ (type_of% @OMA.S_mo_463238.main) := by
  intro h
  obtain ⟨d, V, hV, hP⟩ := h 5 witness
  let v : V → Fin d → ℤ := Subtype.val
  let : Nonempty V := hV.to_subtype
  let P := convexHull ℝ (realPoint '' (V : Set (Fin d → ℤ)))
  let s := Module.finrank ℝ (affineSpan ℝ P).direction + 1
  have hSet : (Set.range fun (i : V) j => (v i j : ℝ)) =
      realPoint '' (V : Set (Fin d → ℤ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
  apply no_lifted_counterNumerator v (s := s)
  rw [hSet]
  change ehrhartSeries P * (1 - PowerSeries.X) ^ s = _
  change ehrhartSeries P * (1 - PowerSeries.X) ^ s = descentPolynomial witness at hP
  rw [hP, witness_polynomial]
  simp only [counterNumerator, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, pow_one]

end BruhatEhrhart

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463238.main) :=
  BruhatEhrhart.neg_main
