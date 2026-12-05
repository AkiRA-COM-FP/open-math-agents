import OMAStatements.S_mo_356416

/-!
# A homogeneous monomial-basis counterexample

Over the field of three elements, write the algebra as k[u,v]/(u²,v³),
with the original variables x = u + v and y = u - v. The bases differ only
by taking y² or xy. The coefficient of uv² supplies the Frobenius pairing.

Evaluation on generators identifies the endomorphism blocks with intersections
of principal ideals. The blocks that factor through finite free modules are the
products of those ideals. Counting the blocks gives stable ring cardinalities
3^33 and 3^31.
-/

open scoped DirectSum DualNumber
open Polynomial

namespace OMA.MonomialBasisCounterexample

noncomputable section

section PrincipalBlocks

variable {A : Type*} [CommRing A]

private def principal (a : A) : Ideal A := Ideal.span ({a} : Set A)

private def generator (a : A) : principal a :=
  ⟨a, Ideal.subset_span (Set.mem_singleton a)⟩

private lemma mem_principal_iff (a z : A) :
    z ∈ principal a ↔ ∃ c : A, c * a = z := by
  rw [principal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_comm, ← hc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, mul_comm c a⟩

private lemma exists_smul_generator (a : A) (z : principal a) :
    ∃ c : A, c • generator a = z := by
  obtain ⟨c, hc⟩ := (mem_principal_iff a z).mp z.property
  exact ⟨c, Subtype.ext hc⟩

private lemma ann_double {K : Type*} [Field K] [Algebra K A]
    [FiniteDimensional K A] (ℓ : A →ₗ[K] K)
    (hℓ : (LinearMap.compr₂ (LinearMap.mul K A) ℓ).Nondegenerate) (a z : A) :
    (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a := by
  let B : LinearMap.BilinForm K A := LinearMap.compr₂ (LinearMap.mul K A) ℓ
  let W : Submodule K A := (principal a).restrictScalars K
  have hR : B.IsRefl := by
    intro x y h
    change ℓ (x * y) = 0 at h
    change ℓ (y * x) = 0
    rw [mul_comm y x]
    exact h
  have horth (r : A) : r ∈ B.orthogonal W ↔ r * a = 0 := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      apply hℓ.2
      intro s
      have hs : a * s ∈ W := (mem_principal_iff a (a * s)).mpr ⟨s, mul_comm _ _⟩
      have hh := h (a * s) hs
      change ℓ (s * (r * a)) = 0
      change ℓ ((a * s) * r) = 0 at hh
      have he : s * (r * a) = (a * s) * r := by ring
      rw [he]
      exact hh
    · intro h w hw
      obtain ⟨c, hc⟩ := (mem_principal_iff a w).mp hw
      change ℓ (w * r) = 0
      rw [← hc, show (c * a) * r = c * (r * a) by ring, h, mul_zero, map_zero]
  constructor
  · intro hz
    change z ∈ W
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hℓ hR W,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro r hr
    change ℓ (r * z) = 0
    rw [hz r ((horth r).mp hr), map_zero]
  · intro hz r hr
    obtain ⟨c, hc⟩ := (mem_principal_iff a z).mp hz
    rw [← hc, show r * (c * a) = c * (r * a) by ring, hr, mul_zero]

private lemma map_generator_ann {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    (f : principal a →ₗ[A] M) {c : A} (hc : c * a = 0) : c • f (generator a) = 0 := by
  have h : c • generator a = 0 := Subtype.ext hc
  rw [← map_smul, h, map_zero]

private lemma generator_ext {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    {f g : principal a →ₗ[A] M} (h : f (generator a) = g (generator a)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := exists_smul_generator a x
  simp [h]

private def coefficient (a : A) (z : principal a) : A :=
  Classical.choose (exists_smul_generator a z)

private lemma coefficient_spec (a : A) (z : principal a) :
    coefficient a z • generator a = z :=
  Classical.choose_spec (exists_smul_generator a z)

private lemma scalar_value_unique {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    {m : M} (hm : ∀ c : A, c * a = 0 → c • m = 0) {c d : A}
    (h : c • generator a = d • generator a) : c • m = d • m := by
  have h' : c * a = d * a := congrArg Subtype.val h
  have hz : (c - d) * a = 0 := by rw [sub_mul, h', sub_self]
  exact sub_eq_zero.mp (by simpa only [sub_smul] using hm (c - d) hz)

private def mapFromPrincipal {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    (m : M) (hm : ∀ c : A, c * a = 0 → c • m = 0) : principal a →ₗ[A] M where
  toFun z := coefficient a z • m
  map_add' x y := by
    change coefficient a (x + y) • m = coefficient a x • m + coefficient a y • m
    rw [← add_smul]
    apply scalar_value_unique hm
    rw [coefficient_spec, add_smul, coefficient_spec, coefficient_spec]
  map_smul' c x := by
    change coefficient a (c • x) • m = c • (coefficient a x • m)
    rw [← mul_smul]
    apply scalar_value_unique hm
    rw [coefficient_spec, mul_smul, coefficient_spec]

private lemma mapFromPrincipal_generator {a : A} {M : Type*} [AddCommGroup M] [Module A M]
    (m : M) (hm : ∀ c : A, c * a = 0 → c • m = 0) :
    mapFromPrincipal m hm (generator a) = m := by
  change coefficient a (generator a) • m = m
  calc
    _ = (1 : A) • m := scalar_value_unique hm (by rw [coefficient_spec, one_smul])
    _ = m := one_smul _ _

section MatrixBlocks

variable {ι : Type*} [DecidableEq ι] (a : ι → A)

private abbrev Pieces (i : ι) := ↥(principal (a i))
private abbrev Total := ⨁ i : ι, Pieces a i

private def row (i : ι) : Pieces a i →ₗ[A] Total a :=
  DirectSum.lof A ι (Pieces a) i

private def col (i : ι) : Total a →ₗ[A] Pieces a i :=
  DirectSum.component A ι (Pieces a) i

private def block (f : Module.End A (Total a)) (i j : ι) :
    Pieces a i →ₗ[A] Pieces a j :=
  (col a j).comp (f.comp (row a i))

private def blockCoeff (f : Module.End A (Total a)) (i j : ι) : A :=
  block a f i j (generator (a i))

private lemma col_row (i : ι) (z : Pieces a i) : col a i (row a i z) = z :=
  DirectSum.component.lof_self A i z

private lemma col_row_ne {i j : ι} (h : i ≠ j) (z : Pieces a i) :
    col a j (row a i z) = 0 := by
  simp [col, row, DirectSum.component.of, h]

private lemma ext_blocks {f g : Module.End A (Total a)}
    (h : ∀ i j, block a f i j = block a g i j) : f = g := by
  apply DirectSum.linearMap_ext A
  intro i
  apply LinearMap.ext
  intro z
  apply DirectSum.ext
  intro j
  exact DFunLike.congr_fun (h i j) z

private lemma ext_blockCoeff {f g : Module.End A (Total a)}
    (h : ∀ i j, blockCoeff a f i j = blockCoeff a g i j) : f = g := by
  apply ext_blocks a
  intro i j
  apply generator_ext
  exact Subtype.ext (h i j)

private def Intersections := ∀ i j : ι, ↥(principal (a i) ⊓ principal (a j))

private def endCoordinates (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a)
    (f : Module.End A (Total a)) : Intersections a :=
  fun i j => ⟨blockCoeff a f i j, (hAnn _ _).mp (fun _ hr =>
    congrArg Subtype.val (map_generator_ann (block a f i j) hr)),
    (block a f i j (generator (a i))).property⟩

variable [Fintype ι]

private lemma sum_rows (z : Total a) : ∑ i, row a i (col a i z) = z := by
  apply DirectSum.ext
  intro j
  change col a j (∑ i, row a i (col a i z)) = col a j z
  rw [map_sum, Finset.sum_eq_single j]
  · exact col_row a j _
  · intro i _ hij
    exact col_row_ne a hij _
  · simp

private def assemble (blocks : ∀ i j : ι, Pieces a i →ₗ[A] Pieces a j) :
    Module.End A (Total a) :=
  DirectSum.toModule A ι (Total a) (fun i => ∑ j, (row a j).comp (blocks i j))

private lemma block_assemble (blocks : ∀ i j : ι, Pieces a i →ₗ[A] Pieces a j) (i j : ι) :
    block a (assemble a blocks) i j = blocks i j := by
  apply LinearMap.ext
  intro z
  change col a j (assemble a blocks (row a i z)) = blocks i j z
  rw [assemble, row, DirectSum.toModule_lof]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · exact col_row a j _
  · intro k _ hkj
    exact col_row_ne a hkj _
  · simp

set_option maxHeartbeats 800000 in
private lemma endCoordinates_bijective
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a) :
    Function.Bijective (endCoordinates a hAnn) := by
  constructor
  · intro f g he
    exact ext_blockCoeff a (fun i j => congrArg (fun v : Intersections a => (v i j).val) he)
  · intro v
    have hmul (i j : ι) (r : A) (hr : r * a i = 0) :
        r • (⟨(v i j).val, (v i j).property.2⟩ : Pieces a j) = 0 :=
      Subtype.ext ((hAnn _ _).mpr (v i j).property.1 r hr)
    let bs (i j : ι) : Pieces a i →ₗ[A] Pieces a j :=
      mapFromPrincipal (⟨(v i j).val, (v i j).property.2⟩ : Pieces a j) (hmul i j)
    refine ⟨assemble a bs, ?_⟩
    funext i j
    apply Subtype.ext
    change (block a (assemble a bs) i j (generator (a i)) : A) = (v i j).val
    rw [block_assemble]
    simp only [bs, mapFromPrincipal_generator]

private lemma blockCoeff_mul_sum (f g : Module.End A (Total a)) (i j : ι) :
    blockCoeff a (f * g) i j =
      ∑ l, (block a f l j (block a g i l (generator (a i))) : A) := by
  let z := g (row a i (generator (a i)))
  calc
    blockCoeff a (f * g) i j = (col a j (f z) : A) := rfl
    _ = (col a j (f (∑ l, row a l (col a l z))) : A) :=
      congrArg (fun v => (col a j (f v) : A)) (sum_rows a z).symm
    _ = _ := by
      simp only [map_sum, block, LinearMap.comp_apply, z]
      exact Submodule.coe_sum _ _ _

private def factorsByBlock (f : Module.End A (Total a)) : Prop :=
  ∀ i j, blockCoeff a f i j ∈ principal (a i * a j)

private lemma factorsByBlock_left (f g : Module.End A (Total a))
    (hg : factorsByBlock a g) : factorsByBlock a (f * g) := by
  intro i j
  rw [blockCoeff_mul_sum]
  apply Ideal.sum_mem _
  intro l _
  obtain ⟨c, hc⟩ := (mem_principal_iff _ _).mp (hg i l)
  have he : block a g i l (generator (a i)) = (c * a i) • generator (a l) := by
    apply Subtype.ext
    exact hc.symm.trans (mul_assoc _ _ _).symm
  rw [he, map_smul]
  obtain ⟨d, hd⟩ := (mem_principal_iff _ _).mp (block a f l j (generator (a l))).property
  refine (mem_principal_iff _ _).mpr ⟨c * d, ?_⟩
  change (c * d) * (a i * a j) = (c * a i) * blockCoeff a f l j
  change d * a j = blockCoeff a f l j at hd
  rw [← hd]
  ring

private lemma factorsByBlock_right
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a)
    (f g : Module.End A (Total a)) (hf : factorsByBlock a f) :
    factorsByBlock a (f * g) := by
  intro i j
  rw [blockCoeff_mul_sum]
  apply Ideal.sum_mem _
  intro l _
  obtain ⟨c, hc⟩ := exists_smul_generator _ (block a g i l (generator (a i)))
  obtain ⟨d, hd⟩ := (mem_principal_iff _ _).mp (hf l j)
  obtain ⟨e, he⟩ := (mem_principal_iff _ _).mp
    ((endCoordinates a hAnn g i l).property.1)
  rw [← hc, map_smul]
  refine (mem_principal_iff _ _).mpr ⟨d * e, ?_⟩
  change (d * e) * (a i * a j) = c * blockCoeff a f l j
  have hh : c * a l = e * a i := (congrArg Subtype.val hc).trans he.symm
  rw [← hd]
  calc
    _ = d * (e * a i) * a j := by ring
    _ = d * (c * a l) * a j := by rw [hh]
    _ = _ := by ring

private def blockFactorIdeal
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a) :
    TwoSidedIdeal (Module.End A (Total a)) :=
  TwoSidedIdeal.mk' {f | factorsByBlock a f}
    (fun i j => by simp [blockCoeff, block])
    (fun hf hg i j => by
      have h := Ideal.add_mem _ (hf i j) (hg i j)
      simpa [blockCoeff, block, map_add] using h)
    (fun hf i j => by
      have h := (principal (a i * a j)).neg_mem (hf i j)
      simpa [blockCoeff, block, map_neg] using h)
    (fun hg => factorsByBlock_left a _ _ hg)
    (fun hf => factorsByBlock_right a hAnn _ _ hf)

private lemma mem_blockFactorIdeal
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a)
    (f : Module.End A (Total a)) :
    f ∈ blockFactorIdeal a hAnn ↔ factorsByBlock a f := by
  unfold blockFactorIdeal
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

private def Factorization (f : Module.End A (Total a)) : Prop :=
  ∃ (d : ℕ) (s : Total a →ₗ[A] (Fin d → A)) (t : (Fin d → A) →ₗ[A] Total a),
    t.comp s = f

omit [Fintype ι] in
private lemma factorsByBlock_of_factorization
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a)
    (f : Module.End A (Total a)) (hf : Factorization a f) : factorsByBlock a f := by
  obtain ⟨d, s, t, rfl⟩ := hf
  intro i j
  let v := s (row a i (generator (a i)))
  have hv (l : Fin d) : v l ∈ principal (a i) := by
    apply (hAnn _ _).mp
    intro r hr
    exact map_generator_ann ((LinearMap.proj l).comp (s.comp (row a i))) hr
  have hs : (∑ l, v l • Pi.single l (1 : A)) = v := by
    funext l
    simp [Pi.single_apply]
  have hc : blockCoeff a (t.comp s) i j = ∑ l,
      v l * (col a j (t (Pi.single l (1 : A))) : A) := by
    change (col a j (t v) : A) = _
    conv_lhs => rw [← hs]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      smul_eq_mul]
  rw [hc]
  apply Ideal.sum_mem _
  intro l _
  obtain ⟨c, hc⟩ := (mem_principal_iff _ _).mp (hv l)
  obtain ⟨e, he⟩ := (mem_principal_iff _ _).mp (col a j (t (Pi.single l (1 : A)))).property
  refine (mem_principal_iff _ _).mpr ⟨c * e, ?_⟩
  rw [← hc, ← he]
  ring

private def elementary (f : Module.End A (Total a)) (i j : ι) :
    Module.End A (Total a) :=
  (row a j).comp ((block a f i j).comp (col a i))

private lemma sum_elementary (f : Module.End A (Total a)) :
    (∑ i, ∑ j, elementary a f i j) = f := by
  apply LinearMap.ext
  intro z
  calc
    (∑ i, ∑ j, elementary a f i j) z =
        ∑ i, ∑ j, row a j (col a j (f (row a i (col a i z)))) := by
      simp only [LinearMap.sum_apply, elementary, block, LinearMap.comp_apply]
    _ = ∑ i, f (row a i (col a i z)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_rows a _
    _ = f z := by rw [← map_sum, sum_rows]

omit [Fintype ι] in
private lemma elementary_factorization (f : Module.End A (Total a))
    (hf : factorsByBlock a f) (i j : ι) :
    Factorization a (elementary a f i j) := by
  obtain ⟨c, hc⟩ := (mem_principal_iff _ _).mp (hf i j)
  let s : Total a →ₗ[A] (Fin 1 → A) :=
    LinearMap.pi (fun _ => (principal (a i)).subtype.comp (col a i))
  let t : (Fin 1 → A) →ₗ[A] Total a :=
    (LinearMap.proj (0 : Fin 1)).smulRight (row a j (c • generator (a j)))
  refine ⟨1, s, t, ?_⟩
  have hmap : (block a f i j) =
      ((principal (a i)).subtype).smulRight (c • generator (a j)) := by
    apply generator_ext
    apply Subtype.ext
    change blockCoeff a f i j = a i * (c * a j)
    rw [← hc]
    ring
  apply LinearMap.ext
  intro z
  change ((col a i z : Pieces a i) : A) • row a j (c • generator (a j)) =
    row a j (block a f i j (col a i z))
  rw [hmap, ← map_smul]
  rfl

private lemma factorIdeal_eq
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a) :
    TwoSidedIdeal.span {f | Factorization a f} = blockFactorIdeal a hAnn := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    intro f hf
    exact (mem_blockFactorIdeal a hAnn f).mpr (factorsByBlock_of_factorization a hAnn f hf)
  · intro f hf
    rw [← sum_elementary a f]
    apply sum_mem
    intro i _
    apply sum_mem
    intro j _
    exact TwoSidedIdeal.subset_span (elementary_factorization a f
      ((mem_blockFactorIdeal a hAnn f).mp hf) i j)

private lemma principal_product_le_intersection (p q : A) :
    principal (p * q) ≤ principal p ⊓ principal q := by
  intro z hz
  obtain ⟨c, hc⟩ := (mem_principal_iff _ _).mp hz
  exact ⟨(mem_principal_iff _ _).mpr ⟨c * q, by rw [← hc]; ring⟩,
    (mem_principal_iff _ _).mpr ⟨c * p, by rw [← hc]; ring⟩⟩

private def factorCoordinates
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a)
    (f : blockFactorIdeal a hAnn) : ∀ i j : ι, ↥(principal (a i * a j)) :=
  fun i j => ⟨blockCoeff a f.val i j, (mem_blockFactorIdeal a hAnn f.val).mp f.property i j⟩

private lemma factorCoordinates_bijective
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a) :
    Function.Bijective (factorCoordinates a hAnn) := by
  constructor
  · intro f g h
    apply Subtype.ext
    exact ext_blockCoeff a (fun i j => congrArg
      (fun v : ∀ i j : ι, ↥(principal (a i * a j)) => (v i j).val) h)
  · intro v
    let w : Intersections a := fun i j =>
      ⟨(v i j).val, principal_product_le_intersection _ _ (v i j).property⟩
    obtain ⟨f, hf⟩ := (endCoordinates_bijective a hAnn).2 w
    have hs (i j : ι) : blockCoeff a f i j = (v i j).val :=
      congrArg (fun e : Intersections a => (e i j).val) hf
    have hm : f ∈ blockFactorIdeal a hAnn :=
      (mem_blockFactorIdeal a hAnn f).mpr (fun i j => hs i j ▸ (v i j).property)
    refine ⟨⟨f, hm⟩, ?_⟩
    funext i j
    exact Subtype.ext (hs i j)

private lemma card_ringCon_mul_card {B : Type*} [Ring B] (I : TwoSidedIdeal B) :
    Nat.card I.ringCon.Quotient * Nat.card ↥I = Nat.card B := by
  let H : AddSubgroup B :=
    { carrier := I
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      neg_mem' := I.neg_mem }
  have he (x y : B) : I.ringCon.toSetoid x y ↔ QuotientAddGroup.leftRel H x y := by
    rw [QuotientAddGroup.leftRel_apply]
    change I.ringCon x y ↔ -x + y ∈ I
    rw [I.rel_iff]
    constructor
    · intro h
      simpa [neg_sub, sub_eq_add_neg, add_comm] using I.neg_mem h
    · intro h
      simpa [neg_add, sub_eq_add_neg, add_comm] using I.neg_mem h
  let e : I.ringCon.Quotient ≃ B ⧸ H := Quotient.congrRight he
  rw [Nat.card_congr e]
  exact H.index_mul_card

private lemma stable_cardinality [Finite A]
    (hAnn : ∀ a z : A, (∀ r : A, r * a = 0 → r * z = 0) ↔ z ∈ principal a) :
    Nat.card (OMA.S_mo_356416.stableEnd A (Total a)) *
      (∏ i, ∏ j, Nat.card ↥(principal (a i * a j))) =
      ∏ i, ∏ j, Nat.card ↥(principal (a i) ⊓ principal (a j)) := by
  let e := Equiv.ofBijective (endCoordinates a hAnn) (endCoordinates_bijective a hAnn)
  let f := Equiv.ofBijective (factorCoordinates a hAnn) (factorCoordinates_bijective a hAnn)
  have hEnd : Nat.card (Module.End A (Total a)) =
      ∏ i, ∏ j, Nat.card ↥(principal (a i) ⊓ principal (a j)) := by
    rw [Nat.card_congr e]
    unfold Intersections
    simp only [Nat.card_pi]
  have hI : Nat.card ↥(blockFactorIdeal a hAnn) =
      ∏ i, ∏ j, Nat.card ↥(principal (a i * a j)) := by
    rw [Nat.card_congr f]
    simp only [Nat.card_pi]
  change Nat.card (TwoSidedIdeal.span {f | Factorization a f}).ringCon.Quotient * _ = _
  rw [factorIdeal_eq a hAnn, ← hI, ← hEnd]
  exact card_ringCon_mul_card (blockFactorIdeal a hAnn)

end MatrixBlocks

end PrincipalBlocks


universe w

private def k : Type w := ULift.{w, 0} (ZMod 3)

private instance : Field k.{w} := inferInstanceAs (Field (ULift.{w, 0} (ZMod 3)))
private instance : Fintype k.{w} := inferInstanceAs (Fintype (ULift.{w, 0} (ZMod 3)))
private instance : DecidableEq k.{w} := inferInstanceAs (DecidableEq (ULift.{w, 0} (ZMod 3)))
private abbrev R := MvPolynomial (Fin 2) k.{w}

private def X₀ : R.{w} := MvPolynomial.X 0
private def X₁ : R.{w} := MvPolynomial.X 1

private def relationIdeal : Ideal R.{w} := Ideal.span ({(X₀ + X₁) ^ 2, (X₀ - X₁) ^ 3} : Set R.{w})

private abbrev A := R.{w} ⧸ relationIdeal

private def quotientMap : R.{w} →ₐ[k.{w}] A.{w} := Ideal.Quotient.mkₐ k.{w} relationIdeal

private def x : A.{w} := quotientMap X₀
private def y : A.{w} := quotientMap X₁

private def u : A.{w} := -(x + y)
private def v : A.{w} := y - x

private lemma u_sq : (u : A.{w}) ^ 2 = 0 := by
  have h : ((x : A.{w}) + y) ^ 2 = 0 := by
    rw [x, y, ← map_add, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  calc
    u ^ 2 = (x + y) ^ 2 := by unfold u; ring
    _ = 0 := h

private lemma v_cube : (v : A.{w}) ^ 3 = 0 := by
  have h : ((x : A.{w}) - y) ^ 3 = 0 := by
    rw [x, y, ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  calc
    v ^ 3 = -((x - y) ^ 3) := by unfold v; ring
    _ = 0 := by simp [h]

private lemma two_eq_neg_one (S : Type*) [CommRing S] [Algebra k.{w} S] : (2 : S) = -1 := by
  have h : (3 : S) = 0 := calc
    (3 : S) = algebraMap k.{w} S ((3 : ℕ) : k.{w}) := (map_natCast (algebraMap k.{w} S) 3).symm
    _ = 0 := by rw [show ((3 : ℕ) : k.{w}) = 0 by decide, map_zero]
  calc
    (2 : S) = 3 - 1 := by ring
    _ = -1 := by rw [h, zero_sub]

private lemma u_add_v : (u : A.{w}) + v = x := calc
  _ = -(2 : A.{w}) * x := by unfold u v; ring
  _ = _ := by rw [two_eq_neg_one A.{w}]; simp

private lemma u_sub_v : (u : A.{w}) - v = y := calc
  _ = -(2 : A.{w}) * y := by unfold u v; ring
  _ = _ := by rw [two_eq_neg_one A.{w}]; simp

private def cubic : k.{w}[X] := Polynomial.X ^ 3

private abbrev T : Type w := AdjoinRoot cubic.{w}
private abbrev B := DualNumber T.{w}

private def rootV : T.{w} := AdjoinRoot.root cubic
private def vB : B.{w} := TrivSqZeroExt.inlAlgHom k.{w} T.{w} T.{w} rootV
private def uB : B.{w} := DualNumber.eps

private lemma rootV_cube : (rootV : T.{w}) ^ 3 = 0 := by
  unfold rootV AdjoinRoot.root
  rw [← map_pow]
  exact AdjoinRoot.mk_self

private lemma vB_cube : (vB : B.{w}) ^ 3 = 0 := by
  simp [vB, rootV_cube]

private lemma uB_sq : (uB : B.{w}) ^ 2 = 0 := by
  simp [uB, pow_two]

private def evalXY : R.{w} →ₐ[k.{w}] B.{w} := MvPolynomial.aeval ![uB + vB, uB - vB]

private lemma eval_X0 : evalXY.{w} X₀ = uB + vB := by simp [evalXY, X₀]
private lemma eval_X1 : evalXY.{w} X₁ = uB - vB := by simp [evalXY, X₁]

private lemma keep_ideal : relationIdeal.{w} ≤ RingHom.ker evalXY.toRingHom := by
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · change evalXY ((X₀ + X₁) ^ 2) = 0
    rw [map_pow, map_add, eval_X0, eval_X1, show (uB + vB) + (uB - vB) = 2 * uB by ring,
      mul_pow, uB_sq, mul_zero]
  · change evalXY ((X₀ - X₁) ^ 3) = 0
    rw [map_pow, map_sub, eval_X0, eval_X1, show (uB + vB) - (uB - vB) = 2 * vB by ring,
      mul_pow, vB_cube, mul_zero]

private def toB : A.{w} →ₐ[k.{w}] B.{w} :=
  Ideal.Quotient.liftₐ relationIdeal evalXY (fun _ hz => keep_ideal hz)

private lemma toB_x : toB.{w} x = uB + vB := eval_X0
private lemma toB_y : toB.{w} y = uB - vB := eval_X1
private lemma toB_u : toB.{w} u = uB := by
  rw [u, map_neg, map_add, toB_x, toB_y,
    show (uB + vB) + (uB - vB) = 2 * uB by ring, two_eq_neg_one B.{w}]
  ring
private lemma toB_v : toB.{w} v = vB := by
  rw [v, map_sub, toB_x, toB_y,
    show (uB - vB) - (uB + vB) = -(2 : B.{w}) * vB by ring, two_eq_neg_one B.{w}]
  ring

private def fromT : T.{w} →ₐ[k.{w}] A.{w} :=
  AdjoinRoot.liftAlgHom cubic (Algebra.ofId k.{w} A.{w}) v (by simp [cubic, v_cube])

private lemma fromT_root : fromT.{w} rootV = v := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private def fromB : B.{w} →ₐ[k.{w}] A.{w} :=
  DualNumber.lift ⟨(fromT, u), by
    exact ⟨by simpa only [pow_two] using u_sq, fun _ => Commute.all _ _⟩⟩

private lemma fromB_u : fromB.{w} uB = u := by
  simp [fromB, uB, DualNumber.lift_apply_apply]

private lemma fromB_v : fromB.{w} vB = v := by
  simp [fromB, vB, DualNumber.lift_apply_apply, fromT_root]

private lemma left_inverse : Function.LeftInverse fromB.{w} toB := by
  have hcomp : fromB.comp (toB.comp quotientMap) = quotientMap := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change fromB (toB x) = x
      rw [toB_x, map_add, fromB_u, fromB_v, u_add_v]
    · change fromB (toB y) = y
      rw [toB_y, map_sub, fromB_u, fromB_v, u_sub_v]
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun hcomp p

private lemma right_inverse : Function.RightInverse fromB.{w} toB := by
  have hc : toB.comp fromT = TrivSqZeroExt.inlAlgHom k.{w} T.{w} T.{w} := by
    apply AdjoinRoot.algHom_ext
    change toB (fromT rootV) = vB
    rw [fromT_root, toB_v]
  have hstep (t : T.{w}) : toB (fromT t) = TrivSqZeroExt.inlAlgHom k.{w} T.{w} T.{w} t :=
    DFunLike.congr_fun hc t
  intro b
  simp only [fromB, DualNumber.lift_apply_apply, map_add, map_mul, hstep, toB_u]
  exact DFunLike.congr_fun (DualNumber.lift_inlAlgHom_eps (R := k.{w}) (A := T.{w})) b

private def coordinateAlgEquiv : A.{w} ≃ₐ[k.{w}] B.{w} :=
  AlgEquiv.ofBijective toB ⟨left_inverse.injective, right_inverse.surjective⟩

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma cubic_monic : cubic.{w}.Monic := by
  exact Polynomial.monic_X_pow 3

private lemma cubic_degree : cubic.{w}.natDegree = 3 := by
  simp [cubic]

private def rootBasis : Module.Basis (Fin 3) k.{w} T.{w} :=
  (AdjoinRoot.powerBasis' cubic_monic).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim cubic_monic).trans cubic_degree))

private lemma rootBasis_apply (i : Fin 3) : rootBasis.{w} i = rootV ^ i.val := by
  rw [rootBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]
  rfl

private abbrev Jet := Fin 3 → k.{w}
private abbrev Vec := Jet.{w} × Jet.{w}

private def jetCoordinates : T.{w} ≃ₗ[k.{w}] Jet.{w} := rootBasis.equivFun

private def jetEval (c : Jet.{w}) : T.{w} :=
  ∑ i : Fin 3, c i • rootV ^ i.val

private lemma jetEval_eq (c : Jet.{w}) : jetEval c = jetCoordinates.symm c := by
  rw [jetCoordinates, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [rootBasis_apply])

private lemma jetEval_coordinates (t : T.{w}) : jetEval (jetCoordinates t) = t := by
  rw [jetEval_eq, LinearEquiv.symm_apply_apply]

private def jetMul (a b : Jet.{w}) : Jet.{w} :=
  ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0]

private lemma rootV_four : (rootV : T.{w}) ^ 4 = 0 := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, rootV_cube, zero_mul]

private lemma jetEval_mul (a b : Jet.{w}) : jetEval (jetMul a b) = jetEval a * jetEval b := by
  simp [jetEval, jetMul, Fin.sum_univ_three, Algebra.smul_def]
  ring_nf
  simp [rootV_cube, rootV_four]

private lemma jetCoordinates_mul (a b : T.{w}) :
    jetCoordinates (a * b) = jetMul (jetCoordinates a) (jetCoordinates b) := by
  apply jetCoordinates.symm.injective
  simp [← jetEval_eq, jetEval_mul, jetEval_coordinates]

private def vecMul (a b : Vec.{w}) : Vec.{w} :=
  (jetMul a.1 b.1, jetMul a.1 b.2 + jetMul a.2 b.1)

private def coordinatesLinear : A.{w} →ₗ[k.{w}] Vec.{w} where
  toFun a := (jetCoordinates (toB a).fst, jetCoordinates (toB a).snd)
  map_add' a b := by
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.mk_add_mk]
  map_smul' c a := by
    simp only [RingHom.id_apply, Prod.smul_mk, map_smul, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.snd_smul]

private def coordinates : A.{w} ≃ₗ[k.{w}] Vec.{w} :=
  LinearEquiv.ofBijective coordinatesLinear ⟨by
    intro a b h
    apply left_inverse.injective
    apply TrivSqZeroExt.ext
    · exact jetCoordinates.injective (congrArg Prod.fst h)
    · exact jetCoordinates.injective (congrArg Prod.snd h), by
    intro c
    obtain ⟨b, hb⟩ := right_inverse.surjective
      (TrivSqZeroExt.inl (jetCoordinates.symm c.1) + TrivSqZeroExt.inr (jetCoordinates.symm c.2))
    refine ⟨b, ?_⟩
    change (jetCoordinates (toB b).fst, jetCoordinates (toB b).snd) = c
    rw [hb]
    simp⟩

private lemma coordinates_mul (a b : A.{w}) :
    coordinates (a * b) = vecMul (coordinates a) (coordinates b) := by
  change (jetCoordinates (toB (a * b)).fst, jetCoordinates (toB (a * b)).snd) =
    vecMul (jetCoordinates (toB a).fst, jetCoordinates (toB a).snd)
      (jetCoordinates (toB b).fst, jetCoordinates (toB b).snd)
  simp only [map_mul, vecMul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, map_add,
    jetCoordinates_mul]

private def oneJet : Jet.{w} := ![1, 0, 0]
private def rootJet : Jet.{w} := ![0, 1, 0]

private lemma one_coordinates : jetCoordinates (1 : T.{w}) = oneJet := by
  apply jetCoordinates.symm.injective
  rw [LinearEquiv.symm_apply_apply, ← jetEval_eq]
  simp [jetEval, oneJet, Fin.sum_univ_three]

private lemma root_coordinates : jetCoordinates.{w} rootV = rootJet := by
  apply jetCoordinates.symm.injective
  rw [LinearEquiv.symm_apply_apply, ← jetEval_eq]
  simp [jetEval, rootJet, Fin.sum_univ_three]

private def oneVec : Vec.{w} := (oneJet, 0)
private def xVec : Vec.{w} := (rootJet, oneJet)
private def yVec : Vec.{w} := (-rootJet, oneJet)

private lemma coordinates_one : coordinates (1 : A.{w}) = oneVec := by
  change (jetCoordinates (toB 1).fst, jetCoordinates (toB 1).snd) = oneVec
  simp [oneVec, one_coordinates]

private lemma coordinates_x : coordinates x = xVec := by
  change (jetCoordinates (toB x).fst, jetCoordinates (toB x).snd) = xVec
  simp [toB_x, xVec, uB, vB, one_coordinates, root_coordinates]

private lemma coordinates_y : coordinates y = yVec := by
  change (jetCoordinates (toB y).fst, jetCoordinates (toB y).snd) = yVec
  simp [toB_y, yVec, uB, vB, one_coordinates, root_coordinates]

private def frobenius : A.{w} →ₗ[k.{w}] k.{w} :=
  (LinearMap.proj (2 : Fin 3)).comp ((LinearMap.snd k.{w} Jet.{w} Jet.{w}).comp coordinates.toLinearMap)

private lemma frobenius_nondegenerate :
    (LinearMap.compr₂ (LinearMap.mul k.{w} A.{w}) frobenius).Nondegenerate := by
  have hs (a : A.{w}) (h : ∀ b : A.{w}, frobenius (a * b) = 0) : a = 0 := by
    have ht (z : Vec.{w}) : (vecMul (coordinates a) z).2 2 = 0 := by
      have hb := h (coordinates.symm z)
      change (coordinates (a * coordinates.symm z)).2 2 = 0 at hb
      rwa [coordinates_mul, LinearEquiv.apply_symm_apply] at hb
    have h0 := ht (0, ![0, 0, 1])
    have h1 := ht (0, ![0, 1, 0])
    have h2 := ht (0, ![1, 0, 0])
    have h3 := ht (![0, 0, 1], 0)
    have h4 := ht (![0, 1, 0], 0)
    have h5 := ht (![1, 0, 0], 0)
    simp [vecMul, jetMul] at h0 h1 h2 h3 h4 h5
    apply coordinates.injective
    rw [map_zero]
    apply Prod.ext <;> funext i <;> fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  constructor
  · exact hs
  · intro a h
    apply hs a
    intro b
    rw [mul_comm a b]
    exact h b

private instance finiteModuleA : Module.Finite k.{w} A.{w} :=
  Module.Finite.of_surjective coordinates.symm.toLinearMap coordinates.symm.surjective

private lemma finrankA : Module.finrank k.{w} A.{w} = 6 := by
  rw [coordinates.finrank_eq]
  norm_num [Module.finrank_prod, Module.finrank_pi]

private def monomials (b : Bool) : Fin 6 → R.{w} :=
  ![1, X₀, X₁, X₀ ^ 2, if b then X₀ * X₁ else X₁ ^ 2, X₀ ^ 2 * X₁]

private def monomialElements (b : Bool) (i : Fin 6) : A.{w} := quotientMap (monomials b i)

private def monomialVectors (b : Bool) : Fin 6 → Vec.{w} :=
  ![oneVec, xVec, yVec, vecMul xVec xVec,
    if b then vecMul xVec yVec else vecMul yVec yVec,
    vecMul (vecMul xVec xVec) yVec]

private lemma monomial_coordinates (b : Bool) (i : Fin 6) :
    coordinates (monomialElements.{w} b i) = monomialVectors b i := by
  have hx : quotientMap.{w} X₀ = x := rfl
  have hy : quotientMap.{w} X₁ = y := rfl
  cases b <;> fin_cases i <;>
    simp_all [monomialElements, monomials, monomialVectors, pow_two, coordinates_mul,
      coordinates_one, coordinates_x, coordinates_y]

set_option maxHeartbeats 2000000 in
private lemma vector_relations (b : Bool) :
    ∀ c : Fin 6 → k.{w}, (∑ i, c i • monomialVectors b i) = 0 → ∀ i, c i = 0 := by
  intro c h
  have h0 := congrArg (fun v : Vec.{w} => v.1 0) h
  have h1 := congrArg (fun v : Vec.{w} => v.1 1) h
  have h2 := congrArg (fun v : Vec.{w} => v.1 2) h
  have h3 := congrArg (fun v : Vec.{w} => v.2 0) h
  have h4 := congrArg (fun v : Vec.{w} => v.2 1) h
  have h5 := congrArg (fun v : Vec.{w} => v.2 2) h
  have hp : (1 : k.{w}) + 1 = -1 := by decide
  have hn : (-1 : k.{w}) + -1 = 1 := by decide
  have cancel_double (z : k.{w}) (hz : z + z = 0) : z = 0 := by
    have hz' : (2 : k.{w}) * z = 0 := by rwa [two_mul]
    exact (mul_eq_zero.mp hz').resolve_left (by decide)
  cases b <;>
    simp [Fin.sum_univ_succ, monomialVectors, vecMul, jetMul, oneVec, xVec, yVec,
      oneJet, rootJet, hp, hn] at h0 h1 h2 h3 h4 h5
  · have h12 : c 1 = c 2 := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h1)
    have z2 : c 2 = 0 := cancel_double _ (by rwa [h12] at h3)
    have h34 : c 3 = -c 4 := by
      linear_combination h2
    have z4 : c 4 = 0 := cancel_double _ (by simpa [h34] using h4)
    intro i
    fin_cases i
    · exact h0
    · exact h12.trans z2
    · exact z2
    · exact h34.trans (by simp [z4])
    · exact z4
    · exact h5
  · have h12 : c 1 = c 2 := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h1)
    have z2 : c 2 = 0 := cancel_double _ (by rwa [h12] at h3)
    have z3 : c 3 = 0 := h4
    have h34 : c 3 = c 4 := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h2)
    intro i
    fin_cases i
    · exact h0
    · exact h12.trans z2
    · exact z2
    · exact z3
    · exact h34.symm.trans z3
    · exact h5

private lemma monomial_independent (b : Bool) : LinearIndependent k.{w} (monomialElements b) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  apply vector_relations b c _ i
  simpa only [map_sum, map_smul, monomial_coordinates, map_zero] using
    congrArg coordinates h

private def givenBasis (b : Bool) : Module.Basis (Fin (Module.finrank k.{w} A.{w})) k.{w} A.{w} :=
  let hb := monomial_independent b
  (Module.Basis.mk hb (le_of_eq (hb.span_eq_top_of_card_eq_finrank (by simp [finrankA])).symm)).reindex
    (finCongr finrankA.symm)

private lemma givenBasis_apply (b : Bool) (i : Fin (Module.finrank k.{w} A.{w})) :
    givenBasis b i = monomialElements b ((finCongr finrankA) i) := by
  rw [givenBasis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  rfl

private lemma monomials_homogeneous (b : Bool) (i : Fin 6) :
    ∃ d : ℕ, (monomials.{w} b i).IsHomogeneous d := by
  have h₀ : X₀.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k.{w} 0
  have h₁ : X₁.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k.{w} 1
  fin_cases i
  · exact ⟨0, MvPolynomial.isHomogeneous_one (Fin 2) k.{w}⟩
  · exact ⟨1, h₀⟩
  · exact ⟨1, h₁⟩
  · exact ⟨2, by simpa [monomials, pow_two] using h₀.mul h₀⟩
  · cases b
    · exact ⟨2, by simpa [monomials, pow_two] using h₁.mul h₁⟩
    · exact ⟨2, h₀.mul h₁⟩
  · exact ⟨3, by simpa [monomials, pow_two] using (h₀.mul h₀).mul h₁⟩

private lemma givenBasis_homogeneous (b : Bool) :
    OMA.S_mo_356416.IsHomogeneousBasisContainingOne relationIdeal (givenBasis b) := by
  constructor
  · refine ⟨(finCongr finrankA.symm) (0 : Fin 6), ?_⟩
    rw [givenBasis_apply]
    simp [monomialElements, monomials]
  · intro i
    let j := (finCongr finrankA) i
    obtain ⟨d, hd⟩ := monomials_homogeneous b j
    exact ⟨d, monomials b j, hd, (givenBasis_apply b i).symm⟩

private def variableIdeal : Ideal R.{w} := Ideal.span (Set.range MvPolynomial.X)

private lemma relation_le_square : relationIdeal.{w} ≤ variableIdeal ^ 2 := by
  have hx : X₀ ∈ variableIdeal := Ideal.subset_span ⟨0, rfl⟩
  have hy : X₁ ∈ variableIdeal := Ideal.subset_span ⟨1, rfl⟩
  have ha : X₀ + X₁ ∈ variableIdeal := variableIdeal.add_mem hx hy
  have hb : X₀ - X₁ ∈ variableIdeal := variableIdeal.sub_mem hx hy
  apply Ideal.span_le.mpr
  intro z hz
  change z ∈ ({(X₀ + X₁) ^ 2, (X₀ - X₁) ^ 3} : Set R.{w}) at hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact Ideal.pow_mem_pow ha 2
  · exact (Ideal.pow_le_pow_right (I := variableIdeal) (by decide : 2 ≤ 3))
      (Ideal.pow_mem_pow hb 3)

private lemma coordinates_pow_four_products (i : ℕ) (hi : i < 5) :
    (x : A.{w}) ^ i * y ^ (4 - i) = 0 := by
  apply coordinates.injective
  rw [map_zero]
  interval_cases i <;> norm_num only [Nat.reduceSub] <;>
    simp only [pow_succ, pow_zero, coordinates_mul, coordinates_one,
      coordinates_x, coordinates_y] <;> decide

private lemma variableIdeal_map :
    variableIdeal.{w}.map quotientMap = Ideal.span ({x, y} : Set A.{w}) := by
  rw [variableIdeal, Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (ha | ha)
    · exact ⟨X₀, ⟨0, rfl⟩, ha.symm⟩
    · exact ⟨X₁, ⟨1, rfl⟩, ha.symm⟩

private lemma fourth_power_le_relation : variableIdeal.{w} ^ 4 ≤ relationIdeal := by
  have hker : RingHom.ker quotientMap = relationIdeal := Ideal.mk_ker
  rw [← hker, ← Ideal.map_eq_bot_iff_le_ker quotientMap]
  rw [Ideal.map_pow, variableIdeal_map, Ideal.span_insert, ← Ideal.add_eq_sup, add_pow]
  apply Finset.sum_eq_zero
  intro i hi
  have hz := coordinates_pow_four_products i (Finset.mem_range.mp hi)
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton, hz]
  simp

private def residue : A.{w} →+* k.{w} where
  toFun a := (coordinates a).1 0
  map_one' := by simp [coordinates_one, oneVec, oneJet]
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp [coordinates_mul, vecMul, jetMul]

private lemma residue_algebraMap (c : k.{w}) : residue (algebraMap k.{w} A.{w} c) = c := by
  change (coordinates (algebraMap k.{w} A.{w} c)).1 0 = c
  have hc : algebraMap k.{w} A.{w} c = c • (1 : A.{w}) := Algebra.algebraMap_eq_smul_one c
  rw [hc, map_smul, coordinates_one]
  simp [oneVec, oneJet]

private lemma nilpotent_of_residue_zero (a : A.{w}) (ha : residue a = 0) : IsNilpotent a := by
  refine ⟨4, coordinates.injective ?_⟩
  change (coordinates a).1 0 = 0 at ha
  simp only [pow_succ, pow_zero, one_mul, coordinates_mul, map_zero]
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [vecMul, jetMul, ha]

private instance localA : IsLocalRing A.{w} := by
  let : Nontrivial A.{w} := residue.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : residue a = 0
  · exact Or.inr (nilpotent_of_residue_zero a h).isUnit_one_sub
  · left
    let c := algebraMap k.{w} A.{w} (residue a)
    have hn : IsNilpotent (a - c) := nilpotent_of_residue_zero _ (by simp [c, residue_algebraMap])
    have hc : IsUnit c := (isUnit_iff_ne_zero.mpr h).map (algebraMap k.{w} A.{w})
    have hu := hn.isUnit_add_left_of_commute hc (Commute.all _ _)
    simpa using hu

private def digit (x : k.{w}) : ℕ :=
  (show ULift.{w, 0} (ZMod 3) from x).down.val

private lemma digit_lt (x : k.{w}) : digit x < 3 :=
  ZMod.val_lt (show ULift.{w, 0} (ZMod 3) from x).down

private lemma digit_natCast (n : ℕ) : digit (n : k.{w}) = n % 3 :=
  ZMod.val_natCast 3 n

private lemma digit_injective : Function.Injective digit.{w} := by
  intro a b h
  exact ULift.down_injective (ZMod.val_injective 3 h)

private def vecCode (v : Vec.{w}) : ℕ :=
  digit (v.1 0) + 3 * digit (v.1 1) + 9 * digit (v.1 2) +
    27 * digit (v.2 0) + 81 * digit (v.2 1) + 243 * digit (v.2 2)

private def vecDecode (n : ℕ) : Vec.{w} :=
  (![Nat.cast n, Nat.cast (n / 3), Nat.cast (n / 9)],
    ![Nat.cast (n / 27), Nat.cast (n / 81), Nat.cast (n / 243)])

private lemma vecCode_lt (v : Vec.{w}) : vecCode v < 729 := by
  have h0 := digit_lt (v.1 0)
  have h1 := digit_lt (v.1 1)
  have h2 := digit_lt (v.1 2)
  have h3 := digit_lt (v.2 0)
  have h4 := digit_lt (v.2 1)
  have h5 := digit_lt (v.2 2)
  unfold vecCode
  omega

private lemma vecDecode_code (v : Vec.{w}) : vecDecode (vecCode v) = v := by
  have h0 := digit_lt (v.1 0)
  have h1 := digit_lt (v.1 1)
  have h2 := digit_lt (v.1 2)
  have h3 := digit_lt (v.2 0)
  have h4 := digit_lt (v.2 1)
  have h5 := digit_lt (v.2 2)
  apply Prod.ext <;> funext i <;> fin_cases i <;> apply digit_injective
  · change digit (Nat.cast (vecCode v) : k.{w}) = digit (v.1 0)
    rw [digit_natCast]
    unfold vecCode
    omega
  · change digit (Nat.cast (vecCode v / 3) : k.{w}) = digit (v.1 1)
    rw [digit_natCast]
    unfold vecCode
    omega
  · change digit (Nat.cast (vecCode v / 9) : k.{w}) = digit (v.1 2)
    rw [digit_natCast]
    unfold vecCode
    omega
  · change digit (Nat.cast (vecCode v / 27) : k.{w}) = digit (v.2 0)
    rw [digit_natCast]
    unfold vecCode
    omega
  · change digit (Nat.cast (vecCode v / 81) : k.{w}) = digit (v.2 1)
    rw [digit_natCast]
    unfold vecCode
    omega
  · change digit (Nat.cast (vecCode v / 243) : k.{w}) = digit (v.2 2)
    rw [digit_natCast]
    unfold vecCode
    omega

private lemma vecCode_decode {m : ℕ} (hm : m < 729) : vecCode (vecDecode.{w} m) = m := by
  change digit (Nat.cast (m) : k.{w}) +
    3 * digit (Nat.cast (m / 3) : k.{w}) +
    9 * digit (Nat.cast (m / 9) : k.{w}) +
    27 * digit (Nat.cast (m / 27) : k.{w}) +
    81 * digit (Nat.cast (m / 81) : k.{w}) +
    243 * digit (Nat.cast (m / 243) : k.{w}) = m
  simp only [digit_natCast]
  omega

private lemma vecCode_injective : Function.Injective vecCode.{w} :=
  Function.LeftInverse.injective vecDecode_code

private def vecPrincipalCodes (v : Vec.{w}) : Finset ℕ :=
  if v = oneVec then Finset.range 729
  else (Finset.range 729).image (fun n => vecCode (vecMul (vecDecode n) v))

private lemma mem_vecPrincipalCodes_iff (a z : A.{w}) :
    vecCode (coordinates z) ∈ vecPrincipalCodes (coordinates a) ↔ ∃ c : A.{w}, c * a = z := by
  by_cases ha : coordinates a = oneVec
  · have ha' : a = 1 := coordinates.injective (ha.trans coordinates_one.symm)
    simp [ha', vecPrincipalCodes, coordinates_one, vecCode_lt]
  · simp only [vecPrincipalCodes, if_neg ha, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, _, hn⟩
      obtain ⟨c, hc⟩ := coordinates.surjective (vecDecode n)
      refine ⟨c, coordinates.injective ?_⟩
      rw [coordinates_mul, hc]
      exact vecCode_injective hn
    · rintro ⟨c, rfl⟩
      exact ⟨vecCode (coordinates c), vecCode_lt _, by rw [vecDecode_code, coordinates_mul]⟩

/- A natural number encodes the six coordinates as base-three digits. These tables give
   the exact images of multiplication by the generators occurring below. -/
private def generatorCode : Fin 8 → ℕ :=
  ![0, 1, 30, 33, 171, 90, 486, 18]

private def generatorImage : Fin 8 → Finset ℕ :=
  ![{0},
    Finset.range 729,
    {0, 9, 18, 30, 39, 48, 60, 69, 78, 81, 90, 99, 111, 120, 129, 141,
      150, 159, 162, 171, 180, 192, 201, 210, 222, 231, 240, 243, 252, 261, 273, 282,
      291, 303, 312, 321, 324, 333, 342, 354, 363, 372, 384, 393, 402, 405, 414, 423,
      435, 444, 453, 465, 474, 483, 486, 495, 504, 516, 525, 534, 546, 555, 564, 567,
      576, 585, 597, 606, 615, 627, 636, 645, 648, 657, 666, 678, 687, 696, 708, 717,
      726},
    {0, 9, 18, 33, 42, 51, 57, 66, 75, 81, 90, 99, 114, 123, 132, 138,
      147, 156, 162, 171, 180, 195, 204, 213, 219, 228, 237, 243, 252, 261, 276, 285,
      294, 300, 309, 318, 324, 333, 342, 357, 366, 375, 381, 390, 399, 405, 414, 423,
      438, 447, 456, 462, 471, 480, 486, 495, 504, 519, 528, 537, 543, 552, 561, 567,
      576, 585, 600, 609, 618, 624, 633, 642, 648, 657, 666, 681, 690, 699, 705, 714,
      723},
    {0, 99, 171, 243, 342, 414, 486, 585, 657},
    {0, 90, 180, 243, 333, 423, 486, 576, 666},
    {0, 243, 486},
    {0, 9, 18, 243, 252, 261, 486, 495, 504}]

private def generatorVector : Fin 8 → Vec.{w} :=
  ![0, oneVec, xVec, yVec,
    (![0, 0, 1], ![0, -1, 0]), (![0, 0, 1], ![0, 1, 0]),
    (0, ![0, 0, -1]), (![0, 0, -1], 0)]

private lemma generatorVector_eq (i : Fin 8) :
    vecDecode.{w} (generatorCode i) = generatorVector i := by
  fin_cases i <;> decide

private def cutWeight (i : Fin 8) : k.{w} :=
  if i = 2 then 1 else if i = 3 then -1 else 0

private def reduceCoefficients (c : Vec.{w}) (r : k.{w}) : Vec.{w} :=
  (![c.1 0, c.1 1, c.1 2 + r * c.2 1], ![c.2 0, 0, 0])

private lemma reducedCoefficients_code (c : Vec.{w}) (r : k.{w}) :
    vecCode (reduceCoefficients c r) < 81 := by
  have h0 := digit_lt (c.1 0)
  have h1 := digit_lt (c.1 1)
  have h2 := digit_lt (c.1 2 + r * c.2 1)
  have h3 := digit_lt (c.2 0)
  have hz : digit (0 : k.{w}) = 0 := rfl
  simp [reduceCoefficients, vecCode, hz]
  omega

private lemma reduceCoefficients_mul (i : Fin 8) (hi : i ≠ 1) (c : Vec.{w}) :
    vecMul (reduceCoefficients c (cutWeight i)) (vecDecode (generatorCode i)) =
      vecMul c (vecDecode (generatorCode i)) := by
  rw [generatorVector_eq]
  fin_cases i
  all_goals try {exfalso; exact hi rfl}
  all_goals
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      simp [reduceCoefficients, cutWeight, generatorVector, vecMul, jetMul, xVec, yVec,
        rootJet, oneJet]

private lemma enumerate_small (i : Fin 8) (hi : i ≠ 1) :
    vecPrincipalCodes (vecDecode.{w} (generatorCode i)) =
      if vecDecode.{w} (generatorCode i) = oneVec then Finset.range 729
      else (Finset.range 81).image
        (fun n => vecCode (vecMul (vecDecode.{w} n) (vecDecode (generatorCode i)))) := by
  unfold vecPrincipalCodes
  split
  · rfl
  · ext n
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, _, rfl⟩
      let c := reduceCoefficients (vecDecode j) (cutWeight i)
      refine ⟨vecCode c, reducedCoefficients_code _ _, ?_⟩
      rw [vecDecode_code]
      exact congrArg vecCode (reduceCoefficients_mul i hi (vecDecode.{w} j))
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma generatorImage_eq (i : Fin 8) :
    vecPrincipalCodes (vecDecode.{w} (generatorCode i)) = generatorImage i := by
  by_cases hi : i = 1
  · subst i
    decide
  · rw [enumerate_small.{w} i hi]
    fin_cases i <;> decide

private def basisImageIndex (b : Bool) : Fin 6 → Fin 8 :=
  if b then ![1, 2, 3, 4, 7, 6] else ![1, 2, 3, 4, 5, 6]

private def productImageIndex (b : Bool) : Fin 6 → Fin 6 → Fin 8 :=
  if b then ![![1, 2, 3, 4, 7, 6],
    ![2, 4, 7, 0, 6, 0],
    ![3, 7, 5, 6, 6, 0],
    ![4, 0, 6, 0, 0, 0],
    ![7, 6, 6, 0, 0, 0],
    ![6, 0, 0, 0, 0, 0]]
  else ![![1, 2, 3, 4, 5, 6],
    ![2, 4, 7, 0, 6, 0],
    ![3, 7, 5, 6, 0, 0],
    ![4, 0, 6, 0, 0, 0],
    ![5, 6, 0, 0, 0, 0],
    ![6, 0, 0, 0, 0, 0]]

private lemma basisVector_eq (b : Bool) (i : Fin 6) :
    monomialVectors.{w} b i = vecDecode (generatorCode (basisImageIndex b i)) := by
  cases b <;> fin_cases i <;> decide

private lemma basisProduct_eq (b : Bool) (i j : Fin 6) :
    vecMul.{w} (monomialVectors b i) (monomialVectors b j) =
      vecDecode (generatorCode (productImageIndex b i j)) := by
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private def factorDimensions (b : Bool) : Fin 6 → Fin 6 → ℕ :=
  if b then ![![6, 4, 4, 2, 2, 1],
    ![4, 2, 2, 0, 1, 0],
    ![4, 2, 2, 1, 1, 0],
    ![2, 0, 1, 0, 0, 0],
    ![2, 1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]]
  else ![![6, 4, 4, 2, 2, 1],
    ![4, 2, 2, 0, 1, 0],
    ![4, 2, 2, 1, 0, 0],
    ![2, 0, 1, 0, 0, 0],
    ![2, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]]

private def intersectionDimensions : Fin 6 → Fin 6 → ℕ :=
  ![![6, 4, 4, 2, 2, 1],
    ![4, 4, 3, 2, 2, 1],
    ![4, 3, 4, 2, 2, 1],
    ![2, 2, 2, 2, 1, 1],
    ![2, 2, 2, 1, 2, 1],
    ![1, 1, 1, 1, 1, 1]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma vecPrincipal_table (b : Bool) (i j : Fin 6) :
    (vecPrincipalCodes (vecMul.{w} (monomialVectors b i) (monomialVectors b j))).card =
      3 ^ factorDimensions b i j := by
  rw [basisProduct_eq, generatorImage_eq]
  cases b <;> fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private lemma vecIntersection_table (b : Bool) (i j : Fin 6) :
    ((vecPrincipalCodes (monomialVectors.{w} b i)) ∩ (vecPrincipalCodes (monomialVectors b j))).card =
      3 ^ intersectionDimensions i j := by
  rw [basisVector_eq b i, basisVector_eq b j, generatorImage_eq, generatorImage_eq]
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private lemma factorDimension_sum (b : Bool) :
    (∑ i, ∑ j, factorDimensions b i j) = if b then 46 else 44 := by
  cases b <;> decide

private lemma intersectionDimension_sum :
    (∑ i, ∑ j, intersectionDimensions i j) = 77 := by decide

private lemma vecPrincipalCodes_lt {v : Vec.{w}} {n : ℕ} (hn : n ∈ vecPrincipalCodes v) :
    n < 729 := by
  by_cases hv : v = oneVec
  · simpa [vecPrincipalCodes, hv] using hn
  · simp only [vecPrincipalCodes, if_neg hv, Finset.mem_image] at hn
    obtain ⟨i, _, rfl⟩ := hn
    exact vecCode_lt _

private def coordinateSubsetEquiv (p : A.{w} → Prop) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < 729) (h : ∀ z : A.{w}, vecCode (coordinates z) ∈ s ↔ p z) :
    {a : A.{w} // p a} ≃ ↥s where
  toFun x := ⟨vecCode (coordinates x.val), (h x.val).mpr x.property⟩
  invFun y := ⟨coordinates.symm (vecDecode y.val), (h _).mp (by
    rw [LinearEquiv.apply_symm_apply, vecCode_decode (hs y.val y.property)]
    exact y.property)⟩
  left_inv x := Subtype.ext (by simp only [vecDecode_code, LinearEquiv.symm_apply_apply])
  right_inv y := Subtype.ext (by
    change vecCode (coordinates (coordinates.symm (vecDecode y.val))) = y.val
    rw [LinearEquiv.apply_symm_apply, vecCode_decode (hs y.val y.property)])

private lemma card_principal_coords (a : A.{w}) :
    Nat.card ↥(principal a) = (vecPrincipalCodes (coordinates a)).card := by
  let e := coordinateSubsetEquiv (fun z => z ∈ principal a) (vecPrincipalCodes (coordinates a))
    (fun _ => vecPrincipalCodes_lt) (fun z => (mem_vecPrincipalCodes_iff a z).trans
      (mem_principal_iff a z).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_intersection_coords (a b : A.{w}) :
    Nat.card ↥(principal a ⊓ principal b) =
      (vecPrincipalCodes (coordinates a) ∩ vecPrincipalCodes (coordinates b)).card := by
  let e := coordinateSubsetEquiv (fun z => z ∈ principal a ⊓ principal b)
    (vecPrincipalCodes (coordinates a) ∩ vecPrincipalCodes (coordinates b))
    (fun _ hn => vecPrincipalCodes_lt (Finset.mem_inter.mp hn).1)
    (fun z => by
      rw [Finset.mem_inter, mem_vecPrincipalCodes_iff, mem_vecPrincipalCodes_iff]
      exact (and_congr (mem_principal_iff _ _).symm (mem_principal_iff _ _).symm))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma double_prod_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → β → ℕ) :
    (∏ i, ∏ j, f (e i) (e j)) = ∏ i, ∏ j, f i j := by
  calc
    _ = ∏ i, ∏ j, f (e i) j := by
      apply Finset.prod_congr rfl
      intro i _
      exact e.prod_comp (f (e i))
    _ = _ := e.prod_comp (fun i => ∏ j, f i j)

private lemma factor_product (b : Bool) :
    (∏ i, ∏ j, Nat.card ↥(principal (givenBasis.{w} b i * givenBasis b j))) =
      3 ^ (if b then 46 else 44) := by
  simp_rw [givenBasis_apply, card_principal_coords, coordinates_mul, monomial_coordinates,
    vecPrincipal_table]
  rw [double_prod_reindex (finCongr finrankA) (fun i j => 3 ^ factorDimensions b i j)]
  simp_rw [Finset.prod_pow_eq_pow_sum, factorDimension_sum]

private lemma intersection_product (b : Bool) :
    (∏ i, ∏ j, Nat.card ↥(principal (givenBasis.{w} b i) ⊓ principal (givenBasis b j))) =
      3 ^ 77 := by
  simp_rw [givenBasis_apply, card_intersection_coords, monomial_coordinates, vecIntersection_table]
  rw [double_prod_reindex (finCongr finrankA) (fun i j => 3 ^ intersectionDimensions i j)]
  simp_rw [Finset.prod_pow_eq_pow_sum, intersectionDimension_sum]

private lemma stable_numerical (b : Bool) :
    Nat.card (OMA.S_mo_356416.stableEnd A.{w} (OMA.S_mo_356416.basisModule (givenBasis b))) *
      3 ^ (if b then 46 else 44) = 3 ^ 77 := by
  let : Finite A.{w} := Finite.of_injective coordinates coordinates.injective
  have h := stable_cardinality (givenBasis b) (ann_double frobenius frobenius_nondegenerate)
  rwa [factor_product, intersection_product] at h


end

end OMA.MonomialBasisCounterexample

open OMA.MonomialBasisCounterexample

set_option maxHeartbeats 800000 in
/-- Two homogeneous monomial bases of the same Frobenius algebra give stable rings
whose cardinalities are different. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356416.main) := by
  intro h
  obtain ⟨e⟩ := @h k _ 2 4 relationIdeal localA finiteModuleA
    ⟨fourth_power_le_relation, relation_le_square⟩ ⟨frobenius, frobenius_nondegenerate⟩
    (givenBasis false) (givenBasis true)
    ⟨givenBasis_homogeneous false, givenBasis_homogeneous true⟩
  have he := Nat.card_congr e.toEquiv
  have h0 := stable_numerical false
  have h1 := stable_numerical true
  have h0' : Nat.card (OMA.S_mo_356416.stableEnd A
      (OMA.S_mo_356416.basisModule (givenBasis false))) = (3 : ℕ) ^ 33 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < (3 : ℕ) ^ 44)
    rw [← pow_add]
    exact h0
  have h1' : Nat.card (OMA.S_mo_356416.stableEnd A
      (OMA.S_mo_356416.basisModule (givenBasis true))) = (3 : ℕ) ^ 31 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < (3 : ℕ) ^ 46)
    rw [← pow_add]
    exact h1
  exact (by decide : (3 : ℕ) ^ 33 ≠ 3 ^ 31) (h0'.symm.trans (he.trans h1'))
