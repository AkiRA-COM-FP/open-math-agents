import OMAStatements.S_mo_138371
import Mathlib

open Finset
open OMA.S_mo_138371

private theorem randomMapping_allMass {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) :
    allMass a = ∑ f : V → V, mapWeight a f := by
  exact Fintype.prod_sum a

private theorem randomMapping_le_iff {n : ℕ} (f : Vertex n → Vertex n) (P : Setoid (Vertex n)) :
    component f ≤ P ↔ ∀ i, P.r i (f i) := by
  constructor
  · intro hf i
    exact hf (Relation.EqvGen.rel i (f i) rfl)
  · intro hf
    exact Setoid.eqvGen_le (fun i j hij => hij ▸ hf i)

open Classical in
private theorem randomMapping_internal_sum {n : ℕ} (a : Vertex n → Vertex n → ℝ)
    (P : Setoid (Vertex n)) :
    internalMass a P = ∑ f : Vertex n → Vertex n, if component f ≤ P then mass a f else 0 := by
  classical
  unfold internalMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : component f ≤ P
  · rw [if_pos h, mass]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos ((randomMapping_le_iff f P).mp h i)]
  · rw [if_neg h]
    have hn : ¬∀ i, P.r i (f i) := fun hfix => h ((randomMapping_le_iff f P).mpr hfix)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

open Classical in
private theorem randomMapping_partitionProbability {n : ℕ} (a : Vertex n → Vertex n → ℝ)
    (P : Setoid (Vertex n)) :
    (∑ f : Vertex n → Vertex n, if component f = P then mass a f else 0) =
      ∑ Q ∈ Iic P, IncidenceAlgebra.mu ℝ Q P * internalMass a Q := by
  classical
  symm
  simp_rw [randomMapping_internal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  have hf : (Iic P).filter (fun Q => component f ≤ Q) = Icc (component f) P := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc, and_comm]
  calc
    _ = ∑ Q ∈ Icc (component f) P, IncidenceAlgebra.mu ℝ Q P * mass a f := by
      rw [← hf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs <;> simp
    _ = (∑ Q ∈ Icc (component f) P, IncidenceAlgebra.mu ℝ Q P) * mass a f :=
      (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [IncidenceAlgebra.sum_Icc_mu_left, ite_mul, one_mul, zero_mul]

section Component

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def randomMapping_block (f : V → V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (subsetRel f u)

omit [DecidableEq V] in
private theorem randomMapping_mem_block (f : V → V) (u v : V) :
    v ∈ randomMapping_block f u ↔ subsetRel f u v := by
  classical
  simp [randomMapping_block]

omit [DecidableEq V] in
private theorem randomMapping_step_block (f : V → V) (u x : V) :
    f x ∈ randomMapping_block f u ↔ x ∈ randomMapping_block f u := by
  rw [randomMapping_mem_block, randomMapping_mem_block]
  have h : subsetRel f x (f x) := Relation.EqvGen.rel x (f x) rfl
  exact ⟨fun hh => Relation.EqvGen.trans _ _ _ hh (Relation.EqvGen.symm _ _ h),
    fun hh => Relation.EqvGen.trans _ _ _ hh h⟩

omit [Fintype V] [DecidableEq V] in
private theorem randomMapping_rel_mem (f : V → V) (S : Finset V)
    (hS : ∀ i, f i ∈ S ↔ i ∈ S) {x y : V} (h : subsetRel f x y) :
    x ∈ S ↔ y ∈ S := by
  induction h with
  | rel x y hxy => exact hxy ▸ (hS x).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def randomMapping_restrict (f : V → V) (S : Finset V)
    (hS : ∀ i, i ∈ S → f i ∈ S) (x : S) : S :=
  ⟨f x, hS x x.property⟩

omit [Fintype V] [DecidableEq V] in
private theorem randomMapping_restrict_rel (f : V → V) (S : Finset V)
    (hS : ∀ i, f i ∈ S ↔ i ∈ S) {x y : V} (h : subsetRel f x y) (hx : x ∈ S) (hy : y ∈ S) :
    subsetRel (randomMapping_restrict f S (fun i hi => (hS i).mpr hi)) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (Subtype.ext hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ (ih hy hx)
  | trans x t y hxt hty ih₁ ih₂ =>
    have ht := (randomMapping_rel_mem f S hS hxt).mp hx
    exact Relation.EqvGen.trans _ (⟨t, ht⟩ : S) _ (ih₁ hx ht) (ih₂ ht hy)

private theorem randomMapping_rel_map {X Y : Type} {f : X → X} {g : Y → Y} (k : X → Y)
    (hk : ∀ x, k (f x) = g (k x)) {x y : X} (h : subsetRel f x y) :
    subsetRel g (k x) (k y) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ ((hk x).symm.trans (congrArg k hxy))
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private def randomMapping_glue (S : Finset V) (f : S → S) (g : ↥(Sᶜ) → ↥(Sᶜ)) (x : V) : V :=
  if h : x ∈ S then f ⟨x, h⟩ else g ⟨x, Finset.mem_compl.mpr h⟩

private theorem randomMapping_glue_mem (S : Finset V) (f : S → S) (g : ↥(Sᶜ) → ↥(Sᶜ)) (x : V) :
    randomMapping_glue S f g x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · simp [randomMapping_glue, hx]
  · have hn := Finset.mem_compl.mp (g ⟨x, Finset.mem_compl.mpr hx⟩).property
    simp [randomMapping_glue, hx, hn]

private theorem randomMapping_glue_block (S : Finset V) (f : S → S) (g : ↥(Sᶜ) → ↥(Sᶜ))
    (hf : subsetConnected f) {u : V} (hu : u ∈ S) :
    randomMapping_block (randomMapping_glue S f g) u = S := by
  ext v
  rw [randomMapping_mem_block]
  constructor
  · intro h
    exact (randomMapping_rel_mem _ S (randomMapping_glue_mem S f g) h).mp hu
  · intro hv
    exact randomMapping_rel_map (fun x : S => (x : V))
      (fun x => by simp [randomMapping_glue, x.property]) (hf ⟨u, hu⟩ ⟨v, hv⟩)


omit [DecidableEq V] in
private theorem randomMapping_fiber_closed (u : V) (S : Finset V)
    (f : { f : V → V // randomMapping_block f u = S }) (i : V) :
    f.val i ∈ S ↔ i ∈ S := by
  simpa only [f.property] using randomMapping_step_block f.val u i

private def randomMapping_fiber_parts (u : V) (S : Finset V)
    (f : { f : V → V // randomMapping_block f u = S }) :
    {g : S → S // subsetConnected g} × (↥(Sᶜ) → ↥(Sᶜ)) := by
  let p := randomMapping_restrict f.val S (fun i hi => (randomMapping_fiber_closed u S f i).mpr hi)
  let q := randomMapping_restrict f.val Sᶜ (fun i hi =>
    Finset.mem_compl.mpr (fun hf => Finset.mem_compl.mp hi
      ((randomMapping_fiber_closed u S f i).mp hf)))
  have hconn : subsetConnected p := by
    intro i j
    have hi : subsetRel f.val u (i : V) := (randomMapping_mem_block f.val u i).mp
      (by simpa only [f.property] using i.property)
    have hj : subsetRel f.val u (j : V) := (randomMapping_mem_block f.val u j).mp
      (by simpa only [f.property] using j.property)
    exact randomMapping_restrict_rel f.val S (randomMapping_fiber_closed u S f)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi) hj) i.property j.property
  exact (⟨p, hconn⟩, q)

private def randomMapping_fiber_equiv (u : V) (S : Finset V) (hu : u ∈ S) :
    { f : V → V // randomMapping_block f u = S } ≃
      {g : S → S // subsetConnected g} × (↥(Sᶜ) → ↥(Sᶜ)) where
  toFun := randomMapping_fiber_parts u S
  invFun pq := ⟨randomMapping_glue S pq.1.val pq.2,
    randomMapping_glue_block S pq.1.val pq.2 pq.1.property hu⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S <;> simp [randomMapping_glue, randomMapping_fiber_parts,
      randomMapping_restrict, hi]
  right_inv pq := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      simp [randomMapping_glue, randomMapping_fiber_parts, randomMapping_restrict, i.property]
    · funext i
      apply Subtype.ext
      simp [randomMapping_glue, randomMapping_fiber_parts, randomMapping_restrict,
        Finset.mem_compl.mp i.property]

private theorem randomMapping_weight_glue (a : V → V → ℝ) (S : Finset V)
    (f : S → S) (g : ↥(Sᶜ) → ↥(Sᶜ)) :
    mapWeight a (randomMapping_glue S f g) =
     mapWeight (restrictMatrix a S) f * mapWeight (restrictMatrix a Sᶜ) g := by
  unfold mapWeight
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [Finset.prod_subtype S (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro i _
    simp [randomMapping_glue, restrictMatrix, i.property]
  · rw [Finset.prod_subtype Sᶜ (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro i _
    simp [randomMapping_glue, restrictMatrix, Finset.mem_compl.mp i.property]

open Classical in
private theorem randomMapping_fiber_mass (a : V → V → ℝ) (u : V) (S : Finset V) (hu : u ∈ S) :
    (∑ f : { f : V → V // randomMapping_block f u = S }, mapWeight a f.val) =
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) := by
  let e := (randomMapping_fiber_equiv u S hu).symm
  calc
    _ = ∑ fg : {g : S → S // subsetConnected g} × (↥(Sᶜ) → ↥(Sᶜ)),
        mapWeight (restrictMatrix a S) fg.1.val * mapWeight (restrictMatrix a Sᶜ) fg.2 := by
      symm
      apply Fintype.sum_equiv e
      intro fg
      exact (randomMapping_weight_glue a S fg.1.val fg.2).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, randomMapping_allMass, connectedTotal, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]

open Classical in
private theorem randomMapping_sum_by_block (a : V → V → ℝ) (u : V)
    (w : Finset V → ℝ) :
    (∑ f : V → V, w (randomMapping_block f u) * mapWeight a f) =
      ∑ S : Finset V, if u ∈ S then
        w S * (connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ)) else 0 := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (V → V)) (fun f => randomMapping_block f u)
    (fun f => w (randomMapping_block f u) * mapWeight a f)]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hu : u ∈ S
  · rw [if_pos hu, ← randomMapping_fiber_mass a u S hu, Finset.mul_sum]
    rw [Finset.sum_subtype (p := fun f : V → V => randomMapping_block f u = S)
      _ (fun f => by simp)]
    apply Finset.sum_congr rfl
    intro f _
    rw [f.property]
  · rw [if_neg hu]
    have he : (Finset.univ : Finset (V → V)).filter (fun f => randomMapping_block f u = S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have heq := (Finset.mem_filter.mp hf).2
      have hself := (randomMapping_mem_block f u u).mpr (Relation.EqvGen.refl u)
      exact hu (heq ▸ hself)
    rw [he, Finset.sum_empty]

omit [DecidableEq V] in
private theorem randomMapping_block_univ (f : V → V) (u : V) :
    randomMapping_block f u = Finset.univ ↔ subsetConnected f := by
  classical
  constructor
  · intro hf i j
    have hi : subsetRel f u i :=
      (randomMapping_mem_block f u i).mp (hf ▸ Finset.mem_univ i)
    have hj : subsetRel f u j :=
      (randomMapping_mem_block f u j).mp (hf ▸ Finset.mem_univ j)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi) hj
  · intro hf
    ext v
    simp [randomMapping_mem_block, hf u v]

open Classical in
private theorem randomMapping_connected_univ (a : V → V → ℝ) (u : V) :
    connectedTotal (restrictMatrix a Finset.univ) * allMass (restrictMatrix a (Finset.univᶜ)) =
      connectedTotal a := by
  rw [← randomMapping_fiber_mass a u Finset.univ (Finset.mem_univ u), connectedTotal]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun f => randomMapping_block_univ f u))
    _ _ (fun _ => rfl)

open Classical in
private theorem randomMapping_component_recurrence (a : V → V → ℝ) (u : V) :
    allMass a = connectedTotal a + ∑ S : Finset V, if u ∈ S ∧ S ≠ univ then
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0 := by
  rw [randomMapping_allMass]
  have hsum := randomMapping_sum_by_block a u (fun _ => 1)
  simp only [one_mul] at hsum
  rw [hsum]
  have hsplit (S : Finset V) : (if u ∈ S then
      connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0) =
      (if S = univ then connectedTotal a else 0) + (if u ∈ S ∧ S ≠ univ then
        connectedTotal (restrictMatrix a S) * allMass (restrictMatrix a Sᶜ) else 0) := by
    by_cases hS : S = univ
    · subst S
      simp [randomMapping_connected_univ a u]
    · simp [hS]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end Component

/-- Partition the weighted maps by the component of a marked vertex.
On the partition lattice, Möbius inversion extracts the component law. -/
theorem OMA.solution : type_of% @OMA.S_mo_138371.main := by
  classical
  refine ⟨fun V _ _ a u => randomMapping_component_recurrence a u, ?_⟩
  intro n a hnon hrow
  refine ⟨⟨fun f => Finset.prod_nonneg (fun i _ => hnon i (f i)), ?_⟩,
    randomMapping_partitionProbability a, ?_⟩
  · change (∑ f : Vertex n → Vertex n, mapWeight a f) = 1
    rw [← randomMapping_allMass, allMass]
    simp [hrow]
  · intro u v
    have hsum := randomMapping_sum_by_block a u (fun S => if v ∈ S then 1 else 0)
    have hlhs : pairProbability a u v =
        ∑ f : Vertex n → Vertex n, (if v ∈ randomMapping_block f u then 1 else 0) * mapWeight a f := by
      unfold pairProbability
      apply Finset.sum_congr rfl
      intro f _
      simp only [randomMapping_mem_block, ite_mul, one_mul, zero_mul]
      rfl
    rw [hlhs, hsum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
