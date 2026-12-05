import OMAStatements.S_mo_338026

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338026

namespace OMA.P_mo_338026

private abbrev stalk : Vec := ModuleCat.of ℚ ℚ

private noncomputable abbrev singleStalk : Cpx :=
  (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj stalk

private theorem isZero_singleStalk (i : ℤ) (hi : i ≠ 0) :
    IsZero (singleStalk.X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 stalk i hi

private theorem finite_stalk (i : ℤ) : FiniteDimensional ℚ (singleStalk.X i) := by
  by_cases hi : i = 0
  · subst i
    change FiniteDimensional ℚ
      (((HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj stalk).X 0)
    rw [HomologicalComplex.single_obj_X_self]
    infer_instance
  · let : Subsingleton (singleStalk.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_singleStalk i hi)
    infer_instance

end OMA.P_mo_338026

open OMA.P_mo_338026

/-- A constant one-dimensional stalk on each of two points gives a degree-zero
complex whose intermediate extension from just one point cannot be all its cohomology. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  let : TopologicalSpace Bool := ⊥
  let : DiscreteTopology Bool := ⟨rfl⟩
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  have hU : IsLocallyClosed U := (isOpen_discrete U).isLocallyClosed
  have hV : IsLocallyClosed V := (isOpen_discrete V).isLocallyClosed
  have hCover : U ∪ V = Set.univ := by
    ext x
    cases x <;> simp [U, V]
  have hNot : ¬ U ⊆ closure V := by
    rw [(isClosed_discrete V).closure_eq]
    intro h
    have hh := h (show false ∈ U by simp [U])
    simp [V] at hh
  have hBound : ∃ a b : ℤ, ∀ (x : Bool) (i : ℤ),
      i < a ∨ b < i → IsZero (singleStalk.X i) := by
    refine ⟨0, 0, ?_⟩
    intro _ i hi
    apply isZero_singleStalk
    intro hh
    subst i
    simp at hi
  intro h
  obtain ⟨i, hin, hout⟩ := h Bool U V hU hV hCover hNot
    (fun _ => singleStalk) (fun _ => stalk) (fun _ => finite_stalk) hBound
    (fun _ => ⟨Iso.refl _⟩)
  obtain ⟨e⟩ := hin ⟨false, by simp [U]⟩
  have hzero : IsZero (singleStalk.homology i) := hout true (by simp [U])
  have hstalk : IsZero stalk := hzero.of_iso e.symm
  have hs := ModuleCat.isZero_iff_subsingleton.mp hstalk
  have hh : (0 : ℚ) = 1 := @Subsingleton.elim ℚ hs 0 1
  exact zero_ne_one hh
