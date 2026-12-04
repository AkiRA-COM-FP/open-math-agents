import OMAStatements.S_mo_378386

/-!
Constant directional derivatives preserve smoothness and commute.
They therefore generate a commutative subalgebra of the endomorphism
algebra. The symmetric algebra acts through that subalgebra.

Source: https://mathoverflow.net/questions/378386
-/

namespace OMA.S_mo_378386

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_property (f : smoothFunctions E) : ContDiff ℝ ∞ f.val :=
  f.property

private noncomputable def derivativeIn (v : E) : Module.End ℝ (smoothFunctions E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x v, by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x v)
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      ((smooth_property f).fderiv_right (by simp))⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x v = fderiv ℝ f.val x v + fderiv ℝ g.val x v
    rw [fderiv_add ((smooth_property f).differentiable (by simp) x)
      ((smooth_property g).differentiable (by simp) x)]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (a • f.val) x v = a • fderiv ℝ f.val x v
    rw [fderiv_const_smul ((smooth_property f).differentiable (by simp) x)]
    rfl

private noncomputable def derivativeOperators :
    E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun := derivativeIn
  map_add' v w := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact map_add (fderiv ℝ f.val x) v w
  map_smul' a v := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact map_smul (fderiv ℝ f.val x) a v

private theorem derivative_commutes (v w : E) :
    derivativeIn v * derivativeIn w = derivativeIn w * derivativeIn v := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f.val) x :=
    ((smooth_property f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have evaluate (u t : E) :
      fderiv ℝ (fun y => fderiv ℝ f.val y u) x t = fderiv ℝ (fderiv ℝ f.val) x t u := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const u)]
    simp
  rw [evaluate, evaluate]
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  exact ((smooth_property f).contDiffAt.isSymmSndFDerivAt (by simpa using h₂)).eq v w

private theorem prove_claim : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sectionMap _
  let d : (E ⧸ F) →ₗ[ℝ] Module.End ℝ (smoothFunctions E) :=
    derivativeOperators.comp sectionMap
  let B := Algebra.adjoin ℝ (Set.range d)
  have hcomm : IsMulCommutative B :=
    Algebra.isMulCommutative_adjoin ℝ (by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      exact derivative_commutes (sectionMap v) (sectionMap w))
  let : CommSemiring B := { B.toSemiring with mul_comm := hcomm.is_comm.comm }
  let dB : (E ⧸ F) →ₗ[ℝ] B :=
    d.codRestrict B.toSubmodule (fun v => Algebra.subset_adjoin (Set.mem_range_self v))
  let D : SymmetricAlgebra ℝ (E ⧸ F) →ₐ[ℝ] Module.End ℝ (smoothFunctions E) :=
    B.val.comp (SymmetricAlgebra.lift dB)
  have hgen (v : E ⧸ F) : D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = d v := by
    change B.val ((SymmetricAlgebra.lift dB) (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) = d v
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  have hD (v : E ⧸ F) (f : smoothFunctions E) (x : E) :
      ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x =
        fderiv ℝ f.val x (sectionMap v) := by
    rw [hgen]
    rfl
  refine ⟨D, hD, ?_⟩
  intro D' hD'
  apply AlgHom.ext
  intro p
  induction p using SymmetricAlgebra.induction with
  | algebraMap a => simp
  | ι v =>
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact (hD' v f x).trans (hD v f x).symm
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end OMA.S_mo_378386

theorem OMA.solution : type_of% @OMA.S_mo_378386.main :=
  OMA.S_mo_378386.prove_claim
