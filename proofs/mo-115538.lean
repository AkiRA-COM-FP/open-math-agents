import OMAStatements.S_mo_115538
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/- The envelope is integrable under almost every conditional law. Each such law
   can be used for all parameter values. For an observed parameter, the
   conditional law of the identity given the sub-σ-algebra supplies the
   product-integral representation. -/

private theorem condExp_substituted_kernel {Ω E : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {u : Ω → ℝ} (hu : Measurable[m, borel ℝ] u) {D : ℝ × Ω → E} (hD : Measurable[(borel ℝ).prod mΩ, _] D)
    (h_int : Integrable (fun ω => D (u ω, ω)) P) :
    (fun ω => ∫ y, D (u ω,y) ∂condExpKernel (mΩ := mΩ) P m ω) =ᵐ[P]
      P[fun ω => D (u ω,ω) | m] := by
  let m' := m ⊓ mΩ
  let f : Ω × Ω → E := fun x => D (u x.1,x.2)
  have he : m' = m := inf_of_le_left hm
  have hu' : Measurable[m', borel ℝ] u := he.symm ▸ hu
  have hf : Measurable[m'.prod mΩ, _] f :=
    hD.comp ((hu'.comp measurable_fst).prodMk measurable_snd)
  have hId : Measurable[mΩ, m'] (id : Ω → Ω) :=
    measurable_id'' (inf_le_right : m' ≤ mΩ)
  have hY : @AEMeasurable Ω Ω mΩ mΩ (id : Ω → Ω) P := aemeasurable_id
  let _ : MeasurableSpace Ω := mΩ
  have h := (condExp_prod_ae_eq_integral_condDistrib
    (mα := mΩ) (mβ := m') (μ := P) (f := f) hId hY hf.stronglyMeasurable h_int).symm
  rw [MeasurableSpace.comap_id, he] at h
  filter_upwards [h] with ω hω
  rw [condExpKernel_apply_eq_condDistrib, inf_of_le_left hm]
  exact hω

theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m
  dsimp only
  intro hm H D M hH hD hM hder hbound
  let _ : MeasurableSpace Ω := mΩ
  have hparam (f : ℝ × Ω → E) (hf : Measurable f) (t : ℝ) :
      Measurable (fun ω => f (t, ω)) := hf.comp (measurable_const.prodMk measurable_id)
  have h_int_H (t : ℝ) : Integrable (fun ω => H (t, ω)) P :=
    hM.mono' (hparam H hH t).aestronglyMeasurable (ae_of_all P (fun ω => (hbound t ω).1))
  have h_int_D (t : ℝ) : Integrable (fun ω => D (t, ω)) P :=
    hM.mono' (hparam D hD t).aestronglyMeasurable (ae_of_all P (fun ω => (hbound t ω).2))
  refine ⟨fun t => (condExp_ae_eq_integral_condExpKernel hm (h_int_H t)).symm,
    fun t => (condExp_ae_eq_integral_condExpKernel hm (h_int_D t)).symm, ?_, ?_⟩
  · have hk : ∀ᵐ ω ∂P, Integrable M (condExpKernel P m ω) := hM.condExpKernel_ae
    filter_upwards [hk] with ω hω
    intro t
    let μ := condExpKernel P m ω
    have hHt : Integrable (fun y => H (t,y)) μ :=
      hω.mono' (hparam H hH t).aestronglyMeasurable (ae_of_all μ (fun y => (hbound t y).1))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t y => H (t,y)) (F' := fun t y => D (t,y))
      (s := Set.univ) univ_mem
      (Eventually.of_forall fun s => (hparam H hH s).aestronglyMeasurable) hHt
      (hparam D hD t).aestronglyMeasurable
      (ae_of_all μ fun y s _ => (hbound s y).2) hω
      (ae_of_all μ fun y s _ => hder s y)).2
  · intro u hu
    have hmeas : Measurable (fun ω => D (u ω,ω)) :=
      hD.comp (((hu.mono hm le_rfl).prodMk measurable_id))
    have h_int : Integrable (fun ω => D (u ω,ω)) P :=
      hM.mono' hmeas.aestronglyMeasurable (ae_of_all P (fun ω => (hbound (u ω) ω).2))
    exact condExp_substituted_kernel (mΩ := mΩ) P hm hu hD h_int
