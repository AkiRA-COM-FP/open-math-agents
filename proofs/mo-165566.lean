import OMAStatements.S_mo_165566
import Mathlib

open OMA.S_mo_165566 Filter
open scoped Topology

private def parametrization (z : ℂ) : Cusp := ⟨(z^2,z^3), by ring⟩

private noncomputable def parameter (p : Cusp) : ℂ :=
  if p.val.1 = 0 then 0 else p.val.2 / p.val.1

private theorem parameter_sq (p : Cusp) : parameter p ^ 2 = p.val.1 := by
  by_cases hx : p.val.1 = 0
  · simp [parameter, hx]
  · rw [parameter, if_neg hx, div_pow, p.property]
    field_simp

private theorem parameter_cube (p : Cusp) : parameter p ^ 3 = p.val.2 := by
  by_cases hx : p.val.1 = 0
  · have he := p.property
    simp [hx] at he
    simp [parameter, hx, he]
  · calc
      parameter p ^ 3 = parameter p ^ 2 * parameter p := by rw [pow_succ]
      _ = p.val.1 * (p.val.2 / p.val.1) := by rw [parameter_sq, parameter, if_neg hx]
      _ = p.val.2 := by field_simp

private theorem parameter_parametrization (z : ℂ) : parameter (parametrization z) = z := by
  by_cases hz : z = 0
  · simp [parameter, parametrization, hz]
  · change (if z^2 = 0 then 0 else z^3/z^2) = z
    rw [if_neg (pow_ne_zero _ hz)]
    field_simp

private theorem continuous_parameter : Continuous parameter := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x : Cusp → ℂ := fun q => q.val.1
  let y : Cusp → ℂ := fun q => q.val.2
  have hx : Continuous x := continuous_fst.comp continuous_subtype_val
  have hy : Continuous y := continuous_snd.comp continuous_subtype_val
  by_cases hp : x p = 0
  · change Tendsto parameter (𝓝 p) (𝓝 (parameter p))
    have hzero : parameter p = 0 := if_pos hp
    rw [hzero, tendsto_zero_iff_norm_tendsto_zero]
    have hn (q : Cusp) : ‖parameter q‖ = Real.sqrt ‖x q‖ := by
      change ‖parameter q‖ = Real.sqrt ‖q.val.1‖
      rw [← parameter_sq q, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hn]
    have ht : Tendsto (fun q => Real.sqrt ‖x q‖) (𝓝 p) (𝓝 (Real.sqrt ‖x p‖)) :=
      (Real.continuous_sqrt.comp (continuous_norm.comp hx)).continuousAt
    simpa only [hp, norm_zero, Real.sqrt_zero] using ht
  · have hnear : ∀ᶠ q in 𝓝 p, x q ≠ 0 := (isOpen_ne_fun hx continuous_const).mem_nhds hp
    have hc : ContinuousAt (fun q => y q / x q) p := hy.continuousAt.div hx.continuousAt hp
    exact hc.congr (hnear.mono (fun q hq => (if_neg hq).symm))

theorem OMA.solution : type_of% @OMA.S_mo_165566.main := by
  constructor
  · let e : ℂ ≃ₜ Cusp :=
      { toFun := parametrization
        invFun := parameter
        left_inv := parameter_parametrization
        right_inv := fun p => Subtype.ext (Prod.ext (parameter_sq p) (parameter_cube p))
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact (continuous_id.pow _).prodMk (continuous_id.pow _)
        continuous_invFun := continuous_parameter }
    exact ⟨e.symm.trans Complex.equivRealProdCLM.toHomeomorph⟩
  · refine ⟨parametrization 0, ?_, ?_⟩
    · simp [parametrization]
    · simp [parametrization]
