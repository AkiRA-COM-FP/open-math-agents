import OMAStatements.S_mo_437064

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open OMA.S_mo_437064

private theorem gaussianMaximum_pdf_product (v : ℝ≥0) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  have hvR : 0 < (v : ℝ) := by exact_mod_cast (pos_of_ne_zero hv)
  have hπ := Real.pi_pos
  have htop : 0 ≤ 2 * Real.pi * (2 * (v : ℝ)) := by positivity
  have hbase : 0 ≤ 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt :
      √(2 * Real.pi * (2 * (v : ℝ))) * √(2 * Real.pi * ((v : ℝ) / 2)) =
        2 * Real.pi * (v : ℝ) := by
    rw [← Real.sqrt_mul htop,
      show 2 * Real.pi * (2 * (v : ℝ)) * (2 * Real.pi * ((v : ℝ) / 2)) =
        (2 * Real.pi * (v : ℝ)) ^ 2 by ring, Real.sqrt_sq hbase]
  have hnorm :
      (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹ =
      (√(2 * Real.pi * (2 * (v : ℝ))))⁻¹ * (√(2 * Real.pi * ((v : ℝ) / 2)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, Real.mul_self_sqrt hbase, hsqrt]
  have hexp :
      -(x ^ 2) / (2 * (v : ℝ)) + -((x + d) ^ 2) / (2 * (v : ℝ)) =
      -(d ^ 2) / (2 * (2 * (v : ℝ))) + -((x - (-d / 2)) ^ 2) / (2 * ((v : ℝ) / 2)) := by
    field_simp [hvR.ne']
    ring
  rw [gaussianPDF, gaussianPDF, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul
    (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, sub_zero]
  calc
    _ = ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹) *
        Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + -((x + d) ^ 2) / (2 * (v : ℝ))) := by
      rw [Real.exp_add]
      ring
    _ = ((√(2 * Real.pi * (2 * (v : ℝ))))⁻¹ * (√(2 * Real.pi * ((v : ℝ) / 2)))⁻¹) *
        Real.exp (-(d ^ 2) / (2 * (2 * (v : ℝ))) +
          -((x - (-d / 2)) ^ 2) / (2 * ((v : ℝ) / 2))) := by rw [hnorm, hexp]
    _ = _ := by
      rw [Real.exp_add]
      ring

private theorem gaussianMaximum_cdf_bound (v : ℝ≥0) (x : ℝ) : cdf v x ≤ 1 := by
  calc
    cdf v x ≤ gaussianReal 0 v univ := measure_mono (subset_univ _)
    _ = 1 := measure_univ

private theorem gaussianMaximum_cdf_measurable (v : ℝ≥0) : Measurable (cdf v) := by
  apply Monotone.measurable
  intro x y hxy
  exact measure_mono (Iic_subset_Iic.mpr hxy)

/-- Completing the square identifies the tilted Gaussian, which also
bounds the omitted portion of the integral by its tail probability. -/
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d
  let ν := gaussianReal (-d / 2) (v / 2)
  let C : ℝ≥0∞ := (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d
  let f : ℝ → ℝ≥0∞ := fun x => cdf v (x + d) ^ r
  have hhalf : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  have hf : Measurable f :=
    ((gaussianMaximum_cdf_measurable v).comp (measurable_id.add_const d)).pow_const r
  have hpdf : Measurable (gaussianPDF (-d / 2) (v / 2)) := measurable_gaussianPDF _ _
  have hfull : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    rw [show ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) from
        gaussianReal_of_var_ne_zero _ hhalf,
      lintegral_withDensity_eq_lintegral_mul volume hpdf hf, ← lintegral_const_mul C (hpdf.mul hf)]
    unfold OMA.S_mo_437064.convolution
    apply lintegral_congr
    intro x
    change gaussianPDF 0 v x *
      ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * f x) =
      ((r + 1 : ℕ) * gaussianPDF 0 (2 * v) d) *
        (gaussianPDF (-d / 2) (v / 2) x * f x)
    rw [show gaussianPDF 0 v x * ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * f x) =
      (r + 1 : ℝ≥0∞) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * f x by push_cast; ac_rfl,
      gaussianMaximum_pdf_product v hv]
    push_cast
    ac_rfl
  change OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) ∧
    ∀ S : Set ℝ, MeasurableSet S →
      C * (∫⁻ x in S, f x ∂ν) ≤ OMA.S_mo_437064.convolution v r d ∧
      OMA.S_mo_437064.convolution v r d ≤ C * (∫⁻ x in S, f x ∂ν) + C * ν Sᶜ
  refine ⟨hfull, ?_⟩
  intro S hS
  rw [hfull]
  constructor
  · gcongr
    exact Measure.restrict_le_self
  · have htail : (∫⁻ x in Sᶜ, f x ∂ν) ≤ ν Sᶜ := by
      calc
        _ ≤ ∫⁻ _ in Sᶜ, (1 : ℝ≥0∞) ∂ν := by
          apply lintegral_mono
          intro x
          exact pow_le_one₀ zero_le (gaussianMaximum_cdf_bound v (x + d))
        _ = _ := by simp
    rw [← lintegral_add_compl f hS, mul_add]
    gcongr
