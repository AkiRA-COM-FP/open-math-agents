import OMAStatements.S_mo_258235

/-!
The product of the two quantiles is nonnegative, nondecreasing and
bounded above by one on the unit interval. Its lower and upper sums
bound its integral. Their difference telescopes to a difference of
the endpoint values, scaled by the grid width.

Source: https://mathoverflow.net/questions/258235
-/

namespace OMA.S_mo_258235

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

private theorem beta_cdf_at_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cdf (betaMeasure a b) 1 = 1 := by
  have hprob : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hzero : betaMeasure a b (Ioi 1) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi (fun _ hx => betaPDF_eq_zero_of_one_le hx.le)
  have hfull := measure_add_measure_compl (μ := betaMeasure a b) (s := Iic 1) measurableSet_Iic
  rw [compl_Iic, hzero, add_zero, measure_univ] at hfull
  simp [cdf_eq_real, Measure.real, hfull]

private theorem quantile_bounds {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 1) :
    0 ≤ quantile a b t ∧ quantile a b t ≤ 1 := by
  have h1 : (1 : ℝ) ∈ {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x} := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [beta_cdf_at_one ha hb]
    exact ht
  have hl : ∀ x ∈ {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}, 0 ≤ x :=
    fun _ hx => hx.1.1
  exact ⟨le_csInf ⟨1, h1⟩ hl, csInf_le ⟨0, hl⟩ h1⟩

private theorem quantile_monotone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MonotoneOn (quantile a b) (Icc 0 1) := by
  intro s hs t ht hst
  apply csInf_le_csInf
  · exact ⟨0, fun x hx => hx.1.1⟩
  · refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    rw [beta_cdf_at_one ha hb]
    exact ht.2
  · exact fun x hx => ⟨hx.1, hst.trans hx.2⟩

private theorem prove_claim : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn
  let f (t : ℝ) := quantile a₁ b₁ t * quantile a₂ b₂ t
  let L := (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n
  let R := (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
  change L ≤ (∫ t in (0 : ℝ)..1, f t) ∧
    (∫ t in (0 : ℝ)..1, f t) ≤ R ∧ R - L ≤ 1 / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : MonotoneOn f (Icc 0 1) := by
    intro s hs t ht hst
    exact mul_le_mul (quantile_monotone ha₁ hb₁ hs ht hst)
      (quantile_monotone ha₂ hb₂ hs ht hst)
      (quantile_bounds ha₂ hb₂ hs.2).1 (quantile_bounds ha₁ hb₁ ht.2).1
  have hfg (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ f t ∧ f t ≤ 1 := by
    have h1 := quantile_bounds ha₁ hb₁ ht.2
    have h2 := quantile_bounds ha₂ hb₂ ht.2
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  have hdiv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (0 + (n : ℝ))) :
      x / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hx.1 hnR.le, (div_le_iff₀ hnR).2 ?_⟩
    simpa using hx.2
  have hg : MonotoneOn (fun x => f (x / (n : ℝ))) (Icc (0 : ℝ) (0 + (n : ℝ))) :=
    fun x hx y hy hxy => hf (hdiv x hx) (hdiv y hy) (div_le_div_of_nonneg_right hxy hnR.le)
  have hscale : (∫ x in (0 : ℝ)..(n : ℝ), f (x / (n : ℝ))) =
      (n : ℝ) * ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_div _ hnR.ne']
    simp [smul_eq_mul, hnR.ne']
  have hleft := hg.sum_le_integral
  have hright := hg.integral_le_sum
  simp only [zero_add, Nat.cast_succ, hscale] at hleft hright
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ hnR).2
    simpa only [mul_comm] using hleft
  · apply (le_div_iff₀ hnR).2
    simpa only [mul_comm] using hright
  · have htel :
        (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) -
          (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) = f 1 - f 0 := by
      have ht := Finset.sum_range_sub' (fun i : ℕ => f ((i : ℝ) / n)) n
      simp [Finset.sum_sub_distrib, hnR.ne'] at ht
      linarith
    unfold R L
    rw [← sub_div, htel]
    exact div_le_div_of_nonneg_right
      (by linarith [(hfg 1 ⟨zero_le_one, le_rfl⟩).2, (hfg 0 ⟨le_rfl, zero_le_one⟩).1])
      hnR.le

end OMA.S_mo_258235

theorem OMA.solution : type_of% @OMA.S_mo_258235.main :=
  OMA.S_mo_258235.prove_claim
