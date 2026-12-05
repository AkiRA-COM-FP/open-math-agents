import OMAStatements.S_mo_194860

open OMA.S_mo_194860
open Set Metric MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  let U : Set Plane := ball 0 1
  have hU : IsOpen U := isOpen_ball
  have hlag (T : Submodule ℝ Plane) : lag 1 T ↔ lag 2 T := by
    unfold lag
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro hzero u hu v hv
      have hz := hzero u hu v hv
      unfold omega at hz ⊢
      linarith
    · intro hzero u hu v hv
      have hz := hzero u hu v hv
      unfold omega at hz ⊢
      linarith
  obtain ⟨f,_,hbij,_,_,_,hSmooth,_,hForm⟩ := h U hU 1 2 (by norm_num) (by norm_num) hlag
  have hder (x : Plane) (hx : x ∈ U) : HasFDerivWithinAt f (fderiv ℝ f x) U x := by
    have hf : DifferentiableAt ℝ f x :=
      (hSmooth.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    exact hf.hasFDerivAt.hasFDerivWithinAt
  have hdet (x : Plane) (hx : x ∈ U) :
      (fderiv ℝ f x).toLinearMap.det = (1/2 : ℝ) := by
    have hh := hForm x hx (Pi.single 0 1) (Pi.single 1 1)
    unfold omega at hh
    norm_num [Pi.single_apply] at hh
    rw [← LinearMap.det_toMatrix',Matrix.det_fin_two]
    simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
    linarith
  have hv := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure Plane) hU.measurableSet hder hbij.injOn (fun _ => 1)
  rw [hbij.image_eq] at hv
  simp only [mul_one,lintegral_const,one_mul,Measure.restrict_apply_univ] at hv
  have hi : (∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ f x).toLinearMap.det|) =
      ENNReal.ofReal (1/2 : ℝ) * volume U := by
    calc
      _ = ∫⁻ _ in U, ENNReal.ofReal (1/2 : ℝ) := by
        apply setLIntegral_congr_fun hU.measurableSet
        intro x hx
        change ENNReal.ofReal |(fderiv ℝ f x).toLinearMap.det| = ENNReal.ofReal (1/2 : ℝ)
        rw [hdet x hx,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  rw [hi] at hv
  have hpos : 0 < volume U :=
    hU.measure_pos volume ⟨0,mem_ball_self (by norm_num)⟩
  have hfin : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hpos' : 0 < (volume U).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have he := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2)] at he
  linarith
