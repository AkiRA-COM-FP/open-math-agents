import OMAStatements.S_mo_383369

open MeasureTheory Filter Topology
open scoped BigOperators

namespace Galerkin

private noncomputable def primitive (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ζ u * u

private theorem primitive_hasDerivAt {ζ : ℝ → ℝ} (hζ : Continuous ζ) (t : ℝ) :
    HasDerivAt (primitive ζ) (ζ t * t) t := by
  have h : Continuous (fun u : ℝ => ζ u * u) := hζ.mul continuous_id
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem primitive_nonneg {ζ : ℝ → ℝ} (hζ : ∀ t, 0 ≤ ζ t) (t : ℝ) :
    0 ≤ primitive ζ t := by
  unfold primitive
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht fun x hx => mul_nonneg (hζ x) hx.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg (le_of_not_ge ht) fun x hx =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hζ x) hx.2)

private noncomputable def evaluation {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (x : X) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i, (φ i x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i

private theorem evaluation_apply {X : Type} {k : ℕ} (φ : Fin k → X → ℝ) (x : X)
    (c : Fin k → ℝ) :
    evaluation φ x c = OMA.S_mo_383369.expansion φ c x := by
  simp [evaluation, OMA.S_mo_383369.expansion, mul_comm]

private theorem evaluation_norm_le {X : Type} {k : ℕ} {φ : Fin k → X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ i x, ‖φ i x‖ ≤ B) (x : X) :
    ‖evaluation φ x‖ ≤ (k : ℝ) * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg k) hB)
  intro c
  rw [evaluation_apply]
  unfold OMA.S_mo_383369.expansion
  calc
    ‖∑ i, c i * φ i x‖ ≤ ∑ i, ‖c i * φ i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, ‖c‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm c i) (hφ i x) (norm_nonneg _) (norm_nonneg _)
    _ = (k : ℝ) * B * ‖c‖ := by
      simp
      ring

/-- A uniform bound on the basis functions permits differentiation under the integral. -/
private theorem integral_hasFDerivAt {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {k : ℕ} (φ : Fin k → X → ℝ)
    (hφ : ∀ i, Measurable (φ i)) {B : ℝ} (hB : 0 ≤ B) (hBφ : ∀ i x, ‖φ i x‖ ≤ B)
    {ζ : ℝ → ℝ} (hζ : Continuous ζ) (c₀ : Fin k → ℝ) :
    let F := fun (c : Fin k → ℝ) (x : X) => primitive ζ (evaluation φ x c)
    let F' := fun (c : Fin k → ℝ) (x : X) =>
      (ζ (evaluation φ x c) * evaluation φ x c) • evaluation φ x
    Integrable (F' c₀) μ ∧
      HasFDerivAt (fun c => ∫ x, F c x ∂μ) (∫ x, F' c₀ x ∂μ) c₀ := by
  dsimp only
  let C : ℝ := (k : ℝ) * B
  let R : ℝ := C * (‖c₀‖ + 1)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg k) hB
  have hR : 0 ≤ R := mul_nonneg hC (by positivity)
  have hEval : ∀ x, ‖evaluation φ x‖ ≤ C := evaluation_norm_le hB hBφ
  have hRange (c : Fin k → ℝ) (hc : c ∈ Metric.ball c₀ 1) (x : X) :
      evaluation φ x c ∈ Set.Icc (-R) R := by
    have hc' : ‖c - c₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hc
    have hnorm : ‖c‖ ≤ ‖c₀‖ + 1 := by
      calc
        ‖c‖ = ‖c - c₀ + c₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ ‖c₀‖ + 1 := by linarith
    have habs : ‖evaluation φ x c‖ ≤ R :=
      (ContinuousLinearMap.le_opNorm (evaluation φ x) c).trans
        (mul_le_mul (hEval x) hnorm (norm_nonneg _) hC)
    simpa [Real.norm_eq_abs, abs_le] using habs
  have hcenter : c₀ ∈ Metric.ball c₀ 1 := Metric.mem_ball_self zero_lt_one
  have hprim : Continuous (primitive ζ) :=
    continuous_iff_continuousAt.mpr fun t => (primitive_hasDerivAt hζ t).continuousAt
  have hg : Continuous (fun t : ℝ => ζ t * t) := hζ.mul continuous_id
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hprim.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  have hD₀ : 0 ≤ D := (norm_nonneg (ζ 0 * (0 : ℝ))).trans (hD 0 ⟨neg_nonpos.mpr hR, hR⟩)
  have heval_meas : Measurable (evaluation φ) := by
    unfold evaluation
    exact Finset.measurable_sum _ fun i _ => (hφ i).smul_const _
  have hpoint_meas (c : Fin k → ℝ) : Measurable (fun x => evaluation φ x c) :=
    by
      simp only [evaluation_apply, OMA.S_mo_383369.expansion]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hφ i)
  have hf (c : Fin k → ℝ) : AEStronglyMeasurable (fun x => primitive ζ (evaluation φ x c)) μ :=
    (hprim.measurable.comp (hpoint_meas c)).aestronglyMeasurable
  have hf' : AEStronglyMeasurable
      (fun x => (ζ (evaluation φ x c₀) * evaluation φ x c₀) • evaluation φ x) μ :=
    ((hg.measurable.comp (hpoint_meas c₀)).smul heval_meas).aestronglyMeasurable
  have hbound (c : Fin k → ℝ) (hc : c ∈ Metric.ball c₀ 1) (x : X) :
      ‖(ζ (evaluation φ x c) * evaluation φ x c) • evaluation φ x‖ ≤ D * C := by
    rw [norm_smul]
    exact mul_le_mul (hD _ (hRange c hc x)) (hEval x) (norm_nonneg _) hD₀
  have hFint : Integrable (fun x => primitive ζ (evaluation φ x c₀)) μ :=
    (integrable_const M).mono' (hf c₀) (Eventually.of_forall fun x => hM _ (hRange c₀ hcenter x))
  refine ⟨(integrable_const (D * C)).mono' hf' (Eventually.of_forall (hbound c₀ hcenter)), ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball c₀ 1)
      (bound := fun _ => D * C) (Metric.ball_mem_nhds c₀ zero_lt_one)
      (Eventually.of_forall hf) hFint hf'
  · exact Eventually.of_forall fun x c hc => hbound c hc x
  · exact integrable_const _
  · exact Eventually.of_forall fun x c _ =>
      (primitive_hasDerivAt hζ (evaluation φ x c)).comp_hasFDerivAt c (evaluation φ x).hasFDerivAt

private noncomputable def quadratic {k : ℕ} (eigenvalue b c : Fin k → ℝ) : ℝ :=
  ∑ i, (eigenvalue i / 2 * (c i) ^ 2 - b i * c i)

private theorem quadratic_hasFDerivAt {k : ℕ} (eigenvalue b c : Fin k → ℝ) :
    HasFDerivAt (quadratic eigenvalue b)
      (∑ i, (eigenvalue i * c i - b i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) c := by
  unfold quadratic
  have h : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasFDerivAt (fun d : Fin k → ℝ => eigenvalue i / 2 * (d i) ^ 2 - b i * d i)
        ((eigenvalue i * c i - b i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) c := by
    intro i _
    have hproj : HasFDerivAt (fun d : Fin k → ℝ => d i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) c :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).hasFDerivAt
    have hsquare : HasFDerivAt (fun d : Fin k → ℝ => (d i) ^ 2)
        ((2 * c i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) c := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (c i)).comp_hasFDerivAt c hproj
    have hdiff := (hsquare.const_mul (eigenvalue i / 2)).sub (hproj.const_mul (b i))
    refine hdiff.congr_fderiv ?_
    ext v
    simp
    ring
  have heq : (∑ i : Fin k, (fun d : Fin k → ℝ => eigenvalue i / 2 * (d i) ^ 2 - b i * d i)) =
      (fun d : Fin k → ℝ => ∑ i, (eigenvalue i / 2 * (d i) ^ 2 - b i * d i)) := by
    funext d
    simp only [Finset.sum_apply]
  rw [← heq]
  exact HasFDerivAt.sum h

private theorem quadratic_term_lower (eigenvalue b t : ℝ) (heigenvalue : 0 < eigenvalue) :
    eigenvalue * t ^ 2 / 4 ≤ eigenvalue / 2 * t ^ 2 - b * t + b ^ 2 / eigenvalue := by
  have h : eigenvalue * t ^ 2 / 4 - (eigenvalue / 2 * t ^ 2 - b * t) ≤ b ^ 2 / eigenvalue :=
    (le_div_iff₀ heigenvalue).2 (by nlinarith [sq_nonneg (eigenvalue * t / 2 - b)])
  linarith

/-- The zero sublevel is nonempty and lies in a compact coordinate box. -/
private theorem exists_global_min {k : ℕ} (eigenvalue b : Fin k → ℝ) (heigenvalue : ∀ i, 0 < eigenvalue i)
    (potential : (Fin k → ℝ) → ℝ) (hc : Continuous potential)
    (hp : ∀ c, 0 ≤ potential c) (h0 : potential 0 = 0) :
    ∃ c : Fin k → ℝ, ∀ d, quadratic eigenvalue b c + potential c ≤ quadratic eigenvalue b d + potential d := by
  let J : (Fin k → ℝ) → ℝ := fun c => quadratic eigenvalue b c + potential c
  have hJ : Continuous J := by
    have hQ : Differentiable ℝ (quadratic eigenvalue b) :=
      fun c => (quadratic_hasFDerivAt eigenvalue b c).differentiableAt
    exact hQ.continuous.add hc
  let M : ℝ := ∑ i, (b i) ^ 2 / eigenvalue i
  let R : Fin k → ℝ := fun i => Real.sqrt (4 * M / eigenvalue i)
  have hsum (d : Fin k → ℝ) : ∑ i, eigenvalue i * (d i) ^ 2 / 4 ≤ J d + M := by
    calc
      ∑ i, eigenvalue i * (d i) ^ 2 / 4 ≤
          ∑ i, ((eigenvalue i / 2 * (d i) ^ 2 - b i * d i) + (b i) ^ 2 / eigenvalue i) :=
        Finset.sum_le_sum fun i _ => quadratic_term_lower _ _ _ (heigenvalue i)
      _ = quadratic eigenvalue b d + M := by rw [Finset.sum_add_distrib]; rfl
      _ ≤ J d + M := by dsimp [J]; linarith [hp d]
  have hcoord (d : Fin k → ℝ) (hd : J d ≤ 0) (i : Fin k) :
      d i ∈ Set.Icc (-(R i)) (R i) := by
    have hterm : eigenvalue i * (d i) ^ 2 / 4 ≤ ∑ j, eigenvalue j * (d j) ^ 2 / 4 :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
        div_nonneg (mul_nonneg (heigenvalue j).le (sq_nonneg _)) (by norm_num)) (Finset.mem_univ i)
    have hbound : eigenvalue i * (d i) ^ 2 / 4 ≤ M := by linarith [hterm, hsum d]
    have hsquare : (d i) ^ 2 ≤ 4 * M / eigenvalue i :=
      (le_div_iff₀ (heigenvalue i)).2 (by nlinarith [hbound])
    exact abs_le.mp (Real.abs_le_sqrt hsquare)
  let K : Set (Fin k → ℝ) := {c | J c ≤ 0}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi (fun i : Fin k => isCompact_Icc (a := -(R i)) (b := R i))).of_isClosed_subset
        (isClosed_le hJ continuous_const) ?_
    intro d hd
    exact fun i _ => hcoord d hd i
  have hzero : (0 : Fin k → ℝ) ∈ K := by
    change J 0 ≤ 0
    simp [J, quadratic, h0]
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn ⟨0, hzero⟩ hJ.continuousOn
  refine ⟨c, fun d => ?_⟩
  change J c ≤ J d
  by_cases hd : J d ≤ 0
  · exact hmin hd
  · have hcm : J c ≤ 0 := hcK
    linarith

end Galerkin

open Galerkin

theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  intro X _ μ _ k φ eigenvalue b ζ hφ hBound hEigenvalue hζ hζnonneg _ _ _ _
  obtain ⟨B, hB, hBφ⟩ := hBound
  let potential : (Fin k → ℝ) → ℝ := fun c => ∫ x, primitive ζ (evaluation φ x c) ∂μ
  have hI (c : Fin k → ℝ) := integral_hasFDerivAt μ φ hφ hB hBφ hζ c
  have hPot : Continuous potential :=
    continuous_iff_continuousAt.mpr fun c => (hI c).2.continuousAt
  have hp (c : Fin k → ℝ) : 0 ≤ potential c :=
    integral_nonneg fun x => primitive_nonneg hζnonneg (evaluation φ x c)
  have hz : potential 0 = 0 := by simp [potential, primitive]
  obtain ⟨c, hc⟩ := exists_global_min eigenvalue b hEigenvalue potential hPot hp hz
  let J : (Fin k → ℝ) → ℝ := fun d => quadratic eigenvalue b d + potential d
  have hmin : IsLocalMin J c := Eventually.of_forall hc
  have hderiv := (quadratic_hasFDerivAt eigenvalue b c).add (hI c).2
  have hzero := hmin.hasFDerivAt_eq_zero hderiv
  refine ⟨c, fun i => ?_⟩
  let v : Fin k → ℝ := Pi.single i 1
  have hlinear : (∑ j, (eigenvalue j * c j - b j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j :
      (Fin k → ℝ) →L[ℝ] ℝ) v = eigenvalue i * c i - b i := by
    simp [v, Pi.single_apply, Finset.sum_ite_eq']
  have heval (x : X) : evaluation φ x v = φ i x := by
    simp [evaluation, v, Pi.single_apply, Finset.sum_ite_eq']
  have hzeroAt := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ => L v) hzero
  change ((∑ j, (eigenvalue j * c j - b j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) +
      (∫ x, (ζ (evaluation φ x c) * evaluation φ x c) • evaluation φ x ∂μ)) v = 0 at hzeroAt
  rw [add_apply, hlinear, ContinuousLinearMap.integral_apply (hI c).1] at hzeroAt
  simp only [smul_apply, smul_eq_mul, heval, evaluation_apply] at hzeroAt
  linarith
