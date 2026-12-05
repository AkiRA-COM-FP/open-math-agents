import OMAStatements.S_mo_242028

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace OMA.DisjointSolenoidalTranslations

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def unit (i : Fin 2) : E := EuclideanSpace.single i 1

private def cutoff : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def rotateCovector : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ ℝ (unit 1)).smulRight (unit 0) -
    (ContinuousLinearMap.apply ℝ ℝ (unit 0)).smulRight (unit 1)

private def field (x : E) : E := rotateCovector (fderiv ℝ (fun z => cutoff z) x)

private lemma field_smooth : ContDiff ℝ ∞ field := by
  have hs : ContDiff ℝ ∞ (fun x : E => cutoff x) := cutoff.contDiff
  exact rotateCovector.contDiff.comp (hs.fderiv_right (by simp))

private lemma field_support : tsupport field ⊆ Metric.closedBall 0 1 := by
  have hb : tsupport (fun x : E => cutoff x) ⊆ Metric.closedBall 0 1 := by
    change closure (Function.support (⇑cutoff)) ⊆ _
    rw [cutoff.support_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hx'
  have hzero := fderiv_of_notMem_tsupport ℝ (fun h => hx' (hb h))
  exact hx (by simp [field, hzero])

private lemma field_compact : HasCompactSupport field :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport field) field_support

private lemma field_trace (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ field x).toLinearMap = 0 := by
  have hs : ContDiff ℝ ∞ (fun z : E => cutoff z) := cutoff.contDiff
  have h2 : (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  let B := fderiv ℝ (fderiv ℝ (fun z : E => cutoff z)) x
  have hB : HasFDerivAt (fderiv ℝ (fun z : E => cutoff z)) B x :=
    ((hs.fderiv_right (m := 1) (by simpa only [one_add_one_eq_two] using h2)).differentiable (by norm_num) x).hasFDerivAt
  have hF : fderiv ℝ field x = rotateCovector.comp B :=
    (rotateCovector.hasFDerivAt.comp x hB).fderiv
  have hsymm : B (unit 0) (unit 1) = B (unit 1) (unit 0) :=
    (hs.contDiffAt.isSymmSndFDerivAt (by
      simpa [minSmoothness] using h2)).eq _ _
  rw [hF, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simpa [Matrix.trace, LinearMap.toMatrix_apply, unit, rotateCovector,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (sub_eq_zero.mpr hsymm)

private lemma field_ne_zero : field ≠ 0 := by
  intro hz
  have hfd (x : E) : fderiv ℝ (fun z : E => cutoff z) x = 0 := by
    have hx : rotateCovector (fderiv ℝ (fun z : E => cutoff z) x) = 0 :=
      congrFun hz x
    have hx0 := congrArg (fun z : E => z.ofLp 0) hx
    have hx1 := congrArg (fun z : E => z.ofLp 1) hx
    have he : (fderiv ℝ (fun z : E => cutoff z) x).toLinearMap =
        (0 : E →L[ℝ] ℝ).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro i
      fin_cases i
      · simpa [unit, rotateCovector, EuclideanSpace.basisFun_apply] using hx1
      · simpa [unit, rotateCovector, EuclideanSpace.basisFun_apply] using hx0
    exact ContinuousLinearMap.ext (fun y => congrArg (fun l : E →ₗ[ℝ] ℝ => l y) he)
  have hd : Differentiable ℝ (fun z : E => cutoff z) :=
    (cutoff.contDiff (n := 1)).differentiable (by simp)
  have h00 : cutoff 0 = 1 := cutoff.one_of_mem_closedBall (by simp [cutoff])
  let z : E := EuclideanSpace.single 0 2
  have hz' : z ∉ Function.support (⇑cutoff) := by
    rw [cutoff.support_eq]
    simp [z, cutoff, Metric.mem_ball, dist_zero_right]
  have hz0 : cutoff z = 0 := by simpa only [Function.mem_support, not_not] using hz'
  have h := is_const_of_fderiv_eq_zero hd hfd 0 z
  rw [h00, hz0] at h
  norm_num at h

private abbrev Ω : Set E := Set.univ

private abbrev μ : Measure E := volume.restrict Ω

private def center (m : ℕ) : E := (3 * (m : ℝ)) • unit 0

private def translation (m : ℕ) : E ≃ₜ E := Homeomorph.addLeft (-center m)

private def translatedField (m : ℕ) : E → E := field ∘ translation m

private lemma translation_contDiff (m : ℕ) : ContDiff ℝ ∞ (translation m : E → E) := by
  change ContDiff ℝ ∞ (fun x : E => -center m + x)
  exact contDiff_const.add contDiff_id

private lemma translated_derivative (m : ℕ) (x : E) :
    fderiv ℝ (translatedField m) x = fderiv ℝ field (translation m x) := by
  have hτ : HasFDerivAt (translation m : E → E) (ContinuousLinearMap.id ℝ E) x := by
    change HasFDerivAt (fun y : E => -center m + y) (ContinuousLinearMap.id ℝ E) x
    exact (hasFDerivAt_id x).const_add _
  have hf := (field_smooth.differentiable (by simp) (translation m x)).hasFDerivAt
  simpa [translatedField] using (hf.comp x hτ).fderiv

private lemma translated_test (m : ℕ) : OMA.S_mo_242028.IsTestField Ω (translatedField m) := by
  refine ⟨field_smooth.comp (translation_contDiff m), field_compact.comp_homeomorph _, subset_univ _, ?_⟩
  intro x
  rw [translated_derivative]
  exact field_trace _

private lemma translation_preserves_volume (m : ℕ) :
    MeasurePreserving (translation m) μ μ := by
  unfold μ Ω
  rw [Measure.restrict_univ]
  change MeasurePreserving (fun x : E => -center m + x) _ _
  apply measurePreserving_add_left

private lemma center_distance (i j : ℕ) (hij : i ≠ j) :
    2 < dist (center i) (center j) := by
  have h' : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [dist_eq_norm, center, center, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hn : ‖unit 0‖ = 1 := by simp [unit]
  rw [hn, mul_one, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

private lemma zero_off_translated_ball (m : ℕ) {x : E}
    (hx : x ∉ Metric.closedBall (center m) 1) :
    translatedField m x = 0 ∧ fderiv ℝ (translatedField m) x = 0 := by
  have ht : translation m x ∉ tsupport field := by
    intro hs
    apply hx
    have hnorm := Metric.mem_closedBall.mp (field_support hs)
    rw [dist_zero_right] at hnorm
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [translation, sub_eq_add_neg, add_comm] using hnorm
  refine ⟨show field (translation m x) = 0 from image_eq_zero_of_notMem_tsupport ht, ?_⟩
  rw [translated_derivative]
  exact fderiv_of_notMem_tsupport ℝ ht

private lemma separated_balls {i j : ℕ} (hij : i ≠ j) {x : E}
    (hi : x ∈ Metric.closedBall (center i) 1) :
    x ∉ Metric.closedBall (center j) 1 := by
  intro hj
  have hi' := Metric.mem_closedBall.mp hi
  have hj' := Metric.mem_closedBall.mp hj
  have hd := dist_triangle (center i) x (center j)
  rw [dist_comm (center i) x] at hd
  linarith [center_distance i j hij]

open OMA.S_mo_242028

private lemma field_memLp : MemLp field 2 μ :=
  field_smooth.continuous.memLp_of_hasCompactSupport field_compact

private lemma derivative_memLp : MemLp (fderiv ℝ field) 2 μ := by
  have hc : Continuous (fderiv ℝ field) := (field_smooth.fderiv_right (m := 0) (by
    change (↑(1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)).continuous
  exact hc.memLp_of_hasCompactSupport (field_compact.fderiv ℝ)

private def fieldAt (m : ℕ) : FieldL2 Ω :=
  (field_memLp.comp_measurePreserving (translation_preserves_volume m)).toLp (translatedField m)

private def derivativeAt (m : ℕ) : DerivativeL2 Ω :=
  (derivative_memLp.comp_measurePreserving (translation_preserves_volume m)).toLp
    (fderiv ℝ field ∘ translation m)

private lemma ae_fieldAt (m : ℕ) : ⇑(fieldAt m) =ᵐ[μ] translatedField m :=
  MemLp.coeFn_toLp _

private lemma ae_derivativeAt (m : ℕ) : ⇑(derivativeAt m) =ᵐ[μ] fderiv ℝ (translatedField m) := by
  have h : ⇑(derivativeAt m) =ᵐ[μ] fderiv ℝ field ∘ translation m := MemLp.coeFn_toLp _
  filter_upwards [h] with x hx
  simpa [translated_derivative] using hx

private lemma translated_graph (m : ℕ) : (fieldAt m, derivativeAt m) ∈ testGraphs Ω :=
  ⟨translatedField m, translated_test m, ae_fieldAt m, ae_derivativeAt m⟩

private def translatedH (m : ℕ) : H Ω :=
  ⟨fieldAt m, Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨(fieldAt m, derivativeAt m), translated_graph m, rfl⟩)⟩

private def shifted (m : ℕ) : V Ω :=
  ⟨(translatedH m, derivativeAt m), Submodule.le_topologicalClosure _
    (Submodule.subset_span (translated_graph m))⟩

private def baseField : FieldL2 Ω := field_memLp.toLp field

private def baseDerivative : DerivativeL2 Ω := derivative_memLp.toLp (fderiv ℝ field)

private lemma fieldAt_norm (m : ℕ) : ‖fieldAt m‖ = ‖baseField‖ := by
  calc
    ‖fieldAt m‖ = (eLpNorm (translatedField m) 2 μ).toReal := Lp.norm_toLp _ _
    _ = (eLpNorm field 2 μ).toReal := congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving field_memLp.aestronglyMeasurable
        (translation_preserves_volume m))
    _ = ‖baseField‖ := (Lp.norm_toLp _ _).symm

private lemma derivativeAt_norm (m : ℕ) : ‖derivativeAt m‖ = ‖baseDerivative‖ := by
  calc
    ‖derivativeAt m‖ = (eLpNorm (fderiv ℝ field ∘ translation m) 2 μ).toReal := Lp.norm_toLp _ _
    _ = (eLpNorm (fderiv ℝ field) 2 μ).toReal := congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving derivative_memLp.aestronglyMeasurable
        (translation_preserves_volume m))
    _ = ‖baseDerivative‖ := (Lp.norm_toLp _ _).symm

private lemma baseField_ne_zero : baseField ≠ 0 := by
  intro h
  have he : ⇑baseField =ᵐ[μ] field := MemLp.coeFn_toLp _
  rw [h] at he
  have hv : field =ᵐ[(volume : Measure E)] (0 : E → E) := by
    simpa [μ] using he.symm.trans (Lp.coeFn_zero E 2 μ)
  exact field_ne_zero ((Continuous.ae_eq_iff_eq volume field_smooth.continuous
    (continuous_const : Continuous (0 : E → E))).mp hv)

private lemma norm_sq_eq_integral_aux {G : Type*} [NormedAddCommGroup G] (v : Lp G 2 μ)
    {f : E → G} (h : (⇑v) =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hf : MemLp f 2 μ := (memLp_congr_ae h).mp (Lp.memLp v)
  rw [Lp.norm_def, eLpNorm_congr_ae h, toReal_eLpNorm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private lemma ae_sum_values {G : Type*} [NormedAddCommGroup G]
    (s : Finset ℕ) (v : ℕ → Lp G 2 μ) (f : ℕ → E → G)
    (h : ∀ i, (⇑(v i)) =ᵐ[μ] f i) :
    (⇑(∑ i ∈ s, v i)) =ᵐ[μ] (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero G 2 μ] with x hx
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), h i, ih] with x ha hb hc
      simpa [Finset.sum_insert hi, Pi.add_apply] using ha.trans (congrArg₂ (· + ·) hb hc)

private lemma norm_sq_disjoint_sum {G : Type*} [NormedAddCommGroup G]
    (s : Finset ℕ) (v : ℕ → Lp G 2 μ) (f : ℕ → E → G)
    (h : ∀ i, (⇑(v i)) =ᵐ[μ] f i)
    (hsep : ∀ (i j : ℕ) (x : E), i ≠ j → f i x ≠ 0 → f j x = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  have hp (x : E) : ‖∑ i ∈ s, f i x‖ ^ 2 = ∑ i ∈ s, ‖f i x‖ ^ 2 := by
    by_cases hex : ∃ i ∈ s, f i x ≠ 0
    · obtain ⟨i, hi, hfi⟩ := hex
      have hz (j : ℕ) (hji : j ≠ i) : f j x = 0 := hsep i j x hji.symm hfi
      have h1 : (∑ j ∈ s, f j x) = f i x :=
        Finset.sum_eq_single i (fun j _ hj => hz j hj) (fun hh => (hh hi).elim)
      have h2 : (∑ j ∈ s, ‖f j x‖ ^ 2) = ‖f i x‖ ^ 2 :=
        Finset.sum_eq_single i (fun j _ hj => by simp [hz j hj]) (fun hh => (hh hi).elim)
      rw [h1, h2]
    · push Not at hex
      have h1 : (∑ i ∈ s, f i x) = 0 := Finset.sum_eq_zero hex
      have h2 : (∑ i ∈ s, ‖f i x‖ ^ 2) = 0 := Finset.sum_eq_zero (fun i hi => by simp [hex i hi])
      simp [h1, h2]
  rw [norm_sq_eq_integral_aux _ (ae_sum_values s v f h)]
  simp_rw [hp]
  rw [integral_finsetSum s (fun i _ =>
    ((memLp_congr_ae (h i)).mp (Lp.memLp (v i))).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))]
  exact Finset.sum_congr rfl (fun i _ => (norm_sq_eq_integral_aux (v i) (h i)).symm)

private lemma norm_sq_scaled_sum_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Lp G 2 μ) (f : ℕ → E → G)
    (h : ∀ i, (⇑(v i)) =ᵐ[μ] f i)
    (hsep : ∀ (i j : ℕ) (x : E), i ≠ j → f i x ≠ 0 → f j x = 0)
    (C : ℝ) (hC : ∀ i, ‖v i‖ ≤ C) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ C ^ 2 * ∑ i ∈ s, c i ^ 2 := by
  have ha (i : ℕ) : (⇑(c i • v i)) =ᵐ[μ] (fun x => c i • f i x) := by
    filter_upwards [Lp.coeFn_smul (c i) (v i), h i] with x hu hv
    simpa only [Pi.smul_apply, hv] using hu
  rw [norm_sq_disjoint_sum s (fun i => c i • v i) (fun i x => c i • f i x) ha
    (fun i j x hij hi => by
      have hfi : f i x ≠ 0 := fun h0 => hi (by simp [h0])
      simp [hsep i j x hij hfi]), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (v i), hC i]) (sq_nonneg _)

private def fieldProjection : V Ω →ₗ[ℝ] FieldL2 Ω :=
  (H Ω).subtype.comp ((LinearMap.fst ℝ (H Ω) (DerivativeL2 Ω)).comp (V Ω).subtype)

private def derivativeProjection : V Ω →ₗ[ℝ] DerivativeL2 Ω :=
  (LinearMap.snd ℝ (H Ω) (DerivativeL2 Ω)).comp (V Ω).subtype

private lemma norm_v_eq (v : V Ω) :
    ‖v‖ = max ‖fieldProjection v‖ ‖derivativeProjection v‖ := rfl

private def bound : ℝ := max ‖baseField‖ ‖baseDerivative‖

set_option maxHeartbeats 800000 in
private lemma shifted_sum_bound (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ i ∈ s, c i • shifted i‖ ^ 2 ≤ bound ^ 2 * ∑ i ∈ s, c i ^ 2 := by
  rw [norm_v_eq]
  have hF : fieldProjection (∑ i ∈ s, c i • shifted i) = ∑ i ∈ s, c i • fieldAt i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul fieldProjection _ _)
  have hD : derivativeProjection (∑ i ∈ s, c i • shifted i) = ∑ i ∈ s, c i • derivativeAt i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul derivativeProjection _ _)
  rw [hF, hD]
  rcases le_total ‖∑ i ∈ s, c i • fieldAt i‖ ‖∑ i ∈ s, c i • derivativeAt i‖ with h | h
  · rw [max_eq_right h]
    refine norm_sq_scaled_sum_le s c derivativeAt (fun i => fderiv ℝ (translatedField i))
      ae_derivativeAt ?_ bound (fun i => (derivativeAt_norm i).le.trans (le_max_right _ _))
    intro i j x hij hi
    have hix : x ∈ Metric.closedBall (center i) 1 :=
      by_contra (fun hx => hi (zero_off_translated_ball i hx).2)
    exact (zero_off_translated_ball j (separated_balls hij hix)).2
  · rw [max_eq_left h]
    refine norm_sq_scaled_sum_le s c fieldAt translatedField ae_fieldAt ?_ bound
      (fun i => (fieldAt_norm i).le.trans (le_max_left _ _))
    intro i j x hij hi
    have hix : x ∈ Metric.closedBall (center i) 1 :=
      by_contra (fun hx => hi (zero_off_translated_ball i hx).1)
    exact (zero_off_translated_ball j (separated_balls hij hix)).1

private lemma norm_smul_v (a : ℝ) (v : V Ω) : ‖a • v‖ = ‖a‖ * ‖v‖ :=
  norm_smul a (v : H Ω × DerivativeL2 Ω)

set_option maxHeartbeats 800000 in
private lemma functional_bound (ℓ : V Ω →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖ℓ v‖ ≤ C * ‖v‖ := by
  have hc : ContinuousAt (fun v : V Ω => ℓ v) 0 := ℓ.continuous.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  refine ⟨2 / δ, by positivity, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := δ / (2 * ‖v‖)
  have ha : 0 < a := by positivity
  have hscale : a * ‖v‖ = δ / 2 := calc
    _ = (δ / 2 / ‖v‖) * ‖v‖ := by simp only [a, div_div]
    _ = _ := div_mul_cancel₀ _ hn.ne'
  have hd : dist (a • v) 0 < δ := calc
    _ = ‖a • v‖ := dist_zero_right _
    _ = ‖a‖ * ‖v‖ := norm_smul_v a v
    _ = δ / 2 := by simpa only [Real.norm_eq_abs, abs_of_pos ha] using hscale
    _ < δ := half_lt_self hδ
  have ho : ‖ℓ (a • v)‖ < 1 := by
    simpa only [map_zero, dist_zero_right] using hball hd
  have ho' : a * ‖ℓ v‖ < 1 := by
    simpa only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using ho
  have hmul : ‖ℓ v‖ * a < 1 :=
    (mul_comm (‖ℓ v‖) a).trans_lt ho'
  refine le_of_lt (calc
    ‖ℓ v‖ < 1 / a := (lt_div_iff₀ ha).mpr hmul
    _ = 2 / δ * ‖v‖ := by
      simp only [a, one_div_div]
      ring)

set_option maxHeartbeats 800000 in
private lemma shifted_weak_zero (ℓ : V Ω →L[ℝ] ℝ) :
    Tendsto (fun m => ℓ (shifted m)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := functional_bound ℓ
  let c (i : ℕ) := ℓ (shifted i)
  have hc : Summable (fun i => c i ^ 2) := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := (C * bound) ^ 2) ?_
    intro s
    let v := ∑ i ∈ s, c i • shifted i
    let S := ∑ i ∈ s, c i ^ 2
    have hs : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hv : ‖v‖ ^ 2 ≤ bound ^ 2 * S := shifted_sum_bound s c
    have hℓ : ℓ v = S := by
      dsimp only [v, S]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp [c, pow_two])
    have hupper : S ≤ C * ‖v‖ := by
      simpa only [hℓ, Real.norm_eq_abs, abs_of_nonneg hs] using hC v
    have hsq : S ^ 2 ≤ (C * bound) ^ 2 * S := calc
      _ ≤ (C * ‖v‖) ^ 2 := pow_le_pow_left₀ hs hupper 2
      _ = C ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (bound ^ 2 * S) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by ring
    change S ≤ (C * bound) ^ 2
    by_contra! hbad
    have hspos : 0 < S := (sq_nonneg _).trans_lt hbad
    have hlt := mul_lt_mul_of_pos_right hbad hspos
    have hlt' : (C * bound) ^ 2 * S < S ^ 2 := by simpa only [pow_two] using hlt
    exact (not_lt_of_ge hsq) hlt'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, c] using hc.tendsto_atTop_zero.sqrt

end

end OMA.DisjointSolenoidalTranslations

open OMA.DisjointSolenoidalTranslations in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro h
  have hfront : OMA.S_mo_242028.HasContDiffFrontier Ω 2 := by
    intro x hx
    simp [Ω] at hx
  obtain ⟨s, _, hs⟩ := h 2 Ω 2 isOpen_univ le_rfl hfront shifted 0
    (fun ℓ => by simpa using shifted_weak_zero ℓ)
  have hnorm := tendsto_norm_zero.comp hs
  have hconst : Tendsto (fun _ : ℕ => ‖baseField‖) atTop (𝓝 0) := by
    apply hnorm.congr
    intro m
    exact fieldAt_norm (s m)
  have hzero : ‖baseField‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact baseField_ne_zero (norm_eq_zero.mp hzero)
