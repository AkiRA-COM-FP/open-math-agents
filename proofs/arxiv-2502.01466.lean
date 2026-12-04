import OMAStatements.S_arxiv_2502_01466

open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open OMA.S_arxiv_2502_01466

private noncomputable def ellipseEnergy (a b : ℝ) (p : Plane) : ℝ :=
  (p.1 / a)^2 + (p.2 / b)^2

private def analyticEllipse (a b : ℝ) : Set Plane :=
  {p | ellipseEnergy a b p < 1}

private theorem ellipseEnergy_continuous (a b : ℝ) : Continuous (ellipseEnergy a b) := by
  unfold ellipseEnergy
  fun_prop

private theorem analyticEllipse_open (a b : ℝ) : IsOpen (analyticEllipse a b) :=
  isOpen_lt (ellipseEnergy_continuous a b) continuous_const

private theorem ellipse_abs_of_sq_lt {x : ℝ} (h : x^2 < 1) : |x| < 1 := by
  by_contra! hh
  rw [← sq_abs x] at h
  nlinarith [sq_nonneg (|x| - 1)]

private theorem analyticEllipse_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : Plane} (hp : p ∈ analyticEllipse a b) : |p.1| < a ∧ |p.2| < b := by
  change (p.1/a)^2 + (p.2/b)^2 < 1 at hp
  have h₁ : |p.1/a| < 1 := ellipse_abs_of_sq_lt (by linarith [sq_nonneg (p.2/b)])
  have h₂ : |p.2/b| < 1 := ellipse_abs_of_sq_lt (by linarith [sq_nonneg (p.1/a)])
  rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha, one_mul] at h₁
  rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb, one_mul] at h₂
  exact ⟨h₁, h₂⟩

private theorem ellipse_weighted_square (x y c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c+d = 1) : (c*x+d*y)^2 ≤ c*x^2+d*y^2 := by
  calc
    _ = c*x^2+d*y^2-c*d*(x-y)^2 := by rw [show d = 1-c by linarith]; ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (mul_nonneg hc hd) (sq_nonneg _))

private theorem analyticEllipse_convex (a b : ℝ) : Convex ℝ (analyticEllipse a b) := by
  intro p hp q hq c d hc hd hcd
  change ellipseEnergy a b p < 1 at hp
  change ellipseEnergy a b q < 1 at hq
  change ellipseEnergy a b (c • p + d • q) < 1
  have henergy : ellipseEnergy a b (c • p + d • q) ≤
      c * ellipseEnergy a b p + d * ellipseEnergy a b q := by
    unfold ellipseEnergy
    change ((c*p.1+d*q.1)/a)^2 + ((c*p.2+d*q.2)/b)^2 ≤
      c*((p.1/a)^2+(p.2/b)^2) + d*((q.1/a)^2+(q.2/b)^2)
    simp only [add_div, mul_div_assoc]
    linarith [ellipse_weighted_square (p.1/a) (q.1/a) c d hc hd hcd,
      ellipse_weighted_square (p.2/b) (q.2/b) c d hc hd hcd]
  apply henergy.trans_lt
  rcases hc.eq_or_lt with hc0 | hcpos
  · have hd1 : d = 1 := by linarith
    rw [← hc0, hd1, zero_mul, one_mul, zero_add]
    exact hq
  · linarith [mul_lt_mul_of_pos_left hp hcpos, mul_le_mul_of_nonneg_left hq.le hd]

private theorem analyticEllipse_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticRegion (analyticEllipse a b) := by
  have ho := analyticEllipse_open a b
  refine ⟨ho, ?_, (analyticEllipse_convex a b).isConnected ⟨0, by norm_num [analyticEllipse,
    ellipseEnergy]⟩, ?_⟩
  · apply ((isCompact_Icc : IsCompact (Icc (-a) a)).prod
      (isCompact_Icc : IsCompact (Icc (-b) b))).isBounded.subset
    intro p hp
    obtain ⟨h₁, h₂⟩ := analyticEllipse_bounds ha hb hp
    exact ⟨⟨(abs_lt.mp h₁).1.le, (abs_lt.mp h₁).2.le⟩,
      ⟨(abs_lt.mp h₂).1.le, (abs_lt.mp h₂).2.le⟩⟩
  · intro p hp
    let G : Plane → ℝ := fun q => ellipseEnergy a b q - 1
    have hG : AnalyticOnNhd ℝ G univ := by
      intro q _
      dsimp [G, ellipseEnergy]
      have h₁ : AnalyticAt ℝ (fun z : Plane => z.1 / a) q := analyticAt_fst.div_const
      have h₂ : AnalyticAt ℝ (fun z : Plane => z.2 / b) q := analyticAt_snd.div_const
      exact ((h₁.pow 2).add (h₂.pow 2)).sub analyticAt_const
    have hp1 : ellipseEnergy a b p = 1 := by
      rw [frontier, ho.interior_eq] at hp
      apply le_antisymm
      · exact (closure_minimal (fun q hq => show ellipseEnergy a b q ≤ 1 from
          (show ellipseEnergy a b q < 1 from hq).le)
          (isClosed_le (ellipseEnergy_continuous a b) continuous_const)) hp.1
      · exact le_of_not_gt hp.2
    have hd : fderiv ℝ G p ≠ 0 := by
      intro hzero
      have hg := (hG p (mem_univ p)).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • p) p 1 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const p
      have hg' : HasFDerivAt G (fderiv ℝ G p) ((1 : ℝ) • p) := by
        simpa only [one_smul] using hg
      have hcomp : HasDerivAt (fun t : ℝ => G (t • p)) 0 1 := by
        simpa only [Function.comp_def, hzero, zero_apply] using
          hg'.comp_hasDerivAt 1 hline
      have hfun : (fun t : ℝ => G (t • p)) = fun t => t^2-1 := by
        funext t
        calc
          G (t • p) = t^2 * ellipseEnergy a b p - 1 := by
            change ((t*p.1)/a)^2 + ((t*p.2)/b)^2 - 1 =
              t^2*((p.1/a)^2+(p.2/b)^2)-1
            ring
          _ = t^2 - 1 := by rw [hp1, mul_one]
      have hpoly : HasDerivAt (fun t : ℝ => t^2-1) 2 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
      rw [hfun] at hcomp
      exact (by norm_num : (0 : ℝ) ≠ 2) (hcomp.unique hpoly)
    refine ⟨univ, isOpen_univ, mem_univ p, G, hG, hd, ?_⟩
    ext q
    simp only [mem_inter_iff, mem_univ, and_true, analyticEllipse, mem_ofPred_eq, G, sub_neg]

private theorem rect_volume (l r b t : ℝ) :
    volume (Ioo l r ×ˢ Ioo b t) = ENNReal.ofReal (r-l) * ENNReal.ofReal (t-b) := by
  change ((volume : Measure ℝ).prod volume) (Ioo l r ×ˢ Ioo b t) = _
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

private theorem analyticEllipse_larger {b : ℝ} (hb : 0 < b) :
    volume (analyticEllipse 1 1) < volume (analyticEllipse (8/b) b) := by
  have ha : 0 < 8/b := by positivity
  have h₁ : analyticEllipse 1 1 ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    intro p hp
    obtain ⟨hx, hy⟩ := analyticEllipse_bounds one_pos one_pos hp
    exact ⟨abs_lt.mp hx, abs_lt.mp hy⟩
  have h₂ : Ioo (-(8/b)/2) ((8/b)/2) ×ˢ Ioo (-b/2) (b/2) ⊆ analyticEllipse (8/b) b := by
    intro p hp
    change p.1 ∈ Ioo (-(8/b)/2) ((8/b)/2) ∧ p.2 ∈ Ioo (-b/2) (b/2) at hp
    have hx : |p.1/(8/b)| < 1/2 := by
      rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      apply abs_lt.mpr
      constructor <;> linarith [hp.1.1, hp.1.2]
    have hy : |p.2/b| < 1/2 := by
      rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb]
      apply abs_lt.mpr
      constructor <;> linarith [hp.2.1, hp.2.2]
    have hx2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have hy2 := pow_lt_pow_left₀ hy (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [sq_abs] at hx2 hy2
    change (p.1/(8/b))^2 + (p.2/b)^2 < 1
    linarith
  calc
    _ ≤ volume (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := measure_mono h₁
    _ = ENNReal.ofReal 4 := by
      rw [rect_volume, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ < ENNReal.ofReal 8 := ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 8) |>.mpr
      (by norm_num)
    _ = volume (Ioo (-(8/b)/2) ((8/b)/2) ×ˢ Ioo (-b/2) (b/2)) := by
      rw [rect_volume, ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      field_simp [hb.ne']
      ring
    _ ≤ _ := measure_mono h₂

private noncomputable def transverseDerivative (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p (0,1)

private theorem plane_square_integrable {f : Plane → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : Integrable (fun x => f x^2) volume := by
  have hCompact : HasCompactSupport (fun x : Plane => f x^2) :=
    hs.comp_left (g := fun z : ℝ => z^2) (by norm_num)
  have hCont : Continuous (fun x : Plane => f x^2) := hc.pow 2
  exact hCont.integrable_of_hasCompactSupport hCompact

private theorem plane_derivative_continuous {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (e : Plane) : Continuous (fun p => fderiv ℝ f p e) :=
  (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem plane_derivative_integrable {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (e : Plane) :
    Integrable (fun p => (fderiv ℝ f p e)^2) volume :=
  plane_square_integrable (plane_derivative_continuous hf e)
    ((hs.fderiv ℝ).comp_left (g := fun T : Plane →L[ℝ] ℝ => T e) (by simp))

private theorem vertical_fiber_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (x y : ℝ)
    (hint : Integrable (fun t => f (x,t)^2 + transverseDerivative f (x,t)^2) volume) :
    f (x,y)^2 ≤ ∫ t, f (x,t)^2 + transverseDerivative f (x,t)^2 := by
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  let l := min y (-R-1)
  have hly : l ≤ y := min_le_left _ _
  have hlR : l ≤ -R-1 := min_le_right _ _
  have hleft : f (x,l) = 0 := by
    by_contra hn
    have hmem : (x,l) ∈ tsupport f := subset_tsupport f hn
    have hnorm := hR (x,l) hmem
    have hb : |l| ≤ ‖(x,l)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_right _ _
    linarith [neg_le_abs l]
  let g : ℝ → ℝ := fun t => 2 * f (x,t) * transverseDerivative f (x,t)
  let G : ℝ → ℝ := fun t => f (x,t)^2 + transverseDerivative f (x,t)^2
  have hpath : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have hgc : Continuous g := by
    exact (continuous_const.mul (hf.continuous.comp hpath)).mul
      ((plane_derivative_continuous hf (0,1)).comp hpath)
  have hGcont : Continuous G :=
    ((hf.continuous.comp hpath).pow 2).add
      (((plane_derivative_continuous hf (0,1)).comp hpath).pow 2)
  have hder (t : ℝ) : HasDerivAt (fun z => f (x,z)^2) (g t) t := by
    have hpd : HasDerivAt (fun z : ℝ => (x,z)) (0,1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hfd : HasDerivAt (fun z : ℝ => f (x,z)) (transverseDerivative f (x,t)) t := by
      simpa only [Function.comp_def, transverseDerivative] using
        ((hf.differentiable (by decide)) (x,t)).hasFDerivAt.comp_hasDerivAt t hpd
    simpa only [g, Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using hfd.pow 2
  have hFTC : (∫ t in l..y, g t) = f (x,y)^2 - f (x,l)^2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hgc.intervalIntegrable l y)
  calc
    f (x,y)^2 = ∫ t in l..y, g t := by rw [hFTC, hleft]; norm_num
    _ ≤ ∫ t in l..y, G t := by
      apply intervalIntegral.integral_mono_on hly (hgc.intervalIntegrable l y)
        (hGcont.intervalIntegrable l y)
      intro t _
      dsimp [g, G]
      nlinarith [sq_nonneg (f (x,t) - transverseDerivative f (x,t))]
    _ = ∫ t in Ioc l y, G t := intervalIntegral.integral_of_le hly
    _ ≤ ∫ t, G t := by
      have hintegral := integral_add_compl (measurableSet_Ioc : MeasurableSet (Ioc l y))
        (show Integrable G volume from hint)
      have hnon : 0 ≤ ∫ t in (Ioc l y)ᶜ, G t := by
        apply integral_nonneg
        intro t
        dsimp [G]
        positivity
      linarith

private theorem strip_mass_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) {b : ℝ} (hb : 0 < b) :
    (∫ p in univ ×ˢ Ioo (-b) b, f p^2) ≤
      (2*b)*((∫ p, f p^2) + (∫ p, transverseDerivative f p^2)) := by
  let F : Plane → ℝ := fun p => f p^2
  let G : Plane → ℝ := fun p => f p^2 + transverseDerivative f p^2
  let μ : Measure ℝ := volume
  let J := Ioo (-b) b
  have hF : Integrable F (μ.prod μ) := plane_square_integrable hf.continuous hs
  have hY : Integrable (fun p => transverseDerivative f p^2) (μ.prod μ) :=
    plane_derivative_integrable hf hs (0,1)
  have hG : Integrable G (μ.prod μ) := hF.add hY
  have hproduct : (μ.prod μ).restrict (univ ×ˢ J) = μ.prod (μ.restrict J) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hFJ : Integrable F (μ.prod (μ.restrict J)) := by
    rw [← hproduct]
    exact hF.integrableOn
  have hbound : ∀ᵐ x ∂μ, (∫ y in J, F (x,y) ∂μ) ≤ (2*b)*(∫ y, G (x,y) ∂μ) := by
    filter_upwards [hG.prod_right_ae, hFJ.prod_right_ae] with x hx hxF
    have hconst : IntegrableOn (fun _ : ℝ => ∫ y, G (x,y) ∂μ) J μ := by
      exact integrableOn_const (by simp [μ, J, Real.volume_Ioo])
    calc
      _ ≤ ∫ _ in J, (∫ y, G (x,y) ∂μ) ∂μ := by
        apply integral_mono_ae hxF hconst
        exact Eventually.of_forall (fun y => vertical_fiber_bound hf hs x y hx)
      _ = _ := by
        rw [setIntegral_const]
        simp only [μ, J, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (show 0 ≤ b - -b by linarith), smul_eq_mul]
        ring
  calc
    _ = ∫ p, F p ∂μ.prod (μ.restrict J) := by rw [← hproduct]; rfl
    _ = ∫ x, (∫ y in J, F (x,y) ∂μ) ∂μ := integral_prod F hFJ
    _ ≤ ∫ x, (2*b)*(∫ y, G (x,y) ∂μ) ∂μ :=
      integral_mono_ae hFJ.integral_prod_left (hG.integral_prod_left.const_mul _) hbound
    _ = (2*b)*(∫ p, G p ∂μ.prod μ) := by rw [integral_const_mul, integral_prod G hG]
    _ = _ := by
      change (2*b)*(∫ p, F p + transverseDerivative f p^2 ∂μ.prod μ) = _
      rw [integral_add hF hY]
      rfl

private theorem thin_ellipse_subcritical {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb1 : 4*b ≤ 1) (hbk : 4*b*k^2 ≤ 1) :
    IsSubcritical (analyticEllipse a b) k := by
  intro f hf hs
  let F : Plane → ℝ := fun p => f p^2
  let U : Plane → ℝ := fun p => (fderiv ℝ f p (1,0))^2
  let V : Plane → ℝ := fun p => transverseDerivative f p^2
  have hF : Integrable F volume := plane_square_integrable hf.continuous hs
  have hU : Integrable U volume := plane_derivative_integrable hf hs (1,0)
  have hV : Integrable V volume := plane_derivative_integrable hf hs (0,1)
  have hsub : analyticEllipse a b ⊆ univ ×ˢ Ioo (-b) b := by
    intro p hp
    exact ⟨mem_univ _, abs_lt.mp (analyticEllipse_bounds ha hb hp).2⟩
  have hm : (∫ p in analyticEllipse a b, F p) ≤ (2*b)*((∫ p, F p)+(∫ p, V p)) := by
    refine le_trans ?_ (strip_mass_bound hf hs hb)
    apply setIntegral_mono_set hF.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall hsub
  have hM : 0 ≤ ∫ p, F p := integral_nonneg (fun _ => sq_nonneg _)
  have hA : 0 ≤ ∫ p, U p := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ ∫ p, V p := integral_nonneg (fun _ => sq_nonneg _)
  change 0 ≤ (∫ p, U p + V p) + k^2 * ((∫ p, F p) - 2*(∫ p in analyticEllipse a b, F p))
  rw [integral_add hU hV]
  have h1 : 0 ≤ (1-4*b*k^2)*(∫ p, V p) := mul_nonneg (sub_nonneg.mpr hbk) hB
  have h2 : 0 ≤ k^2*(1-4*b)*(∫ p, F p) :=
    mul_nonneg (mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hb1)) hM
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*k^2 by positivity)]

private theorem unit_ellipse_supercritical :
    ∃ k : ℝ, 0 < k ∧ ¬ IsSubcritical (analyticEllipse 1 1) k := by
  let f : ContDiffBump (0 : Plane) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ 1 (f : Plane → ℝ) := f.contDiff
  have hs : HasCompactSupport (f : Plane → ℝ) := f.hasCompactSupport
  let M := ∫ p, f p^2
  let E := ∫ p, energyDensity f p
  have hfzero : f 0 = 1 := f.one_of_mem_closedBall (by
    change (0 : Plane) ∈ Metric.closedBall 0 (1/4)
    simp)
  have hcs : HasCompactSupport (fun p : Plane => f p^2) :=
    hs.comp_left (g := fun z : ℝ => z^2) (by norm_num)
  have hcsq : Continuous (fun p : Plane => f p^2) := hf.continuous.pow 2
  have hM : 0 < M :=
    hcsq.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs (fun _ => sq_nonneg _)
      (by simp [hfzero] : f (0 : Plane)^2 ≠ 0)
  have hE : 0 ≤ E := integral_nonneg (fun p => by unfold energyDensity; positivity)
  have hSupport : Function.support (f : Plane → ℝ) ⊆ analyticEllipse 1 1 := by
    intro p hp
    rw [f.support_eq, Metric.mem_ball, dist_zero_right] at hp
    have hn : max |p.1| |p.2| < 1/2 := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, f] using hp
    have h₁ := pow_lt_pow_left₀ ((le_max_left _ _).trans_lt hn) (abs_nonneg p.1)
      (by decide : (2 : ℕ) ≠ 0)
    have h₂ := pow_lt_pow_left₀ ((le_max_right _ _).trans_lt hn) (abs_nonneg p.2)
      (by decide : (2 : ℕ) ≠ 0)
    rw [sq_abs] at h₁ h₂
    change (p.1/1)^2 + (p.2/1)^2 < 1
    simpa only [div_one] using (show p.1^2 + p.2^2 < 1 by linarith)
  have hMass : (∫ p in analyticEllipse 1 1, f p^2) = M := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : f p = 0 := Function.notMem_support.mp (fun hh => hp (hSupport hh))
    rw [hz]
    norm_num
  let k := Real.sqrt ((E+1)/M)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos (by linarith) hM)
  have hk2 : k^2 * M = E+1 := by
    dsimp only [k]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (E+1)/M), div_mul_cancel₀ _ hM.ne']
  refine ⟨k, hk, ?_⟩
  intro h
  have htest := h f hf hs
  rw [quadraticForm, hMass] at htest
  change 0 ≤ E + k^2*(M - 2*M) at htest
  linarith [hk2]

/-- A disk has a test function with negative quadratic form at a fixed wave number,
while an ellipse in a sufficiently thin strip has nonnegative quadratic form.
Lengthening the ellipse increases its area without changing the strip estimate. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro h
  obtain ⟨k, hk, hn⟩ := unit_ellipse_supercritical
  let b := 1 / (4*(1+k^2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbEq : 4*b*(1+k^2) = 1 := by
    dsimp only [b]
    field_simp
  have hb1 : 4*b ≤ 1 := by nlinarith [mul_nonneg hb.le (sq_nonneg k)]
  have hbk : 4*b*k^2 ≤ 1 := by nlinarith
  let D₁ := analyticEllipse 1 1
  let D₂ := analyticEllipse (8/b) b
  have hd₁ : AnalyticRegion D₁ := analyticEllipse_region one_pos one_pos
  have hd₂ : AnalyticRegion D₂ := analyticEllipse_region (by positivity) hb
  have hv : volume D₁ < volume D₂ := analyticEllipse_larger hb
  exact hn (h D₁ D₂ hd₁ hd₂ hv k hk (thin_ellipse_subcritical (by positivity) hb hb1 hbk))
