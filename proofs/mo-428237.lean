import OMAStatements.S_mo_428237
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos

open Set MeasureTheory
open scoped Interval ContDiff

namespace OMA.P_mo_428237

open OMA.S_mo_428237

noncomputable section

private def seedDiff (d x : ℝ) : ℝ := Real.exp (x - d) - Real.exp (-(x - d))

private theorem seed_pos (d x : ℝ) : 0 < positiveSeed d x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem seed_deriv (d x : ℝ) :
    HasDerivAt (positiveSeed d) (seedDiff d x) x := by
  have h := (hasDerivAt_id x).sub_const d
  change HasDerivAt (fun y => Real.exp (y-d) + Real.exp (-(y-d)))
    (Real.exp (x-d) - Real.exp (-(x-d))) x
  simpa [sub_eq_add_neg] using h.exp.fun_add h.neg.exp

private theorem seedDiff_deriv (d x : ℝ) :
    HasDerivAt (seedDiff d) (positiveSeed d x) x := by
  have h := (hasDerivAt_id x).sub_const d
  change HasDerivAt (fun y => Real.exp (y-d) - Real.exp (-(y-d)))
    (Real.exp (x-d) + Real.exp (-(x-d))) x
  simpa using h.exp.fun_sub h.neg.exp

private theorem drift_eq (σ d x : ℝ) :
    alternativeDrift σ d x = -σ^2 * seedDiff d x / positiveSeed d x := by
  rw [alternativeDrift, logarithmicDrift, (seed_deriv d x).deriv]

private theorem drift_smooth (σ d : ℝ) : ContDiff ℝ ∞ (alternativeDrift σ d) := by
  have h : (alternativeDrift σ d) =
      (fun x => -σ^2 * seedDiff d x / positiveSeed d x) :=
    funext (drift_eq σ d)
  rw [h]
  have hv : ContDiff ℝ ∞ (fun x => -σ^2 * seedDiff d x) := by
    unfold seedDiff
    fun_prop
  have hu : ContDiff ℝ ∞ (positiveSeed d) := by
    unfold positiveSeed
    fun_prop
  exact hv.div hu (fun x => (seed_pos d x).ne')

private theorem drift_zero_iff {σ : ℝ} (hσ : σ ≠ 0) (d x : ℝ) :
    alternativeDrift σ d x = 0 ↔ x = d := by
  rw [drift_eq]
  have hscale : -σ^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hσ)
  rw [div_eq_zero_iff, or_iff_left (seed_pos d x).ne', mul_eq_zero, or_iff_right hscale]
  constructor
  · intro h
    have he := Real.exp_injective (sub_eq_zero.mp h)
    linarith
  · rintro rfl
    simp [seedDiff]

private theorem drift_potential {σ : ℝ} (hσ : σ ≠ 0) (d x : ℝ) :
    (alternativeDrift σ d x)^2 / σ^2 - deriv (alternativeDrift σ d) x = σ^2 := by
  let u := positiveSeed d x
  let v := seedDiff d x
  have hu : u ≠ 0 := (seed_pos d x).ne'
  have hf : alternativeDrift σ d = (fun y => -σ^2 * seedDiff d y / positiveSeed d y) :=
    funext (drift_eq σ d)
  have hd := ((seedDiff_deriv d x).const_mul (-σ^2)).fun_div (seed_deriv d x) hu
  have hd' : deriv (alternativeDrift σ d) x = (-σ^2 * u * u - -σ^2 * v * v) / u^2 := by
    rw [hf]
    exact hd.deriv
  rw [drift_eq, hd']
  change (-σ^2*v/u)^2/σ^2 - (-σ^2*u*u - -σ^2*v*v)/u^2 = σ^2
  field_simp
  ring

private def logSeed (d x : ℝ) : ℝ := Real.log (positiveSeed d x)

private theorem logSeed_deriv (d x : ℝ) :
    HasDerivAt (logSeed d) (seedDiff d x / positiveSeed d x) x := by
  change HasDerivAt (Real.log ∘ positiveSeed d) (seedDiff d x / positiveSeed d x) x
  simpa [div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_log (seed_pos d x).ne').comp x (seed_deriv d x)

private theorem logSeed_smooth (d : ℝ) : ContDiff ℝ ∞ (logSeed d) := by
  have hu : ContDiff ℝ ∞ (positiveSeed d) := by
    unfold positiveSeed
    fun_prop
  exact hu.log (fun x => (seed_pos d x).ne')

private theorem action_formula {σ : ℝ} (hσ : σ ≠ 0) (d a b : ℝ) {z : ℝ → ℝ}
    (hz : ContDiff ℝ 1 z) :
    action σ a b (alternativeDrift σ d) z =
      (∫ t in a..b, (deriv z t)^2) / σ^2 + σ^2 * (b-a) +
        2 * (logSeed d (z b) - logSeed d (z a)) := by
  let F : ℝ → ℝ := logSeed d ∘ z
  have hF (t : ℝ) :
      HasDerivAt F (seedDiff d (z t) / positiveSeed d (z t) * deriv z t) t :=
    (logSeed_deriv d (z t)).comp t ((hz.differentiable (by norm_num) t).hasDerivAt)
  have hCz : Continuous (deriv z) := hz.continuous_deriv (by norm_num)
  have hCF : Continuous (fun t => seedDiff d (z t) / positiveSeed d (z t) * deriv z t) := by
    have hv : Continuous (seedDiff d ∘ z) := by
      unfold seedDiff
      fun_prop
    have hu : Continuous (positiveSeed d ∘ z) := by
      unfold positiveSeed
      fun_prop
    exact (hv.div hu (fun t => (seed_pos d (z t)).ne')).mul hCz
  have h1 : IntervalIntegrable (fun t => (deriv z t)^2 / σ^2) volume a b :=
    ((hCz.pow 2).div_const _).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ => σ^2) volume a b :=
    continuous_const.intervalIntegrable a b
  have h3 : IntervalIntegrable
      (fun t => 2 * (seedDiff d (z t) / positiveSeed d (z t) * deriv z t)) volume a b :=
    (continuous_const.mul hCF).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF t) (hCF.intervalIntegrable a b)
  unfold action
  calc
    _ = ∫ t in a..b, ((deriv z t)^2 / σ^2 + σ^2) +
        2 * (seedDiff d (z t) / positiveSeed d (z t) * deriv z t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hv := drift_potential hσ d (z t)
      rw [drift_eq] at hv ⊢
      have hs : σ^2 ≠ 0 := pow_ne_zero 2 hσ
      let U := positiveSeed d (z t)
      let V := seedDiff d (z t)
      let q := deriv z t
      have he : (-σ^2 * V / U - q)^2 / σ^2 =
          (-σ^2 * V / U)^2 / σ^2 + q^2 / σ^2 + 2 * (V / U * q) := by
        field_simp [hs, (seed_pos d (z t)).ne', U]
        ring
      change (-σ^2 * V / U - q)^2 / σ^2 - deriv (alternativeDrift σ d) (z t) = _
      rw [he]
      linarith
    _ = _ := by
      rw [intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_div,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hFTC]
      simp [F, mul_comm]

private def energy (a b : ℝ) (z : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, (deriv z t)^2

private theorem minimizer_iff_energy {σ : ℝ} (hσ : σ ≠ 0) (d a b x₀ x₁ : ℝ)
    (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
      ContDiff ℝ 1 z ∧ z a = x₀ ∧ z b = x₁ ∧
      ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ → energy a b z ≤ energy a b w := by
  unfold IsGlobalMinimizer
  apply and_congr_right
  intro hz
  apply and_congr_right
  intro hza
  apply and_congr_right
  intro hzb
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro hw
  apply imp_congr_right
  intro hwa
  apply imp_congr_right
  intro hwb
  rw [action_formula hσ d a b hz, action_formula hσ d a b hw, hza, hzb, hwa, hwb]
  change (energy a b z / σ^2 + _ + _ ≤ energy a b w / σ^2 + _ + _) ↔ _
  exact (add_le_add_iff_right _).trans
    ((add_le_add_iff_right _).trans (div_le_div_iff_of_pos_right (sq_pos_of_ne_zero hσ)))

private theorem line_smooth (a b x₀ x₁ : ℝ) : ContDiff ℝ 1 (line a b x₀ x₁) := by
  unfold line
  fun_prop

private theorem line_velocity (a b x₀ x₁ t : ℝ) :
    deriv (line a b x₀ x₁) t = (x₁-x₀)/(b-a) := by
  have h := (((hasDerivAt_id t).sub_const a).mul_const ((x₁-x₀)/(b-a))).const_add x₀
  exact h.deriv.trans (one_mul _)

private theorem line_start (a b x₀ x₁ : ℝ) : line a b x₀ x₁ a = x₀ := by simp [line]

private theorem line_end {a b : ℝ} (hab : a < b) (x₀ x₁ : ℝ) :
    line a b x₀ x₁ b = x₁ := by
  have h : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  unfold line
  field_simp
  ring

private theorem energy_square {a b x₀ x₁ : ℝ} (hab : a < b)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (hza : z a = x₀) (hzb : z b = x₁) :
    let m := (x₁-x₀)/(b-a)
    energy a b z = (∫ t in a..b, (deriv z t - m)^2) + (b-a)*m^2 := by
  dsimp only
  let m := (x₁-x₀)/(b-a)
  change energy a b z = (∫ t in a..b, (deriv z t - m)^2) + (b-a)*m^2
  have hC := hz.continuous_deriv_one
  have hR : IntervalIntegrable (fun t => (deriv z t - m)^2) volume a b :=
    ((hC.sub continuous_const).pow 2).intervalIntegrable a b
  have hD : IntervalIntegrable (fun t => (2*m)*deriv z t) volume a b :=
    (continuous_const.mul hC).intervalIntegrable a b
  have hK : IntervalIntegrable (fun _ : ℝ => m^2) volume a b :=
    continuous_const.intervalIntegrable a b
  have hFTC : (∫ t in a..b, deriv z t) = x₁ - x₀ := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hz.differentiable (by norm_num) t).hasDerivAt) (hC.intervalIntegrable a b)
    rwa [hza, hzb] at hh
  have hm : (b-a)*m = x₁ - x₀ := by
    have hh : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    dsimp only [m]
    field_simp
  unfold energy
  calc
    _ = ∫ t in a..b, ((deriv z t - m)^2 + (2*m)*deriv z t) - m^2 := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hR.add hD) hK, intervalIntegral.integral_add hR hD,
        intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const, ← hm]
      simp only [smul_eq_mul]
      ring

private theorem energy_line {a b : ℝ} (hab : a < b) (x₀ x₁ : ℝ) :
    energy a b (line a b x₀ x₁) = (b-a)*((x₁-x₀)/(b-a))^2 := by
  rw [energy_square hab (line_smooth ..) (line_start ..) (line_end hab ..)]
  simp [line_velocity]

private theorem straight_line_unique {a b x₀ x₁ : ℝ} (hab : a < b)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (hza : z a = x₀) (hzb : z b = x₁)
    (hmin : energy a b z ≤ energy a b (line a b x₀ x₁)) :
    EqOn z (line a b x₀ x₁) (Icc a b) := by
  let m := (x₁-x₀)/(b-a)
  let G : ℝ → ℝ := fun t => (deriv z t - m)^2
  have hG : Continuous G := (hz.continuous_deriv_one.sub continuous_const).pow 2
  have hn : ∀ t, 0 ≤ G t := fun _ => sq_nonneg _
  have hzero : (∫ t in a..b, G t) = 0 := by
    have hge : 0 ≤ ∫ t in a..b, G t :=
      intervalIntegral.integral_nonneg hab.le (fun t _ => hn t)
    rw [energy_square hab hz hza hzb, energy_line hab] at hmin
    change (∫ t in a..b, G t) + _ ≤ _ at hmin
    linarith
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Filter.Eventually.of_forall hn) (hG.intervalIntegrable a b)).mp hzero
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_of_ae_eq hae hG.continuousOn continuous_const.continuousOn
    (by rw [closure_interior_Icc hab.ne])
  have hdz (t : ℝ) (ht : t ∈ Icc a b) : deriv z t = m := by
    have hh : (deriv z t - m)^2 = 0 := heq ht
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh)
  have hdw (t : ℝ) : deriv (line a b x₀ x₁) t = m := line_velocity a b x₀ x₁ t
  have hDiffZ := hz.differentiable (by norm_num)
  have hDiffW := (line_smooth a b x₀ x₁).differentiable (by norm_num)
  apply eq_of_derivWithin_eq hDiffZ.differentiableOn hDiffW.differentiableOn
  · intro t ht
    have ht' : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hu := uniqueDiffOn_Icc hab t ht'
    rw [hDiffZ.differentiableAt.derivWithin hu, hDiffW.differentiableAt.derivWithin hu,
      hdz t ht', hdw]
  · exact hza.trans (line_start a b x₀ x₁).symm

end

end OMA.P_mo_428237

open OMA.S_mo_428237 OMA.P_mo_428237

/-- Fixed-endpoint minimizers identify the kinetic energy but cannot identify the drift:
the translated smooth drifts contribute only constants and endpoint terms to this action. -/
theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d e h
    have he : alternativeDrift σ e d = 0 := by
      rw [← h]
      exact (drift_zero_iff hσ d d).2 rfl
    exact (drift_zero_iff hσ e d).1 he
  · intro d
    refine ⟨drift_smooth σ d, ?_⟩
    rintro ⟨c, hc⟩
    have hz : alternativeDrift σ d d = 0 := (drift_zero_iff hσ d d).2 rfl
    have hc0 : c = 0 := by rwa [hc] at hz
    have ho : alternativeDrift σ d (d+1) = 0 := by simp [hc, hc0]
    have h := (drift_zero_iff hσ d (d+1)).1 ho
    linarith
  · intro d e a b x₀ x₁ z
    exact (minimizer_iff_energy hσ d a b x₀ x₁ z).trans
      (minimizer_iff_energy hσ e a b x₀ x₁ z).symm
  · intro d a b x₀ x₁ hab
    refine ⟨?_, ?_⟩
    · apply (minimizer_iff_energy hσ d a b x₀ x₁ _).2
      refine ⟨line_smooth .., line_start .., line_end hab .., ?_⟩
      intro w hw hwa hwb
      rw [energy_line hab, energy_square hab hw hwa hwb]
      have hn : 0 ≤ ∫ t in a..b, (deriv w t - (x₁-x₀)/(b-a))^2 :=
        intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
      linarith
    · intro z hz
      rcases (minimizer_iff_energy hσ d a b x₀ x₁ z).1 hz with ⟨hC,ha,hb,hm⟩
      exact straight_line_unique hab hC ha hb
        (hm _ (line_smooth ..) (line_start ..) (line_end hab ..))
