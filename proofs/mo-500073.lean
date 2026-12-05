import OMAStatements.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.MongeAmpereBoundaryCounterexample

private abbrev E := EuclideanSpace ℝ (Fin 1)

private def domain : Set E := Metric.ball 0 1

private noncomputable def barrier (x : E) : ℝ := 1 / (1 - ‖x‖)

private lemma jensen_reciprocal (A B a b : ℝ) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hD : 0 < a * A + b * B) :
    1 / (a * A + b * B) ≤ a / A + b / B := by
  have hid : a / A + b / B - 1 / (a * A + b * B) =
      a * b * (A - B) ^ 2 / (A * B * (a * A + b * B)) := by
    field_simp [hA.ne', hB.ne', hD.ne']
    linear_combination A * B * (a + b + 1) * hab
  have hp : 0 ≤ a * b * (A - B) ^ 2 / (A * B * (a * A + b * B)) := by positivity
  linarith

private lemma barrier_convex : ConvexOn ℝ domain barrier := by
  refine ⟨convex_ball 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : ‖x‖ < 1 := by simpa [domain, Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa [domain, Metric.mem_ball, dist_zero_right] using hy
  let A := 1 - ‖x‖
  let B := 1 - ‖y‖
  have hA : 0 < A := sub_pos.mpr hx'
  have hB : 0 < B := sub_pos.mpr hy'
  have hD : 0 < a * A + b * B := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      simpa [← h, hb'] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg hb hB.le)
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      using norm_add_le (a • x) (b • y)
  have hden : a * A + b * B ≤ 1 - ‖a • x + b • y‖ := by
    dsimp [A, B]
    linarith
  change 1 / (1 - ‖a • x + b • y‖) ≤ a * (1 / A) + b * (1 / B)
  simpa only [div_eq_mul_inv, one_mul] using
    (one_div_le_one_div_of_le hD hden).trans (jensen_reciprocal A B a b hA hB ha hb hab hD)

private lemma barrier_envelope_top {x : E} (hx : x ∈ frontier domain) :
    OMA.S_mo_500073.lowerEnvelope domain barrier x = (⊤ : EReal) := by
  have hn : ‖x‖ = 1 := by
    rw [domain, frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere,
      dist_zero_right] at hx
    exact hx
  by_contra! h
  obtain ⟨q, hq, _⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr h)
  let R : ℝ := max (q : ℝ) 0 + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right (q : ℝ) 0]
  have hqR : (q : ℝ) < R := by
    dsimp [R]
    linarith [le_max_left (q : ℝ) 0]
  have hr : 1 - 1 / R < ‖x‖ := by
    rw [hn]
    linarith [one_div_pos.mpr hR]
  have he : ∀ᶠ y : E in 𝓝[domain] x, 1 - 1 / R < ‖y‖ :=
    (continuousAt_const.eventually_lt continuous_norm.continuousAt hr).filter_mono
      nhdsWithin_le_nhds
  have hlarge : ∀ᶠ y in 𝓝[domain] x, ((q : ℝ) : EReal) ≤ (barrier y : EReal) := by
    filter_upwards [he, self_mem_nhdsWithin] with y hy hyD
    have hy' : ‖y‖ < 1 := by simpa [domain, Metric.mem_ball, dist_zero_right] using hyD
    have hden : 1 - ‖y‖ < 1 / R := by linarith
    have hrec := one_div_lt_one_div_of_lt (sub_pos.mpr hy') hden
    have hstep : R < barrier y := by simpa [barrier, one_div_one_div] using hrec
    exact EReal.coe_le_coe_iff.mpr (hqR.trans hstep).le
  exact (not_le_of_gt hq) (Filter.le_liminf_of_le (by isBoundedDefault) hlarge)

private lemma constant_mass (f : E → ℝ) (c : ℝ) (s : Set E) :
    OMA.S_mo_500073.mongeAmpereMass domain (fun x => f x + c) s =
      OMA.S_mo_500073.mongeAmpereMass domain f s := by
  unfold OMA.S_mo_500073.mongeAmpereMass
  congr 1
  ext p
  constructor
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, fun y hy => by linarith [hs y hy]⟩
  · rintro ⟨x, hx, hs⟩
    exact ⟨x, hx, fun y hy => by linarith [hs y hy]⟩

end OMA.MongeAmpereBoundaryCounterexample

open OMA.MongeAmpereBoundaryCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  intro h
  have hu : ConvexOn ℝ domain (fun x => barrier x + 1) :=
    barrier_convex.add (convexOn_const 1 barrier_convex.1)
  have hmono : ∀ x ∈ frontier domain,
      OMA.S_mo_500073.lowerEnvelope domain (fun x => barrier x + 1) x ≤
        OMA.S_mo_500073.lowerEnvelope domain barrier x := by
    intro x hx
    rw [barrier_envelope_top hx]
    exact le_top
  have hm := h 1 Nat.one_pos domain (fun x => barrier x + 1) barrier Metric.isOpen_ball
    Metric.isBounded_ball hu barrier_convex hmono
    (fun s _ _ => (constant_mass barrier 1 s).ge)
  have h0 : (0 : E) ∈ domain := by simp [domain]
  have hh := hm 0 h0
  linarith
