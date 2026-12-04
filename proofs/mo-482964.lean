import OMAStatements.S_mo_482964

open Finset Set Filter Topology
open scoped BigOperators
open OMA.S_mo_482964

section WeightedPower

variable {A : Type*} [Fintype A] [Nonempty A]

private noncomputable def sibsonPower (p w : A → ℝ) (s : ℝ) : ℝ :=
  ∑ x, p x * (w x) ^ s⁻¹

private noncomputable def sibsonMean (p w : A → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then Finset.univ.sup' Finset.univ_nonempty w else (sibsonPower p w s) ^ s

omit [Nonempty A] in
private theorem sibsonPower_nonnegative (p w : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (s : ℝ) :
    0 ≤ sibsonPower p w s := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.rpow_nonneg (hw i) _))

private theorem sibsonMean_endpoint_le (p w : A → ℝ) (hp : IsPMF p)
    (hw : ∀ i, 0 ≤ w i) {t : ℝ} (ht : 0 < t) :
    sibsonMean p w t ≤ sibsonMean p w 0 := by
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have hM : 0 ≤ M := (hw (Classical.choice (show Nonempty A by infer_instance))).trans
    (Finset.le_sup' w (Finset.mem_univ _))
  change (if t = 0 then M else (sibsonPower p w t)^t) ≤
    (if (0 : ℝ) = 0 then M else (sibsonPower p w 0)^(0 : ℝ))
  rw [if_neg ht.ne', if_pos rfl]
  have hsum : sibsonPower p w t ≤ M ^ t⁻¹ := by
    calc
      _ ≤ ∑ i, p i * M ^ t⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hw i) (Finset.le_sup' w (Finset.mem_univ i)) (inv_nonneg.mpr ht.le))
          (hp.1 i)
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  calc
    _ ≤ (M ^ t⁻¹)^t := Real.rpow_le_rpow (sibsonPower_nonnegative p w hp.1 hw t) hsum ht.le
    _ = M := Real.rpow_inv_rpow hM ht.ne'

private theorem sibsonMean_endpoint_ge (p w : A → ℝ) (hp : IsPMF p)
    (hw : ∀ i, 0 ≤ w i) {m t : ℝ} (hm : 0 < m) (hmle : ∀ i, m ≤ p i) (ht : 0 < t) :
    sibsonMean p w 0 ≤ m^(-t) * sibsonMean p w t := by
  rw [sibsonMean, if_pos rfl, sibsonMean, if_neg ht.ne']
  apply Finset.sup'_le
  intro i hi
  have hsum : m * (w i) ^ t⁻¹ ≤ sibsonPower p w t := by
    calc
      _ ≤ p i * (w i) ^ t⁻¹ :=
        mul_le_mul_of_nonneg_right (hmle i) (Real.rpow_nonneg (hw i) _)
      _ ≤ _ := Finset.single_le_sum
        (fun j _ => mul_nonneg (hp.1 j) (Real.rpow_nonneg (hw j) _)) hi
  have h := Real.rpow_le_rpow (mul_nonneg hm.le (Real.rpow_nonneg (hw i) _)) hsum ht.le
  rw [Real.mul_rpow hm.le (Real.rpow_nonneg (hw i) _), Real.rpow_inv_rpow (hw i) ht.ne'] at h
  have hc : m^(-t) * m^t = 1 := by
    rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
  calc
    w i = m^(-t) * (m^t * w i) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le _)

private theorem sibsonMean_antitone (p w : A → ℝ) (hp : IsPMF p)
    (hw : ∀ i, 0 ≤ w i) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sibsonMean p w t ≤ sibsonMean p w s := by
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have ht := hs.trans_lt h
  rcases hs.eq_or_lt with he | hsp
  · subst s
    exact sibsonMean_endpoint_le p w hp hw ht
  have hst0 : 0 ≤ s/t := div_nonneg hs ht.le
  have hst1 : s/t ≤ 1 := (div_le_one ht).mpr hst
  have he (i : A) : ((w i) ^ s⁻¹) ^ (s/t) = (w i) ^ t⁻¹ := by
    rw [← Real.rpow_mul (hw i)]
    congr 1
    field_simp [hsp.ne', ht.ne']
  have hj := (Real.concaveOn_rpow hst0 hst1).le_map_sum
    (t := Finset.univ) (w := p) (p := fun i => (w i)^s⁻¹)
    (fun i _ => hp.1 i) hp.2 (fun i _ => Real.rpow_nonneg (hw i) _)
  have hsum : sibsonPower p w t ≤ (sibsonPower p w s)^(s/t) := by
    simpa only [smul_eq_mul, he, sibsonPower] using hj
  rw [sibsonMean, if_neg ht.ne', sibsonMean, if_neg hsp.ne']
  calc
    _ ≤ ((sibsonPower p w s)^(s/t))^t :=
      Real.rpow_le_rpow (sibsonPower_nonnegative p w hp.1 hw t) hsum ht.le
    _ = _ := by
      rw [← Real.rpow_mul (sibsonPower_nonnegative p w hp.1 hw s), div_mul_cancel₀ _ ht.ne']

private theorem sibsonMean_ratio (p w : A → ℝ) (hp : IsPMF p) (hw : ∀ i, 0 ≤ w i)
    {m s t : ℝ} (hm : 0 < m) (hmle : ∀ i, m ≤ p i) (hs : 0 ≤ s) (hst : s ≤ t) :
    sibsonMean p w s ≤ m^(s-t) * sibsonMean p w t := by
  rcases eq_or_lt_of_le hst with he | hlt
  · subst t
    simp
  have ht := hs.trans_lt hlt
  rcases hs.eq_or_lt with he | hsp
  · subst s
    simpa only [zero_sub] using sibsonMean_endpoint_ge p w hp hw hm hmle ht
  let γ := t / s
  let z : A → ℝ := fun i => p i * (w i)^t⁻¹
  let T := sibsonPower p w t
  have hγ : 1 ≤ γ := (le_div_iff₀ hsp).mpr (by simpa only [one_mul] using hst)
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hz (i : A) : 0 ≤ z i := mul_nonneg (hp.1 i) (Real.rpow_nonneg (hw i) _)
  have hT : 0 ≤ T := sibsonPower_nonnegative p w hp.1 hw t
  have hmass (i : A) : z i ≤ T :=
    Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  have hgamma (v : ℝ) (hv : 0 ≤ v) : v^γ = v^(γ-1)*v := by
    conv_lhs => rw [show γ = (γ-1)+1 by ring]
    rw [Real.rpow_add_of_nonneg hv (sub_nonneg.mpr hγ) zero_le_one, Real.rpow_one]
  have hpt (i : A) :
      p i * (w i)^s⁻¹ ≤ (m^(1-γ)*T^(γ-1)) * z i := by
    have hpp := hm.trans_le (hmle i)
    have hz₁ : p i * (w i)^s⁻¹ = (p i)^(1-γ)*(z i)^γ := by
      dsimp only [z]
      rw [Real.mul_rpow (hp.1 i) (Real.rpow_nonneg (hw i) _), ← mul_assoc,
        ← Real.rpow_add hpp, sub_add_cancel, Real.rpow_one, ← Real.rpow_mul (hw i)]
      congr 1
      dsimp [γ]
      field_simp [ht.ne']
    calc
      _ = _ := hz₁
      _ ≤ m^(1-γ)*(z i)^γ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hm (hmle i) (sub_nonpos.mpr hγ))
          (Real.rpow_nonneg (hz i) _)
      _ = m^(1-γ)*(z i^(γ-1)*z i) := by rw [hgamma _ (hz i)]
      _ ≤ m^(1-γ)*(T^(γ-1)*z i) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hz i) (hmass i) (sub_nonneg.mpr hγ)) (hz i))
          (Real.rpow_nonneg hm.le _)
      _ = _ := by ring
  have hsum : sibsonPower p w s ≤ m^(1-γ)*T^γ := by
    calc
      _ ≤ ∑ i, (m^(1-γ)*T^(γ-1))*z i := Finset.sum_le_sum fun i _ => hpt i
      _ = _ := by
        rw [← Finset.mul_sum]
        change (m^(1-γ)*T^(γ-1))*T = _
        rw [hgamma T hT, mul_assoc]
  rw [sibsonMean, if_neg hsp.ne', sibsonMean, if_neg ht.ne']
  calc
    _ ≤ (m^(1-γ)*T^γ)^s :=
      Real.rpow_le_rpow (sibsonPower_nonnegative p w hp.1 hw s) hsum hs
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hT _),
        ← Real.rpow_mul hm.le, ← Real.rpow_mul hT,
        show (1-γ)*s = s-t by dsimp [γ]; field_simp [hsp.ne'],
        show γ*s = t by exact div_mul_cancel₀ _ hsp.ne']

end WeightedPower

section Channel

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]

private noncomputable def sibsonTotal (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  ∑ y, sibsonMean p (fun x => W x y) s

private theorem sibsonTotal_zero (p : A → ℝ) (W : A → B → ℝ) :
    sibsonTotal p W 0 = infinityBound W := by
  simp [sibsonTotal, sibsonMean, infinityBound]

private theorem sibsonTotal_one (p : A → ℝ) (W : A → B → ℝ) (hp : IsPMF p)
    (hW : ∀ x, IsPMF (W x)) : sibsonTotal p W 1 = 1 := by
  unfold sibsonTotal
  simp only [sibsonMean, if_neg one_ne_zero, sibsonPower, inv_one, Real.rpow_one]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x => (hW x).2, mul_one]
  exact hp.2

private theorem sibsonTotal_antitone (p : A → ℝ) (W : A → B → ℝ)
    (hp : IsPMF p) (hW : ∀ x, IsPMF (W x)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sibsonTotal p W t ≤ sibsonTotal p W s := by
  exact Finset.sum_le_sum (fun y _ => sibsonMean_antitone p _ hp (fun x => (hW x).1 y) hs hst)

private theorem sibsonTotal_ge_one (p : A → ℝ) (W : A → B → ℝ)
    (hp : IsPMF p) (hW : ∀ x, IsPMF (W x)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ sibsonTotal p W s := by
  rw [← sibsonTotal_one p W hp hW]
  exact sibsonTotal_antitone p W hp hW hs.1 hs.2

private theorem sibsonTotal_ratio (p : A → ℝ) (W : A → B → ℝ)
    (hp : IsPMF p) (hW : ∀ x, IsPMF (W x)) {m s t : ℝ}
    (hm : 0 < m) (hmle : ∀ x, m ≤ p x) (hs : 0 ≤ s) (hst : s ≤ t) :
    sibsonTotal p W s ≤ m^(s-t) * sibsonTotal p W t := by
  unfold sibsonTotal
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun y _ => sibsonMean_ratio p _ hp (fun x => (hW x).1 y) hm hmle hs hst)

private theorem sibsonObjective_rewrite (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) :
    logObjective p W s = Real.log (sibsonTotal p W s)/(1-s) - Real.log (1-s)/2 := by
  by_cases hs : s = 0
  · subst s
    simp [logObjective, sibsonTotal_zero]
  · simp [logObjective, sibsonTotal, sibsonMean, hs, sibsonPower]

private theorem sibsonObjective_alpha (p : A → ℝ) (W : A → B → ℝ) {a : ℝ}
    (ha : 1 < a) :
    logObjective p W a⁻¹ = Real.log (Real.sqrt (a/(a-1)) * Real.exp (sibson p W a)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hsub : 0 < a-1 := sub_pos.mpr ha
  have hdiv : 0 < a/(a-1) := div_pos ha0 hsub
  have hden : 1-a⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr ((inv_lt_one₀ ha0).mpr ha))
  have hr : a/(a-1) = (1-a⁻¹)⁻¹ := by
    field_simp [ha0.ne', hsub.ne', hden]
  rw [Real.log_mul (Real.sqrt_pos.mpr hdiv).ne' (Real.exp_ne_zero _),
    Real.log_sqrt hdiv.le, Real.log_exp, hr, Real.log_inv]
  simp only [sibson, hr, logObjective, if_neg (inv_ne_zero ha0.ne'), inv_inv]
  ring

private theorem sibson_m_le_one (p : A → ℝ) (hp : IsPMF p) {m : ℝ} (hmle : ∀ x, m ≤ p x) :
    m ≤ 1 := by
  obtain ⟨i⟩ := (show Nonempty A by infer_instance)
  calc
    m ≤ p i := hmle i
    _ ≤ ∑ x, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ i)
    _ = 1 := hp.2

private theorem sibsonObjective_ordered_bound (p : A → ℝ) (W : A → B → ℝ)
    (hp : IsPMF p) (hW : ∀ x, IsPMF (W x)) {m η s t : ℝ}
    (hm : 0 < m) (hmle : ∀ x, m ≤ p x) (hη : 0 < η) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1-η) :
    |logObjective p W s - logObjective p W t| ≤
      ((2*η)⁻¹ + Real.log (1/m)/η + Real.log (infinityBound W)/η^2) * (t-s) := by
  let C := Real.log (1/m)
  let D := Real.log (infinityBound W)
  let a := 1-s
  let b := 1-t
  let u := Real.log (sibsonTotal p W s)
  let v := Real.log (sibsonTotal p W t)
  have hsg : η ≤ a := by dsimp [a]; linarith
  have htg : η ≤ b := by dsimp [b]; linarith
  have ha := hη.trans_le hsg
  have hb := hη.trans_le htg
  have hba : b ≤ a := by dsimp [a,b]; linarith
  have hst0 : 0 ≤ t-s := sub_nonneg.mpr hst
  have hTs := sibsonTotal_ge_one p W hp hW (s := s) ⟨hs, by linarith⟩
  have hTt := sibsonTotal_ge_one p W hp hW (s := t) ⟨hs.trans hst, by linarith⟩
  have hTs0 := zero_lt_one.trans_le hTs
  have hTt0 := zero_lt_one.trans_le hTt
  have hC : 0 ≤ C := Real.log_nonneg ((one_le_div hm).mpr (sibson_m_le_one p hp hmle))
  have hv0 : 0 ≤ v := Real.log_nonneg hTt
  have hvu : v ≤ u := Real.log_le_log hTt0 (sibsonTotal_antitone p W hp hW hs hst)
  have huD : u ≤ D := by
    have ht' := sibsonTotal_antitone p W hp hW (s := 0) (t := s) le_rfl hs
    rw [sibsonTotal_zero] at ht'
    exact Real.log_le_log hTs0 ht'
  have hLdiff : u-v ≤ C*(t-s) := by
    have hR := Real.log_le_log hTs0 (sibsonTotal_ratio p W hp hW hm hmle hs hst)
    rw [Real.log_mul (Real.rpow_pos_of_pos hm _).ne' hTt0.ne', Real.log_rpow hm] at hR
    dsimp [u, v, C]
    rw [one_div, Real.log_inv]
    linarith
  have hDdiff : 0 ≤ (t-s)/(a*b) := div_nonneg hst0 (mul_nonneg ha.le hb.le)
  have hlin : u/a - v/b = (u-v)/a - v*((t-s)/(a*b)) := by
    dsimp only [a,b]
    field_simp [show 1-s ≠ 0 from ha.ne', show 1-t ≠ 0 from hb.ne']
    ring
  have hlin1 : (u-v)/a ≤ (C/η)*(t-s) := by
    calc
      _ ≤ (C*(t-s))/a := div_le_div_of_nonneg_right hLdiff ha.le
      _ ≤ (C*(t-s))/η := div_le_div_of_nonneg_left (mul_nonneg hC hst0) hη hsg
      _ = _ := by ring
  have hlin2 : v*((t-s)/(a*b)) ≤ (D/η^2)*(t-s) := by
    have hprod : η^2 ≤ a*b := by
      rw [pow_two]
      exact mul_le_mul hsg htg hη.le ha.le
    calc
      _ ≤ D*((t-s)/(a*b)) := mul_le_mul_of_nonneg_right (hvu.trans huD) hDdiff
      _ ≤ D*((t-s)/η^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hst0 (sq_pos_of_ne_zero hη.ne') hprod) (hv0.trans (hvu.trans huD))
      _ = _ := by ring
  have hlinAbs : |u/a-v/b| ≤ (C/η + D/η^2)*(t-s) := by
    rw [hlin]
    calc
      _ ≤ |(u-v)/a| + |v*((t-s)/(a*b))| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ((u-v)/a) (-(v*((t-s)/(a*b))))
      _ = (u-v)/a + v*((t-s)/(a*b)) := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hvu) ha.le),
          abs_of_nonneg (mul_nonneg hv0 hDdiff)]
      _ ≤ _ := by nlinarith only [hlin1, hlin2,
        show ((C/η)*(t-s) + (D/η^2)*(t-s)) = (C/η + D/η^2)*(t-s) by ring]
  have hPenalty : |Real.log a/2 - Real.log b/2| ≤ (2*η)⁻¹*(t-s) := by
    have hlog := Real.log_le_log hb hba
    rw [abs_of_nonneg (by linarith)]
    have hh := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hh
    have he : a/b - 1 = (t-s)/b := by
      dsimp only [a,b]
      field_simp [show 1-t ≠ 0 from hb.ne']
      ring
    rw [he] at hh
    have hgap := div_le_div_of_nonneg_left hst0 hη htg
    have hcoef : ((t-s)/η)/2 = (2*η)⁻¹*(t-s) := by field_simp [hη.ne']
    linarith
  rw [sibsonObjective_rewrite p W s, sibsonObjective_rewrite p W t]
  change |(u/a - Real.log a/2) - (v/b - Real.log b/2)| ≤
    ((2*η)⁻¹ + C/η + D/η^2)*(t-s)
  rw [show (u/a - Real.log a/2) - (v/b - Real.log b/2) =
      (u/a-v/b) - (Real.log a/2 - Real.log b/2) by ring]
  calc
    _ ≤ |u/a-v/b| + |Real.log a/2 - Real.log b/2| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (u/a-v/b) (-(Real.log a/2 - Real.log b/2))
    _ ≤ _ := by nlinarith only [hlinAbs, hPenalty,
      show (C/η + D/η^2)*(t-s)+(2*η)⁻¹*(t-s) =
        ((2*η)⁻¹ + C/η + D/η^2)*(t-s) by ring]

end Channel

/-- The compact interval contains a minimizer because the channel sum stays
at least one and the logarithmic penalty alone excludes the remaining tail. -/
theorem OMA.solution : type_of% @OMA.S_mo_482964.main := by
  intro A B _ _ _ p W m hp hW hm hmle
  let H := infinityBound W
  let η : ℝ := (2*H^2)⁻¹
  let L := (2*η)⁻¹ + Real.log (1/m)/η + Real.log H/η^2
  let U : ℝ := 1-η
  let value := logObjective p W
  have hH : 1 ≤ H := by
    simpa only [sibsonTotal_zero] using
      sibsonTotal_ge_one p W hp hW (s := 0) ⟨le_rfl, zero_le_one⟩
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hη : 0 < η := by dsimp [η]; positivity
  have hηhalf : η ≤ 1/2 := by
    dsimp [η]
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    nlinarith
  have hU : 0 < U := by dsimp [U]; linarith
  have hU1 : U < 1 := by dsimp [U]; linarith
  have hlogm : 0 ≤ Real.log (1/m) :=
    Real.log_nonneg ((one_le_div hm).mpr (sibson_m_le_one p hp hmle))
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlip (s t : ℝ) (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) :
      |value s - value t| ≤ L*|s-t| := by
    rcases le_total s t with h | h
    · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h)]
      exact sibsonObjective_ordered_bound p W hp hW hm hmle hη hs.1 h ht.2
    · rw [abs_sub_comm (value s) (value t), abs_of_nonneg (sub_nonneg.mpr h)]
      exact sibsonObjective_ordered_bound p W hp hW hm hmle hη ht.1 h hs.2
  have hLipWith : LipschitzOnWith (⟨L,hL⟩ : NNReal) value (Icc 0 U) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip s t hs ht
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) U).Nonempty from ⟨0, le_rfl, hU.le⟩) hLipWith.continuousOn
  have hmin' : ∀ s ∈ Icc (0 : ℝ) U, value s₀ ≤ value s := fun _ hs => hmin hs
  refine ⟨fun a ha => sibsonObjective_alpha p W ha, hlip, s₀, hs₀, hmin', ?_, ?_, ?_⟩
  · intro s hs
    by_cases h : s ≤ U
    · exact hmin' s ⟨hs.1.le, h⟩
    have ha : 0 < 1-s := sub_pos.mpr hs.2
    have haη : 1-s ≤ η := by
      have := lt_of_not_ge h
      dsimp [U] at this
      linarith
    have hlog := Real.log_le_log ha haη
    have hlogη : Real.log η = -Real.log 2 - 2*Real.log H := by
      dsimp [η]
      rw [Real.log_inv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hH0.ne'),
        Real.log_pow]
      push_cast
      ring
    have hT := Real.log_nonneg (sibsonTotal_ge_one p W hp hW (s := s) ⟨hs.1.le, hs.2.le⟩)
    have hq := div_nonneg hT ha.le
    calc
      value s₀ ≤ value 0 := hmin' 0 ⟨le_rfl, hU.le⟩
      _ = Real.log H := by simp [value, logObjective, H]
      _ ≤ value s := by
        change Real.log H ≤ logObjective p W s
        rw [sibsonObjective_rewrite]
        rw [hlogη] at hlog
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  · intro ε hε
    rcases hs₀.1.eq_or_lt with hz | hpos
    · have hsZero : s₀ = 0 := hz.symm
      have hL1 : 0 < L+1 := by linarith
      let x := min (U/2) (ε/(L+1))
      have hx : 0 < x := lt_min (by positivity) (div_pos hε hL1)
      have hxU : x ≤ U := (min_le_left _ _).trans (by linarith)
      have hxε : x*(L+1) ≤ ε := (le_div_iff₀ hL1).mp (min_le_right _ _)
      refine ⟨x, ⟨hx, hxU.trans_lt hU1⟩, ?_⟩
      have hLx : L*x ≤ ε := by nlinarith only [hxε, hx.le]
      have h := hlip x 0 ⟨hx.le,hxU⟩ ⟨le_rfl,hU.le⟩
      rw [sub_zero, abs_of_nonneg hx.le] at h
      rw [hsZero]
      linarith [le_abs_self (value x-value 0)]
    · exact ⟨s₀, ⟨hpos,hs₀.2.trans_lt hU1⟩, le_add_of_nonneg_right hε.le⟩
  · intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    let q := s₀*(N : ℝ)/U
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hs₀.1 hN'.le) hU.le
    have hqN : q ≤ (N : ℝ) := by
      apply (div_le_iff₀ hU).mpr
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hs₀.2 hN'.le
    have hjN : ⌊q⌋₊ ≤ N := by
      exact_mod_cast (Nat.floor_le hq0).trans hqN
    let j : Fin (N+1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le hjN⟩
    let x := (j.val : ℝ)*U/(N : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hscale : q*U = s₀*(N : ℝ) := div_mul_cancel₀ _ hU.ne'
    have hxscale : x*(N : ℝ) = (j.val : ℝ)*U := div_mul_cancel₀ _ hN'.ne'
    have hx_le : x ≤ s₀ := by
      have hj : (j.val : ℝ) ≤ q := Nat.floor_le hq0
      have h := mul_le_mul_of_nonneg_right hj hU.le
      rw [hscale, ← hxscale] at h
      by_contra! hcon
      nlinarith only [h, mul_pos (sub_pos.mpr hcon) hN']
    have hgap : s₀-x ≤ U/(N : ℝ) := by
      have hj : q < (j.val : ℝ)+1 := Nat.lt_floor_add_one q
      have h := mul_lt_mul_of_pos_right hj hU
      rw [hscale, add_mul, one_mul, ← hxscale] at h
      apply (le_div_iff₀ hN').mpr
      linarith only [h]
    have hgap' : s₀-x ≤ 1/(N : ℝ) :=
      hgap.trans (div_le_div_of_nonneg_right hU1.le hN'.le)
    refine ⟨j, ?_⟩
    change value x ≤ value s₀+L/(N : ℝ)
    have h := hlip x s₀ ⟨hx0,hx_le.trans hs₀.2⟩ hs₀
    rw [abs_sub_comm x s₀, abs_of_nonneg (sub_nonneg.mpr hx_le)] at h
    have hLgap := mul_le_mul_of_nonneg_left hgap' hL
    rw [mul_one_div] at hLgap
    linarith [le_abs_self (value x-value s₀)]
