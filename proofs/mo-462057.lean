import OMAStatements.S_mo_462057

/-!
This answers Question 2 at https://mathoverflow.net/questions/462057.
The generators project to the two standard generators of the horizontal
quotient. A rectangle gives a short word for a central correction. Positive
measure sets of sampled points then have separated normalized distances,
which keeps the variance uniformly positive.
-/

noncomputable section

open OMA.S_mo_462057 Filter MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal Topology ProbabilityTheory

namespace OMA

section Words

variable {n : ℕ}

private theorem endpoint_x_run (k : ℕ) (b : Bool) (w : List Letter) :
    endpoint (n := n) (List.replicate k (.x b) ++ w) =
      ⟨(k : ZMod n) * sign b + (endpoint w).x, (endpoint w).y,
        (k : ZMod n) * sign b * (endpoint w).y + (endpoint w).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, endpoint, ih, step, Nat.cast_succ]
    congr 1 <;> ring

private theorem endpoint_y_run (k : ℕ) (b : Bool) (w : List Letter) :
    endpoint (n := n) (List.replicate k (.y b) ++ w) =
      ⟨(endpoint w).x, (k : ZMod n) * sign b + (endpoint w).y, (endpoint w).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, endpoint, ih, step, Nat.cast_succ]
    congr 1
    ring

private def rect (a b : ℕ) (w : List Letter) : List Letter :=
  List.replicate a (.x true) ++ (List.replicate b (.y true) ++
    (List.replicate a (.x false) ++ (List.replicate b (.y false) ++ w)))

private theorem endpoint_rect (a b : ℕ) (w : List Letter) :
    endpoint (n := n) (rect a b w) =
      ⟨(endpoint w).x, (endpoint w).y, (a : ZMod n) * (b : ZMod n) + (endpoint w).z⟩ := by
  simp only [rect, endpoint_x_run, endpoint_y_run, sign, if_true, Bool.false_eq_true, if_false]
  congr 1 <;> ring

private theorem length_rect (a b : ℕ) (w : List Letter) :
    (rect a b w).length = 2 * a + 2 * b + w.length := by
  simp only [rect, List.length_append, List.length_replicate]
  omega

private def horizontal (x y : ℕ) : List Letter :=
  List.replicate y (.y true) ++ List.replicate x (.x true)

private theorem endpoint_horizontal (x y : ℕ) :
    endpoint (n := n) (horizontal x y) = ⟨(x : ZMod n), (y : ZMod n), 0⟩ := by
  have he := endpoint_x_run (n := n) x true []
  rw [List.append_nil] at he
  rw [horizontal, endpoint_y_run, he]
  simp [endpoint, sign]

private theorem distance_le_word (p : Point n) (w : List Letter) (hw : endpoint w = p) :
    distance p ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl⟩

private theorem distance_le_digits [NeZero n] (p : Point n) :
    distance p ≤ p.x.val + p.y.val + 400 + 2 * (p.z.val / 100) := by
  let w := rect 100 (p.z.val / 100) (rect 1 (p.z.val % 100) (horizontal p.x.val p.y.val))
  have hw : endpoint w = p := by
    have hq := Nat.div_add_mod p.z.val 100
    have hz : (100 : ZMod n) * ((p.z.val / 100 : ℕ) : ZMod n) +
        ((p.z.val % 100 : ℕ) : ZMod n) = p.z := by
      exact_mod_cast (show ((100 * (p.z.val / 100) + p.z.val % 100 : ℕ) : ZMod n) = p.z by
        rw [hq, ZMod.natCast_zmod_val])
    have hz' : (100 : ZMod n) * ((p.z.val / 100 : ℕ) : ZMod n) +
        ((p.z.val % 100 : ℕ) : ZMod n) = p.z := hz
    cases p
    simp only [w, endpoint_rect, endpoint_horizontal, Nat.cast_ofNat, Nat.cast_one,
      one_mul, add_zero, ZMod.natCast_zmod_val, hz']
  have hlen : w.length ≤ p.x.val + p.y.val + 400 + 2 * (p.z.val / 100) := by
    simp only [w, length_rect, horizontal, List.length_append, List.length_replicate]
    have hr := Nat.mod_lt p.z.val (by decide : 0 < 100)
    omega
  exact (distance_le_word p w hw).trans hlen

private def xTotal : List Letter → ℤ
  | [] => 0
  | .x b :: w => (if b then 1 else -1) + xTotal w
  | .y _ :: w => xTotal w

private theorem xTotal_endpoint (w : List Letter) :
    (xTotal w : ZMod n) = (endpoint w).x := by
  induction w with
  | nil => simp [xTotal, endpoint]
  | cons l w ih =>
    cases l with
    | x b => cases b <;> simp [xTotal, endpoint, step, sign, ih]
    | y b => simpa [xTotal, endpoint, step] using ih

private theorem xTotal_natAbs (w : List Letter) : (xTotal w).natAbs ≤ w.length := by
  induction w with
  | nil => simp [xTotal]
  | cons l w ih =>
    cases l with
    | y b => simpa [xTotal] using ih.trans (Nat.le_succ _)
    | x b =>
      change ((if b then (1 : ℤ) else -1) + xTotal w).natAbs ≤ w.length + 1
      refine (Int.natAbs_add_le _ _).trans ?_
      cases b <;> simp <;> omega

private theorem min_val_cast_le_abs [NeZero n] (a : ℤ) (p : ZMod n) (ha : (a : ZMod n) = p) :
    min p.val (n - p.val) ≤ a.natAbs := by
  by_cases hlarge : n ≤ a.natAbs
  · exact (min_le_left _ _).trans ((ZMod.val_lt p).le.trans hlarge)
  by_cases hsign : 0 ≤ a
  · have habs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hsign
    have hz : (a.natAbs : ZMod n) = p := by rw [← Int.cast_natCast, habs, ha]
    have hv : p.val = a.natAbs := by
      rw [← hz, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlarge)]
    exact hv ▸ min_le_left _ _
  · have habs : (a.natAbs : ℤ) = -a := by omega
    have hz : (a.natAbs : ZMod n) = -p := by
      rw [← Int.cast_natCast, habs, Int.cast_neg, ha]
    have hv : (-p).val = a.natAbs := by
      rw [← hz, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlarge)]
    by_cases hp : p = 0
    · simp [hp]
    · let _ : NeZero p := ⟨hp⟩
      have hneg : (-p).val = n - p.val := ZMod.val_neg_of_ne_zero p
      exact (min_le_right _ _).trans (le_of_eq (hneg.symm.trans hv))

private theorem min_val_le_distance [NeZero n] (p : Point n) :
    min p.x.val (n - p.x.val) ≤ distance p := by
  have hex : Set.Nonempty {k | ∃ w : List Letter, endpoint w = p ∧ w.length = k} := by
    let w := rect 1 p.z.val (horizontal p.x.val p.y.val)
    refine ⟨w.length, w, ?_, rfl⟩
    cases p
    simp [w, endpoint_rect, endpoint_horizontal]
  obtain ⟨w, hw, hlen⟩ := Nat.sInf_mem hex
  have ha := xTotal_endpoint (n := n) w
  rw [hw] at ha
  unfold distance
  rw [← hlen]
  exact (min_val_cast_le_abs (xTotal w) p.x ha).trans (xTotal_natAbs w)

end Words

section Sampling

private def samplePoint (n : ℕ) (s : Cube) : Point n :=
  ⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩

set_option maxHeartbeats 1000000 in
private theorem sample_measurable (n : ℕ) : Measurable (sampleDistance n) := by
  let r : I → ℕ := fun u ↦ ⌊(n : ℝ) * (u : ℝ)⌋₊
  have hv : Measurable (fun u : I ↦ (u : ℝ)) := measurable_subtype_coe
  have hc : Measurable (fun u : I ↦ (n : ℝ) * (u : ℝ)) := measurable_const.mul hv
  have hr : Measurable r := hc.nat_floor
  let f : ℕ × ℕ × ℕ → ℝ := fun t ↦
    (distance (⟨(t.1 : ZMod n), (t.2.1 : ZMod n), (t.2.2 : ZMod n)⟩ : Point n) : ℝ) / n
  have hf : Measurable f := measurable_of_countable f
  have hx : Measurable (fun s : Cube ↦ s.1) := measurable_fst
  have hy : Measurable (fun s : Cube ↦ s.2.1) := measurable_fst.comp measurable_snd
  have hz : Measurable (fun s : Cube ↦ s.2.2) := measurable_snd.comp measurable_snd
  have hg : Measurable (fun s : Cube ↦ (r s.1, r s.2.1, r s.2.2)) :=
    (hr.comp hx).prodMk ((hr.comp hy).prodMk (hr.comp hz))
  change Measurable (f ∘ fun s : Cube ↦ (r s.1, r s.2.1, r s.2.2))
  exact hf.comp hg

private theorem normalized_upper_aux {n : ℕ} [NeZero n] (hn : 10000 ≤ n) (p : Point n) :
    (distance p : ℝ) ≤ (p.x.val : ℝ) + (p.y.val : ℝ) + (n : ℝ) / 10 - (n : ℝ) / 50 := by
  have he : (distance p : ℝ) ≤ (p.x.val : ℝ) + (p.y.val : ℝ) + 400 +
      2 * ((p.z.val / 100 : ℕ) : ℝ) := by exact_mod_cast distance_le_digits p
  have hq : ((p.z.val / 100 : ℕ) : ℝ) * 100 ≤ n := by
    exact_mod_cast ((Nat.div_mul_le_self p.z.val 100).trans (ZMod.val_lt p.z).le)
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem sample_nonneg (n : ℕ) (s : Cube) : 0 ≤ sampleDistance n s := by
  unfold sampleDistance
  positivity

private theorem sample_upper {n : ℕ} (hn : 10000 ≤ n) (s : Cube) :
    sampleDistance n s ≤ 3 := by
  let _ : NeZero n := ⟨by omega⟩
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let p := samplePoint n s
  change (distance p : ℝ) / n ≤ 3
  apply (div_le_iff₀ hnp).2
  have hx : (p.x.val : ℝ) ≤ n := by exact_mod_cast (ZMod.val_lt p.x).le
  have hy : (p.y.val : ℝ) ≤ n := by exact_mod_cast (ZMod.val_lt p.y).le
  linarith [normalized_upper_aux hn p]

private def uSmall : I := ⟨1 / 100, by constructor <;> norm_num⟩
private def uThird : I := ⟨1 / 3, by constructor <;> norm_num⟩
private def uHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def smallCell : Set Cube :=
  Set.Icc 0 uSmall ×ˢ (Set.Icc 0 uSmall ×ˢ Set.univ)

private def largeCell : Set Cube :=
  Set.Icc uThird uHalf ×ˢ Set.univ

private theorem smallCell_measurable : MeasurableSet smallCell :=
  measurableSet_Icc.prod (measurableSet_Icc.prod MeasurableSet.univ)

private theorem largeCell_measurable : MeasurableSet largeCell :=
  measurableSet_Icc.prod MeasurableSet.univ

private theorem smallCell_volume : (volume : Measure Cube).real smallCell = 1 / 10000 := by
  simp [smallCell, Measure.volume_eq_prod, unitInterval.volume_Icc,
    measureReal_def, uSmall, ENNReal.toReal_mul]
  norm_num

private theorem largeCell_volume : (volume : Measure Cube).real largeCell = 1 / 6 := by
  simp [largeCell, Measure.volume_eq_prod, unitInterval.volume_Icc,
    measureReal_def, uThird, uHalf]
  norm_num

private theorem residue_val_le {n : ℕ} (u : I) :
    ((residue n u).val : ℝ) ≤ (n : ℝ) * (u : ℝ) := by
  rw [residue, ZMod.val_natCast]
  have hr : (↑(⌊(n : ℝ) * (u : ℝ)⌋₊ % n) : ℝ) ≤ ↑⌊(n : ℝ) * (u : ℝ)⌋₊ := by
    exact_mod_cast Nat.mod_le (⌊(n : ℝ) * (u : ℝ)⌋₊) n
  exact hr.trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) u.prop.1))

private theorem sample_small {n : ℕ} (hn : 10000 ≤ n) {s : Cube} (hs : s ∈ smallCell) :
    sampleDistance n s ≤ 1 / 10 := by
  let _ : NeZero n := ⟨by omega⟩
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (s.1 : ℝ) ≤ 1 / 100 := hs.1.2
  have hy : (s.2.1 : ℝ) ≤ 1 / 100 := hs.2.1.2
  let p := samplePoint n s
  change (distance p : ℝ) / n ≤ 1 / 10
  apply (div_le_iff₀ hnp).2
  have hx' : (p.x.val : ℝ) ≤ (n : ℝ) / 100 :=
    (residue_val_le s.1).trans (by linarith [mul_le_mul_of_nonneg_left hx hnp.le])
  have hy' : (p.y.val : ℝ) ≤ (n : ℝ) / 100 :=
    (residue_val_le s.2.1).trans (by linarith [mul_le_mul_of_nonneg_left hy hnp.le])
  linarith [normalized_upper_aux hn p]

private theorem sample_large {n : ℕ} (hn : 10000 ≤ n) {s : Cube} (hs : s ∈ largeCell) :
    1 / 4 ≤ sampleDistance n s := by
  let _ : NeZero n := ⟨by omega⟩
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 / 3 ≤ (s.1 : ℝ) := hs.1.1
  have hy : (s.1 : ℝ) ≤ 1 / 2 := hs.1.2
  let p := samplePoint n s
  let k := ⌊(n : ℝ) * (s.1 : ℝ)⌋₊
  have hf₁ : (k : ℝ) ≤ (n : ℝ) * (s.1 : ℝ) :=
    Nat.floor_le (mul_nonneg hnp.le s.1.prop.1)
  have hf₂ : (n : ℝ) * (s.1 : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : (k : ℝ) ≤ (n : ℝ) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hy hnp.le]
  have hkl : (n : ℝ) / 4 ≤ k := by
    linarith [mul_le_mul_of_nonneg_left hx hnp.le]
  have hkn : k < n := by exact_mod_cast (show (k : ℝ) < n by linarith)
  have hv : p.x.val = k := by
    change ((k : ZMod n)).val = k
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn]
  have hd : ((min p.x.val (n - p.x.val) : ℕ) : ℝ) ≤ (distance p : ℝ) :=
    Nat.cast_le.mpr (min_val_le_distance p)
  rw [Nat.cast_min, hv, Nat.cast_sub hkn.le] at hd
  change 1 / 4 ≤ (distance p : ℝ) / n
  apply (le_div_iff₀ hnp).2
  refine (le_min ?_ ?_).trans hd <;> linarith

end Sampling

section Limit

private theorem variance_lower {n : ℕ} (hn : 10000 ≤ n) :
    (1 / 2000 : ℝ) ^ 2 ≤ variance (sampleDistance n) volume := by
  let X := sampleDistance n
  let m : ℝ := ∫ x, X x
  let Y := fun x ↦ (X x - m) ^ 2
  have hx : Measurable X := sample_measurable n
  have hy : Measurable Y := (hx.sub measurable_const).pow_const 2
  have hiy : Integrable Y volume := by
    apply (integrable_const ((3 + |m|) ^ 2)).mono' hy.aestronglyMeasurable
    exact Eventually.of_forall (fun x ↦ by
      have h0 := sample_nonneg n x
      have h3 := sample_upper hn x
      have habs : |X x - m| ≤ 3 + |m| := by
        calc
          |X x - m| ≤ |X x| + |m| := abs_sub _ _
          _ ≤ 3 + |m| := by
            rw [abs_of_nonneg h0]
            exact add_le_add_left h3 _
      change |(X x - m) ^ 2| ≤ (3 + |m|) ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (X x - m), abs_nonneg m, sq_abs (X x - m)])
  have hv : variance X volume = ∫ x, Y x := variance_eq_integral hx.aemeasurable
  change (1 / 2000 : ℝ) ^ 2 ≤ variance X volume
  rw [hv]
  suffices sep : ∃ A : Set Cube, MeasurableSet A ∧ 1 / 10000 ≤ (volume : Measure Cube).real A ∧
      ∀ x ∈ A, (1 / 20 : ℝ) ^ 2 ≤ Y x by
    obtain ⟨A, hA, hp, hsep⟩ := sep
    have hc : Integrable (fun _ : Cube ↦ (1 / 20 : ℝ) ^ 2) volume := integrable_const _
    calc
      (1 / 2000 : ℝ) ^ 2 = (1 / 10000 : ℝ) * (1 / 20 : ℝ) ^ 2 := by norm_num
      _ ≤ (volume : Measure Cube).real A * (1 / 20 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = ∫ _ in A, (1 / 20 : ℝ) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in A, Y x := setIntegral_mono_on hc.integrableOn hiy.integrableOn hA hsep
      _ ≤ ∫ x, Y x := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun _ ↦ sq_nonneg _)) hiy
  by_cases hm : m ≤ 1 / 6
  · refine ⟨largeCell, largeCell_measurable, by rw [largeCell_volume]; norm_num, ?_⟩
    intro x hx
    have hL : 1 / 4 ≤ X x := sample_large hn hx
    change (1 / 20 : ℝ) ^ 2 ≤ (X x - m) ^ 2
    have ht : 1 / 20 ≤ X x - m := by linarith
    exact pow_le_pow_left₀ (by norm_num) ht _
  · refine ⟨smallCell, smallCell_measurable, by rw [smallCell_volume], ?_⟩
    intro x hx
    have hS : X x ≤ 1 / 10 := sample_small hn hx
    change (1 / 20 : ℝ) ^ 2 ≤ (X x - m) ^ 2
    have ht : 1 / 20 ≤ m - X x := by linarith
    rw [show (X x - m) ^ 2 = (m - X x) ^ 2 by ring]
    exact pow_le_pow_left₀ (by norm_num) ht 2

private theorem standardized_upper {n : ℕ} (hn : 10000 ≤ n) (s : Cube) :
    standardized n s ≤ 6000 := by
  have hv := Real.sqrt_le_sqrt (variance_lower hn)
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2000)] at hv
  have hpos : 0 < Real.sqrt (variance (sampleDistance n) volume) :=
    (by norm_num : (0 : ℝ) < 1 / 2000).trans_le hv
  have hmean : 0 ≤ ∫ x, sampleDistance n x := integral_nonneg (sample_nonneg n)
  unfold standardized
  apply (div_le_iff₀ hpos).2
  linarith [sample_upper hn s]

end Limit

end OMA

open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462057.main) := by
  intro h
  let U := Set.Ioo (6000 : ℝ) 6001
  have hU : IsOpen U := isOpen_Ioo
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU
  simp only [ProbabilityMeasure.coe_mk] at hlim
  change ((gaussianReal 0 1).map id) U ≤
    liminf (fun n ↦ (volume : Measure Cube).map (standardized n) U) atTop at hlim
  rw [Measure.map_id] at hlim
  have hzero : ∀ᶠ n in atTop, (volume : Measure Cube).map (standardized n) U = 0 := by
    filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hU.measurableSet]
    have hempty : standardized n ⁻¹' U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact not_lt_of_ge (standardized_upper hn x) hx.1
    rw [hempty, measure_empty]
  have hle : liminf (fun n ↦ (volume : Measure Cube).map (standardized n) U) atTop ≤ 0 :=
    liminf_le_of_frequently_le' (hzero.mono (fun _ hn ↦ hn.le)).frequently
  have hz : gaussianReal 0 1 U = 0 := le_antisymm (hlim.trans hle) zero_le
  have hm := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  change volume (Set.Ioo (6000 : ℝ) 6001) = 0 at hm
  rw [Real.volume_Ioo] at hm
  norm_num at hm

