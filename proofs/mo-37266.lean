import OMAStatements.S_mo_37266

open OMA.S_mo_37266

namespace OMA.S_mo_37266
namespace Proof

private theorem represented_everywhere
    (f : Pt → ℝ) (s : Finset Plane) (hs : s.Nonempty) (hf : hasSupport f)
    (hle : ∀ p ∈ s, ∀ x, val p x ≤ f x)
    (hsk : ∀ x, skeleton s x → represented f s x) (x : Pt) :
    represented f s x := by
  classical
  by_contra hrep
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image s (fun r => val r x) hs
  obtain ⟨q, hqx, hq⟩ := hf x
  have hgap : val p x < val q x := by
    rw [hqx]
    exact lt_of_le_of_ne (hle p hp x) (fun h => hrep ⟨p, hp, h.symm⟩)
  let slope : ℝ := (q.a - p.a) * x.1 - (q.b - p.b) * x.2
  let d : ℝ := if 0 ≤ slope then 1 else -1
  have hd : 0 ≤ d * slope := by
    dsimp [d]
    split_ifs with h
    · simpa using h
    · simpa using (le_of_lt (lt_of_not_ge h))
  let z (t : ℝ) : Pt := (x.1 * (1+d*t), x.2 * (1-d*t))
  have hz0 : z 0 = x := by simp [z]
  have hv (r : Plane) : Continuous (fun t : ℝ => val r (z t)) := by
    unfold val z
    fun_prop
  have hline (t : ℝ) (ht : 0 ≤ t) : val p (z t) < val q (z t) := by
    have he : val q (z t) - val p (z t) = val q x - val p x + t * (d * slope) := by
      dsimp [val, z, slope]
      ring
    have hn := mul_nonneg ht hd
    linarith
  let A : Set ℝ := Set.Icc 0 1 ∩ ⋂ r ∈ s, {t | val r (z t) ≤ val p (z t)}
  have hAc : IsClosed A := by
    refine isClosed_Icc.inter ?_
    exact isClosed_biInter fun r _ => isClosed_le (hv r) (hv p)
  have hAk : IsCompact A := isCompact_Icc.of_isClosed_subset hAc Set.inter_subset_left
  have hA0 : 0 ∈ A := by
    refine ⟨by norm_num, ?_⟩
    simpa [Set.mem_iInter, hz0] using hpmax
  let t := sSup A
  have htA : t ∈ A := hAk.sSup_mem ⟨0, hA0⟩
  have ht0 : 0 ≤ t := htA.1.1
  have ht1 : t ≤ 1 := htA.1.2
  have htmax (r : Plane) (hr : r ∈ s) : val r (z t) ≤ val p (z t) := by
    have h := htA.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
    exact h r hr
  have htz : skeleton s (z t) := by
    by_contra h
    have hlt : t < 1 := by
      refine lt_of_le_of_ne ht1 ?_
      intro ht
      apply h
      by_cases hslope : 0 ≤ slope
      · exact Or.inr (Or.inl (by simp [z, ht, d, hslope]))
      · exact Or.inl (by simp [z, ht, d, hslope])
    let U : Set ℝ := ⋂ r ∈ s.erase p, {u | val r (z u) < val p (z u)}
    have hU : IsOpen U := isOpen_biInter_finset fun r _ => isOpen_lt (hv r) (hv p)
    have htU : t ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
      intro r hr
      obtain ⟨hrp, hrs⟩ := Finset.mem_erase.mp hr
      exact lt_of_le_of_ne (htmax r hrs) (fun he => h (Or.inr (Or.inr ⟨r, hrs, p, hp, hrp, he⟩)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t htU
    let δ := min (ε / 2) ((1 - t) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have huU : t + δ ∈ U := hball (by
      show dist (t + δ) t < ε
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact hδε)
    have huA : t + δ ∈ A := by
      constructor
      · exact ⟨by linarith, by have hb : δ ≤ (1 - t) / 2 := min_le_right _ _; linarith⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro r hr
        by_cases hrp : r = p
        · simp [hrp]
        · have hm : r ∈ s.erase p := Finset.mem_erase.mpr ⟨hrp, hr⟩
          simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at huU
          exact (huU r hm).le
    have hbound : BddAbove A := ⟨1, fun u hu => hu.1.2⟩
    have hsup : t + δ ≤ t := le_csSup hbound huA
    linarith
  obtain ⟨r, hr, hfr⟩ := hsk (z t) htz
  have hpr := htmax r hr
  have hqr := hq (z t)
  have hl := hline t ht0
  linarith

private theorem horizontal_contact (f : Pt → ℝ) (x : Pt) (h : ℝ) (p : Plane)
    (hm : flatX f x h) (hc : touches f p (sx x h)) :
    val p x = f x ∧ val p (sx x (2*h)) = f (sx x (2*h)) := by
  obtain ⟨hc, hb⟩ := hc
  have hl := hb x
  have hr := hb (sx x (2*h))
  have he : 2 * val p (sx x h) = val p x + val p (sx x (2*h)) := by
    simp only [val, sx]
    ring
  unfold flatX at hm
  constructor <;> linarith

private theorem vertical_contact (f : Pt → ℝ) (x : Pt) (k : ℝ) (p : Plane)
    (hm : flatY f x k) (hc : touches f p (sy x k)) :
    val p x = f x ∧ val p (sy x (2*k)) = f (sy x (2*k)) := by
  obtain ⟨hc, hb⟩ := hc
  have hl := hb x
  have hr := hb (sy x (2*k))
  have he : 2 * val p (sy x k) = val p x + val p (sy x (2*k)) := by
    simp only [val, sy]
    ring
  unfold flatY at hm
  constructor <;> linarith

private theorem contact_and_unique (f : Pt → ℝ) (x : Pt) (h k : ℝ)
    (hh : 0 < h) (hk : 0 < k) (hx : flatX f x h) (hy : flatY f (sx x h) k)
    (p : Plane) (hp : touches f p (sy (sx x h) k)) :
    touches f p x ∧ ∀ q, touches f q (sy (sx x h) k) → p = q := by
  have hp₁ := (vertical_contact f (sx x h) k p hy hp).1
  have hp₀ := (horizontal_contact f x h p hx ⟨hp₁, hp.2⟩).1
  refine ⟨⟨hp₀, hp.2⟩, ?_⟩
  intro q hq
  have hq₁ := (vertical_contact f (sx x h) k q hy hq).1
  have hq₀ := (horizontal_contact f x h q hx ⟨hq₁, hq.2⟩).1
  have e₀ := hp₀.trans hq₀.symm
  have e₁ := hp₁.trans hq₁.symm
  have e₂ := hp.1.trans hq.1.symm
  simp only [val, sx, sy] at e₀ e₁ e₂
  have ea : p.a = q.a := by
    have he : (p.a - q.a) * h = 0 := by linarith [e₀, e₁]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt hh))
  have eb : p.b = q.b := by
    have he : (p.b - q.b) * k = 0 := by linarith [e₁, e₂]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt hk))
  have ec : p.c = q.c := by rw [ea, eb] at e₀; linarith
  cases p
  cases q
  simp_all

end Proof
end OMA.S_mo_37266

theorem OMA.solution : type_of% @OMA.S_mo_37266.main :=
  ⟨OMA.S_mo_37266.Proof.represented_everywhere, OMA.S_mo_37266.Proof.contact_and_unique⟩
