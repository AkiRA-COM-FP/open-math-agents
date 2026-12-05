import OMAStatements.S_mo_321065

open Set Metric Filter
open scoped Topology InnerProductSpace

/-!
Take the finite span of the center lifts of a finite subcover. Projecting
orthogonally away from that span gives a holomorphic function vanishing at
each chosen center. Schwarz's lemma improves any uniform relative bound on
its norm by a factor of four. Iterating the improvement gives zero.
-/
theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  classical
  intro H _ _ _ M _ _ n L hL hchart
  choose p v hp hnh hd hv using hchart
  let U : M → Set M := fun x => p x '' ball 0 (1/16 : ℝ)
  obtain ⟨s,_,hcover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hnh x)
  let A : Set H := Set.range (fun x : ↥s => v x.val 0)
  let V : Submodule ℂ H := Submodule.span ℂ A
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let Q : H →L[ℂ] ↥(Vᗮ) := Vᗮ.orthogonalProjectionOnto
  have hker (w : H) : Q w = 0 ↔ w ∈ V := by
    change Vᗮ.orthogonalProjectionOnto w = 0 ↔ w ∈ V
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hcenter {x : M} (hx : x ∈ s) : Q (v x 0) = 0 :=
    (hker _).2 (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
  have himprove (b : ℝ) (hb : 0 ≤ b)
      (hbound : ∀ x w, w ∈ L x → ‖Q w‖ ≤ b * ‖w‖) :
      ∀ x w, w ∈ L x → ‖Q w‖ ≤ (b/4) * ‖w‖ := by
    intro y w hw
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hcover (Set.mem_univ y))
    obtain ⟨z,hz,rfl⟩ : ∃ z ∈ ball 0 (1/16 : ℝ), p x z = y := hy
    have hzn : ‖z‖ < 1/16 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    have hz1 : z ∈ ball (0 : Fin n → ℂ) 1 := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith
    have hdiff : DifferentiableOn ℂ (fun z => Q (v x z)) (ball 0 1) :=
      Q.differentiable.comp_differentiableOn (hd x)
    have hmap : MapsTo (fun z => Q (v x z)) (ball 0 1) (closedBall (Q (v x 0)) (2*b)) := by
      intro u hu
      rw [hcenter hx,Metric.mem_closedBall,dist_zero_right]
      calc
        ‖Q (v x u)‖ ≤ b * ‖v x u‖ := hbound (p x u) (v x u) (hv x u hu).1
        _ ≤ b*2 := mul_le_mul_of_nonneg_left (hv x u hu).2.2 hb
        _ = 2*b := mul_comm _ _
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmap hz1
    rw [hcenter hx,dist_zero_right,dist_zero_right,div_one] at hsch
    have hvz : ‖Q (v x z)‖ ≤ (b/4)*‖v x z‖ := by
      have hmin := (hv x z hz1).2.1
      calc
        ‖Q (v x z)‖ ≤ (2*b)*‖z‖ := hsch
        _ ≤ (2*b)*(1/16) := mul_le_mul_of_nonneg_left hzn.le (by positivity)
        _ = (b/4)*(1/2) := by ring
        _ ≤ (b/4)*‖v x z‖ := mul_le_mul_of_nonneg_left hmin (by positivity)
    have hne : v x z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hv x z hz1).2.1)
    have hspan : L (p x z) = ℂ ∙ v x z :=
      eq_span_singleton_of_mem_of_finrank_eq_one (hL (p x z)).1 (hv x z hz1).1 hne
    rw [hspan] at hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,norm_smul,norm_smul]
    calc
      ‖c‖*‖Q (v x z)‖ ≤ ‖c‖*((b/4)*‖v x z‖) :=
        mul_le_mul_of_nonneg_left hvz (norm_nonneg _)
      _ = (b/4)*(‖c‖*‖v x z‖) := by ring
  have hiter (m : ℕ) : ∀ x w, w ∈ L x → ‖Q w‖ ≤ (1/4 : ℝ)^m * ‖w‖ := by
    induction m with
    | zero =>
      intro x w _
      simpa only [pow_zero,one_mul] using Vᗮ.norm_orthogonalProjectionOnto_apply_le w
    | succ m ih =>
      intro x w hw
      have h := himprove ((1/4 : ℝ)^m) (by positivity) ih x w hw
      have hcoef : (1/4 : ℝ)^m / 4 = (1/4 : ℝ)^(m+1) := by
        rw [pow_succ]
        ring
      simpa only [hcoef] using h
  refine ⟨V,inferInstance,?_⟩
  intro x w hw
  apply (hker w).mp
  apply norm_eq_zero.mp
  have ht : Tendsto (fun m : ℕ => (1/4 : ℝ)^m * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
        (by norm_num : (1/4 : ℝ) < 1)).mul_const ‖w‖
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun m => hiter m x w hw)) (norm_nonneg _)
