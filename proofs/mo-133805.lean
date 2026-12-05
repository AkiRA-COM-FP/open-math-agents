import OMAStatements.S_mo_133805

open OMA.S_mo_133805
open scoped ContDiff Topology

namespace OMA.P_mo_133805

noncomputable section

private theorem twisting_scalar (b : F) (r z : ℝ) (hr : 0 < r) :
    scal b r z = -(r * deriv (fun t => b t z) r)^2 / 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hInv : deriv (fun t : ℝ => -t⁻¹) r = (r ^ 2)⁻¹ :=
    ((hasDerivAt_inv hr.ne').neg).deriv.trans (neg_neg _)
  have hG : (fun t => G b 1 1 0 t z) = (fun t : ℝ => -t⁻¹) := by
    funext t
    simp [G, C, h01, h10]
  have hG020 : G b 0 2 0 r = fun _ => 0 := by
    funext t
    simp [G, C]
  have hG121 : G b 1 2 1 r = fun _ => 0 := by
    funext t
    simp [G, C, h10, h12, h20, h21]
  have hK01 : K b 0 1 r z = (r * deriv (fun t => b t z) r)^2 / 4 := by
    simp only [K, E, if_neg h10, hG, hInv, Fin.sum_univ_three]
    simp [G, C, h01, h02, h10, h12, h20, h21]
    field_simp
    ring
  have hK02 : K b 0 2 r z = -3 * (r * deriv (fun t => b t z) r)^2 / 4 := by
    simp only [K, E, if_neg h20, if_neg h21, Fin.sum_univ_three]
    rw [hG020]
    simp [G, C, h01, h02, h20, h21]
    ring
  have hK12 : K b 1 2 r z = (r * deriv (fun t => b t z) r)^2 / 4 := by
    simp only [K, E, if_neg h10, if_neg h20, if_neg h21, Fin.sum_univ_three]
    rw [hG121]
    simp [G, C, h01, h02, h10, h12, h20, h21]
    ring
  rw [scal, hK01, hK02, hK12]
  ring

private def profile (r z : ℝ) : ℝ :=
  expNegInvGlue (1 - r^2 - z^2)

private theorem profile_deriv_ne (r z : ℝ) (hr : 0 < r) (h : r^2 + z^2 < 1) :
    deriv (fun t => profile t z) r ≠ 0 := by
  have hp : 0 < 1 - r^2 - z^2 := by linarith
  have he : ∀ᶠ t : ℝ in 𝓝 r, 0 < 1 - t^2 - z^2 := by
    exact (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => 1-t^2-z^2)).mem_nhds hp
  have heq : (fun t => profile t z) =ᶠ[𝓝 r]
      fun t => Real.exp (-(1 - t^2 - z^2)⁻¹) := by
    filter_upwards [he] with t ht
    simp [profile, expNegInvGlue, not_le.mpr ht]
  have hSq : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
    have hPow := (hasDerivAt_id r).pow 2
    change HasDerivAt (fun t : ℝ => t ^ 2) _ r at hPow
    simpa using hPow
  have hInner : HasDerivAt (fun t : ℝ => 1 - t^2 - z^2) (-(2*r)) r := by
    simpa using ((hasDerivAt_const r (1 : ℝ)).sub hSq).sub_const (z^2)
  have hDer : HasDerivAt (fun t => Real.exp (-(1 - t^2 - z^2)⁻¹))
      (Real.exp (-(1 - r^2 - z^2)⁻¹) * -(- (-(2*r)) / (1 - r^2 - z^2)^2)) r :=
    ((hInner.inv hp.ne').neg).exp
  rw [heq.deriv_eq, hDer.deriv]
  exact mul_ne_zero (Real.exp_pos _).ne'
    (neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr (neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) hr.ne'))) (pow_ne_zero 2 hp.ne')))

private def cartesian (p : P) : ℝ :=
  expNegInvGlue (1 - (p 0)^2 - (p 1)^2 - (p 2)^2)

private theorem twist_pos (a : P → ℝ) (p v : P) (hv : v ≠ 0) : 0 < twist a p v := by
  unfold twist
  by_contra! h
  have hv2 : v 2 = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (v 0 - p 1 * a p * v 2),
      sq_nonneg (v 1 + p 0 * a p * v 2)]
  simp only [hv2, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have hv0 : v 0 = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (v 0)]
  apply hv
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

end

end OMA.P_mo_133805

open OMA.P_mo_133805

/-- A smooth, compactly supported twist gives an explicit metric with the required
negative scalar curvature off the axis. -/
theorem OMA.solution : type_of% @OMA.S_mo_133805.main := by
  refine ⟨cartesian, profile, ?_, twist_pos cartesian, ?_, ?_, ?_⟩
  · unfold cartesian
    fun_prop
  · intro p
    unfold cartesian profile
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    ring
  · intro r z hr h
    rw [twisting_scalar profile r z hr]
    have hProd := mul_ne_zero hr.ne' (profile_deriv_ne r z hr h)
    nlinarith [sq_pos_of_ne_zero hProd]
  · intro p hp v
    rcases hp with hp | hp
    · have hz : cartesian p = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [twist, hz]
    · have h0 : p 0 = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (p 1)]
      have h1 : p 1 = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (p 0)]
      simp [twist, h0, h1]
