import OMAStatements.S_mo_203891

open OMA.S_mo_203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t _ ht ht0
  have hp : deriv (fun w : ℂ => w^2) s = 2*s := by
    simp
  have hminor : s^2 - s*(2*s) = -(s^2) := by ring
  let u : ℝ := ‖s‖^2
  let v : ℝ := ‖t‖^2
  have hformula :
      stretch (fun w => w^2) (fun _ => t) id s =
        (1+u)^2 * (u^2+(4*u+1)*v) / (u^2+u+v)^2 := by
    simp only [stretch,hp,deriv_const,deriv_id,id_eq,mul_zero,zero_sub,hminor,norm_neg,
      norm_pow,mul_one,sub_zero,norm_mul,Complex.norm_two,u,v]
    congr 1 <;> ring
  have hvpos : 0 < v := pow_pos (norm_pos_iff.mpr ht0) _
  have hvle : v ≤ 1 := by
    dsimp [v]
    nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht)]
  have hdiff : 0 ≤ (1+u)^2 * (u^2+(4*u+1)*v) - (u^2+u+v)^2 := by
    rw [show (1+u)^2 * (u^2+(4*u+1)*v) - (u^2+u+v)^2 =
      v*(4*u^3+7*u^2+4*u+(1-v)) by ring]
    have hu : 0 ≤ u := sq_nonneg _
    exact mul_nonneg hvpos.le (add_nonneg (by positivity) (sub_nonneg.mpr hvle))
  rw [hformula]
  have hden : 0 < (u^2+u+v)^2 := by positivity
  refine le_trans (by norm_num : (1/9 : ℝ) ≤ 1) ((le_div_iff₀ hden).2 ?_)
  simpa only [one_mul] using sub_nonneg.mp hdiff
