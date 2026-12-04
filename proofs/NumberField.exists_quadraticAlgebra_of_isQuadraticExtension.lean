import FormalConjectures.Wikipedia.WallSunSun

/-! Squarefree quadratic fields supply injectivity of the comparison map. -/

theorem OMA.solution : type_of% @NumberField.exists_quadraticAlgebra_of_isQuadraticExtension := by
  intro K _ _ _
  have hfr : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  obtain ⟨α, hlin⟩ := exists_linearIndependent_pair_of_one_lt_finrank (by omega : 1 < Module.finrank ℚ K) (one_ne_zero : (1 : K) ≠ 0)
  have hα : α ∉ (algebraMap ℚ K).range := fun ⟨q, hq⟩ => by
    have := LinearIndependent.pair_iff.mp hlin q (-1) (by simp [Algebra.smul_def, hq]); norm_num at this
  let B := Module.Basis.mk hlin (hlin.span_eq_top_of_card_eq_finrank (by simp [hfr])).ge
  let c0 := -(B.repr (α ^ 2) 0); let c1 := -(B.repr (α ^ 2) 1)
  have hrel : α ^ 2 + algebraMap ℚ K c1 * α + algebraMap ℚ K c0 = 0 := by
    have hs := B.sum_repr (α ^ 2)
    rw [Fin.sum_univ_two] at hs
    simp only [B, Module.Basis.mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hs
    dsimp [c0, c1]; rw [map_neg, map_neg]; linear_combination -hs
  set r : ℚ := c1 ^ 2 - 4 * c0
  set N : ℤ := r.num * r.den
  set δ : K := (r.den : K) * (2 * α + algebraMap ℚ K c1)
  have hden : (r.den : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hδsq : δ ^ 2 = (N : K) := by
    have hβ : (2 * α + algebraMap ℚ K c1) ^ 2 = (r : K) := by
      push_cast [r]
      linear_combination (norm := ring!) 4 * hrel
    dsimp only [δ]
    rw [mul_pow, hβ, Rat.cast_def]
    push_cast [N]; field_simp
  have hδ : δ ∉ (algebraMap ℚ K).range := fun ⟨q, hq⟩ => hα ⟨(q / r.den - c1) / 2, by
    rw [map_div₀, map_sub, map_div₀, hq, map_natCast, map_ofNat]; dsimp [δ]; field_simp; ring⟩
  have hN0 : N ≠ 0 := fun h0 => hδ ⟨0, by
    rw [map_zero]; exact (sq_eq_zero_iff.mp (by simpa only [h0, Int.cast_zero] using hδsq)).symm⟩
  obtain ⟨m, s, hms, hsqf⟩ := Nat.sq_mul_squarefree N.natAbs
  have hs0 : s ≠ 0 := fun h => hN0 (Int.natAbs_eq_zero.mp (by simpa [h] using hms.symm))
  have hsK : (s : K) ≠ 0 := by exact_mod_cast hs0
  set d : ℤ := N.sign * m
  have hdsq : Squarefree d := by
    simpa [← Int.squarefree_natAbs, d, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hN0] using hsqf
  set γ : K := δ / s
  have hγsq : γ * γ = (d : K) := by
    have hNd : N = (s : ℤ) ^ 2 * d := by
      dsimp only [d]
      conv_lhs => rw [← Int.sign_mul_natAbs N, ← hms]
      push_cast; ring
    dsimp only [γ]
    rw [← pow_two, div_pow, hδsq, hNd]
    push_cast; field_simp
  have hγ : γ ∉ (algebraMap ℚ K).range := fun ⟨q, hq⟩ => hδ ⟨q * s, by
    rw [map_mul, hq, map_natCast]; dsimp only [γ]; field_simp⟩
  have hd1 : d ≠ 1 := by
    intro h1
    rcases mul_self_eq_one_iff.mp (by simpa [h1] using hγsq) with e | e
    · exact hγ ⟨1, by simpa using e.symm⟩
    · exact hγ ⟨-1, by simpa using e.symm⟩
  let : Fact (Squarefree d) := ⟨hdsq⟩
  let : Fact (d ≠ 1) := ⟨hd1⟩
  let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨γ, by simpa [Algebra.smul_def] using hγsq⟩
  exact ⟨d, hd1, hdsq, ⟨(AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by rw [QuadraticAlgebra.finrank_eq_two, hfr])).mp f.injective⟩).symm.toRingEquiv⟩⟩
