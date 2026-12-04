import OMAStatements.S_mo_235777

/-!
The coefficient expansion of the Bernoulli polynomial can be evaluated
by grouping its monomials according to their exponents modulo the
order of the root of unity.

Source: https://mathoverflow.net/questions/235777
-/

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  have periodic (j : ℕ) : z ^ j = z ^ (j % m) := by
    calc
      z ^ j = z ^ (j % m + m * (j / m)) :=
        congrArg (fun t : ℕ => z ^ t) (Nat.mod_add_div j m).symm
      _ = z ^ (j % m) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  let c (j : ℕ) : ℂ := ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ)
  calc
    (Polynomial.bernoulli n).eval₂ (Rat.castHom ℂ) z
        = ∑ j ∈ Finset.range (n + 1), c j * z ^ (j % m) := by
      rw [Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.eval₂_monomial, periodic]
      simp [c]
    _ = ∑ r ∈ Finset.range m,
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r),
          c j * z ^ (j % m) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm)) _
    _ = ∑ r ∈ Finset.range m,
        (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % m = r), c j) * z ^ r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
