import OMAStatements.S_mo_278445

open Polynomial Filter
open scoped Topology

private theorem translate_ne {K : Type} [Field K] [CharZero K]
    (f : K[X]) (hf : 0 < f.natDegree) (a : K) (ha : a ≠ 0) :
    f.comp (X + C a) ≠ f := by
  classical
  intro he
  have heval (x : K) : f.eval (x+a) = f.eval x := by
    have h := congrArg (Polynomial.eval x) he
    simpa [eval_comp] using h
  let p := f - C (f.eval 0)
  have hp : p ≠ 0 := by
    intro hz
    have hh := sub_eq_zero.mp hz
    have hd := congrArg natDegree hh
    simp at hd
    omega
  have hroot (n : ℕ) : f.eval ((n : K)*a) = f.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, heval, ih]
  have ho : Function.Injective (fun n : ℕ => (n : K)*a) := by
    intro n m h
    exact Nat.cast_injective (mul_right_cancel₀ ha h)
  have hi : (Set.range (fun n : ℕ => (n : K)*a)).Infinite := Set.infinite_range_of_injective ho
  have hs : Set.range (fun n : ℕ => (n : K)*a) ⊆ ↑p.roots.toFinset := by
    rintro _ ⟨n, rfl⟩
    exact Multiset.mem_toFinset.mpr <| (mem_roots hp).mpr <| by simp [p, hroot]
  exact hi (p.roots.toFinset.finite_toSet.subset hs)

private theorem coeff_continuous (p : ℂ[X]) (i : ℕ) :
    Continuous (fun a : ℂ => (p.comp (X + C a)).coeff i) := by
  classical
  simp only [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff,
    coeff_C_mul, coeff_X_add_C_pow]
  fun_prop

private theorem root_translate {K L : Type} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hf : f ≠ 0) (a : K) (r : L) :
    r ∈ f.rootSet L ↔ r - algebraMap K L a ∈ (f.comp (X+C a)).rootSet L := by
  have hg := (comp_X_add_C_ne_zero_iff (p := f) (t := a)).2 hf
  rw [mem_rootSet_of_ne hf, mem_rootSet_of_ne hg]
  simp [Polynomial.aeval_def, Polynomial.eval₂_comp, sub_add_cancel]

private theorem translate_field {K : Type} [Field K]
    (f : K[X]) (hf : f ≠ 0) (a : K) :
    let g := f.comp (X+C a)
    ∃ e : f.SplittingField ≃ₐ[K] g.SplittingField, ∀ r : f.SplittingField,
      r ∈ f.rootSet f.SplittingField ↔
        e r - algebraMap K g.SplittingField a ∈ g.rootSet g.SplittingField := by
  let L := f.SplittingField
  let g := f.comp (X+C a)
  change ∃ e : L ≃ₐ[K] g.SplittingField, ∀ r : L, _
  have : IsSplittingField K L g := by
    constructor
    · change ((f.comp (X + C a)).map (algebraMap K L)).Splits
      rw [Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
      exact (IsSplittingField.splits L f).comp_X_add_C _
    · apply top_unique
      rw [← IsSplittingField.adjoin_rootSet L f]
      apply Algebra.adjoin_le
      intro r hr
      have ht : r - algebraMap K L a ∈ g.rootSet L := (root_translate f hf a r).mp hr
      have hs : r - algebraMap K L a ∈ Algebra.adjoin K (g.rootSet L) := Algebra.subset_adjoin ht
      have ha := Subalgebra.algebraMap_mem (Algebra.adjoin K (g.rootSet L)) a
      simpa using (Algebra.adjoin K (g.rootSet L)).add_mem hs ha
  let e := IsSplittingField.algEquiv L g
  refine ⟨e, fun r => ?_⟩
  have map_root :
      r ∈ f.rootSet L ↔ e r ∈ f.rootSet g.SplittingField := by
    simp only [mem_rootSet_of_ne hf]
    rw [Polynomial.aeval_algHom_apply e r f, ← map_zero e]
    exact e.injective.eq_iff.symm
  exact map_root.trans (root_translate f hf a (e r))

theorem OMA.solution : type_of% @OMA.S_mo_278445.main := by
  constructor
  · intro K _ _ embedding f hf ε hε
    let p := f.map embedding
    let coeffAt := fun i (z : ℂ) => (p.comp (X+C z)).coeff i
    have zero_coeff (i : ℕ) : coeffAt i 0 = embedding (f.coeff i) := by
      simp [coeffAt, p]
    have small (i : ℕ) : ∀ᶠ z : ℂ in 𝓝 0,
        ‖coeffAt i z - embedding (f.coeff i)‖ < ε := by
      have hcont : ContinuousAt (coeffAt i) (0 : ℂ) := (coeff_continuous p i).continuousAt
      simpa only [dist_eq_norm, zero_coeff] using hcont.eventually (Metric.ball_mem_nhds _ hε)
    let s := Finset.range (f.natDegree+1)
    have allSmall : ∀ᶠ z : ℂ in 𝓝 0, ∀ i ∈ s,
        ‖coeffAt i z - embedding (f.coeff i)‖ < ε :=
      ((Finset.eventually_all s).2 (fun i _ => small i))
    obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff.mp allSmall
    obtain ⟨a, alo, ahi⟩ := exists_rat_btwn hδ
    have ha : a ≠ 0 := by
      intro h
      simp [h] at alo
    let g := f.comp (X+C (a : K))
    have gdeg : g.natDegree = f.natDegree := by
      simp [g, natDegree_comp]
    refine ⟨a, ha, translate_ne f hf _ (by exact_mod_cast ha), gdeg, ?_, ?_, ?_⟩
    · simp [leadingCoeff_comp (by simp : (X + C (a : K)).natDegree ≠ 0)]
    · intro i
      by_cases hi : i ≤ f.natDegree
      · have hdist : dist (a : ℂ) 0 < δ := by
          simpa [dist_eq_norm, Complex.norm_ratCast, abs_of_pos alo] using ahi
        have hbound := ball hdist i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        have mapg : embedding (g.coeff i) = coeffAt i (a : ℂ) := by
          change embedding ((f.comp (X+C (a : K))).coeff i) = _
          rw [← coeff_map, map_comp]
          simp [coeffAt, p]
        change ‖embedding (g.coeff i) - embedding (f.coeff i)‖ < ε
        rwa [mapg]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]
        simpa using hε
    · exact translate_field f (fun h => by simp [h] at hf) _
  · intro f g h
    obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ g.coeff i := by
      by_contra! he
      exact h (Polynomial.ext he)
    exact ⟨i, Int.one_le_abs (sub_ne_zero.mpr hi)⟩
