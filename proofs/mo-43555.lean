import OMAStatements.S_mo_43555

/-!
# Optimal feasible box size for one update of the output histogram

Source: https://mathoverflow.net/questions/43555
The finite feasible set is nonempty by hypothesis. Maximizing the displayed empirical divergence
on this set gives exactly the one-step optimality required in the statement.
-/

open OMA.S_mo_43555

theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  classical
  intro n p history actual maxSize pastCost T B _ _ _ _ hfeas
  let valid := (Finset.univ : Finset (Fin n)).filter fun b =>
    feasible actual b maxSize pastCost T B
  obtain ⟨b, hb⟩ := hfeas
  have hvalid : valid.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  obtain ⟨m, hm, hmax⟩ := valid.exists_max_image (relativeEntropyAfter p history) hvalid
  exact ⟨m, (Finset.mem_filter.mp hm).2, fun c hc =>
    hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)⟩
