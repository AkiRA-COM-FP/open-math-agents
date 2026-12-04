import OMAStatements.S_arxiv_1909_00689
import Mathlib

open Filter Set
open OMA.S_arxiv_1909_00689

/-- Finite rank and continuity force each commuting projector into the
zero-trace subspace, since that subspace is dense before projection.
The resulting ranges cannot approximate vectors of nonzero trace in the graph norm. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, nV, sV, nB, sB, D, h⟩
  let _ := nV
  let _ := sV
  let _ := nB
  let _ := sB
  rcases h with ⟨X, Y, Z, p, q, r, hfin, happrox, hproj, hrange, _, _, _, _, _, _, hcomm⟩
  have hzero (n : ℕ) (v : D.domain) (hv : v ∈ X n) : D.trace v = 0 := by
    let K := X n ⊓ LinearMap.ker D.trace
    let j : K →ₗ[ℂ] V := D.domain.subtype.comp K.subtype
    let _ : Module.Finite ℂ (X n) := hfin n
    let _ : Module.Finite ℂ K :=
      Module.Finite.of_injective (Submodule.inclusion (show K ≤ X n from inf_le_left))
        (Submodule.inclusion_injective _)
    have hclosed : IsClosed ((j.range : Submodule ℂ V) : Set V) :=
      Submodule.closed_of_finiteDimensional j.range
    have hpre : IsClosed ((p n) ⁻¹' (j.range : Set V)) := hclosed.preimage (p n).continuous
    have hsub : ((↑) '' (LinearMap.ker D.trace : Set D.domain) : Set V) ⊆
        (p n) ⁻¹' (j.range : Set V) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v', hv', _, htrace⟩ := hcomm n u
      have hxv : (v' : V) ∈ LinearMap.range (p n).toLinearMap := ⟨u, hv'.symm⟩
      rw [hrange n] at hxv
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hxv
      have hh : w = v' := Subtype.ext hwe
      have hv'X : v' ∈ X n := hh ▸ hw
      have hv'0 : v' ∈ LinearMap.ker D.trace := by
        rw [LinearMap.mem_ker, htrace, LinearMap.mem_ker.mp hu, map_zero]
      exact ⟨⟨v', hv'X, hv'0⟩, hv'⟩
    have hfull : ∀ x : V, p n x ∈ j.range := by
      have hcl := closure_minimal hsub hpre
      rw [D.denseZeroTrace.closure_eq] at hcl
      exact fun x => hcl (Set.mem_univ x)
    have hvR : (v : V) ∈ LinearMap.range (p n).toLinearMap := by
      rw [hrange n]
      exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := hvR
    change p n w = (v : V) at hw
    have hfix : p n v = (v : V) := by
      rw [← hw]
      exact (hproj n).1 w
    obtain ⟨k, hk⟩ := hfull v
    have hkv : (k : D.domain) = v := Subtype.ext (hk.trans hfix)
    have hk0 : (k : D.domain) ∈ LinearMap.ker D.trace := k.property.2
    exact LinearMap.mem_ker.mp (hkv ▸ hk0)
  have hu : ∃ u : D.domain, D.trace u ≠ 0 := by
    by_contra! he
    exact D.nonzeroTrace (LinearMap.ext (fun u => he u))
  obtain ⟨u, hu⟩ := hu
  obtain ⟨n, v, hv, hbound⟩ := (happrox u ‖D.trace u‖ (norm_pos_iff.mpr hu)).exists
  rw [hzero n v hv, sub_zero] at hbound
  nlinarith [sq_nonneg ‖(u : V) - (v : V)‖, sq_nonneg ‖D.curl u - D.curl v‖]
