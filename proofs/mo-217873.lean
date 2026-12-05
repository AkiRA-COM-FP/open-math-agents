import OMAStatements.S_mo_217873

open Set

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y _ I r hr _ hseparates hfinite
  let F : X → I → Y := fun x i => r i x
  have hcont : Continuous F := continuous_pi hr
  have hinj : Function.Injective F := by
    intro x z h
    exact hseparates x z (congrFun h)
  have hsurj : Function.Surjective F := by
    intro v
    let C : I → Set X := fun i => {x | r i x = v i}
    have hC (i : I) : IsClosed (C i) := isClosed_eq (hr i) continuous_const
    obtain ⟨x,hx⟩ := isCompact_univ.inter_iInter_nonempty C hC (by
      intro s
      obtain ⟨x,hs⟩ := hfinite s v
      exact ⟨x,mem_univ x,mem_iInter₂.2 hs⟩)
    exact ⟨x,funext (fun i => mem_iInter.1 hx.2 i)⟩
  let e : X ≃ (I → Y) := Equiv.ofBijective F ⟨hinj,hsurj⟩
  exact ⟨(show Continuous e from hcont).homeoOfEquivCompactToT2⟩
