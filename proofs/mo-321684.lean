import OMAStatements.S_mo_321684

open OMA.S_mo_321684

private def shear (z : ℂ) : V ≃ₗ[ℂ] V where
  toFun v := (v.1 + z * v.2, v.2)
  invFun v := (v.1 - z * v.2, v.2)
  left_inv v := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv v := Prod.ext (sub_add_cancel _ _) rfl
  map_add' v w := by
    apply Prod.ext
    · change (v.1+w.1)+z*(v.2+w.2)=(v.1+z*v.2)+(w.1+z*w.2)
      ring
    · rfl
  map_smul' c v := by
    apply Prod.ext
    · change c*v.1+z*(c*v.2)=c*(v.1+z*v.2)
      ring
    · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro h
  let T : U → V ≃ₗ[ℂ] V := fun x => shear x.val⁻¹
  have hx : Continuous (fun p : U × V => (p.1.val : ℂ)⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ fun p => p.1.property
  have hv : Continuous (fun p : U × V => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hu : Continuous (fun p : U × V => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hT : Continuous (fun p : U × V => T p.1 p.2) :=
    (hu.add (hx.mul hv)).prodMk hv
  have hTs : Continuous (fun p : U × V => (T p.1).symm p.2) :=
    (hu.sub (hx.mul hv)).prodMk hv
  have hsub (x : U) (z : ℂ) : T x (z,0) = (z,0) := by
    change (z + x.val⁻¹ * 0, (0 : ℂ)) = (z,0)
    simp
  have hquo (x : U) (v : V) : (T x v).2 = v.2 := rfl
  obtain ⟨a,b,ha,hb,hsec,hcompat⟩ := h T hT hTs hsub hquo
  let c : ℂ → ℂ := fun x => (b x 1).1 - (a x 1).1
  have hc : Continuous c := by
    have hi : Continuous (fun x : ℂ => (x,(1 : ℂ))) :=
      continuous_id.prodMk continuous_const
    exact (continuous_fst.comp (hb.comp hi)).sub (continuous_fst.comp (ha.comp hi))
  have he (x : ℂ) (hx0 : x ≠ 0) : x * c x = 1 := by
    have ht := congrArg Prod.fst (hcompat ⟨x,hx0⟩ 1)
    change (a x 1).1 + x⁻¹ * (a x 1).2 = (b x 1).1 at ht
    rw [(hsec x 1).1,mul_one] at ht
    have hcx : c x = x⁻¹ := by
      change (b x 1).1 - (a x 1).1 = x⁻¹
      rw [← ht, add_sub_cancel_left]
    rw [hcx,mul_inv_cancel₀ hx0]
  have hclosed : IsClosed {x : ℂ | x * c x = 1} :=
    isClosed_eq (continuous_id.mul hc) continuous_const
  have hclosure : closure ({(0 : ℂ)}ᶜ : Set ℂ) ⊆ {x : ℂ | x * c x = 1} :=
    closure_minimal (fun x hx0 => he x (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hx0)) hclosed
  have hzero := hclosure (by rw [(dense_compl_singleton (0 : ℂ)).closure_eq]; exact Set.mem_univ _ :
    (0 : ℂ) ∈ closure ({(0 : ℂ)}ᶜ : Set ℂ))
  change (0 : ℂ) * c 0 = 1 at hzero
  exact zero_ne_one (by simpa only [zero_mul] using hzero)
