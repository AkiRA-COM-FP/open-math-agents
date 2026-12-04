import OMAStatements.S_mo_244369

open Filter Finset
open scoped Topology
open OMA.S_mo_244369

private theorem fullBinaryCode_support_single {n : ℕ} (i : Fin n) :
    support (Pi.single i (1 : ZMod 2)) = {i} := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp [support]
  · simp [support, h]

private theorem fullBinaryCode_minimum {n : ℕ} (hn : 0 < n) :
    minimum (⊤ : Code (ZMod 2) n) 1 := by
  classical
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨Pi.single i 1, Submodule.mem_top, ?_, ?_⟩, ?_⟩
  · intro he
    have h := congrFun he i
    simp at h
  · simp [weight, fullBinaryCode_support_single]
  · intro w _ hw
    rw [weight, Finset.one_le_card]
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    apply hw
    funext j
    have hj : j ∉ support w := he ▸ Finset.notMem_empty j
    simpa [support] using hj

private theorem fullBinaryCode_multiplicity (n : ℕ) :
    OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) n) 1 ≤ n := by
  classical
  let e : Fin n → Word (ZMod 2) n := fun i => Pi.single i 1
  have he : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h := congrFun hij i
    simp [e, hne] at h
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hle : {w : Word (ZMod 2) n | w ∈ (⊤ : Code (ZMod 2) n) ∧ weight w = 1}
      ⊆ Set.range e := by
    intro w hw
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw.2
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      have hmem : i ∈ support w := by simp [hi]
      have hw0 : w i ≠ 0 := by simpa [support] using hmem
      have hw1 : w i = 1 := (h01 _).resolve_left hw0
      simp [e, hw1]
    · have hmem : j ∉ support w := by simp [hi, hj]
      have hw0 : w j = 0 := by simpa [support] using hmem
      simp [e, hj, hw0]
  calc
    OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) n) 1 ≤ (Set.range e).ncard :=
      Set.ncard_le_ncard hle
    _ = n := by rw [Set.ncard_range_of_injective he]; simp

private theorem fullBinaryCode_symmetries (n : ℕ) :
    symmetries (⊤ : Code (ZMod 2) n) = n.factorial := by
  classical
  have h : {σ : Equiv.Perm (Fin n) |
      ∀ w : Word (ZMod 2) n, w ∈ (⊤ : Code (ZMod 2) n) ↔
        w ∘ σ ∈ (⊤ : Code (ZMod 2) n)} = Set.univ := by
    ext σ
    simp
  rw [symmetries, h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem fullBinaryCode_eventual (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ β) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 1 hβ).bound
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh
  filter_upwards [hlim, eventually_ge_atTop (1 : ℕ)] with n h hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hpow : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn0.le _
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hk : Real.log (n : ℝ) ≤ Real.log 2 * (n : ℝ) ^ β := by
    simpa [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hpow] using h
  apply (Real.log_le_log_iff hn0 (Real.rpow_pos_of_pos (by norm_num) _)).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact hk

/-- All binary words have rate one and allow every coordinate permutation. -/
theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα _
  classical
  refine ⟨ZMod 2, inferInstance, inferInstance, id,
    fun _ => ⊤, fun _ => 1, ?_⟩
  refine ⟨tendsto_id, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  filter_upwards [fullBinaryCode_eventual β hβ, eventually_ge_atTop (1 : ℕ)] with n hExp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by simp, fullBinaryCode_minimum (lt_of_lt_of_le Nat.zero_lt_one hn),
    ?_, ?_, ?_⟩
  · simpa using Real.one_le_rpow hn1 (hβ.trans hβα).le
  · simpa using (show (OMA.S_mo_244369.multiplicity (⊤ : Code (ZMod 2) n) 1 : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ β) from
      (by exact_mod_cast fullBinaryCode_multiplicity n : _ ≤ (n : ℝ)).trans hExp)
  · rw [fullBinaryCode_symmetries, one_mul]
    exact_mod_cast Nat.factorial_le (Nat.sub_le n _)
