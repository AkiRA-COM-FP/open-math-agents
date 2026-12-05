import OMAStatements.S_mo_439620

open Matrix Finset
open scoped Matrix.Norms.Frobenius Matrix
open OMA.S_mo_439620

namespace OMA.S_mo_439620
namespace Proof

private theorem sym_transpose {n : ℕ} (A : Mat n) : (symmetricPart A)ᵀ = symmetricPart A := by
  simp [symmetricPart, add_comm]

private theorem sym_fixed {n : ℕ} {A : Mat n} (hA : Aᵀ = A) :
    symmetricPart A = A := by
  rw [symmetricPart, hA, ← two_smul ℝ A, smul_smul]
  norm_num

private theorem sym_add {n : ℕ} (A B : Mat n) :
    symmetricPart (A + B) = symmetricPart A + symmetricPart B := by
  simp only [symmetricPart, transpose_add, smul_add]
  abel

private theorem sym_sub {n : ℕ} (A B : Mat n) :
    symmetricPart (A - B) = symmetricPart A - symmetricPart B := by
  simp only [symmetricPart, transpose_sub, smul_add, smul_sub]
  abel

private theorem sym_contraction {n : ℕ} (A : Mat n) : ‖symmetricPart A‖ ≤ ‖A‖ := by
  rw [symmetricPart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have h : ‖A + Aᵀ‖ ≤ ‖A‖ + ‖A‖ := by
    simpa only [Matrix.frobenius_norm_transpose] using norm_add_le A Aᵀ
  linarith

private theorem lift_sym {n : ℕ} (Q R : Mat n) :
    lifted Q R = symmetricPart (Q * R) := by
  unfold lifted stack exchange symmetricPart
  have ht : (fromRows Qᵀ R)ᵀ = fromCols Q Rᵀ := by
    ext i j
    cases j <;> rfl
  rw [fromBlocks_mul_fromRows, ht]
  simp [fromCols_mul_fromRows, transpose_mul]

private theorem lifted_results (n : ℕ) (Q R : Mat n) :
    lifted Q R = symmetricPart (Q*R) ∧ (lifted Q R)ᵀ = lifted Q R ∧
      ((Q*R)ᵀ = Q*R → lifted Q R = Q*R) := by
  rw [lift_sym]
  exact ⟨rfl, sym_transpose _, sym_fixed⟩

private theorem step_transpose {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    (rankStep c v)ᵀ = rankStep c v := by
  simp [rankStep, transpose_vecMulVec]

private theorem sym_step (n : ℕ) (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    ‖symmetricPart B-(symmetricPart A+rankStep c v)‖ ≤ ‖B-(A+rankStep c v)‖ := by
  have he : symmetricPart B - (symmetricPart A + rankStep c v) =
      symmetricPart (B - (A + rankStep c v)) := by
    rw [sym_sub, sym_add, sym_fixed (step_transpose c v)]
  rw [he]
  exact sym_contraction _

private theorem sym_bilinear (n : ℕ) (E : Mat n) (κ : ℝ)
    (h : ∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤ κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y))
    (x y : Fin n → ℝ) :
    |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have he : x ⬝ᵥ (symmetricPart E *ᵥ y) =
      (1/2 : ℝ) * (x ⬝ᵥ (E *ᵥ y) + y ⬝ᵥ (E *ᵥ x)) := by
    rw [symmetricPart, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, smul_eq_mul]
  have hxy := h x y
  have hyx := h y x
  rw [mul_right_comm κ] at hyx
  rw [he, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have htri := abs_add_le (x ⬝ᵥ (E *ᵥ y)) (y ⬝ᵥ (E *ᵥ x))
  linarith

private theorem accumulated (n : ℕ) (A Q R : ℕ → Mat n) (v : ℕ → Fin n → ℝ) (c δ : ℕ → ℝ)
    (hA : ∀ i, A (i+1) = A i + rankStep (c i) (v i))
    (hR : ∀ i, ‖Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))‖ ≤ δ i) (t : ℕ) :
    ‖lifted (Q t) (R t)-A t‖ ≤ ‖lifted (Q 0) (R 0)-A 0‖ + ∑ i ∈ range t, δ i := by
  let D (i : ℕ) := lifted (Q i) (R i) - A i
  change ‖D t‖ ≤ ‖D 0‖ + ∑ i ∈ range t, δ i
  have hd (i : ℕ) : ‖D (i+1) - D i‖ ≤ δ i := by
    have hdiff : D (i+1) - D i =
        symmetricPart (Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))) := by
      dsimp [D]
      rw [lift_sym, lift_sym, hA i, sym_sub, sym_add, sym_fixed (step_transpose (c i) (v i))]
      abel
    rw [hdiff]
    exact (sym_contraction _).trans (hR i)
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ]
      have ht : D (t+1) = (D (t+1) - D t) + D t := by abel
      calc
        ‖D (t+1)‖ = ‖(D (t+1) - D t) + D t‖ := congrArg norm ht
        _ ≤ ‖D (t+1) - D t‖ + ‖D t‖ := norm_add_le _ _
        _ ≤ _ := by linarith [hd t]

private theorem inner_comm {n : ℕ} (A B : Mat n) : innerF A B = innerF B A := by
  simp only [innerF, mul_comm]

private theorem inner_add_right {n : ℕ} (A B C : Mat n) :
    innerF A (B + C) = innerF A B + innerF A C := by
  simp only [innerF, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem inner_sub_right {n : ℕ} (A B C : Mat n) :
    innerF A (B - C) = innerF A B - innerF A C := by
  simp only [innerF, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem inner_smul_right {n : ℕ} (A B : Mat n) (c : ℝ) :
    innerF A (c • B) = c * innerF A B := by
  simp only [innerF, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem inner_outer {n : ℕ} (A : Mat n) (u v : Fin n → ℝ) :
    innerF A (vecMulVec u v) = u ⬝ᵥ (A *ᵥ v) := by
  simp only [innerF, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem repair_transpose {n : ℕ} (x r : Fin n → ℝ) :
    (repair x r)ᵀ = repair x r := by
  simp [repair, transpose_vecMulVec, add_comm]

private theorem repair_mul {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    repair x r *ᵥ x = r := by
  ext i
  simp only [repair, sub_mulVec, smul_mulVec, add_mulVec, vecMulVec_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul]
  rw [dotProduct_comm r x]
  field_simp
  ring

private theorem inner_repair {n : ℕ} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0)
    (A : Mat n) (ha : Aᵀ = A) (hax : A *ᵥ x = r) :
    innerF A (repair x r) = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  have hxr : x ⬝ᵥ (A *ᵥ r) = r ⬝ᵥ r := by
    nth_rw 1 [← ha]
    rw [dotProduct_transpose_mulVec, hax]
  simp only [repair, inner_sub_right, inner_smul_right, inner_add_right, inner_outer, hax, hxr]
  field_simp
  ring

private theorem residual (n : ℕ) (Q R : Mat n) (x y : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    let S := lifted Q R
    let r := y-S *ᵥ x
    let H := repair x r
    (S+H)ᵀ = S+H ∧ (S+H) *ᵥ x = y ∧
      innerF H H = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  dsimp only
  let S := lifted Q R
  let r := y - S *ᵥ x
  have hs : Sᵀ = S := (lifted_results n Q R).2.1
  have hH := repair_transpose x r
  have hr := repair_mul x r hx
  change (S + repair x r)ᵀ = S + repair x r ∧ (S + repair x r) *ᵥ x = y ∧ _
  refine ⟨by rw [transpose_add, hs, hH], ?_, inner_repair x r hx _ hH hr⟩
  rw [add_mulVec, hr]
  dsimp [r]
  abel

private theorem minimal (n : ℕ) (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0)
    (A : Mat n) (ha : Aᵀ = A) (hax : A *ᵥ x = r) :
    innerF (repair x r) (repair x r) ≤ innerF A A := by
  let H := repair x r
  have hH : Hᵀ = H := repair_transpose x r
  have hHx : H *ᵥ x = r := repair_mul x r hx
  have hcross : innerF A H = innerF H H :=
    (inner_repair x r hx A ha hax).trans (inner_repair x r hx H hH hHx).symm
  have hn : 0 ≤ innerF (A - H) (A - H) := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_self_nonneg ((A - H) i j)
  rw [inner_sub_right, inner_comm (A-H) A, inner_comm (A-H) H,
    inner_sub_right, inner_sub_right, inner_comm H A, hcross] at hn
  simpa only [sub_self, sub_zero, sub_nonneg] using hn

end Proof
end OMA.S_mo_439620

theorem OMA.solution : type_of% @OMA.S_mo_439620.main :=
  ⟨OMA.S_mo_439620.Proof.lifted_results, OMA.S_mo_439620.Proof.sym_step,
    OMA.S_mo_439620.Proof.sym_bilinear, OMA.S_mo_439620.Proof.accumulated,
    OMA.S_mo_439620.Proof.residual, OMA.S_mo_439620.Proof.minimal⟩
