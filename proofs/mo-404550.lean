import OMAStatements.S_mo_404550
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Topology NNReal

namespace GaussianCompression

open OMA.S_mo_404550

private def sign {n : ℕ} (i j : Fin n) : ℝ := if j = i then -1 else 1

private def negReal : ℝ ≃ᵐ ℝ where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private def signEquiv {n : ℕ} (i j : Fin n) : ℝ ≃ᵐ ℝ :=
  if j = i then negReal else MeasurableEquiv.refl ℝ

private def reflectColumn {m n : ℕ} (i : Fin n) : Sample m n ≃ᵐ Sample m n :=
  MeasurableEquiv.piCongrRight (fun _ : Fin m ↦
    MeasurableEquiv.piCongrRight (signEquiv i))

private theorem measurePreserving_reflectColumn {m n : ℕ} (i : Fin n) :
    MeasurePreserving (reflectColumn (m := m) i) (matrixGaussian m n) (matrixGaussian m n) := by
  let μ := gaussianReal 0 1
  refine measurePreserving_pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μ))
    (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μ)) (f := fun _ x j ↦ signEquiv i j (x j))
    (fun _ ↦ measurePreserving_pi (fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ μ)
      (f := fun j x ↦ signEquiv i j x) (fun j ↦ ?_))
  by_cases hj : j = i
  · simp only [signEquiv, if_pos hj]
    refine ⟨measurable_neg, ?_⟩
    change (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  · simp only [signEquiv, if_neg hj]
    change MeasurePreserving id μ μ
    exact MeasurePreserving.id _

private theorem reflectColumn_eq_mul {m n : ℕ} (i : Fin n) (X : Sample m n) :
    reflectColumn i X = Matrix.of X * diagonal (sign i) := by
  funext k j
  change signEquiv i j (X k j) = _
  rw [mul_diagonal]
  by_cases hj : j = i <;> simp [signEquiv, sign, hj, negReal]

private theorem sign_conj_diagonal {n : ℕ} (i : Fin n) (a : Fin n → ℝ) :
    diagonal (sign i) * diagonal a * diagonal (sign i) = diagonal a := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr
  funext j
  by_cases hj : j = i <;> simp [sign, hj]

private theorem estimate_reflectColumn {m n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (X : Sample m n) :
    estimate (diagonal a) (reflectColumn i X) =
      diagonal (sign i) * estimate (diagonal a) X * diagonal (sign i) := by
  let D := diagonal (sign i)
  let Y := Matrix.of X
  have hGram : ((Y * D) * diagonal a) * (Y * D)ᵀ = (Y * diagonal a) * Yᵀ := by
    rw [transpose_mul, show Dᵀ = D from diagonal_transpose _,
      Matrix.mul_assoc Y D, Matrix.mul_assoc Y (D * diagonal a),
      ← Matrix.mul_assoc (D * diagonal a) D,
      show D * diagonal a * D = diagonal a from sign_conj_diagonal i a,
      ← Matrix.mul_assoc Y (diagonal a)]
  rw [reflectColumn_eq_mul]
  change (Y * D)ᵀ * (((Y * D) * diagonal a) * (Y * D)ᵀ)⁻¹ * (Y * D) =
    D * (Yᵀ * (Y * diagonal a * Yᵀ)⁻¹ * Y) * D
  rw [hGram, transpose_mul, show Dᵀ = D from diagonal_transpose _]
  simp only [Matrix.mul_assoc]

/-- Changing the sign of one column preserves its centered Gaussian law
and negates the corresponding off-diagonal entry of the inverse compression. -/
theorem meanEntry_offDiagonal {n : ℕ} (m : ℕ) (a : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : meanEntry m a i j = 0 := by
  unfold meanEntry
  have hcomp := (measurePreserving_reflectColumn (m := m) i).integral_comp'
    (fun X ↦ estimate (diagonal a) X i j)
  have hneg (X : Sample m n) :
      estimate (diagonal a) (reflectColumn i X) i j = -(estimate (diagonal a) X i j) := by
    rw [estimate_reflectColumn, mul_diagonal, diagonal_mul]
    simp [sign, hij.symm]
  simp only [hneg, integral_neg] at hcomp
  linarith

private theorem projection_idempotent {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    let G := Y * Yᵀ
    let P := Yᵀ * G⁻¹ * Y
    P * P = P := by
  dsimp only
  let G := Y * Yᵀ
  rcases G.nonsing_inv_cancel_or_zero with ⟨hG, _⟩ | hG
  · calc
      (Yᵀ * G⁻¹ * Y) * (Yᵀ * G⁻¹ * Y) = (Yᵀ * (G⁻¹ * G) * G⁻¹ * Y) := by
        simp only [G, Matrix.mul_assoc]
      _ = Yᵀ * G⁻¹ * Y := by rw [hG, Matrix.mul_one]
  · simp [G] at hG
    simp [hG]

private theorem projection_psd_bounds {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    let P := Yᵀ * (Y * Yᵀ)⁻¹ * Y
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  let G := Y * Yᵀ
  let P := Yᵀ * G⁻¹ * Y
  change P.PosSemidef ∧ (1 - P).PosSemidef
  have hG : Gᵀ = G := by simp [G, transpose_mul]
  have hP : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, hG, Matrix.mul_assoc]
  have hPP : P * P = P := projection_idempotent Y
  have hQP : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  constructor
  · have hp := posSemidef_conjTranspose_mul_self P
    rw [conjTranspose_eq_transpose_of_trivial, hP, hPP] at hp
    exact hp
  · have hq := posSemidef_conjTranspose_mul_self (1 - P)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, hP, hQP] at hq
    exact hq

/-- The scaled inverse compression is a positive contraction, even when
the Gram matrix is singular and Mathlib uses zero for its inverse. -/
theorem scaled_estimate_psd_bounds {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let D := diagonal (fun i ↦ Real.sqrt (a i))
    let P := D * estimate (diagonal a) X * D
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  let D := diagonal (fun i ↦ Real.sqrt (a i))
  let Y := X * D
  have hD : D * D = diagonal a := by
    change diagonal (fun i ↦ Real.sqrt (a i)) * diagonal (fun i ↦ Real.sqrt (a i)) = _
    rw [diagonal_mul_diagonal]
    congr
    funext i
    exact Real.mul_self_sqrt (ha i)
  have hY : Y * Yᵀ = X * diagonal a * Xᵀ := by
    rw [show Yᵀ = D * Xᵀ by simp [Y, D, transpose_mul], show Y = X * D from rfl]
    rw [Matrix.mul_assoc X D, ← Matrix.mul_assoc D D, hD, ← Matrix.mul_assoc X]
  have hP : Yᵀ * (Y * Yᵀ)⁻¹ * Y = D * estimate (diagonal a) X * D := by
    rw [hY, show Yᵀ = D * Xᵀ by simp [Y, D, transpose_mul]]
    simp only [Y, estimate, Matrix.mul_assoc]
  change (D * estimate (diagonal a) X * D).PosSemidef ∧
    (1 - D * estimate (diagonal a) X * D).PosSemidef
  rw [← hP]
  exact projection_psd_bounds Y

/-- The sample's diagonal entries are bounded by the diagonal of the inverse
of the input matrix. -/
theorem estimate_diagonal_bounds {m n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 ≤ estimate (diagonal a) X i i ∧ estimate (diagonal a) X i i ≤ (a i)⁻¹ := by
  let D := diagonal (fun j ↦ Real.sqrt (a j))
  let E := estimate (diagonal a) X
  let P := D * E * D
  obtain ⟨hp, hq⟩ : P.PosSemidef ∧ (1 - P).PosSemidef := by
    exact scaled_estimate_psd_bounds a (fun j ↦ (ha j).le) X
  have heq : P i i = a i * E i i := by
    change (D * E * diagonal (fun j ↦ Real.sqrt (a j))) i i = _
    rw [mul_diagonal, show D = diagonal (fun j ↦ Real.sqrt (a j)) from rfl,
      diagonal_mul, mul_right_comm, Real.mul_self_sqrt (ha i).le]
  have h₀ := hp.diag_nonneg (i := i)
  have h₁ := hq.diag_nonneg (i := i)
  rw [Matrix.sub_apply, one_apply_eq, heq] at h₁
  rw [heq] at h₀
  exact ⟨nonneg_of_mul_nonneg_right h₀ (ha i), by
    rw [← one_div, le_div_iff₀ (ha i), mul_comm]
    linarith only [h₁]⟩

/-- Entries of the sample inverse compression are measurable, including
at singular matrices where the inverse is defined to be zero. -/
theorem measurable_estimate_entry {m n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    Measurable fun X : Sample m n ↦ estimate (diagonal a) (Matrix.of X) i j := by
  let G (X : Sample m n) := Matrix.of X * diagonal a * (Matrix.of X)ᵀ
  have hX : Continuous (Matrix.of : Sample m n → Matrix (Fin m) (Fin n) ℝ) :=
    Continuous.matrixOf continuous_id
  have hG : Continuous G := (hX.matrix_mul continuous_const).matrix_mul hX.matrix_transpose
  have hMul (r : Fin m) (s : Fin n) : Measurable fun X : Sample m n ↦ X r s :=
    (measurable_pi_apply s).comp (measurable_pi_apply r)
  have hInvEntry (r s : Fin m) : Measurable fun X ↦ (G X)⁻¹ r s := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    exact hG.matrix_det.measurable.inv.mul (hG.matrix_adjugate.matrix_elem r s).measurable
  change Measurable fun X : Sample m n ↦ ((Matrix.of X)ᵀ * (G X)⁻¹ * Matrix.of X) i j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply]
  exact Finset.measurable_sum _ (fun k _ ↦
    (Finset.measurable_sum _ (fun l _ ↦ (hMul l i).mul (hInvEntry l k))).mul (hMul k j))

/-- The diagonal bounds give finite expectations for every strictly positive diagonal. -/
theorem meanEntry_diagonal_bounds {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (i : Fin n) :
    Integrable (fun X : Sample m n ↦ estimate (diagonal a) (Matrix.of X) i i) (matrixGaussian m n) ∧
    0 ≤ meanEntry m a i i ∧ meanEntry m a i i ≤ (a i)⁻¹ := by
  let M := matrixGaussian m n
  have : IsProbabilityMeasure M := by
    unfold M matrixGaussian
    infer_instance
  have hInt : Integrable (fun X : Sample m n ↦ estimate (diagonal a) (Matrix.of X) i i) M := by
    refine Integrable.of_bound (measurable_estimate_entry (m := m) a i i).aestronglyMeasurable
      (a i)⁻¹ (Filter.Eventually.of_forall fun X ↦ ?_)
    obtain ⟨h₀, h₁⟩ := estimate_diagonal_bounds a ha (Matrix.of X) i
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    exact h₁
  refine ⟨hInt, integral_nonneg (fun X ↦ (estimate_diagonal_bounds a ha (Matrix.of X) i).1), ?_⟩
  change (∫ X : Sample m n, estimate (diagonal a) (Matrix.of X) i i ∂M) ≤ (a i)⁻¹
  calc
    _ ≤ ∫ _ : Sample m n, (a i)⁻¹ ∂M :=
      integral_mono hInt (integrable_const _) (fun X ↦
        (estimate_diagonal_bounds a ha (Matrix.of X) i).2)
    _ = (a i)⁻¹ := by simp

/-- A square sample with nonzero determinant gives the exact inverse.
A singular square sample gives the zero matrix under the total inverse convention. -/
theorem estimate_square {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    estimate (diagonal a) X = if X.det = 0 then 0 else (diagonal a)⁻¹ := by
  let A := diagonal a
  let G := X * A * Xᵀ
  change Xᵀ * G⁻¹ * X = if X.det = 0 then 0 else A⁻¹
  have hdet : G.det = X.det * A.det * X.det := by
    simp only [G, det_mul, det_transpose]
  by_cases hx : X.det = 0
  · have hzero : G⁻¹ = 0 := by
      apply G.nonsing_inv_apply_not_isUnit
      simp [hdet, hx]
    simp [hzero, hx]
  · have hX : IsUnit X.det := isUnit_iff_ne_zero.mpr hx
    have hA : IsUnit A.det := by
      rw [show A = diagonal a from rfl, det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
    have hG : IsUnit G.det := hdet.symm ▸ (hX.mul hA).mul hX
    have ht : IsUnit Xᵀ.det := X.isUnit_det_transpose hX
    rw [if_neg hx]
    have hright : (Xᵀ * G⁻¹ * X) * A = 1 := calc
      (Xᵀ * G⁻¹ * X) * A = Xᵀ * G⁻¹ * G * (Xᵀ)⁻¹ := by
        calc
          _ = (Xᵀ * G⁻¹ * X) * A * (Xᵀ * (Xᵀ)⁻¹) := by
            rw [Xᵀ.mul_nonsing_inv ht, Matrix.mul_one]
          _ = _ := by simp only [G, Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_assoc Xᵀ, G.nonsing_inv_mul hG, Matrix.mul_one, Xᵀ.mul_nonsing_inv ht]
    calc
      Xᵀ * G⁻¹ * X = ((Xᵀ * G⁻¹ * X) * A) * A⁻¹ :=
        (A.mul_nonsing_inv_cancel_right _ hA).symm
      _ = A⁻¹ := by rw [hright, Matrix.one_mul]

private abbrev Row (n : ℕ) := Fin n → ℝ

private noncomputable def normal : Measure ℝ := gaussianReal 0 1

private noncomputable def rowLaw (n : ℕ) : Measure (Row n) :=
  Measure.pi fun _ ↦ normal

private instance rowLaw_probability (n : ℕ) : IsProbabilityMeasure (rowLaw n) := by
  unfold rowLaw normal
  infer_instance

private instance normal_probability : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

private theorem split_preserves {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (fun u : Fin (n + 1) → α ↦ (Fin.tail u, u 0))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) ((Measure.pi fun _ : Fin n ↦ μ).prod μ) := by
  convert (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi fun _ : Fin n ↦ μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0) using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove]

private theorem drop_column_preserves (m n : ℕ) :
    MeasurePreserving (fun X : Sample m (n + 1) ↦ fun i j ↦ X i j.succ)
      (matrixGaussian m (n + 1)) (matrixGaussian m n) := by
  change MeasurePreserving (fun X : Sample m (n + 1) ↦ fun i j ↦ X i j.succ)
    (Measure.pi fun _ : Fin m ↦ rowLaw (n + 1)) (Measure.pi fun _ : Fin m ↦ rowLaw n)
  refine measurePreserving_pi (fun _ : Fin m ↦ rowLaw (n + 1)) (fun _ : Fin m ↦ rowLaw n)
    (f := fun _ X j ↦ X j.succ) (fun _ ↦ ?_)
  exact (measurePreserving_fst (μ := rowLaw n) (ν := normal)).comp (split_preserves normal)

private theorem det_prepend_affine {n : ℕ} (rest : Sample n (n + 1))
    (tail : Row n) (x : ℝ) :
    (Matrix.of (Fin.cons (Fin.cons x tail) rest)).det =
      x * (Matrix.of (fun i j : Fin n ↦ rest i j.succ)).det +
        (Matrix.of (Fin.cons (Fin.cons 0 tail) rest)).det := by
  have hsub (z : ℝ) (e : Fin n → Fin (n + 1)) :
      (Matrix.of (Fin.cons (Fin.cons z tail) rest)).submatrix Fin.succ e =
        Matrix.of (fun i j ↦ rest i (e j)) := by
    ext i j
    rfl
  rw [det_succ_row_zero, det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, zero_mul,
    Fin.succAbove_zero, Fin.cons_succ, zero_add, hsub]

private theorem ae_ne_normal (b : ℝ) : ∀ᵐ x ∂normal, x ≠ b := by
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal (by norm_num)
  rw [ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton]

/-- A square matrix with independent standard Gaussian entries has nonzero
determinant almost surely. The induction separates one entry by product measure. -/
theorem ae_det_ne_zero (n : ℕ) :
    ∀ᵐ X ∂matrixGaussian n n, (Matrix.of X).det ≠ 0 := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun X ↦ by simp
  | succ n ih =>
    let μ := rowLaw (n + 1)
    let ν : Measure (Sample n (n + 1)) := matrixGaussian n (n + 1)
    have hminor := (drop_column_preserves n n).quasiMeasurePreserving.tendsto_ae ih
    have hsplit := split_preserves (n := n) μ
    have houter :
        ∀ᵐ z : Sample n (n + 1) × Row (n + 1) ∂ν.prod μ,
          (Matrix.of (Fin.cons z.2 z.1)).det ≠ 0 := by
      have hmeas : MeasurableSet
          {z : Sample n (n + 1) × Row (n + 1) | (Matrix.of (Fin.cons z.2 z.1)).det ≠ 0} := by
        have hc : Continuous (fun z : Sample n (n + 1) × Row (n + 1) ↦
            Matrix.of (Fin.cons z.2 z.1)) := Continuous.matrixOf (by
          apply continuous_pi
          intro i
          cases i using Fin.cases
          · simpa only [Fin.cons_zero] using continuous_snd
          · simp only [Fin.cons_succ]
            exact (continuous_apply _).comp continuous_fst)
        exact (hc.matrix_det.measurable (measurableSet_singleton 0)).compl
      apply (Measure.ae_prod_iff_ae_ae hmeas).2
      filter_upwards [hminor] with R hR
      have hrow :
          ∀ᵐ z : Row n × ℝ ∂(rowLaw n).prod normal,
            (Matrix.of (Fin.cons (Fin.cons z.2 z.1) R)).det ≠ 0 := by
        have hmeasRow : MeasurableSet
            {z : Row n × ℝ | (Matrix.of (Fin.cons (Fin.cons z.2 z.1) R)).det ≠ 0} := by
          have hc : Continuous (fun z : Row n × ℝ ↦ Matrix.of (Fin.cons (Fin.cons z.2 z.1) R)) :=
            Continuous.matrixOf (by
              apply continuous_pi
              intro i
              cases i using Fin.cases
              · simp only [Fin.cons_zero]
                apply continuous_pi
                intro j
                cases j using Fin.cases
                · simpa only [Fin.cons_zero] using continuous_snd
                · simp only [Fin.cons_succ]
                  exact (continuous_apply _).comp continuous_fst
              · simp only [Fin.cons_succ]
                exact continuous_const)
          exact (hc.matrix_det.measurable (measurableSet_singleton 0)).compl
        apply (Measure.ae_prod_iff_ae_ae hmeasRow).2
        refine Filter.Eventually.of_forall fun tail ↦ ?_
        let c := (Matrix.of (fun i j : Fin n ↦ R i j.succ)).det
        let b := (Matrix.of (Fin.cons (Fin.cons 0 tail) R)).det
        filter_upwards [ae_ne_normal (-b / c)] with x hx
        rw [det_prepend_affine]
        intro h
        apply hx
        exact (eq_div_iff hR).2 (by change x * c = -b; linarith only [h])
      have hpull := (split_preserves (n := n) normal).quasiMeasurePreserving.tendsto_ae hrow
      filter_upwards [hpull] with u hu
      change (Matrix.of (Fin.cons (Fin.cons (u 0) (Fin.tail u)) R)).det ≠ 0 at hu
      simpa only [Fin.cons_self_tail] using hu
    have hpull := hsplit.quasiMeasurePreserving.tendsto_ae houter
    filter_upwards [hpull] with X hX
    change (Matrix.of (Fin.cons (X 0) (Fin.tail X))).det ≠ 0 at hX
    simpa only [Fin.cons_self_tail] using hX

/-- In the square Gaussian case the mean compression is exactly the inverse diagonal. -/
theorem meanEntry_square (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (i j : Fin n) :
    meanEntry n a i j = ((diagonal a)⁻¹ : Matrix (Fin n) (Fin n) ℝ) i j := by
  have heq : (fun X : Sample n n ↦ estimate (diagonal a) (Matrix.of X) i j) =ᵐ[matrixGaussian n n]
      fun _ ↦ ((diagonal a)⁻¹ : Matrix (Fin n) (Fin n) ℝ) i j := by
    filter_upwards [ae_det_ne_zero n] with X hX
    rw [estimate_square a ha, if_neg hX]
  have : IsProbabilityMeasure (matrixGaussian n n) := by
    unfold matrixGaussian
    infer_instance
  unfold meanEntry
  change (∫ X : Sample n n, estimate (diagonal a) (Matrix.of X) i j ∂matrixGaussian n n) = _
  rw [integral_congr_ae heq, integral_const]
  simp

/-- When there are at least as many columns as rows, some square column
submatrix has nonzero determinant almost surely. -/
theorem ae_exists_nonsingular_column_minor (m n : ℕ) (hmn : m ≤ n) :
    ∀ᵐ X ∂matrixGaussian m n,
      ∃ e : Fin m ↪ Fin n, ((Matrix.of X).submatrix id e).det ≠ 0 := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst m
    exact Filter.Eventually.of_forall fun X ↦ ⟨Function.Embedding.refl _, by simp⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with h | h
    · subst m
      filter_upwards [ae_det_ne_zero (n + 1)] with X hX
      exact ⟨Function.Embedding.refl _, hX⟩
    · have hp := (drop_column_preserves m n).quasiMeasurePreserving.tendsto_ae
        (ih m (Nat.lt_succ_iff.mp h))
      filter_upwards [hp] with X hX
      change ∃ e : Fin m ↪ Fin n, ((Matrix.of (fun i j ↦ X i j.succ)).submatrix id e).det ≠ 0 at hX
      obtain ⟨e, he⟩ := hX
      exact ⟨e.trans (Fin.succEmb n), he⟩

/-- A positive diagonal gives a positive-definite Gram matrix almost surely
in every dimension covered by the original problem. -/
theorem ae_gram_posDef (m n : ℕ) (hmn : m ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᵐ X ∂matrixGaussian m n,
      ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).PosDef := by
  filter_upwards [ae_exists_nonsingular_column_minor m n hmn] with X hX
  obtain ⟨e, he⟩ := hX
  let Y := Matrix.of X
  let K := (Y.submatrix id e)ᵀ
  have hk : K.det ≠ 0 := by simpa only [K, det_transpose] using he
  have hi : Function.Injective (Yᵀ *ᵥ ·) := by
    intro v w h
    apply K.mulVec_injective_of_det_ne_zero hk
    funext k
    exact congrFun h (e k)
  have hA : (diagonal a).PosDef := PosDef.diagonal ha
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hA.conjTranspose_mul_mul_same hi

private noncomputable def sampleEnergy {m n : ℕ} (X : Sample m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2

/-- The normalized determinant times the exponential Gaussian tilt. -/
noncomputable def tiltDet {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (X : Sample m n) : ℝ :=
  Real.exp (-θ * sampleEnergy X) * (θ / b) ^ m *
    ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).det

private theorem trace_gram_bound {m n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (ha : ∀ i, a i ≤ b) (X : Sample m n) :
    ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).trace ≤ b * sampleEnergy X := by
  unfold Matrix.trace Matrix.diag sampleEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
  calc
    X i j * a j * X i j = a j * (X i j) ^ 2 := by ring
    _ ≤ b * (X i j) ^ 2 := mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)

/-- A trace bound and the scalar inequality u ≤ exp(u − 1) give a uniform
bound exp(−m) on the normalized determinant. -/
theorem tiltDet_bounds {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) (hθ : 0 < θ)
    (hb : 0 < b) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (X : Sample m n) :
    0 ≤ tiltDet a θ b X ∧ tiltDet a θ b X ≤ Real.exp (-(m : ℝ)) := by
  let Y := Matrix.of X
  let G := Y * diagonal a * Yᵀ
  let t := θ / b
  have ht : 0 ≤ t := (div_pos hθ hb).le
  have hG : G.PosSemidef := by
    have hA : (diagonal a).PosSemidef := PosSemidef.diagonal fun i ↦ (ha i).1
    simpa only [G, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hA.conjTranspose_mul_mul_same Yᵀ
  change 0 ≤ Real.exp (-θ * sampleEnergy X) * t ^ m * G.det ∧
    Real.exp (-θ * sampleEnergy X) * t ^ m * G.det ≤ Real.exp (-(m : ℝ))
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht _)) hG.det_nonneg, ?_⟩
  let l := hG.isHermitian.eigenvalues
  have hscale : (∏ i : Fin m, t * l i) = t ^ m * G.det := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      hG.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have hprod : (∏ i : Fin m, t * l i) ≤ ∏ i : Fin m, Real.exp (t * l i - 1) := by
    apply Finset.prod_le_prod
    · intro i _
      exact mul_nonneg ht (hG.eigenvalues_nonneg i)
    · intro i _
      have hd := Real.add_one_le_exp (t * l i - 1)
      linarith only [hd]
  have hsum : (∑ i : Fin m, (t * l i - 1)) = t * G.trace - (m : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, hG.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have htrace := trace_gram_bound a b (fun i ↦ (ha i).2) X
  change G.trace ≤ b * sampleEnergy X at htrace
  have hscaled : t * G.trace ≤ θ * sampleEnergy X := calc
    _ ≤ t * (b * sampleEnergy X) := mul_le_mul_of_nonneg_left htrace ht
    _ = _ := by dsimp [t]; field_simp
  calc
    _ = Real.exp (-θ * sampleEnergy X) * (t ^ m * G.det) := by ring
    _ ≤ Real.exp (-θ * sampleEnergy X) * Real.exp (t * G.trace - (m : ℝ)) := by
      rw [← hscale, ← hsum, Real.exp_sum]
      exact mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
    _ ≤ Real.exp (-(m : ℝ)) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hscaled]

private theorem continuous_tiltDet {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ) :
    Continuous (tiltDet (m := m) a θ b) := by
  have hX : Continuous (Matrix.of : Sample m n → Matrix (Fin m) (Fin n) ℝ) :=
    Continuous.matrixOf continuous_id
  have hXA : Continuous (fun X : Sample m n ↦ Matrix.of X * diagonal a) :=
    hX.matrix_mul continuous_const
  have hG := (hXA.matrix_mul hX.matrix_transpose).matrix_det
  have hEnergy : Continuous (sampleEnergy (m := m) (n := n)) := by
    unfold sampleEnergy
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply j).comp (continuous_apply i)).pow 2
  unfold tiltDet
  exact ((Real.continuous_exp.comp (continuous_const.mul hEnergy)).mul continuous_const).mul hG

/-- The integral of the residual powers converges to zero. -/
theorem tiltDet_integral_residual_tendsto {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin n → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b) (ha : ∀ i, 0 < a i ∧ a i ≤ b) :
    Filter.Tendsto (fun k : ℕ ↦
      ∫ X : Sample m n, (1 - tiltDet a θ b X) ^ (k + 1) ∂matrixGaussian m n)
      Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure (matrixGaussian m n) := by
    unfold matrixGaussian
    infer_instance
  have hq (X : Sample m n) := tiltDet_bounds a θ b hθ hb (fun i ↦ ⟨(ha i).1.le, (ha i).2⟩) X
  have htop : Real.exp (-(m : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by
    have hmc : 0 < (m : ℝ) := by exact_mod_cast hm
    linarith)
  have hva := ae_gram_posDef m n hmn a (fun i ↦ (ha i).1)
  have hh : ∀ᵐ X ∂matrixGaussian m n, 0 < tiltDet a θ b X := by
    filter_upwards [hva] with X hX
    unfold tiltDet
    exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos (div_pos hθ hb) _)) hX.det_pos
  have hlim : ∀ᵐ X ∂matrixGaussian m n,
      Filter.Tendsto (fun k : ℕ ↦ (1 - tiltDet a θ b X) ^ (k + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hh] with X hX
    have h₀ : 0 ≤ 1 - tiltDet a θ b X := by linarith only [(hq X).2, htop]
    have h₁ : 1 - tiltDet a θ b X < 1 := by linarith only [hX]
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const (1 - tiltDet a θ b X)
  have h := tendsto_integral_of_dominated_convergence (fun _ : Sample m n ↦ 1)
    (μ := matrixGaussian m n) (f := fun _ ↦ 0) (F := fun k X ↦ (1 - tiltDet a θ b X) ^ (k + 1))
    (fun k ↦ ((continuous_const.sub (continuous_tiltDet a θ b)).pow (k + 1)).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun X ↦ ?_) hlim
  · simpa only [integral_zero] using h
  · have h₀ : 0 ≤ 1 - tiltDet a θ b X := by linarith only [(hq X).2, htop]
    have h₁ : 1 - tiltDet a θ b X ≤ 1 := by linarith only [(hq X).1]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _)]
    exact pow_le_one₀ h₀ h₁

/-- The residual power bounds the error when the diagonal compression is
integrated after multiplication by one minus that power. -/
theorem tiltDet_integral_diagonal_bounds {m n : ℕ}
    (a : Fin n → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b)
    (ha : ∀ i, 0 < a i ∧ a i ≤ b) (i : Fin n) (k : ℕ) :
    let μ := matrixGaussian m n
    let R (X : Sample m n) := (1 - tiltDet a θ b X) ^ (k + 1)
    let P := ∫ X : Sample m n, (1 - R X) * estimate (diagonal a) (Matrix.of X) i i ∂μ
    P ≤ meanEntry m a i i ∧ meanEntry m a i i ≤ P + (a i)⁻¹ * ∫ X, R X ∂μ := by
  let M := matrixGaussian m n
  have : IsProbabilityMeasure M := by
    unfold M matrixGaussian
    infer_instance
  let R (X : Sample m n) := (1 - tiltDet a θ b X) ^ (k + 1)
  let g (X : Sample m n) := estimate (diagonal a) (Matrix.of X) i i
  let P (X : Sample m n) := (1 - R X) * g X
  let E (X : Sample m n) := R X * g X
  let B := (a i)⁻¹
  change (∫ X, P X ∂M) ≤ (∫ X, g X ∂M) ∧
    (∫ X, g X ∂M) ≤ (∫ X, P X ∂M) + B * ∫ X, R X ∂M
  have htop : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hR (X : Sample m n) : 0 ≤ R X ∧ R X ≤ 1 := by
    obtain ⟨hq₀, hq₁⟩ := tiltDet_bounds a θ b hθ hb (fun j ↦ ⟨(ha j).1.le, (ha j).2⟩) X
    have hr₀ : 0 ≤ 1 - tiltDet a θ b X := sub_nonneg.mpr (hq₁.trans htop)
    exact ⟨pow_nonneg hr₀ _, pow_le_one₀ hr₀ (by linarith only [hq₀])⟩
  have hg (X : Sample m n) : 0 ≤ g X ∧ g X ≤ B :=
    estimate_diagonal_bounds a (fun j ↦ (ha j).1) (Matrix.of X) i
  have hRm : Measurable R := ((continuous_const.sub (continuous_tiltDet a θ b)).pow _).measurable
  have hgm : Measurable g := measurable_estimate_entry a i i
  have hE (X : Sample m n) : 0 ≤ E X ∧ E X ≤ R X * B :=
    ⟨mul_nonneg (hR X).1 (hg X).1, mul_le_mul_of_nonneg_left (hg X).2 (hR X).1⟩
  have hRint : Integrable R M := Integrable.of_bound hRm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun X ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hR X).1]; exact (hR X).2)
  have hPint : Integrable P M := by
    refine Integrable.of_bound ((measurable_const.sub hRm).mul hgm).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun X ↦ ?_)
    have hp₀ : 0 ≤ 1 - R X := sub_nonneg.mpr (hR X).2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp₀ (hg X).1)]
    calc
      _ ≤ 1 * g X := mul_le_mul_of_nonneg_right (by linarith only [(hR X).1]) (hg X).1
      _ ≤ B := by rw [one_mul]; exact (hg X).2
  have hEint : Integrable E M := by
    refine Integrable.of_bound (hRm.mul hgm).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hE X).1]
    calc
      _ ≤ R X * B := (hE X).2
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (hR X).2 (inv_nonneg.mpr (ha i).1.le)
      _ = B := one_mul _
  have hsplit : (∫ X, g X ∂M) = (∫ X, P X ∂M) + ∫ X, E X ∂M := by
    rw [← integral_add hPint hEint]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun X ↦ ?_
    change g X = (1 - R X) * g X + R X * g X
    ring
  have herr : (∫ X, E X ∂M) ≤ B * ∫ X, R X ∂M := by
    rw [← integral_const_mul]
    exact integral_mono hEint (hRint.const_mul B) (fun X ↦ (hE X).2.trans_eq (mul_comm ..))
  rw [hsplit]
  exact ⟨le_add_of_nonneg_right (integral_nonneg fun X ↦ (hE X).1), by linarith only [herr]⟩

private noncomputable def evalSample {m n : ℕ} (X : Sample m n) : Poly m n →+* ℝ :=
  MvPolynomial.eval fun ij ↦ X ij.1 ij.2

private theorem eval_polynomialSample {m n : ℕ} (X : Sample m n) :
    (polynomialSample m n).map (evalSample X) = Matrix.of X := by
  ext i j
  simp [polynomialSample, evalSample, Matrix.map_apply]

private theorem eval_gram {m n : ℕ} (X : Sample m n) (a : Fin n → ℝ) :
    (gram m a).map (evalSample X) = (Matrix.of X) * diagonal a * (Matrix.of X)ᵀ := by
  have hD :
      (diagonal (fun i ↦ MvPolynomial.C (a i))).map (evalSample X) = diagonal a := by
    ext i j
    by_cases h : i = j <;> simp [evalSample, Matrix.map_apply, Matrix.diagonal, h]
  have hT : ((polynomialSample m n)ᵀ).map (evalSample X) = (Matrix.of X)ᵀ := by
    change ((polynomialSample m n).map (evalSample X))ᵀ = _
    rw [eval_polynomialSample]
  unfold OMA.S_mo_404550.gram
  simp only [Matrix.map_mul, hD, hT, eval_polynomialSample]

/-- Under evaluation at the sample, the determinant polynomial is the Gram determinant. -/
theorem eval_gram_det {m n : ℕ} (X : Sample m n) (a : Fin n → ℝ) :
    MvPolynomial.eval (fun ij : Fin m × Fin n ↦ X ij.1 ij.2) (gram m a).det =
      ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).det := by
  change (evalSample X) (gram m a).det = _
  rw [RingHom.map_det]
  exact congrArg Matrix.det (eval_gram X a)

/-- The cofactor-entry polynomial evaluates to the Gram determinant times the
corresponding inverse compression, on nonsingular samples. -/
theorem eval_cofactorEntry {m n : ℕ} (X : Sample m n) (a : Fin n → ℝ) (i : Fin n)
    (h : ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).det ≠ 0) :
    MvPolynomial.eval (fun ij : Fin m × Fin n ↦ X ij.1 ij.2) (cofactorEntry m a i) =
      ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).det *
        estimate (diagonal a) (Matrix.of X) i i := by
  let Y := Matrix.of X
  let G := Y * diagonal a * Yᵀ
  have hT : ((polynomialSample m n)ᵀ).map (evalSample X) = Yᵀ := by
    change ((polynomialSample m n).map (evalSample X))ᵀ = _
    rw [eval_polynomialSample]
  have hscale : G.det • G⁻¹ = G.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ h, one_smul]
  change (evalSample X) (cofactorEntry m a i) = G.det * (Yᵀ * G⁻¹ * Y) i i
  unfold cofactorEntry
  change ((polynomialSample m n)ᵀ * (gram m a).adjugate * polynomialSample m n).map
    (evalSample X) i i = _
  have hadj : (OMA.S_mo_404550.gram m a).adjugate.map (evalSample X) = G.adjugate := calc
    _ = ((OMA.S_mo_404550.gram m a).map (evalSample X)).adjugate :=
      (evalSample X).map_adjugate _
    _ = G.adjugate := congrArg Matrix.adjugate (eval_gram X a)
  simp only [Matrix.map_mul, hadj, hT, eval_polynomialSample]
  change (Yᵀ * G.adjugate * Y) i i = _
  rw [← hscale, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]


/-- A one-dimensional quadratic exponential tilt lowers the variance and
changes the mass by the inverse square root of the precision multiplier. -/
theorem gaussian_density_quadratic_tilt (s : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-(s : ℝ) * x ^ 2) =
      (Real.sqrt (1 + 2 * (s : ℝ)))⁻¹ *
        gaussianPDFReal 0 (1 + 2 * s)⁻¹ x := by
  let z : ℝ := 1 + 2 * (s : ℝ)
  have hz : 0 < z := by dsimp [z]; positivity
  have hzₛ : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hπ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hcoef : (Real.sqrt z)⁻¹ * (Real.sqrt (2 * Real.pi * z⁻¹))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show 2 * Real.pi * z⁻¹ = (2 * Real.pi) / z from (div_eq_mul_inv ..).symm,
      Real.sqrt_div (by positivity)]
    field_simp
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat, sub_zero, mul_one]
  change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (-↑s * x ^ 2) =
    (Real.sqrt z)⁻¹ * ((Real.sqrt (2 * Real.pi * z⁻¹))⁻¹ * Real.exp (-x ^ 2 / (2 * z⁻¹)))
  have he : -(x ^ 2) / 2 + -(s : ℝ) * x ^ 2 = -(x ^ 2) / (2 * z⁻¹) := by
    have hh : z ≠ 0 := hz.ne'
    field_simp
    dsimp [z]
    ring
  rw [mul_assoc, ← Real.exp_add, ← mul_assoc, hcoef, he]
end GaussianCompression
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GaussianCompressionMoments

open OMA.S_mo_404550

private theorem integral_full_gaussian_power (v : ℝ) (hv : 0 < v) (k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-(1 / (2 * v)) * x ^ 2)) =
      (1 + (-1 : ℝ) ^ k) * (1 / (2 * v)) ^ (-((k : ℝ) + 1) / 2) *
        (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  let f (x : ℝ) := x ^ k * Real.exp (-(1 / (2 * v)) * x ^ 2)
  have hb : 0 < 1 / (2 * v) := by positivity
  have hf : Integrable f := by
    simpa only [f, Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := k) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hn : (∫ x in Iic 0, f x) = (-1 : ℝ) ^ k * ∫ x in Ioi 0, f x := by
    rw [← integral_const_mul]
    calc
      _ = ∫ x in Ioi (0 : ℝ), f (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [f, ← neg_one_mul x, mul_pow]
        rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]
        ring
  have hpos : (∫ x in Ioi 0, f x) =
      (1 / (2 * v)) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
    simpa only [f, Real.rpow_natCast, Real.rpow_two] using
      (integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hb)
  change (∫ x, f x) = _
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf, compl_Ioi, hn, hpos]
  ring

/-- The real Gaussian measure of positive variance has explicit polynomial moments. -/
theorem gaussian_centered_moment (v : ℝ≥0) (hv : 0 < v) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂gaussianReal 0 v) = (v : ℝ) ^ ((k : ℝ) / 2) * normalPower k := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  rw [gaussianReal_of_var_ne_zero _ hv.ne', integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun x ↦
      ENNReal.ofReal_lt_top)]
  simp only [gaussianPDF, smul_eq_mul]
  simp_rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, sub_zero]
  have hp : (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * x ^ k) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        (x ^ k * Real.exp (-(1 / (2 * (v : ℝ))) * x ^ 2)) := by
    funext x
    rw [show -(x ^ 2) / (2 * (v : ℝ)) = -(1 / (2 * (v : ℝ))) * x ^ 2 by ring]
    ring
  rw [hp, integral_const_mul, integral_full_gaussian_power _ hv']
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨d, rfl⟩ := hk
    rw [show d + d = 2 * d by omega]
    have hpow : (-1 : ℝ) ^ (2 * d) = 1 := by rw [pow_mul]; norm_num
    have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; rfl
    have harg : (2 * (d : ℝ) + 1) / 2 = (d : ℝ) + 1 / 2 := by ring
    have hargNeg : -(2 * (d : ℝ) + 1) / 2 = -((d : ℝ) + 1 / 2) := by ring
    have h2d : (2 * (d : ℝ)) / 2 = d := by ring
    have hpow' : (1 / (2 * (v : ℝ))) ^ (-((d : ℝ) + 1 / 2)) =
        (2 : ℝ) ^ d * (v : ℝ) ^ d * Real.sqrt (2 * (v : ℝ)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.rpow_add (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow, mul_pow]
    have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) =
        Real.sqrt (2 * (v : ℝ)) * Real.sqrt Real.pi := by
      rw [show 2 * Real.pi * (v : ℝ) = (2 * (v : ℝ)) * Real.pi by ring, Real.sqrt_mul (by positivity)]
    have hs : Real.sqrt (2 * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [hpow, hcast, harg, hargNeg, h2d, hpow', Real.rpow_natCast,
      Real.Gamma_nat_add_half, hsqrt, normalPower,
      if_pos (show Even (2 * d) from ⟨d, two_mul d⟩)]
    field_simp
    ring
  · rw [hk.neg_one_pow, add_neg_cancel, zero_mul, zero_mul, zero_mul, mul_zero,
      normalPower, if_neg (Nat.not_even_iff_odd.mpr hk), mul_zero]

private theorem gaussian_integral_density (v : ℝ≥0) (hv : v ≠ 0) (g : ℝ → ℝ) :
    (∫ x, g x ∂gaussianReal 0 v) = ∫ x, gaussianPDFReal 0 v x * g x := by
  rw [gaussianReal_of_var_ne_zero _ hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF _ _) (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  simp_rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]

/-- A polynomial monomial integrated against a quadratically weighted
standard Gaussian. The normalization power is half its exponent plus one half. -/
theorem weighted_standard_moment (s : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, Real.exp (-(s : ℝ) * x ^ 2) * x ^ k ∂gaussianReal 0 1) =
      (1 + 2 * (s : ℝ)) ^ (-((k : ℝ) + 1) / 2) * normalPower k := by
  let precision : ℝ≥0 := 1 + 2 * s
  let z : ℝ := precision
  have hz : 0 < z := by dsimp [z, precision]; positivity
  let v : ℝ≥0 := precision⁻¹
  have hv : 0 < v := by dsimp [v, precision]; positivity
  have hvc : (v : ℝ) = z⁻¹ := rfl
  let c := (Real.sqrt z)⁻¹
  have hpoint (x : ℝ) : gaussianPDFReal 0 1 x * (Real.exp (-(s : ℝ) * x ^ 2) * x ^ k) =
      c * (gaussianPDFReal 0 v x * x ^ k) := by
    rw [← mul_assoc, GaussianCompression.gaussian_density_quadratic_tilt, mul_assoc]
    simp [c, z, v, precision]
  calc
    _ = ∫ x : ℝ, c * (gaussianPDFReal 0 v x * x ^ k) := by
      rw [gaussian_integral_density _ one_ne_zero]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = c * ((v : ℝ) ^ ((k : ℝ) / 2) * normalPower k) := by
      rw [integral_const_mul, ← gaussian_integral_density _ hv.ne', gaussian_centered_moment v hv]
    _ = _ := by
      have hc : c = z ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
      have hmul : c * (v : ℝ) ^ ((k : ℝ) / 2) = z ^ (-((k : ℝ) + 1) / 2) := by
        rw [hc, hvc, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, ← Real.rpow_add hz]
        congr 1
        ring
      rw [← mul_assoc, hmul]
      rfl

/-- The weighted monomial is absolutely integrable for nonnegative tilts. -/
theorem integrable_weighted_standard_moment (s : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(s : ℝ) * x ^ 2) * x ^ k) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  simp only [gaussianPDF, smul_eq_mul]
  simp_rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal,
    NNReal.coe_one, mul_one, sub_zero]
  have hb : 0 < (1 / 2 : ℝ) + (s : ℝ) := by positivity
  have h : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (x ^ k * Real.exp (-((1 / 2 : ℝ) + (s : ℝ)) * x ^ 2))) := by
    apply Integrable.const_mul
    simpa only [Real.rpow_natCast] using (integrable_rpow_mul_exp_neg_mul_sq hb (s := k)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have heq : (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
      (Real.exp (-(s : ℝ) * x ^ 2) * x ^ k)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (x ^ k * Real.exp (-((1 / 2 : ℝ) + (s : ℝ)) * x ^ 2)) := by
    funext x
    rw [mul_assoc, ← mul_assoc (Real.exp (-(x ^ 2) / 2)), ← Real.exp_add]
    have he : -(x ^ 2) / 2 + -(s : ℝ) * x ^ 2 = -((1 / 2 : ℝ) + (s : ℝ)) * x ^ 2 := by ring
    rw [he]
    ring
  rwa [heq]

private noncomputable def weightedCoordinate (s : ℝ≥0) (e : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(s : ℝ) * x ^ 2) * x ^ e

private noncomputable def weightedPolynomial {m n : ℕ} (s : ℝ≥0) (P : Poly m n) (X : Sample m n) : ℝ :=
  Real.exp (-(s : ℝ) * (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2)) *
    MvPolynomial.eval (fun p : Fin m × Fin n ↦ X p.1 p.2) P

private theorem weightedPolynomial_expand {m n : ℕ} (s : ℝ≥0) (P : Poly m n)
    (X : Sample m n) :
    weightedPolynomial s P X =
      ∑ e ∈ P.support, P.coeff e *
        ∏ i : Fin m, ∏ j : Fin n, weightedCoordinate s (e (i, j)) (X i j) := by
  have hExp : Real.exp (-(s : ℝ) * (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2)) =
      ∏ i : Fin m, ∏ j : Fin n, Real.exp (-(s : ℝ) * X i j ^ 2) := by
    simp only [Finset.mul_sum, Real.exp_sum]
  unfold weightedPolynomial weightedCoordinate
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.prod_prod_type, hExp]
  simp only [Finset.prod_mul_distrib]
  ring

private theorem integrable_weightedProduct {m n : ℕ} (s : ℝ≥0) (e : Fin m × Fin n →₀ ℕ) :
    Integrable (fun X : Sample m n ↦
      ∏ i : Fin m, ∏ j : Fin n, weightedCoordinate s (e (i, j)) (X i j))
      (matrixGaussian m n) := by
  unfold matrixGaussian
  exact Integrable.fintype_prod (fun i ↦ Integrable.fintype_prod (fun j ↦
    integrable_weighted_standard_moment s (e (i, j))))

private theorem integralWeightedProduct {m n : ℕ} (s : ℝ≥0) (e : Fin m × Fin n →₀ ℕ) :
    (∫ X : Sample m n, (∏ i : Fin m, ∏ j : Fin n, weightedCoordinate s (e (i, j)) (X i j))
      ∂matrixGaussian m n) =
    (1 + 2 * (s : ℝ)) ^ (-(((m * n : ℕ) : ℝ) + (e.degree : ℝ)) / 2) *
      ∏ ij : Fin m × Fin n, normalPower (e ij) := by
  let b : ℝ := 1 + 2 * (s : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  unfold matrixGaussian
  have hrow (i : Fin m) :
      (∫ u : Fin n → ℝ, ∏ j : Fin n, weightedCoordinate s (e (i, j)) (u j)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      ∏ j : Fin n, ∫ x, weightedCoordinate s (e (i, j)) x ∂gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod (fun j x ↦ weightedCoordinate s (e (i, j)) x)
  rw [integral_fintype_prod_eq_prod (fun i (u : Fin n → ℝ) ↦
    ∏ j : Fin n, weightedCoordinate s (e (i, j)) (u j))]
  simp_rw [hrow, weightedCoordinate, weighted_standard_moment]
  rw [← Fintype.prod_prod_type (fun ij : Fin m × Fin n ↦
    (1 + 2 * (s : ℝ)) ^ (-((e ij : ℝ) + 1) / 2) * normalPower (e ij))]
  simp only [Finset.prod_mul_distrib]
  congr 1
  change (∏ ij : Fin m × Fin n, b ^ (-((e ij : ℝ) + 1) / 2)) = _
  rw [← Real.rpow_sum_of_pos hb]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, ← Finsupp.degree_eq_sum]
  ring

/-- A homogeneous polynomial integrated under a quadratically weighted independent
Gaussian sample has a common scale factor across all of its monomials. -/
theorem integral_weightedPolynomial {m n d : ℕ} (s : ℝ≥0) (P : Poly m n)
    (hP : P.IsHomogeneous d) :
    (∫ X, weightedPolynomial s P X ∂matrixGaussian m n) =
      (1 + 2 * (s : ℝ)) ^ (-(((m * n : ℕ) : ℝ) + (d : ℝ)) / 2) * normalMoment P := by
  simp_rw [weightedPolynomial_expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integralWeightedProduct]
    unfold normalMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hd : e.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp he)
    rw [hd]
    ring
  · intro e _
    exact (integrable_weightedProduct s e).const_mul _

open Matrix

private theorem homogeneous_matrix_mul {σ : Type*} {l m n a b : ℕ}
    (X : Matrix (Fin l) (Fin m) (MvPolynomial σ ℝ))
    (Y : Matrix (Fin m) (Fin n) (MvPolynomial σ ℝ))
    (hX : ∀ i j, (X i j).IsHomogeneous a) (hY : ∀ i j, (Y i j).IsHomogeneous b)
    (i : Fin l) (k : Fin n) :
    ((X * Y) i k).IsHomogeneous (a + b) := by
  rw [Matrix.mul_apply]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ ↦ (hX i j).mul (hY j k))

private theorem homogeneous_matrix_det {σ : Type*} {n d : ℕ}
    (X : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (hX : ∀ i j, (X i j).IsHomogeneous d) :
    X.det.IsHomogeneous (n * d) := by
  classical
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun p _ ↦ ?_)
  have hp : (∏ i : Fin n, X (p i) i).IsHomogeneous (n * d) := by
    have hh := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin n ↦ X (p i) i) (fun _ ↦ d) (fun i _ ↦ hX (p i) i)
    simpa using hh
  convert hp.C_mul ((Equiv.Perm.sign p : ℤ) : ℝ) using 1
  rw [map_intCast]

private theorem homogeneous_gram_entry {m n : ℕ} (a : Fin n → ℝ) (i j : Fin m) :
    (OMA.S_mo_404550.gram m a i j).IsHomogeneous 2 := by
  unfold OMA.S_mo_404550.gram
  rw [Matrix.mul_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun k _ ↦ ?_)
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, polynomialSample]
  exact ((MvPolynomial.isHomogeneous_X ℝ (i, k)).mul
    (MvPolynomial.isHomogeneous_C _ _)).mul (MvPolynomial.isHomogeneous_X ℝ (j, k))

/-- The Gram determinant is homogeneous of degree twice the number of rows. -/
theorem homogeneous_gram_det {m n : ℕ} (a : Fin n → ℝ) :
    (OMA.S_mo_404550.gram m a).det.IsHomogeneous (2 * m) := by
  simpa only [Nat.mul_comm] using
    homogeneous_matrix_det (OMA.S_mo_404550.gram m a) (homogeneous_gram_entry a)

private theorem homogeneous_gram_adjugate_entry {m n : ℕ} (a : Fin n → ℝ) (i j : Fin m) :
    ((OMA.S_mo_404550.gram m a).adjugate i j).IsHomogeneous (2 * (m - 1)) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hminor := homogeneous_matrix_det
      ((OMA.S_mo_404550.gram (m + 1) a).submatrix j.succAbove i.succAbove)
      (fun k l ↦ homogeneous_gram_entry a (j.succAbove k) (i.succAbove l))
    have hsgn : ((-1 : Poly (m + 1) n) ^ (j.val + i.val)).IsHomogeneous 0 := by
      have h : (-1 : Poly (m + 1) n).IsHomogeneous 0 := by
        simpa only [map_neg, map_one] using
          (MvPolynomial.isHomogeneous_C (Fin (m + 1) × Fin n) (-1 : ℝ))
      simpa only [zero_mul] using h.pow (j.val + i.val)
    simpa only [Nat.succ_sub_one, zero_add, Nat.mul_comm] using hsgn.mul hminor

/-- The Gram cofactor expression has the same degree as the determinant. -/
theorem homogeneous_cofactorEntry {m n : ℕ} (hm : 0 < m) (a : Fin n → ℝ) (i : Fin n) :
    (cofactorEntry m a i).IsHomogeneous (2 * m) := by
  have hP (j : Fin m) (k : Fin n) :
      (polynomialSample m n j k).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ (j, k)
  have hmul := homogeneous_matrix_mul
    ((polynomialSample m n)ᵀ * (OMA.S_mo_404550.gram m a).adjugate)
    (polynomialSample m n)
    (homogeneous_matrix_mul _ _ (fun j k ↦ hP k j) (homogeneous_gram_adjugate_entry a))
    hP i i
  rw [show 1 + 2 * (m - 1) + 1 = 2 * m by omega] at hmul
  exact hmul
end GaussianCompressionMoments

open Filter Set Matrix GaussianCompression
open scoped NNReal Matrix Topology

namespace GaussianCompressionMoments

open OMA.S_mo_404550

private theorem integrable_weightedPolynomial {m n : ℕ} (s : ℝ≥0) (P : Poly m n) :
    Integrable (weightedPolynomial s P) (matrixGaussian m n) := by
  change Integrable (fun X ↦ weightedPolynomial s P X) _
  simp_rw [weightedPolynomial_expand]
  exact integrable_finsetSum _ fun e _ ↦ (integrable_weightedProduct s e).const_mul _

private noncomputable def positiveTilt (θ : ℝ) (l : ℕ) : ℝ≥0 :=
  (l : ℝ≥0) * Real.toNNReal θ

private theorem coe_positiveTilt (θ : ℝ) (hθ : 0 < θ) (l : ℕ) :
    (positiveTilt θ l : ℝ) = (l : ℝ) * θ := by
  rw [positiveTilt, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal θ hθ.le]

private theorem weighted_normalized {m n l : ℕ} (θ b : ℝ) (hθ : 0 < θ)
    (P : Poly m n) (hP : P.IsHomogeneous (2 * (m * l))) :
    (∫ X, (((θ / b) ^ m) ^ l) * weightedPolynomial (positiveTilt θ l) P X
      ∂matrixGaussian m n) = tilted θ b l P := by
  simp only [integral_const_mul, integral_weightedPolynomial _ _ hP, tilted, coe_positiveTilt θ hθ l]
  have hz : 0 < 1 + 2 * ((l : ℝ) * θ) := by positivity
  have he : -(((m * n : ℕ) : ℝ) + ((2 * (m * l) : ℕ) : ℝ)) / 2 =
      -((((m * n : ℕ) : ℝ) / 2) + ((m * l : ℕ) : ℝ)) := by
    push_cast
    ring
  have hc : ((θ / b) ^ m) ^ l = (((b / θ) ^ m) ^ l)⁻¹ := by
    rw [← inv_pow, ← inv_pow, inv_div]
  rw [he, Real.rpow_neg hz.le, hc]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring_nf

private theorem tiltDet_pow_eq_weighted {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hθ : 0 < θ) (l : ℕ) (X : Sample m n) :
    tiltDet a θ b X ^ l =
      ((θ / b) ^ m) ^ l * weightedPolynomial (positiveTilt θ l)
        ((OMA.S_mo_404550.gram m a).det ^ l) X := by
  simp only [GaussianCompression.tiltDet, weightedPolynomial, coe_positiveTilt θ hθ l, mul_pow,
    ← Real.exp_nat_mul, map_pow, GaussianCompression.eval_gram_det]
  have harg : (l : ℝ) * (-θ * sampleEnergy X) =
      -((l : ℝ) * θ) * (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2) := by
    unfold sampleEnergy
    ring
  rw [harg]
  ring

private theorem integrable_tiltDet_pow {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hθ : 0 < θ) (l : ℕ) :
    Integrable (fun X : Sample m n ↦ tiltDet a θ b X ^ l) (matrixGaussian m n) := by
  simp_rw [tiltDet_pow_eq_weighted a θ b hθ]
  exact (integrable_weightedPolynomial _ _).const_mul _

private theorem integral_tiltDet_pow {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hθ : 0 < θ) (l : ℕ) :
    (∫ X : Sample m n, tiltDet a θ b X ^ l ∂matrixGaussian m n) =
      tilted θ b l ((OMA.S_mo_404550.gram m a).det ^ l) := by
  simp_rw [tiltDet_pow_eq_weighted a θ b hθ]
  apply weighted_normalized _ _ hθ
  simpa only [Nat.mul_assoc] using (homogeneous_gram_det (m := m) a).pow l


private theorem tiltDet_succ_mul_eq_weighted {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hθ : 0 < θ) (l : ℕ) (i : Fin n) (X : Sample m n)
    (hX : ((Matrix.of X) * diagonal a * (Matrix.of X)ᵀ).det ≠ 0) :
    tiltDet a θ b X ^ (l + 1) * estimate (diagonal a) (Matrix.of X) i i =
      ((θ / b) ^ m) ^ (l + 1) * weightedPolynomial (positiveTilt θ (l + 1))
        (cofactorEntry m a i * (OMA.S_mo_404550.gram m a).det ^ l) X := by
  simp only [GaussianCompression.tiltDet, weightedPolynomial, coe_positiveTilt θ hθ (l + 1), mul_pow,
    ← Real.exp_nat_mul, map_mul, map_pow, GaussianCompression.eval_gram_det,
    GaussianCompression.eval_cofactorEntry X a i hX]
  have harg : ((l + 1 : ℕ) : ℝ) * (-θ * sampleEnergy X) =
      -(((l + 1 : ℕ) : ℝ) * θ) * (∑ i : Fin m, ∑ j : Fin n, X i j ^ 2) := by
    unfold sampleEnergy
    ring
  rw [harg]
  simp only [pow_succ]
  ring

private theorem tiltDet_succ_mul_ae_weighted {m n : ℕ} (hmn : m ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (θ b : ℝ) (hθ : 0 < θ) (l : ℕ) (i : Fin n) :
    (fun X : Sample m n ↦ tiltDet a θ b X ^ (l + 1) * estimate (diagonal a) (Matrix.of X) i i)
      =ᵐ[matrixGaussian m n]
    fun X ↦ ((θ / b) ^ m) ^ (l + 1) * weightedPolynomial (positiveTilt θ (l + 1))
      (cofactorEntry m a i * (OMA.S_mo_404550.gram m a).det ^ l) X := by
  filter_upwards [GaussianCompression.ae_gram_posDef m n hmn a ha] with X hX
  exact tiltDet_succ_mul_eq_weighted a θ b hθ l i X hX.det_pos.ne'

private theorem integral_tiltDet_succ_mul {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (θ b : ℝ) (hθ : 0 < θ)
    (l : ℕ) (i : Fin n) :
    (∫ X : Sample m n, tiltDet a θ b X ^ (l + 1) * estimate (diagonal a) (Matrix.of X) i i
      ∂matrixGaussian m n) =
      tilted θ b (l + 1) (cofactorEntry m a i * (OMA.S_mo_404550.gram m a).det ^ l) := by
  rw [integral_congr_ae (tiltDet_succ_mul_ae_weighted hmn a ha θ b hθ l i)]
  apply weighted_normalized _ _ hθ
  have hp := (homogeneous_cofactorEntry hm a i).mul ((homogeneous_gram_det (m := m) a).pow l)
  rwa [show 2 * m + 2 * m * l = 2 * (m * (l + 1)) by ring] at hp

private theorem integrable_tiltDet_succ_mul {m n : ℕ} (hmn : m ≤ n)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (θ b : ℝ) (hθ : 0 < θ)
    (l : ℕ) (i : Fin n) :
    Integrable
      (fun X : Sample m n ↦ tiltDet a θ b X ^ (l + 1) * estimate (diagonal a) (Matrix.of X) i i)
      (matrixGaussian m n) := by
  rw [integrable_congr (tiltDet_succ_mul_ae_weighted hmn a ha θ b hθ l i)]
  exact (integrable_weightedPolynomial _ _).const_mul _

private theorem residual_expansion (x : ℝ) (k : ℕ) :
    (1 - x) ^ (k + 1) =
      ∑ l ∈ Finset.range (k + 2), (-1 : ℝ) ^ l * ((k + 1).choose l : ℝ) * x ^ l := by
  rw [sub_eq_add_neg, add_comm 1, add_pow]
  apply Finset.sum_congr rfl
  intro l _
  rw [one_pow, mul_one, neg_pow]
  ring

private theorem approximation_expansion (x : ℝ) (k : ℕ) :
    1 - (1 - x) ^ (k + 1) =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l * ((k + 1).choose (l + 1) : ℝ) * x ^ (l + 1) := by
  calc
    _ = -(∑ l ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (l + 1) * ((k + 1).choose (l + 1) : ℝ) * x ^ (l + 1)) := by
      rw [residual_expansion, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      ring
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_succ (-1 : ℝ)]
      ring

/-- The integral residual is the finite binomial sum in the statement. -/
theorem integral_residual_eq_errorFactor {m n : ℕ} (a : Fin n → ℝ) (θ b : ℝ)
    (hθ : 0 < θ) (k : ℕ) :
    (∫ X : Sample m n, (1 - tiltDet a θ b X) ^ (k + 1) ∂matrixGaussian m n) =
      errorFactor m a θ b k := by
  simp_rw [residual_expansion]
  rw [integral_finsetSum]
  · unfold errorFactor
    simp_rw [integral_const_mul, integral_tiltDet_pow a θ b hθ]
  · intro l _
    exact (integrable_tiltDet_pow a θ b hθ l).const_mul _

/-- The lower approximation is the stated finite cofactor sum. -/
theorem integral_approximation_eq_partialEntry {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (θ b : ℝ) (hθ : 0 < θ) (i : Fin n) (k : ℕ) :
    (∫ X : Sample m n,
      (1 - (1 - tiltDet a θ b X) ^ (k + 1)) * estimate (diagonal a) (Matrix.of X) i i
        ∂matrixGaussian m n) =
      partialEntry m a θ b i k := by
  have hsum (X : Sample m n) :
      (1 - (1 - tiltDet a θ b X) ^ (k + 1)) * estimate (diagonal a) (Matrix.of X) i i =
        ∑ l ∈ Finset.range (k + 1), ((-1 : ℝ) ^ l * ((k + 1).choose (l + 1) : ℝ)) *
          (tiltDet a θ b X ^ (l + 1) * estimate (diagonal a) (Matrix.of X) i i) := by
    rw [approximation_expansion, Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [hsum]
  rw [integral_finsetSum]
  · unfold partialEntry
    simp_rw [integral_const_mul, integral_tiltDet_succ_mul hm hmn a ha θ b hθ]
  · intro l _
    exact (integrable_tiltDet_succ_mul hmn a ha θ b hθ l i).const_mul _

end GaussianCompressionMoments

open OMA.S_mo_404550 in
theorem OMA.solution : type_of% @OMA.S_mo_404550.main := by
  intro m n hm hmn a θ b hθ ha
  have hn : 0 < n := hm.trans_le hmn
  have hbn : 0 < b := (ha ⟨0, hn⟩).1.trans_le (ha ⟨0, hn⟩).2
  have haPos : ∀ i, 0 < a i := fun i ↦ (ha i).1
  refine ⟨fun i j h ↦ GaussianCompression.meanEntry_offDiagonal m a h, ?_, ?_⟩
  · intro i k
    have h := GaussianCompression.tiltDet_integral_diagonal_bounds (m := m) a θ b hθ hbn ha i k
    dsimp only at h
    rw [GaussianCompressionMoments.integral_approximation_eq_partialEntry hm hmn a haPos θ b hθ,
      GaussianCompressionMoments.integral_residual_eq_errorFactor a θ b hθ] at h
    simpa only [div_eq_mul_inv, mul_comm (a i)⁻¹] using h
  · have h := GaussianCompression.tiltDet_integral_residual_tendsto hm hmn a θ b hθ hbn ha
    simpa only [GaussianCompressionMoments.integral_residual_eq_errorFactor a θ b hθ] using h
