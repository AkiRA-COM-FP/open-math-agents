import OMAStatements.S_mo_360383

open Matrix Finset OMA.S_mo_360383 OMA.S_mo_360383.Circuit OMA.S_mo_360383.Strassen

namespace OMA

private def slope {n : ℕ} (g : Gate n) (x v : Reg n) : ℝ :=
  match g with
  | .constant _ => 0
  | .copy i => v i
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .mul i j => v i * x j + x i * v j

private theorem gate_deriv {n : ℕ} (g : Gate n) (x : ℝ → Reg n) (v : Reg n)
    (h : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => g.eval (x t)) (slope g (x 0) v) 0 := by
  cases g with
  | constant a => exact hasDerivAt_const 0 a
  | copy i => exact h i
  | add i j => exact (h i).add (h j)
  | sub i j => exact (h i).sub (h j)
  | mul i j => exact (h i).mul (h j)

private theorem accum_dot {n : ℕ} (w v : Reg n) (i : Fin n) (d : ℝ) :
    (Tally.accumulate w i d).value ⬝ᵥ v = w ⬝ᵥ v + d * v i := by
  have h : (Tally.accumulate w i d).value = w + Pi.single i d := by
    funext j
    by_cases hij : j = i
    · subst j
      simp [Tally.accumulate, Tally.add, Tally.bind, Tally.pure]
    · simp [Tally.accumulate, Tally.add, Tally.bind, Tally.pure, hij,
        Function.update_of_ne]
  rw [h, add_dotProduct, single_dotProduct]

private theorem reverse_dot {n : ℕ} (g : Gate n) (x v : Reg n) (u : Reg (n+1)) :
    (g.runReverse x u).value ⬝ᵥ v =
      u ⬝ᵥ Fin.cons (slope g x v) v := by
  have hf : u ⬝ᵥ Fin.cons (slope g x v) v =
      u 0 * slope g x v + (fun i => u i.succ) ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hf]
  cases g <;>
    simp only [Gate.runReverse, slope, Tally.pure, Tally.bind, Tally.mul, Tally.neg, accum_dot] <;>
    ring

private theorem run_deriv {n : ℕ} (p : Program n) (x : ℝ → Reg n) (v : Reg n)
    (h : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    HasDerivAt (fun t => p.eval (x t)) ((p.run (x 0)).value.2 ⬝ᵥ v) 0 := by
  induction p with
  | output i =>
    simpa [Program.eval, Program.run, Tally.pure, single_dotProduct] using h i
  | @step n g rest ih =>
    let y (t : ℝ) : Reg (n+1) := @Fin.cons n (fun _ => ℝ) (g.eval (x t)) (x t)
    let d : Reg (n+1) := @Fin.cons n (fun _ => ℝ) (slope g (x 0) v) v
    have hy (i : Fin (n+1)) : HasDerivAt (fun t => y t i) (d i) 0 :=
      Fin.cases (gate_deriv g x v h) (fun j => h j) i
    have hg : (g.runForward (x 0)).value = g.eval (x 0) := by
      cases g <;> rfl
    change HasDerivAt (fun t => rest.eval (y t)) _ 0
    simp only [Program.run, Tally.bind, Tally.pure, hg]
    rw [reverse_dot]
    exact ih y d hy

private theorem gate_ops {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) :
    (g.runForward x).ops + (g.runReverse x u).ops ≤ 5 := by
  cases g <;> simp [Gate.runForward, Gate.runReverse, Tally.pure, Tally.accumulate,
    Tally.add, Tally.sub, Tally.mul, Tally.neg, Tally.bind]

private theorem run_ops {n : ℕ} (p : Program n) (x : Reg n) :
    (p.run x).ops ≤ 5 * p.nodes := by
  induction p with
  | output _ => simp [Program.run, Program.nodes, Tally.pure]
  | @step n g rest ih =>
    have h₁ := ih (Fin.cons (g.runForward x).value x)
    have h₂ := gate_ops g x
      (rest.run (Fin.cons (g.runForward x).value x)).value.2
    simp only [Program.run, Program.nodes, Tally.bind, Tally.pure]
    omega

private theorem index_size (k : ℕ) : Fintype.card (Index k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Index k ⊕ Index k) = 2^(k+1)
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

private theorem strassen_value (k : ℕ) (X Y : Square k) :
    (countedMultiply k X Y).value = X*Y := by
  induction k with
  | zero =>
    ext a b
    cases a
    cases b
    simp [countedMultiply, Matrix.mul_apply]
  | succ k ih =>
    rw [countedMultiply]
    simp only [countedBlock, ih]
    rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
    congr 1 <;> noncomm_ring

private theorem strassen_ops (k : ℕ) (X Y : Square k) :
    (countedMultiply k X Y).ops + 6 * (2^k)^2 = 7^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [countedMultiply]
    unfold countedBlock
    dsimp only
    rw [index_size]
    have h1 := ih (X.toBlocks₁₁ + X.toBlocks₂₂) (Y.toBlocks₁₁ + Y.toBlocks₂₂)
    have h2 := ih (X.toBlocks₂₁ + X.toBlocks₂₂) Y.toBlocks₁₁
    have h3 := ih X.toBlocks₁₁ (Y.toBlocks₁₂ - Y.toBlocks₂₂)
    have h4 := ih X.toBlocks₂₂ (Y.toBlocks₂₁ - Y.toBlocks₁₁)
    have h5 := ih (X.toBlocks₁₁ + X.toBlocks₁₂) Y.toBlocks₂₂
    have h6 := ih (X.toBlocks₂₁ - X.toBlocks₁₁) (Y.toBlocks₁₁ + Y.toBlocks₁₂)
    have h7 := ih (X.toBlocks₁₂ - X.toBlocks₂₂) (Y.toBlocks₂₁ + Y.toBlocks₂₂)
    have h18 : 18 * (2^k)^2 + 6 * (2^(k+1))^2 = 42 * (2^k)^2 := by
      rw [pow_succ]
      ring
    rw [add_assoc, h18, pow_succ 7 (k+1)]
    omega


private theorem objective_pairing {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = pairing (F.transpose * U) (F.transpose * V) := by
  unfold objective
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  have eq : F.transpose * (U * (V.transpose * F)) =
      (F.transpose * U) * (F.transpose * V).transpose := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [eq]
  simp [pairing, Matrix.trace, Matrix.mul_apply, mul_comm]

private theorem extend_sum {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ↪ κ) (f : κ → ℝ)
    (h : ∀ j ∉ Set.range e, f j = 0) : ∑ j, f j = ∑ i, f (e i) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply h
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem pad_hit {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ)
    (i : ι) (j : κ) : pad e f X (e i) (f j) = X i j := by
  classical
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hj : f j ∈ Set.range f := ⟨j, rfl⟩
  rw [pad, dif_pos hi, dif_pos hj]
  congr 1
  · exact e.injective hi.choose_spec
  · exact f.injective hj.choose_spec

private theorem pad_row_zero {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ)
    {i : I} (hi : i ∉ Set.range e) (j : K) : pad e f X i j = 0 := by
  simp [pad, hi]

private theorem pad_col_zero {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ)
    (i : I) {j : K} (hj : j ∉ Set.range f) : pad e f X i j = 0 := by
  simp [pad, hj]

private theorem pad_transpose {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K) (X : Mat ι κ) :
    (pad e f X).transpose = pad f e X.transpose := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range f
  · rcases hi with ⟨i', rfl⟩
    by_cases hj : j ∈ Set.range e
    · rcases hj with ⟨j', rfl⟩
      simp only [Matrix.transpose_apply, pad_hit]
    · simp [pad_col_zero f e X.transpose _ hj, pad_row_zero e f X hj]
  · simp [pad_row_zero f e X.transpose hi, pad_col_zero e f X _ hi]

private theorem pad_product {α β γ A B C : Type} [Fintype β] [Fintype B]
    (e : α ↪ A) (f : β ↪ B) (g : γ ↪ C) (X : Mat α β) (Y : Mat β γ) :
    pad e f X * pad f g Y = pad e g (X*Y) := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range e
  · rcases hi with ⟨i', rfl⟩
    by_cases hj : j ∈ Set.range g
    · rcases hj with ⟨j', rfl⟩
      rw [Matrix.mul_apply, pad_hit, extend_sum f _ (fun l hl => by
        simp [pad_col_zero e f X _ hl]), Matrix.mul_apply]
      simp only [pad_hit]
    · simp [Matrix.mul_apply, pad_col_zero f g Y _ hj, pad_col_zero e g (X*Y) _ hj]
  · simp [Matrix.mul_apply, pad_row_zero e f X hi, pad_row_zero e g (X*Y) hi]

private theorem pad_pairing {ι κ I K : Type} [Fintype ι] [Fintype κ] [Fintype I] [Fintype K]
    (e : ι ↪ I) (f : κ ↪ K) (X Y : Mat ι κ) :
    pairing (pad e f X) (pad e f Y) = pairing X Y := by
  unfold pairing
  rw [extend_sum e _ (fun i hi => by simp [pad_row_zero e f X hi])]
  apply Finset.sum_congr rfl
  intro i _
  rw [extend_sum f _ (fun j hj => by simp [pad_col_zero e f X _ hj])]
  simp only [pad_hit]

private theorem pad_objective {ι κ ν I K N : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [Fintype I] [Fintype K] [Fintype N] (e : ι ↪ I) (f : κ ↪ K) (g : ν ↪ N)
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective (pad e f U) (pad e f V) (pad e g F) = objective U V F := by
  rw [objective_pairing, objective_pairing, pad_transpose, pad_product, pad_product, pad_pairing]


private theorem gram_value {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (correct : ∀ X Y, (mm X Y).value = X*Y)
    (F U : Mat (β × ι) ι) :
    (gramBlocks mm F U).value = F.transpose * U := by
  ext i j
  simp only [gramBlocks, blockDot, Matrix.sum_apply, correct, Matrix.mul_apply,
    Matrix.transpose_apply, rows, Fintype.sum_prod_type]

private theorem panel_value {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (correct : ∀ X Y, (mm X Y).value = X*Y)
    (M : Mat (β × ι) (β × ι)) (U : Mat (β × ι) ι) (a : β) :
    (panel mm M U a).value = rows (M.transpose * U) a := by
  ext i j
  simp only [panel, blockDot, Matrix.sum_apply, correct, Matrix.mul_apply,
    Matrix.transpose_apply, rows, block, Fintype.sum_prod_type]

private theorem tall_value {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (correct : ∀ X Y, (mm X Y).value = X*Y)
    (U V F : Mat (β × ι) ι) :
    (tallAlgorithm mm U V F).value = objective U V F := by
  simp only [tallAlgorithm, pairTally, gram_value mm correct, objective_pairing]

private theorem triangular_value {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
    (correct : ∀ X Y, (mm X Y).value = X*Y)
    (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) :
    (triangularAlgorithm mm U V M).value = objective U V M := by
  simp only [triangularAlgorithm, pairTally, panel_value mm correct, pairing, rows,
    objective_pairing, Fintype.sum_prod_type]

private theorem block_ops {β ι : Type} [Fintype β] [Fintype ι] (c : ℕ)
    (f : β → Tally (Mat ι ι)) (hf : ∀ b, (f b).ops ≤ c) :
    (blockDot f).ops ≤ Fintype.card β * (c + Fintype.card ι^2) := by
  change ∑ b, ((f b).ops + Fintype.card ι^2) ≤ _
  calc
    _ ≤ ∑ _ : β, (c + Fintype.card ι^2) :=
      Finset.sum_le_sum (fun b _ => Nat.add_le_add_right (hf b) _)
    _ = _ := by simp

private theorem tall_ops {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (c : ℕ) (hb : ∀ X Y, (mm X Y).ops ≤ c)
    (U V F : Mat (β × ι) ι) :
    (tallAlgorithm mm U V F).ops ≤
      2 * Fintype.card β * (c + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 := by
  have hu : (gramBlocks mm F U).ops ≤ Fintype.card β * (c + Fintype.card ι^2) :=
    block_ops c _ (fun b => hb (rows F b).transpose (rows U b))
  have hv : (gramBlocks mm F V).ops ≤ Fintype.card β * (c + Fintype.card ι^2) :=
    block_ops c _ (fun b => hb (rows F b).transpose (rows V b))
  simp only [tallAlgorithm, pairTally, Nat.two_mul, Nat.add_mul]
  omega

private theorem triangular_ops {β ι : Type} [Fintype β] [Fintype ι]
    (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι)) (c : ℕ) (hb : ∀ X Y, (mm X Y).ops ≤ c)
    (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) :
    (triangularAlgorithm mm U V M).ops ≤ Fintype.card β *
      (2 * Fintype.card β * (c + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 + 1) := by
  let cap := 2 * Fintype.card β * (c + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 + 1
  change (∑ a : β, ((pairTally (panel mm M U a) (panel mm M V a)).ops + 1)) ≤ _
  calc
    _ ≤ ∑ _ : β, cap := by
      apply Finset.sum_le_sum
      intro a _
      have hu : (panel mm M U a).ops ≤ Fintype.card β * (c + Fintype.card ι^2) :=
        block_ops c _ (fun b => hb (block M b a).transpose (rows U b))
      have hv : (panel mm M V a).ops ≤ Fintype.card β * (c + Fintype.card ι^2) :=
        block_ops c _ (fun b => hb (block M b a).transpose (rows V b))
      simp only [cap, pairTally, Nat.two_mul, Nat.add_mul]
      omega
    _ = _ := by simp [cap]

private theorem upper_bounds (d r b k : ℕ) (hd : d ≤ b*2^k) (hr : r ≤ 2^k) :
    ∃ (e : Fin d ↪ Fin b × Index k) (f : Fin r ↪ Index k),
    (∀ U V F : Mat (Fin d) (Fin r),
      (thinRun k e f U V F).value = objective U V F ∧
      (thinRun k e f U V F).ops ≤ 2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2) ∧
    (∀ (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)),
      (squareRun k e f U V M).value = objective U V M ∧
      (squareRun k e f U V M).ops ≤ b*(2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2+1)) := by
  have cardE : Fintype.card (Fin d) ≤ Fintype.card (Fin b × Index k) := by
    simpa [Fintype.card_prod, index_size] using hd
  have cardF : Fintype.card (Fin r) ≤ Fintype.card (Index k) := by
    simpa [index_size] using hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cardE
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cardF
  have hvalue : ∀ X Y, (countedSquare k X Y).value = X*Y := strassen_value k
  have hops (X Y : Square k) : (countedSquare k X Y).ops ≤ 7^(k+1) :=
    (Nat.le_add_right ..).trans_eq (strassen_ops k X Y)
  refine ⟨e, f, ?_, ?_⟩
  · intro U V F
    constructor
    · rw [thinRun, tall_value _ hvalue, pad_objective]
    · simpa only [thinRun, Fintype.card_fin, index_size] using
        tall_ops (countedSquare k) _ hops (pad e f U) (pad e f V) (pad e f F)
  · intro U V M
    constructor
    · rw [squareRun, triangular_value _ hvalue, pad_objective]
    · simpa only [squareRun, Fintype.card_fin, index_size] using
        triangular_ops (countedSquare k) _ hops (pad e f U) (pad e f V) (pad e e M)


private def pulse {α β : Type} [DecidableEq α] [DecidableEq β] (i : α) (j : β) : Mat α β :=
  fun a b => if a = i ∧ b = j then 1 else 0

private theorem pairing_pulse {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Mat α β) (i : α) (j : β) (t : ℝ) :
    pairing M (t • pulse i j) = t * M i j := by
  unfold pairing
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [pulse, mul_comm]
    · intro b _ h
      simp [pulse, h]
    · simp
  · intro a _ h
    simp [pulse, h]
  · simp

private theorem objective_right {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = pairing (F * (F.transpose * U)) V := by
  unfold objective
  rw [Matrix.mul_assoc (U * V.transpose), Matrix.trace_mul_comm (U * V.transpose),
    ← Matrix.mul_assoc (F * F.transpose) U, Matrix.mul_assoc F F.transpose U]
  rfl

private theorem objective_symm {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = objective V U F := by
  simp only [objective_pairing, pairing]
  simp [mul_comm]

private theorem pack_right_pulse {ι κ ν : Type} [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (e : Inputs ι κ ν ≃ Fin N) (U : Mat ι κ) (F : Mat ι ν) (i : ι) (j : κ) (t : ℝ) :
    pack e U (t • pulse i j) F = pack e U 0 F + t • Pi.single (e (.inr (.inl (i,j)))) 1 := by
  funext l
  obtain ⟨p, rfl⟩ := e.surjective l
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp [pack, Pi.single_apply, pulse, Prod.mk.injEq]

private theorem pack_left_pulse {ι κ ν : Type} [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (e : Inputs ι κ ν ≃ Fin N) (V : Mat ι κ) (F : Mat ι ν) (i : ι) (j : κ) (t : ℝ) :
    pack e (t • pulse i j) V F = pack e 0 V F + t • Pi.single (e (.inl (i,j))) 1 := by
  funext l
  obtain ⟨p, rfl⟩ := e.surjective l
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp [pack, Pi.single_apply, pulse, Prod.mk.injEq]

private theorem coordinate_adjoint {N : ℕ} (p : Program N) (base : Reg N)
    (f : ℝ → Reg N) (i : Fin N) (c : ℝ)
    (hf : ∀ t, f t = base + t • Pi.single i 1) (hp : ∀ t, p.eval (f t) = t * c) :
    (p.run base).value.2 i = c := by
  let direction : Reg N := Pi.single i 1
  have der (j : Fin N) : HasDerivAt (fun t => f t j) (direction j) 0 := by
    have hlinear : HasDerivAt (fun t : ℝ => base j + t * direction j) (direction j) 0 := by
      convert (hasDerivAt_const 0 (base j)).add ((hasDerivAt_id 0).mul_const (direction j)) using 1 <;>
        first | rfl | simp
    convert hlinear using 1
    funext t
    rw [hf]
    rfl
  have d := run_deriv p f direction der
  have hzero : f 0 = base := by simp [hf]
  simp only [hp, hzero, direction, dotProduct_single, mul_one] at d
  exact d.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c)

private theorem stack_inl {ι κ ν : Type} (X : Mat ι ν) (Y : Mat κ ν) (i : ι) (j : ν) :
    stack X Y (.inl i) j = X i j := rfl

private theorem stack_inr {ι κ ν : Type} (X : Mat ι ν) (Y : Mat κ ν) (i : κ) (j : ν) :
    stack X Y (.inr i) j = Y i j := rfl

private theorem tall_pos {d r : ℕ} (X Y : Mat (Fin d) (Fin r)) (i j : Fin r) :
    let F := stack Y (1 : Mat (Fin r) (Fin r))
    (F * (F.transpose * stack X (0 : Mat (Fin r) (Fin r))) : Mat (Fin d ⊕ Fin r) (Fin r))
      (.inr i) j = (Y.transpose * X) i j := by
  simp [Matrix.mul_apply, stack_inl, stack_inr, Fintype.sum_sum_type, Matrix.one_apply]

private theorem shear_lt {d : ℕ} (A : Mat (Fin d) (Fin d)) :
    ∀ i j, rowBefore i j → shear A i j = 0 := by
  intro i j h
  cases i <;> cases j <;> simp [rowBefore, shear, Matrix.one_apply] at h ⊢ <;> omega

private theorem shear_pos {d : ℕ} (A : Mat (Fin d) (Fin d)) :
    ∀ i, 0 < shear A i i := by
  intro i
  cases i <;> simp [shear]

private theorem shear_adjoint {d r : ℕ} (A : Mat (Fin d) (Fin d)) (V : Mat (Fin d) (Fin r))
    (i : Fin d) (j : Fin r) :
    (shear A * ((shear A).transpose * stack V (0 : Mat (Fin d) (Fin r))) :
      Mat (Fin d ⊕ Fin d) (Fin r)) (.inr i) j = (A * V) i j := by
  have hfirst : (shear A).transpose * stack V 0 = stack V 0 := by
    ext u v
    cases u <;> simp [Matrix.mul_apply, shear, stack_inl, stack_inr, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hfirst]
  simp [Matrix.mul_apply, stack_inl, stack_inr, shear, Fintype.sum_sum_type]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_360383.main := by
  refine ⟨upper_bounds, ?_, ?_⟩
  · intro d r N e p hp X Y
    refine ⟨run_ops p _, fun i j => ?_⟩
    let U := stack X (0 : Mat (Fin r) (Fin r))
    let F := stack Y (1 : Mat (Fin r) (Fin r))
    apply coordinate_adjoint p (tallBase e X Y)
      (fun t => pack e U (t • pulse (.inr i) j) F)
    · intro t
      exact pack_right_pulse e U F (.inr i) j t
    · intro t
      rw [hp, objective_right, pairing_pulse, tall_pos]
  · intro d r N e p hp A V
    refine ⟨run_ops p _, fun i j => ?_⟩
    let W := stack V (0 : Mat (Fin d) (Fin r))
    let F := shear A
    apply coordinate_adjoint p (triangularBase e A V)
      (fun t => pack e (t • pulse (.inr i) j) W F)
    · intro t
      exact pack_left_pulse e W F (.inr i) j t
    · intro t
      rw [hp _ _ _ (shear_lt A) (shear_pos A), objective_symm, objective_right,
        pairing_pulse, shear_adjoint]
