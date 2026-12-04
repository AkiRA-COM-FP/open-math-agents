import OMAStatements.S_mo_245140

namespace OMA
open Matrix Finset
open S_mo_245140
open Fin.NatCast

private theorem weighted_zero (n : ℕ) [NeZero n] :
    weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by
  ext i j
  simp [weighted]

private theorem access_agrees {m n : ℕ} (T : Access m n) (X Y : Mat m n)
    (agree : ∀ p ∈ T.queries X, X p.1 p.2 = Y p.1 p.2) :
    T.output X = T.output Y := by
  induction T with
  | stop _ => rfl
  | read i j branch ih =>
    have hij := agree (i,j) (by simp [Access.queries])
    simp only [Access.output]
    rw [← hij]
    apply ih (X i j)
    intro p hp
    exact agree p (List.mem_cons_of_mem _ hp)

private theorem query_bound {m n : ℕ} (T : Access m n)
    (correct : ∀ X, T.output X = X *ᵥ (fun _ => 1)) :
    m * n ≤ (T.queries 0).length := by
  classical
  have all : ∀ p : Fin m × Fin n, p ∈ T.queries 0 := by
    intro p
    by_contra omitted
    let Y : Mat m n := fun i j => if (i,j) = p then 1 else 0
    have same : T.output 0 = T.output Y := by
      apply access_agrees
      intro q hq
      have hn : q ≠ p := fun e => omitted (e ▸ hq)
      simp [Y, hn]
    rw [correct, correct] at same
    have atp := congrFun same p.1
    have nonzero : (Y *ᵥ (fun _ => 1)) p.1 = 1 := by
      rw [Matrix.mulVec, dotProduct, sum_eq_single p.2]
      · simp [Y]
      · intro j _ hne
        have hpair : (p.1,j) ≠ p := fun e => hne (congrArg Prod.snd e)
        simp [Y, hpair]
      · simp
    rw [nonzero] at atp
    simp at atp
  have h : (univ : Finset (Fin m × Fin n)) ⊆ (T.queries 0).toFinset := by
    intro p _
    exact List.mem_toFinset.mpr (all p)
  simpa using (card_le_card h).trans (List.toFinset_card_le (T.queries 0))

private theorem column_mul_weighted {m n : ℕ} [NeZero n]
    (X : Mat m n) (w : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    (X * weighted w) i j = X i (j+1) * w j := by
  rw [Matrix.mul_apply, sum_eq_single (j+1)]
  · simp [weighted]
  · intro b _ hne
    simp [weighted, hne]
  · simp

private theorem arc_succ {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k : ℕ) :
    arcWeight w j (k+1) = arcWeight w j k * w (j+(k : Fin n)) := by
  simp only [arcWeight, prod_range_succ]

private theorem weighted_pow_entry {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (k : ℕ) (i j : Fin n) :
    (weighted w ^ k) i j =
      if i = j + (k : Fin n) then arcWeight w j k else 0 := by
  classical
  induction k generalizing i with
  | zero =>
    simp [Matrix.one_apply, arcWeight]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_eq_single (j+(k : Fin n))]
    · rw [ih (j+(k : Fin n)), if_pos rfl, arc_succ]
      have shift : j + (↑(k+1) : Fin n) = (j + (k : Fin n)) + 1 := by push_cast; abel
      rw [shift]
      simp only [weighted]
      split <;> simp_all [mul_comm]
    · intro b _ hne
      rw [ih b, if_neg hne, mul_zero]
    · simp

private theorem weighted_full_cycle {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    weighted w ^ n = (∏ j, w j) • (1 : Mat n n) := by
  have hprod (j : Fin n) : arcWeight w j n = ∏ i, w i := by
    rw [arcWeight, ← Fin.prod_univ_eq_prod_range]
    have hval (i : Fin n) : ((i.val : ℕ) : Fin n) = i := Fin.ext (by simp)
    simp only [hval]
    exact Fintype.prod_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)
  ext i j
  rw [weighted_pow_entry, hprod]
  simp only [Fin.natCast_self, add_zero, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp_all


private theorem displacement_column {m n : ℕ} [NeZero n] (A : Mat m m)
    (z : Fin n → ℂ) {X F : Mat m n} (rel : A*X-X*weighted z=F) (j : Fin n) :
    z j • S_mo_245140.col X (j+1) = A *ᵥ S_mo_245140.col X j - S_mo_245140.col F j := by
  funext i
  replace rel := congrFun (congrFun rel i) j
  change (A * X) i j - (X * weighted z) i j = F i j at rel
  rw [column_mul_weighted, Matrix.mul_apply] at rel
  change z j * X i (j+1) = (∑ a, A i a * X a j) - F i j
  linear_combination -rel

private theorem column_recovers {m n : ℕ} [NeZero n] (A : Mat m m)
    (z : Fin n → ℂ) (X F : Mat m n) (side : Fin n → Fin m → ℂ)
    (rel : A*X-X*weighted z=F) (start : side 0=S_mo_245140.col X 0)
    (broken : ∀ j : Fin n, z j=0 → side (j+1)=S_mo_245140.col X (j+1)) (k : ℕ) :
    columnFrom A z F side k = S_mo_245140.col X (k : Fin n) := by
  induction k with
  | zero => simpa [columnFrom] using start
  | succ k ih =>
    have shift : ((k+1 : ℕ) : Fin n) = (k : Fin n) + 1 := by push_cast; rfl
    rw [columnFrom, ih, shift]
    split
    · exact broken _ ‹_›
    · rename_i good
      rw [← displacement_column A z rel, smul_smul, inv_mul_cancel₀ good, one_smul]

private theorem anchored {m n : ℕ} [NeZero n] (A : Mat m m) (z : Fin n → ℂ)
    (X F : Mat m n) (rel : A*X-X*weighted z=F) (k : ℕ) :
    arcWeight z 0 k • S_mo_245140.col X (k : Fin n) =
      (A^k) *ᵥ S_mo_245140.col X 0 -
      ∑ j ∈ range k, arcWeight z 0 j • ((A^(k-1-j)) *ᵥ S_mo_245140.col F (j : Fin n)) := by
  induction k with
  | zero => simp [arcWeight]
  | succ k ih =>
    have shift : ((k+1 : ℕ) : Fin n) = (k : Fin n) + 1 := by push_cast; rfl
    rw [arc_succ, zero_add, shift, ← smul_smul, displacement_column A z rel,
      smul_sub, ← Matrix.mulVec_smul, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ]
    have hsum :
        (∑ j ∈ range k,
          A *ᵥ (arcWeight z 0 j • (A ^ (k - 1 - j) *ᵥ S_mo_245140.col F (j : Fin n)))) =
        ∑ j ∈ range k, arcWeight z 0 j • (A ^ (k+1-1-j) *ᵥ S_mo_245140.col F (j : Fin n)) := by
      apply sum_congr rfl
      intro j hj
      have he : k + 1 - 1 - j = (k - 1 - j) + 1 := by have := mem_range.mp hj; omega
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', he]
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel

private theorem telescope {m n : ℕ} (A : Mat m m) (B : Mat n n)
    (X : Mat m n) (k : ℕ) :
    A ^ k * X - X * B ^ k =
      ∑ j ∈ range k, A ^ (k-1-j) * (A*X-X*B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        A ^ (k+1) * X - X * B ^ (k+1) =
          A * (A ^ k * X - X * B ^ k) + (A*X-X*B) * B ^ k := by
      rw [pow_succ' A, pow_succ' B]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hstep, ih, Matrix.mul_sum, sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have he : k + 1 - 1 - j = (k - 1 - j) + 1 := by have := mem_range.mp hj; omega
      simp only [he, pow_succ', Matrix.mul_assoc]
    · simp


private theorem cyclic_multiples (m n : ℕ) :
    n * (m / m.gcd n) = m * (n / m.gcd n) := by
  let d := m.gcd n
  change n * (m / d) = m * (n / d)
  calc
    n * (m/d) = (n/d*d) * (m/d) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
    _ = (m/d*d) * (n/d) := by ac_rfl
    _ = m * (n/d) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]

private theorem cycle_divides {m n j : ℕ} (hd : 0 < m.gcd n)
    (h : m ∣ n * j) : m / m.gcd n ∣ j := by
  obtain ⟨k, hk⟩ := h
  let d := m.gcd n
  have hm : m / d * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn : n / d * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hx : (n/d*j)*d = (m/d*k)*d := by
    calc
      (n/d*j)*d = (n/d*d)*j := by ac_rfl
      _ = (m/d*d)*k := by rw [hn, hm, hk]
      _ = (m/d*k)*d := by ac_rfl
  have hmul : n / d * j = m / d * k := Nat.eq_of_mul_eq_mul_right hd hx
  exact (Nat.coprime_div_gcd_div_gcd hd).dvd_of_dvd_mul_left ⟨k, hmul⟩

private theorem weighted_cycle_power {m : ℕ} [NeZero m] (w : Fin m → ℂ) (n : ℕ) :
    (weighted w ^ n) ^ (m / m.gcd n) =
      ((∏ j, w j) ^ (n / m.gcd n)) • (1 : Mat m m) := by
  rw [← pow_mul, cyclic_multiples, pow_mul, weighted_full_cycle]
  simp only [← Algebra.algebraMap_eq_smul_one, ← map_pow]

private theorem geometric_identity {m : ℕ} (C : Mat m m) (β γ : ℂ) (h : ℕ)
    (cycle : C^h = γ • 1) :
    let Q := ∑ j ∈ range h, β^(h-1-j) • C^j
    Q * (C - β • 1) = (γ - β^h) • 1 ∧
    (C - β • 1) * Q = (γ - β^h) • 1 := by
  have hc : Commute C (algebraMap ℂ (Mat m m) β) :=
    Algebra.commute_algebraMap_right β C
  have hl := hc.geom_sum₂_mul h
  have hr := hc.mul_geom_sum₂ h
  simp only [← map_pow] at hl hr
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, cycle, sub_smul] at hl hr ⊢
  exact ⟨hl, hr⟩

private theorem resolvent_left {m : ℕ} (C : Mat m m) (β γ : ℂ) (h : ℕ)
    (cycle : C^h = γ • 1) (noncollision : γ - β^h ≠ 0) :
    resolventPoly C β γ h * (C - β • 1) = 1 := by
  rw [resolventPoly, Matrix.smul_mul, (geometric_identity C β γ h cycle).1,
    smul_smul, inv_mul_cancel₀ noncollision, one_smul]

private theorem weighted_det {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ)
    (β : ℂ) :
    let h := m/m.gcd n
    let γ := (∏ i, w i)^(n/m.gcd n)
    IsUnit (weighted w ^ n - β • 1).det ↔ γ - β^h ≠ 0 := by
  let h := m/m.gcd n
  let γ := (∏ i, w i)^(n/m.gcd n)
  let C := weighted w ^ n
  change IsUnit (C - β • 1).det ↔ γ - β^h ≠ 0
  have cycle : C^h = γ • 1 := weighted_cycle_power w n
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have dh : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  have hh : 0 < h := Nat.div_pos (Nat.gcd_le_left n hm) dh
  constructor
  · intro det collision
    have hu := (Matrix.isUnit_iff_isUnit_det (C - β • 1)).mpr det
    by_cases hb : β = 0
    · subst β
      simp only [zero_smul, sub_zero] at hu
      simp only [zero_pow (Nat.ne_of_gt hh), sub_zero] at collision
      have hp := hu.pow h
      rw [cycle, collision, zero_smul] at hp
      exact not_isUnit_zero hp
    · let Q : Mat m m := ∑ j ∈ range h, β^(h-1-j) • C^j
      have haz : (C - β • 1) * Q = 0 := by
        rw [(geometric_identity C β γ h cycle).2, collision, zero_smul]
      have qzero : Q = 0 := hu.mul_left_cancel (haz.trans (mul_zero _).symm)
      have diag : Q 0 0 = β^(h-1) := by
        change (∑ j ∈ range h, β^(h-1-j) • C^j) 0 0 = _
        simp only [Matrix.sum_apply, Matrix.smul_apply]
        rw [sum_eq_single 0]
        · simp
        · intro j hj hj0
          have hdvd : ¬m ∣ n*j := by
            intro a
            have hmul := cycle_divides dh a
            exact (not_le_of_gt (mem_range.mp hj)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hmul)
          have hcast : (0 : Fin m) ≠ ((n*j : ℕ) : Fin m) := by
            exact fun e => hdvd (Fin.natCast_eq_zero.mp e.symm)
          rw [show C^j = weighted w ^ (n*j) from (pow_mul _ _ _).symm,
            weighted_pow_entry]
          simp [hcast]
        · simp [hh]
      rw [qzero] at diag
      exact (pow_ne_zero _ hb) diag.symm
  · intro noncollision
    exact Matrix.isUnit_det_of_left_inverse (resolvent_left C β γ h cycle noncollision)


private theorem sum_mul_vec {m n : ℕ} {I : Type*} (s : Finset I)
    (M : I → Mat m n) (x : Fin n → ℂ) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  funext a
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

private theorem krylov {m n : ℕ} [NeZero m] [NeZero n]
    (w : Fin m → ℂ) (z : Fin n → ℂ)
    (r : ℕ) (g : Fin r → Fin m → ℂ) (f : Fin r → Fin n → ℂ)
    (X : Mat m n) (x : Fin n → ℂ) :
    let A := weighted w
    let B := weighted z
    let β := ∏ j, z j
    let γ := (∏ i, w i)^(n/m.gcd n)
    let h := m/m.gcd n
    A*X-X*B=∑ l, Matrix.vecMulVec (g l) (f l) → γ-β^h ≠ 0 →
    X *ᵥ x = resolventPoly (A^n) β γ h *ᵥ
       (∑ j ∈ range n, ∑ l, ((f l) ⬝ᵥ ((B^j) *ᵥ x)) • ((A^(n-1-j)) *ᵥ g l)) := by
  dsimp only
  intro rel noncollision
  let A := weighted w
  let B := weighted z
  let β := ∏ j, z j
  let γ := (∏ i, w i)^(n/m.gcd n)
  let h := m/m.gcd n
  let R := resolventPoly (A^n) β γ h
  let F := ∑ l, Matrix.vecMulVec (g l) (f l)
  change A*X-X*B = F at rel
  change X *ᵥ x = R *ᵥ (∑ j ∈ range n, ∑ l, ((f l) ⬝ᵥ ((B^j) *ᵥ x)) •
    ((A^(n-1-j)) *ᵥ g l))
  have bin : B^n = β • 1 := weighted_full_cycle z
  have tc := telescope A B X n
  rw [rel, bin] at tc
  have eqn : (A^n - β • 1)*X = ∑ j ∈ range n, A^(n-1-j)*F*B^j := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    simpa only [Matrix.mul_smul, Matrix.mul_one] using tc
  have inv : R * (A^n - β • 1) = 1 :=
    resolvent_left (A^n) β γ h (weighted_cycle_power w n) noncollision
  have solution := congrArg (fun M : Mat m n => R*M) eqn
  change R * ((A^n - β • 1)*X) = R * (∑ j ∈ range n, A^(n-1-j)*F*B^j) at solution
  rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at solution
  rw [solution, ← Matrix.mulVec_mulVec, sum_mul_vec]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (A^(n-1-j)) *ᵥ ((∑ l, Matrix.vecMulVec (g l) (f l)) *ᵥ (B^j *ᵥ x)) = _
  rw [sum_mul_vec, Matrix.mulVec_sum]
  apply sum_congr rfl
  intro l _
  have rankOne :
      Matrix.vecMulVec (g l) (f l) *ᵥ (B^j *ᵥ x) = ((f l) ⬝ᵥ (B^j *ᵥ x)) • g l := by
    rw [Matrix.vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  rw [rankOne, Matrix.mulVec_smul]

end OMA

open OMA OMA.S_mo_245140

theorem OMA.solution : type_of% @OMA.S_mo_245140.main := by
  intro m n _ _
  refine ⟨?_, ?_, ?_⟩
  · intro X
    simp [weighted_zero]
  · intro T correct
    apply query_bound T
    intro X
    apply correct
    simp [weighted_zero]
  · intro w z
    refine ⟨weighted_det (n := n) w (∏ j, z j), krylov w z, ?_, ?_⟩
    · intro X F side rel start broken
      exact column_recovers (weighted w) z X F side rel start broken
    · intro X F rel k
      exact anchored (weighted w) z X F rel k
