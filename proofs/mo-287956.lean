import OMAStatements.S_mo_287956
import Mathlib

open Matrix Filter Topology
open OMA.S_mo_287956

private theorem rankOne_root_sum (q : ℝ) : low q + high q = 1 := by
  unfold low high
  ring

private theorem rankOne_root_product (q : ℝ) (hq : 4 * q ≤ 1) :
    low q * high q = q := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * q by linarith)
  unfold low high
  nlinarith

private theorem rankOne_root_bounds (q : ℝ) (hq0 : 0 ≤ q) (hq : 4 * q ≤ 1) :
    0 ≤ low q ∧ 0 < high q ∧ low q ≤ high q ∧ high q ≤ 1 := by
  have hs0 := Real.sqrt_nonneg (1 - 4 * q)
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * q by linarith)
  have hs1 : Real.sqrt (1 - 4 * q) ≤ 1 := by nlinarith
  unfold low high
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem rankOne_root_factor (q x : ℝ) (hq : 4 * q ≤ 1) :
    q + x ^ 2 - x = (x - low q) * (x - high q) := by
  calc
    _ = x ^ 2 - x * (low q + high q) + low q * high q := by
      rw [rankOne_root_sum, rankOne_root_product q hq]
      ring
    _ = _ := by ring

private theorem rankOne_fixed_roots (q x : ℝ) (hq : 4 * q ≤ 1) :
    q + x ^ 2 = x ↔ x = low q ∨ x = high q := by
  rw [← sub_eq_zero, rankOne_root_factor q x hq, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem rankOne_trajectory_shift (q x : ℝ) (n : ℕ) :
    trajectory q x (n+1) = trajectory q (q + x ^ 2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q + (trajectory q x (n+1))^2 = q + (trajectory q (q + x ^ 2) n)^2
    rw [ih]

private theorem rankOne_trajectory_nonneg (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (n : ℕ) : 0 ≤ trajectory q x n := by
  cases n with
  | zero => exact hx
  | succ n =>
    change 0 ≤ q + trajectory q x n ^ 2
    positivity

private theorem rankOne_trajectory_fixed_limit {q x z : ℝ}
    (hz : Tendsto (trajectory q x) atTop (𝓝 z)) : q + z ^ 2 = z := by
  have hs : Tendsto (fun n => trajectory q x (n+1)) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).2 hz
  have hrec : Tendsto (fun n => trajectory q x (n+1)) atTop (𝓝 (q + z ^ 2)) :=
    tendsto_const_nhds.add (hz.pow 2)
  exact tendsto_nhds_unique hrec hs

private theorem rankOne_trajectory_mono (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hinc : x ≤ q + x ^ 2) : Monotone (trajectory q x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact hinc
  | succ n ih =>
    change q + trajectory q x n ^ 2 ≤ q + trajectory q x (n+1) ^ 2
    have hn := rankOne_trajectory_nonneg q x hq hx n
    exact add_le_add_right (pow_le_pow_left₀ hn ih 2) q

private theorem rankOne_trajectory_anti (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hdec : q + x ^ 2 ≤ x) : Antitone (trajectory q x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact hdec
  | succ n ih =>
    change q + trajectory q x (n+1) ^ 2 ≤ q + trajectory q x n ^ 2
    have hn := rankOne_trajectory_nonneg q x hq hx (n+1)
    exact add_le_add_right (pow_le_pow_left₀ hn ih 2) q

private theorem rankOne_trajectory_nonnegative_inside (q y : ℝ)
    (hq0 : 0 ≤ q) (hq : 4 * q ≤ 1) (hy0 : 0 ≤ y) (hy : y < high q) :
    Tendsto (trajectory q y) atTop (𝓝 (low q)) := by
  obtain ⟨hl0, _, hlh, _⟩ := rankOne_root_bounds q hq0 hq
  have hfl := (rankOne_fixed_roots q (low q) hq).mpr (Or.inl rfl)
  by_cases hyl : y ≤ low q
  · have hinc : y ≤ q + y ^ 2 := by
      rw [← sub_nonneg, rankOne_root_factor q y hq]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyl)
        (sub_nonpos.mpr hy.le)
    have hmono := rankOne_trajectory_mono q y hq0 hy0 hinc
    have hb : ∀ n, trajectory q y n ≤ low q := by
      intro n
      induction n with
      | zero => exact hyl
      | succ n ih =>
        change q + trajectory q y n ^ 2 ≤ low q
        rw [← hfl]
        exact add_le_add_right
          (pow_le_pow_left₀ (rankOne_trajectory_nonneg q y hq0 hy0 n) ih 2) q
    have hlim := tendsto_atTop_ciSup hmono ⟨low q, by rintro _ ⟨n, rfl⟩; exact hb n⟩
    let z := ⨆ n, trajectory q y n
    have hz : z ≤ low q := le_of_tendsto' hlim hb
    have hroot := (rankOne_fixed_roots q z hq).mp (rankOne_trajectory_fixed_limit hlim)
    have hzl : z = low q := hroot.elim id (fun hzh => le_antisymm hz (hzh ▸ hlh))
    rwa [← hzl]
  · have hly : low q ≤ y := le_of_not_ge hyl
    have hdec : q + y ^ 2 ≤ y := by
      rw [← sub_nonpos, rankOne_root_factor q y hq]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hly) (sub_nonpos.mpr hy.le)
    have hanti := rankOne_trajectory_anti q y hq0 hy0 hdec
    have hlim := tendsto_atTop_ciInf hanti
      ⟨0, by rintro _ ⟨n, rfl⟩; exact rankOne_trajectory_nonneg q y hq0 hy0 n⟩
    let z := ⨅ n, trajectory q y n
    have hz : z ≤ y := le_of_tendsto' hlim (fun n => hanti (Nat.zero_le n))
    have hroot := (rankOne_fixed_roots q z hq).mp (rankOne_trajectory_fixed_limit hlim)
    have hzl : z = low q := hroot.elim id (fun hzh => (not_lt_of_ge (hzh ▸ hz) hy).elim)
    rwa [← hzl]

private theorem rankOne_trajectory_inside (q x : ℝ)
    (hq0 : 0 ≤ q) (hq : 4 * q ≤ 1) (hx : |x| < high q) :
    Tendsto (trajectory q x) atTop (𝓝 (low q)) := by
  obtain ⟨_, hh0, _, _⟩ := rankOne_root_bounds q hq0 hq
  have hh := (rankOne_fixed_roots q (high q) hq).mpr (Or.inr rfl)
  have hsq : x ^ 2 < high q ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have hinit : q + x ^ 2 < high q := by linarith
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [rankOne_trajectory_shift] using
    rankOne_trajectory_nonnegative_inside q (q + x ^ 2) hq0 hq (by positivity) hinit

private theorem rankOne_trajectory_boundary (q x : ℝ) (hq : 4 * q ≤ 1)
    (hx : |x| = high q) :
    Tendsto (trajectory q x) atTop (𝓝 (high q)) := by
  have hh := (rankOne_fixed_roots q (high q) hq).mpr (Or.inr rfl)
  have hs : x ^ 2 = high q ^ 2 := by rw [← sq_abs x, hx]
  have hinit : q + x ^ 2 = high q := by rw [hs, hh]
  have hconst : ∀ n, trajectory q (high q) n = high q := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change q + trajectory q (high q) n ^ 2 = high q
      rw [ih, hh]
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [rankOne_trajectory_shift, hinit, hconst] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => high q) atTop (𝓝 (high q)))

private theorem rankOne_trajectory_abs_bound (q x : ℝ)
    (hq0 : 0 ≤ q) (hq : 4 * q ≤ 1) (hx : |x| ≤ high q) (n : ℕ) :
    |trajectory q x n| ≤ high q := by
  have hh := (rankOne_fixed_roots q (high q) hq).mpr (Or.inr rfl)
  induction n with
  | zero => exact hx
  | succ n ih =>
    change |q + (trajectory q x n) ^ 2| ≤ high q
    rw [abs_of_nonneg (by positivity), ← hh]
    have hs := pow_le_pow_left₀ (abs_nonneg (trajectory q x n)) ih 2
    rw [sq_abs] at hs
    exact add_le_add_right hs q

private theorem rankOne_trajectory_necessary {q x z : ℝ} (hq0 : 0 ≤ q)
    (hz : Tendsto (trajectory q x) atTop (𝓝 z)) :
    4 * q ≤ 1 ∧ |x| ≤ high q := by
  have hzfix := rankOne_trajectory_fixed_limit hz
  have hq : 4 * q ≤ 1 := by nlinarith [sq_nonneg (z - 1 / 2)]
  refine ⟨hq, le_of_not_gt ?_⟩
  intro hx
  obtain ⟨_, hh0, hlh, _⟩ := rankOne_root_bounds q hq0 hq
  have hh := (rankOne_fixed_roots q (high q) hq).mpr (Or.inr rfl)
  have hsq : (high q) ^ 2 < x ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ hx hh0.le (by decide : (2 : ℕ) ≠ 0)
  have hinit : high q < q + x ^ 2 := by linarith
  have hinc : q + x ^ 2 ≤ q + (q + x ^ 2) ^ 2 := by
    rw [← sub_nonneg, rankOne_root_factor q (q + x ^ 2) hq]
    exact mul_nonneg (sub_nonneg.mpr (hlh.trans hinit.le)) (sub_nonneg.mpr hinit.le)
  have hmono := rankOne_trajectory_mono q (q + x ^ 2) hq0 (by positivity) hinc
  have hshift : Tendsto (trajectory q (q + x ^ 2)) atTop (𝓝 z) := by
    simpa only [rankOne_trajectory_shift] using (tendsto_add_atTop_iff_nat 1).2 hz
  have hzge : q + x ^ 2 ≤ z := ge_of_tendsto' hshift (fun n => hmono (Nat.zero_le n))
  have hzle : z ≤ high q := ((rankOne_fixed_roots q z hq).mp hzfix).elim
    (fun h => h ▸ hlh) (fun h => h.le)
  exact (not_lt_of_ge (hzge.trans hzle)) hinit

section MatrixRecurrence

variable {n : ℕ}

private theorem rankOne_outer_symm (a : Vec n) : (outer a).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact mul_comm _ _

private theorem rankOne_outer_mulVec (a s : Vec n) :
    outer a *ᵥ s = (a ⬝ᵥ s) • a := by
  rw [outer, vecMulVec_mulVec]
  ext i
  change a i * (a ⬝ᵥ s) = (a ⬝ᵥ s) * a i
  exact mul_comm _ _

private theorem rankOne_sandwich (s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    C * outer s * C = outer (C *ᵥ s) := by
  have hs := vecMul_transpose C s
  rw [hC.eq] at hs
  unfold outer
  rw [mul_vecMulVec, vecMulVec_mul, hs]

private theorem rankOne_step_shape (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C = -outer a - outer (C *ᵥ s) := by
  rw [step, rankOne_sandwich s hC]

private theorem rankOne_step_symm (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    (step a s C).IsSymm := by
  rw [rankOne_step_shape a s hC]
  exact (rankOne_outer_symm a).neg.sub (rankOne_outer_symm (C *ᵥ s))

private theorem rankOne_step_vec (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    step a s C *ᵥ s = -((a ⬝ᵥ s) • a) + state s C • (C *ᵥ s) := by
  rw [rankOne_step_shape a s hC, sub_mulVec, neg_mulVec,
    rankOne_outer_mulVec, rankOne_outer_mulVec, state, neg_smul, sub_eq_add_neg]

private theorem rankOne_step_state (a s : Vec n) {C : Mat n} (hC : C.IsSymm) :
    state s (step a s C) = (a ⬝ᵥ s)^2 + (state s C)^2 := by
  unfold state
  rw [rankOne_step_vec a s hC, add_dotProduct, neg_dotProduct,
    smul_dotProduct, smul_dotProduct, state]
  ring

private theorem rankOne_solvent_fixed (a s : Vec n) (C : Mat n) :
    Solvent a s C ↔ C.IsSymm ∧ C = step a s C := by
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    calc
      C = (C * outer s * C + C + outer a) + step a s C := by unfold step; abel
      _ = step a s C := by rw [he, zero_add]
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    calc
      C * outer s * C + C + outer a = C - step a s C := by unfold step; abel
      _ = 0 := sub_eq_zero.mpr he

private theorem rankOne_only_psd (a s : Vec n) (C : Mat n) :
    (Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0 := by
  constructor
  · rintro ⟨hsol, hpos⟩
    obtain ⟨hs, he⟩ := (rankOne_solvent_fixed a s C).mp hsol
    rw [rankOne_step_shape a s hs] at he
    have hzero (i : Fin n) : a i = 0 ∧ (C *ᵥ s) i = 0 := by
      have hi : C i i = -(a i * a i) - (C *ᵥ s) i * (C *ᵥ s) i :=
        congrArg (fun M : Mat n => M i i) he
      have hdiag : 0 ≤ C i i := hpos.diag_nonneg
      constructor <;> nlinarith [sq_nonneg (a i), sq_nonneg ((C *ᵥ s) i)]
    have ha : a = 0 := funext fun i => (hzero i).1
    have hu : C *ᵥ s = 0 := funext fun i => (hzero i).2
    refine ⟨ha, ?_⟩
    simpa [ha, hu, outer] using he
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Matrix.isSymm_zero, by simp [outer]⟩, Matrix.PosSemidef.zero⟩

private theorem rankOne_solvent_nonzero (a s : Vec n) (C : Mat n)
    (hb : (a ⬝ᵥ s) ≠ 0) :
    Solvent a s C ↔ 4 * (a ⬝ᵥ s)^2 ≤ 1 ∧
      (C = (-(low ((a ⬝ᵥ s)^2) / (a ⬝ᵥ s)^2)) • outer a ∨
       C = (-(high ((a ⬝ᵥ s)^2) / (a ⬝ᵥ s)^2)) • outer a) := by
  let b := a ⬝ᵥ s
  let q := b ^ 2
  let x := state s C
  change b ≠ 0 at hb
  change Solvent a s C ↔ 4*q ≤ 1 ∧
    (C = (-(low q / q)) • outer a ∨ C = (-(high q / q)) • outer a)
  constructor
  · intro hsol
    obtain ⟨hs, he⟩ := (rankOne_solvent_fixed a s C).mp hsol
    have hfix : q + x ^ 2 = x := (rankOne_step_state a s hs).symm.trans
      (congrArg (state s) he).symm
    have hq : 4 * q ≤ 1 := by nlinarith [sq_nonneg (x - 1/2)]
    have hx1 : x ≠ 1 := by
      intro hx
      have hqpos : 0 < q := sq_pos_of_ne_zero hb
      rw [hx] at hfix
      linarith
    have hcoeff : (1-x) * (x/b) = b := by
      field_simp [hb]
      change x * (1-x) = b^2
      change b^2 + x^2 = x at hfix
      linarith
    have hvec := congrArg (fun A : Mat n => A *ᵥ s) he
    rw [rankOne_step_vec a s hs] at hvec
    have hu (i : Fin n) : (C *ᵥ s) i = -(x/b) * a i := by
      have hi : (C *ᵥ s) i = -(b * a i) + x * (C *ᵥ s) i := congrFun hvec i
      have hcancel : (1-x) * ((C *ᵥ s) i + (x/b) * a i) = 0 := by
        calc
          _ = ((C *ᵥ s) i - x * (C *ᵥ s) i) + ((1-x) * (x/b)) * a i := by ring
          _ = 0 := by rw [hcoeff]; linarith
      have hzero := (mul_eq_zero.mp hcancel).resolve_left (sub_ne_zero.mpr (Ne.symm hx1))
      linarith
    have hscale : 1 + (x/b)^2 = x/q := by
      change 1 + (x/b)^2 = x/b^2
      field_simp [hb]
      change b^2 + x^2 = x at hfix
      nlinarith
    have hmat : C = (-(x/q)) • outer a := by
      rw [rankOne_step_shape a s hs] at he
      ext i j
      have hij : C i j = -(a i * a j) - (C *ᵥ s) i * (C *ᵥ s) j :=
        congrArg (fun A : Mat n => A i j) he
      change C i j = -(x/q) * (a i * a j)
      rw [hij, hu i, hu j, ← hscale]
      ring
    refine ⟨hq, ?_⟩
    rcases (rankOne_fixed_roots q x hq).mp hfix with hl | hh
    · exact Or.inl (hmat.trans (congrArg (fun z : ℝ => (-(z/q)) • outer a) hl))
    · exact Or.inr (hmat.trans (congrArg (fun z : ℝ => (-(z/q)) • outer a) hh))
  · rintro ⟨hq, hC⟩
    have hmake (z : ℝ) (hz : q + z^2 = z) (he : C = (-(z/q)) • outer a) :
        Solvent a s C := by
      have hs : C.IsSymm := he ▸ (rankOne_outer_symm a).smul (-(z/q))
      have hv : C *ᵥ s = (-(z/b)) • a := by
        rw [he, smul_mulVec, rankOne_outer_mulVec, smul_smul]
        change ((-(z/b^2)) * b) • a = (-(z/b)) • a
        congr 1
        field_simp [hb]
      have hscale : 1 + (z/b)^2 = z/q := by
        change 1 + (z/b)^2 = z/b^2
        field_simp [hb]
        change b^2 + z^2 = z at hz
        nlinarith
      refine (rankOne_solvent_fixed a s C).mpr ⟨hs, ?_⟩
      rw [rankOne_step_shape a s hs, hv, he]
      ext i j
      change -(z/q) * (a i * a j) = -(a i * a j) - (-(z/b) * a i) * (-(z/b) * a j)
      rw [← hscale]
      ring
    exact hC.elim (hmake _ ((rankOne_fixed_roots q _ hq).mpr (Or.inl rfl)))
      (hmake _ ((rankOne_fixed_roots q _ hq).mpr (Or.inr rfl)))

private theorem rankOne_solvent_zero (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s = 0) :
    Solvent a s C ↔ C = -outer a ∨
      ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v := by
  constructor
  · intro hsol
    obtain ⟨hs, he⟩ := (rankOne_solvent_fixed a s C).mp hsol
    have hx : state s C ^ 2 = state s C := by
      have h := (congrArg (state s) he).trans (rankOne_step_state a s hs)
      rwa [hb, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, eq_comm] at h
    have hcases : state s C = 0 ∨ state s C = 1 := by
      have hprod : state s C * (state s C - 1) = 0 := by nlinarith
      simpa only [mul_eq_zero, sub_eq_zero] using hprod
    rcases hcases with hz | ho
    · left
      have hv := congrArg (fun A : Mat n => A *ᵥ s) he
      rw [rankOne_step_vec a s hs, hb, hz] at hv
      simp only [zero_smul, neg_zero, add_zero] at hv
      rw [rankOne_step_shape a s hs, hv] at he
      simpa [outer] using he
    · right
      refine ⟨C *ᵥ s, ?_, he.trans (rankOne_step_shape a s hs)⟩
      unfold state at ho
      linarith
  · intro h
    rcases h with he | ⟨v, hv, he⟩
    · have hs : C.IsSymm := he ▸ (rankOne_outer_symm a).neg
      have hu : C *ᵥ s = 0 := by rw [he, neg_mulVec, rankOne_outer_mulVec, hb, zero_smul, neg_zero]
      refine (rankOne_solvent_fixed a s C).mpr ⟨hs, ?_⟩
      rw [rankOne_step_shape a s hs, hu]
      simpa [outer] using he
    · have hs : C.IsSymm := he ▸ (rankOne_outer_symm a).neg.sub (rankOne_outer_symm v)
      have hu : C *ᵥ s = v := by
        rw [he, sub_mulVec, neg_mulVec, rankOne_outer_mulVec, rankOne_outer_mulVec, hb, hv]
        simp
      refine (rankOne_solvent_fixed a s C).mpr ⟨hs, ?_⟩
      rw [rankOne_step_shape a s hs, hu]
      exact he

end MatrixRecurrence

section Orbit

variable {n : ℕ}

private theorem rankOne_orbit_symm (a s : Vec n) {C : Mat n} (hC : C.IsSymm) (k : ℕ) :
    (orbit a s C k).IsSymm := by
  induction k with
  | zero => exact hC
  | succ k ih => exact rankOne_step_symm a s ih

private theorem rankOne_orbit_succ (a s : Vec n) {C : Mat n} (hC : C.IsSymm) (k : ℕ) :
    orbit a s C (k+1) = -outer a - outer (orbit a s C k *ᵥ s) :=
  rankOne_step_shape a s (rankOne_orbit_symm a s hC k)

private theorem rankOne_orbit_state (a s : Vec n) {C : Mat n} (hC : C.IsSymm) (k : ℕ) :
    state s (orbit a s C k) = trajectory ((a ⬝ᵥ s)^2) (state s C) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change state s (step a s (orbit a s C k)) = (a ⬝ᵥ s)^2 +
      (trajectory ((a ⬝ᵥ s)^2) (state s C) k)^2
    rw [rankOne_step_state a s (rankOne_orbit_symm a s hC k), ih]

private theorem rankOne_decay {u : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hstep : ∀ k, |u (k+1)| ≤ c * |u k|) :
    Tendsto u atTop (𝓝 0) := by
  have hbound (k : ℕ) : |u k| ≤ c^k * |u 0| := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ c * |u k| := hstep k
        _ ≤ c * (c^k * |u 0|) := mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by rw [pow_succ]; ring
  have hlim : Tendsto (fun k : ℕ => c^k * |u 0|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => |u 0|) atTop (𝓝 |u 0|))
  exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hbound k) hlim

private theorem rankOne_orbit_matrix_limit (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (v : Vec n) (hv : ∀ i, Tendsto (fun k => (orbit a s C k *ᵥ s) i) atTop (𝓝 (v i))) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a - outer v)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => -(a i * a j)) atTop
    (𝓝 (-(a i * a j)))).sub ((hv i).mul (hv j))
  have he (k : ℕ) : orbit a s C (k+1) i j =
      -(a i * a j) - (orbit a s C k *ᵥ s) i * (orbit a s C k *ᵥ s) j :=
    congrArg (fun A : Mat n => A i j) (rankOne_orbit_succ a s hC k)
  simpa only [he, Matrix.sub_apply, Matrix.neg_apply, outer, vecMulVec_apply] using hh

private theorem rankOne_orbit_selected (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hb : (a ⬝ᵥ s) ≠ 0) (hq : 4 * (a ⬝ᵥ s)^2 ≤ 1) (hx : |state s C| ≤ high ((a ⬝ᵥ s)^2)) :
    let q := (a ⬝ᵥ s)^2
    let z := if |state s C| = high q then high q else low q
    Tendsto (orbit a s C) atTop (𝓝 ((-z/q) • outer a)) := by
  let b := a ⬝ᵥ s
  let q := b ^ 2
  let z := if |state s C| = high q then high q else low q
  let x : ℕ → ℝ := fun k => state s (orbit a s C k)
  let u : ℕ → Vec n := fun k => orbit a s C k *ᵥ s
  let err (k : ℕ) (i : Fin n) := u k i + x k / b * a i
  change b ≠ 0 at hb
  change 4*q ≤ 1 at hq
  change |state s C| ≤ high q at hx
  change Tendsto (orbit a s C) atTop (𝓝 ((-z/q) • outer a))
  have hqpos : 0 < q := sq_pos_of_ne_zero hb
  obtain ⟨hl0, hh0, _, hh1⟩ := rankOne_root_bounds q hqpos.le hq
  have hhLt : high q < 1 := by
    have hprod := rankOne_root_product q hq
    have hlne : low q ≠ 0 := by
      intro hh
      rw [hh, zero_mul] at hprod
      exact hqpos.ne' hprod.symm
    have hlpos : 0 < low q := lt_of_le_of_ne hl0 (Ne.symm hlne)
    linarith [rankOne_root_sum q]
  have hX : Tendsto x atTop (𝓝 z) := by
    by_cases he : |state s C| = high q
    · simpa only [x, z, he, if_pos, rankOne_orbit_state a s hC] using
        rankOne_trajectory_boundary q (state s C) hq he
    · simpa only [x, z, if_neg he, rankOne_orbit_state a s hC] using
        rankOne_trajectory_inside q (state s C) hqpos.le hq (lt_of_le_of_ne hx he)
  have hbound (k : ℕ) : |x k| ≤ high q := by
    simpa only [x, rankOne_orbit_state a s hC] using
      rankOne_trajectory_abs_bound q (state s C) hqpos.le hq hx k
  have hstepX (k : ℕ) : x (k+1) = q + (x k)^2 :=
    rankOne_step_state a s (rankOne_orbit_symm a s hC k)
  have hstepU (k : ℕ) : u (k+1) = -(b • a) + x k • u k :=
    rankOne_step_vec a s (rankOne_orbit_symm a s hC k)
  have hstepE (k : ℕ) (i : Fin n) : err (k+1) i = x k * err k i := by
    change u (k+1) i + (x (k+1) / b) * a i = x k * (u k i + (x k / b) * a i)
    rw [hstepX, hstepU]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [q]
    field_simp [hb]
    ring
  have hu (i : Fin n) :
      Tendsto (fun k => u k i) atTop (𝓝 ((-(z/b)) * a i)) := by
    have he : Tendsto (fun k => err k i) atTop (𝓝 0) := by
      apply rankOne_decay hh0.le hhLt
      intro k
      rw [hstepE, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound k) (abs_nonneg _)
    have hpart : Tendsto (fun k => (x k / b) * a i) atTop (𝓝 ((z/b)*a i)) :=
      (hX.div_const b).mul tendsto_const_nhds
    have hsub := he.sub hpart
    simpa only [err, add_sub_cancel_right, zero_sub, neg_mul] using hsub
  have hmat := rankOne_orbit_matrix_limit a s hC ((-(z/b)) • a) hu
  have hzfix := rankOne_trajectory_fixed_limit
    (show Tendsto (trajectory q (state s C)) atTop (𝓝 z) by
      simpa only [x, rankOne_orbit_state a s hC] using hX)
  have hcoef : 1 + (z/b)^2 = z/q := by
    change 1 + (z/b)^2 = z/b^2
    field_simp [hb]
    change b^2 + z^2 = z at hzfix
    nlinarith
  have heq : -outer a - outer ((-(z/b)) • a) = (-z/q) • outer a := by
    ext i j
    change -(a i * a j) - (-(z/b) * a i) * (-(z/b) * a j) = (-z/q) * (a i * a j)
    rw [neg_div, ← hcoef]
    ring
  rwa [heq] at hmat

private theorem rankOne_orbit_zero_inside (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| < 1) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a)) := by
  let x : ℕ → ℝ := fun k => state s (orbit a s C k)
  let u : ℕ → Vec n := fun k => orbit a s C k *ᵥ s
  let c := |state s C|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hstepX (k : ℕ) : x (k+1) = (x k)^2 := by
    simpa only [x, orbit, hb, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      rankOne_step_state a s (rankOne_orbit_symm a s hC k)
  have hstepU (k : ℕ) : u (k+1) = x k • u k := by
    simpa only [u, x, orbit, hb, zero_smul, neg_zero, zero_add] using
      rankOne_step_vec a s (rankOne_orbit_symm a s hC k)
  have hbound (k : ℕ) : |x k| ≤ c := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hstepX, abs_of_nonneg (sq_nonneg _) , ← sq_abs]
      have hs := pow_le_pow_left₀ (abs_nonneg (x k)) ih 2
      exact hs.trans (by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hx.le)])
  have hu (i : Fin n) : Tendsto (fun k => u k i) atTop (𝓝 0) := by
    apply rankOne_decay hc0 hx
    intro k
    rw [hstepU, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound k) (abs_nonneg _)
  have hmat := rankOne_orbit_matrix_limit a s hC 0 hu
  simpa [outer] using hmat

private theorem rankOne_orbit_zero_boundary (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hb : a ⬝ᵥ s = 0) (hx : |state s C| = 1) (k : ℕ) :
    orbit a s C (k+1) = -outer a - outer (C *ᵥ s) := by
  let x : ℕ → ℝ := fun k => state s (orbit a s C k)
  let u : ℕ → Vec n := fun k => orbit a s C k *ᵥ s
  have hstepX (j : ℕ) : x (j+1) = (x j)^2 := by
    simpa only [x, orbit, hb, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      rankOne_step_state a s (rankOne_orbit_symm a s hC j)
  have hstepU (j : ℕ) : u (j+1) = x j • u j := by
    simpa only [u, x, orbit, hb, zero_smul, neg_zero, zero_add] using
      rankOne_step_vec a s (rankOne_orbit_symm a s hC j)
  have hbound (j : ℕ) : |x j| = 1 := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [hstepX, abs_of_nonneg (sq_nonneg _), ← sq_abs, ih, one_pow]
  have hout (j : ℕ) : outer (u j) = outer (u 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [hstepU, ← ih]
      ext i l
      change (x j * u j i) * (x j * u j l) = u j i * u j l
      have he : (x j)^2 = 1 := by rw [← sq_abs, hbound, one_pow]
      linear_combination (u j i * u j l) * he
  rw [rankOne_orbit_succ a s hC k]
  exact congrArg (fun M : Mat n => -outer a - M) (hout k)

end Orbit

section Limits

variable {n : ℕ}

private theorem rankOne_orbit_necessary (a s : Vec n) {C B : Mat n}
    (hC : C.IsSymm) (hB : Tendsto (orbit a s C) atTop (𝓝 B)) :
    4 * (a ⬝ᵥ s)^2 ≤ 1 ∧ |state s C| ≤ high ((a ⬝ᵥ s)^2) := by
  have hc : Continuous (state s : Mat n → ℝ) := by
    unfold state
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have ht : Tendsto (fun k => state s (orbit a s C k)) atTop (𝓝 (state s B)) :=
    (hc.tendsto B).comp hB
  exact rankOne_trajectory_necessary (sq_nonneg (a ⬝ᵥ s))
    (by simpa only [rankOne_orbit_state a s hC] using ht)

private theorem rankOne_orbit_sufficient (a s : Vec n) {C : Mat n} (hC : C.IsSymm)
    (hq : 4 * (a ⬝ᵥ s)^2 ≤ 1) (hx : |state s C| ≤ high ((a ⬝ᵥ s)^2)) :
    ∃ B : Mat n, Tendsto (orbit a s C) atTop (𝓝 B) := by
  by_cases hb : a ⬝ᵥ s = 0
  · have hx1 : |state s C| ≤ 1 := by simpa [hb, high] using hx
    rcases lt_or_eq_of_le hx1 with hh | hh
    · exact ⟨_, rankOne_orbit_zero_inside a s hC hb hh⟩
    · refine ⟨-outer a - outer (C *ᵥ s), (tendsto_add_atTop_iff_nat 1).1 ?_⟩
      simpa only [rankOne_orbit_zero_boundary a s hC hb hh] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => -outer a - outer (C *ᵥ s)) atTop
          (𝓝 (-outer a - outer (C *ᵥ s))))
  · exact ⟨_, rankOne_orbit_selected a s hC hb hq hx⟩

private theorem rankOne_from_zero_limit (a s : Vec n) (hq : 4 * (a ⬝ᵥ s)^2 ≤ 1) :
    Tendsto (orbit a s 0) atTop (𝓝 ((-smallRoot ((a ⬝ᵥ s)^2)) • outer a)) := by
  have h0 : state s (0 : Mat n) = 0 := by simp [state]
  by_cases hb : a ⬝ᵥ s = 0
  · have hlim := rankOne_orbit_zero_inside a s Matrix.isSymm_zero hb (by simp [h0])
    have hsmall : smallRoot ((a ⬝ᵥ s)^2) = 1 := by norm_num [hb, smallRoot]
    simpa [hsmall] using hlim
  · let q := (a ⬝ᵥ s)^2
    change 4*q ≤ 1 at hq
    obtain ⟨_, hhi, _, _⟩ := rankOne_root_bounds q (sq_nonneg _) hq
    have habs : |state s (0 : Mat n)| ≤ high q := by simpa only [h0, abs_zero] using hhi.le
    have hne : |state s (0 : Mat n)| ≠ high q := by simpa only [h0, abs_zero] using hhi.ne
    have hlim := rankOne_orbit_selected a s Matrix.isSymm_zero hb hq habs
    have hroot : low q / q = smallRoot q := by
      have hqne : q ≠ 0 := pow_ne_zero 2 hb
      have hp := rankOne_root_product q hq
      have hl : low q ≠ 0 := by
        intro he
        rw [he, zero_mul] at hp
        exact hqne hp.symm
      have hd : 1 + Real.sqrt (1-4*q) = 2 * high q := by unfold high; ring
      calc
        low q / q = low q / (low q * high q) := congrArg (fun z : ℝ => low q / z) hp.symm
        _ = 1 / high q := by field_simp [hl, hhi.ne']
        _ = smallRoot q := by rw [smallRoot, hd]; field_simp [hhi.ne']
    change Tendsto (orbit a s 0) atTop
      (𝓝 ((-(if |state s (0 : Mat n)| = high q then high q else low q)/q) • outer a)) at hlim
    rwa [if_neg hne, neg_div, hroot] at hlim

private theorem rankOne_from_zero_diverges (a s : Vec n) (hq : 1 < 4 * (a ⬝ᵥ s)^2) :
    ∃ i : Fin n, Tendsto (fun k => orbit a s 0 k i i) atTop atBot := by
  let b := a ⬝ᵥ s
  let q := b^2
  let x : ℕ → ℝ := fun k => state s (orbit a s 0 k)
  let u : ℕ → Vec n := fun k => orbit a s 0 k *ᵥ s
  change 1 < 4*q at hq
  have hb : b ≠ 0 := by
    intro h
    exact (not_lt_of_ge zero_le_one) (by simpa [q, h] using hq)
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! h
    have he : a = 0 := funext h
    exact hb (by simp [b, he])
  obtain ⟨i, hi⟩ := ha
  have h0 : x 0 = 0 := by simp [x, orbit, state]
  have hstepX (k : ℕ) : x (k+1) = q + (x k)^2 :=
    rankOne_step_state a s (rankOne_orbit_symm a s Matrix.isSymm_zero k)
  have hstepU (k : ℕ) : u (k+1) = -(b • a) + x k • u k :=
    rankOne_step_vec a s (rankOne_orbit_symm a s Matrix.isSymm_zero k)
  have hu (k : ℕ) : u k = (-(x k/b)) • a := by
    induction k with
    | zero => simp [h0, u, orbit]
    | succ k ih =>
      rw [hstepU, hstepX, ih]
      ext j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [q]
      field_simp [hb]
      ring
  have hgrowth (k : ℕ) : (k : ℝ) * (q - 1/4) ≤ x k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [hstepX, Nat.cast_succ]
      nlinarith [sq_nonneg (x k - 1/2)]
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_mono hgrowth
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by linarith : 0 < q - 1/4))
  have hfactor : 0 < (a i/b)^2 := sq_pos_of_ne_zero (div_ne_zero hi hb)
  have hsquare : Tendsto (fun k => (u k i)^2) atTop atTop := by
    have hp : Tendsto (fun k => (x k)^2) atTop atTop := by
      simpa only [pow_two] using hX.atTop_mul_atTop₀ hX
    have hg : Tendsto (fun k => (a i/b)^2 * (x k)^2) atTop atTop :=
      hp.const_mul_atTop hfactor
    have he (k : ℕ) : (u k i)^2 = (a i/b)^2 * (x k)^2 := by
      rw [hu]
      change (-(x k/b)*a i)^2 = (a i/b)^2 * (x k)^2
      ring
    simpa only [he] using hg
  refine ⟨i, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  have he (k : ℕ) : orbit a s 0 (k+1) i i = -(a i)^2 - (u k i)^2 := by
    rw [rankOne_orbit_succ a s Matrix.isSymm_zero]
    change -(a i * a i) - u k i * u k i = -(a i)^2 - (u k i)^2
    ring
  have hneg : Tendsto (fun k => -(u k i)^2) atTop atBot := tendsto_neg_atTop_atBot.comp hsquare
  simpa only [he, sub_eq_add_neg, add_comm] using
    tendsto_atBot_add_const_right _ (-(a i)^2) hneg

end Limits

/-- The rank-one update reduces to a scalar quadratic map and a transverse
component whose norm decays geometrically inside the convergence region. -/
theorem OMA.solution : type_of% @OMA.S_mo_287956.main := by
  intro n a s C
  dsimp only
  refine ⟨rankOne_only_psd a s C, rankOne_solvent_nonzero a s C,
    rankOne_solvent_zero a s C, ?_, rankOne_orbit_selected a s,
    rankOne_orbit_zero_inside a s, rankOne_orbit_zero_boundary a s,
    rankOne_from_zero_limit a s, rankOne_from_zero_diverges a s⟩
  intro hs
  exact ⟨fun ⟨_, hB⟩ => rankOne_orbit_necessary a s hs hB,
    fun ⟨hq, hx⟩ => rankOne_orbit_sufficient a s hs hq hx⟩
