import OMAStatements.S_mo_488750

/-!
Replace the shifted prime sum by the divisor sum over all integers
up to the shifted cutoff. The latter counts pairs of factors and is
bounded by the cutoff times a harmonic sum.

Source: https://mathoverflow.net/questions/488750
-/

namespace OMA.S_mo_488750

open Finset
open scoped BigOperators

private theorem two_pow_prime_count_le (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpos : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  omega

private theorem sum_divisor_counts (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.divisors.card) =
      ∑ a ∈ Finset.Icc 1 N, N / a := by
  let left : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma Nat.divisors
  let right : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 N).sigma (fun a => Finset.Icc 1 (N / a))
  have counts : left.card = right.card := by
    refine Finset.card_bij' (fun x _ => ⟨x.2, x.1 / x.2⟩)
      (fun y _ => ⟨y.1 * y.2, y.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, a⟩ ha
      simp only [left, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at ha
      have hn : 0 < n := by omega
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.2.1 hn
      have han : a ≤ n := Nat.le_of_dvd hn ha.2.1
      simp only [right, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨ha0, han.trans ha.1.2⟩, Nat.div_pos han ha0, Nat.div_le_div_right ha.1.2⟩
    · rintro ⟨a, b⟩ hb
      simp only [right, Finset.mem_sigma, Finset.mem_Icc] at hb
      have hab : 0 < a * b := Nat.mul_pos hb.1.1 hb.2.1
      have hN : a * b ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hb.1.1).mp hb.2.2
      simp only [left, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab, hN⟩, dvd_mul_right a b, hab.ne'⟩
    · rintro ⟨n, a⟩ ha
      simp only [left, Finset.mem_sigma, Nat.mem_divisors] at ha
      have h : a * (n / a) = n := by
        rw [mul_comm, Nat.div_mul_cancel ha.2.1]
      simp only [h]
    · rintro ⟨a, b⟩ hb
      simp only [right, Finset.mem_sigma, Finset.mem_Icc] at hb
      have h : (a * b) / a = b := by
        rw [mul_comm, Nat.mul_div_cancel _ hb.1.1]
      simp only [h]
  simp only [left, right, Finset.card_sigma] at counts
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using counts

private theorem divisor_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log N) := by
  have hEq :
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) =
        ∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) := by
    exact_mod_cast sum_divisor_counts N
  rw [hEq]
  calc
    (∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ)) ≤
        ∑ a ∈ Finset.Icc 1 N, ((N : ℝ) / a) :=
      Finset.sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Finset.mul_sum, div_eq_mul_inv]
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)

private theorem prove_claim : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  let N := ⌊x⌋₊ + 2
  let P := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  change (∑ p ∈ P, (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) *
    Real.log p) ≤ Real.sqrt N * Real.log x * N * (1 + Real.log N)
  have hpx (p : ℕ) (hp : p ∈ P) : p ≤ ⌊x⌋₊ :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hC : 0 ≤ Real.sqrt N * Real.log x := mul_nonneg (Real.sqrt_nonneg _) hlog
  calc
    (∑ p ∈ P, (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) *
        Real.log p) ≤
        ∑ p ∈ P, ((p + 2).divisors.card : ℝ) * (Real.sqrt N * Real.log x) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp₂ : p + 2 ≤ N := Nat.add_le_add_right (hpx p hp) 2
      have hroot : Real.sqrt (p + 2) ≤ Real.sqrt N :=
        Real.sqrt_le_sqrt (by exact_mod_cast hp₂)
      have hpcast : (p : ℝ) ≤ x :=
        (by exact_mod_cast hpx p hp : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have logp : Real.log p ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hpprime.pos) hpcast
      have hnp : 0 ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
      have hcard : (2 : ℝ) ^ (p + 2).primeFactors.card ≤ ((p + 2).divisors.card : ℝ) := by
        exact_mod_cast two_pow_prime_count_le (p + 2) (by omega)
      rw [mul_assoc]
      exact mul_le_mul hcard (mul_le_mul hroot logp hnp (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hnp) (Nat.cast_nonneg _)
    _ = ∑ n ∈ P.image (fun p => p + 2),
        (n.divisors.card : ℝ) * (Real.sqrt N * Real.log x) := by
      rw [Finset.sum_image]
      intro p _ q _ heq
      exact Nat.add_right_cancel heq
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) * (Real.sqrt N * Real.log x) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (hpx p hp) 2⟩
      · intro n _ _
        exact mul_nonneg (Nat.cast_nonneg _) hC
    _ = (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) * (Real.sqrt N * Real.log x) := by
      rw [Finset.sum_mul]
    _ ≤ (N : ℝ) * (1 + Real.log N) * (Real.sqrt N * Real.log x) :=
      mul_le_mul_of_nonneg_right (divisor_sum_le N) hC
    _ = Real.sqrt N * Real.log x * N * (1 + Real.log N) := by ring

end OMA.S_mo_488750

theorem OMA.solution : type_of% @OMA.S_mo_488750.main :=
  OMA.S_mo_488750.prove_claim
