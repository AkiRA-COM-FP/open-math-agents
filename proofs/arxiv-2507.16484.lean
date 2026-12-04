import OMAStatements.S_arxiv_2507_16484

open OMA.S_arxiv_2507_16484
open Matrix

private theorem diagonal_four : diagonalOffset 4 = 3 := by decide +kernel

private theorem diagonal_three : diagonalOffset 3 = 2 := by decide +kernel

private theorem dot_four (x y : Vec) :
    dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [dot, Fin.sum_univ_succ, add_assoc]

private theorem abs_product {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_square_bound {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a]
  exact (sq_le_sq₀ (abs_nonneg a) ((abs_nonneg a).trans h)).2 h

private theorem selected_coordinates {t l : ℝ} {x : Vec} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    (he : eig t x l) (hn : dot x x = 1)
    (hgood : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot (lift x) (lift x)) :
    |x 0| ≤ 1 / 1000 ∧ |x 1| ≤ 1 / 4 ∧ |x 2| ≤ 1 / 4 ∧
      3 / 4 ≤ |x 3| ∧ 1 / 2 ≤ |x 1 + x 3| := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    rw [dot_four] at hn
    linear_combination hn
  have h0s : x 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h1s : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2s : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  have h3s : x 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h0a : |x 0| ≤ 1 := abs_le_of_sq_le_sq (by simpa using h0s) zero_le_one
  have h1a : |x 1| ≤ 1 := abs_le_of_sq_le_sq (by simpa using h1s) zero_le_one
  have h2a : |x 2| ≤ 1 := abs_le_of_sq_le_sq (by simpa using h2s) zero_le_one
  have h3a : |x 3| ≤ 1 := abs_le_of_sq_le_sq (by simpa using h3s) zero_le_one
  have h13a : |x 1 + x 3| ≤ 2 := by linarith [abs_add_le (x 1) (x 3)]
  have htA : |t| ≤ 1 / 10000 := by simpa [abs_of_nonneg ht] using ht'
  have htail : dot (tail t) (lift x) = 2 * x 0 + t * (x 1 + x 3) := by
    norm_num [dot_four, tail, lift, diagonal_four, diagonal_three]
    change 2 * x 0 + t * (x 1 + x 3) + 0 * x 2 + 0 * 0 = _
    ring
  have hlift : dot (lift x) (lift x) ≤ 6 := by
    simp only [dot_four, lift]
    change x 0 * x 0 + (x 1 + x 3) * (x 1 + x 3) + x 2 * x 2 + 0 * 0 ≤ 6
    nlinarith [abs_square_bound h13a]
  have hta : |2 * x 0 + t * (x 1 + x 3)| ≤ 1 / 1000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [htail] at hgood
    nlinarith
  have hnarrow : |x 0| ≤ 1 / 1000 := by
    have hb := abs_product htA h13a
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp hta
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  norm_num [eig, diagonal_four, diagonal_three] at he
  rcases he with ⟨eq0, eq1, eq2, eq3⟩
  have rayleigh :
      4 * (x 0 * x 1) + 4 * (x 0 * x 2) + (1 + 3 * t) * x 1 ^ 2 - x 2 ^ 2 +
        2 * (t * (x 1 * x 3)) + (1 + 2 * t) * x 3 ^ 2 = l := by
    linear_combination x 0 * eq0 + x 1 * eq1 + x 2 * eq2 + x 3 * eq3 + l * hnorm
  have h01 := abs_le.mp (abs_product h0a h1a)
  have h02 := abs_le.mp (abs_product h0a h2a)
  have h13 := abs_product h1a h3a
  have hcross := abs_le.mp (abs_product htA h13)
  have hb1 : |(1 + 3 * t) * x 1 ^ 2| ≤ 2 * 1 := by
    apply abs_product
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [abs_of_nonneg (sq_nonneg (x 1))] using h1s
  have hb3 : |(1 + 2 * t) * x 3 ^ 2| ≤ 2 * 1 := by
    apply abs_product
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [abs_of_nonneg (sq_nonneg (x 3))] using h3s
  have hl : |l| ≤ 16 := by
    obtain ⟨ha, hb⟩ := abs_le.mp hb1
    obtain ⟨hc, hd⟩ := abs_le.mp hb3
    rcases h01 with ⟨h01lo, h01hi⟩
    rcases h02 with ⟨h02lo, h02hi⟩
    rcases hcross with ⟨hxlo, hxhi⟩
    exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (x 2)]⟩
  have hsum : |x 1 + x 2| ≤ 1 / 100 := by
    have hh := abs_product hl hnarrow
    rw [← eq0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    linarith
  have hdiff_eq : x 1 - x 2 = l * (x 1 + x 2) - 4 * x 0 - 3 * (t * x 1) - t * x 3 := by
    linear_combination eq1 + eq2
  have hdiff : |x 1 - x 2| ≤ 1 / 5 := by
    obtain ⟨ha, hb⟩ := abs_le.mp (abs_product hl hsum)
    obtain ⟨hc, hd⟩ := abs_le.mp (abs_product htA h1a)
    obtain ⟨he, hf⟩ := abs_le.mp (abs_product htA h3a)
    obtain ⟨hg, hh⟩ := abs_le.mp hnarrow
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs1 : |x 1| ≤ 1 / 4 := by
    obtain ⟨hm, hp⟩ := abs_le.mp hsum
    obtain ⟨hd, hu⟩ := abs_le.mp hdiff
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs2 : |x 2| ≤ 1 / 4 := by
    obtain ⟨hm, hp⟩ := abs_le.mp hsum
    obtain ⟨hd, hu⟩ := abs_le.mp hdiff
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs3 : 3 / 4 ≤ |x 3| := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (abs_nonneg _)).1
    rw [sq_abs]
    nlinarith [abs_square_bound hnarrow, abs_square_bound hs1, abs_square_bound hs2]
  refine ⟨hnarrow, hs1, hs2, hs3, ?_⟩
  have htriangle := abs_add_le (x 1 + x 3) (-x 1)
  rw [show x 1 + x 3 + -x 1 = x 3 by ring, abs_neg] at htriangle
  linarith

private theorem no_selection {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    (s : Fin 4 → Vec) (l : Fin 4 → ℝ) (he : ∀ i, eig t (s i) (l i))
    (ho : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0) :
    ¬ ∃ I : Finset (Fin 4), within t (1 / 10000) s I := by
  classical
  rintro ⟨I, hI⟩
  let S : Set Vec := lift '' (s '' (I : Set (Fin 4)))
  change (∀ v ∈ Submodule.span ℝ S,
      dot (tail t) v ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot v v) ∧
    (∃ v ∈ Submodule.span ℝ S, dot (v - current) (v - current) ≤ (1 / 10000 : ℝ) ^ 2) at hI
  obtain ⟨hbound, v, hv, hd⟩ := hI
  have hsmall (i) (hi : i ∈ I) :
      |s i 0| ≤ 1 / 1000 ∧ |s i 1| ≤ 1 / 4 ∧ |s i 2| ≤ 1 / 4 ∧
        3 / 4 ≤ |s i 3| ∧ 1 / 2 ≤ |s i 1 + s i 3| := by
    have hmem : lift (s i) ∈ Submodule.span ℝ S :=
      Submodule.subset_span ⟨s i, ⟨i, hi, rfl⟩, rfl⟩
    exact selected_coordinates ht ht' (he i) (by simpa using ho i i) (hbound _ hmem)
  have unique (i j) (hi : i ∈ I) (hj : j ∈ I) : i = j := by
    by_contra hne
    obtain ⟨hi0, hi1, hi2, hi3, _⟩ := hsmall i hi
    obtain ⟨hj0, hj1, hj2, hj3, _⟩ := hsmall j hj
    have h0 := abs_product hi0 hj0
    have h1 := abs_product hi1 hj1
    have h2 := abs_product hi2 hj2
    have h3 : (3 / 4 : ℝ) ^ 2 ≤ |s i 3 * s j 3| := by
      rw [abs_mul, pow_two]
      exact mul_le_mul hi3 hj3 (by norm_num) (abs_nonneg _)
    have horth := ho i j
    rw [if_neg hne, dot_four] at horth
    have hlast : s i 3 * s j 3 = -(s i 0 * s j 0 + s i 1 * s j 1 + s i 2 * s j 2) := by
      linarith
    rw [hlast, abs_neg] at h3
    have ht₁ := abs_add_le (s i 0 * s j 0 + s i 1 * s j 1) (s i 2 * s j 2)
    have ht₂ := abs_add_le (s i 0 * s j 0) (s i 1 * s j 1)
    linarith
  have hd_sq :
      v 0 ^ 2 + v 1 ^ 2 + (v 2 - 1) ^ 2 + v 3 ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
    rw [dot_four] at hd
    change (v 0 - 0) * (v 0 - 0) + (v 1 - 0) * (v 1 - 0) +
      (v 2 - 1) * (v 2 - 1) + (v 3 - 0) * (v 3 - 0) ≤ _ at hd
    simp only [sub_zero, ← sq] at hd
    exact hd
  have hclose1 : |v 1| ≤ 1 / 10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2 - 1), sq_nonneg (v 3)]
  have hclose2 : |v 2 - 1| ≤ 1 / 10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3)]
  by_cases hn : I.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have hs : S ⊆ {lift (s i)} := by
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [unique j i hj hi]
      simp
    have hv' : v ∈ Submodule.span ℝ {lift (s i)} := Submodule.span_mono hs hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv'
    have hae (j : Fin 4) : (a • lift (s i)) j = v j := congrFun ha j
    have ha1 : a * (s i 1 + s i 3) = v 1 := hae 1
    have ha2 : a * s i 2 = v 2 := hae 2
    obtain ⟨_, _, hp, _, hs13⟩ := hsmall i hi
    have hab : |a| * (1 / 2) ≤ |v 1| := by
      rw [← ha1, abs_mul]
      exact mul_le_mul_of_nonneg_left hs13 (abs_nonneg _)
    have ha' : |a| ≤ 1 / 5000 := by linarith
    have h2 := abs_product ha' hp
    rw [ha2] at h2
    obtain ⟨_, hh⟩ := abs_le.mp h2
    obtain ⟨hc, _⟩ := abs_le.mp hclose2
    linarith
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hs : S = ∅ := by simp [S, hempty]
    rw [hs, Submodule.span_empty] at hv
    have hv0 : v = 0 := by simpa using hv
    rw [hv0] at hclose2
    norm_num at hclose2

private def ritz_matrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

private theorem ritz_eigenbasis (t : ℝ) :
    ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig t (s i) (l i)) ∧
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) := by
  have hm : (ritz_matrix t).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let s : Fin 4 → Vec := fun i => ⇑(hm.eigenvectorBasis i)
  let l := hm.eigenvalues
  refine ⟨s, l, ?_, ?_⟩
  · intro i
    have hform : ritz_matrix t *ᵥ s i = l i • s i := hm.mulVec_eigenvectorBasis i
    have h0 := congrFun hform (0 : Fin 4)
    have h1 := congrFun hform (1 : Fin 4)
    have h2 := congrFun hform (2 : Fin 4)
    have h3 := congrFun hform (3 : Fin 4)
    change 0 * s i 0 + (2 * s i 1 + (2 * s i 2 + (0 * s i 3 + 0))) = l i * s i 0 at h0
    change 2 * s i 0 + ((1 + 3 * t) * s i 1 + (0 * s i 2 + (t * s i 3 + 0))) =
      l i * s i 1 at h1
    change 2 * s i 0 + (0 * s i 1 + ((-1) * s i 2 + (0 * s i 3 + 0))) = l i * s i 2 at h2
    change 0 * s i 0 + (t * s i 1 + (0 * s i 2 + ((1 + 2 * t) * s i 3 + 0))) =
      l i * s i 3 at h3
    norm_num [eig, diagonal_four, diagonal_three]
    exact ⟨by linear_combination h0, by linear_combination h1,
      by linear_combination h2, by linear_combination h3⟩
  · intro i j
    have h := (orthonormal_iff_ite.mp (hm.eigenvectorBasis.orthonormal)) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dot, dotProduct, s, eq_comm] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  rintro ⟨m₀, h⟩
  let m := max 14 m₀
  let t : ℝ := (1 / 2) ^ m
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 / 10000 := by
    calc
      t ≤ (1 / 2 : ℝ) ^ (14 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left 14 m₀)
      _ ≤ 1 / 10000 := by norm_num
  obtain ⟨s, l, he, ho⟩ := ritz_eigenbasis t
  exact no_selection ht ht' s l he ho (h m le_rfl s l he ho)
