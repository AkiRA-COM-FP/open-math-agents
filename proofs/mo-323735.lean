import OMAStatements.S_mo_323735

open Finset
open OMA.S_mo_323735

namespace OMA.S_mo_323735
namespace Proof

private theorem stages_equiv {m n k : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (f : Fin m → Fin n) : Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · intro hf i
    refine ⟨hf.2.1 i, ?_, fun j _ key => ⟨hf.2.2 j i key, hf.2.2 i j key⟩⟩
    intro j hj he
    exact (ne_of_lt hj) (hf.1 he)
  · intro hf
    refine ⟨?_, fun i => (hf i).1, ?_⟩
    · intro i j he
      rcases lt_trichotomy i j with hij | heq | hji
      · exact False.elim ((hf j).2.1 i hij he)
      · exact heq
      · exact False.elim ((hf i).2.1 j hji he.symm)
    · intro i j key
      rcases le_total i j with hij | hji
      · exact ((hf j).2.2 i hij key).1
      · exact ((hf i).2.2 j hji key).2

private theorem in_pool {m n k : ℕ} {p : LogGraph m k} {h : LogGraph n k}
    {f : Fin m → Fin n} (hf : Embeds p h f) (i : Fin m) (s : Probe m k)
    (hs : justified p i s) : f i ∈ pool p h f i s := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1 i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key =>
      exact lt_of_lt_of_le hs (hf.2.2 i i key)
  | fromEarlier j key =>
      exact lt_of_lt_of_le hs.2 (hf.2.2 j i key)
  | toEarlier j key =>
      exact lt_of_lt_of_le hs.2 (hf.2.2 i j key)

private theorem traces_disjoint {m n d : ℕ} {pick : Picker m n d}
    (hc : Causal pick) {f g : Fin m → Fin n} (hne : f ≠ g) :
    Disjoint (traces pick f) (traces pick g) := by
  classical
  have hdiff : ∃ i, f i ≠ g i := by
    by_contra! he
    exact hne (funext he)
  let I := Finset.univ.filter fun i => f i ≠ g i
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := hdiff
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := I.min' hI
  have hi : f i ≠ g i := (Finset.mem_filter.mp (Finset.min'_mem I hI)).2
  have hpre : ∀ j, j < i → f j = g j := by
    intro j hj
    by_contra hj'
    have hmem : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
    exact (not_le_of_gt hj) (Finset.min'_le I j hmem)
  refine Finset.disjoint_left.mpr ?_
  intro z hzf hzg
  have hf := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzf i)).2
  have hg := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzg i)).2
  exact hi (Option.some.inj (hf.symm.trans ((hc f g i hpre (z i)).trans hg)))

private theorem count_bounds {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick) (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (hcap : ∀ f i, (pool p h f i (select f i)).card ≤ cap i) :
    (∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i) ∧
    (∀ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m) ∧
    (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card*d^m ∧
    (embeddings p h).card*d^m ≤ ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i) := by
  classical
  have hcount (f : Fin m → Fin n) (hf : f ∈ embeddings p h) :
      (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m := by
    have hf' : Embeds p h f := (Finset.mem_filter.mp hf).2
    rw [traces, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    have he (i : Fin m) : (tickets pick f i).card * (pool p h f i (select f i)).card = d :=
      huniform f i (f i) (in_pool hf' i (select f i) (hj f i))
    simp [he]
  have hsum :
      (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
        (embeddings p h).card*d^m := by
    calc
      _ = ∑ _f ∈ embeddings p h, d^m := Finset.sum_congr rfl hcount
      _ = _ := by simp
  refine ⟨stages_equiv p h, hcount, hsum, ?_⟩
  have hdisj : (↑(embeddings p h) : Set (Fin m → Fin n)).PairwiseDisjoint (traces pick) := by
    intro f _ g _ hne
    exact traces_disjoint hc hne
  rw [← hsum, Finset.card_biUnion hdisj, Finset.sum_mul]
  exact Finset.sum_le_sum fun f _ =>
    Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i _ => hcap f i)

end Proof
end OMA.S_mo_323735

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := @OMA.S_mo_323735.Proof.count_bounds
