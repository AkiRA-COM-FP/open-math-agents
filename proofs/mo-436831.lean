import OMAStatements.S_mo_436831
import Mathlib

open OMA.S_mo_436831

private theorem ordered_path_length {N : ℕ} {E : Fin N → Fin N → Prop}
    (hE : ∀ x y, E x y → x < y) {p : List (Fin N)} (hp : Path E p) : p.length ≤ N := by
  have hinc : p.IsChain (· < ·) := hp.2.imp (fun ⦃a b⦄ h => hE a b h)
  have hn : p.Nodup := (hinc.pairwise).imp (fun h => ne_of_lt h)
  simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_univ p.toFinset

private theorem short_cover {N k b : ℕ} (E : Fin N → Fin N → Prop)
    (hE : ∀ x y, E x y → x < y) (c : Fin N → Fin k) :
    Covers E c b ↔ ∃ ps : List (List (Fin N)), ps.length ≤ min b k ∧
       (∀ p ∈ ps, Path E p ∧ p.length ≤ N) ∧ ∀ i, ∃ p ∈ ps, ∃ v ∈ p, c v = i := by
  classical
  constructor
  · rintro ⟨ps, hb, hp, hc⟩
    by_cases hsize : ps.length ≤ k
    · exact ⟨ps, le_min hb hsize, fun p h => ⟨hp p h, ordered_path_length hE (hp p h)⟩, hc⟩
    · choose select hmem hvert using hc
      let qs := List.ofFn select
      have hqs : qs.length = k := List.length_ofFn
      refine ⟨qs, ?_, ?_, ?_⟩
      · rw [hqs]
        omega
      · intro p h
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        exact ⟨hp _ (hmem i), ordered_path_length hE (hp _ (hmem i))⟩
      · intro i
        exact ⟨select i, List.mem_ofFn.mpr ⟨i,rfl⟩, hvert i⟩
  · rintro ⟨ps, hlen, hs, hc⟩
    exact ⟨ps, hlen.trans (min_le_left _ _), fun p hp => (hs p hp).1, hc⟩

private def rowCols {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j => a i j = true)

private def rowPath {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m) : List (Inc a) :=
  (rowCols a i).sort.pmap (fun j hj => ⟨(i,j),hj⟩)
    (fun j hj => (Finset.mem_filter.mp ((Finset.mem_sort _).mp hj)).2)

private theorem rowPath_mem {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m)
    {j : Fin n} (h : a i j = true) : (⟨(i,j),h⟩ : Inc a) ∈ rowPath a i := by
  apply List.mem_pmap.mpr
  exact ⟨j,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),rfl⟩

private theorem rowPath_valid {m n : ℕ} (a : Fin m → Fin n → Bool) (i : Fin m)
    (hi : ∃ j, a i j = true) : Path edge (rowPath a i) := by
  constructor
  · obtain ⟨j,hj⟩ := hi
    intro hnil
    have hh := rowPath_mem a i hj
    simp [hnil] at hh
  · apply List.Pairwise.isChain
    rw [List.pairwise_iff_getElem]
    intro u v hu hv huv
    have hsort := (Finset.sortedLT_sort (rowCols a i)).pairwise
    have hs := List.pairwise_iff_getElem.mp hsort u v
      (by simpa only [rowPath, List.length_pmap] using hu)
      (by simpa only [rowPath, List.length_pmap] using hv) huv
    simpa only [rowPath, List.getElem_pmap, edge, true_and] using hs

private theorem path_same_set {m n : ℕ} {a : Fin m → Fin n → Bool} {p : List (Inc a)}
    (hp : Path edge p) {v : Inc a} (hv : v ∈ p) :
    (p.head hp.1).val.1 = v.val.1 := by
  let _ : Trans (@edge m n a) (@edge m n a) (@edge m n a) :=
    ⟨fun h h' => ⟨h.1.trans h'.1,h.2.trans h'.2⟩⟩
  have hw := hp.2.pairwise
  cases p with
  | nil => simp at hv
  | cons u tl =>
    rcases List.mem_cons.mp hv with rfl | hm
    · rfl
    · exact ((List.pairwise_cons.mp hw).1 v hm).1

private theorem set_cover_reduction {m n b : ℕ} (a : Fin m → Fin n → Bool) :
    (∃ s : Finset (Fin m), s.card ≤ b ∧ ∀ j, ∃ i ∈ s, a i j = true) ↔
    Covers (@edge m n a) (fun v => v.val.2) b := by
  classical
  constructor
  · rintro ⟨s,hs,hcov⟩
    let s' := s.filter (fun i => ∃ j, a i j = true)
    let ps := s'.toList.map (rowPath a)
    refine ⟨ps, ?_, ?_, ?_⟩
    · simpa [ps] using (Finset.card_filter_le s (fun i => ∃ j, a i j = true)).trans hs
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact rowPath_valid a i (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    · intro j
      obtain ⟨i,hi,hij⟩ := hcov j
      have hi' : i ∈ s' := Finset.mem_filter.mpr ⟨hi,⟨j,hij⟩⟩
      exact ⟨rowPath a i,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi',rfl⟩,
        ⟨(i,j),hij⟩,rowPath_mem a i hij,rfl⟩
  · rintro ⟨ps,hps,hpath,hcov⟩
    let rows := ps.pmap (fun p hp => (p.head hp.1).val.1) hpath
    refine ⟨rows.toFinset, (List.toFinset_card_le rows).trans ?_, ?_⟩
    · simpa only [rows, List.length_pmap] using hps
    · intro j
      obtain ⟨p,hp,v,hv,hj⟩ := hcov j
      have hrow := path_same_set (hpath p hp) hv
      refine ⟨v.val.1,List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨p,hp,hrow⟩),?_⟩
      exact hj ▸ v.property

theorem OMA.solution : type_of% @OMA.S_mo_436831.main := by
  exact ⟨fun _ _ _ E h c => short_cover E h c, fun _ _ _ a _ => set_cover_reduction a⟩
