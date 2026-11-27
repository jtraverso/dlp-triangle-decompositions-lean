module

public import PublishedLeeTrails

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem rotation_edges {G : SimpleGraph V} {a : V} (p : G.Walk a a) {m : ℕ}
    (hlen : p.length = m + 1) (i : Fin (m + 1)) :
    s(p.getVert i, p.getVert (finRotate _ i)) = p.edges[i.val]'(by simpa [p.length_edges, hlen] using i.isLt) := by
  rw [Walk.getElem_edges, coe_finRotate]
  split_ifs with h
  · subst i
    simp only [Fin.val_last, Walk.getVert_zero, ← hlen, Walk.getVert_length]
  · rfl

private theorem closed_trail_index {G : SimpleGraph V} {a : V} (p : G.Walk a a)
    (hp : p.IsTrail) {m : ℕ} (hlen : p.length = m + 1) :
    (Function.Injective fun i : Fin (m + 1) => s(p.getVert i, p.getVert (finRotate _ i))) ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : Fin (m + 1), s(p.getVert i, p.getVert (finRotate _ i)) = e := by
  constructor
  · intro i j h
    change s(p.getVert i, p.getVert (finRotate _ i)) = s(p.getVert j, p.getVert (finRotate _ j)) at h
    rw [rotation_edges p hlen i, rotation_edges p hlen j] at h
    apply Fin.ext
    exact hp.edges_nodup.getElem_inj_iff.mp h
  · intro e
    constructor
    · intro he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have h : j < m + 1 := by simpa [p.length_edges, hlen] using hj
      exact ⟨⟨j, h⟩, rotation_edges p hlen _⟩
    · rintro ⟨i, rfl⟩
      rw [rotation_edges p hlen i]
      exact List.getElem_mem _

/-- Enumerate the unordered edges of any even graph by a cyclic successor
permutation on edge occurrences. A closed trail can repeat a vertex. -/
theorem cyclic_edges (G : SimpleGraph V) (heven : ∀ v, Even (G.degree v)) :
    ∃ n : ℕ, ∃ l : Fin n → V, ∃ next : Equiv.Perm (Fin n),
      (Function.Injective fun i => s(l i, l (next i))) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ i, s(l i, l (next i)) = e := by
  suffices h : ∀ m (H : SimpleGraph V), H.edgeFinset.card = m → (∀ v, Even (H.degree v)) →
      ∃ n : ℕ, ∃ l : Fin n → V, ∃ next : Equiv.Perm (Fin n),
        (Function.Injective fun i => s(l i, l (next i))) ∧
        ∀ e, e ∈ H.edgeSet ↔ ∃ i, s(l i, l (next i)) = e by
    exact h _ G rfl heven
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm heven
    by_cases hn : H.edgeFinset.Nonempty
    · obtain ⟨e, he⟩ := hn
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := by simpa using he
        obtain ⟨p, hp, hpos⟩ := exists_closed_trail H heven hab
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hlen : p.length = q + 1 := hq
        obtain ⟨hi, hc⟩ := closed_trail_index p hp hlen
        let J := H.deleteEdges hp.edgesFinset
        have hlt : J.edgeFinset.card < m := by
          have hsub : hp.edgesFinset ⊆ H.edgeFinset := by
            intro e he
            exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (show e ∈ p.edges from he))
          have hcard : hp.edgesFinset.card = p.length := p.length_edges
          rw [← hm, show J.edgeFinset = H.edgeFinset \ hp.edgesFinset from edgeFinset_deleteEdges (G := H) _]
          rw [card_sdiff_of_subset hsub, hcard]
          exact Nat.sub_lt (card_pos.mpr ⟨s(a,b), he⟩) hpos
        obtain ⟨n, g, next, hg, hJ⟩ := ih _ hlt J (by
          apply congrArg Finset.card
          ext e
          simp only [mem_edgeFinset]) (by
          intro w
          simpa only [← ncard_neighborSet] using even_delete_closed_trail H heven hp w)
        let f : Fin (q+1) ⊕ Fin n → V := Sum.elim (fun i => p.getVert i) g
        let shift : Equiv.Perm (Fin (q+1) ⊕ Fin n) := Equiv.sumCongr (finRotate _) next
        have hdiff (i : Fin (q+1)) (j : Fin n) :
            s(p.getVert i, p.getVert (finRotate _ i)) ≠ s(g j, g (next j)) := by
          intro heq
          have hleft := (hc _).mpr ⟨i, rfl⟩
          have hright := (hJ _).mpr ⟨j, rfl⟩
          have hright' : s(g j, g (next j)) ∈ H.edgeSet \ (hp.edgesFinset : Set (Sym2 V)) := by
            simpa only [J, edgeSet_deleteEdges] using hright
          exact hright'.2 (heq ▸ hleft)
        have hall : Function.Injective (fun i => s(f i, f (shift i))) := by
          intro i j h
          cases i <;> cases j
          · exact congrArg Sum.inl (hi h)
          · exact (hdiff _ _ h).elim
          · exact (hdiff _ _ h.symm).elim
          · exact congrArg Sum.inr (hg h)
        let e : Fin (q+1) ⊕ Fin n ≃ Fin (q+1+n) := finSumFinEquiv
        let l : Fin (q+1+n) → V := fun i => f (e.symm i)
        let rot : Equiv.Perm (Fin (q+1+n)) := (e.symm.trans shift).trans e
        have hkey (i : Fin (q+1+n)) : s(l i, l (rot i)) = s(f (e.symm i), f (shift (e.symm i))) := by
          simp [l, rot]
        refine ⟨_, l, rot, ?_, ?_⟩
        · intro i j h
          change s(l i, l (rot i)) = s(l j, l (rot j)) at h
          rw [hkey, hkey] at h
          exact e.symm.injective (hall h)
        · intro u
          have hcases : (∃ i, s(l i, l (rot i)) = u) ↔
              (∃ i : Fin (q+1), s(p.getVert i, p.getVert (finRotate _ i)) = u) ∨
              (∃ j : Fin n, s(g j, g (next j)) = u) := by
            constructor
            · rintro ⟨i, hi⟩
              rw [hkey] at hi
              cases h : e.symm i with
              | inl j => exact Or.inl ⟨j, by simpa [h, f, shift] using hi⟩
              | inr j => exact Or.inr ⟨j, by simpa [h, f, shift] using hi⟩
            · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
              · exact ⟨e (.inl j), by simpa [hkey, f, shift] using hj⟩
              · exact ⟨e (.inr j), by simpa [hkey, f, shift] using hj⟩
          have hdel : u ∈ J.edgeSet ↔ u ∈ H.edgeSet ∧ u ∉ p.edges := by
            simp only [J, edgeSet_deleteEdges, Set.mem_sdiff]
            rfl
          rw [hcases, ← hc, ← hJ, hdel]
          have : u ∈ p.edges → u ∈ H.edgeSet := fun he => p.edges_subset_edgeSet he
          tauto
    · refine ⟨0, Fin.elim0, Equiv.refl _, fun i => i.elim0, ?_⟩
      intro e
      exact ⟨fun he => (hn ⟨e, mem_edgeFinset.mpr he⟩).elim, fun ⟨i, _⟩ => i.elim0⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cyclic_edges
