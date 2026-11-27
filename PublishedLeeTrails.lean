module

public import DLP.Complex

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem trail_subset {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    hp.edgesFinset ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (show e ∈ p.edges from he))

private theorem trail_card {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    hp.edgesFinset.card = p.length := p.length_edges

private theorem trail_even_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (w : V) :
    Even (hp.edgesFinset.filter (w ∈ ·)).card ↔ u ≠ v → w ≠ u ∧ w ≠ v := by
  rw [← hp.even_countP_edges_iff w, ← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl

/-- Taking a maximal trail from a vertex with a neighbour gives a nonempty
closed trail in an even graph. -/
theorem exists_closed_trail (G : SimpleGraph V) (heven : ∀ x, Even (G.degree x))
    {a b : V} (hab : G.Adj a b) : ∃ p : G.Walk a a, p.IsTrail ∧ 0 < p.length := by
  let P (k : ℕ) := ∃ v, ∃ p : G.Walk a v, p.IsTrail ∧ p.length = k
  have hP0 : P 0 := ⟨a, .nil, by simp, rfl⟩
  let n := Nat.findGreatest P G.edgeFinset.card
  obtain ⟨v, p, hp, hn⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax {w : V} (q : G.Walk a w) (hq : q.IsTrail) : q.length ≤ p.length := by
    rw [hn]
    exact Nat.le_findGreatest ((trail_card hq).symm.trans_le (card_le_card (trail_subset hq))) ⟨w, q, hq, rfl⟩
  have hpos : 0 < p.length := by
    have h := hmax (Walk.cons hab .nil) (by simp)
    exact lt_of_lt_of_le (show 0 < (Walk.cons hab .nil).length by simp) h
  have hclosed : v = a := by
    by_contra hne
    have hall : ∀ w, G.Adj v w → s(v,w) ∈ p.edges := by
      intro w hw
      by_contra hm
      have h := hmax (p.concat hw) (hp.concat hw hm)
      simp at h
    have heq : G.incidenceFinset v = hp.edgesFinset.filter (v ∈ ·) := by
      rw [incidenceFinset_eq_filter]
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_filter, Sym2.mem_iff]
        constructor
        · rintro ⟨hxy, rfl | rfl⟩
          · exact ⟨hall _ (by simpa using hxy), Or.inl rfl⟩
          · have hadj : G.Adj x v := by simpa using hxy
            have he : s(v, x) ∈ p.edges := hall _ hadj.symm
            rw [Sym2.eq_swap] at he
            exact ⟨he, Or.inr rfl⟩
        · rintro ⟨he, hv⟩
          exact ⟨trail_subset hp he, hv⟩
    have he := heven v
    rw [← card_incidenceFinset_eq_degree, heq] at he
    exact ((trail_even_iff hp v).mp he (Ne.symm hne)).2 rfl
  subst v
  exact ⟨p, hp, hpos⟩

/-- Deleting a closed trail preserves even graph degrees. -/
theorem even_delete_closed_trail (G : SimpleGraph V) (heven : ∀ x, Even (G.degree x))
    {a : V} {p : G.Walk a a} (hp : p.IsTrail) (w : V) :
    Even ((G.deleteEdges hp.edgesFinset).degree w) := by
  let removed := hp.edgesFinset.filter (w ∈ ·)
  have hsub : removed ⊆ G.incidenceFinset w := by
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ (trail_subset hp)
  have hinc : (G.deleteEdges hp.edgesFinset).incidenceFinset w = G.incidenceFinset w \ removed := by
    rw [incidenceFinset_eq_filter, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
    ext e
    simp only [removed, mem_filter, mem_sdiff]
    tauto
  rw [← card_incidenceFinset_eq_degree, hinc, card_sdiff_of_subset hsub, card_incidenceFinset_eq_degree]
  exact Even.tsub (heven w) ((trail_even_iff hp w).mpr (fun h => (h rfl).elim))

end DLP.Published.Lee

#print axioms DLP.Published.Lee.exists_closed_trail
#print axioms DLP.Published.Lee.even_delete_closed_trail
