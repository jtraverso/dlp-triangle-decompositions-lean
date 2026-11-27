module

public import PublishedLeeCrossingRemainder
public import PublishedLeeOuterStage
public import PublishedLeeMatchingBudget

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

set_option maxHeartbeats 1000000 in
/-- Lower bound on the link degree in an edited outer pool. Old neighbours
outside the protected layer still work whenever their crossing edges survive. -/
theorem crossing_link_slack (C : Complex V) (S T : Finset V) (J : Finset (Sym2 V))
    (hJ : J ⊆ edges (DLP.TypedEncoding.host C))
    (hinner : layerEdges S (edges (DLP.TypedEncoding.host C)) ⊆ J)
    (a : V) (A : Finset V) (hA : A ⊆ S \ T) :
    let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    let A' := crossingNeighbors R S a
    ∀ x ∈ A', (((A ∩ C.link a x).card : ℝ)) - (A \ A').card ≤
      (((A'.filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x)).card : ℝ)) := by
  let H := DLP.TypedEncoding.host C
  let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  let A' := crossingNeighbors R S a
  change ∀ x ∈ A', (((A ∩ C.link a x).card : ℝ)) - (A \ A').card ≤
    (((A'.filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x)).card : ℝ))
  intro x hx
  have hR : R.edgeFinset = J := edgeFinset_from_loopless J fun e he =>
    H.G.not_isDiag_of_mem_edgeFinset (by simpa only [← host_edges_eq_edgeFinset] using hJ he)
  have hRe (u v : V) : s(u,v) ∈ J ↔ R.Adj u v := by
    simpa only [mem_edgeFinset,mem_edgeSet] using (Finset.ext_iff.mp hR s(u,v)).symm
  have hx' : x ∈ S ∧ R.Adj a x := by
    simpa only [A',crossingNeighbors,mem_filter] using hx
  have hsub : (A ∩ C.link a x) \ (A \ A') ⊆
      A'.filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x) := by
    intro y hy
    obtain ⟨hAy,hytri⟩ := mem_inter.mp (mem_sdiff.mp hy).1
    have hy' : y ∈ A' := by
      by_contra hn
      exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨hAy,hn⟩)
    have hyS : y ∈ S := (mem_sdiff.mp (hA hAy)).1
    have hya : R.Adj a y := (show y ∈ S ∧ R.Adj a y by
      simpa only [A',crossingNeighbors,mem_filter] using hy').2
    have ht := C.mem_link.mp hytri
    have hxy : R.Adj x y := (hRe x y).mp (hinner (mem_filter.mpr ⟨by
      rw [host_edges_eq_edgeFinset]
      exact mem_edgeFinset.mpr (C.tri_adj ht).2.2, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hx'.1
        · exact hyS⟩))
    apply mem_filter.mpr
    refine ⟨hy', ?_⟩
    change (restrictGraph C R).Tri a x y ∧ ¬ (x ∈ T ∧ y ∈ T)
    refine ⟨?_, fun h => (mem_sdiff.mp (hA hAy)).2 h.2⟩
    simp only [Complex.Tri, restrictGraph, mem_filter]
    exact ⟨ht,SimpleGraph.is3Clique_triple_iff.mpr ⟨hx'.2,hya,hxy⟩⟩
  exact (card_sdiff_lower (A ∩ C.link a x) (A \ A')).trans (by exact_mod_cast card_le_card hsub)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.crossing_link_slack
