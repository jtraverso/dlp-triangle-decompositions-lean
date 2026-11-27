module

public import PublishedLeeInduced
public import PublishedLeeOuterStage

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

/-- The induced complex of an active layer, restricted to the actual leave. -/
def residualSlice (C : Complex V) (J : Finset (Sym2 V)) (S : Finset V) : Complex ↥S :=
  restrictGraph (inducedComplex C S)
    ((SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).comap (sliceEmbedding S))

theorem residualSlice_mem_edges (C : Complex V) (J : Finset (Sym2 V))
    (hJ : J ⊆ edges (DLP.TypedEncoding.host C)) (S : Finset V) (d : Sym2 ↥S) :
    d ∈ edges (DLP.TypedEncoding.host (residualSlice C J S)) ↔ (sliceEmbedding S).sym2Map d ∈ J := by
  induction d using Sym2.ind with
  | _ u v =>
    rw [host_edges_eq_edgeFinset,mem_edgeFinset,mem_edgeSet]
    let e := sliceEmbedding S
    change (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Adj (e u) (e v) ↔ s(e u,e v) ∈ J
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨And.left,fun hd => ⟨hd,?_⟩⟩
    have h : (DLP.TypedEncoding.host C).G.Adj (e u) (e v) := by
      have he := hJ hd
      rw [host_edges_eq_edgeFinset] at he
      exact mem_edgeFinset.mp he
    exact h.ne

set_option maxHeartbeats 1800000 in
/-- Lift a round from an induced residual layer to the ambient packing. The
round cannot touch previously covered or reserved edges. -/
theorem extend_from_residual_slice (C : Complex V) (S T : Finset V)
    (A : Finset (Sym2 V)) (P : Finset (Finset V))
    (hP : IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P)
    (hPA : Disjoint (P.biUnion triEdges) A)
    (hS : ∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges), ∀ x ∈ e, x ∈ S)
    (Q : Finset (Finset ↥S))
    (hQ : let C' := residualSlice C (edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges)) S
      IsPacking (DLP.TypedEncoding.host C') (DLP.TypedEncoding.types C') Q)
    (hT : let C' := residualSlice C (edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges)) S
      ∀ d ∈ edges (DLP.TypedEncoding.host C') \ Q.biUnion triEdges,
        ∀ x ∈ d, (x : V) ∈ T) :
    ∃ P' : Finset (Finset V), P' = P ∪ Q.map (Finset.mapEmbedding (sliceEmbedding S)).toEmbedding ∧ P ⊆ P' ∧
      IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P' ∧
      Disjoint (P'.biUnion triEdges) A ∧
      P'.biUnion triEdges = P.biUnion triEdges ∪ (Q.biUnion triEdges).map (sliceEmbedding S).sym2Map ∧
      ∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P'.biUnion triEdges), ∀ x ∈ e, x ∈ T := by
  let E := edges (DLP.TypedEncoding.host C)
  let J := E \ (A ∪ P.biUnion triEdges)
  letI : DecidableEq ↥S := Classical.decEq _
  let e := sliceEmbedding S
  let W := Q.map (Finset.mapEmbedding e).toEmbedding
  have hLift := inducedComplex_decomposition C S
    (packing_of_restrictGraph (inducedComplex C S) _ hQ).isDecomposition
  have hLift' : IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      ((Q.biUnion triEdges).map e.sym2Map) W := hLift
  have hW : W.biUnion triEdges ⊆ J := by
    intro d hd
    rw [hLift'.2.2] at hd
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hd
    apply (residualSlice_mem_edges C J sdiff_subset S g).mp
    obtain ⟨T',hT',hgT⟩ := mem_biUnion.mp hg
    exact triEdges_subset_edges (hQ.1 T' hT') hgT
  have hPW : Disjoint (P.biUnion triEdges) (W.biUnion triEdges) :=
    Finset.disjoint_left.mpr fun g hpg hwg => (mem_sdiff.mp (hW hwg)).2 (mem_union_right _ hpg)
  have hPW' : Disjoint (P.biUnion triEdges) ((Q.biUnion triEdges).map e.sym2Map) := by
    rw [← hLift'.2.2]
    exact hPW
  have hmerge := hP.isDecomposition.union hLift' hPW'
  have hcover : (P ∪ W).biUnion triEdges = P.biUnion triEdges ∪ W.biUnion triEdges :=
    hmerge.2.2.trans (congrArg (fun F => P.biUnion triEdges ∪ F) hLift'.2.2.symm)
  refine ⟨P ∪ W,rfl,subset_union_left,⟨hmerge.1,hmerge.2.1⟩,?_,?_,?_⟩
  · rw [hcover]
    apply Finset.disjoint_left.mpr
    intro g hg hga
    rcases mem_union.mp hg with hp | hw
    · exact Finset.disjoint_left.mp hPA hp hga
    · exact (mem_sdiff.mp (hW hw)).2 (mem_union_left _ hga)
  · refine hmerge.2.2.trans ?_
    ext d
    simp only [mem_union,mem_map,mem_biUnion,e]
  · intro g hg v hv
    obtain ⟨hgE,hgn⟩ := mem_sdiff.mp hg
    have hgJ : g ∈ J := by
      refine mem_sdiff.mpr ⟨hgE,?_⟩
      intro hh
      rcases mem_union.mp hh with ha | hp
      · exact hgn (mem_union_left _ ha)
      · apply hgn
        rw [hcover]
        exact mem_union_right _ (mem_union_left _ hp)
    obtain ⟨d,hdg⟩ : ∃ d : Sym2 ↥S, e.sym2Map d = g := by
      induction g using Sym2.ind with
      | _ x y =>
        exact ⟨s(⟨x,hS _ hgJ x (Sym2.mem_mk_left _ _)⟩,
          ⟨y,hS _ hgJ y (Sym2.mem_mk_right _ _)⟩),rfl⟩
    have hd : d ∈ edges (DLP.TypedEncoding.host (residualSlice C J S)) :=
      (residualSlice_mem_edges C J sdiff_subset S d).mpr (hdg.symm ▸ hgJ)
    have hdQ : d ∉ Q.biUnion triEdges := by
      intro hdQ
      apply hgn
      rw [hcover,hLift'.2.2]
      exact mem_union_right _ (mem_union_right _ (mem_map.mpr ⟨d,hdQ,hdg⟩))
    rw [← hdg] at hv
    change v ∈ Sym2.map e d at hv
    obtain ⟨x,hxd,rfl⟩ := Sym2.mem_map.mp hv
    apply hT d ?_ x hxd
    simp only [mem_sdiff,mem_biUnion]
    simpa only [mem_biUnion] using And.intro hd hdQ

end DLP.Published.Lee

#print axioms DLP.Published.Lee.residualSlice_mem_edges
#print axioms DLP.Published.Lee.extend_from_residual_slice
