module

public import PublishedLeeCrossingEdits
public import PublishedLeeResidualDivisibility

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

/-- Edges confined to a layer of the vortex. -/
def layerEdges (S : Finset V) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.filter fun e => ∀ x ∈ e, x ∈ S

/-- Delete the layer's internal edges and the crossing reserve before packing. -/
def coverSeedComplex (C : Complex V) (S : Finset V) (A : V → Finset V) : Complex V :=
  restrictGraph C (C.graph.deleteEdges
    (↑(layerEdges S (edges (DLP.TypedEncoding.host C)) ∪ crossingReserve S A) : Set (Sym2 V)))

theorem coverSeedComplex_edges (C : Complex V) (S : Finset V) (A : V → Finset V) :
    edges (DLP.TypedEncoding.host (coverSeedComplex C S A)) =
      edges (DLP.TypedEncoding.host C) \ (layerEdges S (edges (DLP.TypedEncoding.host C)) ∪ crossingReserve S A) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_sdiff,host_edges_eq_edgeFinset,mem_edgeFinset,SimpleGraph.mem_edgeSet]
    change (C.graph.deleteEdges (↑(layerEdges S (edges (DLP.TypedEncoding.host C)) ∪
      crossingReserve S A) : Set (Sym2 V))).Adj u v ↔ _
    rw [SimpleGraph.deleteEdges_adj,host_edges_eq_edgeFinset]
    simp only [DLP.TypedEncoding.host, Finset.mem_coe]

theorem packing_of_restrictGraph (C : Complex V) (G : SimpleGraph V) {P : Finset (Finset V)}
    (h : IsPacking (DLP.TypedEncoding.host (restrictGraph C G))
      (DLP.TypedEncoding.types (restrictGraph C G)) P) :
    IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P := by
  refine ⟨?_, h.2⟩
  intro T hT
  apply (DLP.TypedEncoding.isAllowed_iff C T).mpr
  exact (mem_filter.mp ((DLP.TypedEncoding.isAllowed_iff (restrictGraph C G) T).mp (h.1 T hT))).1

private theorem edge_count_of_degree (E : Finset (Sym2 V)) {d : ℕ}
    (hdeg : ∀ v, (E.filter (v ∈ ·)).card ≤ d) : E.card ≤ Fintype.card V * d := by
  have hsub : E ⊆ (univ : Finset V).biUnion (fun v => E.filter (v ∈ ·)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨he,Sym2.mem_mk_left _ _⟩⟩
  have hcard := card_biUnion_le_card_mul (univ : Finset V) (fun v => E.filter (v ∈ ·)) d (fun v _ => hdeg v)
  rw [show (univ : Finset V).card = Fintype.card V from card_univ] at hcard
  exact (card_le_card hsub).trans hcard

/-- Cover the outer--outer part of a physical seed leave with reserved wings.
The resulting leave is the original inner layer and its remaining crossing
edges, for which the pool edits are paid by the two actual degree bounds. -/
theorem cover_outer_stage (C : Complex V) (S : Finset V) (A : V → Finset V)
    (hA : ∀ a, A a ⊆ S) (hX : crossingReserve S A ⊆ edges (DLP.TypedEncoding.host C))
    (P : Finset (Finset V))
    (hP : IsPacking (DLP.TypedEncoding.host (coverSeedComplex C S A))
      (DLP.TypedEncoding.types (coverSeedComplex C S A)) P)
    {d q : ℕ}
    (hdeg : ∀ v, ((edges (DLP.TypedEncoding.host (coverSeedComplex C S A)) \ P.biUnion triEdges).filter
      (v ∈ ·)).card ≤ d)
    (hcenters : ∀ u ∉ S, ∀ v ∉ S, C.graph.Adj u v →
      Fintype.card V*d + q*(2*(d+2*q)) < q*((A u ∩ A v) ∩ C.link u v).card) :
    ∃ Q : Finset (Finset V),
      IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) (P ∪ Q) ∧
      (∀ v, ((Q.biUnion triEdges).filter (v ∈ ·)).card ≤ 2*d+2*q) ∧
      let J := edges (DLP.TypedEncoding.host C) \ (P ∪ Q).biUnion triEdges
      (∀ u ∉ S, ∀ v ∉ S, s(u,v) ∉ J) ∧
      layerEdges S (edges (DLP.TypedEncoding.host C)) ⊆ J ∧
      (∀ a ∉ S, (A a \ crossingNeighbourPool J S a).card ≤ 2*d+2*q) ∧
      (∀ a ∉ S, (crossingNeighbourPool J S a \ A a).card ≤ d) ∧
      ∀ v, (((univ : Finset V) \ S).filter fun a => v ∈ crossingNeighbourPool J S a \ A a).card ≤ d := by
  let H := DLP.TypedEncoding.host C
  let E := edges H
  let I := layerEdges S E
  let X := crossingReserve S A
  let U := edges (DLP.TypedEncoding.host (coverSeedComplex C S A)) \ P.biUnion triEdges
  let J := U.filter fun e => ∀ x ∈ e, x ∉ S
  have hsmall : edges (DLP.TypedEncoding.host (coverSeedComplex C S A)) = E \ (I ∪ X) :=
    coverSeedComplex_edges C S A
  have hU : U ⊆ E := by intro e he; exact (mem_sdiff.mp (hsmall ▸ (mem_sdiff.mp he).1)).1
  have hJ : J ⊆ U := filter_subset _ _
  have hJP (x : V) : (J.filter (x ∈ ·)).card ≤ d :=
    (card_le_card (filter_subset_filter _ hJ)).trans (hdeg x)
  have hJcard := edge_count_of_degree J hJP
  have hdiag (e : Sym2 V) (he : e ∈ J) : ¬ e.IsDiag := by
    apply H.G.not_isDiag_of_mem_edgeFinset
    rw [← host_edges_eq_edgeFinset H]
    exact hU (hJ he)
  obtain ⟨Q,hQ,hcover,hsub,hqdeg⟩ := cover_outer_edges C S A hA J
    (fun _ he => (mem_filter.mp he).2) hdiag hJP (fun u v huv =>
      let hu := (mem_filter.mp huv).2 u (Sym2.mem_mk_left _ _)
      let hv := (mem_filter.mp huv).2 v (Sym2.mem_mk_right _ _)
      have he : s(u,v) ∈ H.G.edgeSet := by
        have h := hU (hJ huv)
        change s(u,v) ∈ edges H at h
        simpa only [edges,mem_filter,mem_univ,true_and] using h
      (Nat.add_le_add_right hJcard _).trans_lt (hcenters u hu v hv he))
  have hPsmall : P.biUnion triEdges ⊆ E \ (I ∪ X) := by
    intro e he
    obtain ⟨T,hT,heT⟩ := mem_biUnion.mp he
    rw [← hsmall]
    exact triEdges_subset_edges (hP.1 T hT) heT
  have hdis : Disjoint (P.biUnion triEdges) (Q.biUnion triEdges) := by
    apply Finset.disjoint_left.mpr
    intro e hp hq
    rcases mem_union.mp (hsub hq) with hJ' | hX'
    · exact (mem_sdiff.mp (hJ hJ')).2 hp
    · exact (mem_sdiff.mp (hPsmall hp)).2 (mem_union_right _ hX')
  have hmerge := (packing_of_restrictGraph C _ hP).isDecomposition.union hQ.isDecomposition hdis
  let W := E \ (P ∪ Q).biUnion triEdges
  have hdisI : ∀ e ∈ I, e ∉ X := by
    intro e hi hx
    obtain ⟨a,ha,x,_,rfl⟩ := (mem_filter.mp hx).2
    exact ha ((mem_filter.mp hi).2 a (Sym2.mem_mk_left _ _))
  have hremain : I ⊆ W := by
    intro e he
    refine mem_sdiff.mpr ⟨(mem_filter.mp he).1,?_⟩
    rw [hmerge.2.2]
    intro hc
    rcases mem_union.mp hc with hp | hq
    · exact (mem_sdiff.mp (hPsmall hp)).2 (mem_union_left _ he)
    · rcases mem_union.mp (hsub hq) with hj | hx
      · have hU' := (mem_sdiff.mp (hJ hj)).1
        exact (mem_sdiff.mp (hsmall ▸ hU')).2 (mem_union_left _ he)
      · exact hdisI e he hx
  have hout (u : V) (hu : u ∉ S) (v : V) (hv : v ∉ S) : s(u,v) ∉ W := by
    intro hW
    obtain ⟨he,hn⟩ := mem_sdiff.mp hW
    rw [hmerge.2.2] at hn
    have hIn : s(u,v) ∉ I := fun h => hu ((mem_filter.mp h).2 u (Sym2.mem_mk_left _ _))
    have hX' : s(u,v) ∉ X := by
      intro h
      obtain ⟨a,_,x,hx,heq⟩ := (mem_filter.mp h).2
      have hx' := hA a hx
      rcases Sym2.eq_iff.mp heq with ⟨_,hh⟩ | ⟨hh,_⟩
      · exact hv (hh.symm ▸ hx')
      · exact hu (hh.symm ▸ hx')
    have hU' : s(u,v) ∈ U := mem_sdiff.mpr ⟨hsmall.symm ▸ mem_sdiff.mpr
      ⟨he,fun hh => (mem_union.mp hh).elim hIn hX'⟩,fun hp => hn (mem_union_left _ hp)⟩
    have hj : s(u,v) ∈ J := mem_filter.mpr ⟨hU',fun a ha => by
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption⟩
    exact hn (mem_union_right _ (hcover hj))
  have hpool (a : V) (ha : a ∉ S) : crossingNeighbourPool W S a =
      crossingNeighbourPool ((U ∪ X) \ Q.biUnion triEdges) S a := by
    ext x
    simp only [crossingNeighbourPool,W,mem_filter,mem_sdiff]
    rw [hmerge.2.2]
    have hcase (hx : x ∈ S) : s(a,x) ∉ I := fun h => ha ((mem_filter.mp h).2 a (Sym2.mem_mk_left _ _))
    constructor
    · rintro ⟨hx,he,hn⟩
      refine ⟨hx,?_,fun hh => hn (mem_union_right _ hh)⟩
      by_cases hXe : s(a,x) ∈ X
      · exact mem_union_right _ hXe
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hsmall.symm ▸ mem_sdiff.mpr
          ⟨he,fun hh => (mem_union.mp hh).elim (hcase hx) hXe⟩,fun hh => hn (mem_union_left _ hh)⟩)
    · rintro ⟨hx,he,hn⟩
      rcases mem_union.mp he with hu | hXe
      · exact ⟨hx,hU hu,fun hh => (mem_union.mp hh).elim (mem_sdiff.mp hu).2 hn⟩
      · exact ⟨hx,hX hXe,fun hh => (mem_union.mp hh).elim
          (fun hp => (mem_sdiff.mp (hPsmall hp)).2 (mem_union_right _ hXe)) hn⟩
  obtain ⟨hdel,hadd,hcol⟩ := crossing_neighbour_pool_edits S A (fun a _ => hA a) U (Q.biUnion triEdges)
  refine ⟨Q,⟨hmerge.1,hmerge.2.1⟩,hqdeg,hout,hremain,?_ ,?_ ,?_⟩
  · intro a ha
    rw [hpool a ha]
    exact (hdel a (mem_sdiff.mpr ⟨mem_univ _,ha⟩)).trans (hqdeg a)
  · intro a ha
    rw [hpool a ha]
    exact (hadd a (mem_sdiff.mpr ⟨mem_univ _,ha⟩)).trans (hdeg a)
  · intro v
    have hfilter : (((univ : Finset V) \ S).filter fun a => v ∈ crossingNeighbourPool W S a \ A a) =
        ((univ \ S).filter fun a => v ∈ crossingNeighbourPool ((U ∪ X) \ Q.biUnion triEdges) S a \ A a) := by
      ext a
      simp only [mem_filter]
      refine and_congr_right fun ha => ?_
      rw [hpool a (mem_sdiff.mp ha).2]
    rw [hfilter]
    exact (hcol v).trans (hdeg v)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.coverSeedComplex_edges
#print axioms DLP.Published.Lee.cover_outer_stage
