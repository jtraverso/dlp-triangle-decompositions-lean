module

public import PublishedLeeCrossingAssembly
public import PublishedLeeResidualDivisibility

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

/-- Inner neighbours of an outer vertex in the literal residual graph. -/
def crossingNeighbors (R : SimpleGraph V) (S : Finset V) (a : V) : Finset V :=
  S.filter (R.Adj a)

/-- Once all outer--outer edges are covered, the even residual degrees are
the even orders needed by the outer stars' partner matchings. -/
theorem crossing_neighbors_even (R : SimpleGraph V) (S : Finset V)
    (hdegree : ∀ a, Even (R.neighborSet a).ncard)
    (houter : ∀ a ∉ S, ∀ b ∉ S, ¬ R.Adj a b) {a : V} (ha : a ∉ S) :
    Even (crossingNeighbors R S a).card := by
  have h : crossingNeighbors R S a = R.neighborFinset a := by
    ext b
    simp only [crossingNeighbors,mem_filter,mem_neighborFinset]
    exact ⟨And.right,fun hadj => ⟨by by_contra hb; exact houter a ha b hb hadj,hadj⟩⟩
  rw [h,card_neighborFinset_eq_degree,← ncard_neighborSet]
  exact hdegree a

/-- With no outer--outer edges, the graph splits into its inner edges and
the literal crossing pool edges. -/
theorem residual_crossing_edges (R : SimpleGraph V) (S : Finset V)
    (houter : ∀ a ∉ S, ∀ b ∉ S, ¬ R.Adj a b) :
    R.edgeFinset = (R.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S) ∪
      crossingReserve S (crossingNeighbors R S) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro he
      have hab : R.Adj a b := mem_edgeFinset.mp he
      by_cases ha : a ∈ S
      · by_cases hb : b ∈ S
        · refine mem_union_left _ (mem_filter.mpr ⟨he,?_⟩)
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b,hb,a,
            mem_filter.mpr ⟨ha,hab.symm⟩,Sym2.eq_swap⟩)
      · have hb : b ∈ S := by by_contra h; exact houter a ha b h hab
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,ha,b,
          mem_filter.mpr ⟨hb,hab⟩,rfl⟩)
    · intro he
      rcases mem_union.mp he with hi | hcross
      · exact (mem_filter.mp hi).1
      · obtain ⟨u,_,w,hw,h⟩ := (mem_filter.mp hcross).2
        rw [h]
        exact mem_edgeFinset.mpr (mem_filter.mp hw).2

set_option maxHeartbeats 1600000 in
/-- Finish a layer after its outer--outer edges have been covered. This
connects residual divisibility and the crossing completion to the literal
ambient leave, with an explicit protected next layer and degree budget. -/
theorem finish_crossing_leave (C : Complex V) (S T : Finset V) (J : Finset (Sym2 V))
    (hJ : J ⊆ edges (DLP.TypedEncoding.host C))
    (houter : ∀ a ∉ S, ∀ b ∉ S, s(a,b) ∉ J)
    (hdegree : let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V)); ∀ a, Even (R.neighborSet a).ncard)
    {K L : ℕ} (hK : 0 < K)
    (hslack : let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      let C' := restrictGraph C R
      let A := crossingNeighbors R S
      ∀ a ∉ S, ∀ x ∈ A a, (A a).card / 2 + L + (K-1) ≤
        ((A a).filter ((crossingLinkGraph C' T a).Adj x)).card)
    (hbudget : let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      let A := crossingNeighbors R S
      (∑ j ∈ ((univ : Finset V) \ S) ×ˢ (univ : Finset V), ∏ i ∈ univ \ S,
        (1 + if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0)) < (2 : ℝ)^L) :
    ∃ (P : Finset (Finset V)) (B : Finset (Sym2 V)),
      IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P ∧
      P.biUnion triEdges ⊆ J ∧
      (∀ e ∈ J \ P.biUnion triEdges, ∀ x ∈ e, x ∈ S) ∧
      P.biUnion triEdges = crossingReserve S (crossingNeighbors (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))) S) ∪ B ∧
      edgesWithin B S ∧ edgesMeetOutside B T ∧
      ∀ v, (B.filter (v ∈ ·)).card ≤ ((univ \ S).filter fun a =>
        v ∈ crossingNeighbors (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))) S a).card := by
  let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  let C' := restrictGraph C R
  let A := crossingNeighbors R S
  have hJdiag (e : Sym2 V) (he : e ∈ J) : ¬ e.IsDiag :=
    (DLP.TypedEncoding.host C).G.not_isDiag_of_mem_edgeFinset (by
      simpa only [← host_edges_eq_edgeFinset] using hJ he)
  have hEe : R.edgeFinset = J := edgeFinset_from_loopless J hJdiag
  have hEdge (e : Sym2 V) : e ∈ R.edgeSet ↔ e ∈ J := by
    simpa only [mem_edgeFinset] using Finset.ext_iff.mp hEe e
  have hn (a : V) (ha : a ∉ S) (b : V) (hb : b ∉ S) : ¬ R.Adj a b := by
    intro hab
    have he : s(a,b) ∈ R.edgeFinset := mem_edgeFinset.mpr hab
    exact houter a ha b hb (hEe ▸ he)
  have hA (a : V) (_ : a ∉ S) : A a ⊆ S := by
    intro x hx
    simp only [A, crossingNeighbors, mem_filter] at hx
    exact hx.1
  obtain ⟨P,B,hP,hcov,hB,hT,hdeg⟩ := crossing_pack_from_slack C' S T A
    hA hK (fun a ha => crossing_neighbors_even R S hdegree hn ha) hslack hbudget
  have he : edges (DLP.TypedEncoding.host C') = J := by
    rw [host_edges_eq_edgeFinset]
    ext e
    rw [mem_edgeFinset]
    exact hEdge e
  have hPJ : P.biUnion triEdges ⊆ J := by
    intro e he'
    obtain ⟨D,hD,hd⟩ := mem_biUnion.mp he'
    rw [← he]
    exact triEdges_subset_edges (hP.1 D hD) hd
  refine ⟨P,B,⟨?_,hP.2⟩,hPJ,?_,hcov,hB,hT,hdeg⟩
  · intro D hD
    apply (DLP.TypedEncoding.isAllowed_iff C D).mpr
    have ht := (DLP.TypedEncoding.isAllowed_iff C' D).mp (hP.1 D hD)
    simp only [C',restrictGraph,mem_filter] at ht
    exact ht.1
  · intro e he x hx
    obtain ⟨heJ,heP⟩ := mem_sdiff.mp he
    have hsplit := Finset.ext_iff.mp (residual_crossing_edges R S hn) e
    simp only [mem_edgeFinset,mem_union,mem_filter] at hsplit
    rcases hsplit.mp ((hEdge e).mpr heJ) with hi | hc
    · exact hi.2 x hx
    · exact (heP (by rw [hcov]; exact mem_union_left _ hc)).elim

end DLP.Published.Lee

#print axioms DLP.Published.Lee.crossing_neighbors_even
#print axioms DLP.Published.Lee.residual_crossing_edges
#print axioms DLP.Published.Lee.finish_crossing_leave
