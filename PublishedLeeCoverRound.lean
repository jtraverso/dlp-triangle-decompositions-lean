module

public import PublishedLeeCrossingSlack

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

private theorem packing_edges_subset (H : Host V V) (F : Set (Multiset V))
    {P : Finset (Finset V)} (hP : IsPacking H F P) : P.biUnion triEdges ⊆ edges H := by
  intro e he
  obtain ⟨D,hD,heD⟩ := mem_biUnion.mp he
  exact triEdges_subset_edges (hP.1 D hD) heD

set_option maxHeartbeats 2200000 in
/-- A whole homogeneous cover-down round with explicit finite input budgets.
The packing leaves edges only in its child layer. In that layer, its consumed
edges avoid the protected grandchild and have degree at most `r + d`. -/
theorem cover_round (C : Complex V) (S T : Finset V) (A : V → Finset V)
    {d q K L r : ℕ} (hK : 0 < K) {u b l : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hA : ∀ a, A a ⊆ S \ T) (hX : crossingReserve S A ⊆ edges (DLP.TypedEncoding.host C))
    (hEven : ∀ v, Even ((DLP.TypedEncoding.host C).G.degree v))
    (hThree : 3 ∣ (edges (DLP.TypedEncoding.host C)).card)
    (P : Finset (Finset V))
    (hP : IsPacking (DLP.TypedEncoding.host (coverSeedComplex C S A))
      (DLP.TypedEncoding.types (coverSeedComplex C S A)) P)
    (hdeg : ∀ v, ((edges (DLP.TypedEncoding.host (coverSeedComplex C S A)) \ P.biUnion triEdges).filter
      (v ∈ ·)).card ≤ d)
    (hcenters : ∀ a ∉ S, ∀ v ∉ S, C.graph.Adj a v →
      Fintype.card V*d + q*(2*(d+2*q)) < q*((A a ∩ A v) ∩ C.link a v).card)
    (hsize : ∀ a ∉ S, ((A a).card : ℝ) ≤ u)
    (hrow : ∀ a ∉ S, ∀ x ∈ S, C.graph.Adj a x → l ≤ ((A a ∩ C.link a x).card : ℝ))
    (hpair : ∀ a ∉ S, ∀ v ∉ S, a ≠ v → ((A a ∩ A v).card : ℝ) ≤ b)
    (hcol : ∀ x, (((univ : Finset V) \ S).filter fun a => x ∈ A a).card ≤ r)
    (hslack : (u+d)/2 + L + ((K-1 : ℕ) : ℝ) + (2*d+2*q : ℕ) ≤ l)
    (hbudget : ((((univ : Finset V) \ S).card : ℝ) * Fintype.card V) *
      Real.exp (((u+d) + (b+2*d)*((r+d : ℕ) : ℝ))/K) < (2 : ℝ)^L) :
    ∃ D : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) D ∧
      (∀ e ∈ edges (DLP.TypedEncoding.host C) \ D.biUnion triEdges, ∀ x ∈ e, x ∈ S) ∧
      edgesMeetOutside (layerEdges S (D.biUnion triEdges)) T ∧
      ∀ v, ((layerEdges S (D.biUnion triEdges)).filter (v ∈ ·)).card ≤ r+d := by
  let H := DLP.TypedEncoding.host C
  let F := DLP.TypedEncoding.types C
  obtain ⟨Q,hPQ,_,hout,hinner,hdel,hadd,hgain⟩ := cover_outer_stage C S A
    (fun a => (hA a).trans sdiff_subset) hX P hP hdeg hcenters
  let M := P ∪ Q
  let J := edges H \ M.biUnion triEdges
  let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  let A' := crossingNeighbors R S
  let O := (univ : Finset V) \ S
  have hM : M.biUnion triEdges ⊆ edges H := packing_edges_subset H F hPQ
  have hJ : J ⊆ edges H := sdiff_subset
  have hR : R.edgeFinset = J := edgeFinset_from_loopless J fun e he =>
    H.G.not_isDiag_of_mem_edgeFinset (by rw [← host_edges_eq_edgeFinset]; exact hJ he)
  have heven (v : V) : Even (R.neighborSet v).ncard := by
    simpa only [← ncard_neighborSet] using (residual_divisible H F hEven hThree hM hPQ.isDecomposition).1 v
  have hpool (a : V) : A' a = crossingNeighbourPool J S a := by
    ext x
    simp only [A', crossingNeighbors,crossingNeighbourPool,mem_filter]
    have he := Finset.ext_iff.mp hR s(a,x)
    simp only [mem_edgeFinset,mem_edgeSet] at he
    exact and_congr_right fun _ => he
  have hdel' (a : V) (ha : a ∉ S) : (A a \ A' a).card ≤ 2*d+2*q := by
    rw [hpool]; exact hdel a ha
  have hadd' (a : V) (ha : a ∉ S) : (A' a \ A a).card ≤ d := by
    rw [hpool]; exact hadd a ha
  have hsize' (a : V) (ha : a ∉ S) : ((A' a).card : ℝ) ≤ u+d := by
    have hc : (A' a).card ≤ (A a).card + d := by
      exact (edited_pool_counts (A a) (A' a) ∅ ∅ ∅).2.1.trans (Nat.add_le_add_left (hadd' a ha) _)
    have hcR : ((A' a).card : ℝ) ≤ (A a).card + d := by exact_mod_cast hc
    linarith only [hcR,hsize a ha]
  have hover (a : V) (ha : a ∉ S) (v : V) (hv : v ∉ S) (h : a ≠ v) :
      ((A' a ∩ A' v).card : ℝ) ≤ b+2*d := by
    have hc : (A' a ∩ A' v).card ≤ (A a ∩ A v).card + d+d := by
      exact (edited_pool_counts (A a) (A' a) (A v) (A' v) ∅).2.2.2.trans
        (Nat.add_le_add (Nat.add_le_add_left (hadd' a ha) _) (hadd' v hv))
    have hcR : ((A' a ∩ A' v).card : ℝ) ≤ (A a ∩ A v).card + d+d := by exact_mod_cast hc
    linarith only [hcR,hpair a ha v hv h]
  have hcol' (v : V) : (O.filter fun a => v ∈ A' a).card ≤ r+d := by
    have hs : (O.filter fun a => v ∈ A' a) ⊆
        (O.filter fun a => v ∈ A a) ∪ (O.filter fun a => v ∈ crossingNeighbourPool J S a \ A a) := by
      intro a ha
      obtain ⟨haO,ha'⟩ := mem_filter.mp ha
      by_cases hva : v ∈ A a
      · exact mem_union_left _ (mem_filter.mpr ⟨haO,hva⟩)
      · rw [hpool] at ha'
        exact mem_union_right _ (mem_filter.mpr ⟨haO,mem_sdiff.mpr ⟨ha',hva⟩⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (hcol v) (hgain v)))
  have hmatching := matching_budget_of_overlap O A' hK (by positivity : 0 ≤ u+(d : ℝ))
    (by positivity : 0 ≤ b+2*(d : ℝ)) (fun a ha => hsize' a (mem_sdiff.mp ha).2)
    (fun a ha v hv => hover a (mem_sdiff.mp ha).2 v (mem_sdiff.mp hv).2) hcol' hbudget
  have hdeg' (a : V) (ha : a ∉ S) (x : V) (hx : x ∈ A' a) :
      (A' a).card / 2 + L + (K-1) ≤
        ((A' a).filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x)).card := by
    have hxR : x ∈ S ∧ R.Adj a x := by simpa only [A',crossingNeighbors,mem_filter] using hx
    have hxC : C.graph.Adj a x := by
      have he := Finset.ext_iff.mp hR s(a,x)
      simp only [mem_edgeFinset,mem_edgeSet] at he
      have hh := hJ (he.mp hxR.2)
      simpa only [H,host_edges_eq_edgeFinset,mem_edgeFinset,mem_edgeSet,DLP.TypedEncoding.host] using hh
    have hlink := crossing_link_slack C S T J hJ hinner a (A a) (hA a) x hx
    have hdelR : ((A a \ A' a).card : ℝ) ≤ (2*d+2*q : ℕ) := by exact_mod_cast hdel' a ha
    have hhalf : (((A' a).card / 2 : ℕ) : ℝ) ≤ (u+d)/2 := by
      have hh := Nat.div_mul_le_self (A' a).card 2
      have hhR : (((A' a).card / 2 : ℕ) : ℝ)*2 ≤ (A' a).card := by exact_mod_cast hh
      linarith only [hhR, hsize' a ha]
    suffices hs : (((A' a).card / 2 : ℕ) : ℝ) + L + ((K-1 : ℕ) : ℝ) ≤
        (((A' a).filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x)).card : ℝ) by exact_mod_cast hs
    change (((A a ∩ C.link a x).card : ℝ)) - (A a \ A' a).card ≤
      (((A' a).filter ((crossingLinkGraph (restrictGraph C R) T a).Adj x)).card : ℝ) at hlink
    linarith only [hhalf,hlink,hrow a ha x hxR.1 hxC,hdelR,hslack]
  obtain ⟨U,B,hU,hUJ,hleave,hcov,hB,hT,hBdeg⟩ :=
    finish_crossing_leave C S T J hJ hout heven hK hdeg' hmatching
  have hdis : Disjoint (M.biUnion triEdges) (U.biUnion triEdges) :=
    Finset.disjoint_left.mpr fun e hm hu => (mem_sdiff.mp (hUJ hu)).2 hm
  have hmerge := hPQ.isDecomposition.union hU.isDecomposition hdis
  have hlayer : layerEdges S ((M ∪ U).biUnion triEdges) = B := by
    ext e
    constructor
    · intro he
      obtain ⟨he',heS⟩ := mem_filter.mp he
      rw [hmerge.2.2] at he'
      rcases mem_union.mp he' with hmem | hmem
      · have hEI : e ∈ layerEdges S (edges H) := mem_filter.mpr ⟨hM hmem,heS⟩
        exact ((mem_sdiff.mp (hinner hEI)).2 hmem).elim
      · rw [hcov] at hmem
        rcases mem_union.mp hmem with hc | hc
        · obtain ⟨a,ha,x,_,rfl⟩ := (mem_filter.mp hc).2
          exact (ha (heS a (Sym2.mem_mk_left _ _))).elim
        · exact hc
    · intro he
      refine mem_filter.mpr ⟨?_,hB e he⟩
      rw [hmerge.2.2,hcov]
      exact mem_union_right _ (mem_union_right _ he)
  refine ⟨M ∪ U,⟨hmerge.1,hmerge.2.1⟩,?_ ,?_ ,?_⟩
  · intro e he
    obtain ⟨heH,hn⟩ := mem_sdiff.mp he
    rw [hmerge.2.2] at hn
    exact hleave e (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heH,fun h => hn (mem_union_left _ h)⟩,
      fun h => hn (mem_union_right _ h)⟩)
  · rwa [hlayer]
  · intro v
    rw [hlayer]
    exact (hBdeg v).trans (hcol' v)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_round
