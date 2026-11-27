module

public import PublishedLeeExclusiveAbsorber
public import RequestProject.TypedTriangle.LinkRobust
public import RequestProject.TypedTriangle.Monitor

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V U I : Type} [Fintype V] [Fintype U]

theorem host_edges_eq_edgeFinset (H : Host V I) : edges H = H.G.edgeFinset := by
  ext e
  simp [edges, mem_edgeFinset]

omit [Fintype V] in
theorem edgeFinset_from_loopless (E : Finset (Sym2 V)) (h : ∀ e ∈ E, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
  exact ⟨And.left, fun he => ⟨he, h e he⟩⟩

private theorem nbrsIn_graph (G : SimpleGraph V) (v : V)
    [Fintype G.edgeSet] [Fintype (G.neighborSet v)] :
    nbrsIn G.edgeFinset v = G.neighborFinset v := by
  ext w
  simp only [nbrsIn, mem_filter, mem_erase, mem_univ, and_true, mem_edgeFinset,
    SimpleGraph.mem_edgeSet, mem_neighborFinset]
  exact ⟨And.right, fun hw => ⟨hw.ne.symm, hw⟩⟩

private theorem nbrsIn_sdiff (A B : Finset (Sym2 V)) (v : V) :
    nbrsIn (A \ B) v = nbrsIn A v \ nbrsIn B v := by
  ext w
  simp only [nbrsIn, mem_filter, mem_erase, mem_univ, and_true, mem_sdiff]
  tauto

/-- Triangle removal preserves the even degrees and the edge count modulo
three, including for a packing whose complement is far from dense. -/
theorem residual_divisible (H : Host V I) (F : Set (Multiset I))
    (hdegree : ∀ v, Even (H.G.degree v)) (hcard : 3 ∣ (edges H).card)
    {E : Finset (Sym2 V)} (hE : E ⊆ edges H) {D : Finset (Finset V)}
    (hD : IsDecomposition H F E D) :
    let R := SimpleGraph.fromEdgeSet (↑(edges H \ E) : Set (Sym2 V))
    (∀ v, Even (R.degree v)) ∧ 3 ∣ R.edgeFinset.card := by
  let R := SimpleGraph.fromEdgeSet (↑(edges H \ E) : Set (Sym2 V))
  have hR : R.edgeFinset = edges H \ E := edgeFinset_from_loopless _ fun e he =>
    H.G.not_isDiag_of_mem_edgeFinset (by simpa only [← host_edges_eq_edgeFinset H] using (mem_sdiff.mp he).1)
  have hn (v : V) : nbrsIn E v ⊆ nbrsIn (edges H) v := by
    intro w hw
    obtain ⟨hErase, hEdge⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hErase, hE hEdge⟩
  constructor
  · intro v
    change Even (R.degree v)
    rw [← card_neighborFinset_eq_degree, ← nbrsIn_graph, hR, nbrsIn_sdiff, card_sdiff_of_subset (hn v)]
    apply Even.tsub
    · rw [host_edges_eq_edgeFinset H, nbrsIn_graph, card_neighborFinset_eq_degree]
      exact hdegree v
    · have hstar := packing_star_count (show IsPacking H F D from ⟨hD.1, hD.2.1⟩) v
      rw [hD.2.2] at hstar
      rw [← hstar]
      exact ⟨(D.filter (v ∈ ·)).card, by omega⟩
  · change 3 ∣ R.edgeFinset.card
    rw [hR, card_sdiff_of_subset hE]
    exact Nat.dvd_sub hcard ⟨D.card, (TypedTriangle.decomp_card hD).symm⟩

/-- Pull a graph entirely supported on the terminal core back to its root
type. This preserves both divisibility conditions and the literal edge set. -/
theorem pullback_divisible (R : SimpleGraph V) (L : U ↪ V)
    (hCore : ∀ e ∈ R.edgeFinset, ∀ v ∈ e, v ∈ Set.range L)
    (hEven : ∀ v, Even (R.degree v)) (hcard : 3 ∣ R.edgeFinset.card) :
    (∀ u, Even ((R.comap L).degree u)) ∧ 3 ∣ (R.comap L).edgeFinset.card ∧
      embeddedEdges L (R.comap L).edgeFinset = R.edgeFinset := by
  have hmap : (R.comap L).map L = R := by
    refine le_antisymm (map_comap_le L R) ?_
    intro u v huv
    have he : s(u,v) ∈ R.edgeFinset := mem_edgeFinset.mpr huv
    obtain ⟨x, hx⟩ := hCore _ he u (by simp)
    obtain ⟨y, hy⟩ := hCore _ he v (by simp)
    exact (map_adj L (R.comap L) u v).mpr ⟨x, y, by change R.Adj (L x) (L y); simpa [hx, hy], hx, hy⟩
  have hnat : ((R.comap L).map L).edgeSet.ncard = (R.comap L).edgeSet.ncard := by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using card_edgeFinset_map L (R.comap L)
  rw [hmap] at hnat
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hn : (R.neighborSet (L u)).ncard = ((R.comap L).neighborSet u).ncard := by
      calc
        (R.neighborSet (L u)).ncard = (((R.comap L).map L).neighborSet (L u)).ncard := by rw [hmap]
        _ = ((R.comap L).neighborSet u).ncard := by
          rw [neighborSet_map, Set.ncard_image_of_injective _ L.injective]
    rw [← ncard_neighborSet, ← hn, ncard_neighborSet]
    exact hEven (L u)
  · simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hcard ⊢
    rwa [← hnat]
  · ext e
    have he := congrArg SimpleGraph.edgeSet hmap
    rw [edgeSet_map] at he
    change e ∈ (embeddedEdges L (R.comap L).edgeFinset : Finset (Sym2 V)) ↔ e ∈ R.edgeFinset
    rw [mem_edgeFinset, ← he]
    simp [embeddedEdges, mem_edgeFinset, Function.Embedding.sym2Map_apply]

omit [Fintype V] [Fintype U] in
theorem sts_order_arithmetic (n : ℕ) (h : n % 6 = 1 ∨ n % 6 = 3) :
    Even (n-1) ∧ 3 ∣ n.choose 2 := by
  let m := (n-1)/2
  have hm : n-1 = 2*m := by dsimp [m]; omega
  have hchoose : n.choose 2 = n*m := by
    calc
      _ = n * (n-1) / 2 := Nat.choose_two_right n
      _ = 2 * (n*m) / 2 := by rw [hm]; ring
      _ = n*m := Nat.mul_div_cancel_left _ (by decide)
  refine ⟨⟨m, by omega⟩, ?_⟩
  rw [hchoose]
  rcases h with h₁ | h₃
  · exact (show 3 ∣ m by dsimp [m]; omega).mul_left n
  · exact (show 3 ∣ n by omega).mul_right m

end DLP.Published.Lee

#print axioms DLP.Published.Lee.residual_divisible
#print axioms DLP.Published.Lee.pullback_divisible
#print axioms DLP.Published.Lee.sts_order_arithmetic
