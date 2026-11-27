module

public import PublishedLeeVortexTransport

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

def vertexSlice (S T : Finset V) : Finset ↥S := univ.filter fun v => (v : V) ∈ T

omit [Fintype V] in
theorem vertexSlice_map (S T : Finset V) (hT : T ⊆ S) :
    (vertexSlice S T).map (sliceEmbedding S) = T := by
  ext v
  simp only [vertexSlice,mem_map,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨x,hx,hv⟩ => hv ▸ hx,fun hv => ⟨⟨v,hT hv⟩,hv,rfl⟩⟩

omit [Fintype V] in
theorem vertexSlice_card (S T : Finset V) (hT : T ⊆ S) :
    (vertexSlice S T).card = T.card := by
  simpa only [card_map] using congrArg Finset.card (vertexSlice_map S T hT)

theorem residualSlice_adj (C : Complex V) (J : Finset (Sym2 V))
    (hJ : J ⊆ edges (DLP.TypedEncoding.host C)) (S : Finset V) (u v : ↥S) :
    (residualSlice C J S).graph.Adj u v ↔ s((u : V),(v : V)) ∈ J := by
  have h := residualSlice_mem_edges C J hJ S s(u,v)
  simp only [host_edges_eq_edgeFinset,mem_edgeFinset,mem_edgeSet] at h
  exact h

/-- Every absent neighbour corresponds to a consumed edge in the active layer. -/
theorem residualSlice_missing_nbrs (C : Complex V) (hcomplete : C.graph = ⊤)
    (S : Finset V) (E : Finset (Sym2 V)) (u : ↥S) :
    let R := residualSlice C (edges (DLP.TypedEncoding.host C) \ E) S
    (univ \ R.nbrs u).card ≤ ((layerEdges S E).filter ((u : V) ∈ ·)).card + 1 := by
  let J := edges (DLP.TypedEncoding.host C) \ E
  let R := residualSlice C J S
  have he (v : ↥S) (huv : v ≠ u) : s((u : V),(v : V)) ∈ edges (DLP.TypedEncoding.host C) := by
    simp only [host_edges_eq_edgeFinset,mem_edgeFinset,mem_edgeSet]
    change C.graph.Adj (u : V) (v : V)
    rw [hcomplete,top_adj]
    exact Subtype.val_injective.ne huv.symm
  let f : ↥S ↪ Sym2 V := ⟨fun v => s((u : V),(v : V)), fun v w h => by
    apply Subtype.val_injective
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1⟩
  have hsub : ((univ \ R.nbrs u).erase u).map f ⊆ (layerEdges S E).filter ((u : V) ∈ ·) := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hd
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have hv' := (mem_sdiff.mp hv).2
    have hE : s((u : V),(v : V)) ∈ E := by
      by_contra hnot
      exact hv' (R.mem_nbrs.mpr ((residualSlice_adj C J sdiff_subset S u v).mpr
        (mem_sdiff.mpr ⟨he v hne,hnot⟩)))
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨hE,?_⟩,Sym2.mem_mk_left _ _⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with hw | hw
    · exact hw.symm ▸ u.property
    · exact hw.symm ▸ v.property
  have hcard := card_le_card hsub
  rw [card_map] at hcard
  have hm : u ∈ univ \ R.nbrs u :=
    mem_sdiff.mpr ⟨mem_univ _,fun hu => (R.mem_nbrs.mp hu).ne rfl⟩
  have heq := card_erase_add_one hm
  change (univ \ R.nbrs u).card ≤ _
  omega

set_option maxHeartbeats 1600000 in
theorem residualSlice_link_lower (C : Complex V) (J : Finset (Sym2 V))
    (S T : Finset V) (hT : T ⊆ S) (u v : ↥S)
    (h : (residualSlice C J S).graph.Adj u v) :
    let R := residualSlice C J S
    ((((C.link (u : V) (v : V)) ∩ T).card : ℝ)) -
      (univ \ R.nbrs u).card - (univ \ R.nbrs v).card ≤
      (((R.link u v ∩ vertexSlice S T).card : ℝ)) := by
  let R := residualSlice C J S
  let B := inducedComplex C S
  let A := vertexSlice S T
  have hmap : ((B.link u v ∩ A).map (sliceEmbedding S)) = C.link u.val v.val ∩ T := by
    rw [map_inter,inducedComplex_link,vertexSlice_map S T hT,inter_assoc,inter_eq_right.mpr hT]
  have hcard : (B.link u v ∩ A).card = (C.link u.val v.val ∩ T).card := by
    rw [← hmap,card_map]
  have hsub : (((B.link u v ∩ A) \ (univ \ R.nbrs u)) \ (univ \ R.nbrs v)) ⊆ R.link u v ∩ A := by
    intro w hw
    obtain ⟨hw,hwv⟩ := mem_sdiff.mp hw
    obtain ⟨hw,hwu⟩ := mem_sdiff.mp hw
    obtain ⟨hw,hwa⟩ := mem_inter.mp hw
    have hu : w ∈ R.nbrs u := by
      simpa only [mem_sdiff,mem_univ,true_and,not_not] using hwu
    have hv : w ∈ R.nbrs v := by
      simpa only [mem_sdiff,mem_univ,true_and,not_not] using hwv
    refine mem_inter.mpr ⟨?_,hwa⟩
    apply R.mem_link.mpr
    have hface : B.Tri u v w := B.mem_link.mp hw
    have hclique : R.graph.IsNClique 3 ({u,v,w} : Finset ↥S) :=
      is3Clique_triple_iff.mpr ⟨h,R.mem_nbrs.mp hu,R.mem_nbrs.mp hv⟩
    change {u,v,w} ∈ (restrictGraph B R.graph).faces
    simp only [restrictGraph,mem_filter]
    exact ⟨hface,hclique⟩
  have hn : (((((B.link u v ∩ A) \ (univ \ R.nbrs u)) \ (univ \ R.nbrs v)).card : ℝ)) ≤
      ((R.link u v ∩ A).card : ℝ) := by exact_mod_cast card_le_card hsub
  change _ ≤ ((R.link u v ∩ A).card : ℝ)
  rw [← hcard]
  linarith only [hn,card_sdiff_lower (B.link u v ∩ A) (univ \ R.nbrs u),
    card_sdiff_lower ((B.link u v ∩ A) \ (univ \ R.nbrs u)) (univ \ R.nbrs v)]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.vertexSlice_card
#print axioms DLP.Published.Lee.residualSlice_missing_nbrs
#print axioms DLP.Published.Lee.residualSlice_link_lower
