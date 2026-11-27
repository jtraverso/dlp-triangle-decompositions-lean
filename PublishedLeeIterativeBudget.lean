module

public import PublishedLeeSliceBudget
public import PublishedLeeTerminalCompletion

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V : Type} [Fintype V]

set_option maxHeartbeats 800000 in
theorem residualSlice_divisible (C : Complex V) (S : Finset V)
    {E : Finset (Sym2 V)} (hE : E ⊆ edges (DLP.TypedEncoding.host C)) {D : Finset (Finset V)}
    (hD : IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) E D)
    (heven : ∀ v, Even ((DLP.TypedEncoding.host C).G.degree v))
    (hthree : 3 ∣ (edges (DLP.TypedEncoding.host C)).card)
    (hCore : ∀ e ∈ edges (DLP.TypedEncoding.host C) \ E, ∀ v ∈ e, v ∈ S) :
    let R := residualSlice C (edges (DLP.TypedEncoding.host C) \ E) S
    (∀ v, Even ((DLP.TypedEncoding.host R).G.degree v)) ∧
      3 ∣ (edges (DLP.TypedEncoding.host R)).card := by
  let J := edges (DLP.TypedEncoding.host C) \ E
  let R := residualSlice C J S
  let L := sliceEmbedding S
  obtain ⟨G,hG,hGc,himage⟩ := terminal_leave_graph (DLP.TypedEncoding.host C)
    (DLP.TypedEncoding.types C) heven hthree L hE hD
    (fun a ha v hv => ⟨⟨v,hCore a ha v hv⟩,rfl⟩)
  change embeddedEdges L G.edgeFinset = J at himage
  have heq : R.graph = G := by
    ext u v
    rw [residualSlice_adj C J sdiff_subset S]
    change L.sym2Map s(u,v) ∈ J ↔ G.Adj u v
    rw [← himage]
    simp only [embeddedEdges,mem_image,mem_edgeFinset]
    constructor
    · rintro ⟨a,ha,he⟩
      have ha' : a = s(u,v) := L.sym2Map.injective he
      subst a
      exact ha
    · intro ha
      exact ⟨s(u,v),ha,rfl⟩
  change (∀ v, Even (R.graph.degree v)) ∧ 3 ∣ (edges (DLP.TypedEncoding.host R)).card
  constructor
  · intro v
    rw [← ncard_neighborSet,heq,ncard_neighborSet]
    exact hG v
  · rw [host_edges_eq_edgeFinset]
    change 3 ∣ R.graph.edgeFinset.card
    simpa only [edgeFinset_card,Set.fintypeCard_eq_ncard,heq] using hGc

/-- The part of the new consumption inside the child is exactly the lifted
local consumption provided the child was protected before this round. -/
theorem layerEdges_round_update (S T : Finset V) (E : Finset (Sym2 V))
    (hE : edgesMeetOutside E T) (B : Finset (Sym2 ↥S)) :
    layerEdges T (E ∪ B.map (sliceEmbedding S).sym2Map) =
      (layerEdges (vertexSlice S T) B).map (sliceEmbedding S).sym2Map := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    rcases mem_union.mp hd with hd | hd
    · obtain ⟨v,hv,hnot⟩ := hE d hd
      exact False.elim (hnot (ht v hv))
    · obtain ⟨e,he,rfl⟩ := mem_map.mp hd
      refine mem_map.mpr ⟨e,?_,rfl⟩
      simp only [layerEdges,mem_filter]
      refine ⟨he,?_⟩
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,ht _ (Sym2.mem_map.mpr ⟨v,hv,rfl⟩)⟩
  · intro hd
    obtain ⟨e,he,rfl⟩ := mem_map.mp hd
    simp only [layerEdges,mem_filter] at he
    obtain ⟨he,ht⟩ := he
    refine mem_filter.mpr ⟨mem_union_right _ (mem_map.mpr ⟨e,he,rfl⟩),?_⟩
    intro v hv
    change v ∈ Sym2.map (sliceEmbedding S) e at hv
    obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
    exact (mem_filter.mp (ht w hw)).2

theorem layerEdges_round_protection (S T W : Finset V) (hW : W ⊆ T)
    (E : Finset (Sym2 V)) (hE : edgesMeetOutside E T) (B : Finset (Sym2 ↥S))
    (hB : edgesMeetOutside (layerEdges (vertexSlice S T) B) (vertexSlice S W)) :
    edgesMeetOutside (E ∪ B.map (sliceEmbedding S).sym2Map) W := by
  intro d hd
  by_contra! h
  have hd' : d ∈ layerEdges T (E ∪ B.map (sliceEmbedding S).sym2Map) :=
    mem_filter.mpr ⟨hd,fun v hv => hW (h v hv)⟩
  rw [layerEdges_round_update S T E hE B] at hd'
  obtain ⟨e,he,rfl⟩ := mem_map.mp hd'
  obtain ⟨v,hv,hnot⟩ := hB _ he
  exact hnot (mem_filter.mpr ⟨mem_univ _,h _ (Sym2.mem_map.mpr ⟨v,hv,rfl⟩)⟩)

theorem layerEdges_round_degree (S T : Finset V) (hT : T ⊆ S) (E : Finset (Sym2 V))
    (hE : edgesMeetOutside E T) (B : Finset (Sym2 ↥S)) (v : ↥T) :
    ((layerEdges T (E ∪ B.map (sliceEmbedding S).sym2Map)).filter ((v : V) ∈ ·)).card =
      ((layerEdges (vertexSlice S T) B).filter ((⟨v.val,hT v.property⟩ : ↥S) ∈ ·)).card := by
  rw [layerEdges_round_update S T E hE B]
  let f := (sliceEmbedding S).sym2Map
  let u : ↥S := ⟨v.val,hT v.property⟩
  let F := layerEdges (vertexSlice S T) B
  have h : ((F.map f).filter ((v : V) ∈ ·)) = (F.filter (u ∈ ·)).map f := by
    ext d
    simp only [mem_map,mem_filter]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hv⟩
      change (v : V) ∈ Sym2.map (sliceEmbedding S) a at hv
      obtain ⟨x,hx,hxv⟩ := Sym2.mem_map.mp hv
      exact ⟨a,⟨ha,(Subtype.val_injective hxv : x = u) ▸ hx⟩,rfl⟩
    · rintro ⟨a,⟨ha,hv⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,Sym2.mem_map.mpr ⟨u,hv,rfl⟩⟩
  change ((F.map f).filter ((v : V) ∈ ·)).card = _
  rw [h,card_map]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.residualSlice_divisible
#print axioms DLP.Published.Lee.layerEdges_round_update
#print axioms DLP.Published.Lee.layerEdges_round_protection
#print axioms DLP.Published.Lee.layerEdges_round_degree
