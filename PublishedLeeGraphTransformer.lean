module

public import PublishedLeePhysical
public import PublishedLeeCyclicEdges

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Transformer
open Finset Classical SimpleGraph DLP.Trades TypedTriangle

private theorem vertices_in_embedded_edges {A V : Type} (f : A ↪ V) (W : Finset V)
    (hf : ∀ v, f v ∈ W) {E : Finset (Sym2 A)} {e : Sym2 V}
    (he : e ∈ embeddedEdges f E) {v : V} (hv : v ∈ e) : v ∈ W := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp he
  obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv
  exact hf u

variable {V A B : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype B]

/-- Lee's cycle transformer applied to an edge-bijective graph homomorphism.
The core has no edge entirely in the blocked set, which contains both roots. -/
theorem graph_transformer_with_stock (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (G : SimpleGraph A) (G' : SimpleGraph B) (π : A → B)
    (heven : ∀ a, Even (G.degree a)) (hinj : Set.InjOn (Sym2.map π) G.edgeSet)
    (himage : Sym2.map π '' G.edgeSet = G'.edgeSet)
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (blocked : Finset V) (hL : ∀ a, L a ∈ blocked) (hR : ∀ b, R b ∈ blocked)
    (hb : ((blocked.card + 3 * G.edgeFinset.card : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ (J : Finset (Sym2 V)) (W : Finset V),
      IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) J
        (embeddedEdges L G.edgeFinset) (embeddedEdges R G'.edgeFinset) ∧
      (∀ e ∈ J, ∃ v ∈ e, v ∉ blocked) ∧
      blocked ⊆ W ∧ W.card ≤ blocked.card + 3 * G.edgeFinset.card ∧
      ∀ e ∈ J, ∀ v ∈ e, v ∈ W := by
  obtain ⟨n, l, next, hlInj, hlcover⟩ := cyclic_edges G heven
  let r := π ∘ l
  have hlmem (i : Fin n) : s(l i, l (next i)) ∈ G.edgeSet := (hlcover _).mpr ⟨i, rfl⟩
  have hrcover (e : Sym2 B) : e ∈ G'.edgeSet ↔ ∃ i, s(r i, r (next i)) = e := by
    rw [← himage]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, rfl⟩ := (hlcover d).mp hd
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨s(l i, l (next i)), hlmem i, rfl⟩
  have hrInj : Function.Injective (fun i => s(r i, r (next i))) := by
    intro i j h
    exact hlInj (hinj (hlmem i) (hlmem j) h)
  have hl (i : Fin n) : l i ≠ l (next i) := (show G.Adj (l i) (l (next i)) from hlmem i).ne
  have hr (i : Fin n) : r i ≠ r (next i) :=
    (show G'.Adj (r i) (r (next i)) from (hrcover _).mpr ⟨i, rfl⟩).ne
  let fe : Fin n ↪ Sym2 A := ⟨fun i => s(l i, l (next i)), hlInj⟩
  have hcc : univ.map fe = G.edgeFinset := by
    ext e
    simp only [mem_map, mem_univ, true_and, mem_edgeFinset]
    exact (hlcover e).symm
  have hn : n = G.edgeFinset.card := by
    simpa only [card_map, card_univ, Fintype.card_fin] using congrArg Finset.card hcc
  obtain ⟨f, hfl, hfr, hf, hfaces, W, hsub, hcard, hW⟩ :=
    embed_transformer_with_stock C hε hlink l r next hl hr L R hLR blocked hL hR
      (by simpa only [Fintype.card_fin, hn] using hb)
  have hleft : embeddedEdges f (edgeFamily l r next {EdgeKind.leftRoot}) = embeddedEdges L G.edgeFinset := by
    ext e
    rw [boundary_left]
    simp only [hfl, embeddedEdges, mem_image, mem_edgeFinset, hlcover]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨s(l i, l (next i)), ⟨i, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hright : embeddedEdges f (edgeFamily l r next {EdgeKind.rightRoot}) = embeddedEdges R G'.edgeFinset := by
    ext e
    rw [boundary_right]
    simp only [hfr, embeddedEdges, mem_image, mem_edgeFinset, hrcover]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨s(r i, r (next i)), ⟨i, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  refine ⟨embeddedEdges f (edgeFamily l r next internalKinds), W, ?_, ?_, hsub, ?_, ?_⟩
  · rw [← hleft, ← hright]
    exact is_transformer C l r next hl hr hlInj hrInj f hfaces
  · intro e he
    exact core_avoids l r next f blocked hf he
  · simpa only [Fintype.card_fin, hn] using hcard
  · intro e he v hv
    exact vertices_in_embedded_edges f W hW he hv

theorem graph_transformer (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (G : SimpleGraph A) (G' : SimpleGraph B) (π : A → B)
    (heven : ∀ a, Even (G.degree a)) (hinj : Set.InjOn (Sym2.map π) G.edgeSet)
    (himage : Sym2.map π '' G.edgeSet = G'.edgeSet)
    (L : A ↪ V) (R : B ↪ V) (hLR : ∀ a b, L a ≠ R b)
    (blocked : Finset V) (hL : ∀ a, L a ∈ blocked) (hR : ∀ b, R b ∈ blocked)
    (hb : ((blocked.card + 3 * G.edgeFinset.card : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ J : Finset (Sym2 V),
      IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) J
        (embeddedEdges L G.edgeFinset) (embeddedEdges R G'.edgeFinset) ∧
      ∀ e ∈ J, ∃ v ∈ e, v ∉ blocked := by
  obtain ⟨J, _, hT, hJ, _⟩ := graph_transformer_with_stock C hε hlink G G' π heven hinj himage
    L R hLR blocked hL hR hb
  exact ⟨J, hT, hJ⟩

end DLP.Published.Lee.Transformer

#print axioms DLP.Published.Lee.Transformer.graph_transformer
#print axioms DLP.Published.Lee.Transformer.graph_transformer_with_stock
