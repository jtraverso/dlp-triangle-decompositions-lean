module

public import PublishedLeeSubdivisionFamily

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical TypedTriangle DLP.Trades

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I]

omit [Fintype V] [Fintype A] [Fintype I] in
def cellVertex (l r : I → A) (i : I) (j : Fin 5) : Vertex A I :=
  match j.val with
  | 0 => .inl (l i)
  | 1 => .inl (r i)
  | 2 => fresh i 1
  | 3 => fresh i 0
  | _ => fresh i 2

omit [Fintype V] [Fintype A] [Fintype I] in
theorem cellVertex_injective (l r : I → A) (i : I) (hne : l i ≠ r i) :
    Function.Injective (cellVertex l r i) := by
  intro j k h
  fin_cases j <;> fin_cases k <;> simp [cellVertex, fresh, hne, Ne.symm hne] at h ⊢

omit [Fintype V] [Fintype A] [Fintype I] in
def coreCell (f : Vertex A I ↪ V) (l r : I → A) (i : I) : Finset (Sym2 V) :=
  {s(f (.inl (l i)), f (fresh i 1)), s(f (.inl (r i)), f (fresh i 1))}

omit [Fintype V] [Fintype A] [Fintype I] in
def rootCell (f : Vertex A I ↪ V) (l r : I → A) (i : I) : Finset (Sym2 V) :=
  {s(f (.inl (l i)), f (.inl (r i)))}

omit [Fintype V] [Fintype A] [Fintype I] in
def pathCell (f : Vertex A I ↪ V) (l r : I → A) (i : I) : Finset (Sym2 V) :=
  {s(f (.inl (l i)), f (fresh i 0)), s(f (fresh i 1), f (fresh i 0)),
    s(f (.inl (r i)), f (fresh i 2)), s(f (fresh i 1), f (fresh i 2))}

omit [Fintype V] [Fintype A] [Fintype I] in
theorem mem_pathCell (f : Vertex A I ↪ V) (l r : I → A) (i : I) (e : Sym2 V) :
    e ∈ pathCell f l r i ↔ ∃ j, Sym2.map f (pathEdge l r i j) = e := by
  simp only [pathCell, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, Sym2.eq_swap⟩
    · exact ⟨3, Sym2.eq_swap⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))

omit [Fintype V] [Fintype A] [Fintype I] in
theorem cell_covered (f : Vertex A I ↪ V) (l r : I → A) (i : I) {e : Sym2 V}
    (he : e ∈ coreCell f l r i ∪ rootCell f l r i ∪ pathCell f l r i) :
    ∃ t, Sym2.map f (pieceEdge l r i t) = e := by
  rcases mem_union.mp he with h | h
  · rcases mem_union.mp h with h | h
    · simp only [coreCell, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨.leftRay, rfl⟩
      · exact ⟨.rightRay, rfl⟩
    · rw [rootCell, mem_singleton] at h
      subst e
      exact ⟨.root, rfl⟩
  · obtain ⟨j, hj⟩ := (mem_pathCell f l r i e).mp h
    exact ⟨.path j, hj⟩

omit [Fintype V] in
theorem path_cells_eq (f : Vertex A I ↪ V) (l r : I → A) :
    univ.biUnion (pathCell f l r) = embeddedEdges f (graph l r).edgeFinset := by
  rw [graph_edgeFinset]
  ext e
  constructor
  · rintro he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    obtain ⟨j, hj⟩ := (mem_pathCell f l r i e).mp hi
    exact mem_image.mpr ⟨pathEdge l r i j, mem_map.mpr ⟨(i,j), mem_univ _, rfl⟩, hj⟩
  · rintro he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp hd
    exact mem_biUnion.mpr ⟨i, mem_univ _, (mem_pathCell f l r i _).mpr ⟨j, rfl⟩⟩

/-- The simultaneous subdivision is a physical transformer with budget three
fresh vertices per original edge. Every new edge meets the fresh set. -/
theorem subdivide_family (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (l r : I → A) (hne : ∀ i, l i ≠ r i) (hinj : Function.Injective (fun i => s(l i,r i)))
    (L : A ↪ V) (blocked : Finset V) (hL : ∀ a, L a ∈ blocked)
    (hbudget : ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ (f : Vertex A I ↪ V) (W : Finset V) (J : Finset (Sym2 V)),
      blocked ⊆ W ∧ W.card ≤ blocked.card + 3 * Fintype.card I ∧
      (∀ a, f (.inl a) = L a) ∧ (∀ i j, f (fresh i j) ∉ blocked) ∧ (∀ v, f v ∈ W) ∧
      IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) J
        (univ.image (fun i => s(L (l i), L (r i)))) (embeddedEdges f (graph l r).edgeFinset) ∧
      (∀ e ∈ J ∪ embeddedEdges f (graph l r).edgeFinset, ∃ v ∈ e, v ∉ blocked) ∧
      ∀ e ∈ J ∪ embeddedEdges f (graph l r).edgeFinset, ∀ v ∈ e, v ∈ W := by
  obtain ⟨f, hf, hF, htri⟩ := embed_subdivision_vertices C hε hlink l r hne L blocked hL hbudget
  let W := blocked ∪ univ.image (fun ij : I × Fin 3 => f (fresh ij.1 ij.2))
  have hWcard : W.card ≤ blocked.card + 3 * Fintype.card I := by
    have h := card_union_le blocked (univ.image (fun ij : I × Fin 3 => f (fresh ij.1 ij.2)))
    have hc : (univ.image (fun ij : I × Fin 3 => f (fresh ij.1 ij.2))).card ≤ Fintype.card I * 3 := by
      simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using
        (card_image_le (s := (univ : Finset (I × Fin 3))) (f := fun ij => f (fresh ij.1 ij.2)))
    change W.card ≤ _ at h
    omega
  have hW (v : Vertex A I) : f v ∈ W := by
    cases v with
    | inl a => exact mem_union_left _ (hf a ▸ hL a)
    | inr ij => exact mem_union_right _ (mem_image.mpr ⟨ij, mem_univ _, rfl⟩)
  have hCell (i : I) : IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (coreCell f l r i) (rootCell f l r i) (pathCell f l r i) := by
    let g : Fin 5 ↪ V := (⟨cellVertex l r i, cellVertex_injective l r i (hne i)⟩ : Fin 5 ↪ Vertex A I).trans f
    have h₀ : C.Tri (g 0) (g 1) (g 2) := by
      change C.Tri (f (.inl (l i))) (f (.inl (r i))) (f (fresh i 1))
      simpa only [hf] using (htri i).1
    have h₁ : C.Tri (g 0) (g 2) (g 3) := by
      change C.Tri (f (.inl (l i))) (f (fresh i 1)) (f (fresh i 0))
      simpa only [hf] using (htri i).2.1
    have h₂ : C.Tri (g 1) (g 2) (g 4) := by
      change C.Tri (f (.inl (r i))) (f (fresh i 1)) (f (fresh i 2))
      simpa only [hf] using (htri i).2.2
    exact edge_subdivision_transformer C g h₀ h₁ h₂
  have hDis : (↑(univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => coreCell f l r i ∪ rootCell f l r i ∪ pathCell f l r i) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨t, ht⟩ := cell_covered f l r i hi
    obtain ⟨u, hu⟩ := cell_covered f l r j hj
    have hi' := pieceEdge_injective l r hne hinj
    have he := (Sym2.map.injective f.injective) (ht.trans hu.symm)
    have h : (i,t) = (j,u) := @hi' (i,t) (j,u) he
    exact hij (congrArg Prod.fst h)
  have hroot : univ.biUnion (rootCell f l r) = univ.image (fun i => s(L (l i), L (r i))) := by
    ext e
    simp [rootCell, mem_biUnion, mem_image, hf, eq_comm]
  have hT := Transformer.transform_biUnion univ (coreCell f l r) (rootCell f l r) (pathCell f l r)
    (fun i _ => hCell i) hDis
  rw [hroot, path_cells_eq] at hT
  refine ⟨f, W, univ.biUnion (coreCell f l r), subset_union_left, hWcard, hf, hF, hW, hT, ?_, ?_⟩
  · rw [← path_cells_eq]
    intro e he
    rcases mem_union.mp he with hc | hp
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
      simp only [coreCell, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact ⟨f (fresh i 1), by simp, hF i 1⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
      simp only [pathCell, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨f (fresh i 0), by simp, hF i 0⟩
      · exact ⟨f (fresh i 0), by simp, hF i 0⟩
      · exact ⟨f (fresh i 2), by simp, hF i 2⟩
      · exact ⟨f (fresh i 2), by simp, hF i 2⟩
  · intro e he v hv
    rcases mem_union.mp he with hc | hp
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
      simp only [coreCell, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hW _
    · obtain ⟨d, _, rfl⟩ := mem_image.mp hp
      obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv
      exact hW a

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.subdivide_family
