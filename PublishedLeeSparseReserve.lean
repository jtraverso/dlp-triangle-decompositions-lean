module

public import PublishedLeeInduced
public import PublishedLeeTerminalReserve

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V U : Type} [Fintype V] [Fintype U]

private theorem embeddedEdges_map_comp {X Y Z : Type*} (f : X ↪ Y) (g : Y ↪ Z)
    (E : Finset (Sym2 X)) : (embeddedEdges f E).map g.sym2Map = embeddedEdges (f.trans g) E := by
  rw [map_eq_image]
  simp [embeddedEdges, image_image, Sym2.map_map, Function.comp_def, Function.Embedding.sym2Map_apply]

set_option maxHeartbeats 1600000 in
/-- Reserve a bounded set of vertices of the terminal core and its exterior,
with no reserved edge inside the first vortex layer. -/
theorem sparse_terminal_reserve (C : Complex V) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4+ε)*C.order ≤ ((C.link u v).card : ℝ))
    (child : Finset V) (hchild : (child.card : ℝ) ≤ ε*C.order/4)
    (L : U ↪ V)
    (hb : ((Fintype.card U + 2 ^ (Fintype.card U).choose 2 *
      (34*(Fintype.card U).choose 2+1) : ℕ) : ℝ) ≤ ε*C.order/8) :
    ∃ (A : Finset (Sym2 V)) (W : Finset V),
      W ⊆ (univ \ child) ∪ univ.map L ∧
      W.card ≤ Fintype.card U + 2 ^ (Fintype.card U).choose 2 * (34*(Fintype.card U).choose 2+1) ∧
      edgesWithin A W ∧ edgesMeetOutside A child ∧
      (∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D) ∧
      ∀ G : SimpleGraph U, (∀ u, Even (G.degree u)) → 3 ∣ G.edgeFinset.card →
        ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
          (A ∪ embeddedEdges L G.edgeFinset) D := by
  let root : Finset V := univ.map L
  let S : Finset V := (univ \ child) ∪ root
  letI : DecidableEq ↥S := Classical.decEq _
  let e := sliceEmbedding S
  let L' : U ↪ ↥S := ⟨fun u => ⟨L u, mem_union_right _ (mem_map.mpr ⟨u,mem_univ _,rfl⟩)⟩,
    fun _ _ h => L.injective (congrArg Subtype.val h)⟩
  let R : Finset ↥S := univ.map L'
  have hR : R.card = Fintype.card U := by simp [R]
  have hLe : L'.trans e = L := by ext u; rfl
  have hdel : (univ \ S).card ≤ child.card := by
    apply card_le_card
    intro v hv
    by_contra! hc
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hc⟩))
  let C' : Complex ↥S := inducedComplex C S
  have hord : C'.order = S.card := by simp [Complex.order]
  have hord_le : C'.order ≤ C.order := by
    rw [hord, Complex.order]
    exact_mod_cast card_le_univ S
  have hz := C.order_nonneg
  have hremoved : ((univ \ S).card : ℝ) ≤ ε * C.order / 4 :=
    (by exact_mod_cast hdel : ((univ \ S).card : ℝ) ≤ child.card).trans hchild
  have hhalf : C.order / 2 ≤ C'.order := by
    have hparts := card_sdiff_add_card_eq_card (subset_univ S)
    have hsum : ((univ \ S).card : ℝ) + C'.order = C.order := by
      rw [hord, Complex.order]
      exact_mod_cast (by simpa only [card_univ] using hparts : (univ \ S).card + S.card = Fintype.card V)
    nlinarith only [hsum, hremoved, mul_le_mul_of_nonneg_right hε1 hz]
  have hlink' (u v : ↥S) (hne : u ≠ v) : (3/4+ε/2)*C'.order ≤ ((C'.link u v).card : ℝ) := by
    have hlink₀ := hlink u.val v.val (Subtype.val_injective.ne hne)
    have hlink₁ := inducedComplex_link_lower C S u v
    have hprod := mul_le_mul_of_nonneg_left hord_le (show 0 ≤ 3/4+ε/2 by positivity)
    linarith only [hprod, hremoved, hlink₀, hlink₁, mul_nonneg hε hz]
  have hb' : ((R.card + 2 ^ (Fintype.card U).choose 2 *
      (34*(Fintype.card U).choose 2+1) : ℕ) : ℝ) ≤ (ε/2)*C'.order/2 := by
    rw [hR]
    refine hb.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hε]
  obtain ⟨A, W, _, hW, hInside, hOutside, ⟨D, hD, _⟩, hAbs⟩ := terminal_reserve C'
    (by linarith : ε/2 ≤ 1/4) hlink' L' R (fun u => mem_map.mpr ⟨u,mem_univ _,rfl⟩) hb'
  refine ⟨A.map e.sym2Map, W.map e, ?_, ?_, ?_, ?_,
    ⟨_, inducedComplex_decomposition C S hD⟩, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    exact x.property
  · simpa only [card_map, hR] using hW
  · intro d hd v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hd
    change v ∈ Sym2.map e a at hv
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hv
    exact mem_map.mpr ⟨x, hInside a ha x hx, rfl⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hd
    obtain ⟨x, hx, hxR⟩ := hOutside a ha
    refine ⟨e x, Sym2.mem_map.mpr ⟨x,hx,rfl⟩, ?_⟩
    intro hxc
    rcases mem_union.mp x.property with hout | hroot
    · exact (mem_sdiff.mp hout).2 hxc
    · obtain ⟨u, _, hu⟩ := mem_map.mp hroot
      exact hxR (mem_map.mpr ⟨u,mem_univ _,Subtype.val_injective hu⟩)
  · intro G hEven hCount
    obtain ⟨_, DG, hDG, _⟩ := hAbs G hEven hCount
    have h := inducedComplex_decomposition C S hDG
    rw [map_union, embeddedEdges_map_comp, hLe] at h
    exact ⟨_, h⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.sparse_terminal_reserve
