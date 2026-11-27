module

public import PublishedLeeTerminalReserve
public import PublishedLeeResidualDivisibility

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V U : Type} [Fintype V] [Fintype U]

set_option maxHeartbeats 1600000 in
/-- Express a leave supported on the terminal core as its actual finite graph,
carrying divisibility over from the ambient packing. -/
theorem terminal_leave_graph {I : Type} (H : Host V I) (F : Set (Multiset I))
    (hEven : ∀ v, Even (H.G.degree v)) (hCount : 3 ∣ (edges H).card)
    (L : U ↪ V) {E : Finset (Sym2 V)} (hE : E ⊆ edges H) {D : Finset (Finset V)}
    (hD : IsDecomposition H F E D)
    (hCore : ∀ e ∈ edges H \ E, ∀ v ∈ e, v ∈ Set.range L) :
    ∃ G : SimpleGraph U, (∀ u, Even (G.degree u)) ∧ 3 ∣ G.edgeFinset.card ∧
      embeddedEdges L G.edgeFinset = edges H \ E := by
  let J := edges H \ E
  let R := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  have hR : R.edgeFinset = J := edgeFinset_from_loopless _ fun e he =>
    H.G.not_isDiag_of_mem_edgeFinset (by simpa only [← host_edges_eq_edgeFinset H] using (mem_sdiff.mp he).1)
  have hRE (e : Sym2 V) : e ∈ R.edgeSet ↔ e ∈ edges H \ E := by
    simpa only [mem_edgeFinset] using Finset.ext_iff.mp hR e
  obtain ⟨hRdeg, hRcard⟩ := residual_divisible H F hEven hCount hE hD
  obtain ⟨hPdeg, hPcard, hP⟩ := pullback_divisible R L
    (by
      intro e he
      have he' : e ∈ R.edgeSet := by simpa only [mem_edgeFinset] using he
      exact hCore e ((hRE e).mp he'))
    (by intro v; simpa only [← ncard_neighborSet] using hRdeg v)
    (by simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using hRcard)
  refine ⟨R.comap L, ?_, ?_, ?_⟩
  · intro u
    simpa only [← ncard_neighborSet] using hPdeg u
  · simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using hPcard
  · ext e
    have he := Finset.ext_iff.mp hP e
    simp only [embeddedEdges, mem_image, mem_edgeFinset] at he ⊢
    exact he.trans (hRE e)

set_option maxHeartbeats 1600000 in
/-- Once the cover reaches the terminal core, its leave is a divisible graph
on that core and the previously fixed reserve completes the design. -/
theorem finish_from_terminal_packing (C : Complex V) (hcomplete : C.graph = ⊤)
    (hadm : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3)
    (L : U ↪ V) (A : Finset (Sym2 V)) (P : Finset (Finset V))
    (hA : ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D)
    (hAbs : ∀ G : SimpleGraph U, (∀ u, Even (G.degree u)) → 3 ∣ G.edgeFinset.card →
      ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
        (A ∪ embeddedEdges L G.edgeFinset) D)
    (hP : IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P)
    (hPA : Disjoint (P.biUnion triEdges) A)
    (hCore : ∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges), ∀ v ∈ e, v ∈ Set.range L) :
    ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (edges (DLP.TypedEncoding.host C)) D := by
  let H := DLP.TypedEncoding.host C
  let F := DLP.TypedEncoding.types C
  let B := P.biUnion triEdges
  let R := edges H \ (A ∪ B)
  obtain ⟨D₀, hD₀⟩ := hA
  have hremoved : IsDecomposition H F (A ∪ B) (D₀ ∪ P) := hD₀.union hP.isDecomposition hPA.symm
  have hsub : A ∪ B ⊆ edges H := by
    intro e he
    obtain ⟨T, hT, heT⟩ := hremoved.exists_mem he
    exact triEdges_subset_edges (hremoved.1 T hT) heT
  have htop : H.G = ⊤ := hcomplete
  have hord := sts_order_arithmetic (Fintype.card V) hadm
  have hEven (v : V) : Even (H.G.degree v) := by
    rw [← ncard_neighborSet, htop, ncard_neighborSet, complete_graph_degree]
    exact hord.1
  have hCount : 3 ∣ (edges H).card := by
    have hfull : edges H = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      simp [edges, htop]
    rw [hfull, card_edgeFinset_top_eq_card_choose_two]
    exact hord.2
  obtain ⟨G, hEvenCore, hCountCore, himage⟩ := terminal_leave_graph H F hEven hCount L hsub hremoved hCore
  obtain ⟨D₁, hD₁⟩ := hAbs G hEvenCore hCountCore
  rw [himage] at hD₁
  have hsep : Disjoint B (A ∪ R) := by
    refine disjoint_union_right.mpr ⟨hPA, ?_⟩
    exact disjoint_left.mpr fun e heB heR => (mem_sdiff.mp heR).2 (mem_union_right _ heB)
  have heq : B ∪ (A ∪ R) = edges H := calc
    _ = (A ∪ B) ∪ R := by ac_rfl
    _ = edges H := union_sdiff_of_subset hsub
  refine ⟨P ∪ D₁, ?_⟩
  change IsDecomposition H F (edges H) (P ∪ D₁)
  rw [← heq]
  exact hP.isDecomposition.union hD₁ hsep

set_option maxHeartbeats 1600000 in
/-- Prepare the reserve before choosing the packing. Any later partial
packing disjoint from the reserve that covers outside the core completes. -/
theorem prepare_terminal_completion (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (hcomplete : C.graph = ⊤) (hadm : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3)
    (L : U ↪ V) (blocked : Finset V) (hL : ∀ u, L u ∈ blocked)
    (hb : ((blocked.card + 2 ^ (Fintype.card U).choose 2 * (34*(Fintype.card U).choose 2+1) : ℕ) : ℝ)
      ≤ ε * C.order / 2) :
    ∃ (A : Finset (Sym2 V)) (W : Finset V),
      blocked ⊆ W ∧ W.card ≤ blocked.card + 2 ^ (Fintype.card U).choose 2 * (34*(Fintype.card U).choose 2+1) ∧
      edgesWithin A W ∧ edgesMeetOutside A blocked ∧
      (∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D ∧
        ∀ T ∈ D, ∃ x ∈ T, x ∉ blocked) ∧
      ∀ P : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P →
        Disjoint (P.biUnion triEdges) A →
        (∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges), ∀ v ∈ e, v ∈ Set.range L) →
        ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
          (edges (DLP.TypedEncoding.host C)) D := by
  obtain ⟨A, W, hsub, hcard, hIn, hOut, hA, hAbs⟩ := terminal_reserve C hε hlink L blocked hL hb
  refine ⟨A,W,hsub,hcard,hIn,hOut,hA,?_⟩
  intro P hP hPA hCore
  apply finish_from_terminal_packing C hcomplete hadm L A P ?_ ?_ hP hPA hCore
  · obtain ⟨D, hD, _⟩ := hA
    exact ⟨D,hD⟩
  · intro G hE hD
    obtain ⟨_, D, h, _⟩ := hAbs G hE hD
    exact ⟨D,h⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.finish_from_terminal_packing
#print axioms DLP.Published.Lee.terminal_leave_graph
#print axioms DLP.Published.Lee.prepare_terminal_completion
