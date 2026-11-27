module

public import PublishedLeeExclusiveAbsorber

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V U : Type} [Fintype V] [Fintype U]

/-- Successively reserve an absorber for each member of a finite family on
the same root set. Earlier edges are supported on the occupied vertices, and
each edge of the next absorber meets their complement. -/
theorem reserve_for_graphs (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (L : U ↪ V) (s : Finset (SimpleGraph U)) (b : ℕ)
    (heven : ∀ G ∈ s, ∀ u, Even (G.degree u))
    (hdiv : ∀ G ∈ s, 3 ∣ G.edgeFinset.card) (hcard : ∀ G ∈ s, G.edgeFinset.card ≤ b)
    (blocked : Finset V) (hL : ∀ u, L u ∈ blocked)
    (hbudget : ((blocked.card + s.card * (34*b+1) : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ (A : Finset (Sym2 V)) (W : Finset V),
      blocked ⊆ W ∧ W.card ≤ blocked.card + s.card * (34*b+1) ∧
      edgesWithin A W ∧ edgesMeetOutside A blocked ∧
      (∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D) ∧
      ∀ G ∈ s, IsAbsorber (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A
        (embeddedEdges L G.edgeFinset) := by
  induction s using Finset.induction_on generalizing blocked with
  | empty =>
    refine ⟨∅, blocked, subset_rfl, by simp, ?_, ?_, ⟨∅, ?_⟩, ?_⟩
    · simp [edgesWithin]
    · simp [edgesMeetOutside]
    · simp [IsDecomposition]
    · simp
  | @insert G s hG ih =>
    let k := 34*b+1
    have hcap : ((blocked.card + (s.card + 1)*k : ℕ) : ℝ) ≤ 4 * ε * C.order := by
      simpa only [card_insert_of_notMem hG, k] using hbudget
    have hgcard : G.edgeFinset.card ≤ b := hcard G (mem_insert_self _ _)
    have hplace : ((blocked.card + 34*G.edgeFinset.card+1 : ℕ) : ℝ) ≤ 4 * ε * C.order := by
      refine le_trans ?_ hcap
      have hle : 34*G.edgeFinset.card+1 ≤ k := by dsimp [k]; omega
      exact_mod_cast (show blocked.card + 34*G.edgeFinset.card+1 ≤ blocked.card + (s.card+1)*k by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    obtain ⟨B, hB, hBout, W₁, h01, hW₁, hBin⟩ := absorb_divisible_graph C hε hlink G
      (heven G (mem_insert_self _ _)) (hdiv G (mem_insert_self _ _)) L blocked hL hplace
    have hBbudget : W₁.card ≤ blocked.card + k := by dsimp [k]; omega
    have hnext : ((W₁.card + s.card * (34*b+1) : ℕ) : ℝ) ≤ 4 * ε * C.order := by
      refine le_trans ?_ hcap
      exact_mod_cast (show W₁.card + s.card*k ≤ blocked.card + (s.card+1)*k by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    obtain ⟨A, W, h1W, hW, hAin, hAout, ⟨DA, hDA⟩, hAbs⟩ := ih
      (fun Q hQ => heven Q (mem_insert_of_mem hQ)) (fun Q hQ => hdiv Q (mem_insert_of_mem hQ))
      (fun Q hQ => hcard Q (mem_insert_of_mem hQ)) W₁ (fun u => h01 (hL u)) hnext
    have hBA : Disjoint B A := hBin.disjoint_of_meetsOutside hAout
    obtain ⟨DB, hDB⟩ := hB.2.1
    have hBasal := hDB.union hDA hBA
    refine ⟨B ∪ A, W, h01.trans h1W, ?_, (hBin.mono subset_rfl h1W).union hAin, ?_,
      ⟨_, hBasal⟩, ?_⟩
    · rw [card_insert_of_notMem hG]
      change W.card ≤ blocked.card + (s.card+1)*k
      change W.card ≤ W₁.card + s.card*k at hW
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro e he
      rcases mem_union.mp he with he | he
      · exact hBout e he
      · exact (hAout.mono subset_rfl h01) e he
    · intro Q hQ
      let P := embeddedEdges L Q.edgeFinset
      have hRoot : edgesWithin P blocked := edgesWithin.embedded L hL
      have hBP : Disjoint B P := (hRoot.disjoint_of_meetsOutside hBout).symm
      have hAP : Disjoint A P := ((hRoot.mono subset_rfl h01).disjoint_of_meetsOutside hAout).symm
      refine ⟨disjoint_union_left.mpr ⟨hBP, hAP⟩, ⟨_, hBasal⟩, ?_⟩
      rcases mem_insert.mp hQ with rfl | hQ
      · obtain ⟨D, hD⟩ := hB.2.2
        have hd : Disjoint (B ∪ P) A := disjoint_union_left.mpr ⟨hBA, hAP.symm⟩
        have h := hD.union hDA hd
        refine ⟨D ∪ DA, ?_⟩
        change IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) ((B ∪ A) ∪ P) (D ∪ DA)
        rw [show (B ∪ A) ∪ P = (B ∪ P) ∪ A by ac_rfl]
        exact h
      · obtain ⟨D, hD⟩ := (hAbs Q hQ).2.2
        have hd : Disjoint B (A ∪ P) := disjoint_union_right.mpr ⟨hBA, hBP⟩
        have h := hDB.union hD hd
        exact ⟨_, by simpa only [← union_assoc] using h⟩

omit [Fintype V] in
theorem simple_graph_card_le : Fintype.card (SimpleGraph U) ≤ 2 ^ (Fintype.card U).choose 2 := by
  let f : SimpleGraph U ↪ Finset (Sym2 U) := ⟨fun G => G.edgeFinset, by
    intro G H h
    exact le_antisymm (edgeFinset_subset_edgeFinset.mp h.subset) (edgeFinset_subset_edgeFinset.mp h.symm.subset)⟩
  have hs : univ.map f ⊆ (⊤ : SimpleGraph U).edgeFinset.powerset := by
    intro e he
    obtain ⟨G, _, rfl⟩ := mem_map.mp he
    exact mem_powerset.mpr (edgeFinset_mono le_top)
  simpa only [card_map, card_univ, card_powerset, card_edgeFinset_top_eq_card_choose_two] using card_le_card hs

/-- A single reserve for every triangle-divisible graph on the terminal root
set. Both physical modes consist of faces meeting the complement of the
entire initially blocked set. -/
theorem terminal_reserve (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (L : U ↪ V) (blocked : Finset V) (hL : ∀ u, L u ∈ blocked)
    (hb : ((blocked.card + 2 ^ (Fintype.card U).choose 2 * (34*(Fintype.card U).choose 2+1) : ℕ) : ℝ)
      ≤ ε * C.order / 2) :
    ∃ (A : Finset (Sym2 V)) (W : Finset V),
      blocked ⊆ W ∧ W.card ≤ blocked.card + 2 ^ (Fintype.card U).choose 2 * (34*(Fintype.card U).choose 2+1) ∧
      edgesWithin A W ∧ edgesMeetOutside A blocked ∧
      (∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D ∧
        ∀ T ∈ D, ∃ x ∈ T, x ∉ blocked) ∧
      ∀ G : SimpleGraph U, (∀ u, Even (G.degree u)) → 3 ∣ G.edgeFinset.card →
        Disjoint A (embeddedEdges L G.edgeFinset) ∧
        ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
          (A ∪ embeddedEdges L G.edgeFinset) D ∧ ∀ T ∈ D, ∃ x ∈ T, x ∉ blocked := by
  let b := (Fintype.card U).choose 2
  let s := (univ : Finset (SimpleGraph U)).filter fun G => (∀ u, Even (G.degree u)) ∧ 3 ∣ G.edgeFinset.card
  have hs : s.card ≤ 2 ^ b := by
    exact (card_filter_le _ _).trans (card_univ.trans_le (simple_graph_card_le (U := U)))
  have hterm : blocked.card + s.card * (34*b+1) ≤ blocked.card + 2^b * (34*b+1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  have hp : (blocked.card : ℝ) ≤ ε * C.order / 2 := by
    refine le_trans ?_ hb
    exact_mod_cast Nat.le_add_right _ _
  let C' := outsideFaces C blocked
  have horder : C'.order = C.order := rfl
  have hlink' (u v : V) (hne : u ≠ v) : (3/4 + ε/2) * C'.order ≤ ((C'.link u v).card : ℝ) := by
    rw [horder]
    linarith only [hp, hlink u v hne, outsideFaces_link_lower C blocked u v]
  have hb' : ((blocked.card + s.card*(34*b+1) : ℕ) : ℝ) ≤ 4 * (ε/2) * C'.order := by
    have h := (show ((blocked.card + s.card*(34*b+1) : ℕ) : ℝ) ≤
      ((blocked.card + 2^b*(34*b+1) : ℕ) : ℝ) by exact_mod_cast hterm).trans hb
    rw [horder]
    linarith only [h, hp, show (0 : ℝ) ≤ blocked.card by positivity]
  obtain ⟨A, W, hsub, hW, hIn, hOut, ⟨D, hD⟩, hAbs⟩ := reserve_for_graphs C' (by linarith : ε/2 ≤ 1/4)
    hlink' L s b (fun G hG => (mem_filter.mp hG).2.1) (fun G hG => (mem_filter.mp hG).2.2)
    (fun G _ => (card_le_card (edgeFinset_mono (show G ≤ ⊤ from le_top))).trans
      (by rw [card_edgeFinset_top_eq_card_choose_two])) blocked hL hb'
  refine ⟨A, W, hsub, hW.trans hterm, hIn, hOut, ⟨D, outsideFaces_decomposition C blocked hD⟩, ?_⟩
  intro G heven hdiv
  obtain ⟨hdis, _, D', hD'⟩ := hAbs G (mem_filter.mpr ⟨mem_univ _, heven, hdiv⟩)
  exact ⟨hdis, D', outsideFaces_decomposition C blocked hD'⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.reserve_for_graphs
#print axioms DLP.Published.Lee.simple_graph_card_le
#print axioms DLP.Published.Lee.terminal_reserve
