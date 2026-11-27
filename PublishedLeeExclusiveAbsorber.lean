module

public import PublishedLeeSubdivisionAssembly
public import PublishedLeeSubdivisionParity
public import PublishedLeeGraphTransformer
public import PublishedLeeTerminalTriangles
public import PublishedLeeAbsorberAssembly
public import PublishedLeeOutsideFaces

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle DLP.Trades

variable {V U : Type} [Fintype V] [Fintype U]

omit [Fintype V] in
private theorem outside_union {E F : Finset (Sym2 V)} {W : Finset V}
    (hE : edgesMeetOutside E W) (hF : edgesMeetOutside F W) : edgesMeetOutside (E ∪ F) W := by
  intro e he
  exact (mem_union.mp he).elim (hE e) (hF e)

omit [Fintype V] in
private theorem outside_empty (E : Finset (Sym2 V)) : edgesMeetOutside E ∅ := by
  intro e _
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, by simp, by simp⟩

set_option maxHeartbeats 3200000 in
/-- The rooted construction of Lee's Lemma 4.6, with an explicit vertex budget.
All edges added to the original leave meet the complement of the blocked set. -/
theorem absorb_divisible_graph (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (G : SimpleGraph U) (heven : ∀ u, Even (G.degree u)) (hdiv : 3 ∣ G.edgeFinset.card)
    (L : U ↪ V) (blocked : Finset V) (hL : ∀ u, L u ∈ blocked)
    (hb : ((blocked.card + 34 * G.edgeFinset.card + 1 : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ A : Finset (Sym2 V),
      IsAbsorber (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A (embeddedEdges L G.edgeFinset) ∧
      edgesMeetOutside A blocked ∧ ∃ W : Finset V, blocked ⊆ W ∧
        W.card ≤ blocked.card + 34 * G.edgeFinset.card + 1 ∧ edgesWithin A W := by
  let m := G.edgeFinset.card
  have spend (W : Finset V) (d : ℕ) (hd : W.card + d ≤ blocked.card + 34*m+1) :
      ((W.card + d : ℕ) : ℝ) ≤ 4 * ε * C.order :=
    (show ((W.card + d : ℕ) : ℝ) ≤ ((blocked.card + 34*m+1 : ℕ) : ℝ) by exact_mod_cast hd).trans hb
  obtain ⟨k, hk⟩ : 3 ∣ m := hdiv
  let K := Fin k
  let I := K × Fin 3
  have hI : Fintype.card I = m := by
    simp only [I, K, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨n, l₀, next₀, hl₀, hc₀⟩ := cyclic_edges G heven
  let ef : Fin n ↪ Sym2 U := ⟨fun i => s(l₀ i, l₀ (next₀ i)), hl₀⟩
  have hmap₀ : univ.map ef = G.edgeFinset := by
    ext e
    simp only [mem_map, mem_univ, true_and, mem_edgeFinset]
    exact (hc₀ e).symm
  have hn : n = m := by
    simpa only [m, card_map, card_univ, Fintype.card_fin] using congrArg Finset.card hmap₀
  let eq : I ≃ Fin n := (Fintype.equivFin I).trans (finCongr (hI.trans hn.symm))
  let l : I → U := l₀ ∘ eq
  let next : Equiv.Perm I := (eq.trans next₀).trans eq.symm
  have hkey (i : I) : s(l i, l (next i)) = ef (eq i) := by simp [l, next, ef]
  have hlinj : Function.Injective (fun i => s(l i, l (next i))) := by
    intro i j h
    exact eq.injective (ef.injective ((hkey i).symm.trans (h.trans (hkey j))))
  have hl (i : I) : l i ≠ l (next i) := by
    have he : s(l i, l (next i)) ∈ G.edgeSet := by rw [hkey]; exact (hc₀ _).mpr ⟨eq i, rfl⟩
    exact (show G.Adj (l i) (l (next i)) from he).ne
  have hroot : univ.image (fun i => s(L (l i), L (l (next i)))) = embeddedEdges L G.edgeFinset := by
    ext d
    constructor
    · intro hd
      obtain ⟨i, _, rfl⟩ := mem_image.mp hd
      refine mem_image.mpr ⟨ef (eq i), ?_, ?_⟩
      · rw [← hmap₀]
        exact mem_map.mpr ⟨eq i, mem_univ _, rfl⟩
      · rw [← hkey]
        rfl
    · intro hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      rw [← hmap₀] at he
      obtain ⟨j, _, rfl⟩ := mem_map.mp he
      refine mem_image.mpr ⟨eq.symm j, mem_univ _, ?_⟩
      change Sym2.map L (s(l (eq.symm j), l (next (eq.symm j)))) = Sym2.map L (ef j)
      rw [hkey, eq.apply_symm_apply]
  obtain ⟨M, hMout, hM⟩ := embed_terminal_triangles (K := K) C hε hlink blocked (by
    rw [show 3 * Fintype.card K = m by simpa [K] using hk.symm]
    exact spend blocked m (by omega))
  let W₁ := blocked ∪ univ.map M
  have h01 : blocked ⊆ W₁ := subset_union_left
  have hW₁ : W₁.card ≤ blocked.card + m := by
    have hcount : (univ.map M).card = m := by rw [card_map, card_univ, hI]
    exact (card_union_le blocked (univ.map M)).trans (by rw [hcount])
  have hMIn (i : I) : M i ∈ W₁ := mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨f, W₂, J₀, h12, hW₂, hf, hfout, hfIn, hTG, hGout, hGin⟩ :=
    Subdivision.subdivide_family C hε hlink l (l ∘ next) hl hlinj L W₁ (fun u => h01 (hL u))
      (by rw [hI]; exact spend W₁ (3*m) (by omega))
  change IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) J₀
    (univ.image (fun i => s(L (l i), L (l (next i))))) _ at hTG
  rw [hroot] at hTG
  let Gs := Subdivision.graph l (l ∘ next)
  let T := triangleCycle K
  let lT : I → I := id
  have hW₂' : W₂.card ≤ blocked.card + 4*m := by rw [hI] at hW₂; omega
  obtain ⟨g, W₃, J₃, h23, hW₃, hg, hgout, hgIn, hTM, hTout, hTin⟩ :=
    Subdivision.subdivide_family C hε hlink lT (lT ∘ T) triangleCycle_ne triangleCycle_edges_injective M W₂
      (fun i => h12 (hMIn i)) (by rw [hI]; exact spend W₂ (3*m) (by omega))
  let Ms := Subdivision.graph lT (lT ∘ T)
  have hW₃' : W₃.card ≤ blocked.card + 7*m := by rw [hI] at hW₃; omega
  let B := Subdivision.Vertex PUnit I
  let Bgraph := Subdivision.graph (fun _ : I => PUnit.unit) (fun _ => PUnit.unit)
  have hBcard : Fintype.card B = 1 + 3*m := by
    simp only [B, Subdivision.Vertex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_punit, Fintype.card_fin, hI]
    omega
  obtain ⟨R, hRout, _⟩ := embed_layer C hε (fun _ : B => []) (by simp) (by simp) W₃ (by
    rw [hBcard]
    exact spend W₃ (1+3*m) (by omega))
  let W₄ := W₃ ∪ univ.map R
  have h34 : W₃ ⊆ W₄ := subset_union_left
  have hW₄ : W₄.card ≤ blocked.card + 10*m+1 := by
    have hh : W₄.card ≤ W₃.card + (1+3*m) := by simpa [W₄, hBcard] using card_union_le W₃ (univ.map R)
    omega
  have hRIn (v : B) : R v ∈ W₄ := mem_union_right _ (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
  have hfg (u : Subdivision.Vertex U I) (b : B) : f u ≠ R b := fun h => hRout b (h ▸ h23 (hfIn u))
  have hgg (u : Subdivision.Vertex I I) (b : B) : g u ≠ R b := fun h => hRout b (h ▸ hgIn u)
  obtain ⟨injG, covG⟩ := Subdivision.collapse_hom l (l ∘ next)
  obtain ⟨injM, covM⟩ := Subdivision.collapse_hom lT (lT ∘ T)
  have hGcard : Gs.edgeFinset.card = 4*m := by
    dsimp only [Gs]
    rw [Subdivision.graph_edge_card, hI, Nat.mul_comm]
  have hMcard : Ms.edgeFinset.card = 4*m := by
    dsimp only [Ms]
    rw [Subdivision.graph_edge_card, hI, Nat.mul_comm]
  obtain ⟨J₁, W₅, hTGB, hJ₁out, h45, hW₅, hJ₁in⟩ :=
    Transformer.graph_transformer_with_stock C hε hlink Gs Bgraph Subdivision.collapse
      (Subdivision.graph_even l next) injG covG f R hfg W₄ (fun v => h34 (h23 (hfIn v))) hRIn
      (by rw [hGcard]; exact spend W₄ (3*(4*m)) (by omega))
  have hW₅' : W₅.card ≤ blocked.card + 22*m+1 := by rw [hGcard] at hW₅; omega
  obtain ⟨J₂, W₆, hTMB, hJ₂out, h56, hW₆, hJ₂in⟩ :=
    Transformer.graph_transformer_with_stock C hε hlink Ms Bgraph Subdivision.collapse
      (Subdivision.graph_even lT T) injM covM g R hgg W₅
      (fun v => h45 (h34 (hgIn v))) (fun b => h45 (hRIn b))
      (by rw [hMcard]; exact spend W₅ (3*(4*m)) (by omega))
  let P₀ := embeddedEdges L G.edgeFinset
  let P₁ := embeddedEdges f Gs.edgeFinset
  let P₂ := embeddedEdges R Bgraph.edgeFinset
  let P₃ := embeddedEdges g Ms.edgeFinset
  let P₄ := terminalEdges M
  let P : Fin 5 → Finset (Sym2 V) := ![P₀, P₁, P₂, P₃, P₄]
  let J : Fin 4 → Finset (Sym2 V) := ![J₀, J₁, J₂, J₃]
  let W : Fin 8 → Finset V := ![∅, blocked, W₁, W₂, W₃, W₄, W₅, W₆]
  let E : Fin 7 → Finset (Sym2 V) := ![P₀, P₄, J₀ ∪ P₁, J₃ ∪ P₃, P₂, J₁, J₂]
  have hmono : Monotone W := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact empty_subset _
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
  have hE (i : Fin 7) : edgesWithin (E i) (W i.succ) := by
    fin_cases i
    · exact edgesWithin.embedded L hL
    · intro e he v hv
      change e ∈ terminalEdges M at he
      obtain ⟨j, _, rfl⟩ := mem_image.mp he
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hMIn _
    · exact hGin
    · exact hTin
    · exact edgesWithin.embedded R hRIn
    · exact hJ₁in
    · exact hJ₂in
  have hOut (i : Fin 7) : edgesMeetOutside (E i) (W i.castSucc) := by
    fin_cases i
    · exact outside_empty P₀
    · intro e he
      change e ∈ terminalEdges M at he
      obtain ⟨j, _, rfl⟩ := mem_image.mp he
      exact ⟨M j, by simp, hMout j⟩
    · exact hGout
    · exact hTout
    · exact edgesMeetOutside.embedded R hRout
    · exact hJ₁out
    · exact hJ₂out
  have hsep := successive_edges_disjoint W E hmono hE hOut
  let pIdx : Fin 5 → Fin 7 := ![0, 2, 4, 3, 1]
  let jIdx : Fin 4 → Fin 7 := ![2, 5, 6, 3]
  have psub (i : Fin 5) : P i ⊆ E (pIdx i) := by fin_cases i <;> first | exact subset_rfl | exact subset_union_right
  have jsub (i : Fin 4) : J i ⊆ E (jIdx i) := by fin_cases i <;> first | exact subset_rfl | exact subset_union_left
  have pInj : Function.Injective pIdx := by
    change Function.Injective (![0, 2, 4, 3, 1] : Fin 5 → Fin 7)
    unfold Function.Injective
    decide
  have jInj : Function.Injective jIdx := by
    change Function.Injective (![2, 5, 6, 3] : Fin 4 → Fin 7)
    unfold Function.Injective
    decide
  have shared : ∀ (i : Fin 4) (j : Fin 5), jIdx i = pIdx j → (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 3) := by
    change ∀ i j, (![2, 5, 6, 3] : Fin 4 → Fin 7) i = (![0, 2, 4, 3, 1] : Fin 5 → Fin 7) j →
      (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 3)
    decide
  have hPd : (Set.univ : Set (Fin 5)).PairwiseDisjoint P := by
    intro i _ j _ hij
    exact (hsep (Set.mem_univ _) (Set.mem_univ _) (pInj.ne hij)).mono (psub i) (psub j)
  have hJd : (Set.univ : Set (Fin 4)).PairwiseDisjoint J := by
    intro i _ j _ hij
    exact (hsep (Set.mem_univ _) (Set.mem_univ _) (jInj.ne hij)).mono (jsub i) (jsub j)
  have hJP (i : Fin 4) (j : Fin 5) : Disjoint (J i) (P j) := by
    by_cases hij : jIdx i = pIdx j
    · rcases shared i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hTG.2.1
      · exact hTM.2.1
    · exact (hsep (Set.mem_univ _) (Set.mem_univ _) hij).mono (jsub i) (psub j)
  have hT (i : Fin 4) : IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (J i) (P i.castSucc) (P i.succ) := by
    fin_cases i
    · exact hTG
    · exact hTGB
    · exact ⟨hTMB.2.1, hTMB.1, hTMB.2.2.2, hTMB.2.2.1⟩
    · exact ⟨hTM.2.1, hTM.1, hTM.2.2.2, hTM.2.2.1⟩
  have h46 := h45.trans h56
  have h36 := h34.trans h46
  have h26 := h23.trans h36
  have h16 := h12.trans h26
  refine ⟨_, absorb_chain4 P J hPd hJd hJP hT hM, ?_, W₆, h01.trans h16, ?_, ?_⟩
  · change edgesMeetOutside ((((((J₀ ∪ P₁) ∪ J₁) ∪ P₂) ∪ J₂) ∪ P₃) ∪ J₃ ∪ P₄) blocked
    have hBOut := (edgesMeetOutside.embedded (E := Bgraph.edgeFinset) R hRout).mono subset_rfl (h01.trans (h12.trans h23))
    have hgOut := (show edgesMeetOutside (J₀ ∪ P₁) W₁ from hGout).mono subset_rfl h01
    have htOut := (show edgesMeetOutside (J₃ ∪ P₃) W₂ from hTout).mono subset_rfl (h01.trans h12)
    have hj₁ := (show edgesMeetOutside J₁ W₄ from hJ₁out).mono subset_rfl (h01.trans (h12.trans (h23.trans h34)))
    have hj₂ := (show edgesMeetOutside J₂ W₅ from hJ₂out).mono subset_rfl (h01.trans (h12.trans (h23.trans (h34.trans h45))))
    exact outside_union (outside_union (outside_union (outside_union (outside_union (outside_union
      hgOut hj₁) hBOut) hj₂) (htOut.mono subset_union_right subset_rfl))
        (htOut.mono subset_union_left subset_rfl)) (show edgesMeetOutside P₄ blocked from hOut 1)
  · rw [hMcard] at hW₆
    change W₆.card ≤ blocked.card + 34*m+1
    omega
  · change edgesWithin ((((((J₀ ∪ P₁) ∪ J₁) ∪ P₂) ∪ J₂) ∪ P₃) ∪ J₃ ∪ P₄) W₆
    have hin₀ := (show edgesWithin (J₀ ∪ P₁) W₂ from hGin).mono subset_rfl h26
    have hin₁ := (show edgesWithin J₁ W₅ from hJ₁in).mono subset_rfl h56
    have hin₂ : edgesWithin P₂ W₆ := edgesWithin.embedded R (fun b => h46 (hRIn b))
    have hin₃ := (show edgesWithin (J₃ ∪ P₃) W₃ from hTin).mono subset_rfl h36
    have hin₄ := (show edgesWithin P₄ W₁ from hE 1).mono subset_rfl h16
    exact (((((hin₀.union hin₁).union hin₂).union hJ₂in).union
      (hin₃.mono subset_union_right subset_rfl)).union (hin₃.mono subset_union_left subset_rfl)).union hin₄

/-- Both modes of the exclusive absorber use triangles meeting the complement
of the blocked set. Restricting the faces costs at most the size of that set
in each link, so a smaller vertex budget preserves the strict codegree margin. -/
theorem absorb_divisible_graph_exclusive (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (G : SimpleGraph U) (heven : ∀ u, Even (G.degree u)) (hdiv : 3 ∣ G.edgeFinset.card)
    (L : U ↪ V) (blocked : Finset V) (hL : ∀ u, L u ∈ blocked)
    (hb : ((blocked.card + 34 * G.edgeFinset.card + 1 : ℕ) : ℝ) ≤ ε * C.order / 2) :
    ∃ (A : Finset (Sym2 V)) (off on : Finset (Finset V)),
      Disjoint A (embeddedEdges L G.edgeFinset) ∧ edgesMeetOutside A blocked ∧
      IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A off ∧
      IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
        (A ∪ embeddedEdges L G.edgeFinset) on ∧
      (∀ T ∈ off ∪ on, ∃ x ∈ T, x ∉ blocked) ∧ ∃ W : Finset V, blocked ⊆ W ∧
        W.card ≤ blocked.card + 34 * G.edgeFinset.card + 1 ∧ edgesWithin A W := by
  let C' := outsideFaces C blocked
  have horder : C'.order = C.order := rfl
  have hsmall : (blocked.card : ℝ) ≤ ε * C.order / 2 := by
    refine (show (blocked.card : ℝ) ≤ ((blocked.card + 34*G.edgeFinset.card + 1 : ℕ) : ℝ) from ?_).trans hb
    exact_mod_cast (by omega : blocked.card ≤ blocked.card + 34 * G.edgeFinset.card + 1)
  have hlink' (u v : V) (hne : u ≠ v) :
      (3/4 + ε/2) * C'.order ≤ ((C'.link u v).card : ℝ) := by
    rw [horder]
    linarith only [hsmall, hlink u v hne, outsideFaces_link_lower C blocked u v]
  have hb' : ((blocked.card + 34*G.edgeFinset.card+1 : ℕ) : ℝ) ≤ 4 * (ε/2) * C'.order := by
    rw [horder]
    linarith only [hsmall, hb, show (0 : ℝ) ≤ blocked.card by positivity]
  obtain ⟨A, ⟨hD, ⟨off, hoff⟩, ⟨on, hon⟩⟩, hOut, hW⟩ :=
    absorb_divisible_graph C' (by linarith : ε/2 ≤ 1/4) hlink' G heven hdiv L blocked hL hb'
  obtain ⟨hoff', hfaceOff⟩ := outsideFaces_decomposition C blocked hoff
  obtain ⟨hon', hfaceOn⟩ := outsideFaces_decomposition C blocked hon
  refine ⟨A, off, on, hD, hOut, hoff', hon', fun T hT => ?_, hW⟩
  exact (mem_union.mp hT).elim (hfaceOff T) (hfaceOn T)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.absorb_divisible_graph
#print axioms DLP.Published.Lee.absorb_divisible_graph_exclusive
