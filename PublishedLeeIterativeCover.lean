module

public import PublishedLeeCoverChain
public import PublishedLeeIterativeBudget
public import PublishedLeeEventualCoverDown

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

set_option maxHeartbeats 2400000 in
/-- Maintain a degree budget inside the active slice and preserve every edge
in the immediate child, so only the latest round contributes to the budget
in that child. -/
theorem cover_chain_residual {ρ : ℝ} (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/10000) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) (hcomplete : C.graph = ⊤)
      (heven : ∀ v, Even ((DLP.TypedEncoding.host C).G.degree v))
      (hthree : 3 ∣ (edges (DLP.TypedEncoding.host C)).card)
      (A : Finset (Sym2 V)) (hA : ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) A D)
      (M : ℕ), N ≤ M → ∀ {S T U : Finset V},
      CoverChain C (3/4+10*ρ) ρ M S T U →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (3/4+10*ρ)*S.card ≤ (((C.link u v) ∩ S).card : ℝ)) →
      ∀ P : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P →
      Disjoint (P.biUnion triEdges) A →
      (∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P.biUnion triEdges), ∀ x ∈ e, x ∈ S) →
      edgesMeetOutside (A ∪ P.biUnion triEdges) T →
      (∀ v ∈ S, (((layerEdges S (A ∪ P.biUnion triEdges)).filter (v ∈ ·)).card : ℝ) ≤ ρ^2*S.card/1000) →
      ∃ P' : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P' ∧
        Disjoint (P'.biUnion triEdges) A ∧
        ∀ e ∈ edges (DLP.TypedEncoding.host C) \ (A ∪ P'.biUnion triEdges), ∀ x ∈ e, x ∈ U := by
  let μ := ρ^3/10^9
  let β := ρ^2/1000
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hρ1 : ρ ≤ 1 := by linarith only [hρsmall]
  have hρ2 : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
  have hρ3 : ρ^3 ≤ ρ := (by
    nlinarith only [mul_le_mul_of_nonneg_right hρ2 hρ.le] : ρ^3 ≤ ρ^2).trans hρ2
  have hβρ : β ≤ ρ/1000 := by dsimp [β]; linarith only [hρ2]
  obtain ⟨N,hN⟩ := eventual_cover_down hρ hρsmall hμ (by dsimp [μ]; linarith only [hρ3,hρ])
  obtain ⟨N',hN'⟩ := exists_nat_gt (1/β)
  refine ⟨max N N',?_⟩
  intro V _ C hcomplete heven hthree A hA M hM S T U hchain
  obtain ⟨D,hD⟩ := hA
  induction hchain with
  | stop _ _ => exact fun _ P hP hPA hS _ _ => ⟨P,hP,hPA,hS⟩
  | @step S T W U hSM hTS htlo hthi hlinkT htail ih =>
    intro hlinkS P hP hPA hS hprotect hdeg
    let E := A ∪ P.biUnion triEdges
    let J := edges (DLP.TypedEncoding.host C) \ E
    let R := residualSlice C J S
    let T' := vertexSlice S T
    let W' := vertexSlice S W
    obtain ⟨hWT,hWcard⟩ := htail.child_bounds hρ.le
    have hWS := hWT.trans hTS
    have ha : R.order = S.card := by simp [Complex.order]
    have ht : T'.card = T.card := vertexSlice_card S T hTS
    have hw : W'.card = W.card := vertexSlice_card S W hWS
    have hNS : N ≤ Fintype.card ↥S := by
      simpa only [Fintype.card_coe] using (le_max_left N N').trans (hM.trans hSM.le)
    have hnpos : (0 : ℝ) ≤ S.card := by positivity
    have h1 : 1 ≤ β*(S.card : ℝ) := by
      have hn : (N' : ℝ) ≤ S.card := by
        exact_mod_cast (le_max_right N N').trans (hM.trans hSM.le)
      nlinarith only [(div_lt_iff₀ hβ).mp (hN'.trans_le hn)]
    have hmiss (u : ↥S) : (((univ \ R.nbrs u).card : ℝ)) ≤ 2*β*S.card := by
      have hh := residualSlice_missing_nbrs C hcomplete S E u
      have hh' : (((univ \ R.nbrs u).card : ℝ)) ≤
          ((layerEdges S E).filter ((u : V) ∈ ·)).card + 1 := by exact_mod_cast hh
      have hd := hdeg u.val u.property
      change (((layerEdges S E).filter ((u : V) ∈ ·)).card : ℝ) ≤ _ at hd
      have hd' : (((layerEdges S E).filter ((u : V) ∈ ·)).card : ℝ) ≤ β*S.card := by
        dsimp only [β]
        nlinarith only [hd]
      have hb : β*S.card + β*S.card = 2*β*S.card := by ring
      exact hh'.trans ((add_le_add hd' h1).trans hb.le)
    have hfull (u : ↥S) : (1-ρ)*R.order ≤ R.degree u := by
      have hs' := card_sdiff_add_card_eq_card (subset_univ (R.nbrs u))
      have hs : (((univ \ R.nbrs u).card : ℝ)) + R.degree u = S.card := by
        change (((univ \ R.nbrs u).card : ℝ)) + (R.nbrs u).card = S.card
        exact_mod_cast (by simpa only [card_univ,Fintype.card_coe] using hs' :
          (univ \ R.nbrs u).card + (R.nbrs u).card = S.card)
      rw [ha]
      nlinarith only [hs,hmiss u,mul_le_mul_of_nonneg_right hβρ hnpos,mul_nonneg hρ.le hnpos]
    have hchild (u : ↥S) : (99/100 : ℝ)*T'.card ≤ ((R.nbrs u ∩ T').card : ℝ) := by
      have heq : T' \ (univ \ R.nbrs u) = R.nbrs u ∩ T' := by
        ext x
        simp only [mem_sdiff,mem_univ,true_and,not_not,mem_inter,and_comm]
      have hd := card_sdiff_lower T' (univ \ R.nbrs u)
      rw [heq,ht] at hd
      rw [ht]
      nlinarith only [hd,hmiss u,mul_le_mul_of_nonneg_right hβρ hnpos,htlo,mul_nonneg hρ.le hnpos]
    have hlinkLocal (u v : ↥S) (huv : R.graph.Adj u v) :
        (3/4+6*ρ)*R.order ≤ ((R.link u v).card : ℝ) := by
      have hb := residualSlice_link_lower C J S S (subset_refl _) u v huv
      have hh : vertexSlice S S = (univ : Finset ↥S) := by
        ext x
        simp [vertexSlice]
      change _ - ((univ \ R.nbrs u).card : ℝ) - (univ \ R.nbrs v).card ≤
        ((R.link u v ∩ vertexSlice S S).card : ℝ) at hb
      rw [hh,inter_univ] at hb
      rw [ha]
      have hl := hlinkS u.val u.property v.val v.property (Subtype.val_injective.ne huv.ne)
      nlinarith only [hb,hl,hmiss u,hmiss v,mul_le_mul_of_nonneg_right hβρ hnpos,mul_nonneg hρ.le hnpos]
    have hlinkNext (u v : ↥S) (huv : R.graph.Adj u v) :
        (3/4 : ℝ)*T'.card ≤ ((R.link u v ∩ T').card : ℝ) := by
      have hb := residualSlice_link_lower C J S T hTS u v huv
      change _ - ((univ \ R.nbrs u).card : ℝ) - (univ \ R.nbrs v).card ≤
        ((R.link u v ∩ T').card : ℝ) at hb
      rw [ht]
      have hl := hlinkT u.val u.property v.val v.property (Subtype.val_injective.ne huv.ne)
      have htlo' := mul_le_mul_of_nonneg_left htlo hρ.le
      have hβdef : β*S.card = ρ^2*S.card/1000 := by dsimp [β]; ring
      nlinarith only [hb,hl,hmiss u,hmiss v,htlo',hβdef,show 0 ≤ ρ^2*(S.card : ℝ) by positivity]
    have hremoved := hD.union hP.isDecomposition hPA.symm
    have hsub : E ⊆ edges (DLP.TypedEncoding.host C) := by
      intro e he
      obtain ⟨B,hB,heB⟩ := hremoved.exists_mem he
      exact triEdges_subset_edges (hremoved.1 B hB) heB
    obtain ⟨hReven,hRthree⟩ := residualSlice_divisible C S hsub hremoved heven hthree hS
    have hround := hN R T' W' hNS
      (by rwa [ha,ht]) (by rwa [ha,ht]) (by
        rw [hw,ht]
        have hn : 0 ≤ (T.card : ℝ) := by positivity
        nlinarith only [hWcard,mul_le_mul_of_nonneg_right hρsmall hn,hn])
    have hdec : (inferInstance : DecidableEq ↥S) =
        (fun u v => Classical.propDecidable (u = v)) := Subsingleton.elim _ _
    rw [← hdec] at hround
    obtain ⟨Q,hQ,hQT,hQW,hcap⟩ := hround hfull hchild hlinkLocal hlinkNext hReven hRthree
    have hQT' (e : Sym2 ↥S) (he : e ∈ edges (DLP.TypedEncoding.host R) \ Q.biUnion triEdges) :
        ∀ x ∈ e, (x : V) ∈ T := fun x hx => (mem_filter.mp (hQT e he x hx)).2
    obtain ⟨P',_,_,hP',hP'A,hcover,hT⟩ :=
      extend_from_residual_slice C S T A P hP hPA hS Q hQ hQT'
    refine ih (fun u hu v hv => hlinkT u (hTS hu) v (hTS hv)) P' hP' hP'A hT ?_ ?_
    · rw [hcover,← union_assoc]
      exact layerEdges_round_protection S T W hWT E hprotect _ hQW
    · intro v hv
      rw [hcover,← union_assoc,layerEdges_round_degree S T hTS E hprotect _ ⟨v,hv⟩]
      have hb := hcap ⟨v,hTS hv⟩
      rw [ha] at hb
      refine hb.trans ?_
      have hlow := mul_le_mul_of_nonneg_left htlo (sq_nonneg ρ)
      dsimp [μ]
      nlinarith only [hlow,show 0 ≤ ρ^3*(S.card : ℝ) by positivity]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_chain_residual
