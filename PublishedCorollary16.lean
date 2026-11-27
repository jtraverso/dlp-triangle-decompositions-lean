module

public import PublishedLimit
public import PublishedLeeSparseReserve
public import PublishedLeeIterativeCover

@[expose] public section

noncomputable section
namespace DLP.Published
open Finset Classical SimpleGraph TypedTriangle

set_option maxHeartbeats 2500000 in
/-- DLP Corollary 1.6, with the homogeneous integral completion supplied
by a cover-down vortex and terminal absorption. -/
theorem corollary_1_6 : IntegralSTSBound (3/4) := by
  intro ε hε
  let e := min ε (1/8 : ℝ)
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he8 : e ≤ 1/8 := min_le_right _ _
  let ρ := e/10000
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρsmall : ρ ≤ 1/10000 := by dsimp [ρ]; linarith only [he8]
  let α := (3/4 : ℝ)+10*ρ
  let δ := e/2
  have hα : 0 < α := by dsimp [α]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hαδ : α+δ ≤ 3/4+e := by dsimp [α,δ,ρ]; linarith only [he]
  obtain ⟨N₀,hN₀⟩ := Lee.cover_chain_residual hρ hρsmall
  obtain ⟨M,hM,hV⟩ := Lee.exists_vertex_vortex_above hα hδ
    (by linarith only [hαδ,he8]) hρ (by linarith only [hρsmall]) N₀
  let budget := M + 2^(M.choose 2)*(34*(M.choose 2)+1)
  obtain ⟨Nₚ,hNₚ⟩ := exists_nat_gt (max (8*(budget : ℝ)/e) (1000*(budget : ℝ)/ρ^2))
  refine ⟨max (M+1) Nₚ,?_⟩
  intro V _ inst C hn hadm hcomplete hlink
  have heq : inst = Classical.decEq V := Subsingleton.elim _ _
  subst inst
  have hnM : M < (univ : Finset V).card := by
    rw [card_univ]
    exact Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
  have hlarge : max (8*(budget : ℝ)/e) (1000*(budget : ℝ)/ρ^2) < C.order := by
    change _ < (Fintype.card V : ℝ)
    exact hNₚ.trans_le (by exact_mod_cast (le_max_right _ _).trans hn)
  have hlink' (u v : V) (huv : u ≠ v) : (3/4+e)*C.order ≤ ((C.link u v).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [heε] : 3/4+e ≤ 3/4+ε) C.order_nonneg).trans (hlink u v huv)
  obtain ⟨U,hU⟩ := hV C univ hnM (fun u _ v _ huv => by
    simpa only [Complex.order,card_univ,inter_univ] using
      (mul_le_mul_of_nonneg_right hαδ C.order_nonneg).trans (hlink' u v huv))
  have hUM := hU.terminal_bounds.2.2
  obtain ⟨T,hT⟩ := hU.to_cover_chain
  have hTsmall : (T.card : ℝ) ≤ e*C.order/4 := by
    have h := (hT.child_bounds hρ.le).2
    rw [card_univ] at h
    change (T.card : ℝ) ≤ 2*ρ*C.order at h
    dsimp [ρ] at h
    nlinarith only [h,mul_nonneg he.le C.order_nonneg]
  let L := Lee.sliceEmbedding U
  have hbudget : Fintype.card ↥U + 2^(Fintype.card ↥U).choose 2*(34*(Fintype.card ↥U).choose 2+1) ≤ budget := by
    simp only [Fintype.card_coe]
    have hchoose := Nat.choose_le_choose 2 hUM
    dsimp [budget]
    gcongr
  have hbudget' : (budget : ℝ) ≤ e*C.order/8 := by
    have h := (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hlarge)
    nlinarith only [h]
  obtain ⟨A,W,_,hW,hAW,hAT,hA,hAbs⟩ := Lee.sparse_terminal_reserve C he.le
    (by linarith only [he8]) hlink' T hTsmall L ((by exact_mod_cast hbudget : (_ : ℝ) ≤ budget).trans hbudget')
  have hWlarge : (W.card : ℝ) ≤ ρ^2*C.order/1000 := by
    have hr := (div_lt_iff₀ (sq_pos_of_pos hρ)).mp ((le_max_right _ _).trans_lt hlarge)
    have hw : (W.card : ℝ) ≤ budget := by exact_mod_cast hW.trans hbudget
    nlinarith only [hr,hw]
  have htop : (TypedEncoding.host C).G = ⊤ := hcomplete
  have hord := Lee.sts_order_arithmetic (Fintype.card V) hadm
  have hEven (v : V) : Even ((TypedEncoding.host C).G.degree v) := by
    rw [← ncard_neighborSet,htop,ncard_neighborSet,complete_graph_degree]
    exact hord.1
  have hThree : 3 ∣ (edges (TypedEncoding.host C)).card := by
    have hfull : edges (TypedEncoding.host C) = (⊤ : SimpleGraph V).edgeFinset := by
      ext d
      simp [edges,htop]
    rw [hfull,card_edgeFinset_top_eq_card_choose_two]
    exact hord.2
  have hInitial (v : V) : (((Lee.layerEdges univ A).filter (v ∈ ·)).card : ℝ) ≤ ρ^2*C.order/1000 := by
    let F := (Lee.layerEdges univ A).filter (v ∈ ·)
    have hex (d : Sym2 V) (hd : d ∈ F) : ∃ w ∈ W, s(v,w) = d := by
      obtain ⟨hd,hv⟩ := mem_filter.mp hd
      simp only [Lee.layerEdges,mem_filter] at hd
      obtain ⟨hd,_⟩ := hd
      induction d using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨y,hAW _ hd y (Sym2.mem_mk_right _ _),rfl⟩
        · exact ⟨x,hAW _ hd x (Sym2.mem_mk_left _ _),Sym2.eq_swap⟩
    have hsub : F ⊆ W.image (fun w => s(v,w)) := fun d hd => mem_image.mpr (hex d hd)
    have hc : F.card ≤ W.card := (card_le_card hsub).trans card_image_le
    exact (by exact_mod_cast hc : (F.card : ℝ) ≤ W.card).trans hWlarge
  have hEmpty : IsPacking (TypedEncoding.host C) (TypedEncoding.types C) (∅ : Finset (Finset V)) :=
    ⟨by simp,by simp⟩
  obtain ⟨P,hP,hPA,hCore⟩ := hN₀
    C hcomplete hEven hThree A hA M hM hT (fun u _ v _ huv => by
      simpa only [Complex.order,card_univ,inter_univ] using
        (mul_le_mul_of_nonneg_right (by linarith only [hδ] : α ≤ α+δ) C.order_nonneg).trans
          ((mul_le_mul_of_nonneg_right hαδ C.order_nonneg).trans (hlink' u v huv)))
    ∅ hEmpty (by simp) (by simp) (by simpa using hAT)
    (fun v _ => by simpa only [Complex.order,biUnion_empty,union_empty,card_univ] using hInitial v)
  exact Lee.finish_from_terminal_packing C hcomplete hadm L A P hA hAbs hP hPA
    (fun a ha v hv => ⟨⟨v,hCore a ha v hv⟩,rfl⟩)

end DLP.Published

#print axioms DLP.Published.corollary_1_6
