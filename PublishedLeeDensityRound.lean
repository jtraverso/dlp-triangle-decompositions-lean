module

public import PublishedLeeCoverRound
public import PublishedLeeCoverGeometry

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

set_option maxHeartbeats 2400000 in
/-- A homogeneous cover-down round supplied by density. All remaining inputs
are scalar inequalities on the layer sizes, tolerances and slack. -/
theorem cover_round_from_density {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) (S T : Finset V),
      N ≤ Fintype.card V →
      (T.card : ℝ) ≤ S.card/100 →
      (∀ v, (99/100 : ℝ)*S.card ≤ ((C.nbrs v ∩ S).card : ℝ)) →
      (∀ u v, C.graph.Adj u v → (3/4 : ℝ)*S.card ≤ ((C.link u v ∩ S).card : ℝ)) →
      (∀ v, Even ((DLP.TypedEncoding.host C).G.degree v)) →
      3 ∣ (edges (DLP.TypedEncoding.host C)).card →
      ∀ {μ θ : ℝ} {r d q K L : ℕ},
      0 < μ → μ ≤ 1 → 0 < θ → θ ≤ 1 →
      θ*C.order ≤ μ^2*S.card/100 →
      8*(C.order+1)^2*Real.exp (-(θ^2*C.order/8)) < 1 →
      (μ+θ)*C.order ≤ r → η*C.order ≤ d → 0 < K →
      let u := μ*S.card + θ*C.order
      let b := μ^2*S.card + θ*C.order
      let l := (69/100 : ℝ)*μ*S.card
      let loss := S.card + max u (r : ℝ)
      (∀ v, (199/200 : ℝ)*C.order + loss ≤ C.degree v) →
      (∀ a v, C.graph.Adj a v →
        (3/4 : ℝ)*C.order + 2*loss ≤ ((C.link a v).card : ℝ)) →
      ((Fintype.card V*d + q*(2*(d+2*q)) : ℕ) : ℝ) < q*((69/100 : ℝ)*μ^2*S.card) →
      (u+d)/2 + L + ((K-1 : ℕ) : ℝ) + (2*d+2*q : ℕ) ≤ l →
      ((((univ : Finset V) \ S).card : ℝ) * Fintype.card V) *
        Real.exp (((u+d) + (b+2*d)*((r+d : ℕ) : ℝ))/K) < (2 : ℝ)^L →
      ∃ D : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) D ∧
        (∀ e ∈ edges (DLP.TypedEncoding.host C) \ D.biUnion triEdges, ∀ x ∈ e, x ∈ S) ∧
        edgesMeetOutside (layerEdges S (D.biUnion triEdges)) T ∧
        ∀ v, ((layerEdges S (D.biUnion triEdges)).filter (v ∈ ·)).card ≤ r+d := by
  obtain ⟨N,hN⟩ := near_complete_cover_packing hη hη1
  refine ⟨N,?_⟩
  intro V _ C S T hn hT hdegS hlinkS hEven hThree μ θ r d q K L
    hμ hμ1 hθ hθ1 herror hsample hrcap hdcap hK
  dsimp only
  intro hdeg hlink hcenter hslack hmatching
  let B := eligiblePool C S T
  let u := μ*S.card + θ*C.order
  let b := μ^2*S.card + θ*C.order
  let l := (69/100 : ℝ)*μ*S.card
  have hB (i : V) : B i ⊆ S \ T := inter_subset_left
  obtain ⟨hBsize,hBrow,hBpair⟩ := eligible_pool_bounds C S T hT hdegS hlinkS
  obtain ⟨A,hAB,_,hAsize,hArow,hApair,hAcenters,hAcol⟩ := cover_pools C S B
    hμ hμ1 hθ hθ1 herror hsample (fun i _ => hBsize i) (fun i _ x _ => hBrow i x)
    (fun i _ j _ => hBpair i j)
  have hA (i : V) : A i ⊆ S \ T := (hAB i).trans (hB i)
  have hX : crossingReserve S A ⊆ edges (DLP.TypedEncoding.host C) := by
    intro e he
    obtain ⟨a,_,v,hv,rfl⟩ := (mem_filter.mp he).2
    have h := C.mem_nbrs.mp (mem_inter.mp (hAB a hv)).2
    rw [host_edges_eq_edgeFinset]
    exact mem_edgeFinset.mpr h
  have hAu (i : V) : ((A i).card : ℝ) ≤ u := by
    have h : ((B i).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card ((hB i).trans sdiff_subset)
    exact (hAsize i).trans (add_le_add_left (mul_le_mul_of_nonneg_left h hμ.le) _)
  have hAr (v : V) : (((univ \ S).filter fun a => v ∈ A a).card) ≤ r := by
    have h : (((univ \ S).filter fun a => v ∈ A a).card : ℝ) ≤
        ((univ.filter fun a => v ∈ A a).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    exact_mod_cast h.trans ((hAcol v).trans hrcap)
  let R := coverSeedComplex C S A
  obtain ⟨hdloss,hlloss⟩ := cover_seed_degree_loss C S A (fun i _ => (hA i).trans sdiff_subset)
    (b := max u (r : ℝ)) (by positivity) (fun i _ => (hAu i).trans (le_max_left _ _))
    (fun v _ => (show (((univ \ S).filter fun a => v ∈ A a).card : ℝ) ≤ r by exact_mod_cast hAr v).trans
      (le_max_right _ _))
  have hord : R.order = C.order := rfl
  obtain ⟨P,hP,hPdeg⟩ := hN R hn (fun v => by
    rw [hord]
    linarith only [hdeg v,hdloss v]) (fun a v hav => by
    have hav' : C.graph.Adj a v := (SimpleGraph.deleteEdges_adj.mp hav).1
    rw [hord]
    linarith only [hlloss a v hav,hlink a v hav'])
  have := C.order_nonneg
  refine cover_round C S T A (d := d) (q := q) (K := K) (L := L) (r := r)
    hK (u := u) (b := b) (l := l) (by dsimp [u]; positivity) (by dsimp [b]; positivity)
    hA hX hEven hThree P hP
    ?_ ?_ (fun i _ => hAu i) hArow ?_ hAr hslack hmatching
  · intro v
    exact_mod_cast (hPdeg v).trans hdcap
  · intro a ha v hv hav
    have h := mul_le_mul_of_nonneg_left (hAcenters a ha v hv hav) (show (0 : ℝ) ≤ q by positivity)
    exact_mod_cast hcenter.trans_le h
  · intro i _ j _ hij
    have h : ((B i ∩ B j).card : ℝ) ≤ S.card := by
      exact_mod_cast card_le_card (show B i ∩ B j ⊆ S from inter_subset_left.trans ((hB i).trans sdiff_subset))
    exact (hApair i j hij).trans (add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg μ)) _)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_round_from_density
