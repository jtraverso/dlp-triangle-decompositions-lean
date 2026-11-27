module

public import PublishedLeeCoverPoolBounds
public import PublishedLeeOuterStage

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph TypedTriangle

variable {V : Type} [Fintype V]

/-- Eligible neighbours lie in the child, outside the grandchild, and use
an edge still present in the ambient complex. -/
def eligiblePool (C : Complex V) (S T : Finset V) (v : V) : Finset V :=
  (S \ T) ∩ C.nbrs v

/-- The available neighbourhoods and links retain their required densities
after excluding the protected layer and the missing graph neighbours. -/
theorem eligible_pool_bounds (C : Complex V) (S T : Finset V)
    (hT : (T.card : ℝ) ≤ S.card / 100)
    (hdeg : ∀ v, (99/100 : ℝ)*S.card ≤ ((C.nbrs v ∩ S).card : ℝ))
    (hlink : ∀ u v, C.graph.Adj u v → (3/4 : ℝ)*S.card ≤ ((C.link u v ∩ S).card : ℝ)) :
    (∀ i, (9/10 : ℝ)*S.card ≤ (eligiblePool C S T i).card) ∧
    (∀ i x, C.graph.Adj i x → (7/10 : ℝ)*S.card ≤
      ((eligiblePool C S T i ∩ C.link i x).card : ℝ)) ∧
    ∀ i j, C.graph.Adj i j → (7/10 : ℝ)*S.card ≤
      ((eligiblePool C S T i ∩ eligiblePool C S T j ∩ C.link i j).card : ℝ) := by
  let A := eligiblePool C S T
  have hmiss (v : V) : ((S \ C.nbrs v).card : ℝ) ≤ S.card/100 := by
    have hn : S \ C.nbrs v = S \ (C.nbrs v ∩ S) := by ext x; simp
    rw [hn]
    have hc := card_sdiff_add_card_eq_card (inter_subset_right : C.nbrs v ∩ S ⊆ S)
    have hc' : (((S \ (C.nbrs v ∩ S)).card : ℝ)) + (C.nbrs v ∩ S).card = S.card := by
      exact_mod_cast hc
    linarith only [hc',hdeg v]
  have hf (v : V) : ((S \ A v).card : ℝ) ≤ S.card/50 := by
    have hs : S \ A v ⊆ T ∪ (S \ C.nbrs v) := by
      intro x hx
      obtain ⟨hxS,hxA⟩ := mem_sdiff.mp hx
      by_cases hxT : x ∈ T
      · exact mem_union_left _ hxT
      · refine mem_union_right _ (mem_sdiff.mpr ⟨hxS,?_⟩)
        intro hN
        exact hxA (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxS,hxT⟩,hN⟩)
    have hu : ((S \ A v).card : ℝ) ≤ T.card + (S \ C.nbrs v).card := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith only [hu,hT,hmiss v]
  have hAS (v : V) : A v ⊆ S := inter_subset_left.trans sdiff_subset
  refine ⟨?_,?_,?_⟩
  · intro i
    have hc := card_sdiff_add_card_eq_card (hAS i)
    have hc' : ((S \ A i).card : ℝ) + (A i).card = S.card := by exact_mod_cast hc
    change (9/10 : ℝ)*S.card ≤ (A i).card
    linarith only [hc',hf i,show 0 ≤ (S.card : ℝ) by positivity]
  · intro i x hx
    have hh : (C.link i x ∩ S) \ (S \ A i) = A i ∩ C.link i x := by
      ext w
      simp only [mem_sdiff,mem_inter]
      constructor
      · exact fun h => ⟨by by_contra hn; exact h.2 ⟨h.1.2,hn⟩,h.1.1⟩
      · exact fun h => ⟨⟨h.2,hAS i h.1⟩,fun hn => hn.2 h.1⟩
    have hb := card_sdiff_lower (C.link i x ∩ S) (S \ A i)
    rw [hh] at hb
    change (7/10 : ℝ)*S.card ≤ ((A i ∩ C.link i x).card : ℝ)
    linarith only [hb,hf i,hlink i x hx,show 0 ≤ (S.card : ℝ) by positivity]
  · intro i j hij
    have hh : (C.link i j ∩ S) \ ((S \ A i) ∪ (S \ A j)) = A i ∩ A j ∩ C.link i j := by
      ext w
      simp only [mem_sdiff,mem_inter,mem_union]
      constructor
      · intro h
        have ha : w ∈ A i := by by_contra hn; exact h.2 (Or.inl ⟨h.1.2,hn⟩)
        have hb : w ∈ A j := by by_contra hn; exact h.2 (Or.inr ⟨h.1.2,hn⟩)
        exact ⟨⟨ha,hb⟩,h.1.1⟩
      · rintro ⟨⟨ha,hb⟩,hl⟩
        exact ⟨⟨hl,hAS i ha⟩,fun hn => hn.elim (fun h => h.2 ha) (fun h => h.2 hb)⟩
    have hc : (((S \ A i) ∪ (S \ A j)).card : ℝ) ≤ (S \ A i).card + (S \ A j).card := by
      exact_mod_cast card_union_le (S \ A i) (S \ A j)
    have hcard := card_sdiff_lower (C.link i j ∩ S) ((S \ A i) ∪ (S \ A j))
    rw [hh] at hcard
    change (7/10 : ℝ)*S.card ≤ ((A i ∩ A j ∩ C.link i j).card : ℝ)
    linarith only [hcard,hc,hf i,hf j,hlink i j hij,show 0 ≤ (S.card : ℝ) by positivity]

set_option maxHeartbeats 1200000 in
/-- Degree loss from removing a child layer and a bounded cross reserve.
The same estimate, twice, controls the missing link vertices of a retained edge. -/
theorem cover_seed_degree_loss (C : Complex V) (S : Finset V) (A : V → Finset V)
    (hA : ∀ u ∉ S, A u ⊆ S) {b : ℝ} (hb : 0 ≤ b)
    (hsize : ∀ u ∉ S, ((A u).card : ℝ) ≤ b)
    (hcol : ∀ v ∈ S, ((((univ : Finset V) \ S).filter fun a => v ∈ A a).card : ℝ) ≤ b) :
    let R := coverSeedComplex C S A
    (∀ v, C.degree v - (S.card+b) ≤ R.degree v) ∧
    ∀ u v, R.graph.Adj u v → ((C.link u v).card : ℝ) - 2*(S.card+b) ≤ ((R.link u v).card : ℝ) := by
  let R := coverSeedComplex C S A
  let M (v : V) : Finset V := if v ∈ S then (univ \ S).filter (fun a => v ∈ A a) else A v
  have hbM (v : V) : ((M v).card : ℝ) ≤ b := by
    dsimp [M]
    split_ifs with hv
    · exact hcol v hv
    · exact hsize v hv
  have hsub (v : V) : C.nbrs v \ R.nbrs v ⊆ S ∪ M v := by
    intro w hw
    have hC := C.mem_nbrs.mp (mem_sdiff.mp hw).1
    have he : s(v,w) ∈ layerEdges S (edges (DLP.TypedEncoding.host C)) ∪ crossingReserve S A := by
      by_contra hn
      apply (mem_sdiff.mp hw).2
      apply R.mem_nbrs.mpr
      exact SimpleGraph.deleteEdges_adj.mpr ⟨hC,hn⟩
    rcases mem_union.mp he with hi | hx
    · exact mem_union_left _ ((mem_filter.mp hi).2 w (Sym2.mem_mk_right _ _))
    · obtain ⟨a,ha,x,hx,heq⟩ := (mem_filter.mp hx).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact mem_union_left _ (hA _ ha hx)
      · exact mem_union_right _ (by
          simp only [M,if_pos (hA _ ha hx)]
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ha⟩,hx⟩)
  have hloss (v : V) : ((C.nbrs v \ R.nbrs v).card : ℝ) ≤ S.card + b := by
    have h := (card_le_card (hsub v)).trans (card_union_le S (M v))
    have h' : ((C.nbrs v \ R.nbrs v).card : ℝ) ≤ S.card + (M v).card := by exact_mod_cast h
    linarith only [h',hbM v]
  refine ⟨?_,?_⟩
  · intro v
    have hR : R.nbrs v ⊆ C.nbrs v := by
      intro x hx
      exact C.mem_nbrs.mpr (SimpleGraph.deleteEdges_adj.mp (R.mem_nbrs.mp hx)).1
    have hc := card_sdiff_add_card_eq_card hR
    have h' : ((C.nbrs v \ R.nbrs v).card : ℝ) + (R.nbrs v).card = (C.nbrs v).card := by
      exact_mod_cast hc
    change ((C.nbrs v).card : ℝ) - (S.card+b) ≤ (R.nbrs v).card
    linarith only [h',hloss v]
  · intro u v huv
    have h := restrictGraph_link_lower C R.graph huv
    change ((C.link u v).card : ℝ) - (C.nbrs u \ R.nbrs u).card -
      (C.nbrs v \ R.nbrs v).card ≤ (R.link u v).card at h
    linarith only [h,hloss u,hloss v]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.eligible_pool_bounds
#print axioms DLP.Published.Lee.cover_seed_degree_loss
