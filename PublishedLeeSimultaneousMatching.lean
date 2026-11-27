module

public import PublishedLeeMatchingPotential
public import PublishedLeeSpreadMatching

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical SimpleGraph

variable {I V : Type*}

/-- Edges of a matching presented by a partner involution on `S`. -/
def partnerEdges (S : Finset V) (f : V → V) : Finset (Sym2 V) := S.image (fun v => s(v,f v))

/-- Edges incident with `v` and contained in `S`. The set is empty off `S`. -/
def internalStar (S : Finset V) (v : V) : Finset (Sym2 V) :=
  if v ∈ S then S.image (fun w => s(v,w)) else ∅

private theorem symPair_injective (v : V) : Function.Injective (fun w : V => s(v,w)) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

private theorem delete_degree_loss (S : Finset V) (v : V) (hv : v ∈ S)
    (G : SimpleGraph V) (used : Finset (Sym2 V)) :
    (S.filter (G.Adj v)).card ≤
      (S.filter ((G.deleteEdges (used : Set (Sym2 V))).Adj v)).card +
      (used ∩ internalStar S v).card := by
  let T := S.filter (G.Adj v)
  let R := S.filter ((G.deleteEdges (used : Set (Sym2 V))).Adj v)
  have hr : R ⊆ T := fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,
    (SimpleGraph.deleteEdges_adj.mp (mem_filter.mp hw).2).1⟩
  have hmap : (T \ R).image (fun w => s(v,w)) ⊆ used ∩ internalStar S v := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    obtain ⟨hwS, hwG⟩ := mem_filter.mp (mem_sdiff.mp hw).1
    refine mem_inter.mpr ⟨?_, ?_⟩
    · by_contra hn
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwS,SimpleGraph.deleteEdges_adj.mpr ⟨hwG,hn⟩⟩)
    · simpa only [internalStar, if_pos hv] using mem_image.mpr ⟨w,hwS,rfl⟩
  have hc : (T \ R).card ≤ (used ∩ internalStar S v).card := by
    simpa only [card_image_of_injective _ (symPair_injective v)] using card_le_card hmap
  have heq := card_sdiff_add_card_eq_card hr
  change T.card ≤ R.card + _
  omega

private theorem partner_star (S T : Finset V) (f : V → V)
    (hmap : ∀ u ∈ S, f u ∈ S) (hinv : ∀ u ∈ S, f (f u) = u) (v : V) :
    partnerEdges S f ∩ internalStar T v =
      if v ∈ S ∧ v ∈ T ∧ f v ∈ T then {s(v,f v)} else ∅ := by
  ext e
  constructor
  · intro he
    obtain ⟨heS,heT⟩ := mem_inter.mp he
    obtain ⟨a,ha,hae⟩ := mem_image.mp heS
    have hvT : v ∈ T := by
      by_contra h
      simpa only [internalStar, if_neg h, notMem_empty] using heT
    rw [internalStar, if_pos hvT] at heT
    obtain ⟨w,hw,hwe⟩ := mem_image.mp heT
    rcases Sym2.eq_iff.mp (hae.trans hwe.symm) with ⟨hav,hfw⟩ | ⟨haw,hfv⟩
    · subst a
      have hfT : f v ∈ T := hfw.symm ▸ hw
      exact mem_singleton.mpr hae.symm |> fun h => by rwa [if_pos ⟨ha,hvT,hfT⟩]
    · subst w
      have hvS : v ∈ S := hfv ▸ hmap a ha
      have hfa : f v = a := by rw [← hfv, hinv a ha]
      rw [if_pos ⟨hvS,hvT,hfa.symm ▸ hw⟩, mem_singleton, hfa]
      exact hwe.symm
  · intro he
    split_ifs at he with h
    · obtain rfl := mem_singleton.mp he
      exact mem_inter.mpr ⟨mem_image.mpr ⟨v,h.1,rfl⟩, by
        rw [internalStar, if_pos h.2.1]
        exact mem_image.mpr ⟨f v,h.2.2,rfl⟩⟩
    · simp at he

private theorem partner_star_budget (S T : Finset V) {K : ℕ} (F : Fin K → V → V)
    (hmap : ∀ k v, v ∈ S → F k v ∈ S) (hinv : ∀ k v, v ∈ S → F k (F k v) = v)
    (hinj : ∀ v ∈ S, Function.Injective (fun k => F k v)) (v : V) :
    (∀ k, (partnerEdges S (F k) ∩ internalStar T v).card ≤ 1) ∧
      (∑ k, ((partnerEdges S (F k) ∩ internalStar T v).card : ℝ)) ≤
        (if v ∈ S ∧ v ∈ T then ((S ∩ T).card : ℝ) else 0) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [partner_star S T (F k) (hmap k) (hinv k)]
    split_ifs <;> simp
  simp only [partner_star S T _ (hmap _) (hinv _) v]
  by_cases hv : v ∈ S ∧ v ∈ T
  · simp only [hv.1,hv.2,true_and,if_true]
    have he (k : Fin K) : ((if F k v ∈ T then ({s(v,F k v)} : Finset (Sym2 V)) else ∅).card : ℝ) =
        if F k v ∈ T then 1 else 0 := by split_ifs <;> simp
    simp only [he, sum_boole]
    exact_mod_cast card_le_card_of_injOn (fun k => F k v)
      (fun k hk => mem_inter.mpr ⟨hmap k v hv.1,(mem_filter.mp hk).2⟩) (hinj v hv.1).injOn
  · have hh (k : Fin K) : ¬ (v ∈ S ∧ v ∈ T ∧ F k v ∈ T) := fun h => hv ⟨h.1,h.2.1⟩
    simp [hv,hh]

/-- Lee's simultaneous matching step with explicit finite slack and an
exponential budget. A matching for each pool uses edges of its own graph. -/
theorem simultaneous_perfect_matchings [Fintype V] (steps : Finset I)
    (A : I → Finset V) (G : I → SimpleGraph V) {K L : ℕ} (hK : 0 < K)
    (heven : ∀ i ∈ steps, Even (A i).card)
    (hdeg : ∀ i ∈ steps, ∀ v ∈ A i,
      (A i).card / 2 + L + (K-1) ≤ ((A i).filter ((G i).Adj v)).card)
    (hbudget : (∑ j ∈ steps ×ˢ (univ : Finset V), ∏ i ∈ steps,
      (1 + if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0)) < (2 : ℝ)^L) :
    ∃ E : I → Finset (Sym2 V), (steps : Set I).PairwiseDisjoint E ∧
      ∀ i ∈ steps, ∃ f : V → V, E i = partnerEdges (A i) f ∧
        (∀ v ∈ A i, f v ∈ A i) ∧ (∀ v ∈ A i, f (f v) = v) ∧
        ∀ v ∈ A i, (G i).Adj v (f v) := by
  let tests := steps ×ˢ (univ : Finset V)
  let Q (j : I × V) := internalStar (A j.1) j.2
  let p (i : I) (j : I × V) : ℝ :=
    if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0
  let Good (i : I) (M : Finset (Sym2 V)) := ∃ f : V → V, M = partnerEdges (A i) f ∧
    (∀ v ∈ A i, f v ∈ A i) ∧ (∀ v ∈ A i, f (f v) = v) ∧ ∀ v ∈ A i, (G i).Adj v (f v)
  have hp (i : I) (j : I × V) : 0 ≤ p i j := by dsimp [p]; split_ifs <;> positivity
  have hchoose : ∀ i ∈ steps, ∀ used : Finset (Sym2 V),
      (∀ j ∈ tests, (used ∩ Q j).card < L) →
      ∃ B : Fin K → Finset (Sym2 V), (∀ k, Good i (B k) ∧ Disjoint used (B k)) ∧
        (∀ j ∈ tests, ∀ k, (B k ∩ Q j).card ≤ 1) ∧
        ∀ j ∈ tests, (∑ k, ((B k ∩ Q j).card : ℝ)) ≤ K * p i j := by
    intro i hi used hused
    let H := (G i).deleteEdges (used : Set (Sym2 V))
    have hd (v : V) (hv : v ∈ A i) : (A i).card / 2 + (K-1) ≤ ((A i).filter (H.Adj v)).card := by
      have hu := hused (i,v) (mem_product.mpr ⟨hi,mem_univ _⟩)
      change (used ∩ internalStar (A i) v).card < L at hu
      have hg := hdeg i hi v hv
      have hl := delete_degree_loss (A i) v hv (G i) used
      change _ ≤ ((A i).filter (H.Adj v)).card + _ at hl
      omega
    obtain ⟨F,hF,hFne⟩ := SimpleGraph.exists_involutions_pairwise_ne (G := H) (t := K-1)
      (heven i hi) hd
    have hK' : K = K-1+1 := by omega
    let e := finCongr hK'
    let B (k : Fin K) := partnerEdges (A i) (F (e k))
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      have hf := hF (e k)
      refine ⟨⟨F (e k),rfl,hf.1,hf.2.1,fun v hv => (SimpleGraph.deleteEdges_adj.mp (hf.2.2.2 v hv)).1⟩,
        disjoint_left.mpr ?_⟩
      intro d hdU hdB
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hdB
      exact (SimpleGraph.deleteEdges_adj.mp (hf.2.2.2 v hv)).2 hdU
    · intro j _
      exact (partner_star_budget (A i) (A j.1) (fun k => F (e k))
        (fun k => (hF (e k)).1) (fun k => (hF (e k)).2.1)
        (fun v hv k l hh => by
          by_contra hne
          exact hFne _ _ (e.injective.ne hne) _ hv hh) j.2).1
    · intro j _
      have hh := (partner_star_budget (A i) (A j.1) (fun k => F (e k))
        (fun k => (hF (e k)).1) (fun k => (hF (e k)).2.1)
        (fun v hv k l heq => by
          by_contra hne
          exact hFne _ _ (e.injective.ne hne) _ hv heq) j.2).2
      have hk : 0 < (K : ℝ) := by exact_mod_cast hK
      refine hh.trans_eq ?_
      dsimp [p]
      split_ifs
      · exact (mul_div_cancel₀ _ hk.ne').symm
      · rw [mul_zero]
  obtain ⟨E,hE,hdis⟩ := disjoint_choices_of_monitor_budget steps tests Q p hp Good hK hbudget hchoose
  exact ⟨E,hdis,hE⟩

end DLP.Published.Lee

#print axioms SimpleGraph.exists_involutions_pairwise_ne
#print axioms DLP.Published.Lee.simultaneous_perfect_matchings
