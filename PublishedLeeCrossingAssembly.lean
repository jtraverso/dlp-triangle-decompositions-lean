module

public import PublishedLeeSimultaneousMatching
public import PublishedLeeCoverOuter

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V : Type} [Fintype V]

private theorem partner_at {A : Finset V} {f : V → V}
    (hmap : ∀ x ∈ A, f x ∈ A) (hinv : ∀ x ∈ A, f (f x) = x)
    {e : Sym2 V} (he : e ∈ partnerEdges A f) {x : V} (hx : x ∈ e) :
    x ∈ A ∧ e = s(x,f x) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  rcases Sym2.mem_iff.mp hx with h | h
  · simpa only [h] using And.intro ha (rfl : s(a,f a) = s(a,f a))
  · rw [h,hinv a ha]
    exact ⟨hmap a ha,Sym2.eq_swap⟩

/-- A partner matching for every outer star covers all crossing edges. Its
triangle pack uses exactly those crossing edges and the chosen inner edges. -/
theorem crossing_pack_from_partners (C : Complex V) (S : Finset V) (A : V → Finset V)
    (hA : ∀ a ∉ S, A a ⊆ S) (E : V → Finset (Sym2 V)) (f : V → V → V)
    (hE : ∀ a ∉ S, E a = partnerEdges (A a) (f a))
    (hmap : ∀ a ∉ S, ∀ x ∈ A a, f a x ∈ A a)
    (hinv : ∀ a ∉ S, ∀ x ∈ A a, f a (f a x) = x)
    (hface : ∀ a ∉ S, ∀ x ∈ A a, C.Tri a x (f a x))
    (hsep : ∀ a ∉ S, ∀ b ∉ S, a ≠ b → Disjoint (E a) (E b)) :
    ∃ P : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P ∧
      P.biUnion triEdges = crossingReserve S A ∪ (univ \ S).biUnion E := by
  let O := (univ : Finset V) \ S
  let L := O.biUnion fun a => (E a).image (Prod.mk a)
  let tri (p : V × Sym2 V) := insert p.1 p.2.toFinset
  have hL (a : V) (e : Sym2 V) : (a,e) ∈ L ↔ a ∉ S ∧ e ∈ E a := by
    constructor
    · intro ha
      obtain ⟨b,hb,hbe⟩ := mem_biUnion.mp ha
      obtain ⟨d,hd,heq⟩ := mem_image.mp hbe
      rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
      exact ⟨(mem_sdiff.mp hb).2,hd⟩
    · rintro ⟨ha,he⟩
      exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩,mem_image.mpr ⟨e,he,rfl⟩⟩
  have hinner {a : V} (ha : a ∉ S) {e : Sym2 V} (he : e ∈ E a) {x : V} (hx : x ∈ e) :
      x ∈ A a ∧ e = s(x,f a x) := by
    rw [hE a ha] at he
    exact partner_at (hmap a ha) (hinv a ha) he hx
  have hdiag {a : V} (ha : a ∉ S) {e : Sym2 V} (he : e ∈ E a) : ¬ e.IsDiag := by
    rw [hE a ha] at he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    simpa only [Sym2.mk_isDiag_iff] using (C.tri_ne (hface a ha x hx)).2.2
  have hmem {a : V} {e : Sym2 V} (h : (a,e) ∈ L) (d : Sym2 V) :
      d ∈ triEdges (tri (a,e)) ↔ d = e ∨ ∃ x ∈ e, d = s(x,a) := by
    obtain ⟨ha,he⟩ := (hL a e).mp h
    exact mem_triEdges_insert (hdiag ha he) (fun hx => ha (hA a ha (hinner ha he hx).1))
  have hdisting {a b : V} {e g d : Sym2 V} (hae : (a,e) ∈ L) (hbg : (b,g) ∈ L)
      (hda : d ∈ triEdges (tri (a,e))) (hdb : d ∈ triEdges (tri (b,g))) : (a,e) = (b,g) := by
    obtain ⟨ha,he⟩ := (hL a e).mp hae
    obtain ⟨hb,hg⟩ := (hL b g).mp hbg
    rcases (hmem hae d).mp hda with hed | ⟨x,hxe,hxd⟩ <;>
      rcases (hmem hbg d).mp hdb with hgd | ⟨y,hyg,hyd⟩
    · have h := hed.symm.trans hgd
      by_cases hab : a = b
      · exact Prod.ext hab h
      · exact (disjoint_left.mp (hsep a ha b hb hab) he (h.symm ▸ hg)).elim
    · have hbe : b ∈ e := by rw [← hed,hyd]; exact Sym2.mem_mk_right y b
      exact (hb (hA a ha (hinner ha he hbe).1)).elim
    · have hag : a ∈ g := by rw [← hgd,hxd]; exact Sym2.mem_mk_right x a
      exact (ha (hA b hb (hinner hb hg hag).1)).elim
    · rcases Sym2.eq_iff.mp (hxd.symm.trans hyd) with ⟨hxy,hab⟩ | ⟨hxb,_⟩
      · subst b
        subst y
        exact Prod.ext rfl ((hinner ha he hxe).2.trans (hinner hb hg hyg).2.symm)
      · exact (hb (hxb ▸ hA a ha (hinner ha he hxe).1)).elim
  refine ⟨L.image tri, ⟨?_,?_⟩, ?_⟩
  · intro T hT
    obtain ⟨⟨a,e⟩,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨ha,he⟩ := (hL a e).mp hp
    rw [hE a ha] at he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    apply (DLP.TypedEncoding.isAllowed_iff C _).mpr
    simpa [tri,Sym2.toFinset_mk_eq,Complex.Tri] using hface a ha x hx
  · intro T hT U hU hne
    obtain ⟨⟨a,e⟩,hae,rfl⟩ := mem_image.mp hT
    obtain ⟨⟨b,g⟩,hbg,rfl⟩ := mem_image.mp hU
    exact disjoint_left.mpr fun _ hda hdb => hne (congrArg tri (hdisting hae hbg hda hdb))
  · ext d
    constructor
    · intro hd
      obtain ⟨T,hT,hd⟩ := mem_biUnion.mp hd
      obtain ⟨⟨a,e⟩,hp,rfl⟩ := mem_image.mp hT
      obtain ⟨ha,he⟩ := (hL a e).mp hp
      rcases (hmem hp d).mp hd with rfl | ⟨x,hx,rfl⟩
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩,he⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,ha,x,(hinner ha he hx).1,Sym2.eq_swap⟩)
    · intro hd
      rcases mem_union.mp hd with hc | hc
      · obtain ⟨a,ha,x,hx,rfl⟩ := (mem_filter.mp hc).2
        let e := s(x,f a x)
        have he : e ∈ E a := by rw [hE a ha]; exact mem_image.mpr ⟨x,hx,rfl⟩
        have hp := (hL a e).mpr ⟨ha,he⟩
        exact mem_biUnion.mpr ⟨tri (a,e),mem_image.mpr ⟨(a,e),hp,rfl⟩,
          (hmem hp _).mpr (Or.inr ⟨x,Sym2.mem_mk_left _ _,Sym2.eq_swap⟩)⟩
      · obtain ⟨a,ha,he⟩ := mem_biUnion.mp hc
        have hp := (hL a d).mpr ⟨(mem_sdiff.mp ha).2,he⟩
        exact mem_biUnion.mpr ⟨tri (a,d),mem_image.mpr ⟨(a,d),hp,rfl⟩,
          (hmem hp d).mpr (Or.inl rfl)⟩

/-- Permitted inner edges for covering an outer star. Edges internal to the
protected next layer are excluded. -/
def crossingLinkGraph (C : Complex V) (T : Finset V) (a : V) : SimpleGraph V where
  Adj x y := C.Tri a x y ∧ ¬ (x ∈ T ∧ y ∈ T)
  symm := ⟨fun {x y} h => ⟨(C.tri_swap_right a x y).mp h.1, fun h' => h.2 ⟨h'.2,h'.1⟩⟩⟩
  loopless := ⟨fun _ h => (C.tri_ne h.1).2.2 rfl⟩

/-- Complete the crossing part from local link slack and the finite matching
budget. The consumed inner edges avoid the next protected layer and their
maximum degree is bounded by the incidence of vertices in the pools. -/
theorem crossing_pack_from_slack (C : Complex V) (S T : Finset V) (A : V → Finset V)
    (hA : ∀ a ∉ S, A a ⊆ S) {K L : ℕ} (hK : 0 < K)
    (heven : ∀ a ∉ S, Even (A a).card)
    (hdeg : ∀ a ∉ S, ∀ x ∈ A a,
      (A a).card / 2 + L + (K-1) ≤ ((A a).filter ((crossingLinkGraph C T a).Adj x)).card)
    (hbudget : (∑ j ∈ ((univ : Finset V) \ S) ×ˢ (univ : Finset V), ∏ i ∈ univ \ S,
      (1 + if j.2 ∈ A i ∧ j.2 ∈ A j.1 then ((A i ∩ A j.1).card : ℝ) / K else 0)) < (2 : ℝ)^L) :
    ∃ (P : Finset (Finset V)) (B : Finset (Sym2 V)),
      IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P ∧
      P.biUnion triEdges = crossingReserve S A ∪ B ∧
      edgesWithin B S ∧ edgesMeetOutside B T ∧
      ∀ v, (B.filter (v ∈ ·)).card ≤ ((univ \ S).filter fun a => v ∈ A a).card := by
  let O := (univ : Finset V) \ S
  obtain ⟨E,hdis,hE⟩ := simultaneous_perfect_matchings O A (crossingLinkGraph C T) hK
    (fun a ha => heven a (mem_sdiff.mp ha).2) (fun a ha x hx => hdeg a (mem_sdiff.mp ha).2 x hx) hbudget
  let f (a : V) : V → V := if h : a ∈ O then Classical.choose (hE a h) else id
  have hf (a : V) (ha : a ∉ S) : E a = partnerEdges (A a) (f a) ∧
      (∀ x ∈ A a, f a x ∈ A a) ∧ (∀ x ∈ A a, f a (f a x) = x) ∧
      ∀ x ∈ A a, (crossingLinkGraph C T a).Adj x (f a x) := by
    have h : a ∈ O := mem_sdiff.mpr ⟨mem_univ _,ha⟩
    simpa only [f,dif_pos h] using Classical.choose_spec (hE a h)
  obtain ⟨P,hP,hcov⟩ := crossing_pack_from_partners C S A hA E f
    (fun a ha => (hf a ha).1) (fun a ha => (hf a ha).2.1) (fun a ha => (hf a ha).2.2.1)
    (fun a ha x hx => (show C.Tri a x (f a x) ∧ ¬ (x ∈ T ∧ f a x ∈ T) from
      (hf a ha).2.2.2 x hx).1)
    (fun a ha b hb hne => hdis (mem_sdiff.mpr ⟨mem_univ _,ha⟩)
      (mem_sdiff.mpr ⟨mem_univ _,hb⟩) hne)
  refine ⟨P,O.biUnion E,hP,hcov,?_,?_,?_⟩
  · intro e he x hx
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    have ha' := (mem_sdiff.mp ha).2
    rw [(hf a ha').1] at he
    exact hA a ha' (partner_at (hf a ha').2.1 (hf a ha').2.2.1 he hx).1
  · intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    have ha' := (mem_sdiff.mp ha).2
    rw [(hf a ha').1] at he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    by_cases hxT : x ∈ T
    · have ht : ¬ (x ∈ T ∧ f a x ∈ T) := (show C.Tri a x (f a x) ∧ _ from
        (hf a ha').2.2.2 x hx).2
      exact ⟨f a x,Sym2.mem_mk_right _ _,fun hh => ht ⟨hxT,hh⟩⟩
    · exact ⟨x,Sym2.mem_mk_left _ _,hxT⟩
  · intro v
    have hsub : ((O.biUnion E).filter (v ∈ ·)) ⊆
        (O.filter fun a => v ∈ A a).image (fun a => s(v,f a v)) := by
      intro e he
      obtain ⟨he,hv⟩ := mem_filter.mp he
      obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      have ha' := (mem_sdiff.mp ha).2
      rw [(hf a ha').1] at he
      obtain ⟨hva,heq⟩ := partner_at (hf a ha').2.1 (hf a ha').2.2.1 he hv
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hva⟩,heq.symm⟩
    exact (card_le_card hsub).trans card_image_le

end DLP.Published.Lee

#print axioms DLP.Published.Lee.crossing_pack_from_partners
#print axioms DLP.Published.Lee.crossing_pack_from_slack
