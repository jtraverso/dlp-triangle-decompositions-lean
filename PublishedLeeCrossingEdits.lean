module

public import PublishedLeeCoverOuter

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {V : Type} [Fintype V]

/-- The crossing neighbours of an outer vertex in a finite leave. -/
def crossingNeighbourPool (J : Finset (Sym2 V)) (S : Finset V) (a : V) : Finset V :=
  S.filter fun x => s(a,x) ∈ J

private theorem edge_pair_injective (a : V) : Function.Injective (fun x : V => s(a,x)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

private theorem crossingReserve_pair (S : Finset V) (A : V → Finset V)
    (hA : ∀ u ∉ S, A u ⊆ S) {a x : V} (ha : a ∉ S) :
    s(a,x) ∈ crossingReserve S A ↔ x ∈ A a := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := (mem_filter.mp h).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨hav,_⟩
    · exact hv
    · exact (ha (hav.symm ▸ hA u hu hv)).elim
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,a,ha,x,h,rfl⟩

/-- After a sparse leave is added to the crossing reserve and triangles are
removed, losses in a pool are charged to the used degree at its outer vertex.
Gains are charged to the leave degree at either endpoint. -/
theorem crossing_neighbour_pool_edits (S : Finset V) (A : V → Finset V)
    (hA : ∀ a ∉ S, A a ⊆ S) (R D : Finset (Sym2 V)) :
    let O := (univ : Finset V) \ S
    let A' := crossingNeighbourPool ((R ∪ crossingReserve S A) \ D) S
    (∀ a ∈ O, (A a \ A' a).card ≤ (D.filter (a ∈ ·)).card) ∧
    (∀ a ∈ O, (A' a \ A a).card ≤ (R.filter (a ∈ ·)).card) ∧
    ∀ x, (O.filter fun a => x ∈ A' a \ A a).card ≤ (R.filter (x ∈ ·)).card := by
  let O := (univ : Finset V) \ S
  let A' := crossingNeighbourPool ((R ∪ crossingReserve S A) \ D) S
  have hgain (a : V) (ha : a ∉ S) (x : V) (hx : x ∈ A' a \ A a) : s(a,x) ∈ R := by
    obtain ⟨hnew,hold⟩ := mem_sdiff.mp hx
    obtain ⟨_,he⟩ := mem_filter.mp hnew
    exact (mem_union.mp (mem_sdiff.mp he).1).resolve_right
      (fun h => hold ((crossingReserve_pair S A hA ha).mp h))
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply card_le_card_of_injOn (fun x => s(a,x)) ?_ (edge_pair_injective a).injOn
    intro x hx
    have ha' := (mem_sdiff.mp ha).2
    obtain ⟨hxA,hxA'⟩ := mem_sdiff.mp hx
    have hD : s(a,x) ∈ D := by
      by_contra hn
      exact hxA' (mem_filter.mpr ⟨hA a ha' hxA, mem_sdiff.mpr
        ⟨mem_union_right _ ((crossingReserve_pair S A hA ha').mpr hxA),hn⟩⟩)
    exact mem_filter.mpr ⟨hD,Sym2.mem_mk_left _ _⟩
  · intro a ha
    apply card_le_card_of_injOn (fun x => s(a,x)) ?_ (edge_pair_injective a).injOn
    intro x hx
    exact mem_filter.mpr ⟨hgain a (mem_sdiff.mp ha).2 x hx,Sym2.mem_mk_left _ _⟩
  · intro x
    apply card_le_card_of_injOn (fun a => s(x,a)) ?_ (edge_pair_injective x).injOn
    intro a ha
    obtain ⟨haO,haA⟩ := mem_filter.mp ha
    have he := hgain a (mem_sdiff.mp haO).2 x haA
    have he' : s(x,a) ∈ R := by rwa [Sym2.eq_swap]
    exact mem_filter.mpr ⟨he',Sym2.mem_mk_left _ _⟩

/-- Changing pools at most by the measured additions and deletions gives
the corresponding order, link and overlap estimates. -/
theorem edited_pool_counts {Z : Type*} (A A' B B' L : Finset Z) :
    A.card ≤ A'.card + (A \ A').card ∧
    A'.card ≤ A.card + (A' \ A).card ∧
    (A ∩ L).card ≤ (A' ∩ L).card + (A \ A').card ∧
    (A' ∩ B').card ≤ (A ∩ B).card + (A' \ A).card + (B' \ B).card := by
  have hs (X Y : Finset Z) : X.card ≤ Y.card + (X \ Y).card := by
    have hp : X ⊆ Y ∪ (X \ Y) := by
      intro x hx
      by_cases hy : x ∈ Y
      · exact mem_union_left _ hy
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hy⟩)
    exact (card_le_card hp).trans (card_union_le _ _)
  refine ⟨hs A A',hs A' A,?_,?_⟩
  · have hsub : (A ∩ L) \ (A' ∩ L) ⊆ A \ A' := by
      intro x hx
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
      obtain ⟨ha,hl⟩ := mem_inter.mp hh
      exact mem_sdiff.mpr ⟨ha,fun ha' => hn (mem_inter.mpr ⟨ha',hl⟩)⟩
    exact (hs _ _).trans (Nat.add_le_add_left (card_le_card hsub) _)
  · have hsub : (A' ∩ B') \ (A ∩ B) ⊆ (A' \ A) ∪ (B' \ B) := by
      intro x hx
      obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
      obtain ⟨ha',hb'⟩ := mem_inter.mp hh
      by_cases ha : x ∈ A
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hb',fun hb => hn (mem_inter.mpr ⟨ha,hb⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha',ha⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    simpa only [Nat.add_assoc] using
      (hs (A' ∩ B') (A ∩ B)).trans (Nat.add_le_add_left h (A ∩ B).card)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.crossing_neighbour_pool_edits
#print axioms DLP.Published.Lee.edited_pool_counts
