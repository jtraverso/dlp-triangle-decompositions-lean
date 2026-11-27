module

public import PublishedLeePhysical

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Transformer
open Finset Classical TypedTriangle

variable {V L I : Type}

/-- Both modes of an edge-disjoint family of transformers assemble over the
unions of the corresponding boundaries. -/
theorem transform_biUnion {H : Host V L} {F : Set (Multiset L)} (s : Finset I)
    (J P Q : I → Finset (Sym2 V)) (h : ∀ i ∈ s, IsTransformer H F (J i) (P i) (Q i))
    (hdis : (s : Set I).PairwiseDisjoint (fun i => J i ∪ P i ∪ Q i)) :
    IsTransformer H F (s.biUnion J) (s.biUnion P) (s.biUnion Q) := by
  have hSide (B : I → Finset (Sym2 V)) (hsub : ∀ i, B i ⊆ P i ∪ Q i)
      (hdisJ : ∀ i ∈ s, Disjoint (J i) (B i))
      (hpack : ∀ i ∈ s, ∃ D, IsDecomposition H F (J i ∪ B i) D) :
      Disjoint (s.biUnion J) (s.biUnion B) ∧
      ∃ D, IsDecomposition H F (s.biUnion J ∪ s.biUnion B) D := by
    constructor
    · rw [disjoint_biUnion_left]
      intro i hi
      rw [disjoint_biUnion_right]
      intro j hj
      by_cases he : i = j
      · subst j
        exact hdisJ i hi
      · exact (hdis hi hj he).mono (subset_union_left.trans subset_union_left)
          ((hsub j).trans (by intro e he; simp only [mem_union] at he ⊢; tauto))
    · choose! D hD using hpack
      have hx : s.biUnion J ∪ s.biUnion B = s.biUnion (fun i => J i ∪ B i) := by
        ext e
        simp only [mem_union, mem_biUnion]
        grind
      rw [hx]
      refine ⟨_, isDecomposition_biUnion s _ D hD ?_⟩
      intro i hi j hj hij
      have hsmall (a : I) : J a ∪ B a ⊆ J a ∪ P a ∪ Q a := by
        intro e he
        rcases mem_union.mp he with hJ | hB
        · exact mem_union_left _ (mem_union_left _ hJ)
        · rcases mem_union.mp (hsub a hB) with hp | hq
          · exact mem_union_left _ (mem_union_right _ hp)
          · exact mem_union_right _ hq
      exact (hdis hi hj hij).mono (hsmall i) (hsmall j)
  have hp := hSide P (fun _ => subset_union_left) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.2.1)
  have hq := hSide Q (fun _ => subset_union_right) (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2.2)
  exact ⟨hp.1, hq.1, hp.2, hq.2⟩

end DLP.Published.Lee.Transformer

#print axioms DLP.Published.Lee.Transformer.transform_biUnion
