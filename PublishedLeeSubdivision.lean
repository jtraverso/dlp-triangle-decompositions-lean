module

public import PublishedLeePhysical

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical DLP.Trades TypedTriangle

variable {V : Type} [Fintype V]

set_option maxHeartbeats 1600000 in
/-- The single-edge operation in Lemma 4.6. Vertices `0,1` are endpoints,
`2` subdivides the edge and `3,4` subdivide the resulting two edges. -/
theorem edge_subdivision_transformer (C : Complex V) (f : Fin 5 ↪ V)
    (hbase : C.Tri (f 0) (f 1) (f 2)) (hfirst : C.Tri (f 0) (f 2) (f 3))
    (hsecond : C.Tri (f 1) (f 2) (f 4)) :
    IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      {s(f 0, f 2), s(f 1, f 2)} {s(f 0, f 1)}
      {s(f 0, f 3), s(f 2, f 3), s(f 1, f 4), s(f 2, f 4)} := by
  have hne {i j : Fin 5} (h : i ≠ j) : f i ≠ f j := f.injective.ne h
  have hneq (i j k t : Fin 5) : s(f i, f j) = s(f k, f t) ↔
      (i = k ∧ j = t) ∨ (i = t ∧ j = k) := by
    rw [Sym2.eq_iff]
    simp only [f.injective.eq_iff]
  have hb : triEdges ({f 0, f 1, f 2} : Finset V) = {s(f 0, f 1), s(f 0, f 2), s(f 1, f 2)} :=
    triEdges_triple (a := f 0) (b := f 1) (c := f 2)
      (hne (i := 0) (j := 1) (by decide)) (hne (i := 0) (j := 2) (by decide)) (hne (i := 1) (j := 2) (by decide))
  have hx : triEdges ({f 0, f 2, f 3} : Finset V) = {s(f 0, f 2), s(f 0, f 3), s(f 2, f 3)} :=
    triEdges_triple (a := f 0) (b := f 2) (c := f 3)
      (hne (i := 0) (j := 2) (by decide)) (hne (i := 0) (j := 3) (by decide)) (hne (i := 2) (j := 3) (by decide))
  have hy : triEdges ({f 1, f 2, f 4} : Finset V) = {s(f 1, f 2), s(f 1, f 4), s(f 2, f 4)} :=
    triEdges_triple (a := f 1) (b := f 2) (c := f 4)
      (hne (i := 1) (j := 2) (by decide)) (hne (i := 1) (j := 4) (by decide)) (hne (i := 2) (j := 4) (by decide))
  have hdis : Disjoint (triEdges ({f 0, f 2, f 3} : Finset V)) (triEdges ({f 1, f 2, f 4} : Finset V)) := by
    rw [hx, hy]
    simp [hneq]
  refine ⟨?_, ?_, ⟨{{f 0, f 1, f 2}}, ?_⟩, ⟨{{f 0, f 2, f 3}, {f 1, f 2, f 4}}, ?_⟩⟩
  · simp [hneq]
  · simp [hneq]
  · refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rw [mem_singleton] at hT
      subst T
      exact (DLP.TypedEncoding.isAllowed_iff C _).mpr hbase
    · intro T hT U hU hTU
      simp only [coe_singleton, Set.mem_singleton_iff] at hT hU
      exact (hTU (hT.trans hU.symm)).elim
    · ext e
      simp [hb] <;> tauto
  · refine ⟨?_, ?_, ?_⟩
    · intro T hT
      apply (DLP.TypedEncoding.isAllowed_iff C _).mpr
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact hfirst
      · exact hsecond
    · intro T hT U hU hTU
      simp only [mem_coe, mem_insert, mem_singleton] at hT hU
      rcases hT with rfl | rfl <;> rcases hU with rfl | rfl
      · exact (hTU rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hTU rfl).elim
    · ext e
      simp [hx, hy] <;> tauto

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.edge_subdivision_transformer
