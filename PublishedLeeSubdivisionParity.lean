module

public import PublishedLeeSubdivisionModel

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical SimpleGraph

variable {V I : Type} [Fintype V] [Fintype I]

/-- A loopless cyclic enumeration uses each vertex equally often as a start and
as an end of an oriented edge. The two sets of incidences are disjoint. -/
theorem even_from_cyclic (G : SimpleGraph V) (u : I → V) (next : Equiv.Perm I)
    (hne : ∀ i, u i ≠ u (next i)) (hinj : Function.Injective (fun i => s(u i, u (next i))))
    (hcover : ∀ e, e ∈ G.edgeSet ↔ ∃ i, s(u i, u (next i)) = e) (v : V) :
    Even (G.degree v) := by
  let S := univ.filter fun i => u i = v
  let T := univ.filter fun i => u (next i) = v
  let F : I ↪ Sym2 V := ⟨fun i => s(u i, u (next i)), hinj⟩
  have hST : Disjoint S T := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have hs := (mem_filter.mp hi).2
    have ht := (mem_filter.mp hj).2
    exact hne i (hs.trans ht.symm)
  have hT : T = S.map next.symm.toEmbedding := by
    ext i
    simp only [T, S, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h => ⟨next i, h, next.symm_apply_apply i⟩, fun ⟨j, h, hij⟩ => by simpa [← hij] using h⟩
  have hinc : G.incidenceFinset v = (S ∪ T).map F := by
    ext e
    simp only [mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq, mem_map, mem_union,
      S, T, mem_filter, mem_univ, true_and, F, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨i, rfl⟩ := (hcover e).mp he
      exact ⟨i, by simpa [Sym2.mem_iff, eq_comm] using hv, rfl⟩
    · rintro ⟨i, hv, rfl⟩
      exact ⟨(hcover _).mpr ⟨i, rfl⟩, by simpa [Sym2.mem_iff, eq_comm] using hv⟩
  rw [← card_incidenceFinset_eq_degree, hinc, card_map, card_union_of_disjoint hST, hT, card_map]
  exact Even.add_self _

omit [Fintype I] in
def phaseJump (next : Equiv.Perm I) : Equiv.Perm (I × Fin 4) where
  toFun ij := (if ij.2 = 0 then next ij.1 else ij.1, ij.2)
  invFun ij := (if ij.2 = 0 then next.symm ij.1 else ij.1, ij.2)
  left_inv := by rintro ⟨i, j⟩; by_cases hj : j = 0 <;> simp [hj]
  right_inv := by rintro ⟨i, j⟩; by_cases hj : j = 0 <;> simp [hj]

omit [Fintype I] in
def advance (next : Equiv.Perm I) : Equiv.Perm (I × Fin 4) :=
  (Equiv.prodCongr (Equiv.refl I) (finRotate 4)).trans (phaseJump next)

omit [Fintype V] [Fintype I] in
def start (l : I → V) (ij : I × Fin 4) : Vertex V I :=
  match ij.2.val with
  | 0 => .inl (l ij.1)
  | 1 => fresh ij.1 0
  | 2 => fresh ij.1 1
  | _ => fresh ij.1 2

omit [Fintype V] [Fintype I] in
theorem advance_edge (l : I → V) (next : Equiv.Perm I) (ij : I × Fin 4) :
    s(start l ij, start l (advance next ij)) = pathEdge l (l ∘ next) ij.1 ij.2 := by
  obtain ⟨i, j⟩ := ij
  fin_cases j <;> rfl

theorem graph_even (l : I → V) (next : Equiv.Perm I) (u : Vertex V I) :
    Even ((graph l (l ∘ next)).degree u) := by
  apply even_from_cyclic (graph l (l ∘ next)) (start l) (advance next) _ _ _ u
  · intro ij h
    exact pathEdge_ne_diag l (l ∘ next) ij.1 ij.2 (by rw [← advance_edge, h]; simp)
  · intro ij ik h
    have h' : s(start l ij, start l (advance next ij)) = s(start l ik, start l (advance next ik)) := h
    rw [advance_edge, advance_edge] at h'
    exact pathEdge_injective l (l ∘ next) h'
  · intro e
    rw [graph_edgeSet]
    change e ∈ pathFinset l (l ∘ next) ↔ _
    simp only [pathFinset, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, advance_edge]

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.even_from_cyclic
#print axioms DLP.Published.Lee.Subdivision.graph_even
