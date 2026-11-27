module

public import PublishedLeeSubdivisionHost

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical SimpleGraph

abbrev Vertex (A I : Type) := A ⊕ (I × Fin 3)

def fresh {A I : Type} (i : I) (j : Fin 3) : Vertex A I := .inr (i, j)

def pathEdge {A I : Type} (l r : I → A) (i : I) (j : Fin 4) : Sym2 (Vertex A I) :=
  match j.val with
  | 0 => s(.inl (l i), fresh i 0)
  | 1 => s(fresh i 0, fresh i 1)
  | 2 => s(fresh i 1, fresh i 2)
  | _ => s(fresh i 2, .inl (r i))

theorem pathEdge_ne_diag {A I : Type} (l r : I → A) (i : I) (j : Fin 4) :
    ¬ (pathEdge l r i j).IsDiag := by
  fin_cases j <;> simp [pathEdge, fresh]

theorem pathEdge_injective {A I : Type} (l r : I → A) :
    Function.Injective (fun ij : I × Fin 4 => pathEdge l r ij.1 ij.2) := by
  rintro ⟨i, j⟩ ⟨k, p⟩ h
  fin_cases j <;> fin_cases p <;>
    simp [pathEdge, fresh] at h ⊢ <;> tauto

inductive PieceEdge where
  | root | leftRay | rightRay | path (j : Fin 4)
  deriving DecidableEq

def pieceEdge {A I : Type} (l r : I → A) (i : I) (t : PieceEdge) : Sym2 (Vertex A I) :=
  match t with
  | .root => s(.inl (l i), .inl (r i))
  | .leftRay => s(.inl (l i), fresh i 1)
  | .rightRay => s(.inl (r i), fresh i 1)
  | .path j => pathEdge l r i j

theorem pieceEdge_injective {A I : Type} (l r : I → A) (hne : ∀ i, l i ≠ r i)
    (hinj : Function.Injective (fun i => s(l i, r i))) :
    Function.Injective (fun it : I × PieceEdge => pieceEdge l r it.1 it.2) := by
  rintro ⟨i, t⟩ ⟨k, u⟩ h
  cases t <;> cases u
  case path.path j p =>
    have hPath := pathEdge_injective l r
    have hp : (i, j) = (k, p) := @hPath (i,j) (k,p) h
    exact congrArg (fun s : I × Fin 4 => (s.1, PieceEdge.path s.2)) hp
  case' root.path j => fin_cases j
  case' leftRay.path j => fin_cases j
  case' rightRay.path j => fin_cases j
  case' path.root j => fin_cases j
  case' path.leftRay j => fin_cases j
  case' path.rightRay j => fin_cases j
  all_goals simp [pieceEdge, pathEdge, fresh] at h ⊢
  all_goals try tauto
  all_goals first
    | exact hinj (Sym2.eq_iff.mpr h)
    | obtain ⟨he, rfl⟩ := h; exact hne _ he
    | obtain ⟨he, rfl⟩ := h; exact hne _ he.symm

def pathFinset {A I : Type} [Fintype I] (l r : I → A) : Finset (Sym2 (Vertex A I)) :=
  univ.map ⟨fun ij : I × Fin 4 => pathEdge l r ij.1 ij.2, pathEdge_injective l r⟩

def graph {A I : Type} [Fintype I] (l r : I → A) : SimpleGraph (Vertex A I) :=
  fromEdgeSet (pathFinset l r : Set (Sym2 (Vertex A I)))

theorem graph_edgeSet {A I : Type} [Fintype I] (l r : I → A) :
    (graph l r).edgeSet = (pathFinset l r : Set (Sym2 (Vertex A I))) := by
  rw [graph, edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp (show e ∈ pathFinset l r from he)
  exact pathEdge_ne_diag l r i j

theorem graph_edgeFinset {A I : Type} [Fintype A] [Fintype I] (l r : I → A) :
    (graph l r).edgeFinset = pathFinset l r := by
  ext e
  rw [mem_edgeFinset, graph_edgeSet]
  rfl

theorem graph_edge_card {A I : Type} [Fintype A] [Fintype I] (l r : I → A) :
    (graph l r).edgeFinset.card = Fintype.card I * 4 := by
  rw [graph_edgeFinset, pathFinset, card_map, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Identifying the old vertices turns each subdivided edge into a four-cycle.
Every edge retains its path index and its position within that path. -/
def collapse {A I : Type} : Vertex A I → Vertex PUnit I :=
  Sum.map (fun _ => PUnit.unit) id

theorem collapse_edge {A I : Type} (l r : I → A) (i : I) (j : Fin 4) :
    Sym2.map collapse (pathEdge l r i j) = pathEdge (fun _ => PUnit.unit) (fun _ => PUnit.unit) i j := by
  fin_cases j <;> rfl

theorem collapse_hom {A I : Type} [Fintype I] (l r : I → A) :
    Set.InjOn (Sym2.map collapse) (graph l r).edgeSet ∧
      Sym2.map collapse '' (graph l r).edgeSet = (graph (fun _ : I => PUnit.unit) (fun _ => PUnit.unit)).edgeSet := by
  rw [graph_edgeSet, graph_edgeSet]
  constructor
  · intro e he d hd heq
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp (show e ∈ pathFinset l r from he)
    obtain ⟨⟨k, p⟩, _, rfl⟩ := mem_map.mp (show d ∈ pathFinset l r from hd)
    change Sym2.map collapse (pathEdge l r i j) = Sym2.map collapse (pathEdge l r k p) at heq
    rw [collapse_edge, collapse_edge] at heq
    have hPath := pathEdge_injective (fun _ : I => PUnit.unit) (fun _ => PUnit.unit)
    have h : (i,j) = (k,p) := @hPath (i,j) (k,p) heq
    exact congrArg (fun ij : I × Fin 4 => pathEdge l r ij.1 ij.2) h
  · ext e
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp (show d ∈ pathFinset l r from hd)
      exact mem_map.mpr ⟨(i,j), mem_univ _, (collapse_edge l r i j).symm⟩
    · intro he
      obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp (show e ∈ pathFinset (fun _ : I => PUnit.unit) (fun _ => PUnit.unit) from he)
      exact ⟨pathEdge l r i j, mem_map.mpr ⟨(i,j), mem_univ _, rfl⟩, collapse_edge l r i j⟩

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.pieceEdge_injective
#print axioms DLP.Published.Lee.Subdivision.graph_edge_card
#print axioms DLP.Published.Lee.Subdivision.collapse_hom
