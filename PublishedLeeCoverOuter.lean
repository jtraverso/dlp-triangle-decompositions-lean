module

public import PublishedLeeCoverSeed
public import RequestProject.TypedTriangle.CoverDown

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V : Type} [Fintype V]

/-- The available edges between the outer vertices and their inner pools. -/
def crossingReserve (S : Finset V) (pool : V → Finset V) : Finset (Sym2 V) :=
  univ.filter fun e => ∃ u ∉ S, ∃ w ∈ pool u, e = s(u,w)

/-- Cover the residual edges with both endpoints outside the next layer using
only permitted triangles whose other edges belong to the crossing reserve. -/
theorem cover_outer_edges (C : Complex V) (S : Finset V) (pool : V → Finset V)
    (hpool : ∀ u, pool u ⊆ S) (J : Finset (Sym2 V))
    (hJ : ∀ e ∈ J, ∀ x ∈ e, x ∉ S) (hdiag : ∀ e ∈ J, ¬ e.IsDiag)
    {d q : ℕ} (hdeg : ∀ x, (J.filter (x ∈ ·)).card ≤ d)
    (hsupply : ∀ u v, s(u,v) ∈ J →
      J.card + q * (2 * (d + 2*q)) < q * ((pool u ∩ pool v) ∩ C.link u v).card) :
    ∃ P : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P ∧
      J ⊆ P.biUnion triEdges ∧ P.biUnion triEdges ⊆ J ∪ crossingReserve S pool ∧
      ∀ x, ((P.biUnion triEdges).filter (x ∈ ·)).card ≤ 2*d + 2*q := by
  let X := crossingReserve S pool
  let Cand (e : Sym2 V) := S.filter fun w =>
    (∀ x ∈ e, w ∈ pool x) ∧ insert w e.toFinset ∈ C.faces
  have hsep : Disjoint J X := by
    apply disjoint_left.mpr
    intro e he hd
    obtain ⟨u, _, w, hw, rfl⟩ := (mem_filter.mp hd).2
    exact hJ _ he _ (Sym2.mem_mk_right u w) (hpool u hw)
  refine cover_down _ _ J X hsep hdiag Cand ?_ hdeg ?_
  · intro e he w hw
    obtain ⟨hwS, hwp, hwf⟩ := mem_filter.mp hw
    refine ⟨fun hwe => hJ e he w hwe hwS,
      (DLP.TypedEncoding.isAllowed_iff C _).mpr hwf, ?_⟩
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, x, hJ e he x hx, w, hwp x hx, rfl⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hc : Cand s(u,v) = (pool u ∩ pool v) ∩ C.link u v := by
        ext w
        have ht : insert w (s(u,v) : Sym2 V).toFinset ∈ C.faces ↔ w ∈ C.link u v := by
          have htri : insert w (s(u,v) : Sym2 V).toFinset = {u,v,w} := by
            ext z
            simp [Sym2.toFinset_mk_eq, or_assoc, or_left_comm, or_comm]
          rw [htri, C.mem_link]
          rfl
        constructor
        · intro hw
          obtain ⟨_, hwp, hwf⟩ := mem_filter.mp hw
          exact mem_inter.mpr ⟨mem_inter.mpr ⟨hwp u (Sym2.mem_mk_left u v),
            hwp v (Sym2.mem_mk_right u v)⟩, ht.mp hwf⟩
        · intro hw
          obtain ⟨hp, hwf⟩ := mem_inter.mp hw
          obtain ⟨hu, hv⟩ := mem_inter.mp hp
          refine mem_filter.mpr ⟨hpool u hu, ?_, ht.mpr hwf⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hu
          · exact hv
      rw [hc]
      exact hsupply u v he

end DLP.Published.Lee

#print axioms DLP.Published.Lee.cover_outer_edges
