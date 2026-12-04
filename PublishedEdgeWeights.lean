module

public import PublishedDLP

@[expose] public section

/-! The dual statements of DLP §2 with weights on the edge set.
The adapter reconciles the manuscript's unordered sum with the ordered sum
used in the complex model. -/

noncomputable section
namespace DLP.Published
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace EdgeWeights

abbrev Weight (C : Complex V) := C.graph.edgeSet → ℝ

def total (C : Complex V) (φ : Weight C) : ℝ :=
  ∑ e ∈ C.graph.edgeFinset.attach, φ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩

def extend (C : Complex V) (φ : Weight C) (e : Sym2 V) : ℝ :=
  if h : e ∈ C.graph.edgeSet then φ ⟨e, h⟩ else 0

def restrict (C : Complex V) (φ : Sym2 V → ℝ) : Weight C := fun e => φ e

def Covered (C : Complex V) (φ : Weight C) : Prop :=
  ∀ u v w, (h : C.Tri u v w) →
    0 ≤ φ ⟨s(u,v), (C.tri_adj h).1⟩ +
      φ ⟨s(u,w), (C.tri_adj h).2.1⟩ + φ ⟨s(v,w), (C.tri_adj h).2.2⟩

theorem covered_extend_iff (C : Complex V) (φ : Weight C) :
    C.Covered (extend C φ) ↔ Covered C φ := by
  constructor <;> intro h u v w ht
  all_goals
    have ha := C.tri_adj ht
    simpa [extend, SimpleGraph.mem_edgeSet, ha.1, ha.2.1, ha.2.2] using h u v w ht

theorem covered_restrict_iff (C : Complex V) (φ : Sym2 V → ℝ) :
    Covered C (restrict C φ) ↔ C.Covered φ := Iff.rfl

theorem edgeSum_eq_twice (C : Complex V) (φ : Sym2 V → ℝ) :
    C.edgeSum φ = 2 * total C (restrict C φ) := by
  let G := C.graph
  let f (p : V × V) : Sym2 V := s(p.1,p.2)
  let P := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  have hmaps (p) (hp : p ∈ P) : f p ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (mem_filter.mp hp).2
  have hsum : C.edgeSum φ = ∑ p ∈ P, φ (f p) := by
    rw [show (∑ p ∈ P, φ (f p)) =
      ∑ p : V × V, if G.Adj p.1 p.2 then φ (f p) else 0 by
        simp only [P, sum_filter], Fintype.sum_prod_type]
    rfl
  rw [hsum, ← sum_fiberwise_of_maps_to hmaps, total, mul_sum]
  conv_lhs => rw [← sum_attach]
  apply sum_congr rfl
  intro e _
  have he : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
  have hcalc (x y : V) (heq : e.1 = s(x,y)) :
      P.filter (fun p => f p = e.1) = {(x,y),(y,x)} := by
    have hxy : G.Adj x y := by
      change s(x,y) ∈ G.edgeSet
      rwa [← heq]
    ext p
    simp only [P, mem_filter, mem_univ, true_and, heq, f, mem_insert, mem_singleton]
    rw [show s(p.1,p.2) = s(x,y) ↔ p = (x,y) ∨ p = (y,x) from
      Sym2.mk_eq_mk_iff (p := p) (q := (x,y))]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨hxy, Or.inl rfl⟩
      · exact ⟨hxy.symm, Or.inr rfl⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective e.1
  change s(x,y) = e.1 at hxy
  have ha : G.Adj x y := by
    change s(x,y) ∈ G.edgeSet
    rwa [hxy]
  have hn : (x,y) ∉ ({(y,x)} : Finset (V × V)) := by
    intro h
    exact ha.ne (congrArg Prod.fst (mem_singleton.mp h))
  rw [hcalc x y hxy.symm, sum_insert hn, sum_singleton]
  simp only [f, restrict]
  rw [Sym2.eq_swap (a := y) (b := x), hxy, two_mul]

theorem edgeSum_extend (C : Complex V) (φ : Weight C) :
    C.edgeSum (extend C φ) = 2 * total C φ := by
  rw [edgeSum_eq_twice]
  congr 1
  unfold total
  apply sum_congr rfl
  intro e _
  simp [restrict, extend, SimpleGraph.mem_edgeFinset.mp e.property]

/-- Lemma 2.2 in the published edge-set convention. -/
theorem lemma_2_2 (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Weight C, Covered C φ ∧ total C φ < 0 := by
  rw [farkas_iff]
  constructor
  · rintro ⟨φ,hc,hn⟩
    rw [edgeSum_eq_twice] at hn
    exact ⟨restrict C φ, (covered_restrict_iff C φ).mpr hc, by linarith⟩
  · rintro ⟨φ,hc,hn⟩
    exact ⟨extend C φ, (covered_extend_iff C φ).mpr hc, by rw [edgeSum_extend]; linarith⟩

/-- Proposition 2.3 with an error bound on the unordered edge sum. -/
theorem proposition_2_3 (C : Complex V) (φ : Weight C) (hc : Covered C φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Weight C, Covered C ψ ∧ (∀ e, φ e ≤ ψ e) ∧ (∀ e, ψ e ≠ 0) ∧
      Function.Injective ψ ∧ total C φ ≤ total C ψ ∧ total C ψ ≤ total C φ + ε := by
  obtain ⟨w,hcov,hle,hn,hi,hlo,hup⟩ :=
    perturb C (extend C φ) ((covered_extend_iff C φ).mpr hc) (ε := 2*ε) (by positivity)
  rw [edgeSum_extend, edgeSum_eq_twice C w] at hlo hup
  refine ⟨restrict C w, hcov, ?_, fun e => hn e, fun _ _ h => Subtype.ext (hi h),
    by linarith, by linarith⟩
  intro e
  simpa [extend, restrict, e.property] using hle (e : Sym2 V)

/-- Lemma 2.4 in the published edge-set convention. -/
theorem lemma_2_4 (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Weight C, Covered C φ ∧ (∀ e, φ e ≠ 0) ∧
      Function.Injective φ ∧ total C φ < 0 := by
  rw [lemma_2_2]
  constructor
  · rintro ⟨φ,hcov,hneg⟩
    obtain ⟨ψ,hc,_,hn,hi,_,hu⟩ := proposition_2_3 C φ hcov (ε := -total C φ/2) (by linarith)
    exact ⟨ψ,hc,hn,hi,by linarith⟩
  · rintro ⟨φ,hc,_,_,hneg⟩
    exact ⟨φ,hc,hneg⟩

end EdgeWeights
end DLP.Published

#print axioms DLP.Published.EdgeWeights.lemma_2_2
#print axioms DLP.Published.EdgeWeights.proposition_2_3
#print axioms DLP.Published.EdgeWeights.lemma_2_4

