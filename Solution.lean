module

public import PublishedOuterDomain
public import PublishedShadow
public import PublishedCorollary16
public import PublishedFivePartite
public import PublishedTripartite

@[expose] public section

noncomputable section
open Filter Finset Classical TypedTriangle
open scoped Topology

namespace DLP.Palomar
open Published

/-- Vertices of three parts, indexed by part and position. -/
abbrev TripartiteVertex (a : Fin 3 → ℕ) := (i : Fin 3) × Fin (a i)

/-- The complete skeleton with precisely the transversal triples omitted. -/
def tripartiteComplex (a : Fin 3 → ℕ) : Complex (TripartiteVertex a) where
  graph := ⊤
  faces := ((⊤ : SimpleGraph (TripartiteVertex a)).cliqueFinset 3).filter fun T =>
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u.1 = v.1
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

theorem theorem_1_4 {d₁ d₂ : ℝ} (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1) : InDomain d₁ d₂ :=
  theorem_1_4_domain h₁ h₂ h

theorem corollary_1_5 : ∃ θ : ℝ,
    Tendsto (fun ε => sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c})
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 θ) ∧ θ ≤ 73 / 100 := by
  have heq : (fun ε => sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c}) =
      fractionalSTSThreshold := funext fun ε => (fractionalSTSThreshold_eq_shadow ε).symm
  rw [heq]
  exact corollary_1_5_limit

theorem proposition_1_7 {d₁ d₂ : ℝ} (h : InDomain d₁ d₂) :
    d₁ ∈ Set.Icc 0 (1 / 4) ∧ d₂ ∈ Set.Icc 0 1 ∧ 2*d₁ + 3*d₂ < 1 := by
  obtain ⟨hd₁, hd₂, hquarter, hline⟩ := Published.proposition_1_7 h
  exact ⟨⟨hd₁.1, hquarter⟩, hd₂, hline⟩

theorem corollary_1_6 :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
      N ≤ Fintype.card V → (Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) →
      C.graph = ⊤ →
      (∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ)) →
      ∃ D : Finset (Finset V), D ⊆ C.faces ∧
        ∀ u v, C.graph.Adj u v → ∃! t, t ∈ D ∧ u ∈ t ∧ v ∈ t := by
  intro ε hε
  obtain ⟨N,hN⟩ := Published.corollary_1_6 ε hε
  refine ⟨N,?_⟩
  intro V _ _ C hn hmod htop hlink
  obtain ⟨D,hD⟩ := hN C hn hmod htop hlink
  refine ⟨D,fun t ht => (TypedEncoding.isAllowed_iff C t).mp (hD.1 t ht),?_⟩
  intro u v huv
  have he : s(u,v) ∈ edges (TypedEncoding.host C) := by
    simp only [Published.Lee.host_edges_eq_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    exact huv
  obtain ⟨t,ht,het⟩ := hD.exists_mem he
  obtain ⟨hu,hv,_⟩ := mem_triEdges.mp het
  refine ⟨t,⟨ht,hu,hv⟩,?_⟩
  rintro t' ⟨ht',hu',hv'⟩
  exact hD.unique ht' ht (mem_triEdges.mpr ⟨hu',hv',huv.ne⟩) het

theorem proposition_4_1 : ¬ InDomain (1/4) (1/6) :=
  FivePartite.proposition_4_1

theorem proposition_4_2 (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1)
    (hn : 5 ≤ Fintype.card (TripartiteVertex a)) : ¬ Fractional (tripartiteComplex a) ∧
    ∀ u v : TripartiteVertex a, u ≠ v →
      ((tripartiteComplex a).link u v).card ≥ 2 * (tripartiteComplex a).order / 3 - 8 / 3 :=
  Tripartite.proposition_4_2 a ha hn

end DLP.Palomar

set_option pp.fullNames true

#print axioms DLP.Palomar.theorem_1_4
#print axioms DLP.Palomar.corollary_1_5
#print axioms DLP.Palomar.proposition_1_7
#print axioms DLP.Palomar.corollary_1_6
#print axioms DLP.Palomar.proposition_4_1
#print axioms DLP.Palomar.proposition_4_2
