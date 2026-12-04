module

public import Mathlib

@[expose] public section

/-!
# Triangle decompositions of two-dimensional simplicial complexes

Theorem 1.4, Corollaries 1.5 and 1.6, and Propositions 1.7, 4.1 and 4.2 of Michelle Delcourt,
Thomas Lesgourgues and Luke Postle, arXiv:2611.28360v1.
-/

noncomputable section
open Finset Classical Filter
open scoped Topology

namespace DLP

/-- A simple graph with a specified family of permitted triangles. -/
structure Complex (V : Type*) where
  graph : SimpleGraph V
  faces : Finset (Finset V)
  face_valid : ∀ T ∈ faces, graph.IsNClique 3 T

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Complex

/-- The number of vertices. -/
def order (C : Complex V) : ℝ := Fintype.card V

/-- The triple is a permitted face. -/
def Tri (C : Complex V) (u v w : V) : Prop := {u, v, w} ∈ C.faces

/-- The graph neighbours of a vertex. -/
def nbrs (C : Complex V) (u : V) : Finset V := by
  classical
  exact univ.filter (C.graph.Adj u)

/-- The graph degree. -/
def degree (C : Complex V) (u : V) : ℝ := (C.nbrs u).card

/-- The graph neighbours common to the pair. -/
def common (C : Complex V) (u v : V) : Finset V := C.nbrs u ∩ C.nbrs v

/-- The vertices making a permitted face with the pair. -/
def link (C : Complex V) (u v : V) : Finset V := by
  classical
  exact univ.filter (C.Tri u v)

/-- The graph common neighbours missing from the face link. -/
def missing (C : Complex V) (u v : V) : Finset V := C.common u v \ C.link u v

/-- Minimum graph degree at least `(1-d₁)n` and maximum missing codegree at most `d₂n`. -/
structure Dense (C : Complex V) (d₁ d₂ : ℝ) : Prop where
  degree : ∀ u, (1 - d₁) * C.order ≤ C.degree u
  missing : ∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ d₂ * C.order

end Complex

namespace Published

/-- Nonnegative weights on faces with total weight one at every graph edge. -/
def Fractional (C : Complex V) : Prop :=
  ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
    ∀ u v, C.graph.Adj u v → ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = 1

/-- Membership in the eventual fractional-decomposition domain of Definition 1.2. -/
def InDomain (d₁ d₂ : ℝ) : Prop :=
  d₁ ∈ Set.Ioc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V → C.Dense d₁ d₂ → Fractional C

/-- For all sufficiently large orders, a hypergraph with shadow minimum degree
at least `(1-ε)(n-1)` and essential codegree at least `c(n-2)` admits a fractional
decomposition of its shadow. The nonempty links make the graph exactly the shadow. -/
def STSShadowBound (ε c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V → (∀ u v, C.graph.Adj u v → (C.link u v).Nonempty) →
    (∀ v, (1 - ε) * (C.order - 1) ≤ C.degree v) →
    (∀ u v, C.graph.Adj u v → c * (C.order - 2) ≤ ((C.link u v).card : ℝ)) → Fractional C

end Published

namespace Palomar
open Published

/-- Vertices of three parts, indexed by part and position. -/
abbrev TripartiteVertex (a : Fin 3 → ℕ) := (i : Fin 3) × Fin (a i)

/-- The complete skeleton with precisely the transversal triples omitted. -/
def tripartiteComplex (a : Fin 3 → ℕ) : Complex (TripartiteVertex a) where
  graph := ⊤
  faces := ((⊤ : SimpleGraph (TripartiteVertex a)).cliqueFinset 3).filter fun T =>
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u.1 = v.1
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

/-- Theorem 1.4. The triangle with intercepts `0.21` and `0.27` lies in the fractional domain. -/
theorem theorem_1_4 {d₁ d₂ : ℝ} (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1) : InDomain d₁ d₂ := by
  sorry

/-- Corollary 1.5. The fractional Steiner triple system threshold has a right-hand limit
at zero shadow deficit, and this limit is at most `0.73`. -/
theorem corollary_1_5 : ∃ θ : ℝ,
    Tendsto (fun ε => sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c})
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 θ) ∧ θ ≤ 73 / 100 := by
  sorry

/-- Proposition 1.7. Membership in the fractional domain imposes both outer bounds. -/
theorem proposition_1_7 {d₁ d₂ : ℝ} (h : InDomain d₁ d₂) :
    d₁ ∈ Set.Icc 0 (1 / 4) ∧ d₂ ∈ Set.Icc 0 1 ∧ 2*d₁ + 3*d₂ < 1 := by
  sorry

/-- Corollary 1.6. The codegree bound above three quarters forces a Steiner triple system at large admissible orders. -/
theorem corollary_1_6 :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
      N ≤ Fintype.card V → (Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) →
      C.graph = ⊤ →
      (∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ)) →
      ∃ D : Finset (Finset V), D ⊆ C.faces ∧
        ∀ u v, C.graph.Adj u v → ∃! t, t ∈ D ∧ u ∈ t ∧ v ∈ t := by
  sorry

/-- Proposition 4.1. The five-part construction excludes this parameter pair. -/
theorem proposition_4_1 : ¬ InDomain (1/4) (1/6) := by
  sorry

/-- Proposition 4.2. The equitable tripartite construction has the stated codegree and prevents a fractional decomposition. -/
theorem proposition_4_2 (a : Fin 3 → ℕ) (ha : ∀ i j, a i ≤ a j + 1)
    (hn : 5 ≤ Fintype.card (TripartiteVertex a)) : ¬ Fractional (tripartiteComplex a) ∧
    ∀ u v : TripartiteVertex a, u ≠ v →
      ((tripartiteComplex a).link u v).card ≥ 2 * (tripartiteComplex a).order / 3 - 8 / 3 := by
  sorry

end Palomar
end DLP

namespace DLP.Palomar.Expanded

open DLP.Published

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Weight (C : Complex V) := C.graph.edgeSet → ℝ

def total (C : Complex V) (φ : Weight C) : ℝ :=
  ∑ e ∈ C.graph.edgeFinset.attach, φ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩

omit [Fintype V] in
theorem permitted_adj (C : Complex V) {u v w : V} (h : C.Tri u v w) :
    C.graph.Adj u v ∧ C.graph.Adj u w ∧ C.graph.Adj v w :=
  SimpleGraph.is3Clique_triple_iff.mp (C.face_valid _ h)

def Covered (C : Complex V) (φ : Weight C) : Prop :=
  ∀ u v w, (h : C.Tri u v w) →
    0 ≤ φ ⟨s(u,v), (permitted_adj C h).1⟩ +
      φ ⟨s(u,w), (permitted_adj C h).2.1⟩ + φ ⟨s(v,w), (permitted_adj C h).2.2⟩

def TriangularDomain (a b d₁ d₂ : ℝ) : Prop :=
  d₁ ∈ Set.Ioc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧
    d₁ ∈ Set.Icc 0 a ∧ d₂ ≤ b - (b/a)*d₁

def maxMissingCodegree (C : Complex V) : ℕ :=
  ((univ : Finset (V × V)).filter (fun p => C.graph.Adj p.1 p.2)).sup
    fun p => (C.missing p.1 p.2).card

noncomputable def preliminaryCubic (x : ℝ) : ℝ := 8*x^3-22*x^2+10*x-1

def LocalSTSBound (ε c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V →
    (∀ v, (1 - ε) * (C.order - 1) ≤ C.degree v) →
    (∀ u v, C.graph.Adj u v → c * (C.order - 2) ≤ ((C.link u v).card : ℝ)) → Fractional C

def fractionalSTSThreshold (ε : ℝ) : ℝ := sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ LocalSTSBound ε c}

def fractionalSTSLowerEnvelope : ℝ :=
  sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, LocalSTSBound ε c}

def edgeSum (C : DLP.Complex V) (φ : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, if C.graph.Adj u v then φ s(u, v) else 0

abbrev Vertex (s t : ℕ) := Fin s × (Fin 3 × Fin t)

theorem lemma_2_2 (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Weight C, Covered C φ ∧ total C φ < 0 := by
  sorry

theorem proposition_2_3 (C : Complex V) (φ : Weight C) (hc : Covered C φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Weight C, Covered C ψ ∧ (∀ e, φ e ≤ ψ e) ∧ (∀ e, ψ e ≠ 0) ∧
      Function.Injective ψ ∧ total C φ ≤ total C ψ ∧ total C ψ ≤ total C φ + ε := by
  sorry

theorem lemma_2_4 (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Weight C, Covered C φ ∧ (∀ e, φ e ≠ 0) ∧
      Function.Injective φ ∧ total C φ < 0 := by
  sorry

theorem theorem_1_4_triangular_domain {d₁ d₂ : ℝ}
    (h : TriangularDomain (21/100) (27/100) d₁ d₂) : InDomain d₁ d₂ := by
  sorry

theorem triangularDomain_zero_iff {a d₁ d₂ : ℝ} :
    TriangularDomain a 0 d₁ d₂ ↔ d₁ ∈ Set.Ioc 0 1 ∧ d₁ ≤ a ∧ d₂ = 0 := by
  sorry

theorem missing_eq_common_sub_codegree (C : Complex V) (u v : V) :
    (C.missing u v).card = (C.common u v).card - (C.link u v).card := by
  sorry

theorem dense_iff_minDegree_maxMissing (C : Complex V) [Nonempty V]
    {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) :
    letI : DecidableRel C.graph.Adj := Classical.decRel _
    C.Dense d₁ d₂ ↔ (1-d₁)*C.order ≤ (C.graph.minDegree : ℝ) ∧
      (maxMissingCodegree C : ℝ) ≤ d₂*C.order := by
  sorry

theorem fractional_sts_right_limit_bounds :
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 fractionalSTSLowerEnvelope) ∧
    2/3 ≤ fractionalSTSLowerEnvelope ∧ fractionalSTSLowerEnvelope ≤ 73/100 := by
  sorry

theorem preliminaryCubic_root :
    ∃! x : ℝ, x ∈ Set.Icc 0 (1/6 : ℝ) ∧ preliminaryCubic x = 0 := by
  sorry

theorem inDomain_preliminary_region {x d₁ d₂ : ℝ}
    (hx : x ∈ Set.Icc 0 (1/6 : ℝ))
    (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : 2*d₁+d₂ ≤ x) : InDomain d₁ d₂ := by
  sorry

theorem construction (hs : 3 ≤ s) (ht : 1 ≤ t) :
    ∃ C : Complex (Vertex s t), ∃ φ : Sym2 (Vertex s t) → ℝ,
      Fintype.card (Vertex s t) = s * (3*t) ∧
      (∀ u, s*(3*t)-3*t-1 ≤ (C.nbrs u).card) ∧
      (∃ u, (C.nbrs u).card = s*(3*t)-3*t-1) ∧
      (∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ (s-2)*t) ∧
      (∃ u v, C.graph.Adj u v ∧ (C.missing u v).card = (s-2)*t) ∧
      (∀ u v w, C.Tri u v w → 0 ≤ φ s(u,v) + φ s(u,w) + φ s(v,w)) ∧ edgeSum C φ = -4 ∧ ¬ Fractional C := by
  sorry

theorem density_line {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    3 * (((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ))) +
        2 * (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s)) =
      1 + 2 / (3 * (t : ℝ) * s) := by
  sorry

theorem fixed_t_limit {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun s : ℕ =>
      (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s),
       ((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ)))) atTop (𝓝 (0, (1 : ℝ)/3)) := by
  sorry

theorem two_weight_boundary (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (h₁ : d₁ ≤ 1/4) (h₂ : 0 ≤ d₂)
    (hweights : ∀ u v, C.graph.Adj u v → φ s(u,v) = 2 ∨ φ s(u,v) = -1)
    (hcovered : (∀ u v w, C.Tri u v w → 0 ≤ φ s(u,v) + φ s(u,w) + φ s(v,w))) (hnegative : edgeSum C φ < 0) :
    1 < 2*d₁+3*d₂ := by
  sorry

end DLP.Palomar.Expanded
