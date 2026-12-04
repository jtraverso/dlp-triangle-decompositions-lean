module

public import Solution
public import PublishedEdgeWeights
public import PublishedConventions
public import PublishedFractionalSTSLower
public import PublishedPreliminaryRegion
public import PublishedDeletedTuran
public import PublishedEdwards

@[expose] public section

noncomputable section
open Finset Filter Classical

open scoped Topology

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
  exact DLP.Published.EdgeWeights.lemma_2_2 C

theorem proposition_2_3 (C : Complex V) (φ : Weight C) (hc : Covered C φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Weight C, Covered C ψ ∧ (∀ e, φ e ≤ ψ e) ∧ (∀ e, ψ e ≠ 0) ∧
      Function.Injective ψ ∧ total C φ ≤ total C ψ ∧ total C ψ ≤ total C φ + ε := by
  exact DLP.Published.EdgeWeights.proposition_2_3 C φ hc hε

theorem lemma_2_4 (C : Complex V) :
    ¬ Fractional C ↔ ∃ φ : Weight C, Covered C φ ∧ (∀ e, φ e ≠ 0) ∧
      Function.Injective φ ∧ total C φ < 0 := by
  exact DLP.Published.EdgeWeights.lemma_2_4 C

theorem theorem_1_4_triangular_domain {d₁ d₂ : ℝ}
    (h : TriangularDomain (21/100) (27/100) d₁ d₂) : InDomain d₁ d₂ := by
  exact DLP.Published.theorem_1_4_triangular_domain h

theorem triangularDomain_zero_iff {a d₁ d₂ : ℝ} :
    TriangularDomain a 0 d₁ d₂ ↔ d₁ ∈ Set.Ioc 0 1 ∧ d₁ ≤ a ∧ d₂ = 0 := by
  exact DLP.Published.triangularDomain_zero_iff

theorem missing_eq_common_sub_codegree (C : Complex V) (u v : V) :
    (C.missing u v).card = (C.common u v).card - (C.link u v).card := by
  exact DLP.Published.missing_eq_common_sub_codegree C u v

theorem dense_iff_minDegree_maxMissing (C : Complex V) [Nonempty V]
    {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) :
    letI : DecidableRel C.graph.Adj := Classical.decRel _
    C.Dense d₁ d₂ ↔ (1-d₁)*C.order ≤ (C.graph.minDegree : ℝ) ∧
      (maxMissingCodegree C : ℝ) ≤ d₂*C.order := by
  exact DLP.Published.dense_iff_minDegree_maxMissing C hd₂

theorem fractional_sts_right_limit_bounds :
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 fractionalSTSLowerEnvelope) ∧
    2/3 ≤ fractionalSTSLowerEnvelope ∧ fractionalSTSLowerEnvelope ≤ 73/100 := by
  exact DLP.Published.fractional_sts_right_limit_bounds

theorem preliminaryCubic_root :
    ∃! x : ℝ, x ∈ Set.Icc 0 (1/6 : ℝ) ∧ preliminaryCubic x = 0 := by
  exact DLP.Published.preliminaryCubic_root

theorem inDomain_preliminary_region {x d₁ d₂ : ℝ}
    (hx : x ∈ Set.Icc 0 (1/6 : ℝ))
    (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : 2*d₁+d₂ ≤ x) : InDomain d₁ d₂ := by
  exact DLP.Published.inDomain_preliminary_region hx h₁ h₂ h

theorem construction (hs : 3 ≤ s) (ht : 1 ≤ t) :
    ∃ C : Complex (Vertex s t), ∃ φ : Sym2 (Vertex s t) → ℝ,
      Fintype.card (Vertex s t) = s * (3*t) ∧
      (∀ u, s*(3*t)-3*t-1 ≤ (C.nbrs u).card) ∧
      (∃ u, (C.nbrs u).card = s*(3*t)-3*t-1) ∧
      (∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ (s-2)*t) ∧
      (∃ u v, C.graph.Adj u v ∧ (C.missing u v).card = (s-2)*t) ∧
      (∀ u v w, C.Tri u v w → 0 ≤ φ s(u,v) + φ s(u,w) + φ s(v,w)) ∧ edgeSum C φ = -4 ∧ ¬ Fractional C := by
  exact DLP.Published.DeletedTuran.construction hs ht

theorem density_line {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    3 * (((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ))) +
        2 * (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s)) =
      1 + 2 / (3 * (t : ℝ) * s) := by
  exact DLP.Published.DeletedTuran.density_line hs ht

theorem fixed_t_limit {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun s : ℕ =>
      (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s),
       ((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ)))) atTop (𝓝 (0, (1 : ℝ)/3)) := by
  exact DLP.Published.DeletedTuran.fixed_t_limit ht

theorem two_weight_boundary (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (h₁ : d₁ ≤ 1/4) (h₂ : 0 ≤ d₂)
    (hweights : ∀ u v, C.graph.Adj u v → φ s(u,v) = 2 ∨ φ s(u,v) = -1)
    (hcovered : (∀ u v w, C.Tri u v w → 0 ≤ φ s(u,v) + φ s(u,w) + φ s(v,w))) (hnegative : edgeSum C φ < 0) :
    1 < 2*d₁+3*d₂ := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    letI := h
    have hz : edgeSum C φ = 0 := by simp [edgeSum]
    linarith
  | inr h =>
    letI := h
    exact DLP.Published.Edwards.two_weight_boundary C φ hd h₁ h₂ hweights hcovered hnegative

end DLP.Palomar.Expanded

#print axioms DLP.Palomar.theorem_1_4
#print axioms DLP.Palomar.corollary_1_5
#print axioms DLP.Palomar.corollary_1_6
#print axioms DLP.Palomar.proposition_1_7
#print axioms DLP.Palomar.proposition_4_1
#print axioms DLP.Palomar.proposition_4_2
#print axioms DLP.Palomar.Expanded.lemma_2_2
#print axioms DLP.Palomar.Expanded.proposition_2_3
#print axioms DLP.Palomar.Expanded.lemma_2_4
#print axioms DLP.Palomar.Expanded.theorem_1_4_triangular_domain
#print axioms DLP.Palomar.Expanded.triangularDomain_zero_iff
#print axioms DLP.Palomar.Expanded.missing_eq_common_sub_codegree
#print axioms DLP.Palomar.Expanded.dense_iff_minDegree_maxMissing
#print axioms DLP.Palomar.Expanded.fractional_sts_right_limit_bounds
#print axioms DLP.Palomar.Expanded.preliminaryCubic_root
#print axioms DLP.Palomar.Expanded.inDomain_preliminary_region
#print axioms DLP.Palomar.Expanded.construction
#print axioms DLP.Palomar.Expanded.density_line
#print axioms DLP.Palomar.Expanded.fixed_t_limit
#print axioms DLP.Palomar.Expanded.two_weight_boundary
