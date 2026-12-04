module

public import PublishedThreshold

@[expose] public section

/-! Bridges for the conventions of Definitions 1.2, 1.3, 2.1, and 3.1
of Delcourt–Lesgourgues–Postle. -/

noncomputable section
namespace DLP.Published
open Finset Classical

/-- The triangular domain as defined in the preprint, including the case b = 0. -/
def TriangularDomain (a b d₁ d₂ : ℝ) : Prop :=
  d₁ ∈ Set.Ioc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧
    d₁ ∈ Set.Icc 0 a ∧ d₂ ≤ b - (b/a)*d₁

theorem triangularDomain_iff_normalized {a b d₁ d₂ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TriangularDomain a b d₁ d₂ ↔
      d₁ ∈ Set.Ioc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧ d₁/a + d₂/b ≤ 1 := by
  have hline : b-(b/a)*d₁ = (1-d₁/a)*b := by ring
  constructor
  · rintro ⟨h₁,h₂,_,h⟩
    rw [hline] at h
    have hh := (div_le_iff₀ hb).mpr h
    exact ⟨h₁,h₂,by linarith⟩
  · rintro ⟨h₁,h₂,h⟩
    have hp := div_nonneg h₂.1 hb.le
    have hd : d₁/a ≤ 1 := by linarith
    have hda := (div_le_iff₀ ha).mp hd
    refine ⟨h₁,h₂,⟨h₁.1.le,by simpa using hda⟩,?_⟩
    rw [hline]
    exact (div_le_iff₀ hb).mp (by linarith)

theorem triangularDomain_zero_iff {a d₁ d₂ : ℝ} :
    TriangularDomain a 0 d₁ d₂ ↔ d₁ ∈ Set.Ioc 0 1 ∧ d₁ ≤ a ∧ d₂ = 0 := by
  constructor
  · rintro ⟨h₁,h₂,ha,h⟩
    simp at h
    exact ⟨h₁,ha.2,le_antisymm h h₂.1⟩
  · rintro ⟨h₁,ha,rfl⟩
    exact ⟨h₁,by norm_num,⟨h₁.1.le,ha⟩,by simp⟩

theorem theorem_1_4_triangular_domain {d₁ d₂ : ℝ}
    (h : TriangularDomain (21/100) (27/100) d₁ d₂) : InDomain d₁ d₂ := by
  obtain ⟨h₁,h₂,hn⟩ := (triangularDomain_iff_normalized (by norm_num) (by norm_num)).mp h
  exact theorem_1_4_domain h₁ h₂ hn

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem faces_subset_graph_triangles (C : Complex V) : C.faces ⊆ C.graph.cliqueFinset 3 :=
  fun T h => SimpleGraph.mem_cliqueFinset_iff.mpr (C.face_valid T h)

theorem missing_eq_common_sub_codegree (C : Complex V) (u v : V) :
    (C.missing u v).card = (C.common u v).card - (C.link u v).card := by
  have h := C.missing_card_add_link u v
  omega

/-- Maximum missing codegree. On edgeless graphs its value is zero. -/
def maxMissingCodegree (C : Complex V) : ℕ :=
  ((univ : Finset (V × V)).filter (fun p => C.graph.Adj p.1 p.2)).sup
    fun p => (C.missing p.1 p.2).card

set_option maxHeartbeats 1000000 in
theorem dense_iff_minDegree_maxMissing (C : Complex V) [Nonempty V]
    {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂) :
    letI : DecidableRel C.graph.Adj := Classical.decRel _
    C.Dense d₁ d₂ ↔ (1-d₁)*C.order ≤ (C.graph.minDegree : ℝ) ∧
      (maxMissingCodegree C : ℝ) ≤ d₂*C.order := by
  letI : DecidableRel C.graph.Adj := Classical.decRel _
  have hdeg (v : V) : C.degree v = (C.graph.degree v : ℝ) := by
    simp [Complex.degree, Complex.nbrs, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hnon := mul_nonneg hd₂ C.order_nonneg
  constructor
  · intro h
    constructor
    · obtain ⟨v,hv⟩ := C.graph.exists_minimal_degree_vertex
      rw [hv, ← hdeg]
      exact h.degree v
    · apply (Nat.le_floor_iff hnon).mp
      apply Finset.sup_le_iff.mpr
      intro p hp
      exact Nat.le_floor (h.missing p.1 p.2 (mem_filter.mp hp).2)
  · rintro ⟨hmin,hmax⟩
    constructor
    · intro v
      rw [hdeg]
      exact hmin.trans (Nat.cast_le.mpr (C.graph.minDegree_le_degree v))
    · intro u v huv
      have hm : (u,v) ∈ (univ : Finset (V × V)).filter (fun p => C.graph.Adj p.1 p.2) :=
        mem_filter.mpr ⟨mem_univ _, huv⟩
      have hh : (C.missing u v).card ≤ maxMissingCodegree C := by
        unfold maxMissingCodegree
        exact Finset.le_sup (b := (u,v)) (f := fun p : V × V => (C.missing p.1 p.2).card) hm
      exact (Nat.cast_le.mpr hh : ((C.missing u v).card : ℝ) ≤ (maxMissingCodegree C : ℝ)).trans hmax

open DLP.FirstOrder

theorem discharging_acute (C : Complex V) (φ : Sym2 V → ℝ) {a b c : V}
    (ht : C.Tri a b c) (hb : 0 ≤ φ s(a,b)) (hr : φ s(a,c) < 0)
    (hthird : 0 ≤ φ s(b,c)) :
    FirstOrder.trans C φ a b c = φ s(a,b)/(2*C.redDegree φ a) := by
  simp [FirstOrder.trans, amount, ht, hb, hr, not_lt.mpr hthird, div_eq_mul_inv]

theorem discharging_obtuse (C : Complex V) (φ : Sym2 V → ℝ) {a b c : V}
    (ht : C.Tri a b c) (hb : 0 ≤ φ s(a,b)) (hr : φ s(a,c) < 0)
    (hthird : φ s(b,c) < 0) :
    FirstOrder.trans C φ a b c =
      (-φ s(a,c))/(2*C.redDegree φ a)+(-φ s(a,c))/(2*C.redDegree φ b) := by
  simp [FirstOrder.trans, amount, ht, hb, hr, hthird, div_eq_mul_inv, mul_add]

theorem discharging_zero (C : Complex V) (φ : Sym2 V → ℝ) {a b c : V}
    (h : ¬ C.Tri a b c ∨ φ s(a,b) < 0 ∨ 0 ≤ φ s(a,c)) :
    FirstOrder.trans C φ a b c = 0 := by
  rcases h with h | h | h
  · simp [FirstOrder.trans,h]
  · simp [FirstOrder.trans,amount,not_le.mpr h]
  · simp [FirstOrder.trans,amount,not_lt.mpr h]

end DLP.Published

#print axioms DLP.Published.theorem_1_4_triangular_domain
#print axioms DLP.Published.triangularDomain_zero_iff
#print axioms DLP.Published.dense_iff_minDegree_maxMissing
#print axioms DLP.Published.discharging_acute
#print axioms DLP.Published.discharging_obtuse
#print axioms DLP.Published.discharging_zero

