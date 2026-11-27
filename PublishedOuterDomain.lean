module

public import PublishedOuter
public import PublishedCut

@[expose] public section

namespace DLP.Published

/-- Proposition 1.7 of DLP, including the real boundary of its excluded region. -/
theorem proposition_1_7 {d₁ d₂ : ℝ} (h : InDomain d₁ d₂) :
    d₁ ∈ Set.Icc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧ d₁ ≤ 1/4 ∧ 2*d₁ + 3*d₂ < 1 := by
  have hd₁ : d₁ ≤ 1/4 := le_of_not_gt (fun hh => Cut.outside_degree_bound hh h)
  exact ⟨⟨h.1.1.le, h.1.2⟩, h.2.1, hd₁,
    lt_of_not_ge (fun hline => Outer.outside_mixed_halfplane h.1.1 hd₁ hline h)⟩

end DLP.Published

#print axioms DLP.Published.proposition_1_7
