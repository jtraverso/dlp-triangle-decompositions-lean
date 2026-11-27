module

public import PublishedLeeVortex

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {V : Type} [Fintype V]

/-- A vertex vortex with its immediate child exposed, for the protection
condition used in the cover-down induction. -/
inductive CoverChain (C : Complex V) (α q : ℝ) (M : ℕ) :
    Finset V → Finset V → Finset V → Prop
  | stop {S} : q*M/2 ≤ (S.card : ℝ) → S.card ≤ M → CoverChain C α q M S ∅ S
  | step {S T W U} : M < S.card → T ⊆ S →
      q*S.card/2 ≤ (T.card : ℝ) → (T.card : ℝ) ≤ 2*q*S.card →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → α*T.card ≤ (((C.link u v) ∩ T).card : ℝ)) →
      CoverChain C α q M T W U → CoverChain C α q M S T U

theorem VertexVortex.to_cover_chain {C : Complex V} {α q : ℝ} {M : ℕ}
    {S U : Finset V} (h : VertexVortex C α q M S U) :
    ∃ T, CoverChain C α q M S T U := by
  induction h with
  | stop hlo hhi => exact ⟨∅,CoverChain.stop hlo hhi⟩
  | step hM hsub hlo hhi hlink _ ih =>
    obtain ⟨W,hW⟩ := ih
    exact ⟨_,CoverChain.step hM hsub hlo hhi hlink hW⟩

theorem CoverChain.child_bounds {C : Complex V} {α q : ℝ} {M : ℕ}
    {S T U : Finset V} (h : CoverChain C α q M S T U) (hq : 0 ≤ q) :
    T ⊆ S ∧ (T.card : ℝ) ≤ 2*q*S.card := by
  cases h with
  | stop =>
    refine ⟨empty_subset _,?_⟩
    simp only [card_empty,Nat.cast_zero]
    positivity
  | step _ hsub _ hhi _ _ => exact ⟨hsub,hhi⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.VertexVortex.to_cover_chain
#print axioms DLP.Published.Lee.CoverChain.child_bounds
