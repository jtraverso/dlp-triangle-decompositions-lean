module

public import PublishedLeeSubdivisionModel
public import PublishedLeeTransformerFamily

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical TypedTriangle DLP.Trades

variable {V A I : Type} [Fintype V] [Fintype I]

/-- Place every midpoint in one layer and then every outer subdivision vertex
in a second layer. The vertices used by different edges are fresh globally. -/
theorem embed_subdivision_vertices (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (l r : I → A) (hne : ∀ i, l i ≠ r i) (L : A ↪ V)
    (blocked : Finset V) (hL : ∀ a, L a ∈ blocked)
    (hbudget : ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ f : Vertex A I ↪ V, (∀ a, f (.inl a) = L a) ∧ (∀ i j, f (fresh i j) ∉ blocked) ∧
      ∀ i, C.Tri (L (l i)) (L (r i)) (f (fresh i 1)) ∧
        C.Tri (L (l i)) (f (fresh i 1)) (f (fresh i 0)) ∧
        C.Tri (L (r i)) (f (fresh i 1)) (f (fresh i 2)) := by
  let mid (i : I) : List (V × V) := [(L (l i), L (r i))]
  have hmid : ((blocked.card + Fintype.card I : ℕ) : ℝ) ≤ 4 * ε * C.order :=
    (show ((blocked.card + Fintype.card I : ℕ) : ℝ) ≤ ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) by
      exact_mod_cast (by omega : blocked.card + Fintype.card I ≤ blocked.card + 3 * Fintype.card I)).trans hbudget
  obtain ⟨X, hX, hXt⟩ := embed_layer C hε mid (by intro i; simp [mid]) (by
    intro i p hp
    rw [show p = (L (l i), L (r i)) from List.mem_singleton.mp hp]
    exact hlink _ _ (L.injective.ne (hne i))) blocked hmid
  let used := blocked ∪ univ.map X
  have hUsed : used.card ≤ blocked.card + Fintype.card I := by
    simpa [used] using card_union_le blocked (univ.map X)
  have hpost : ((used.card + Fintype.card (I × Bool) : ℕ) : ℝ) ≤ 4 * ε * C.order := by
    refine (show ((used.card + Fintype.card (I × Bool) : ℕ) : ℝ) ≤
      ((blocked.card + 3 * Fintype.card I : ℕ) : ℝ) from ?_).trans hbudget
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast (show used.card + Fintype.card I * 2 ≤ blocked.card + 3 * Fintype.card I by omega)
  let outer (ib : I × Bool) : List (V × V) := [(L ((if ib.2 then r else l) ib.1), X ib.1)]
  obtain ⟨Y, hYall, hYt⟩ := embed_layer C hε outer (by intro i; simp [outer]) (by
    intro ib p hp
    rw [show p = (L ((if ib.2 then r else l) ib.1), X ib.1) from List.mem_singleton.mp hp]
    apply hlink
    intro h
    change L ((if ib.2 then r else l) ib.1) = X ib.1 at h
    exact hX ib.1 (h ▸ hL _)) used hpost
  have hY (ib : I × Bool) : Y ib ∉ blocked := fun h => hYall ib (mem_union_left _ h)
  have hXY (i : I) (ib : I × Bool) : X i ≠ Y ib := fun h => hYall ib
    (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, h⟩))
  let F : I × Fin 3 → V := fun ⟨i, j⟩ =>
    match j.val with
    | 0 => Y (i, false)
    | 1 => X i
    | _ => Y (i, true)
  have hF (ij : I × Fin 3) : F ij ∉ blocked := by
    obtain ⟨i, j⟩ := ij
    fin_cases j <;> first | exact hY _ | exact hX _
  have hFinj : Function.Injective F := by
    rintro ⟨i,j⟩ ⟨k,t⟩ h
    fin_cases j <;> fin_cases t <;> simp only [F] at h
    all_goals try (have hi := X.injective h; subst k; rfl)
    all_goals try exact (hXY _ _ h).elim
    all_goals try exact (hXY _ _ h.symm).elim
    all_goals
      have hy := Y.injective h
      first
      | (have hi : i = k := congrArg Prod.fst hy; subst k; rfl)
      | cases (congrArg Prod.snd hy)
  let f : Vertex A I ↪ V := ⟨Sum.elim L F, by
    intro u v h
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (L.injective h)
      | inr ij =>
        change L a = F ij at h
        exact (hF ij (h ▸ hL a)).elim
    | inr ij =>
      cases v with
      | inl a =>
        change F ij = L a at h
        exact (hF ij (h.symm ▸ hL a)).elim
      | inr ik => exact congrArg Sum.inr (hFinj h)⟩
  refine ⟨f, fun _ => rfl, fun i j => hF (i,j), fun i => ⟨?_, ?_, ?_⟩⟩
  · exact hXt i (L (l i), L (r i)) (by simp [mid])
  · exact hYt (i, false) (L (l i), X i) (by simp [outer])
  · exact hYt (i, true) (L (r i), X i) (by simp [outer])

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.embed_subdivision_vertices
