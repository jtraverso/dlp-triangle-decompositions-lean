module

public import PublishedLeePhysical
public import PublishedLeeLayer

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle DLP.Trades

def triangleCycle (K : Type) : Equiv.Perm (K × Fin 3) :=
  Equiv.prodCongr (Equiv.refl K) (finRotate 3)

theorem triangleCycle_ne {K : Type} (i : K × Fin 3) : i ≠ triangleCycle K i := by
  obtain ⟨k,j⟩ := i
  intro h
  have hj : j = finRotate 3 j := congrArg Prod.snd h
  fin_cases j
  · exact (by decide : (0 : Fin 3) ≠ finRotate 3 0) hj
  · exact (by decide : (1 : Fin 3) ≠ finRotate 3 1) hj
  · exact (by decide : (2 : Fin 3) ≠ finRotate 3 2) hj

theorem triangleCycle_edges_injective {K : Type} :
    Function.Injective (fun i : K × Fin 3 => s(i, triangleCycle K i)) := by
  rintro ⟨i,j⟩ ⟨k,t⟩ h
  change s((i,j), (i, finRotate 3 j)) = s((k,t), (k, finRotate 3 t)) at h
  fin_cases j <;> fin_cases t <;> simp [finRotate] at h ⊢ <;> tauto

variable {K V : Type} [Fintype K] [Fintype V]

def terminalEdges (f : K × Fin 3 ↪ V) : Finset (Sym2 V) :=
  univ.image fun i => s(f i, f (triangleCycle K i))

def terminalFace (f : K × Fin 3 ↪ V) (k : K) : Finset V := {f (k,0), f (k,1), f (k,2)}

omit [Fintype K] [Fintype V] in
theorem terminalFace_edges (f : K × Fin 3 ↪ V) (k : K) :
    triEdges (terminalFace f k) = {s(f (k,0), f (k,1)), s(f (k,0), f (k,2)), s(f (k,1), f (k,2))} := by
  apply triEdges_triple <;> apply f.injective.ne <;> simp

theorem terminalEdges_decompose (C : Complex V) (f : K × Fin 3 ↪ V)
    (h : ∀ k, terminalFace f k ∈ C.faces) :
    ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) (terminalEdges f) D := by
  let P (k : K) := triEdges (terminalFace f k)
  let D (k : K) : Finset (Finset V) := {terminalFace f k}
  have hpack (k : K) : IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) (P k) (D k) := by
    refine ⟨?_, ?_, by simp [D, P]⟩
    · intro T ht
      have he : T = terminalFace f k := mem_singleton.mp ht
      apply (DLP.TypedEncoding.isAllowed_iff C T).mpr
      rw [he]
      exact h k
    · intro T hT U hU hn
      have hT' : T = terminalFace f k := mem_singleton.mp hT
      have hU' : U = terminalFace f k := mem_singleton.mp hU
      exact (hn (hT'.trans hU'.symm)).elim
  have hdis : (↑(univ : Finset K) : Set K).PairwiseDisjoint P := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun e he hf => ?_
    simp only [P, terminalFace_edges, mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with h | h | h <;>
      simp only [Sym2.eq_iff, f.injective.eq_iff, Prod.mk.injEq] at h <;> aesop
  have hcover : univ.biUnion P = terminalEdges f := by
    ext e
    constructor
    · intro he
      obtain ⟨k, _, hk⟩ := mem_biUnion.mp he
      simp only [P, terminalFace_edges, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact mem_image.mpr ⟨(k,0), mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨(k,2), mem_univ _, Sym2.eq_swap⟩
      · exact mem_image.mpr ⟨(k,1), mem_univ _, rfl⟩
    · intro he
      obtain ⟨⟨k,j⟩, _, rfl⟩ := mem_image.mp he
      refine mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩
      change s(f (k,j), f (triangleCycle K (k,j))) ∈ triEdges (terminalFace f k)
      rw [terminalFace_edges]
      fin_cases j
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      · change s(f (k,2), f (k,0)) ∈ _
        rw [show s(f (k,2), f (k,0)) = s(f (k,0), f (k,2)) from Sym2.eq_swap]
        exact mem_insert_of_mem (mem_insert_self _ _)
  rw [← hcover]
  exact ⟨_, isDecomposition_biUnion univ P D (fun i _ => hpack i) hdis⟩

/-- Reserve disjoint allowed triangles outside the blocked set. -/
theorem embed_terminal_triangles (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    (blocked : Finset V) (hb : ((blocked.card + 3 * Fintype.card K : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ f : K × Fin 3 ↪ V, (∀ i, f i ∉ blocked) ∧
      ∃ D, IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) (terminalEdges f) D := by
  have hbound : ((blocked.card + Fintype.card (K × Bool) : ℕ) : ℝ) ≤ 4 * ε * C.order := by
    refine (show ((blocked.card + Fintype.card (K × Bool) : ℕ) : ℝ) ≤
      ((blocked.card + 3 * Fintype.card K : ℕ) : ℝ) from ?_).trans hb
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact_mod_cast (show blocked.card + Fintype.card K * 2 ≤ blocked.card + 3 * Fintype.card K by omega)
  obtain ⟨X, hX, _⟩ := embed_layer C hε (fun _ : K × Bool => []) (by simp) (by simp) blocked hbound
  let used := blocked ∪ univ.map X
  have hused : used.card ≤ blocked.card + Fintype.card K * 2 := by
    simpa [used] using card_union_le blocked (univ.map X)
  have hbudget : ((used.card + Fintype.card K : ℕ) : ℝ) ≤ 4 * ε * C.order := by
    refine (show ((used.card + Fintype.card K : ℕ) : ℝ) ≤
      ((blocked.card + 3 * Fintype.card K : ℕ) : ℝ) from ?_).trans hb
    exact_mod_cast (show used.card + Fintype.card K ≤ blocked.card + 3 * Fintype.card K by omega)
  let pairs (k : K) := [(X (k,false), X (k,true))]
  obtain ⟨Y, hY, htri⟩ := embed_layer C hε pairs (by intro k; simp [pairs]) (by
    intro k p hp
    rw [show p = (X (k,false), X (k,true)) from List.mem_singleton.mp hp]
    exact hlink _ _ (X.injective.ne (by simp))) used hbudget
  have hXY (p : K × Bool) (k : K) : X p ≠ Y k := fun h => hY k
    (mem_union_right _ (mem_map.mpr ⟨p, mem_univ _, h⟩))
  let f : K × Fin 3 → V := fun ⟨i, j⟩ =>
    match j.val with
    | 0 => X (i, false)
    | 1 => X (i, true)
    | _ => Y i
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,t⟩ h
    fin_cases j <;> fin_cases t <;> simp only [f] at h
    all_goals try (have hi := Y.injective h; subst k; rfl)
    all_goals try exact (hXY _ _ h).elim
    all_goals try exact (hXY _ _ h.symm).elim
    all_goals
      have hx := X.injective h
      first
      | (have hi : i = k := congrArg Prod.fst hx; subst k; rfl)
      | cases (congrArg Prod.snd hx)
  refine ⟨⟨f,hf⟩, ?_, terminalEdges_decompose C ⟨f,hf⟩ ?_⟩
  · rintro ⟨i,j⟩
    fin_cases j
    · exact hX _
    · exact hX _
    · exact fun h => hY i (mem_union_left _ h)
  · intro k
    exact htri k (X (k,false), X (k,true)) (by simp [pairs])

end DLP.Published.Lee

#print axioms DLP.Published.Lee.triangleCycle_edges_injective
#print axioms DLP.Published.Lee.embed_terminal_triangles
