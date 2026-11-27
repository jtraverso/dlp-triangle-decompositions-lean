module

public import PublishedLeeSubdivision

@[expose] public section

noncomputable section
namespace DLP.Published.Lee.Subdivision
open Finset Classical TypedTriangle

variable {V : Type} [Fintype V]

/-- Place the three successive subdivision vertices off a blocked set, keeping
both endpoints of the original edge fixed. -/
theorem embed_edge_subdivision (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    {a b : V} (hab : a ≠ b) (blocked : Finset V) (ha : a ∈ blocked) (hb : b ∈ blocked)
    (hbudget : ((blocked.card + 3 : ℕ) : ℝ) ≤ 4 * ε * C.order) :
    ∃ f : Fin 5 ↪ V, f 0 = a ∧ f 1 = b ∧ f 2 ∉ blocked ∧ f 3 ∉ blocked ∧ f 4 ∉ blocked ∧
      IsTransformer (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
        {s(f 0, f 2), s(f 1, f 2)} {s(a, b)}
        {s(f 0, f 3), s(f 2, f 3), s(f 1, f 4), s(f 2, f 4)} := by
  have hsmall : (blocked.card : ℝ) < 4 * ε * C.order := by
    exact (show (blocked.card : ℝ) < ((blocked.card + 3 : ℕ) : ℝ) by exact_mod_cast (by omega)).trans_le hbudget
  obtain ⟨x, hx, hbase⟩ := exists_common_links_list C hε [(a,b)] (by simp)
    (by rintro p hp; simp only [List.mem_singleton] at hp; subst p; exact hlink _ _ hab) blocked hsmall
  let root := Function.Embedding.embFinTwo hab
  have root0 : root 0 = a := Function.Embedding.embFinTwo_apply_zero hab
  have root1 : root 1 = b := Function.Embedding.embFinTwo_apply_one hab
  have hroot (i : Fin 2) : root i ∈ blocked := by
    by_cases hi : i = 0
    · rw [hi, root0]
      exact ha
    · rw [Fin.eq_one_of_ne_zero i hi, root1]
      exact hb
  have hxroot : x ∉ Set.range root := by
    rintro ⟨i, rfl⟩
    exact hx (hroot i)
  let ground := Fin.Embedding.snoc root hxroot
  let pairs (i : Fin 2) := [(root i, x)]
  have hground (i : Fin 3) : ground i ∈ insert x blocked := by
    induction i using Fin.lastCases with
    | last => rw [Fin.Embedding.snoc_last]; exact mem_insert_self _ _
    | cast i =>
      rw [Fin.Embedding.snoc_castSucc]
      exact mem_insert_of_mem (hroot i)
  have hbudget' : (((insert x blocked).card + Fintype.card (Fin 2) : ℕ) : ℝ) ≤ 4 * ε * C.order := by
    simpa only [card_insert_of_notMem hx, Fintype.card_fin, Nat.add_assoc] using hbudget
  obtain ⟨q, hq, ht⟩ := embed_layer C hε pairs (by intro i; simp [pairs]) (by
    intro i p hp
    simp only [pairs, List.mem_singleton] at hp
    subst p
    exact hlink _ _ (fun h => hxroot ⟨i, h⟩)) (insert x blocked) hbudget'
  have hd : Disjoint (Set.range ground) (Set.range q) := by
    refine Set.disjoint_left.mpr fun z hz hqz => ?_
    obtain ⟨i, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hqz
    exact hq j (hj.symm ▸ hground i)
  let f : Fin 5 ↪ V := Fin.Embedding.append hd
  have hleft (j : Fin 3) : f (Fin.castAdd 2 j) = ground j := Fin.append_left ground q j
  have hright (j : Fin 2) : f (Fin.natAdd 3 j) = q j := Fin.append_right ground q j
  have f0 : f 0 = a := by
    rw [show (0 : Fin 5) = Fin.castAdd 2 (0 : Fin 3) by rfl, hleft]
    change ground (0 : Fin 2).castSucc = a
    rw [Fin.Embedding.snoc_castSucc, Function.Embedding.embFinTwo_apply_zero]
  have f1 : f 1 = b := by
    rw [show (1 : Fin 5) = Fin.castAdd 2 (1 : Fin 3) by rfl, hleft]
    change ground (1 : Fin 2).castSucc = b
    rw [Fin.Embedding.snoc_castSucc, Function.Embedding.embFinTwo_apply_one]
  have f2 : f 2 = x := by
    rw [show (2 : Fin 5) = Fin.castAdd 2 (Fin.last 2) by rfl, hleft, Fin.Embedding.snoc_last]
  have f3 : f 3 = q 0 := hright 0
  have f4 : f 4 = q 1 := hright 1
  have hfirst : C.Tri a x (q 0) := by
    simpa only [root0] using ht 0 (root 0, x) (by simp [pairs])
  have hsecond : C.Tri b x (q 1) := by
    simpa only [root1] using ht 1 (root 1, x) (by simp [pairs])
  have h := edge_subdivision_transformer C f
    (by rw [f0, f1, f2]; exact hbase (a, b) (by simp))
    (by simpa [f0, f2, f3] using hfirst) (by simpa [f1, f2, f4] using hsecond)
  refine ⟨f, f0, f1, f2.symm ▸ hx, ?_, ?_, ?_⟩
  · rw [f3]
    exact fun he => hq 0 (mem_insert_of_mem he)
  · rw [f4]
    exact fun he => hq 1 (mem_insert_of_mem he)
  · simpa only [f0, f1] using h

end DLP.Published.Lee.Subdivision

#print axioms DLP.Published.Lee.Subdivision.embed_edge_subdivision
