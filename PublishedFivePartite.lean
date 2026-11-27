module

public import PublishedThreshold

@[expose] public section

/-! The five-partite obstruction in Proposition 4.1 of DLP v1. -/

noncomputable section
namespace DLP.Published.FivePartite
open Finset Classical

def partSize (m : ℕ) (i : Fin 5) : ℕ := if i.val < 3 then 2 * m else 3 * m

abbrev Vertex (m : ℕ) := (i : Fin 5) × Fin (partSize m i)

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def complex (m : ℕ) : Complex (Vertex m) where
  graph := graph m
  faces := ((graph m).cliqueFinset 3).filter fun T => ∃ u ∈ T, 3 ≤ u.1.val
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

def colorWeight (i j : Fin 5) : ℝ := if (i.val < 3 ↔ j.val < 3) then -2 else 1

def weight (m : ℕ) : Sym2 (Vertex m) → ℝ := Sym2.lift
  ⟨fun u v => colorWeight u.1 v.1, fun u v => by simp [colorWeight, iff_comm]⟩

private theorem card_vertices (m : ℕ) : Fintype.card (Vertex m) = 12 * m := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  simp [partSize, Fin.sum_univ_succ]
  omega

private theorem fiber_card (m : ℕ) (i : Fin 5) :
    (univ.filter fun u : Vertex m => u.1 = i).card = partSize m i := by
  rw [card_filter, Fintype.sum_sigma]
  have h (j : Fin 5) : (∑ _ : Fin (partSize m j), if j = i then (1 : ℕ) else 0) =
      if j = i then partSize m j else 0 := by
    split_ifs <;> simp
  simp_rw [h]
  simp

private theorem tri_iff {m : ℕ} {u v w : Vertex m} : (complex m).Tri u v w ↔
    (u.1 ≠ v.1 ∧ u.1 ≠ w.1 ∧ v.1 ≠ w.1) ∧
      (3 ≤ u.1.val ∨ 3 ≤ v.1.val ∨ 3 ≤ w.1.val) := by
  change {u, v, w} ∈ ((graph m).cliqueFinset 3).filter (fun T => ∃ a ∈ T, 3 ≤ a.1.val) ↔ _
  rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  simp only [graph, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hadj, a, (rfl | rfl | rfl), ha⟩
    · exact ⟨hadj, Or.inl ha⟩
    · exact ⟨hadj, Or.inr (Or.inl ha)⟩
    · exact ⟨hadj, Or.inr (Or.inr ha)⟩
  · rintro ⟨hadj, hu | hv | hw⟩
    · exact ⟨hadj, u, Or.inl rfl, hu⟩
    · exact ⟨hadj, v, Or.inr (Or.inl rfl), hv⟩
    · exact ⟨hadj, w, Or.inr (Or.inr rfl), hw⟩

private theorem colorWeight_triangle (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : 3 ≤ i.val ∨ 3 ≤ j.val ∨ 3 ≤ k.val) :
    0 ≤ colorWeight i j + colorWeight i k + colorWeight j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [colorWeight] at *

theorem covered (m : ℕ) : (complex m).Covered (weight m) := by
  intro u v w ht
  obtain ⟨⟨huv, huw, hvw⟩, h⟩ := tri_iff.mp ht
  simpa only [weight, Sym2.lift_mk] using colorWeight_triangle u.1 v.1 w.1 huv huw hvw h

theorem negative (m : ℕ) (hm : 0 < m) : (complex m).edgeSum (weight m) < 0 := by
  have hrewrite : (complex m).edgeSum (weight m) =
      ∑ u : Vertex m, ∑ v : Vertex m, if u.1 ≠ v.1 then colorWeight u.1 v.1 else 0 := by
    unfold Complex.edgeSum
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : u.1 ≠ v.1
    · have ha : (complex m).graph.Adj u v := h
      simp [ha, h, weight, Sym2.lift_mk]
    · have ha : ¬ (complex m).graph.Adj u v := h
      simp [ha, h]
  have hsum : (complex m).edgeSum (weight m) = -12 * (m : ℝ)^2 := by
    rw [hrewrite]
    simp_rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    norm_num [colorWeight, partSize, Fin.sum_univ_succ]
    push_cast
    ring
  rw [hsum]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hm')

private theorem missing_small (m : ℕ) (u v : Vertex m) (huv : (graph m).Adj u v) :
    ((complex m).missing u v).card ≤ 2 * m := by
  by_cases hU : u.1.val < 3 ∧ v.1.val < 3
  · let i : Fin 5 := ⟨3 - u.1.val - v.1.val, by omega⟩
    have hne : u.1.val ≠ v.1.val := fun h => huv (Fin.ext h)
    have hi : i.val < 3 := by dsimp [i]; omega
    have hsub : (complex m).missing u v ⊆ univ.filter (fun w : Vertex m => w.1 = i) := by
      intro w hw
      obtain ⟨hc, hl⟩ := mem_sdiff.mp hw
      obtain ⟨huw, hvw⟩ := (complex m).mem_common.mp hc
      change u.1 ≠ w.1 at huw
      change v.1 ≠ w.1 at hvw
      have hwU : w.1.val < 3 := by
        by_contra! h
        exact hl ((complex m).mem_link.mpr (tri_iff.mpr ⟨⟨huv, huw, hvw⟩, Or.inr (Or.inr h)⟩))
      have huw' : u.1.val ≠ w.1.val := fun h => huw (Fin.ext h)
      have hvw' : v.1.val ≠ w.1.val := fun h => hvw (Fin.ext h)
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      dsimp [i]
      omega
    rw [← show partSize m i = 2*m by simp [partSize, hi], ← fiber_card m i]
    exact card_le_card hsub
  · suffices h : (complex m).missing u v = ∅ by simp [h]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hc, hl⟩ := mem_sdiff.mp hw
    obtain ⟨huw, hvw⟩ := (complex m).mem_common.mp hc
    have hV : 3 ≤ u.1.val ∨ 3 ≤ v.1.val := by omega
    exact hl ((complex m).mem_link.mpr (tri_iff.mpr ⟨⟨huv, huw, hvw⟩, hV.imp_right Or.inl⟩))

theorem dense (m : ℕ) : (complex m).Dense (1 / 4) (1 / 6) := by
  have horder : (complex m).order = 12 * (m : ℝ) := by
    unfold Complex.order
    exact_mod_cast card_vertices m
  constructor
  · intro u
    have he : (complex m).nbrs u = univ \ (univ.filter fun w : Vertex m => w.1 = u.1) := by
      ext w
      simp [complex, graph, ne_comm]
    have hcnt := card_sdiff_add_card_eq_card (subset_univ (univ.filter fun w : Vertex m => w.1 = u.1))
    rw [← he, fiber_card, card_univ, card_vertices] at hcnt
    have hdeg : ((complex m).nbrs u).card ≥ 9 * m := by
      have hsize : partSize m u.1 ≤ 3 * m := by unfold partSize; split_ifs <;> omega
      omega
    have hdeg' : (9 : ℝ) * m ≤ (complex m).degree u := by
      unfold Complex.degree
      exact_mod_cast hdeg
    linarith
  · intro u v huv
    have h := missing_small m u v huv
    have h' : (((complex m).missing u v).card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
    linarith

theorem proposition_4_1 : ¬ InDomain (1 / 4) (1 / 6) := by
  rintro ⟨_, _, N, hN⟩
  let m := N + 1
  have hm : 0 < m := by omega
  have hn : N ≤ Fintype.card (Vertex m) := by rw [card_vertices]; omega
  exact (farkas_iff (complex m)).mpr ⟨weight m, covered m, negative m hm⟩ (hN (complex m) hn (dense m))

end DLP.Published.FivePartite

#print axioms DLP.Published.FivePartite.proposition_4_1
