module

public import Mathlib

@[expose] public section

/-! Counting the vertex degrees and the dual value in the join of the parts
of the boundary construction in DLP §4.3. -/

noncomputable section
namespace DLP.Published.Outer
open Finset Classical

variable {I : Type*} {V : I → Type*}

def joinParts (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Sigma V) where
  Adj x y := if h : y.1 = x.1 then (G x.1).Adj x.2 (h ▸ y.2) else True
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : j = i
    · subst j
      have hxy : (G i).Adj x y := by simpa using h
      simpa using hxy.symm
    · change if h' : i = j then (G j).Adj y (h' ▸ x) else True
      simp [Ne.symm hij]⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ h
    simp at h⟩

theorem join_adj_ne (G : ∀ i, SimpleGraph (V i)) {x y : Sigma V} (h : x.1 ≠ y.1) :
    (joinParts G).Adj x y := by
  change if h' : y.1 = x.1 then (G x.1).Adj x.2 (h' ▸ y.2) else True
  simp [h.symm]

@[simp] theorem join_adj_same (G : ∀ i, SimpleGraph (V i)) {i : I} {x y : V i} :
    (joinParts G).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y := by
  change (if h : i = i then (G i).Adj x (h ▸ y) else True) ↔ _
  simp

variable [Fintype I] [∀ i, Fintype (V i)]

/-- An ordered row sum with weights depending only on the labels. -/
theorem join_weighted_row (G : ∀ i, SimpleGraph (V i)) (w : I → I → ℝ)
    (i : I) (x : V i) :
    (∑ y : Sigma V, if (joinParts G).Adj ⟨i, x⟩ y then w i y.1 else 0) =
      ∑ j, if i = j then Fintype.card {y : V i // (G i).Adj x y} * w i i
        else Fintype.card (V j) * w i j := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have he : (∑ y : V i, if (joinParts G).Adj ⟨i, x⟩ ⟨i, y⟩ then w i i else 0) =
        ∑ y : V i, if (G i).Adj x y then w i i else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hadj : (G i).Adj x y
      · simp [hadj, join_adj_same]
      · simp [hadj, join_adj_same]
    rw [he, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (fun y : V i => (G i).Adj x y)).symm
  · rw [if_neg h]
    have he : (∑ y : V j, if (joinParts G).Adj ⟨i, x⟩ ⟨j, y⟩ then w i j else 0) =
        ∑ _y : V j, w i j := by
      apply sum_congr rfl
      intro y _
      rw [if_pos (join_adj_ne G h)]
    rw [he, sum_const, nsmul_eq_mul, card_univ]

/-- All neighbours outside the vertex's own part, plus its inner degree. -/
theorem join_degree (G : ∀ i, SimpleGraph (V i)) (i : I) (x : V i) :
    Fintype.card {y : Sigma V // (joinParts G).Adj ⟨i, x⟩ y} + Fintype.card (V i) =
      Fintype.card (Sigma V) + Fintype.card {y : V i // (G i).Adj x y} := by
  have h := join_weighted_row G (fun _ _ => 1) i x
  simp only [mul_one] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  have he : (↑(univ.filter fun y : Sigma V => (joinParts G).Adj ⟨i, x⟩ y).card : ℝ) =
      Fintype.card {y : Sigma V // (joinParts G).Adj ⟨i, x⟩ y} := by
    exact_mod_cast (Fintype.card_subtype (fun y : Sigma V => (joinParts G).Adj ⟨i, x⟩ y)).symm
  rw [he] at h
  have heval := sum_erase_add univ (fun j : I => if i = j then
    (Fintype.card {y : V i // (G i).Adj x y} : ℝ) else Fintype.card (V j)) (mem_univ i)
  have hsize := sum_erase_add univ (fun j : I => (Fintype.card (V j) : ℝ)) (mem_univ i)
  have hsum : (∑ j ∈ univ.erase i, if i = j then
      (Fintype.card {y : V i // (G i).Adj x y} : ℝ) else Fintype.card (V j)) =
        ∑ j ∈ univ.erase i, (Fintype.card (V j) : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    rw [if_neg hne]
  rw [if_pos rfl, hsum] at heval
  have hcard : (Fintype.card (Sigma V) : ℝ) = ∑ j : I, (Fintype.card (V j) : ℝ) := by
    exact_mod_cast Fintype.card_sigma
  have hz : (Fintype.card {y : Sigma V // (joinParts G).Adj ⟨i, x⟩ y} : ℝ) + Fintype.card (V i) =
      Fintype.card (Sigma V) + Fintype.card {y : V i // (G i).Adj x y} := by linarith
  exact_mod_cast hz

end DLP.Published.Outer

#print axioms DLP.Published.Outer.join_weighted_row
#print axioms DLP.Published.Outer.join_degree
