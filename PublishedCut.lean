module

public import PublishedThreshold
public import PublishedOuterJoin

@[expose] public section

/-! The classical fractional Nash–Williams cut obstruction used in DLP §4. -/

noncomputable section
namespace DLP.Published.Cut
open Finset Classical

abbrev Vertex (m : ℕ) := (_ : Fin 2) × (Fin 2 × Fin m)

def inner (m : ℕ) : SimpleGraph (Fin 2 × Fin m) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def graph (m : ℕ) : SimpleGraph (Vertex m) := Outer.joinParts (fun _ => inner m)

def complex (m : ℕ) : Complex (Vertex m) where
  graph := graph m
  faces := (graph m).cliqueFinset 3
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp h

def colorWeight (i j : Fin 2) : ℝ := if i = j then 2 else -1

def weight (m : ℕ) : Sym2 (Vertex m) → ℝ := Sym2.lift
  ⟨fun x y => colorWeight x.1 y.1, fun x y => by simp [colorWeight, eq_comm]⟩

private theorem inner_card (m : ℕ) (x : Fin 2 × Fin m) :
    Fintype.card {y // (inner m).Adj x y} = m-1 := by
  let e : {y // (inner m).Adj x y} ≃ {z : Fin m // z ≠ x.2} :=
    { toFun := fun y => ⟨y.val.2, y.property.2.symm⟩
      invFun := fun z => ⟨(x.1, z.val), rfl, z.property.symm⟩
      left_inv := fun y => Subtype.ext (Prod.ext y.property.1 rfl)
      right_inv := fun _ => rfl }
  refine (Fintype.card_congr e).trans ?_
  rw [Fintype.card_subtype]
  rw [show univ.filter (fun z : Fin m => z ≠ x.2) = univ.erase x.2 by ext z; simp,
    card_erase_of_mem (mem_univ x.2), card_univ, Fintype.card_fin]

private theorem card_vertices (m : ℕ) : Fintype.card (Vertex m) = 4*m := by
  rw [Fintype.card_sigma]
  simp [Fintype.card_prod, Fintype.card_fin]
  omega

private theorem covered (m : ℕ) : (complex m).Covered (weight m) := by
  have h (i j k : Fin 2) : 0 ≤ colorWeight i j + colorWeight i k + colorWeight j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [colorWeight]
  intro x y z _
  simpa only [weight, Sym2.lift_mk] using h x.1 y.1 z.1

private theorem negative (m : ℕ) (hm : 0 < m) : (complex m).edgeSum (weight m) < 0 := by
  have hw : (complex m).edgeSum (weight m) =
      ∑ x : Vertex m, ∑ y : Vertex m, if (graph m).Adj x y then colorWeight x.1 y.1 else 0 := by
    unfold Complex.edgeSum
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : (graph m).Adj x y
    · have h' : (complex m).graph.Adj x y := h
      simp [h, h', weight, Sym2.lift_mk]
    · have h' : ¬ (complex m).graph.Adj x y := h
      simp [h, h']
  have hrow (x : Vertex m) :
      (∑ y : Vertex m, if (graph m).Adj x y then colorWeight x.1 y.1 else 0) = -2 := by
    rcases x with ⟨i, x⟩
    change (∑ y : Vertex m, if (Outer.joinParts (fun _ => inner m)).Adj ⟨i, x⟩ y then
      colorWeight i y.1 else 0) = _
    rw [Outer.join_weighted_row, inner_card]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
    fin_cases i <;> norm_num [Fin.sum_univ_two, colorWeight] <;> ring
  rw [hw]
  simp only [hrow, sum_const, nsmul_eq_mul, card_univ, card_vertices, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)

private theorem dense {d₁ d₂ : ℝ} (m : ℕ) (hm : 0 < m) (hd₂ : 0 ≤ d₂)
    (hs : 1 ≤ (4*d₁-1) * m) : (complex m).Dense d₁ d₂ := by
  constructor
  · rintro ⟨i, x⟩
    have hd := Outer.join_degree (fun _ : Fin 2 => inner m) i x
    have hval : ((complex m).nbrs (⟨i, x⟩ : Vertex m)).card =
        Fintype.card {y : Vertex m // (graph m).Adj ⟨i, x⟩ y} := by
      rw [Fintype.card_subtype]
      unfold Complex.nbrs
      rfl
    change Fintype.card {y : Vertex m // (graph m).Adj ⟨i, x⟩ y} + _ = _ at hd
    rw [← hval, card_vertices, inner_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hd
    have hdeg : ((complex m).nbrs (⟨i, x⟩ : Vertex m)).card + 1 = 3*m := by omega
    have hdeg' : (complex m).degree ⟨i, x⟩ + 1 = 3*(m : ℝ) := by
      unfold Complex.degree
      exact_mod_cast hdeg
    have horder : (complex m).order = 4*(m : ℝ) := by
      unfold Complex.order
      exact_mod_cast card_vertices m
    rw [horder]
    linarith
  · intro x y hxy
    have hmissing : (complex m).missing x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hc, hl⟩ := mem_sdiff.mp hz
      obtain ⟨hxz, hyz⟩ := (complex m).mem_common.mp hc
      apply hl
      apply (complex m).mem_link.mpr
      change {x, y, z} ∈ (graph m).cliqueFinset 3
      exact SimpleGraph.mem_cliqueFinset_iff.mpr (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    rw [hmissing, card_empty, Nat.cast_zero]
    exact mul_nonneg hd₂ (complex m).order_nonneg

theorem outside_degree_bound {d₁ d₂ : ℝ} (h : 1/4 < d₁) : ¬ InDomain d₁ d₂ := by
  rintro ⟨_, hd₂, N, hN⟩
  have hpos : 0 < 4*d₁-1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (max 1 (1 / (4*d₁-1))))
  have hNm : N ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have hm' : (max 1 (1 / (4*d₁-1)) : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm₁ : 0 < m := by
    have hlt : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm'
    exact_mod_cast ((show (0 : ℝ) ≤ 1 by norm_num).trans_lt hlt)
  have hs : 1 ≤ (4*d₁-1) * (m : ℝ) := by
    have hlt := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hm')
    nlinarith
  have hNm' : N ≤ Fintype.card (Vertex m) := by rw [card_vertices]; omega
  exact (farkas_iff (complex m)).mpr ⟨weight m, covered m, negative m hm₁⟩
    (hN (complex m) hNm' (dense m hm₁ hd₂.1 hs))

end DLP.Published.Cut

#print axioms DLP.Published.Cut.outside_degree_bound
