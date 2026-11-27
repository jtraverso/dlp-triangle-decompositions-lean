module

public import PublishedThreshold
public import PublishedOuterJoin
public import PublishedOuterParameters
public import PublishedRegularGraph

@[expose] public section

/-! The mixed boundary obstruction of DLP §4.3. Label 5 contains the
universal vertices left over after rounding the original five parts. -/

noncomputable section
namespace DLP.Published.Outer
open Finset Classical

def size (u v k : ℕ) (i : Fin 6) : ℕ := if i.val < 3 then u else if i.val < 5 then v else k

def internalDegree (r k : ℕ) (i : Fin 6) : ℕ :=
  if i.val < 3 then r else if i.val < 5 then 0 else k-1

abbrev Vertex (u v k : ℕ) := (i : Fin 6) × Fin (size u v k i)

def labelWeight (i j : Fin 6) : ℝ :=
  if 5 ≤ i.val ∨ 5 ≤ j.val then 4
  else if (i.val < 3 ↔ j.val < 3) then (if i = j ∧ i.val < 3 then 4 else -2) else 1

theorem labelWeight_comm (i j : Fin 6) : labelWeight i j = labelWeight j i := by
  fin_cases i <;> fin_cases j <;> rfl

def weight (u v k : ℕ) : Sym2 (Vertex u v k) → ℝ := Sym2.lift
  ⟨fun x y => labelWeight x.1 y.1, fun x y => labelWeight_comm x.1 y.1⟩

def complex {u v k : ℕ} (G : ∀ i, SimpleGraph (Fin (size u v k i))) : Complex (Vertex u v k) where
  graph := joinParts G
  faces := ((joinParts G).cliqueFinset 3).filter fun T =>
    (∃ x ∈ T, 3 ≤ x.1.val) ∨ (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x.1 = y.1)
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

theorem card_vertices (u v k : ℕ) : Fintype.card (Vertex u v k) = 3*u + 2*v + k := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  simp [size, Fin.sum_univ_succ]
  omega

private theorem fiber_card (u v k : ℕ) (i : Fin 6) :
    (univ.filter fun x : Vertex u v k => x.1 = i).card = size u v k i := by
  rw [card_filter, Fintype.sum_sigma]
  have h (j : Fin 6) : (∑ _ : Fin (size u v k j), if j = i then (1 : ℕ) else 0) =
      if j = i then size u v k j else 0 := by split_ifs <;> simp
  simp_rw [h]
  simp

private theorem internal_graphs (u v r k : ℕ) (hr : r < u) (heven : Even r) :
    ∃ G : ∀ i, SimpleGraph (Fin (size u v k i)),
      (∀ i, 3 ≤ i.val → i.val < 5 → G i = ⊥) ∧
      ∀ i x, Fintype.card {y // (G i).Adj x y} = internalDegree r k i := by
  obtain ⟨j, hj⟩ := heven
  obtain ⟨R, hR⟩ := exists_even_regular_fin u j (by omega)
  have hR' (x : Fin u) : Fintype.card {y // R.Adj x y} = r := by
    have h := hR x
    rw [Nat.card_eq_fintype_card] at h
    omega
  have h (i : Fin 6) : ∃ H : SimpleGraph (Fin (size u v k i)),
      (3 ≤ i.val → i.val < 5 → H = ⊥) ∧
      ∀ x, Fintype.card {y // H.Adj x y} = internalDegree r k i := by
    by_cases hi : i.val < 3
    · have hs : size u v k i = u := by simp [size, hi]
      let e := finCongr hs
      let H := R.comap e
      refine ⟨H, fun hl _ => (Nat.not_le_of_lt hi hl).elim, ?_⟩
      intro x
      let E : {y // H.Adj x y} ≃ {y // R.Adj (e x) y} :=
        { toFun := fun y => ⟨e y.val, y.property⟩
          invFun := fun y => ⟨e.symm y.val, by change R.Adj (e x) (e (e.symm y.val)); simpa using y.property⟩
          left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
      calc
        Fintype.card {y // H.Adj x y} = Fintype.card {y // R.Adj (e x) y} := Fintype.card_congr E
        _ = r := hR' _
        _ = internalDegree r k i := by simp [internalDegree, hi]
    · by_cases hj : i.val < 5
      · refine ⟨⊥, fun _ _ => rfl, ?_⟩
        intro x
        rw [Fintype.card_subtype]
        simp [internalDegree, hi, hj]
      · refine ⟨⊤, fun _ h => (hj h).elim, ?_⟩
        intro x
        rw [Fintype.card_subtype, show univ.filter (fun y : Fin (size u v k i) => (⊤ : SimpleGraph _).Adj x y) =
          univ.erase x by ext y; simp [ne_comm], card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
        simp [size, internalDegree, hi, hj]
  choose G hbot hdeg using h
  exact ⟨G, hbot, hdeg⟩

private theorem tri_iff {u v k : ℕ} {G : ∀ i, SimpleGraph (Fin (size u v k i))}
    {x y z : Vertex u v k} : (complex G).Tri x y z ↔
    ((joinParts G).Adj x y ∧ (joinParts G).Adj x z ∧ (joinParts G).Adj y z) ∧
      ((3 ≤ x.1.val ∨ 3 ≤ y.1.val ∨ 3 ≤ z.1.val) ∨
        (x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1)) := by
  change {x, y, z} ∈ ((joinParts G).cliqueFinset 3).filter
    (fun T => (∃ a ∈ T, 3 ≤ a.1.val) ∨ (∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ a.1 = b.1)) ↔ _
  rw [mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨hadj, ⟨a, ha, hv⟩ | ⟨a, ha, b, hb, hn, he⟩⟩
    · rcases ha with rfl | rfl | rfl <;> tauto
    · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> grind
  · rintro ⟨ha, (hx | hy | hz) | (hxy | hxz | hyz)⟩
    · exact ⟨ha, Or.inl ⟨x, Or.inl rfl, hx⟩⟩
    · exact ⟨ha, Or.inl ⟨y, Or.inr (Or.inl rfl), hy⟩⟩
    · exact ⟨ha, Or.inl ⟨z, Or.inr (Or.inr rfl), hz⟩⟩
    · exact ⟨ha, Or.inr ⟨x, Or.inl rfl, y, Or.inr (Or.inl rfl), ha.1.ne, hxy⟩⟩
    · exact ⟨ha, Or.inr ⟨x, Or.inl rfl, z, Or.inr (Or.inr rfl), ha.2.1.ne, hxz⟩⟩
    · exact ⟨ha, Or.inr ⟨y, Or.inr (Or.inl rfl), z, Or.inr (Or.inr rfl), ha.2.2.ne, hyz⟩⟩

private theorem labelWeight_triangle (i j l : Fin 6)
    (hij : ¬ (i = j ∧ 3 ≤ i.val ∧ i.val < 5))
    (hil : ¬ (i = l ∧ 3 ≤ i.val ∧ i.val < 5))
    (hjl : ¬ (j = l ∧ 3 ≤ j.val ∧ j.val < 5))
    (h : (3 ≤ i.val ∨ 3 ≤ j.val ∨ 3 ≤ l.val) ∨ (i = j ∨ i = l ∨ j = l)) :
    0 ≤ labelWeight i j + labelWeight i l + labelWeight j l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [labelWeight] at *

theorem covered {u v k : ℕ} (G : ∀ i, SimpleGraph (Fin (size u v k i)))
    (hbot : ∀ i, 3 ≤ i.val → i.val < 5 → G i = ⊥) : (complex G).Covered (weight u v k) := by
  have hbad (x y : Vertex u v k) (hxy : (joinParts G).Adj x y) :
      ¬ (x.1 = y.1 ∧ 3 ≤ x.1.val ∧ x.1.val < 5) := by
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    rintro ⟨h, hi, hi'⟩
    change i = j at h
    subst j
    have hxy' := (join_adj_same G).mp hxy
    rw [hbot i hi hi'] at hxy'
    exact hxy'
  intro x y z ht
  obtain ⟨⟨hxy, hxz, hyz⟩, h⟩ := tri_iff.mp ht
  simpa only [weight, Sym2.lift_mk] using
    labelWeight_triangle x.1 y.1 z.1 (hbad x y hxy) (hbad x z hxz) (hbad y z hyz) h

theorem missing_small {u v k : ℕ} (G : ∀ i, SimpleGraph (Fin (size u v k i)))
    (x y : Vertex u v k) (hxy : (joinParts G).Adj x y) : ((complex G).missing x y).card ≤ u := by
  by_cases h : x.1.val < 3 ∧ y.1.val < 3 ∧ x.1 ≠ y.1
  · let i : Fin 6 := ⟨3 - x.1.val - y.1.val, by omega⟩
    have hne : x.1.val ≠ y.1.val := fun he => h.2.2 (Fin.ext he)
    have hi : i.val < 3 := by dsimp [i]; omega
    have hsub : (complex G).missing x y ⊆ univ.filter (fun z : Vertex u v k => z.1 = i) := by
      intro z hz
      obtain ⟨hc, hl⟩ := mem_sdiff.mp hz
      obtain ⟨hxz, hyz⟩ := (complex G).mem_common.mp hc
      have hno : ¬ ((3 ≤ x.1.val ∨ 3 ≤ y.1.val ∨ 3 ≤ z.1.val) ∨
          (x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1)) := fun hb =>
        hl ((complex G).mem_link.mpr (tri_iff.mpr ⟨⟨hxy, hxz, hyz⟩, hb⟩))
      have hzU : z.1.val < 3 := by omega
      have hxz' : x.1.val ≠ z.1.val := fun he => hno (Or.inr (Or.inr (Or.inl (Fin.ext he))))
      have hyz' : y.1.val ≠ z.1.val := fun he => hno (Or.inr (Or.inr (Or.inr (Fin.ext he))))
      exact mem_filter.mpr ⟨mem_univ _, Fin.ext (by dsimp [i]; omega)⟩
    have hcard := card_le_card hsub
    rw [fiber_card, size, if_pos hi] at hcard
    exact hcard
  · suffices hz : (complex G).missing x y = ∅ by simp [hz]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hc, hl⟩ := mem_sdiff.mp hz
    obtain ⟨hxz, hyz⟩ := (complex G).mem_common.mp hc
    apply hl
    apply (complex G).mem_link.mpr
    refine tri_iff.mpr ⟨⟨hxy, hxz, hyz⟩, ?_⟩
    by_cases he : x.1 = y.1
    · exact Or.inr (Or.inl he)
    · have hv : 3 ≤ x.1.val ∨ 3 ≤ y.1.val := by omega
      exact Or.inl (hv.imp_right Or.inl)

theorem edgeSum_eq_value {u v r k : ℕ} (G : ∀ i, SimpleGraph (Fin (size u v k i)))
    (hdeg : ∀ i x, Fintype.card {y // (G i).Adj x y} = internalDegree r k i) :
    (complex G).edgeSum (weight u v k) = edgeValue u v r k := by
  have hw : (complex G).edgeSum (weight u v k) =
      ∑ x : Vertex u v k, ∑ y : Vertex u v k,
        if (joinParts G).Adj x y then labelWeight x.1 y.1 else 0 := by
    unfold Complex.edgeSum
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : (joinParts G).Adj x y
    · have h' : (complex G).graph.Adj x y := h
      simp [h, h', weight, Sym2.lift_mk]
    · have h' : ¬ (complex G).graph.Adj x y := h
      simp [h, h']
  rw [hw, Fintype.sum_sigma]
  simp_rw [join_weighted_row, hdeg, Fintype.card_fin]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  norm_num [size, internalDegree, labelWeight, Fin.sum_univ_succ, edgeValue]
  have hk : (k : ℝ) * ((k-1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ)-1) := by
    by_cases h : k = 0
    · simp [h]
    · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  nlinarith only [hk]

theorem dense_of_parts {u v r k n : ℕ} (G : ∀ i, SimpleGraph (Fin (size u v k i)))
    (hdeg : ∀ i x, Fintype.card {y // (G i).Adj x y} = internalDegree r k i)
    {d₁ d₂ : ℝ} (horder : 3*u + 2*v+k = n) (hv₂ : 2 ≤ v) (hr : u-v ≤ r)
    (h₁ : (v : ℝ) ≤ d₁*n) (h₂ : (u : ℝ) ≤ d₂*n) : (complex G).Dense d₁ d₂ := by
  have horder' : (complex G).order = n := by
    unfold Complex.order
    rw [card_vertices, horder]
  constructor
  · rintro ⟨i, x⟩
    have hd := join_degree G i x
    have hval : ((complex G).nbrs (⟨i, x⟩ : Vertex u v k)).card =
        Fintype.card {y : Vertex u v k // (joinParts G).Adj ⟨i, x⟩ y} := by
      rw [Fintype.card_subtype]
      unfold Complex.nbrs
      rfl
    rw [← hval, Fintype.card_fin, card_vertices, horder, hdeg] at hd
    have hsize : size u v k i ≤ v + internalDegree r k i := by
      unfold size internalDegree
      split_ifs <;> omega
    have hn : n ≤ ((complex G).nbrs (⟨i, x⟩ : Vertex u v k)).card + v := by omega
    have hn' : (n : ℝ) ≤ (complex G).degree ⟨i, x⟩ + (v : ℝ) := by
      unfold Complex.degree
      exact_mod_cast hn
    rw [horder']
    linarith
  · intro x y hxy
    rw [horder']
    exact (show (((complex G).missing x y).card : ℝ) ≤ (u : ℝ) by exact_mod_cast missing_small G x y hxy).trans h₂

/-- Nonexistence on the full real boundary `2 d₁ + 3 d₂ = 1`, for positive `d₁`. -/
theorem outside_mixed_boundary {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₄ : d₁ ≤ 1/4)
    (hline : 2*d₁ + 3*d₂ = 1) : ¬ InDomain d₁ d₂ := by
  rintro ⟨_, _, N, hN⟩
  obtain ⟨n, u, v, r, k, hn, horder, _, hv₂, _, h₂, h₁', hr, hru, heven, hneg⟩ :=
    rounded_parts h₁ h₄ hline N
  obtain ⟨G, hbot, hdeg⟩ := internal_graphs u v r k hru heven
  have hN' : N ≤ Fintype.card (Vertex u v k) := by rw [card_vertices, horder]; exact hn
  have hd := dense_of_parts G hdeg horder hv₂ hr h₁' h₂
  have hw : (complex G).edgeSum (weight u v k) < 0 := by
    rw [edgeSum_eq_value G hdeg]
    exact hneg
  exact (farkas_iff (complex G)).mpr ⟨weight u v k, covered G hbot, hw⟩ (hN (complex G) hN' hd)

theorem outside_mixed_halfplane {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₄ : d₁ ≤ 1/4)
    (hline : 1 ≤ 2*d₁ + 3*d₂) : ¬ InDomain d₁ d₂ := by
  intro hd
  let d₂' := (1 - 2*d₁)/3
  apply outside_mixed_boundary h₁ h₄ (d₂ := d₂') (by dsimp [d₂']; linarith)
  obtain ⟨hd₁, _, N, hN⟩ := hd
  have hle : d₂' ≤ d₂ := by dsimp [d₂']; linarith
  refine ⟨hd₁, ⟨by dsimp [d₂']; linarith, by dsimp [d₂']; linarith⟩, N, ?_⟩
  intro V _ _ C hn hC
  exact hN C hn ⟨hC.degree, fun x y hxy =>
    (hC.missing x y hxy).trans (mul_le_mul_of_nonneg_right hle C.order_nonneg)⟩

end DLP.Published.Outer

#print axioms DLP.Published.Outer.edgeSum_eq_value
#print axioms DLP.Published.Outer.dense_of_parts
#print axioms DLP.Published.Outer.outside_mixed_boundary
#print axioms DLP.Published.Outer.outside_mixed_halfplane
