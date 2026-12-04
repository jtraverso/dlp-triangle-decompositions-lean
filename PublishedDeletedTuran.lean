module
public import PublishedDLP

@[expose] public section

/-! The Turán construction with one positive edge removed, DLP §4.1. -/

noncomputable section
namespace DLP.Published.DeletedTuran
open Finset Classical

abbrev Vertex (s t : ℕ) := Fin s × (Fin 3 × Fin t)

variable {s t : ℕ}

def weight (s t : ℕ) : Sym2 (Vertex s t) → ℝ := Sym2.lift
  ⟨fun u v => if u.2.1 = v.2.1 then 2 else -1, fun u v => by simp only [eq_comm (a := v.2.1)]⟩

def deleted (a b u v : Vertex s t) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def graph (a b : Vertex s t) : SimpleGraph (Vertex s t) where
  Adj u v := u.1 ≠ v.1 ∧ ¬ deleted a b u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [deleted, and_comm, or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def complex (a b : Vertex s t) : Complex (Vertex s t) where
  graph := graph a b
  faces := ((graph a b).cliqueFinset 3).filter fun T =>
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ u.2.1 = v.2.1
  face_valid := fun _ h => SimpleGraph.mem_cliqueFinset_iff.mp (mem_filter.mp h).1

private theorem tri_iff (a b u v w : Vertex s t) :
    (complex a b).Tri u v w ↔
      ((graph a b).Adj u v ∧ (graph a b).Adj u w ∧ (graph a b).Adj v w) ∧
      (u.2.1 = v.2.1 ∨ u.2.1 = w.2.1 ∨ v.2.1 = w.2.1) := by
  classical
  change {u,v,w} ∈ _ ↔ _
  rw [complex, mem_filter, SimpleGraph.mem_cliqueFinset_iff,
    SimpleGraph.is3Clique_triple_iff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, x, hx, y, hy, hxy, hc⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | contradiction | exact ⟨h, by aesop⟩
  · rintro ⟨h, hc | hc | hc⟩
    · exact ⟨h, u, Or.inl rfl, v, Or.inr (Or.inl rfl), h.1.ne, hc⟩
    · exact ⟨h, u, Or.inl rfl, w, Or.inr (Or.inr rfl), h.2.1.ne, hc⟩
    · exact ⟨h, v, Or.inr (Or.inl rfl), w, Or.inr (Or.inr rfl), h.2.2.ne, hc⟩

theorem covered (a b : Vertex s t) : (complex a b).Covered (weight s t) := by
  intro u v w h
  have hc := ((tri_iff a b u v w).mp h).2
  simp only [weight, Sym2.lift_mk]
  split_ifs <;> norm_num at * <;> aesop

set_option maxHeartbeats 800000 in
theorem edgeSum (a b : Vertex s t) (hp : a.1 ≠ b.1) (hc : a.2.1 = b.2.1) :
    (complex a b).edgeSum (weight s t) = -4 := by
  classical
  have hpRev := hp.symm
  have hab : a ≠ b := fun h => hp (congrArg Prod.fst h)
  let f (u v : Vertex s t) : ℝ := if u.1 ≠ v.1 then weight s t s(u,v) else 0
  have hterm (u v : Vertex s t) :
      (if (complex a b).graph.Adj u v then weight s t s(u,v) else 0) =
      f u v - (if u = a ∧ v = b then 2 else 0) - (if u = b ∧ v = a then 2 else 0) := by
    by_cases hforward : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := hforward
      simp [complex, graph, deleted, f, weight, hp, hc, hab]
    by_cases hreverse : u = b ∧ v = a
    · obtain ⟨rfl, rfl⟩ := hreverse
      simp [complex, graph, deleted, f, weight, hpRev, hc, hab]
    · have hn : ¬ deleted a b u v := fun h => h.elim hforward hreverse
      simp [complex, graph, f, hn, hforward, hreverse]
  have row (u : Vertex s t) : ∑ v, f u v = 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro j _
    by_cases hj : u.1 = j
    · simp [f, hj]
    · simp only [f, hj, ne_eq, not_false_eq_true, ite_true, weight, Sym2.lift_mk]
      rw [Fintype.sum_prod_type]
      generalize u.2.1 = c
      fin_cases c <;> simp [Fin.sum_univ_succ] <;> ring
  unfold Complex.edgeSum
  have spike (x y u : Vertex s t) :
      (∑ v : Vertex s t, if u = x ∧ v = y then (2 : ℝ) else 0) =
        if u = x then 2 else 0 := by
    by_cases h : u = x <;> simp [h]
  simp_rw [hterm, sum_sub_distrib, row, spike]
  norm_num


private def baseNeighbors (u : Vertex s t) : Finset (Vertex s t) :=
  (univ.erase u.1) ×ˢ univ

private theorem degree_bound (a b : Vertex s t) (hp : a.1 ≠ b.1) :
    (∀ u, s * (3*t) - 3*t - 1 ≤ ((complex a b).nbrs u).card) ∧
    ((complex a b).nbrs a).card = s * (3*t) - 3*t - 1 := by
  classical
  have cardBase (u : Vertex s t) :
      (baseNeighbors u).card = s * (3*t) - 3*t := by
    simp [baseNeighbors, Nat.sub_mul]
  have formula (u : Vertex s t) : (complex a b).nbrs u =
      if u = a then (baseNeighbors u).erase b
      else if u = b then (baseNeighbors u).erase a else baseNeighbors u := by
    ext v
    by_cases h : u = a
    · subst u
      simp [complex, graph, deleted, baseNeighbors, show a ≠ b from fun e => hp (congrArg Prod.fst e),
        and_comm, ne_comm]
    · by_cases h' : u = b
      · subst u
        simp [complex, graph, deleted, baseNeighbors, h, and_comm, ne_comm]
      · simp [complex, graph, deleted, baseNeighbors, h, h', ne_comm]
  have hb : b ∈ baseNeighbors a := by simpa [baseNeighbors] using hp.symm
  have ha : a ∈ baseNeighbors b := by simpa [baseNeighbors] using hp
  constructor
  · intro u
    rw [formula]
    split_ifs with hu hv
    · subst u
      rw [card_erase_of_mem hb, cardBase]
    · subst u
      rw [card_erase_of_mem ha, cardBase]
    · rw [cardBase]
      exact Nat.sub_le .. 
  · simp [formula, card_erase_of_mem hb, cardBase]

private theorem missing_formula (a b u v : Vertex s t)
    (hc : a.2.1 = b.2.1) (huv : (graph a b).Adj u v) :
    ((complex a b).missing u v).card = if u.2.1 = v.2.1 then 0 else (s-2)*t := by
  classical
  have hmem (w : Vertex s t) : w ∈ (complex a b).missing u v ↔
      (w.1 ≠ u.1 ∧ w.1 ≠ v.1) ∧
      (u.2.1 ≠ v.2.1 ∧ w.2.1 ≠ u.2.1 ∧ w.2.1 ≠ v.2.1) := by
    rw [Complex.missing, mem_sdiff, Complex.mem_common, Complex.mem_link, tri_iff]
    change ((graph a b).Adj u w ∧ (graph a b).Adj v w) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨huw, hvw⟩, hn⟩
      refine ⟨⟨huw.1.symm, hvw.1.symm⟩, ?_⟩
      exact ⟨fun h => hn ⟨⟨huv, huw, hvw⟩, Or.inl h⟩,
        fun h => hn ⟨⟨huv, huw, hvw⟩, Or.inr (Or.inl h.symm)⟩,
        fun h => hn ⟨⟨huv, huw, hvw⟩, Or.inr (Or.inr h.symm)⟩⟩
    · rintro ⟨⟨hwu, hwv⟩, huvC, hwuC, hwvC⟩
      have colorOfDeleted (x y : Vertex s t) (hd : deleted a b x y) :
          x.2.1 = y.2.1 := by
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact hc.symm
      refine ⟨⟨⟨hwu.symm, fun h => hwuC (colorOfDeleted u w h).symm⟩,
        ⟨hwv.symm, fun h => hwvC (colorOfDeleted v w h).symm⟩⟩, ?_⟩
      rintro ⟨_, h | h | h⟩
      · exact huvC h
      · exact hwuC h.symm
      · exact hwvC h.symm
  by_cases he : u.2.1 = v.2.1
  · simp only [he, ite_true]
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun w hw => (hmem w).mp hw |>.2.1 he
  · let c : Fin 3 := ⟨3 - u.2.1.val - v.2.1.val, by
      have := fun h => he (Fin.ext h)
      omega⟩
    have cc (i : Fin 3) : i = c ↔ i ≠ u.2.1 ∧ i ≠ v.2.1 := by
      simp only [Fin.ext_iff]
      dsimp [c]
      have := fun h => he (Fin.ext h)
      omega
    have hf : (complex a b).missing u v =
        ((univ.erase u.1).erase v.1) ×ˢ ({c} ×ˢ univ) := by
      ext w
      rw [hmem]
      simp only [mem_product, mem_erase, mem_univ, and_true, mem_singleton, cc]
      tauto
    rw [hf, if_neg he, card_product, card_product, card_singleton, one_mul,
      card_erase_of_mem (by simpa using huv.1.symm), card_erase_of_mem (mem_univ _)]
    simp [Nat.sub_sub]

/-- Exact extremal parameters and the ordered-pair dual sum for DLP §4.1. -/
theorem construction (hs : 3 ≤ s) (ht : 1 ≤ t) :
    ∃ C : Complex (Vertex s t), ∃ φ : Sym2 (Vertex s t) → ℝ,
      Fintype.card (Vertex s t) = s * (3*t) ∧
      (∀ u, s*(3*t)-3*t-1 ≤ (C.nbrs u).card) ∧
      (∃ u, (C.nbrs u).card = s*(3*t)-3*t-1) ∧
      (∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ (s-2)*t) ∧
      (∃ u v, C.graph.Adj u v ∧ (C.missing u v).card = (s-2)*t) ∧
      C.Covered φ ∧ C.edgeSum φ = -4 ∧ ¬ Fractional C := by
  let a : Vertex s t := (⟨0, by omega⟩, 0, ⟨0, by omega⟩)
  let b : Vertex s t := (⟨1, by omega⟩, 0, ⟨0, by omega⟩)
  let v : Vertex s t := (b.1, 1, b.2.2)
  have hp : a.1 ≠ b.1 := by
    intro h
    have he := congrArg Fin.val h
    simp [a, b] at he
  have hc : a.2.1 = b.2.1 := rfl
  have hv : (graph a b).Adj a v := by
    refine ⟨hp, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · have hh := congrArg (fun z : Vertex s t => z.2.1) h
      exact (by decide : (1 : Fin 3) ≠ 0) hh
    · exact hp (congrArg Prod.fst h)
  have hd := degree_bound a b hp
  have hw := edgeSum a b hp hc
  refine ⟨complex a b, weight s t, by simp, hd.1, ⟨a, hd.2⟩, ?_, ?_, covered a b, hw, ?_⟩
  · intro x y hxy
    rw [missing_formula a b x y hc hxy]
    split_ifs <;> omega
  · refine ⟨a, v, hv, ?_⟩
    rw [missing_formula a b a v hc hv, if_neg (by decide : (0 : Fin 3) ≠ 1)]
  · exact (farkas_iff _).mpr ⟨weight s t, covered a b, by rw [hw]; norm_num⟩

#print axioms DLP.Published.DeletedTuran.construction


/-- The normalized DLP parameters lie just above the boundary line. -/
theorem density_line {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    3 * (((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ))) +
        2 * (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s)) =
      1 + 2 / (3 * (t : ℝ) * s) := by
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have ht' : (t : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : 2 ≤ s)]
  push_cast
  field_simp
  <;> ring

#print axioms DLP.Published.DeletedTuran.density_line


open Filter
open scoped Topology

/-- For fixed positive part-subdivision size, the normalized parameters
of the deleted-edge construction converge to (0, 1/3). -/
theorem fixed_t_limit {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun s : ℕ =>
      (1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s),
       ((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ)))) atTop (𝓝 (0, (1 : ℝ)/3)) := by
  have hinv : Tendsto (fun s : ℕ => 1 / (s : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : (t : ℝ) ≠ 0 := by positivity
  have h₁ : Tendsto (fun s : ℕ => 1 / (s : ℝ) + 1 / (3 * (t : ℝ) * s)) atTop (𝓝 0) := by
    have hh := hinv.add (hinv.const_mul (1 / (3 * (t : ℝ))))
    simpa only [mul_one_div, div_div, mul_zero, add_zero] using hh
  have h₂ : Tendsto (fun s : ℕ => ((s - 2 : ℕ) : ℝ) / (3 * (s : ℝ))) atTop
      (𝓝 ((1 : ℝ) / 3)) := by
    have hh : Tendsto (fun s : ℕ => (1 : ℝ)/3 - (2/3) * (1 / (s : ℝ)))
        atTop (𝓝 ((1 : ℝ)/3)) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul ((2 : ℝ)/3))
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with s hs
    have hs' : (s : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hs]
    push_cast
    field_simp
    <;> ring
  exact h₁.prodMk_nhds h₂

#print axioms DLP.Published.DeletedTuran.fixed_t_limit

