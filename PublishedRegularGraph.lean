module

public import Mathlib

@[expose] public section

/-! The simple regular graphs needed inside the three rounded parts in DLP §4.3. -/

noncomputable section
namespace DLP.Published.Outer
open Finset Classical

/-- A circulant of any even degree smaller than its order. -/
theorem exists_even_regular_fin (n k : ℕ) (hk : 2*k < n) :
    ∃ G : SimpleGraph (Fin n), ∀ u, Nat.card {v : Fin n // G.Adj u v} = 2*k := by
  let : NeZero n := ⟨by omega⟩
  let J := Icc (1 : ℕ) k ∪ Icc (n-k) (n-1)
  have hJ (j : ℕ) : j ∈ J ↔ (1 ≤ j ∧ j ≤ k) ∨ (n-k ≤ j ∧ j ≤ n-1) := by
    simp [J]
  have hpos (j : ℕ) (hj : j ∈ J) : 0 < j := by have := (hJ j).mp hj; omega
  have hlt (j : ℕ) (hj : j ∈ J) : j < n := by have := (hJ j).mp hj; omega
  have hneg {z : ZMod n} (hz : z.val ∈ J) : (-z).val ∈ J := by
    have hnz : z ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hz; exact (Nat.lt_irrefl 0) (hpos 0 hz)
    let : NeZero z := ⟨hnz⟩
    rw [ZMod.val_neg_of_ne_zero z, hJ]
    have hh := (hJ z.val).mp hz
    have hp := hpos _ hz
    have hl := hlt _ hz
    omega
  have hcard : J.card = 2*k := by
    have hdis : Disjoint (Icc (1 : ℕ) k) (Icc (n-k) (n-1)) := by
      rw [disjoint_left]
      intro j hp hn
      have h₁ := mem_Icc.mp hp
      have h₂ := mem_Icc.mp hn
      omega
    dsimp [J]
    rw [card_union_of_disjoint hdis, Nat.card_Icc, Nat.card_Icc]
    omega
  let E := (ZMod.finEquiv n).toEquiv
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => (E v - E u).val ∈ J
      symm := ⟨fun u v h => by
        change (E u - E v).val ∈ J
        rw [← neg_sub]
        exact hneg h⟩
      loopless := ⟨fun u h => by
        change (E u - E u).val ∈ J at h
        rw [sub_self, ZMod.val_zero] at h
        exact (Nat.lt_irrefl 0) (hpos 0 h)⟩ }
  refine ⟨G, ?_⟩
  intro u
  have hEquiv : {v : Fin n // G.Adj u v} ≃ ↑J :=
    { toFun := fun v => ⟨(E v.val - E u).val, v.property⟩
      invFun := fun j => ⟨E.symm ((j.val : ZMod n) + E u), by
        change (E (E.symm ((j.val : ZMod n) + E u)) - E u).val ∈ J
        rw [E.apply_symm_apply, add_sub_cancel_right, ZMod.val_natCast_of_lt (hlt _ j.property)]
        exact j.property⟩
      left_inv := fun v => by
        apply Subtype.ext
        change E.symm ((((E v.val - E u).val : ℕ) : ZMod n) + E u) = v.val
        rw [ZMod.natCast_zmod_val, sub_add_cancel, E.symm_apply_apply]
      right_inv := fun j => by
        apply Subtype.ext
        change (E (E.symm ((j.val : ZMod n) + E u)) - E u).val = j.val
        rw [E.apply_symm_apply, add_sub_cancel_right, ZMod.val_natCast_of_lt (hlt _ j.property)] }
  calc
    _ = Nat.card ↑J := Nat.card_congr hEquiv
    _ = J.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := hcard

end DLP.Published.Outer

#print axioms DLP.Published.Outer.exists_even_regular_fin
