module

public import PublishedDLP

@[expose] public section

/-! The final blue charge and the normalized red receipt in DLP §3. -/

noncomputable section
namespace DLP.Published
open DLP.FirstOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

def finalCharge (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : ℝ :=
  φ s(u,v) - sent C φ u v + receipt C φ u v

/-- Proposition 3.2, expressed as nonnegativity of the final charge. -/
theorem proposition_3_2_final_charge (C : Complex V) (φ : Sym2 V → ℝ)
    (hc : C.Covered φ) {u v : V} (huv : C.graph.Adj u v) (hb : 0 ≤ φ s(u,v)) :
    0 ≤ finalCharge C φ u v := by
  have hsent := sent_le_posPart C φ hc u v
  have hrec := receipt_nonneg C φ u v
  rw [DLP.FirstOrder.posPart, if_pos huv, max_eq_left hb] at hsent
  unfold finalCharge
  linarith

/-- Proposition 3.3 in the normalized quotient form, including the domain of
the two normalized red degrees. The proof allows zero weights on other edges. -/
theorem proposition_3_3_normalized (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hd₂ : 0 ≤ d₂) (hc : C.Covered φ)
    {u v : V} (huv : C.graph.Adj u v) (hr : φ s(u,v) < 0)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    let x := C.redDegree φ u / C.order
    let y := C.redDegree φ v / C.order
    0 < y ∧ y ≤ x ∧ x < 1 ∧ 0 < x+y ∧ x+y ≤ 1+d₂ ∧
      Analytic.lowerBound d₁ d₂ x y ≤ receipt C φ u v / |φ s(u,v)| := by
  dsimp only
  have hn := C.order_pos u
  have hv : 0 < C.redDegree φ v := by
    apply C.redDegree_pos φ huv.symm
    simpa only [Sym2.eq_swap] using hr
  have hy := div_pos hv hn
  have hyx := div_le_div_of_nonneg_right hvu hn.le
  have hx := (div_lt_one hn).mpr (C.redDegree_lt_order φ u)
  refine ⟨hy,hyx,hx,add_pos (hy.trans_le hyx) hy,?_,?_⟩
  · rw [← add_div]
    exact (div_le_iff₀ hn).mpr (C.redDegree_add_le φ hd hc huv hr)
  · rw [abs_of_neg hr]
    apply (le_div_iff₀ (neg_pos.mpr hr)).mpr
    rw [mul_comm]
    exact receipt_ge_lowerBound C φ hd hd₂ hc huv hr hvu

end DLP.Published

#print axioms DLP.Published.proposition_3_2_final_charge
#print axioms DLP.Published.proposition_3_3_normalized

